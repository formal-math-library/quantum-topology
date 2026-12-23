/-
Pairs of one-forms and spinors which converge at converging times of a path of data.
-/
import Canon.Lemmas.MonopoleFloer.Levels.NearTimes
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.FieldLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.FrameLimits

/-!
# Limits of pairs at converging times

Pairs converge in all Sobolev norms if and only if they converge in charts with all derivatives, so
that this does not depend on the frame.  If the times of a path of data converge, then pairs which
converge are carried to pairs which converge.

## Main results

* `FurtherProofs.MonopoleKnot.tendstoNearM_family`: smooth families of functions.
* `FurtherProofs.MonopoleKnot.tendsto_fieldNorm_of_frame`: another frame.
* `FurtherProofs.MonopoleKnot.DataPath.tendsto_fieldNorm_transfer`: **other times.**
-/

open scoped ContDiff Quaternion Topology
open Filter Set Manifold MonopoleFloer SmoothConvergence

noncomputable section

namespace FurtherProofs.MonopoleKnot

section Family

variable {α : Type*} {l : Filter α} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {t : α → Λ} {t₀ : Λ}

/-- The derivatives of a smooth family of functions depend continuously on the parameter. -/
private theorem derivsTendsto_family (ht : Tendsto t l (𝓝 t₀)) {U K W : Set E} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hW : IsOpen W) (hWK : W ⊆ K) (k : ℕ) : ∀ {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : Λ × E → V}, ContDiffOn ℝ ∞ f (univ ×ˢ U) →
      DerivsTendsto l k (fun a y => f (t a, y)) (fun y => f (t₀, y)) W := by
  induction k with
  | zero =>
    intro V _ _ f hf
    refine derivsTendsto_zero_iff.2 fun ε hε => ?_
    have h1 : ∀ᶠ s in 𝓝 t₀, ∀ y ∈ K, ‖f (s, y) - f (t₀, y)‖ < ε :=
      hK.eventually_forall_of_forall_eventually fun y hy => by
        have h2 : ContinuousAt f (t₀, y) := hf.continuousOn.continuousAt
          ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hKU hy⟩)
        have h3 : ContinuousAt (fun z : Λ × E => ‖f z - f (t₀, z.2)‖) (t₀, y) :=
          (h2.sub (h2.comp_of_eq (continuousAt_const.prodMk continuousAt_snd) rfl)).norm
        exact h3.eventually_lt_const (by simpa using hε)
    exact (ht.eventually h1).mono fun a ha y hy => ha y (hWK hy)
  | succ k ih =>
    intro V _ _ f hf
    have hs (s : Λ) : ContDiffOn ℝ ∞ (fun y => f (s, y)) W :=
      hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun y hy => ⟨mem_univ _, hKU (hWK hy)⟩
    have h1 (s : Λ) : EqOn (fderiv ℝ fun y => f (s, y))
        (fun y => (fderiv ℝ f (s, y)).comp (.inr ℝ Λ E)) W := fun y hy =>
      (((hf.contDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hKU (hWK hy)⟩)).differentiableAt
        (by simp)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right s y)).fderiv
    exact (derivsTendsto_succ_iff hW (.of_forall fun a => hs (t a)) (hs t₀)).2
      ⟨(ih hf).of_le k.zero_le, (ih (f := fun p => (fderiv ℝ f p).comp (.inr ℝ Λ E))
        ((hf.fderiv_of_isOpen (isOpen_univ.prod hU) (by simp)).clm_comp contDiffOn_const)).congr hW
          (.of_forall fun a => h1 (t a)) (h1 t₀)⟩

variable [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Smooth families of functions** depend continuously on the parameter, with all derivatives in
charts. -/
theorem tendstoNearM_family {f : Λ × M → V} (hf : ContMDiff (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, V) ∞ f)
    (ht : Tendsto t l (𝓝 t₀)) (x : M) :
    TendstoNearM I l (fun a y => f (t a, y)) (fun y => f (t₀, y)) x := by
  set c := extChartAt I x
  have hc : IsOpen c.target := isOpen_extChartAt_target x
  obtain ⟨K, hK, hxK, hKc⟩ := exists_compact_subset hc (mem_extChartAt_target x)
  have h1 : ContDiffOn ℝ ∞ (fun p : Λ × E => f (p.1, c.symm p.2)) (univ ×ˢ c.target) :=
    contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk
      ((contMDiffOn_extChartAt_symm x).comp contDiff_snd.contMDiff.contMDiffOn fun _ hp => hp.2)))
  have h2 (s : Λ) : ContDiffOn ℝ ∞ (fun y => f (s, c.symm y)) (interior K) :=
    h1.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun y hy =>
      ⟨mem_univ _, hKc (interior_subset hy)⟩
  have h3 (k : ℕ) := derivsTendsto_family ht hc hK hKc isOpen_interior interior_subset k h1
  have h4 : TendstoNear l (fun a y => f (t a, c.symm y)) (fun y => f (t₀, c.symm y)) (c x) :=
    ⟨interior K, isOpen_interior, hxK, .of_forall fun a => h2 (t a), h2 t₀, h3⟩
  exact h4

end Family

section Frames

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {e e' : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} {α : Type*} {l : Filter α}
  {v : α → MonopoleFloer.Field Y} {x : MonopoleFloer.Field Y}

/-- Pairs converge in all Sobolev norms if and only if they converge in charts. -/
private theorem tendsto_fieldNorm_iff
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hv : ∀ a, IsSmoothField (v a)) (hx : IsSmoothField x) :
    (∀ k, Tendsto (fun a => fieldNorm e k (v a - x)) l (𝓝 0)) ↔ ∀ y,
      TendstoNearM (𝓡 3) l (fun a y => ((v a).1 y, (v a).2 y)) (fun y => (x.1 y, x.2 y)) y := by
  have hs (a : α) : ContMDiff (𝓡 3) 𝓘(ℝ, (Fin 3 → ℝ) × ℍ[ℝ]) ∞ fun y => ((v a).1 y, (v a).2 y) :=
    (hv a).1.prodMk_space (hv a).2
  have hx' : ContMDiff (𝓡 3) 𝓘(ℝ, (Fin 3 → ℝ) × ℍ[ℝ]) ∞ fun y => (x.1 y, x.2 y) :=
    hx.1.prodMk_space hx.2
  have hd (a : α) : IsSmoothField (v a - x) := ⟨(hv a).1.sub hx.1, (hv a).2.sub hx.2⟩
  constructor
  · refine fun h y => tendstoNearM_of_isSupClose he hs hx' univ_mem fun k => ?_
    obtain ⟨C, hC⟩ := exists_supSize_le_fieldNorm he k
    have h1 := ENNReal.tendsto_ofReal (h (k + 4))
    rw [ENNReal.ofReal_zero] at h1
    exact tendsto_zero_of_le_mul (ENNReal.coe_ne_top (r := C)) h1
      (.of_forall fun a => (hC _ (hd a)).1)
  · intro h k
    obtain ⟨C, hC⟩ := exists_supSize_le_fieldNorm he k
    have h1 := tendsto_zero_of_le_mul (ENNReal.coe_ne_top (r := C))
      (isSupClose_of_tendstoNearM he isCompact_univ (fun y _ => h y) k)
        (.of_forall fun a => (hC _ (hd a)).2)
    refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1).congr fun a => ?_
    exact ENNReal.toReal_ofReal (Real.sqrt_nonneg _)

/-- **Limits in all norms** do not depend on the frame. -/
theorem tendsto_fieldNorm_of_frame (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
    (hv : ∀ a, IsSmoothField (v a)) (hx : IsSmoothField x)
    (h : ∀ k, Tendsto (fun a => fieldNorm e k (v a - x)) l (𝓝 0)) (k : ℕ) :
    Tendsto (fun a => fieldNorm e' k (v a - x)) l (𝓝 0) :=
  (tendsto_fieldNorm_iff he' hv hx).2 ((tendsto_fieldNorm_iff he hv hx).1 h) k

end Frames

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {V : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V] (P : DataPath Y V)

/-- The matrices between the frames depend smoothly on both times. -/
theorem contMDiff_frameMatrix_pair :
    ContMDiff (𝓘(ℝ, V × V).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → Fin 3 → ℝ) ∞ fun p : (V × V) × Y => fun i j =>
      frameMatrix (P.isLocalFrameOn p.1.1) (P.frame p.1.2) p.2 i j := by
  have h1 (i j : Fin 3) : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : V × Y =>
      frameMatrix (P.isLocalFrameOn p.1) (P.frame 0) p.2 i j := by
    have h2 (s : V) (y : Y) : frameMatrix (P.isLocalFrameOn s) (P.frame 0) y =
        (frameMatrix (P.isLocalFrameOn 0) (P.frame s) y)⁻¹ := by
      refine (Matrix.inv_eq_left_inv ?_).symm
      rw [P.frameMatrix_mul, SeibergWitten.frameMatrix_self]
    simp only [h2]
    exact SeibergWitten.contMDiff_inv_frameMatrix_family (P.isLocalFrameOn 0) P.isLocalFrameOn
      P.contMDiff_frame i j
  refine contMDiff_pi_space.2 fun i => contMDiff_pi_space.2 fun j => ?_
  have h2 : ContMDiff (𝓘(ℝ, V × V).prod (𝓡 3)) (𝓘(ℝ, V).prod (𝓡 3)) ∞
      fun p : (V × V) × Y => (p.1.1, p.2) :=
    (contDiff_fst.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have h3 : ContMDiff (𝓘(ℝ, V × V).prod (𝓡 3)) (𝓘(ℝ, V).prod (𝓡 3)) ∞
      fun p : (V × V) × Y => (p.1.2, p.2) :=
    (contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  refine ContMDiff.congr (.sum (t := Finset.univ) fun k _ =>
    ((P.contMDiff_frame i k).comp h3).mul ((h1 k j).comp h2)) fun p => ?_
  exact (congrFun₂ (P.frameMatrix_mul p.1.1 0 p.1.2 p.2) i j).symm

variable [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- **Pairs which converge are carried to pairs which converge** if the times converge. -/
theorem tendsto_fieldNorm_transfer
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {α : Type*} {l : Filter α}
    {s t : α → V} {s₀ t₀ : V} (hs : Tendsto s l (𝓝 s₀)) (ht : Tendsto t l (𝓝 t₀))
    {v : α → MonopoleFloer.Field Y} {x : MonopoleFloer.Field Y} (hv : ∀ a, IsSmoothField (v a))
    (hx : IsSmoothField x) (h : ∀ k, Tendsto (fun a => fieldNorm e k (v a - x)) l (𝓝 0)) (k : ℕ) :
    Tendsto (fun a => fieldNorm e k (P.transfer (s a) (t a) (v a) - P.transfer s₀ t₀ x)) l
      (𝓝 0) := by
  refine (tendsto_fieldNorm_iff he (fun a => isSmoothField_transfer (hv a))
    (isSmoothField_transfer hx)).2 (fun y => ?_) k
  have h1 := (tendsto_fieldNorm_iff he hv hx).1 h y
  have h2 := tendstoNearM_family P.contMDiff_frameMatrix_pair (hs.prodMk_nhds ht) y
  have h3 : ContDiff ℝ ∞ fun p : (Fin 3 → Fin 3 → ℝ) × (Fin 3 → ℝ) × ℍ[ℝ] =>
      ((fun i => ∑ j, p.1 i j * p.2.1 j, p.2.2) : (Fin 3 → ℝ) × ℍ[ℝ]) := by
    fun_prop
  exact h2.comp₂ h1 (Φ := fun A w => (fun i => ∑ j, A i j * w.1 j, w.2)) h3

end DataPath

end FurtherProofs.MonopoleKnot
