/-
Coordinates of the product of the line with a framed three-manifold.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Thick
import Canon.Lemmas.Manifold.FrameCoeff
import Canon.Lemmas.Manifold.FrameStokes
import Canon.Lemmas.SeibergWitten.LargeField.CovariantPath

/-!
# Maps to the product of the line with a framed three-manifold

Let `Y` be a three-manifold with a frame `e`. The differential of a map `Φ` to `ℝ × Y` has one
component along the time and three components along the frame. They are one-forms, whose exterior
derivatives are given by the structure functions of the frame.

## Main definition

* `SeibergWitten.LargeField.boxComponent he Φ p i`: the components of the differential.

## Main results

* `SeibergWitten.LargeField.hasFDerivAt_comp_box`: the derivative of a function on `ℝ × Y` in
  coordinates.
* `SeibergWitten.LargeField.fderiv_boxComponent_sub`: the structure equations.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Manifold FurtherProofs.MonopoleKnot EmbeddedContact

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The components of the differential of a map to `ℝ × Y` along the time and the frame. -/
def boxComponent (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (Φ : ℂ × ℂ → ℝ × Y) (p : ℂ × ℂ) : Option (Fin 3) → ℂ × ℂ →L[ℝ] ℝ
  | none => fderiv ℝ (fun q => (Φ q).1) p
  | some k => LinearMap.toContinuousLinearMap (LinearMap.proj k ∘ₗ
    (he.toBasisAt (mem_univ (Φ p).2)).equivFun.toLinearMap ∘ₗ
    LinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3)) ∘ₗ (boxDeriv Φ p).toLinearMap)

variable (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {Φ : ℂ × ℂ → ℝ × Y}
  {p : ℂ × ℂ}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- A smooth function on `ℝ × Y` in coordinates. -/
theorem contDiffOn_comp_box {f : ℝ → Y → V} (hf : IsSmoothFunctionFamily f) {W : Set (ℂ × ℂ)}
    (hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ W) :
    ContDiffOn ℝ ∞ (fun q => f (Φ q).1 (Φ q).2) W :=
  contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn hΦ)

/-- The derivative of a function on `ℝ × Y` in coordinates. -/
theorem hasFDerivAt_comp_box {f : ℝ → Y → V} (hf : IsSmoothFunctionFamily f)
    (hΦ : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) Φ p) :
    HasFDerivAt (fun q => f (Φ q).1 (Φ q).2)
      (∑ i, (boxComponent he Φ p i).smulRight (pathDeriv e i f (Φ p).1 (Φ p).2)) p := by
  have h0 := hf.mdifferentiableAt (x := Φ p) (by simp)
  have h1 := h0.comp p hΦ
  refine h1.differentiableAt.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) (fun q => (Φ q).1) p := hΦ.fst
  have h3 : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓡 3) (fun q => (Φ q).2) p := hΦ.snd
  have h4 : mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) Φ p x = boxDeriv Φ p x := by
    rw [boxDeriv, ← mfderiv_eq_fderiv]
    exact DFunLike.congr_fun (mfderiv_prodMk h2 h3) x
  have h5 : fderiv ℝ ((fun p : ℝ × Y => f p.1 p.2) ∘ Φ) p x =
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) (fun p : ℝ × Y => f p.1 p.2) (Φ p)
        (boxDeriv Φ p x) := by
    rw [← h4, ← mfderiv_eq_fderiv, mfderiv_comp p h0 hΦ]
    rfl
  have h6 := mfderiv_prod_eq_add_apply (v := boxDeriv Φ p x) h0
  refine h5.trans (h6.trans ?_)
  have h7 : (boxDeriv Φ p x).2 = ∑ k, boxComponent he Φ p (some k) x • e k (Φ p).2 := by
    have h8 := (he.toBasisAt (mem_univ (Φ p).2)).sum_equivFun (boxDeriv Φ p x).2
    simp only [IsLocalFrameOn.toBasisAt_coe] at h8
    exact h8.symm
  rw [_root_.sum_apply, Fintype.sum_option]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [mfderiv_eq_fderiv]
    exact fderiv_eq_smul_deriv (f := fun s => f s (Φ p).2) (boxDeriv Φ p x).1
  · rw [h7]
    refine (map_sum (mfderiv (𝓡 3) 𝓘(ℝ, V) (f (Φ p).1) (Φ p).2) _ _).trans
      (Finset.sum_congr rfl fun k _ => ?_)
    exact map_smul (mfderiv (𝓡 3) 𝓘(ℝ, V) (f (Φ p).1) (Φ p).2) _ _

theorem boxComponent_some (k : Fin 3) (x : ℂ × ℂ) : boxComponent he Φ p (some k) x =
    he.coeff k (Φ p).2 (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡 3) (fun q => (Φ q).2) p x) :=
  (he.coeff_apply_of_mem (mem_univ (Φ p).2) (fun _ => (boxDeriv Φ p x).2) k).symm

/-- The components of the differential are smooth. -/
theorem contDiffOn_boxComponent {W : Set (ℂ × ℂ)} (hW : IsOpen W)
    (hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ W) (i : Option (Fin 3)) :
    ContDiffOn ℝ ∞ (fun q => boxComponent he Φ q i) W := by
  cases i with
  | none =>
    exact (contMDiffOn_iff_contDiffOn.1 (contMDiff_fst.comp_contMDiffOn hΦ)).fderiv_of_isOpen
      (m := ∞) hW (by simp)
  | some k =>
    refine contDiffOn_clm_apply.2 fun x => ?_
    have h1 := (contMDiff_snd.comp_contMDiffOn hΦ).contMDiffOn_tangentMapWithin (m := ∞) (by simp)
      hW.uniqueMDiffOn
    have h2 : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ).tangent ∞
        fun q => (⟨q, x⟩ : TangentBundle 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ)) :=
      contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
    have h3 := h1.comp h2.contMDiffOn (s := W) fun q hq => hq
    have h4 := (contMDiff_frame_coeff_totalSpace he).comp_contMDiffOn h3
    refine contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_pi_space.1 h4 k).congr fun q hq => ?_)
    rw [boxComponent_some]
    simp only [Function.comp_apply, tangentMapWithin]
    rw [mfderivWithin_of_isOpen hW hq]
    rfl

/-- **The structure equations** of the frame in coordinates. -/
theorem fderiv_boxComponent_sub [CompactSpace Y] [T2Space Y] {W : Set (ℂ × ℂ)} (hW : IsOpen W)
    (hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ W) (hp : p ∈ W) (k : Fin 3)
    (x y : ℂ × ℂ) : fderiv ℝ (fun q => boxComponent he Φ q (some k)) p x y -
        fderiv ℝ (fun q => boxComponent he Φ q (some k)) p y x =
      -∑ i, ∑ j, structureFunction he i j k (Φ p).2 *
        (boxComponent he Φ p (some i) x * boxComponent he Φ p (some j) y) := by
  obtain ⟨h, hh, hy⟩ := exists_contMDiff_eventuallyEq (I := 𝓡 3) (x := (Φ p).2)
    (Filter.eventually_of_mem ((isOpen_extChartAt_source (I := 𝓡 3) (Φ p).2).mem_nhds
      (mem_extChartAt_source (I := 𝓡 3) (Φ p).2)) fun y hy =>
        contMDiffAt_extChartAt' (n := ∞) (by simpa using hy))
  have hΦ' (q : ℂ × ℂ) (hq : q ∈ W) : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) Φ q :=
    (hΦ.contMDiffAt (hW.mem_nhds hq)).mdifferentiableAt (by simp)
  set X : Fin 3 → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ := fun k q => boxComponent he Φ q (some k)
  have hX (k : Fin 3) : DifferentiableAt ℝ (X k) p :=
    ((contDiffOn_boxComponent he hW hΦ (some k)).contDiffAt (hW.mem_nhds hp)).differentiableAt
      (by simp)
  have h1 {g : Y → EuclideanSpace ℝ (Fin 3)}
      (hg : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ g) (q : ℂ × ℂ) (hq : q ∈ W) :
      HasFDerivAt (fun q => g (Φ q).2) (∑ k, (X k q).smulRight (frameDeriv e k g (Φ q).2)) q := by
    have h2 := hasFDerivAt_comp_box he (isSmoothFunctionFamily_const (P := ℝ) hg) (hΦ' q hq)
    rw [Fintype.sum_option] at h2
    simpa [pathDeriv] using h2
  have hH : ContDiffAt ℝ ∞ (fun q => h (Φ q).2) p := contMDiffAt_iff_contDiffAt.1
    ((hh.comp contMDiff_snd).contMDiffAt.comp p (hΦ.contMDiffAt (hW.mem_nhds hp)))
  have h2 (x y : ℂ × ℂ) : fderiv ℝ (fderiv ℝ fun q => h (Φ q).2) p x y =
      ∑ k, (X k p y • ∑ j, X j p x • frameDeriv e j (frameDeriv e k h) (Φ p).2 +
        fderiv ℝ (X k) p x y • frameDeriv e k h (Φ p).2) := by
    have h3 : (fun q => fderiv ℝ (fun q => h (Φ q).2) q y) =ᶠ[𝓝 p]
        fun q => ∑ k, X k q y • frameDeriv e k h (Φ q).2 :=
      Filter.eventually_of_mem (hW.mem_nhds hp) fun q hq => by
        simp [(h1 hh q hq).fderiv]
    have h4 : HasFDerivAt (fun q => ∑ k, X k q y • frameDeriv e k h (Φ q).2) _ p :=
      HasFDerivAt.fun_sum fun k _ =>
        ((hX k).hasFDerivAt.clm_apply (hasFDerivAt_const y p)).smul (h1 (contMDiff_frameDeriv
          (contMDiff_totalSpace_of_isLocalFrameOn he k) hh) p hp)
    have h5 := ((hH.fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const y p)
    have h6 := DFunLike.congr_fun (h5.unique (h4.congr_of_eventuallyEq h3)) x
    simpa using h6
  have h3 := (hH.isSymmSndFDerivAt
    (by simpa using WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))) x y
  rw [h2, h2] at h3
  have h4 : ∑ k, (fderiv ℝ (X k) p x y - fderiv ℝ (X k) p y x +
      ∑ i, ∑ j, structureFunction he i j k (Φ p).2 * (X i p x * X j p y)) •
        frameDeriv e k h (Φ p).2 = 0 := by
    have h5 (i j : Fin 3) := frameDeriv_frameDeriv_sub he i j hh (Φ p).2
    have h6 : ∑ i, ∑ j, (X i p x * X j p y) •
        (frameDeriv e i (frameDeriv e j h) (Φ p).2 - frameDeriv e j (frameDeriv e i h) (Φ p).2) =
        ∑ k, (fderiv ℝ (X k) p y x - fderiv ℝ (X k) p x y) • frameDeriv e k h (Φ p).2 := by
      simp only [Fin.sum_univ_three] at h3 ⊢
      linear_combination (norm := module) h3
    simp only [h5, Fin.sum_univ_three] at h6 ⊢
    linear_combination (norm := module) h6
  have h5 : LinearIndependent ℝ fun k => frameDeriv e k h (Φ p).2 := by
    have h6 := (he.linearIndependent (mem_univ (Φ p).2)).map'
      (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (extChartAt (𝓡 3) (Φ p).2) (Φ p).2).toLinearMap
      (LinearMap.ker_eq_bot.2 (isInvertible_mfderiv_extChartAt
        (mem_extChartAt_source (I := 𝓡 3) (Φ p).2)).injective)
    have h7 : (fun k => frameDeriv e k h (Φ p).2) = fun k => mfderiv (𝓡 3)
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (extChartAt (𝓡 3) (Φ p).2) (Φ p).2 (e k (Φ p).2) :=
      funext fun k => congrArg
        (fun L : TangentSpace (𝓡 3) (Φ p).2 →L[ℝ] EuclideanSpace ℝ (Fin 3) => L (e k (Φ p).2))
        hy.mfderiv_eq
    rw [h7]
    exact h6
  have h6 := Fintype.linearIndependent_iff.1 h5 _ h4 k
  linarith

end SeibergWitten.LargeField
