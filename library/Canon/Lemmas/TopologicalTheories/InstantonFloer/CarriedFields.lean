/-
Fields which are carried along an identification of open sets of two framed manifolds.
-/
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FrameFields
import Canon.Lemmas.Manifold.FrameIdentification.Cut
import Canon.Lemmas.Manifold.WeakFrameBilinear

/-!
# Carried fields

Let `j` identify an open set of `N` with one of `M`, and let `A` be a field of linear maps on `N`
whose support is in this set. A field `V` on `M` gives the field `A (V ∘ j)` on `N`.

## Main definitions

* `FarTopology.InstantonClosed.FrameFields.carry`: this map of fields.
* `FarTopology.InstantonClosed.carryDefect`: its commutator with systems of the same symbol.

## Main results

* `FarTopology.InstantonClosed.systemApply_carried`: the commutator is of order zero.
* `FarTopology.InstantonClosed.FrameFields.norm_carry_le`: carrying fields is bounded.
* `FarTopology.InstantonClosed.FrameFields.inner_carry`: the adjoint.
-/

open Manifold MeasureTheory Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] {ι : Type*}
  {e : ι → (x : M) → TangentSpace I x} {e' : ι → (x : N) → TangentSpace I x}
  {j : OpenPartialHomeomorph N M} (hj : IsFrameIdentification e' e j)

include hj

omit hj in
/-- Products with linear maps which are supported where the fields are smooth. -/
private theorem contMDiff_clm_apply_of_tsupport_subset {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} {Q : Type*}
    [TopologicalSpace Q] [ChartedSpace G Q] {P P' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup P'] [NormedSpace ℝ P'] {A : N → P →L[ℝ] P'}
    (hA : ContMDiff I 𝓘(ℝ, P →L[ℝ] P') ∞ A) {s : Set N} (hAs : tsupport A ⊆ s) {g : Q → N}
    (hg : ContMDiff J I ∞ g) {W : Q → P} (hW : ∀ q, g q ∈ s → ContMDiffAt J 𝓘(ℝ, P) ∞ W q) :
    ContMDiff J 𝓘(ℝ, P') ∞ fun q => A (g q) (W q) := fun q => by
  by_cases hq : g q ∈ s
  · exact (hA.comp hg).contMDiffAt.clm_apply (hW q hq)
  · refine (contMDiffAt_const (c := (0 : P'))).congr_of_eventuallyEq ?_
    filter_upwards [hg.continuous.continuousAt.preimage_mem_nhds
      ((isClosed_tsupport A).isOpen_compl.mem_nhds fun h => hq (hAs h))] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy]
    rfl

/-- Carried fields are smooth. -/
theorem contMDiff_carried {P P' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup P'] [NormedSpace ℝ P'] {A : N → P →L[ℝ] P'}
    (hA : ContMDiff I 𝓘(ℝ, P →L[ℝ] P') ∞ A) (hAj : tsupport A ⊆ j.source) {V : M → P}
    (hV : ContMDiff I 𝓘(ℝ, P) ∞ V) : ContMDiff I 𝓘(ℝ, P') ∞ fun x => A x (V (j x)) :=
  contMDiff_clm_apply_of_tsupport_subset hA hAj contMDiff_id fun x hx =>
    hV.contMDiffAt.comp x (hj.contMDiffOn.contMDiffAt (j.open_source.mem_nhds hx))

/-- Carried families of fields are smooth. -/
theorem contMDiff_carried_family {P P' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup P'] [NormedSpace ℝ P'] {A : N → P →L[ℝ] P'}
    (hA : ContMDiff I 𝓘(ℝ, P →L[ℝ] P') ∞ A) (hAj : tsupport A ⊆ j.source) {V : ℝ → M → P}
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, P) ∞ fun p : ℝ × M => V p.1 p.2) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, P') ∞ fun p : ℝ × N => A p.2 (V p.1 (j p.2)) :=
  contMDiff_clm_apply_of_tsupport_subset hA hAj contMDiff_snd fun p hp =>
    hV.contMDiffAt.comp p (contMDiffAt_fst.prodMk
      ((hj.contMDiffOn.contMDiffAt (j.open_source.mem_nhds hp)).comp p contMDiffAt_snd))

section Defect

variable [Fintype ι] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {A : N → P →L[ℝ] P} {σ : ι → P →L[ℝ] P} {Y : M → P →L[ℝ] P} {Y' : N → P →L[ℝ] P}

omit hj in
variable (e' j A σ Y Y') in
/-- The commutator of the systems with the symbol `σ` and the terms `Y` and `Y'` with carrying
fields. -/
def carryDefect (x : N) : P →L[ℝ] P :=
  ∑ i, σ i ∘L frameDeriv e' i A x + Y' x ∘L A x - A x ∘L Y (j x)

omit hj [ChartedSpace H M] in
theorem tsupport_carryDefect_subset (hAj : tsupport A ⊆ j.source) :
    tsupport (carryDefect e' j A σ Y Y') ⊆ j.source := by
  refine (closure_minimal (fun x hx => ?_) (isClosed_tsupport A)).trans hAj
  by_contra h
  refine hx ?_
  simp [carryDefect, frameDeriv_eq_zero_of_notMem_tsupport e' _ h,
    image_eq_zero_of_notMem_tsupport h]

theorem contMDiff_carryDefect [IsManifold I ∞ N] (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ContMDiff I 𝓘(ℝ, P →L[ℝ] P) ∞ A) (hAj : tsupport A ⊆ j.source)
    (hY : ContMDiff I 𝓘(ℝ, P →L[ℝ] P) ∞ Y) (hY' : ContMDiff I 𝓘(ℝ, P →L[ℝ] P) ∞ Y') :
    ContMDiff I 𝓘(ℝ, P →L[ℝ] P) ∞ (carryDefect e' j A σ Y Y') := by
  have h1 : ContMDiff I 𝓘(ℝ, P →L[ℝ] P) ∞ fun x => A x ∘L Y (j x) :=
    contMDiff_carried (A := fun x => ContinuousLinearMap.compL ℝ P P P (A x)) hj
      ((ContinuousLinearMap.compL ℝ P P P).contMDiff.comp hA)
        ((tsupport_comp_subset (map_zero _) A).trans hAj) hY
  exact ((contMDiff_finsetSum fun i _ => contMDiff_const.clm_comp (contMDiff_frameDeriv
    (contMDiffOn_univ.1 (he'.contMDiffOn i)) hA)).add (hY'.clm_comp hA)).sub h1

/-- **Systems with the same symbol** on carried fields. -/
theorem systemApply_carried (hA : ContMDiff I 𝓘(ℝ, P →L[ℝ] P) ∞ A) (hAj : tsupport A ⊆ j.source)
    (hAσ : ∀ i x p, A x (σ i p) = σ i (A x p)) {V : M → P} (hV : ContMDiff I 𝓘(ℝ, P) ∞ V) (x : N) :
    systemApply σ Y' e' (fun x => A x (V (j x))) x =
      A x (systemApply σ Y e V (j x)) + carryDefect e' j A σ Y Y' x (V (j x)) := by
  by_cases hx : x ∈ j.source
  · have h1 (i : ι) : frameDeriv e' i (fun x => A x (V (j x))) x =
        frameDeriv e' i A x (V (j x)) + A x (frameDeriv e i V (j x)) := by
      rw [← hj.frameDeriv_comp hx i (hV.mdifferentiableAt (by simp))]
      exact frameDeriv_fun_bilin e' i (ContinuousLinearMap.id ℝ (P →L[ℝ] P))
        (hA.mdifferentiableAt (by simp))
        ((hV.mdifferentiableAt (by simp)).comp x (hj.mdifferentiableAt hx))
    simp only [systemApply, carryDefect, h1, map_add, map_sum, Finset.sum_add_distrib, hAσ,
      sub_apply, add_apply, sum_apply, ContinuousLinearMap.comp_apply]
    abel
  · have h0 : x ∉ tsupport A := fun h => hx (hAj h)
    have h1 : x ∉ tsupport fun x => A x (V (j x)) := fun h => h0 (closure_mono
      (Function.support_subset_iff'.2 fun y hy => by rw [Function.notMem_support.1 hy]; rfl) h)
    simp [systemApply, carryDefect, frameDeriv_eq_zero_of_notMem_tsupport e' _ h0,
      frameDeriv_eq_zero_of_notMem_tsupport e' _ h1, image_eq_zero_of_notMem_tsupport h0]

end Defect

namespace FrameFields

variable [Fintype ι] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [IsManifold I ∞ N] [BoundarylessManifold I N] [MeasurableSpace N] [BorelSpace N] [CompactSpace N]
  {he : IsLocalFrameOn I E ∞ e univ} {he' : IsLocalFrameOn I E ∞ e' univ} {P P' : Type*}
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [NormedAddCommGroup P'] [InnerProductSpace ℝ P']
  {A : N → P →L[ℝ] P'}

private theorem norm_le_of_carried (hAj : tsupport A ⊆ j.source) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x, ‖A x‖ ≤ C) {V : FrameFields he P} {W : FrameFields he' P'}
    (hW : ∀ x, W x = A x (V (j x))) : ‖W‖ ≤ C * ‖V‖ := by
  have h1 := hj.memLp_indicator_comp (memLp_two_of_continuous he V.contMDiff.continuous)
  have h2 : eLpNorm W 2 (frameVolume e') ≤ ENNReal.ofReal C * eLpNorm V 2 (frameVolume e) := by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ fun x => ?_) 2).trans
      (mul_le_mul_right h1.2 _)
    rw [hW]
    by_cases hx : x ∈ j.source
    · rw [indicator_of_mem hx]
      exact (A x).le_of_opNorm_le (hC x) _
    · rw [image_eq_zero_of_notMem_tsupport fun h => hx (hAj h), indicator_of_notMem hx]
      simp
  have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (memLp_two_of_continuous he V.contMDiff.continuous).eLpNorm_ne_top) h2
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0] at h3
  rw [norm_eq, norm_eq]
  exact h3

/-- **Fields which are carried** along an identification and multiplied by linear maps. -/
def carry (hA : ContMDiff I 𝓘(ℝ, P →L[ℝ] P') ∞ A) (hAj : tsupport A ⊆ j.source) :
    FrameFields he P →L[ℝ] FrameFields he' P' :=
  LinearMap.mkContinuousOfExistsBound
    { toFun V := .mk he' _ (contMDiff_carried hj hA hAj V.contMDiff)
      map_add' V W := ext' (funext fun x => map_add (A x) _ _)
      map_smul' c V := ext' (funext fun x => map_smul (A x) c _) } <| by
    obtain ⟨C, hC⟩ := (isCompact_range hA.continuous).isBounded.exists_norm_le
    exact ⟨max C 0, fun V => norm_le_of_carried hj hAj (le_max_right _ _)
      (fun x => (hC _ ⟨x, rfl⟩).trans (le_max_left _ _)) fun _ => rfl⟩

theorem carry_apply (hA : ContMDiff I 𝓘(ℝ, P →L[ℝ] P') ∞ A) (hAj : tsupport A ⊆ j.source)
    (V : FrameFields he P) (x : N) :
    carry (he' := he') hj hA hAj V x = A x (V (j x)) := rfl

/-- It is bounded. -/
theorem norm_carry_le (hA : ContMDiff I 𝓘(ℝ, P →L[ℝ] P') ∞ A) (hAj : tsupport A ⊆ j.source) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ x, ‖A x‖ ≤ C) : ‖carry (he := he) (he' := he') hj hA hAj‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC0 fun _ => norm_le_of_carried hj hAj hC0 hC fun _ => rfl

/-- The adjoint carries fields back. -/
theorem inner_carry (hA : ContMDiff I 𝓘(ℝ, P →L[ℝ] P') ∞ A) (hAj : tsupport A ⊆ j.source)
    {A' : M → P' →L[ℝ] P} (hA' : ContMDiff I 𝓘(ℝ, P' →L[ℝ] P) ∞ A') (hAj' : tsupport A' ⊆ j.target)
    (h : ∀ x ∈ j.source, ∀ p q, ⟪A x p, q⟫ = ⟪p, A' (j x) q⟫) (V : FrameFields he P)
    (W : FrameFields he' P') :
    ⟪carry hj hA hAj V, W⟫ = ⟪V, carry (he := he') hj.symm hA' hAj' W⟫ := by
  have h1 := hj.integral_indicator_comp
    (integrable_inner V (carry (he := he') (he' := he) hj.symm hA' hAj' W))
  rw [inner_def, inner_def, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := j.target)
    fun y hy => ?_, ← h1.2]
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ j.source
    · rw [indicator_of_mem hx]
      refine (h x hx _ _).trans (congrArg (fun y => ⟪V (j x), A' (j x) (W y)⟫) ?_)
      exact (j.left_inv hx).symm
    · rw [indicator_of_notMem hx]
      change ⟪A x (V (j x)), W x⟫ = 0
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (hAj h)]
      exact inner_zero_left _
  · change ⟪V y, A' y (W (j.symm y))⟫ = 0
    rw [image_eq_zero_of_notMem_tsupport fun h => hy (hAj' h)]
    exact inner_zero_right _

end FrameFields

end FarTopology.InstantonClosed
