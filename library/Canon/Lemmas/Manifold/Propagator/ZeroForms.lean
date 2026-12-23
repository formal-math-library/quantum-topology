/-
Forms of degree zero that are smooth on a subset of a manifold.
-/
import Canon.Lemmas.Manifold.Propagator.FormsOn
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.Manifold.DifferentialForm.OpensSheaf

/-!
# Closed forms of degree zero on open sets

A form of degree zero that is smooth on an open set and closed there is locally constant on it,
hence constant if the set is preconnected; the function of its values is smooth on the set.

## Main results

* `Manifold.IsSmoothFormOn.contMDiffAt_apply`: the function of values is smooth.
* `Manifold.IsSmoothFormOn.eq_of_isPreconnected`: constancy on preconnected open sets.
* `Manifold.IsSmoothFormOn.eventually_eq`: local constancy.
-/

open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {U : Set M} {η : (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] ℝ}

omit [IsManifold I ∞ M] in
/-- A form of degree zero is given by the function of its values. -/
theorem eq_constOfIsEmpty_apply (η : (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] ℝ) :
    η = fun x =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (η x ![]) := by
  funext x
  ext v
  simp [Subsingleton.elim v ![]]

/-- The function of values of a form of degree zero smooth on an open set is smooth there. -/
theorem IsSmoothFormOn.contMDiffAt_apply (hU : IsOpen U) (h : IsSmoothFormOn I U η) {x : M}
    (hx : x ∈ U) : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => η y ![]) x := by
  let U' : Opens M := ⟨U, hU⟩
  have hs : IsSmoothForm I (Manifold.pullback I I (Subtype.val : U' → M) η) :=
    (h.pullback isOpen_univ (fun p _ => contMDiff_subtype_val p) fun p _ => p.2).isSmoothForm
  rw [eq_constOfIsEmpty_apply (Manifold.pullback I I (Subtype.val : U' → M) η)] at hs
  have h1 := (isSmoothForm_constOfIsEmpty_iff _).1 hs ⟨x, hx⟩
  refine contMDiffAt_subtype_iff.1 (h1.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_))
  show η y.1 ![] = Manifold.pullback I I (Subtype.val : U' → M) η y ![]
  rw [pullback_apply]
  exact congrArg (η y.1) (Subsingleton.elim _ _)

/-- A closed form of degree zero is constant on a preconnected open set. -/
theorem IsSmoothFormOn.eq_of_isPreconnected (hU : IsOpen U) (hp : IsPreconnected U)
    (h : IsSmoothFormOn I U η) (hd : ∀ x ∈ U, Manifold.extDeriv I η x = 0) {x y : M} (hx : x ∈ U)
    (hy : y ∈ U) : η x ![] = η y ![] := by
  let U' : Opens M := ⟨U, hU⟩
  have : PreconnectedSpace U' := Subtype.preconnectedSpace hp
  have hf : ∀ p : U', p ∈ (univ : Set U') → ContMDiffAt I I ∞ (Subtype.val : U' → M) p :=
    fun p _ => contMDiff_subtype_val p
  have hs : IsSmoothForm I (Manifold.pullback I I (Subtype.val : U' → M) η) :=
    (h.pullback isOpen_univ hf fun p _ => p.2).isSmoothForm
  have hd' : Manifold.extDeriv I (Manifold.pullback I I (Subtype.val : U' → M) η) = 0 :=
    funext fun p => by
      rw [h.extDeriv_pullback isOpen_univ hf (fun q _ => q.2) (mem_univ p)]
      ext v
      rw [pullback_apply, hd _ p.2]
      rfl
  have he : ∀ p : U', Manifold.pullback I I (Subtype.val : U' → M) η p ![] = η p.1 ![] :=
    fun p => by
    rw [pullback_apply]
    exact congrArg (η p.1) (Subsingleton.elim _ _)
  rw [← he ⟨x, hx⟩, ← he ⟨y, hy⟩]
  exact eq_of_extDeriv_eq_zero hs hd' ⟨x, hx⟩ ⟨y, hy⟩

/-- A closed form of degree zero is locally constant on an open set. -/
theorem IsSmoothFormOn.eventually_eq [LocallyConnectedSpace M] (hU : IsOpen U)
    (h : IsSmoothFormOn I U η) (hd : ∀ x ∈ U, Manifold.extDeriv I η x = 0) {x : M} (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, η y ![] = η x ![] := by
  obtain ⟨V, hVo, hxV, hVp, hVU⟩ : ∃ V, IsOpen V ∧ x ∈ V ∧ IsPreconnected V ∧ V ⊆ U := by
    obtain ⟨V, ⟨hVo, hxV, hVc⟩, hVU⟩ :=
      (LocallyConnectedSpace.open_connected_basis x).mem_iff.1 (hU.mem_nhds hx)
    exact ⟨V, hVo, hxV, hVc.isPreconnected, hVU⟩
  filter_upwards [hVo.mem_nhds hxV] with y hy
  exact (h.mono hVU).eq_of_isPreconnected hVo hVp (fun z hz => hd z (hVU hz)) hy hxV

end Manifold
