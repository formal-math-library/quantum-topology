/-
Forms on a union of components as forms on the whole manifold.
-/
import Canon.Lemmas.Manifold.BoundaryKernel.Basic
import Canon.Lemmas.Manifold.Integral.TransferEmbedding
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Forms on a union of components

An injective smooth map with invertible differentials onto a closed set is a diffeomorphism onto
a union of components, so a smooth form on the source extends by zero to the target, in exactly
one way.

## Main results

* `Manifold.eq_of_pullback_eq_of_eq_zero`: the extension is unique.
* `Manifold.exists_isSmoothForm_pullback_eq_of_injective`: it exists.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {f : S → N} {k : ℕ}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ S] [FiniteDimensional ℝ E']
  [IsManifold J ∞ N] in
/-- Two forms which vanish off the range of a map with surjective differentials and have the same
pull-back are equal. -/
theorem eq_of_pullback_eq_of_eq_zero (hd : ∀ x, Surjective (mfderiv I J f x))
    {η η' : (y : N) → TangentSpace J y [⋀^Fin k]→L[ℝ] ℝ} (h₀ : ∀ y ∉ range f, η y = 0)
    (h₀' : ∀ y ∉ range f, η' y = 0) (h : pullback I J f η = pullback I J f η') : η = η' := by
  funext y
  by_cases hy : y ∈ range f
  · obtain ⟨x, rfl⟩ := hy
    ext w
    choose v hv using fun i => hd x (w i)
    have h2 := congrArg (fun a => a v) (congrFun h x)
    simp only [pullback_apply] at h2
    rwa [show (fun i => mfderiv I J f x (v i)) = w from funext hv] at h2
  · rw [h₀ y hy, h₀' y hy]

/-- A smooth form on the source of an injective smooth map with invertible differentials and
closed range is the pull-back of a smooth form which vanishes off the range. -/
theorem exists_isSmoothForm_pullback_eq_of_injective (hf : ContMDiff I J ∞ f)
    (hinj : Injective f) (hd : ∀ x, Bijective (mfderiv I J f x)) (hc : IsClosed (range f))
    {ζ : (x : S) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} (hζ : IsSmoothForm I ζ) :
    ∃ η : (y : N) → TangentSpace J y [⋀^Fin k]→L[ℝ] ℝ,
      IsSmoothForm J η ∧ (∀ y ∉ range f, η y = 0) ∧ pullback I J f η = ζ := by
  classical
  rcases isEmpty_or_nonempty S with hS | hS
  · exact ⟨0, isSmoothForm_zero, fun _ _ => rfl, funext fun x => isEmptyElim x⟩
  set g : N → S := invFun f
  have hloc : ∀ x, IsLocalDiffeomorphAt I J ∞ f x := fun x =>
    isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
      (Eventually.of_forall fun y => hf.contMDiffAt) (hd x)
  have hg : ∀ x, ContMDiffAt J I ∞ g (f x) ∧ range f ∈ 𝓝 (f x) := fun x => by
    have hsrc : (hloc x).localInverse.source ∈ 𝓝 (f x) :=
      (hloc x).localInverse.open_source.mem_nhds (hloc x).localInverse_mem_source
    refine ⟨((hloc x).localInverse_contMDiffOn.contMDiffAt hsrc).congr_of_eventuallyEq ?_,
      mem_of_superset hsrc fun y hy => ⟨_, (hloc x).localInverse_right_inv hy⟩⟩
    filter_upwards [hsrc] with y hy
    refine hinj ?_
    rw [(hloc x).localInverse_right_inv hy]
    exact invFun_eq ⟨_, (hloc x).localInverse_right_inv hy⟩
  have hopen : IsOpen (range f) := isOpen_iff_mem_nhds.2 (by rintro _ ⟨x, rfl⟩; exact (hg x).2)
  refine ⟨fun y => if y ∈ range f then pullback J I g ζ y else 0, ?_, fun y hy => if_neg hy, ?_⟩
  · refine isSmoothForm_of_pullback_on_open hopen hc Subset.rfl ?_ hζ (fun y hy => if_pos hy)
      fun y hy => if_neg hy
    rintro _ ⟨x, rfl⟩
    exact (hg x).1.contMDiffWithinAt
  · have hgf : g ∘ f = id := funext fun x => leftInverse_invFun hinj x
    funext x
    have h1 : pullback I J f (fun y => if y ∈ range f then pullback J I g ζ y else 0) x =
        pullback I J f (pullback J I g ζ) x := by
      ext v
      simp only [pullback_apply, if_pos (mem_range_self x)]
    rw [h1, ← BoundaryKernel.pullback_comp_apply ((hg x).1.mdifferentiableAt (by simp))
      (hf.contMDiffAt.mdifferentiableAt (by simp)), hgf]
    ext v
    rw [pullback_apply, mfderiv_id]
    rfl

end Manifold
