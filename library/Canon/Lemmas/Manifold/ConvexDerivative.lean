/-
Smooth functions on a manifold whose values and whose derivatives lie in given convex sets.
-/
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smooth functions on a manifold with given values and derivatives

A partition of unity joins local functions with values in given convex sets to a smooth function
with values in these sets.  At a common zero of the local functions the derivative is the same
convex combination of their derivatives.

## Main result

* `Manifold.exists_contMDiff_forall_mem_convex_of_local`: the smooth function.
-/

open Set Topology
open scoped ContDiff

namespace Manifold

/-- **Smooth functions with given values and derivatives.**  If there are locally smooth functions
with values in the convex sets `t x`, whose derivatives at the points of `Z` lie in the convex sets
`d x`, then there is such a function on the whole manifold.  At the points of `Z` the only value is
`0`. -/
theorem exists_contMDiff_forall_mem_convex_of_local {E F H X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold I ∞ X] [T2Space X] [SigmaCompactSpace X] {t : X → Set F}
    {d : ∀ x : X, Set (TangentSpace I x →L[ℝ] F)} {Z : Set X} (ht : ∀ x, Convex ℝ (t x))
    (hd : ∀ x, Convex ℝ (d x)) (hZ : ∀ x ∈ Z, t x ⊆ {0})
    (h : ∀ x, ∃ g : X → F, ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, F) ∞ g y ∧ g y ∈ t y ∧
      (y ∈ Z → mvfderiv I g y ∈ d y)) :
    ∃ g : X → F, ContMDiff I 𝓘(ℝ, F) ∞ g ∧ ∀ x, g x ∈ t x ∧ (x ∈ Z → mvfderiv I g x ∈ d x) := by
  choose g hg using h
  choose U hU hUo hxU using fun x => eventually_nhds_iff.1 (hg x)
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ U hUo
    fun x _ => mem_iUnion.2 ⟨x, hxU x⟩
  refine ⟨fun y => ∑ᶠ i, ρ i y • g i y, ρ.contMDiff_finsum_smul
    fun i y hy => (hU i y (hρ i hy)).1, fun x => ⟨ρ.finsum_smul_mem_convex (mem_univ x)
      (fun i hi => (hU i x (hρ i (subset_closure hi))).2.1) (ht x), fun hx => ?_⟩⟩
  have hi : ∀ i ∈ ρ.fintsupport x, _ := fun i hi => hU i x (hρ i ((ρ.mem_fintsupport_iff x i).1 hi))
  have heq : (fun y => ∑ᶠ i, ρ i y • g i y) =ᶠ[𝓝 x]
      fun y => ∑ i ∈ ρ.fintsupport x, ρ i y • g i y := by
    filter_upwards [ρ.eventually_finsupport_subset x] with y hy
    refine (ρ.sum_finsupport_smul_eq_finsum y g).symm.trans (Finset.sum_subset hy fun i _ h0 => ?_)
    rw [show ρ i y = 0 from not_not.1 fun h1 => h0 ((ρ.mem_finsupport y).2 h1), zero_smul]
  have hder : ∀ s : Finset X, s ⊆ ρ.fintsupport x →
      MDifferentiableAt I 𝓘(ℝ, F) (fun y => ∑ i ∈ s, ρ i y • g i y) x ∧
        mvfderiv I (fun y => ∑ i ∈ s, ρ i y • g i y) x = ∑ i ∈ s, ρ i x • mvfderiv I (g i) x := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact fun _ => ⟨by simpa using mdifferentiableAt_const, by simpa using mvfderiv_const 0⟩
    | insert i s his ih =>
      intro hs
      obtain ⟨h1, h2⟩ := ih ((Finset.subset_insert i s).trans hs)
      have h3 := hi i (hs (Finset.mem_insert_self i s))
      have h4 := ((ρ i).contMDiff x).mdifferentiableAt (by simp)
      have h5 := h3.1.mdifferentiableAt (by simp)
      have h6 : MDifferentiableAt I 𝓘(ℝ, F) (fun y => ρ i y • g i y) x := h4.smul h5
      simp only [Finset.sum_insert his]
      refine ⟨h6.add h1, ?_⟩
      rw [mvfderiv_fun_add h6 h1, h2, mvfderiv_fun_smul h4 h5, hZ x hx h3.2.1]
      simp
  have heq' : mvfderiv I (fun y => ∑ᶠ i, ρ i y • g i y) x =
      mvfderiv I (fun y => ∑ i ∈ ρ.fintsupport x, ρ i y • g i y) x := heq.mfderiv_eq
  rw [heq', (hder _ subset_rfl).2]
  exact (hd x).sum_mem (fun i _ => ρ.nonneg i x)
    (ρ.sum_finsupport' x (mem_univ x) (ρ.finsupport_subset_fintsupport x))
    fun i his => (hi i his).2.2 hx

end Manifold
