/-
Smooth functions as sums of functions with small supports.
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Functions with small supports

A smooth function with compact support is a sum of smooth functions with small supports. So what is
true for functions with small supports, and for sums, is true for the function.

## Main results

* `Manifold.induction_on_tsupport`: this way of proof.
* `tsupport_mul_subset_prod`: products of functions of two variables.
* `OpenPartialHomeomorph.tsupport_indicator_subset`: functions with supports in a chart.
-/

open Set Topology
open scoped ContDiff Manifold

/-- The support of the product of functions of two variables. -/
theorem tsupport_mul_subset_prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → ℝ) (g : Y → ℝ) :
    tsupport (fun x : X × Y => f x.1 * g x.2) ⊆ tsupport f ×ˢ tsupport g :=
  closure_minimal (fun _ hx => ⟨subset_tsupport f (left_ne_zero_of_mul hx),
    subset_tsupport g (right_ne_zero_of_mul hx)⟩) ((isClosed_tsupport f).prod (isClosed_tsupport g))

/-- A function with compact support in the target of a chart, as a function of the source. -/
theorem OpenPartialHomeomorph.tsupport_indicator_subset {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space X] [Zero Z] (e : OpenPartialHomeomorph X Y) {f : Y → Z}
    (hc : HasCompactSupport f) (hf : tsupport f ⊆ e.target) :
    HasCompactSupport (e.source.indicator (f ∘ e)) ∧
      tsupport (e.source.indicator (f ∘ e)) ⊆ e.symm '' tsupport f := by
  have h1 : IsCompact (e.symm '' tsupport f) :=
    hc.isCompact.image_of_continuousOn (e.continuousOn_symm.mono hf)
  have h2 (x : X) (hx : x ∉ e.symm '' tsupport f) : e.source.indicator (f ∘ e) x = 0 :=
    indicator_apply_eq_zero.2 fun hxe => image_eq_zero_of_notMem_tsupport (f := f) fun h =>
      hx ⟨e x, h, e.left_inv hxe⟩
  exact ⟨.intro h1 h2, closure_minimal (fun x hx => by_contra fun h => hx (h2 x h)) h1.isClosed⟩

namespace Manifold

/-- **From small supports to compact supports.** -/
theorem induction_on_tsupport {E H X F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X] [SigmaCompactSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : X → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) (hc : HasCompactSupport f)
    {p : (X → F) → Prop} (h0 : p 0) (hadd : ∀ g h, p g → p h → p (g + h))
    (hp : ∀ x ∈ tsupport f, ∃ U ∈ 𝓝 x, ∀ g : X → F, ContMDiff I 𝓘(ℝ, F) ∞ g →
      tsupport g ⊆ U ∩ tsupport f → p g) : p f := by
  choose! U hU h1 using hp
  obtain ⟨t, ht⟩ := hc.isCompact.elim_nhds_subcover' (fun x _ => interior (U x)) fun x hx =>
    interior_mem_nhds.2 (hU x hx)
  obtain ⟨φ, hφ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I (isClosed_tsupport f)
    (fun x : t => interior (U x)) (fun _ => isOpen_interior) (ht.trans (iUnion₂_subset fun i hi =>
      subset_iUnion (fun x : t => interior (U x)) ⟨i, hi⟩))
  have h2 : f = ∑ i, fun x => φ i x • f x := by
    funext x
    rw [Finset.sum_apply, ← Finset.sum_smul]
    by_cases hx : x ∈ tsupport f
    · have h3 := φ.sum_eq_one hx
      rw [finsum_eq_sum_of_fintype] at h3
      rw [h3, one_smul]
    · rw [image_eq_zero_of_notMem_tsupport hx, smul_zero]
  rw [h2]
  refine Finset.sum_induction _ p hadd h0 fun i _ => h1 i i.1.2 _ ((φ i).contMDiff.smul hf) ?_
  exact subset_inter (((tsupport_smul_subset_left _ f).trans (hφ i)).trans interior_subset)
    (tsupport_smul_subset_right (φ i) f)

end Manifold
