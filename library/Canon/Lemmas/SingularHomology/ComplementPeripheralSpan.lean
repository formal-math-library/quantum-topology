/-
The homology of a complement is carried by punctured neighbourhoods when the space has none.
-/
import Canon.Lemmas.SingularHomology.DoubleMayerVietoris
import Canon.Lemmas.SingularHomology.PairAdditivity

/-!
# Classes of a complement carried by punctured neighbourhoods

Let a space have no homology in degree `k`, let `K i` be finitely many closed sets and `V i`
pairwise disjoint open sets with `K i ⊆ V i`. Then the homology in degree `k` of the complement
of the union of the `K i` is spanned by the images of the homology of the punctured
neighbourhoods `V i \ K i`. This is exactness of the Mayer–Vietoris sequence.

For a link of the three-sphere and `k = 2` it says that the second homology of the complement is
spanned by the tori around the components.
-/

open CategoryTheory AlgebraicTopology Set

namespace SingularHomology

/-- **Punctured neighbourhoods carry the homology of the complement.** -/
theorem iSup_range_subspaceHomologyIncl_sdiff_eq_top {X : Type} [TopologicalSpace X]
    {ι : Type} [Finite ι] (K V : ι → Set X) (hK : ∀ i, IsClosed (K i)) (hV : ∀ i, IsOpen (V i))
    (hKV : ∀ i, K i ⊆ V i) (hd : Pairwise (Function.onFun Disjoint V))
    (hsub : ∀ i, V i \ K i ⊆ (⋃ j, K j)ᶜ) (k : ℕ)
    [Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X))] :
    ⨆ i, LinearMap.range (subspaceHomologyIncl (ModuleCat.of ℤ (ULift.{0} ℤ)) (hsub i) k) =
      ⊤ := by
  classical
  set M := ModuleCat.of ℤ (ULift.{0} ℤ)
  have hQeq : (⋃ j, K j)ᶜ ∩ (⋃ i, V i) = ⋃ i, V i \ K i := by
    refine Set.Subset.antisymm ?_ (iUnion_subset fun i => subset_inter (hsub i)
      (sdiff_subset.trans (subset_iUnion V i)))
    rintro x ⟨hx, hxV⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxV
    exact mem_iUnion.mpr ⟨i, hi, fun h => hx (mem_iUnion.mpr ⟨i, h⟩)⟩
  have hU : (⋃ j, K j)ᶜ ∪ (⋃ i, V i) = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ ⋃ j, K j
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      exact Or.inr (mem_iUnion.mpr ⟨j, hKV j hj⟩)
    · exact Or.inl hx
  have h : IsCoverSquare (⋃ i, V i \ K i) (⋃ j, K j)ᶜ (⋃ i, V i) univ :=
    ⟨(isClosed_iUnion_of_finite hK).isOpen_compl, isOpen_iUnion hV, hQeq, hU⟩
  have : Subsingleton (subspaceHomology M (univ : Set X) k) :=
    (univHomologyEquiv M k).toEquiv.subsingleton
  refine eq_top_iff.mpr fun u _ => ?_
  obtain ⟨z, hz, -⟩ := (h.incl_eq_incl_iff M k u 0).1 (Subsingleton.elim _ _)
  have hdW : Pairwise (Function.onFun Disjoint fun i => V i \ K i) := fun i j hij =>
    (hd hij).mono sdiff_subset sdiff_subset
  have hopen : ∀ i, ∃ O : Set X, IsOpen O ∧ O ∩ ⋃ j, V j \ K j = V i \ K i := fun i =>
    ⟨V i \ K i, (hV i).sdiff (hK i), inter_eq_left.2 (subset_iUnion (fun j => V j \ K j) i)⟩
  obtain ⟨w, hw⟩ := (bijective_toModule_homologyMap_iUnion ℤ (fun i => V i \ K i) hdW hopen k).2 z
  rw [← hz, ← hw]
  clear hw hz
  induction w using DirectSum.induction_on with
  | zero =>
    erw [map_zero]
    exact zero_mem _
  | of i a =>
    refine Submodule.mem_iSup_of_mem i ⟨a, ?_⟩
    rw [← DirectSum.lof_eq_of ℤ, DirectSum.toModule_lof]
    exact (subspaceHomologyIncl_incl M (subset_iUnion (fun j => V j \ K j) i) h.subset_left k
      a).symm
  | add a b ha hb =>
    erw [map_add, map_add]
    exact add_mem ha hb

end SingularHomology
