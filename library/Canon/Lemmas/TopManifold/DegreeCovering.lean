/-
Covering a component off the image of the boundary by a local degree.
-/
import Canon.Lemmas.SingularHomology.ConsistentFamily
import Canon.Lemmas.SingularHomology.LocalMap
import Canon.Lemmas.SingularHomology.RelativeFunctor

/-!
# A map with a nonzero local degree covers

Let `f : M → X` be continuous, `X` a Hausdorff space with charts in a finite-dimensional normed
space, and `z` a relative class of `(M, B)`.  Its image in `H_n(X | y)` is defined for `y` off
`f B`; it is locally constant there, in the sense that the set where it vanishes is open and
closed, and it vanishes off the image of `f`.  If it is nonzero at one point of a preconnected set
that misses `f B`, then `f` maps onto this set.  A point with one preimage near which `f` is an
open embedding is such a point as soon as `z` is nonzero in the local homology at the preimage.

## Main results

* `AlgebraicTopology.relativeHomology.map_compl_singleton_eq_zero_of_notMem_range`: the image
  class vanishes off the image.
* `AlgebraicTopology.relativeHomology.subset_range_of_map_ne_zero`: a set with a point of nonzero
  image class is covered.
* `AlgebraicTopology.relativeHomology.map_ne_zero_of_unique_preimage`: the image class at a point
  with one preimage.
-/

open CategoryTheory Set Topology

universe u v

namespace AlgebraicTopology

variable {R : Type v} [CommRing R] {M X : Type u} [TopologicalSpace M] [TopologicalSpace X]
  {B : Set M} {n : ℕ} (f : C(M, X))

/-- The image of a relative class in the local homology at a point outside the range of the map
is zero. -/
theorem relativeHomology.map_compl_singleton_eq_zero_of_notMem_range {y : X}
    (hy : y ∉ range f) (hB : MapsTo f B ({y}ᶜ : Set X))
    (z : relativeHomology R (univ : Set M) B (subset_univ _) n) :
    (relativeHomology.map R f (subset_univ B) (subset_univ ({y}ᶜ : Set X))
      (mapsTo_univ _ _) hB n).hom z = 0 := by
  have hu : MapsTo f (univ : Set M) ({y}ᶜ : Set X) := fun x _ hx => hy ⟨x, hx⟩
  have := relativeHomology.subsingleton_of_subset (R := R) (Subset.refl (univ : Set M))
    (Subset.refl _) n
  have e := congrArg (fun φ => φ.hom z) (relativeHomology.map_comp R (ContinuousMap.id M) f
    (subset_univ B) (Subset.refl (univ : Set M)) (subset_univ ({y}ᶜ : Set X))
    (mapsTo_univ _ _) (mapsTo_univ _ _) (mapsTo_univ _ _) hu n)
  simp only [ContinuousMap.comp_id, ModuleCat.hom_comp, LinearMap.comp_apply] at e
  rw [e, Subsingleton.elim ((relativeHomology.map R (ContinuousMap.id M) (subset_univ B)
    (Subset.refl (univ : Set M)) (mapsTo_univ _ _) (mapsTo_univ _ _) n).hom z) 0, map_zero]

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A nonzero image class forces surjectivity.** A continuous map covers a preconnected set
that misses the image of `B` if at one of its points a class of `(M, B)` has nonzero image. -/
theorem relativeHomology.subset_range_of_map_ne_zero [T2Space X] {O : Set X}
    (hchart : ∀ y ∈ O, ∃ e : OpenPartialHomeomorph X E, y ∈ e.source)
    (hfB : IsClosed (f '' B)) (hO : IsPreconnected O) (hOB : Disjoint (f '' B) O)
    (z : relativeHomology R (univ : Set M) B (subset_univ _) n) {q : X} (hq : q ∈ O)
    (hB : MapsTo f B ({q}ᶜ : Set X))
    (hz : (relativeHomology.map R f (subset_univ B) (subset_univ ({q}ᶜ : Set X))
      (mapsTo_univ _ _) hB n).hom z ≠ 0) :
    O ⊆ range f := by
  have hmaps : ∀ y ∈ O, MapsTo f B ({y}ᶜ : Set X) := fun y hy b hb h =>
    disjoint_left.1 hOB ⟨b, hb, h⟩ hy
  let c : ∀ y (hy : y ∈ O), homologyAlong R ({y} : Set X) n := fun y hy =>
    (relativeHomology.map R f (subset_univ B) (subset_univ ({y}ᶜ : Set X))
      (mapsTo_univ _ _) (hmaps y hy) n).hom z
  -- near each point the image classes are restrictions of one class along a small ball
  have hloc : ∀ y ∈ O, ∀ᶠ y' in 𝓝 y, ∀ (hy : y ∈ O) (hy' : y' ∈ O),
      (c y' hy' = 0 ↔ c y hy = 0) := by
    intro y hy
    obtain ⟨e, he⟩ := hchart y hy
    obtain ⟨A, hA, hAW, hiso⟩ := homologyAlong.exists_mem_nhds_subset_isIso_restrict R e he
      (hfB.isOpen_compl.mem_nhds fun h => disjoint_left.1 hOB h hy)
    have hBA : MapsTo f B Aᶜ := fun b hb h => hAW h ⟨b, hb, rfl⟩
    let α : homologyAlong R A n := (relativeHomology.map R f (subset_univ B) (subset_univ Aᶜ)
      (mapsTo_univ _ _) hBA n).hom z
    have hc : ∀ y' (hy' : y' ∈ A) (hy'O : y' ∈ O),
        c y' hy'O = (homologyAlong.restrict R (singleton_subset_iff.2 hy') n).hom α := by
      intro y' hy' hy'O
      have e := congrArg (fun φ => φ.hom z) (relativeHomology.map_comp R f (ContinuousMap.id X)
        (subset_univ B) (subset_univ Aᶜ) (subset_univ ({y'}ᶜ : Set X)) (mapsTo_univ _ _) hBA
        (mapsTo_univ _ _) (fun _ hx => compl_subset_compl.2 (singleton_subset_iff.2 hy') hx) n)
      simp only [ContinuousMap.id_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at e
      exact e
    have hzero : ∀ y' (hy' : y' ∈ A) (hy'O : y' ∈ O), c y' hy'O = 0 ↔ α = 0 := by
      intro y' hy' hy'O
      have := hiso y' hy' n
      have hinj : Function.Injective
          (homologyAlong.restrict R (singleton_subset_iff.2 hy') n).hom :=
        (ConcreteCategory.bijective_of_isIso _).1
      rw [hc y' hy' hy'O, ← hinj.eq_iff, map_zero]
    filter_upwards [hA] with y' hy' hy hy'O
    rw [hzero y' hy' hy'O, hzero y (mem_of_mem_nhds hA) hy]
  intro y hy
  by_contra hyr
  have : PreconnectedSpace O := Subtype.preconnectedSpace hO
  have hcl : IsClopen {w : O | c w w.2 = 0} := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro w hw
      filter_upwards [continuous_subtype_val.continuousAt.eventually (hloc w w.2)] with w' hw'
      exact fun h => hw ((hw' w.2 w'.2).1 h)
    · rw [isOpen_iff_mem_nhds]
      intro w hw
      filter_upwards [continuous_subtype_val.continuousAt.eventually (hloc w w.2)] with w' hw'
      exact (hw' w.2 w'.2).2 hw
  have hne : {w : O | c w w.2 = 0}.Nonempty :=
    ⟨⟨y, hy⟩, relativeHomology.map_compl_singleton_eq_zero_of_notMem_range f hyr (hmaps y hy) z⟩
  have hmem : (⟨q, hq⟩ : O) ∈ {w : O | c w w.2 = 0} := by
    rw [hcl.eq_univ hne]
    exact mem_univ _
  exact hz hmem

/-- A class that is nonzero in the local homology at the only preimage `p` of `q`, near which the
map is an open embedding, has nonzero image in the local homology at `q`. -/
theorem relativeHomology.map_ne_zero_of_unique_preimage [T1Space M] [T1Space X] {p : M} {q : X}
    {W : Set M} (hW : IsOpen W) (hpW : p ∈ W) (hfW : IsOpenEmbedding (W.domRestrict f))
    (hpre : f ⁻¹' {q} = {p}) (hpB : MapsTo (ContinuousMap.id M) B ({p}ᶜ : Set M))
    (hB : MapsTo f B ({q}ᶜ : Set X))
    (z : relativeHomology R (univ : Set M) B (subset_univ _) n)
    (hz : (relativeHomology.map R (ContinuousMap.id M) (subset_univ B)
      (subset_univ ({p}ᶜ : Set M)) (mapsTo_univ _ _) hpB n).hom z ≠ 0) :
    (relativeHomology.map R f (subset_univ B) (subset_univ ({q}ᶜ : Set X))
      (mapsTo_univ _ _) hB n).hom z ≠ 0 := by
  obtain rfl : f p = q := (hpre.symm.subset rfl : p ∈ f ⁻¹' {q})
  have hfp : MapsTo f ({p}ᶜ : Set M) ({f p}ᶜ : Set X) := fun x hx h =>
    hx (hpre.subset (show x ∈ f ⁻¹' {f p} from h))
  have e := congrArg (fun φ => φ.hom z) (relativeHomology.map_comp R (ContinuousMap.id M) f
    (subset_univ B) (subset_univ ({p}ᶜ : Set M)) (subset_univ ({f p}ᶜ : Set X))
    (mapsTo_univ _ _) hpB (mapsTo_univ _ _) hfp n)
  simp only [ContinuousMap.comp_id, ModuleCat.hom_comp, LinearMap.comp_apply] at e
  rw [e]
  -- both local homologies are those of the neighbourhood
  let ι : C(W, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hι : IsOpenEmbedding ι := hW.isOpenEmbedding_subtypeVal
  have hm : MapsTo ι ({⟨p, hpW⟩}ᶜ : Set W) ({p}ᶜ : Set M) := fun w hw h => hw (Subtype.ext h)
  obtain ⟨w, hw⟩ := (homologyAlong.bijective_map_singleton_of_isOpenEmbedding R ι hι ⟨p, hpW⟩
    isClosed_singleton hm n).2 ((relativeHomology.map R (ContinuousMap.id M) (subset_univ B)
      (subset_univ ({p}ᶜ : Set M)) (mapsTo_univ _ _) hpB n).hom z)
  have hinj := (homologyAlong.bijective_map_singleton_of_isOpenEmbedding R (f.comp ι) hfW
    (⟨p, hpW⟩ : W) isClosed_singleton
    (fun w' hw' h => hw' (hfW.injective (show f w' = f p from h))) n).1
  intro h0
  apply hz
  rw [← hw] at h0 ⊢
  have e' := congrArg (fun φ => φ.hom w) (relativeHomology.map_comp R ι f
    (subset_univ ({⟨p, hpW⟩}ᶜ : Set W)) (subset_univ ({p}ᶜ : Set M))
    (subset_univ ({f p}ᶜ : Set X)) (mapsTo_univ _ _) hm (mapsTo_univ _ _) hfp n)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e'
  rw [← e'] at h0
  rw [hinj (h0.trans (map_zero _).symm), map_zero]

end AlgebraicTopology
