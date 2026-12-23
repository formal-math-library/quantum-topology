import Canon.Lemmas.SSet.Subtraction

/-!
# Composition on homotopy classes

Composition with a map of simplicial sets acts on homotopy classes of maps.  The action of a weak
equivalence between Kan complexes is bijective, and lifting to a larger universe does not change
the actions that are bijective.

## Main results

* `SSet.bijective_postcomp_of_isWeakEquivalence`: weak equivalences.
* `SSet.bijective_postcomp_ulift`: the larger universe, for classes of maps from boundaries.
-/

universe v u

open CategoryTheory Simplicial HigherCat

noncomputable section

namespace SSet

variable {K L X Y Z : SSet.{u}}

/-- Composition with a composite. -/
theorem postcomp_comp_eq (f : X ⟶ Y) (g : Y ⟶ Z) :
    HomotopyClass.postcomp K (f ≫ g) = HomotopyClass.postcomp K g ∘ HomotopyClass.postcomp K f :=
  funext fun c => by
    obtain ⟨k, rfl⟩ := HomotopyClass.mk_surjective c
    simp

/-- Weak equivalences of Kan complexes are bijective on classes. -/
theorem bijective_postcomp_of_isWeakEquivalence [KanComplex X] [KanComplex Y] {f : X ⟶ Y}
    (hf : HigherCat.IsWeakEquivalence f) : Function.Bijective (HomotopyClass.postcomp K f) := by
  obtain ⟨g, hfg, hgf⟩ := hf.exists_homotopyInverse
  refine Function.bijective_iff_has_inverse.2 ⟨HomotopyClass.postcomp K g, fun c => ?_, fun c => ?_⟩
  · obtain ⟨k, rfl⟩ := HomotopyClass.mk_surjective c
    simpa using HomotopyClass.mk_comp_congr_right k hfg
  · obtain ⟨k, rfl⟩ := HomotopyClass.mk_surjective c
    simpa using HomotopyClass.mk_comp_congr_right k hgf

/-- In a square with weak equivalences the two actions are bijective together. -/
theorem bijective_postcomp_of_square {X' Y' : SSet.{u}} [KanComplex X] [KanComplex Y]
    [KanComplex X'] [KanComplex Y'] {f : X ⟶ Y} {f' : X' ⟶ Y'} {a : X ⟶ X'} {b : Y ⟶ Y'}
    (w : a ≫ f' = f ≫ b) (ha : HigherCat.IsWeakEquivalence a) (hb : HigherCat.IsWeakEquivalence b) :
    Function.Bijective (HomotopyClass.postcomp K f) ↔
      Function.Bijective (HomotopyClass.postcomp K f') := by
  have ha' := bijective_postcomp_of_isWeakEquivalence (K := K) ha
  have hb' := bijective_postcomp_of_isWeakEquivalence (K := K) hb
  have e := congrArg (HomotopyClass.postcomp K) w
  rw [postcomp_comp_eq, postcomp_comp_eq] at e
  rw [← Function.Bijective.of_comp_iff' hb' (HomotopyClass.postcomp K f), ← e,
    Function.Bijective.of_comp_iff _ ha']

/-- Classes of maps from isomorphic simplicial sets. -/
theorem bijective_postcomp_congr (e : K ≅ L) {f : X ⟶ Y}
    (h : Function.Bijective (HomotopyClass.postcomp K f)) :
    Function.Bijective (HomotopyClass.postcomp L f) := by
  have he (Z : SSet.{u}) : Function.Bijective (HomotopyClass.precomp e.hom Z) :=
    HomotopyClass.precomp_bijective_of_homotopyInverse e.hom e.inv
      (congrArg HomotopyClass.mk e.hom_inv_id) (congrArg HomotopyClass.mk e.inv_hom_id) Z
  have w : HomotopyClass.postcomp K f ∘ HomotopyClass.precomp e.hom X =
      HomotopyClass.precomp e.hom Y ∘ HomotopyClass.postcomp L f := funext fun c => by
    obtain ⟨k, rfl⟩ := HomotopyClass.mk_surjective c
    simp
  rw [← Function.Bijective.of_comp_iff' (he Y), ← w]
  exact h.comp (he X)

/-- Actions on classes in a larger universe. -/
theorem bijective_postcomp_uliftFunctor_map {f : X ⟶ Y}
    (h : Function.Bijective (HomotopyClass.postcomp K f)) :
    Function.Bijective
      (HomotopyClass.postcomp (uliftFunctor.{v}.obj K) (uliftFunctor.{v}.map f)) := by
  have key : ∀ {Z : SSet.{u}} (a b : K ⟶ Z),
      HomotopyClass.mk (uliftFunctor.{v}.map a) = HomotopyClass.mk (uliftFunctor.{v}.map b) ↔
        HomotopyClass.mk a = HomotopyClass.mk b := fun a b =>
    HomotopyClass.mk_eq_mk_iff.trans ((Ulift.eqvGen_homotopy_map_iff.{v} a b).trans
      HomotopyClass.mk_eq_mk_iff.symm)
  have surj : ∀ {Z : SSet.{u}}
      (c : HomotopyClass (uliftFunctor.{v}.obj K) (uliftFunctor.{v}.obj Z)), ∃ a : K ⟶ Z,
        HomotopyClass.mk (uliftFunctor.{v}.map a) = c := fun c => by
    obtain ⟨a, rfl⟩ := HomotopyClass.mk_surjective c
    exact ⟨Ulift.fullyFaithful.preimage a, congrArg HomotopyClass.mk
      (Ulift.fullyFaithful.map_preimage a)⟩
  refine ⟨fun c d hcd => ?_, fun d => ?_⟩
  · obtain ⟨a, rfl⟩ := surj c
    obtain ⟨b, rfl⟩ := surj d
    rw [HomotopyClass.postcomp_mk, HomotopyClass.postcomp_mk, ← Functor.map_comp,
      ← Functor.map_comp, key] at hcd
    exact (key a b).2 (h.1 hcd)
  · obtain ⟨b, rfl⟩ := surj d
    obtain ⟨c, hc⟩ := h.2 (HomotopyClass.mk b)
    obtain ⟨a, rfl⟩ := HomotopyClass.mk_surjective c
    refine ⟨HomotopyClass.mk (uliftFunctor.{v}.map a), ?_⟩
    rw [HomotopyClass.postcomp_mk, ← Functor.map_comp, key]
    exact hc

/-- **Actions on classes of maps from boundaries in a larger universe.** -/
theorem bijective_postcomp_ulift {f : X ⟶ Y} {i : ℕ}
    (h : Function.Bijective (HomotopyClass.postcomp (∂Δ[i] : SSet.{u}) f)) :
    Function.Bijective (HomotopyClass.postcomp (∂Δ[i] : SSet.{max u v}) (uliftFunctor.{v}.map f)) :=
  bijective_postcomp_congr (Arrow.leftFunc.mapIso (Ulift.boundaryArrowIso.{v} i))
    (bijective_postcomp_uliftFunctor_map h)

end SSet
end
