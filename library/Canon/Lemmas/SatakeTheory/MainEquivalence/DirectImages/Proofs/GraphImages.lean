import Canon.Lemmas.SatakeTheory.MainEquivalence.DirectImages.Proofs.CompositeImages
import Canon.Lemmas.SatakeTheory.MainEquivalence.DirectImages.Proofs.FiniteGenerators
import Canon.Lemmas.SatakeTheory.MainEquivalence.Finiteness.Proofs.RowActions
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.FiniteBaseChange

/-!
# Values at graphs

The direct image of the structure sheaf of an affine family in a prestack is the direct image of
that of its graph.

## Main result

* `SatakeTheory.MainEquivalence.AffineFamily.finite_value_of_graph`
-/

universe u

open CategoryTheory SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence.AffineFamily

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k)) {Y : Prestack k} {R : Type u} [CommRing R]
  [Algebra k R] (F : AffineFamily Y R) {D : Type*} [Category* D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] {e : StableHomotopy (isStableCategory_qcoh Y) ⥤ D}
  [e.Additive]

/-- **Values at a family are finitely generated** if those at its graph are. -/
theorem finite_value_of_graph (G : DirectImage (prod.lift (𝟙 F.base) F.map))
    {T : StableHomotopy (isStableCategory_qcoh (prod F.base Y)) ⥤
      StableHomotopy (isStableCategory_qcoh Y)} (adj : hoPull (prod.snd F.base Y) ⊣ T) {i : ℤ}
    (h : HasFiniteArrows (e.obj (unitObject Y)) fun r =>
      (e.map (T.map (prodFunctions hm F.functions.toAlgHom G.sheaf r).asHom))⟦i⟧' ) :
    Module.Finite R (F.Value e i) := by
  let P : DirectImage F.map := G.push (Prestack.prod.lift_snd _ _) adj
  let θ : T.obj G.sheaf ≅ F.push.obj (unitObject F.base) := P.iso (.ofAdjunction F.adj)
  have hθ (r : R) : T.map (prodFunctions hm F.functions.toAlgHom G.sheaf r).asHom ≫ θ.hom =
      θ.hom ≫ F.push.map (F.functions r).asHom := by
    have h₁ : prodFunctions hm F.functions.toAlgHom G.sheaf r = G.scalar (F.functions r) := by
      rw [prodFunctions_sheaf, show prod.lift (𝟙 F.base) F.map ≫ prod.fst F.base Y = 𝟙 _ from
        Prestack.prod.lift_fst _ _, pullFunction_id]
      rfl
    have h₂ := P.scalar_comp_iso_hom (.ofAdjunction F.adj) (F.functions r)
    rw [DirectImage.scalar_push, DirectImage.scalar_ofAdjunction] at h₂
    rwa [h₁]
  let j := (shiftFunctor D i).mapIso (e.mapIso θ)
  have hj (r : R) : (e.map (T.map (prodFunctions hm F.functions.toAlgHom G.sheaf r).asHom))⟦i⟧' ≫
      j.hom = j.hom ≫ (e.map (F.push.map (F.functions r).asHom))⟦i⟧' := by
    simp [j, ← Functor.map_comp, hθ]
  obtain ⟨n, g, hg⟩ := h
  refine finite_value_iff.2 ⟨n, fun l => g l ≫ j.hom, fun φ => ?_⟩
  obtain ⟨r, hr⟩ := hg (φ ≫ j.inv)
  refine ⟨r, ((Iso.comp_inv_eq j).1 hr).trans ?_⟩
  simp only [Preadditive.sum_comp, Category.assoc, hj]

end SatakeTheory.MainEquivalence.AffineFamily
