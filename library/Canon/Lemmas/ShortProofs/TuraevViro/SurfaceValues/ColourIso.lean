/-
The values of surfaces at isomorphic colours.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.BandColours
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.Closure

/-!
# Values at isomorphic colours

Isomorphisms of the colours of the discs of a triangulated surface give an isomorphism of the
images of the operators of the cylinders.

## Main results

* `ShortProofs.TuraevViroExtended.nonempty_range_equiv_of_colourIso`: the isomorphism.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat StringNet TuraevViro TuraevViro.Excision

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- **Isomorphic colours give isomorphic values.** -/
theorem nonempty_range_equiv_of_colourIso {n : ℕ} {ι : Type}
    {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
    (S : DiscClosure K P v)
    (r : {r : TensorCat.SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    {Y Y' : ι → Center C} (a : ∀ j, Y j ≅ Y' j) :
    Nonempty (LinearMap.range (S.projector k Y r) ≃ₗ[k] LinearMap.range (S.projector k Y' r)) := by
  have key : ∀ {Y Y' : ι → Center C} (g : ∀ j, Y j ⟶ Y' j) (g' : ∀ j, Y' j ⟶ Y j),
      (∀ j, g j ≫ g' j = 𝟙 (Y j)) → ∀ x, S.colourMap k g' (S.colourMap k g x) = x := by
    intro Y Y' g g' hg x
    rw [colourMap_eq, colourMap_eq]
    refine LinearMap.congr_fun (extendedStateSpaceMap_comp_eq_id k S.toMap S.orientation S.base _ _
      fun f W => ?_) x
    cases f with
    | inl t => exact Category.comp_id _
    | inr j =>
      show (g j).f ▷ W ≫ (g' j).f ▷ W = 𝟙 _
      rw [← comp_whiskerRight, ← Center.comp_f, hg, Center.id_f, id_whiskerRight]
  exact ⟨{
    toFun x := ⟨S.colourMap k (fun j => (a j).hom) x.1,
      colourMap_mem_range_projector k S r _ x.2⟩
    map_add' x y := Subtype.ext (map_add (S.colourMap k fun j => (a j).hom) x.1 y.1)
    map_smul' c x := Subtype.ext (map_smul (S.colourMap k fun j => (a j).hom) c x.1)
    invFun x := ⟨S.colourMap k (fun j => (a j).inv) x.1,
      colourMap_mem_range_projector k S r _ x.2⟩
    left_inv x := Subtype.ext (key _ _ (fun j => (a j).hom_inv_id) x.1)
    right_inv x := Subtype.ext (key _ _ (fun j => (a j).inv_hom_id) x.1) }⟩

end ShortProofs.TuraevViroExtended

end
