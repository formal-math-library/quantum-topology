import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Shift.Basic

/-!
# Maps in one degree

The maps from a shift of an object are the maps from the object in the opposite degree.  So
isomorphisms of the maps from shifts of two objects are isomorphisms of the maps in one degree.

## Main definition and result

* `SatakeTheory.MainEquivalence.coyonedaShiftIso`: the maps from a shift.
* `SatakeTheory.MainEquivalence.exists_shiftedValueIso`: the isomorphisms in one degree.
-/

universe w

open CategoryTheory Opposite

namespace SatakeTheory.MainEquivalence

/-- The maps from a shift of an object are the maps from the object in the opposite degree. -/
def coyonedaShiftIso {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] {X I : C} {i : ℤ} (s : I ≅ X⟦-i⟧) :
    preadditiveCoyoneda.obj (op I) ≅ shiftFunctor C i ⋙ preadditiveCoyoneda.obj (op X) :=
  let a : shiftFunctor C (-i) ⊣ shiftFunctor C i :=
    (shiftEquiv' C (-i) i (neg_add_cancel i)).toAdjunction
  preadditiveCoyoneda.mapIso s.symm.op ≪≫
    NatIso.ofComponents (fun Y => (a.homAddEquiv X Y).toAddCommGrpIso) fun f => by
      ext g
      exact a.homEquiv_naturality_right g f

/-- **Isomorphisms of maps in one degree**, from those of the maps from a shift. -/
theorem exists_shiftedValueIso {C D 𝒮 𝒥 : Type*} [Category.{w} C] [Preadditive C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Category.{w} D] [Preadditive D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Category* 𝒮] {G₀ G : 𝒮 ⥤ C} (r : G₀ ≅ G)
    {G' : 𝒮 ⥤ D} {X I : C} {X' I' : D} {i : ℤ} (s : I ≅ X⟦-i⟧) (s' : I' ≅ X'⟦-i⟧) {N : 𝒥 → 𝒮}
    (θ : ∀ j, (I' ⟶ G'.obj (N j)) ≃+ (I ⟶ G₀.obj (N j))) :
    let F := G ⋙ shiftFunctor C i ⋙ preadditiveCoyoneda.obj (op X)
    let F' := G' ⋙ shiftFunctor D i ⋙ preadditiveCoyoneda.obj (op X')
    ∃ φ : ∀ j, F.obj (N j) ≅ F'.obj (N j), ∀ {j j'} (f : N j ⟶ N j'),
      (∀ x, θ j' (x ≫ G'.map f) = θ j x ≫ G₀.map f) →
        F.map f ≫ (φ j').hom = (φ j).hom ≫ F'.map f := by
  intro F F'
  let t : F ≅ G₀ ⋙ preadditiveCoyoneda.obj (op I) :=
    Functor.isoWhiskerLeft G (coyonedaShiftIso s).symm ≪≫ Functor.isoWhiskerRight r.symm _
  let t' : G' ⋙ preadditiveCoyoneda.obj (op I') ≅ F' :=
    Functor.isoWhiskerLeft G' (coyonedaShiftIso s')
  let v (j) : (G₀ ⋙ preadditiveCoyoneda.obj (op I)).obj (N j) ≅
      (G' ⋙ preadditiveCoyoneda.obj (op I')).obj (N j) := (θ j).toAddCommGrpIso.symm
  refine ⟨fun j => t.app _ ≪≫ v j ≪≫ t'.app _, fun {j j'} f h => ?_⟩
  have h' : (G₀ ⋙ preadditiveCoyoneda.obj (op I)).map f ≫ (v j').hom =
      (v j).hom ≫ (G' ⋙ preadditiveCoyoneda.obj (op I')).map f := by
    rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq]
    exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => (h x).symm)
  change F.map f ≫ t.hom.app _ ≫ (v j').hom ≫ t'.hom.app _ =
    (t.hom.app _ ≫ (v j).hom ≫ t'.hom.app _) ≫ F'.map f
  rw [t.hom.naturality_assoc, Functor.comp_map, reassoc_of% h', ← Functor.comp_map,
    t'.hom.naturality, Category.assoc, Category.assoc]

end SatakeTheory.MainEquivalence
