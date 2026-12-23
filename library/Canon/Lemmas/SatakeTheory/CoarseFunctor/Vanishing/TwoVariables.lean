import Canon.InfinityCat.StableRelativeTensor
import Canon.Lemmas.FurtherTheory.InfinityCat.AdjointGeneration
import Canon.Lemmas.InfinityCat.HoProduct
import Canon.Lemmas.SatakeTheory.Existence.Pairs.MemberSums

/-!
# Functors of two variables on homotopy categories

A map out of the product of two stable infinity-categories gives a functor of two variables on
homotopy categories.  If the map preserves small colimits in each variable, this functor is exact
and preserves coproducts in each variable.

See more: Lurie, *Higher algebra*, Theorem 1.1.2.14.

## Main definitions and results

* `SatakeTheory.StableHomotopy.map₂`: the functor of two variables.
* `SatakeTheory.StableHomotopy.map₂_obj`, `SatakeTheory.StableHomotopy.map₂_flip_obj`: the functors of
  one variable, with the other one fixed.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open SSet.Truncated.HomotopyCategory (BinaryProduct.functor_comp_inverse)

noncomputable section

namespace SatakeTheory

/-- The functor of a pair of maps. -/
theorem mapHomotopyCategory_lift {K A C : SSet.{u}} (f : K ⟶ A) (g : K ⟶ C) :
    mapHomotopyCategory ((truncation 2).map (lift f g)) =
      (mapHomotopyCategory ((truncation 2).map f)).prod'
        (mapHomotopyCategory ((truncation 2).map g)) ⋙ hoPair A C := by
  have h : (mapHomotopyCategory ((truncation 2).map (fst A C))).prod'
      (mapHomotopyCategory ((truncation 2).map (snd A C))) ⋙ hoPair A C = 𝟭 _ :=
    BinaryProduct.functor_comp_inverse ((truncation 2).obj A) ((truncation 2).obj C)
  have e : mapHomotopyCategory ((truncation 2).map (lift f g)) ⋙
      (mapHomotopyCategory ((truncation 2).map (fst A C))).prod'
        (mapHomotopyCategory ((truncation 2).map (snd A C))) =
      (mapHomotopyCategory ((truncation 2).map f)).prod'
        (mapHomotopyCategory ((truncation 2).map g)) :=
    HomotopyCategory.functor_ext (fun _ => rfl) fun x y f =>
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  rw [← e, Functor.assoc, h, Functor.comp_id]

namespace StableHomotopy

variable {A C D : SSet.{u}} (hA : IsStableCategory A) (hC : IsStableCategory C)
  (hD : IsStableCategory D)

/-- The functor of two variables of a map out of a product. -/
def map₂ (T : A ⊗ C ⟶ D) : StableHomotopy hA ⥤ StableHomotopy hC ⥤ StableHomotopy hD :=
  Functor.curry.obj (hoPair A C ⋙ mapHomotopyCategory ((truncation 2).map T))

variable {hA hC hD} (T : A ⊗ C ⟶ D)

/-- The first variable is fixed. -/
theorem map₂_obj (a : A _⦋0⦌) :
    (map₂ hA hC hD T).obj (hoObj a) = map hC hD (lift (SSet.const a) (𝟙 C) ≫ T) := by
  have h : map hC hD (lift (SSet.const a) (𝟙 C) ≫ T) =
      mapHomotopyCategory ((truncation 2).map (lift (SSet.const a) (𝟙 C))) ⋙
        mapHomotopyCategory ((truncation 2).map T) :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)
  have h' : mapHomotopyCategory ((truncation 2).map (𝟙 C)) = 𝟭 _ :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_id C)
  rw [h, mapHomotopyCategory_lift, mapHomotopyCategory_const, h']
  rfl

/-- The second variable is fixed. -/
theorem map₂_flip_obj (c : C _⦋0⦌) :
    (map₂ hA hC hD T).flip.obj (hoObj c) = map hA hD (lift (𝟙 A) (SSet.const c) ≫ T) := by
  have h : map hA hD (lift (𝟙 A) (SSet.const c) ≫ T) =
      mapHomotopyCategory ((truncation 2).map (lift (𝟙 A) (SSet.const c))) ⋙
        mapHomotopyCategory ((truncation 2).map T) :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)
  have h' : mapHomotopyCategory ((truncation 2).map (𝟙 A)) = 𝟭 _ :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_id A)
  rw [h, mapHomotopyCategory_lift, mapHomotopyCategory_const, h']
  rfl

/-- The functor of two variables of a composite. -/
theorem map₂_comp {E : SSet.{u}} {hE : IsStableCategory E} (G : D ⟶ E) :
    map₂ hA hC hE (T ≫ G) =
      map₂ hA hC hD T ⋙ (Functor.whiskeringRight _ _ _).obj (map hD hE G) := by
  have h : mapHomotopyCategory ((truncation 2).map (T ≫ G)) =
      mapHomotopyCategory ((truncation 2).map T) ⋙ mapHomotopyCategory ((truncation 2).map G) :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_comp T G)
  rw [map₂, h]
  rfl

/-- A functor before the second variable. -/
theorem map₂_whiskerLeft {E : SSet.{u}} {hE : IsStableCategory E} (g : E ⟶ C) :
    map₂ hA hE hD (A ◁ g ≫ T) =
      map₂ hA hC hD T ⋙ (Functor.whiskeringLeft _ _ _).obj (map hE hC g) := by
  have h : mapHomotopyCategory ((truncation 2).map (A ◁ g ≫ T)) =
      mapHomotopyCategory ((truncation 2).map (𝟙 A ⊗ₘ g)) ⋙
        mapHomotopyCategory ((truncation 2).map T) := by
    rw [id_tensorHom]
    exact congrArg Cat.Hom.toFunctor (hoFunctor.map_comp (A ◁ g) T)
  have h' : mapHomotopyCategory ((truncation 2).map (𝟙 A)) = 𝟭 _ :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_id A)
  have e : hoPair A E ⋙ mapHomotopyCategory ((truncation 2).map (A ◁ g ≫ T)) =
      ((𝟭 _).prod (mapHomotopyCategory ((truncation 2).map g)) ⋙ hoPair A C) ⋙
        mapHomotopyCategory ((truncation 2).map T) := by
    rw [h, ← Functor.assoc, ← prod_comp_hoPair, h']
  exact congrArg Functor.curry.obj e

variable {T} in
/-- Equivalent functors of two variables are isomorphic on homotopy categories. -/
theorem nonempty_map₂_iso {T' : A ⊗ C ⟶ D} (h : AreNaturallyEquivalent T T') :
    Nonempty (map₂ hA hC hD T ≅ map₂ hA hC hD T') := by
  have := hA.quasicategory
  have := hC.quasicategory
  have := hD.quasicategory
  have := quasicategory_tensorObj A C
  obtain ⟨i⟩ := h.nonempty_iso_hoFunctor
  exact ⟨Functor.curry.mapIso (Functor.isoWhiskerLeft (hoPair A C) i)⟩

section Colimits

variable [UnivLE.{w, u}] {T} (hT : PreservesColimitsInEachVariable.{w} T)

include hT

/-- The functor is triangulated in the second variable. -/
theorem exists_isTriangulated_map₂_obj (X : StableHomotopy hA) :
    ∃ _ : ((map₂ hA hC hD T).obj X).CommShift ℤ, ((map₂ hA hC hD T).obj X).IsTriangulated := by
  obtain ⟨a, rfl⟩ := HomotopyCategory.mk_surjective X
  exact map₂_obj (hA := hA) (hC := hC) (hD := hD) T a ▸ exists_isTriangulated_map (hT.2 a)

/-- The functor is triangulated in the first variable. -/
theorem exists_isTriangulated_map₂_flip_obj (X : StableHomotopy hC) :
    ∃ _ : ((map₂ hA hC hD T).flip.obj X).CommShift ℤ,
      ((map₂ hA hC hD T).flip.obj X).IsTriangulated := by
  obtain ⟨c, rfl⟩ := HomotopyCategory.mk_surjective X
  exact map₂_flip_obj (hA := hA) (hC := hC) (hD := hD) T c ▸ exists_isTriangulated_map (hT.1 c)

/-- The functor preserves coproducts in the first variable. -/
theorem preservesCoproducts_map₂_flip_obj (h : SSet.IsCocomplete.{w} A) (X : StableHomotopy hC)
    (J : Type w) :
    Limits.PreservesColimitsOfShape (Discrete J) ((map₂ hA hC hD T).flip.obj X) := by
  obtain ⟨c, rfl⟩ := HomotopyCategory.mk_surjective X
  exact map₂_flip_obj (hA := hA) (hC := hC) (hD := hD) T c ▸
    FurtherTheory.StableHomotopy.preservesCoproducts h (hT.1 c) J

end Colimits

end StableHomotopy

end SatakeTheory

end
