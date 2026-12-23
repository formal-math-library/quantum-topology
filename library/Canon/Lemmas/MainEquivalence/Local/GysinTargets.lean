import Canon.Lemmas.MainEquivalence.Local.GysinValues
import Canon.Lemmas.SatakeTheory.Unique.OneLabelUnique

/-!
# The targets of Gysin maps

The object on the diagonal of two labels with the second shift of a value of a functor of one label
is known up to isomorphism, and it can be chosen as an additive functor of the value.  So, if all
maps from an object to these objects for simple values go through an arrow, all maps to them do.

## Main results

* `SatakeTheory.MainEquivalence.IsDiagonal.mem_of_isCoaisle`: bounds of objects on the diagonal.
* `SatakeTheory.MainEquivalence.exists_gysinFunctor`: the functor.
* `SatakeTheory.MainEquivalence.IsGysinValue.nonempty_iso`: uniqueness.
* `SatakeTheory.MainEquivalence.IsGysinValue.surjective_comp_of_simple`: simple objects suffice.
-/

universe w v₁ u₁ v₂ u₂ v v' u u' z

open CategoryTheory Limits MonoidalCategory Pretriangulated InfinityCat LanglandsStatement
  FactorisationOperad SatakeTheory.OneLabelFunctor TensorCat
open LanglandsTheory.UnitAssociative (steps)

namespace SatakeTheory

namespace Stratification.Realisation

variable {O : Type u} [Category.{v} O] {𝒯 : O → Type u'} [∀ X, Category.{v'} (𝒯 X)]
  [∀ X, HasZeroObject (𝒯 X)] [∀ X, HasShift (𝒯 X) ℤ] [∀ X, Preadditive (𝒯 X)]
  [∀ X (n : ℤ), (shiftFunctor (𝒯 X) n).Additive] [∀ X, Pretriangulated (𝒯 X)]
  {𝒳 : Type u₂} [Category.{v₂} 𝒳] {S : Stratification 𝒯} {P : 𝒳 ⥤ O} (M : S.Realisation P) (X : O)

/-- The inclusion of a fibre, with values in the category of objects over one object. -/
@[reducible] def toFiber : 𝒯 X ⥤ P.Fiber X where
  obj A := ⟨(M.incl X).obj A, M.obj_incl A⟩
  map φ := ⟨(M.incl X).map φ, M.isHomLift φ⟩
  map_id A := Subtype.ext ((M.incl X).map_id A)
  map_comp φ ψ := Subtype.ext ((M.incl X).map_comp φ ψ)

/-- It is an equivalence. -/
theorem isEquivalence_toFiber : (M.toFiber X).IsEquivalence where
  faithful := ⟨fun {A B φ ψ} h =>
    (M.existsUnique_map _ (M.isHomLift ψ)).unique (congrArg Subtype.val h) rfl⟩
  full := ⟨fun {A B} ψ => (M.existsUnique_map ψ.1 ψ.2).exists.imp fun _ h => Subtype.ext h⟩
  essSurj := ⟨fun x => by
    obtain ⟨A, φ, hφ⟩ := M.exists_iso x.1 x.2
    exact ⟨A, ⟨⟨⟨φ.inv, IsHomLift.lift_id_inv P X φ⟩, ⟨φ.hom, hφ⟩, Subtype.ext φ.inv_hom_id,
      Subtype.ext φ.hom_inv_id⟩⟩⟩⟩

end Stratification.Realisation

namespace MainEquivalence

variable {𝒯 : FactorisationOperad.{w} → Type u} [∀ X, Category.{v} (𝒯 X)]
  [∀ X, HasZeroObject (𝒯 X)] [∀ X, HasShift (𝒯 X) ℤ] [∀ X, Preadditive (𝒯 X)]
  [∀ X (n : ℤ), (shiftFunctor (𝒯 X) n).Additive] [∀ X, Pretriangulated (𝒯 X)]
  {T : ∀ {X Y : FactorisationOperad.{w}}, (X ⟶ Y) → 𝒯 X ⥤ 𝒯 Y}

/-- Objects supported on the diagonal are isomorphic when their values there are. -/
theorem IsDiagonal.nonempty_iso (h : HasColourStrata T) {G G' : 𝒯 (single twoLabels)}
    (hG : IsDiagonal T G) (hG' : IsDiagonal T G')
    (e : (T (mergeLabels 1)).obj G ≅ (T (mergeLabels 1)).obj G') : Nonempty (G ≅ G') := by
  obtain ⟨φ, hφ⟩ := (hG.bijective_map h G').2 e.hom
  obtain ⟨ψ, hψ⟩ := (hG'.bijective_map h G).2 e.inv
  exact ⟨⟨φ, ψ, (hG.bijective_map h G).1 (by simp [hφ, hψ]),
    (hG'.bijective_map h G').1 (by simp [hφ, hψ])⟩⟩

/-- Inverse shifts of objects supported on the diagonal. -/
theorem IsDiagonal.negShift (h : HasColourStrata T) {N : 𝒯 (single twoLabels)}
    (hN : IsDiagonal T N) : IsDiagonal T (N⟦(-1 : ℤ)⟧) := fun hr hC => by
  obtain ⟨i⟩ := (h.isExact hr.toIsUnaryMap).nonempty_negShiftIso N
  exact ((shiftFunctor _ (-1 : ℤ)).map_isZero (hN hr hC)).of_iso i

/-- Objects supported on the diagonal belong to a class that is determined by the strata if the
inverse shifts of their values do. -/
theorem IsDiagonal.mem_of_isCoaisle (h : HasColourStrata T) {𝒞 : ∀ X, ObjectProperty (𝒯 X)}
    (h𝒞 : IsCoaisle T 𝒞) {N : 𝒯 (single twoLabels)} (hN : IsDiagonal T N) {B : 𝒯 (steps 1)}
    (hB : 𝒞 _ B) (e : (T (mergeLabels 1)).obj N ≅ B⟦(1 : ℤ)⟧) : 𝒞 _ N := by
  have hm := restrictsTo_mergeLabels_one.{w}
  obtain ⟨i⟩ := (h.isExact hm.toIsUnaryMap).nonempty_negShiftIso N
  exact h𝒞.of_iso (shiftNegShift N (1 : ℤ)) (h𝒞.of_diagonal (a := (0 : Fin 1))
    (fun _ => Subsingleton.elim (α := Fin 1) _ _) trivial (show (0 : Fin 2) ≠ 1 by decide) hm
      (hN.negShift h) (h𝒞.of_iso ((shiftShiftNeg B (1 : ℤ)).symm ≪≫
        (shiftFunctor _ (-1 : ℤ)).mapIso e.symm ≪≫ i.symm) hB))

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
  {P : 𝒳 ⥤ FactorisationOperad.{w}} {F : OneLabelFunctor C P} {h : HasColourStrata T}
  {M : h.stratification.Realisation P}

/-- **The target of a Gysin map** is known up to isomorphism. -/
theorem IsGysinValue.nonempty_iso {V W : C} (e : V ≅ W) {N N' : 𝒯 (single twoLabels)}
    (hN : IsGysinValue F M V N) (hN' : IsGysinValue F M W N') : Nonempty (N ≅ N') := by
  obtain ⟨hN, A, i, hi, ⟨a⟩⟩ := hN
  obtain ⟨hN', A', i', hi', ⟨a'⟩⟩ := hN'
  have := M.isEquivalence_toFiber (steps 1)
  have key {V : C} {A : 𝒯 (steps 1)} (i : F.toFunctor.obj V ≅ (M.incl _).obj A)
      (hi : P.IsHomLift (𝟙 (steps 1)) i.hom) : Nonempty (F.toFiber.obj V ≅ (M.toFiber _).obj A) :=
    ⟨⟨⟨i.hom, hi⟩, ⟨i.inv, IsHomLift.lift_id_inv P _ i⟩, Subtype.ext i.hom_inv_id,
      Subtype.ext i.inv_hom_id⟩⟩
  obtain ⟨i₁⟩ := key i hi
  obtain ⟨i₂⟩ := key i' hi'
  exact hN.nonempty_iso h hN' (a ≪≫ (shiftFunctor _ (2 : ℤ)).mapIso
    ((M.toFiber _).preimageIso (i₁.symm ≪≫ F.toFiber.mapIso e ≪≫ i₂)) ≪≫ a'.symm)

variable [Preadditive C]

variable (F M) in
/-- **The targets of Gysin maps** are the values of an additive functor. -/
theorem exists_gysinFunctor [HasZeroObject C] [HasBinaryBiproducts C]
    [PreservesFiniteCoproducts F.toFiber] :
    ∃ G : C ⥤ 𝒯 (single twoLabels), G.Additive ∧ ∀ V, IsGysinValue F M V (G.obj V) := by
  have := M.isEquivalence_toFiber (steps 1)
  let A : C ⥤ 𝒯 (steps 1) := F.toFiber ⋙ (M.toFiber (steps 1)).inv
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts A
  have : A.Additive := A.additive_of_preservesBinaryBiproducts
  obtain ⟨L, adj, hL, hu, hd⟩ := exists_diagonalFunctor h
  let i (V : C) : F.toFiber.obj V ≅ (M.toFiber _).obj (A.obj V) :=
    ((M.toFiber (steps 1)).asEquivalence.counitIso.app (F.toFiber.obj V)).symm
  exact ⟨A ⋙ shiftFunctor _ (2 : ℤ) ⋙ L, inferInstance, fun V => ⟨hd _, A.obj V,
    Functor.Fiber.fiberInclusion.mapIso (i V), (i V).hom.2, ⟨(asIso (adj.unit.app _)).symm⟩⟩⟩

/-- **Simple objects suffice**: if all maps to the targets of Gysin maps for simple objects go
through an arrow, so do those for all objects. -/
theorem IsGysinValue.surjective_comp_of_simple (k : Type z) [Field k] [Linear k C]
    [IsLocallyFinite k C] [IsSemisimple C] [PreservesFiniteCoproducts F.toFiber]
    {J J₁ : 𝒯 (single twoLabels)} {t : J ⟶ J₁} (ht : ∀ (V : C) [Simple V] {N},
      IsGysinValue F M V N → Function.Surjective fun g : J₁ ⟶ N => t ≫ g) {V : C}
    {N : 𝒯 (single twoLabels)} (hN : IsGysinValue F M V N) :
    Function.Surjective fun g : J₁ ⟶ N => t ≫ g := fun f => by
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (C := C) k
  obtain ⟨G, hG, hGV⟩ := exists_gysinFunctor F M
  obtain ⟨e⟩ := hN.nonempty_iso (Iso.refl V) (hGV V)
  obtain ⟨g, hg⟩ := MainEquivalence.surjective_comp_of_simple G k t (fun V _ => ht V (hGV V)) V
    (f ≫ e.hom)
  exact ⟨g ≫ e.inv, (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.inv) hg).trans
    ((Category.assoc _ _ _).trans (by simp)))⟩

end MainEquivalence

end SatakeTheory
