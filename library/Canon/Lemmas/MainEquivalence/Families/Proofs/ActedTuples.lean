import Canon.Lemmas.MainEquivalence.Families.ActedLifts
import Canon.Lemmas.MainEquivalence.Families.Proofs.SheafValues
import Canon.Lemmas.MainEquivalence.Families.TensorSquares
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.InvariantKernels
import Canon.Lemmas.SatakeTheory.Unique.Twist

/-!
# Tuples of sheaves with an action

A group acts on a prestack.  Tuples of values at its points with an action are sheaves with an
action if they have one position.  An operation from a pair of such sheaves to another that respects
the actions gives a map from their product that does.

See more: Lurie, *Higher algebra*, Section 2.1.1.

## Main definitions and results

* `SatakeTheory.MainEquivalence.ActedTuple`: the tuples with an action.
* `SatakeTheory.MainEquivalence.exists_actedSheaf`: those in one position are sheaves with an action.
* `SatakeTheory.MainEquivalence.exists_isEquivariant_of_operations`: operations from pairs.
-/

universe u

open CategoryTheory DerivedGeometry LanglandsSpectral InfinityCat InfinityCat.Operators
  SatakeTheory.CoarseFunctor InfinityCat.SymmetricMonoidalInfinityCategory MonoidalCategory
open InfinityCat.SegalFibration (mapHo mapHo_comp)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X Y Z : Prestack k}

/-- Inverse images of values along maps that compose. -/
theorem pullValues_comp {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (e : f ≫ g = h) :
    mapHo (pullValues g) ⋙ mapHo (pullValues f) = mapHo (pullValues h) := by
  refine (mapHo_comp _ _).symm.trans (congrArg mapHo ?_)
  refine correspondenceFamilyPullback_comp (moduleFamilyProj k) ?_ _ _ _ _ _ _
  rw [← MonoidalCategory.whiskerLeft_comp, ← Prestack.dgPointsMap_comp, e]

variable (Y) in
/-- The values of sheaves. -/
def sheafValues :
    sheafColours Y ⥤ ((SSet.truncation 2).obj (valueTensor Y).total).HomotopyCategory :=
  Functor.Fiber.fiberInclusion ⋙ mapHo (toValues Y)

/-- The values of inverse images. -/
theorem sheafValues_pull (f : X ⟶ Y) :
    colourPullback f ⋙ sheafValues X = sheafValues Y ⋙ mapHo (pullValues f) := by
  have h := (mapHo_comp _ _).symm.trans ((congrArg mapHo (toValues_pullValues f)).trans
    (mapHo_comp _ _))
  exact congrArg (Functor.Fiber.fiberInclusion ⋙ ·) h.symm

variable {H : Type*} [Group H] {s : H → (Y ⟶ Y)} {hs : ∀ σ τ, s σ ≫ s τ = s (σ * τ)}

variable (hs) in
/-- **Tuples of values with an action** of a group that acts on the prestack. -/
@[reducible] def ActedTuple :=
  ActedObject (fun σ => mapHo (pullValues (s σ))) fun σ τ => pullValues_comp (hs σ τ)

/-- The values of a sheaf with an action. -/
@[reducible] def ActedSheaf.values (M : ActedSheaf hs) : ActedTuple hs :=
  M.map (sheafValues Y) fun σ => sheafValues_pull (s σ)

variable (Y) in
/-- The positions of tuples of values. -/
@[reducible] def valuePositions := homotopyIndex (valueTensor Y).proj

/-- **Tuples in one position with an action are sheaves with an action.** -/
theorem exists_actedSheaf (x : ActedTuple hs) (hx : (valuePositions Y).obj x.obj = FinPtd.of 1)
    (hm : ∀ σ, (valuePositions Y).IsHomLift (𝟙 (FinPtd.of 1)) (x.move σ).hom) :
    ∃ (M : ActedSheaf hs) (i : (ActedSheaf.values M).obj ≅ x.obj),
      (valuePositions Y).IsHomLift (𝟙 (FinPtd.of 1)) i.hom ∧
        (ActedSheaf.values M).IsEquivariant x i.hom := by
  let T := colourMap (isSymmetricMonoidalFunctor_toValues Y)
  let i := T.objObjPreimageIso ⟨x.obj, hx⟩
  have : (sheafValues Y).Faithful := ⟨fun h => T.map_injective (Subtype.ext h)⟩
  exact ActedObject.exists_map_iso (sheafValues Y) (fun σ => sheafValues_pull (s σ))
    (fun σ => (ofSymMon (isSymmetricMonoidalFunctor_pullValues (s σ))).over_eq) x hm
    (Functor.Fiber.fiberInclusion.mapIso i) i.hom.2 fun g hg =>
      ⟨T.preimage ⟨g, hg⟩, congrArg Subtype.val (T.map_preimage ⟨g, hg⟩)⟩

variable (Y) in
/-- The values of a sheaf, as a tuple in one position. -/
@[reducible] def valueColours := colourMap (isSymmetricMonoidalFunctor_toValues Y)

variable {a : ActedTuple hs} {M N L : ActedSheaf hs} {p : a.obj ⟶ ((valueColours Y).obj M.obj).1}
  {q : a.obj ⟶ ((valueColours Y).obj N.obj).1} {m : a.obj ⟶ ((valueColours Y).obj L.obj).1}
  {h : Disjoint (selection p) (selection q)}

/-- Maps of products given by operations that respect the actions respect the actions. -/
theorem isEquivariant_of_combine (hp : a.IsEquivariant (ActedSheaf.values M) p)
    (hq : a.IsEquivariant (ActedSheaf.values N) q) (hm : a.IsEquivariant (ActedSheaf.values L) m)
    (hc : IsUniversalArrow (valuePositions Y)
      (combine (isOperatorCategory_homotopyIndex (valueTensor Y)) p q h))
    {u : M.obj ⊗ N.obj ⟶ L.obj}
    (hu : combine (isOperatorCategory_homotopyIndex (valueTensor Y)) p q h ≫
      (Functor.LaxMonoidal.μ (valueColours Y) M.obj N.obj ≫ (valueColours Y).map u).1 = m) :
    (M.tensor N).IsEquivariant L u := fun σ => by
  obtain ⟨θ, hθ, hθ'⟩ := exists_strictColourSquare (isSymmetricMonoidalFunctor_pullback (s σ))
    (isSymmetricMonoidalFunctor_toValues Y) (isSymmetricMonoidalFunctor_toValues Y)
    (isSymmetricMonoidalFunctor_pullValues (s σ)) (toValues_pullValues (s σ))
  have key {J : ActedSheaf hs} {r : a.obj ⟶ ((valueColours Y).obj J.obj).1}
      (hr : a.IsEquivariant (ActedSheaf.values J) r) :
      (a.move σ).hom ≫ (mapHo (pullValues (s σ))).map r =
        r ≫ ((valueColours Y).map (J.move σ).hom ≫ θ.inv.app J.obj).1 := by
    obtain ⟨e, he⟩ := hθ' J.obj
    have he' : θ.inv.app J.obj = eqToHom e.symm := by
      rw [← cancel_epi (θ.hom.app J.obj), Iso.hom_inv_id_app, he, eqToHom_trans, eqToHom_refl]
    refine (hr σ).trans (congrArg (fun g => r ≫ (sheafValues Y).map (J.move σ).hom ≫ g) ?_)
    exact (eqToHom_map (Functor.Fiber.fiberInclusion (p := valuePositions Y) (S := FinPtd.of 1))
      e.symm).symm.trans (congrArg Subtype.val he'.symm)
  have h₁ := tensor_eq_of_square (isOperatorCategory_homotopyIndex (sheafTensor Y))
    (isOperatorCategory_homotopyIndex (valueTensor Y))
    (isOperatorCategory_homotopyIndex (sheafTensor Y))
    (isOperatorCategory_homotopyIndex (valueTensor Y)) θ hu hu hc (key hp) (key hq) (key hm)
  exact (Category.assoc _ _ _).trans h₁.symm

/-- **Operations from pairs that respect the actions** give maps of products that do. -/
theorem exists_isEquivariant_of_operations (hp : a.IsEquivariant (ActedSheaf.values M) p)
    (hq : a.IsEquivariant (ActedSheaf.values N) q) (hm : a.IsEquivariant (ActedSheaf.values L) m)
    (hp' : IsUniversalArrow (valuePositions Y) p) (hq' : IsUniversalArrow (valuePositions Y) q)
    (hs : selection m = union (selection p) (selection q)) :
    ∃ u : M.obj ⊗ N.obj ⟶ L.obj, (M.tensor N).IsEquivariant L u ∧
      combine (isOperatorCategory_homotopyIndex (valueTensor Y)) p q h ≫
        (Functor.LaxMonoidal.μ (valueColours Y) M.obj N.obj ≫ (valueColours Y).map u).1 = m :=
  have hc := isUniversalArrow_combine (isOperatorCategory_homotopyIndex (valueTensor Y)) h hp' hq'
  have ⟨u, hu⟩ := exists_tensor_of_operations (isOperatorCategory_homotopyIndex (sheafTensor Y))
    (isOperatorCategory_homotopyIndex (valueTensor Y)) hc hs
  ⟨u, isEquivariant_of_combine hp hq hm hc hu, hu⟩

end SatakeTheory.MainEquivalence

end
