import Canon.Lemmas.DerivedGeometry.ReducedPoints.IndexedPointsFiltered
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.GerbeMaps
import Canon.Lemmas.MainEquivalence.MovingDivisors.FamilyProduct
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.GraphMaps

/-!
# Pairs with a square root at the first point

A pair of points with a square root at the first one is a square root, at the pair, of the inverse
image of the line.  So pullback of sheaves from pairs to pairs with a root is fully faithful.

## Main definitions

* `SatakeTheory.MainEquivalence.pairsToGerbe`, `SatakeTheory.MainEquivalence.gerbeToPairs`: the roots at
  the first point of a pair as roots at the pair.

## Main results

* `SatakeTheory.MainEquivalence.bijective_map_mapFirst`: pullback is fully faithful.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack InfinityCat.Operators
  LanglandsSpectral LanglandsStatement

namespace SatakeTheory.MainEquivalence

section Pairs

variable {k : Type u} [CommRing k] {Y B T₂ : ClassicalPrestack k} (L : StackLine Y)
  (τ : Y.toBasedCategory ⥤ᵇ B.toBasedCategory) (τ₂ : T₂.toBasedCategory ⥤ᵇ B.toBasedCategory)

/-- The inverse image of a line on pairs of points. -/
abbrev pairLine : StackLine (fiberProduct τ τ₂) :=
  L.pullback (fiberProductFst τ τ₂)

/-- A pair with a square root at the first point, as a square root at the pair. -/
def pairsToGerbe : (fiberProduct ((squareRootGerbeProj L).comp τ) τ₂).toBasedCategory ⥤ᵇ
    (squareRootGerbe (pairLine L τ τ₂)).toBasedCategory where
  obj P :=
    { point := { fst := P.fst.point, snd := P.snd, iso := P.iso, isHomLift := P.isHomLift }
      root := P.fst.root
      invertible := P.fst.invertible
      square := P.fst.square
      square_surjective := P.fst.square_surjective }
  map m :=
    { point := { fst := m.fst.point, snd := m.snd, w := m.w }
      root := m.fst.root
      root_smul := m.fst.root_smul
      span_range_root := m.fst.span_range_root
      map_square := m.fst.map_square }
  map_id _ := rfl
  map_comp _ _ := rfl
  w := rfl

/-- A square root at a pair, as one at its first point. -/
def gerbeToPairs : (squareRootGerbe (pairLine L τ τ₂)).toBasedCategory ⥤ᵇ
    (fiberProduct ((squareRootGerbeProj L).comp τ) τ₂).toBasedCategory where
  obj P :=
    { fst :=
        { point := P.point.fst
          root := P.root
          invertible := P.invertible
          square := P.square
          square_surjective := P.square_surjective }
      snd := P.point.snd
      iso := P.point.iso
      isHomLift := P.point.isHomLift }
  map m :=
    { fst :=
        { point := m.point.fst
          root := m.root
          root_smul := m.root_smul
          span_range_root := m.span_range_root
          map_square := m.map_square }
      snd := m.point.snd
      w := m.point.w }
  map_id _ := rfl
  map_comp _ _ := rfl
  w := rfl

end Pairs

/-- Pullback along a composite with an isomorphism is bijective on maps if the other factor is. -/
theorem bijective_map_sheafPullback_comp {k : Type u} [CommRing k] [Algebra ℚ k]
    {X Y Z : Prestack k} {e : X ⟶ Y} [IsIso e] {g : Y ⟶ Z} {A A' : Prestack.qcohHo.obj (.op Z)}
    (h : Function.Bijective ((Prestack.sheafPullback g).map : (A ⟶ A') → _)) :
    Function.Bijective ((Prestack.sheafPullback (e ≫ g)).map : (A ⟶ A') → _) := by
  have := Prestack.isEquivalence_sheafPullback_of_isIso e
  rw [Prestack.sheafPullback_comp]
  have F := Functor.FullyFaithful.ofFullyFaithful (Prestack.sheafPullback e)
  exact (F.map_bijective _ _).comp h

variable {k : Type u} [Field k] [CharZero k] {Y B T₂ : ClassicalPrestack k} {L : StackLine Y}
  {τ : Y.toBasedCategory ⥤ᵇ B.toBasedCategory} {τ₂ : T₂.toBasedCategory ⥤ᵇ B.toBasedCategory}

/-- **Pullback of sheaves to pairs with a root is fully faithful.** -/
theorem bijective_map_mapFirst
    (h : ∀ a : (fiberProduct τ τ₂).obj, IsReduced ((fiberProduct τ τ₂).p.obj a) →
      ∃ x : (fiberProduct τ τ₂).obj, Algebra.FiniteType k ((fiberProduct τ τ₂).p.obj x) ∧
        Nonempty (x ⟶ a))
    (M N : sheafColours (fiberProduct τ τ₂).deRham) :
    Function.Bijective ((colourPullback (deRhamMap
      (mapFirst (squareRootGerbeProj L) τ τ₂))).map : (M ⟶ N) → _) := by
  have : IsIso (deRhamMap (pairsToGerbe L τ τ₂)) :=
    ⟨deRhamMap (gerbeToPairs L τ τ₂), LanglandsTheory.deRhamMap_based_id _,
      LanglandsTheory.deRhamMap_based_id _⟩
  have := isEquivalence_toSheafColours (fiberProduct τ τ₂).deRham
  have := isEquivalence_toSheafColours (fiberProduct ((squareRootGerbeProj L).comp τ) τ₂).deRham
  have key (A A' : Prestack.qcohHo.obj (.op (fiberProduct τ τ₂).deRham)) :=
    bijective_map_sheafPullback_comp (e := deRhamMap (pairsToGerbe L τ τ₂))
      (bijective_map_squareRootGerbeProj (L := pairLine L τ τ₂) (fun x hx => by
        obtain ⟨a, ha, ⟨φ⟩⟩ := h x hx
        obtain ⟨b, ψ, -, hb, hi, -⟩ := ReducedPoints.exists_injective_factor _ φ
        exact ⟨b, ⟨ψ⟩, hb, isReduced_of_injective _ hi⟩) A A')
  exact bijective_map_of_square (F := toSheafColours (fiberProduct τ τ₂).deRham)
    (F' := toSheafColours (fiberProduct ((squareRootGerbeProj L).comp τ) τ₂).deRham)
    (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback _)) (key _ _)
    ((toSheafColours _).objObjPreimageIso M).symm ((toSheafColours _).objObjPreimageIso N).symm

end SatakeTheory.MainEquivalence

end
