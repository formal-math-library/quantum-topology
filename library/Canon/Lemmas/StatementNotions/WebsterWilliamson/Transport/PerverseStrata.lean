import Canon.Lemmas.StatementNotions.WebsterWilliamson.StratumDimension
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.ClosureComplex
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.FiniteType
import Canon.Lemmas.StatementNotions.WebsterWilliamson.WeightMaps

/-!
# Perverse complexes of Weil sheaves

## Main results

* `WebsterWilliamson.Weil.IsPerverseAlongStrata.eq_zero`: there are no maps of negative degree.
* `WebsterWilliamson.Weil.isPerverseAlongStrata_closureComplex`: constant sheaves on the closures of
  strata.
-/

open CategoryTheory DerivedCategory StatementNotions.WebsterWilliamson

namespace WebsterWilliamson

open Charts QuotientStack

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {R : Type} [CommRing R]
  {K L : Plus (WeilSystem (braidStack w k) F R)}

instance : (Weil.IsConstructibleAlongStrata :
    ObjectProperty (Plus (WeilSystem (braidStack w k) F R))).IsClosedUnderIsomorphisms where
  of_iso e h j m p J := (h j m p J).of_iso ((Plus.homologyFunctor _ j ⋙ member m).mapIso e)

instance : (Weil.IsPerverseAlongStrata :
    ObjectProperty (Plus (WeilSystem (braidStack w k) F R))).IsClosedUnderIsomorphisms where
  of_iso e h J d hd := ⟨(isLE_isGE_stratumPart_iff_of_iso e J false _).1.1 (h J d hd).1,
    (isLE_isGE_stratumPart_iff_of_iso e J true _).2.1 (h J d hd).2⟩

/-- There are no maps of negative degree between perverse complexes. -/
theorem Weil.IsPerverseAlongStrata.eq_zero (hK : IsPerverseAlongStrata K)
    (hL : IsPerverseAlongStrata L) {a : ℤ} (ha : a < 0) (f : K ⟶ L⟦a⟧) : f = 0 := by
  let T := (toSystem (braidStack w k) F R).mapDerivedPlus
  have key {M : Plus (WeilSystem (braidStack w k) F R)} (hM : IsPerverseAlongStrata M) :
      IsPerverseAlongStrata (T.obj (T.objPreimage M)) :=
    IsPerverseAlongStrata.prop_of_iso (T.objObjPreimageIso M).symm hM
  let i := T.objObjPreimageIso K
  let i' := (T.commShiftIso a).app _ ≪≫ (shiftFunctor _ a).mapIso (T.objObjPreimageIso L)
  have := congrArg T.map (eq_zero_of_isLE_of_isGE
    (fun J ↦ (isLE_isGE_stratumPart_toSystem_iff J false _).1.1
      (key hK J _ (stratumDim_eq J)).1)
    (fun J ↦ (isLE_isGE_stratumPart_toSystem_iff J true _).2.1
      (key hL J _ (stratumDim_eq J)).2) ha (T.preimage (i.hom ≫ f ≫ i'.inv)))
  rwa [T.map_preimage, T.map_zero, Preadditive.IsIso.comp_left_eq_zero,
    Preadditive.IsIso.comp_right_eq_zero] at this

/-- The constant sheaf of rank one on the closure of a stratum of dimension `d` is perverse after
the shift by `d`. -/
theorem Weil.isPerverseAlongStrata_closureComplex {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
    {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
    {S : Finset (Fin w.length)} (u : (IntegerRing E)ˣ) {d : ℕ} (hd : stratumDim k S = d) :
    IsPerverseAlongStrata ((closureComplex (k := k) F
      (scalarAut (adicQuotients ℓ (IntegerRing E)) u) S)⟦(d : ℤ)⟧) := by
  obtain ⟨_, _⟩ := hasFrobeniusForm_padicInt ℓ (IntegerRing E)
  intro J e he
  rw [neg_eq_of_stratumDim_eq he]
  have hd := neg_eq_of_stratumDim_eq hd
  refine ⟨isLE_stratumPart_closureComplex J S u _ fun h ↦ ?_,
    isGE_stratumPart_closureComplex J S u _ fun h ↦ ?_⟩
  · have := Finset.card_le_card h
    lia
  · have := Finset.card_sdiff_add_card_eq_card h
    lia

end WebsterWilliamson
