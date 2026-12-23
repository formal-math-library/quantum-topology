import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.UnitShift
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Constant
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Derived
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Extension
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Truncation
import Canon.StatementNotions.WebsterWilliamson.Charts.Strata
import Canon.StatementNotions.WebsterWilliamson.StrataSystem

/-!
# The strata of the stack of a closed braid, on charts and on the lisse-étale site

## Main results

* `WebsterWilliamson.nonempty_stratumPart_toSystem_iso`: the restrictions to the strata.
* `WebsterWilliamson.isLE_isGE_stratumPart_toSystem_iff`: their degrees.
* `WebsterWilliamson.isConstantOn_stratumPart_toSystem_iff`: constant cohomology sheaves.
-/

open CategoryTheory DerivedCategory StatementNotions.WebsterWilliamson

namespace WebsterWilliamson

open Charts QuotientStack

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]
  (J : Finset (Fin w.length)) (b : Bool) (K : Plus (WeilSheaf (braidStack w k) F R))

/-- A fully faithful additive functor preserves and reflects the existence of isogenies. -/
theorem exists_isogeny_iff_of_iso {C D : Type*} [Category* C] [Category* D] [Preadditive C]
    [Preadditive D] (ℓ : ℕ) (T : C ⥤ D) [T.Additive] [T.Full] [T.Faithful] {X Y : C} {X' Y' : D}
    (i : T.obj X ≅ X') (i' : T.obj Y ≅ Y') :
    (∃ f : X' ⟶ Y', MorphismProperty.isogenies D ℓ f) ↔
      ∃ f : X ⟶ Y, MorphismProperty.isogenies C ℓ f := by
  constructor
  · rintro ⟨f, g, n, h₁, h₂⟩
    refine ⟨T.preimage (i.hom ≫ f ≫ i'.inv), (isogenies_map_iff T).1
      ⟨i'.hom ≫ g ≫ i.inv, n, ?_, ?_⟩⟩
    · simp [reassoc_of% h₁]
    · simp [reassoc_of% h₂]
  · rintro ⟨f, g, n, h₁, h₂⟩
    refine ⟨i.inv ≫ T.map f ≫ i'.hom, i'.inv ≫ T.map g ≫ i.hom, n, ?_, ?_⟩
    · simp [← T.map_comp_assoc, h₁, T.map_nsmul]
    · simp [← T.map_comp_assoc, h₂, T.map_nsmul]

/-- Isomorphic complexes have isomorphic restrictions to the strata. -/
theorem nonempty_stratumPart_iso {K L : Plus (WeilSystem (braidStack w k) F R)} (e : K ≅ L) :
    Nonempty (Weil.stratumPart J b K ≅ Weil.stratumPart J b L) := by
  obtain ⟨e'⟩ := nonempty_foldr_mapIso
    (fun a ↦ Weil.closedPart F R (braidStack.letter w k a).openPart b ⋙
    (Weil.closedImage F R _).mapDerivedPlus) ((List.finRange w.length).filter (· ∈ J)) e
  exact nonempty_foldr_mapIso
    (fun a ↦ (Weil.restriction F (braidStack.letter w k a).openPart R).mapDerivedPlus ⋙
      Weil.extension F R _ false)
    ((List.finRange w.length).filter (· ∉ J)) e'

/-- The restrictions to the strata, for sheaves on charts and for projective systems with a
Frobenius isomorphism. -/
theorem nonempty_stratumPart_toSystem_iso :
    Nonempty ((toSystem _ F R).mapDerivedPlus.obj (stratumPart J b K) ≅
      Weil.stratumPart J b ((toSystem _ F R).mapDerivedPlus.obj K)) := by
  obtain ⟨e⟩ := nonempty_foldr_obj_iso (toSystem (braidStack w k) F R).mapDerivedPlus
    (fun a ↦ nonempty_extension_toSystem_iso F R (braidStack.letter w k a).openPart false)
      ((List.finRange w.length).filter (· ∉ J)) (((List.finRange w.length).filter (· ∈ J)).foldr
        (fun a ↦ (closedPart F R (braidStack.letter w k a).openPart b).obj) K)
  obtain ⟨e'⟩ := nonempty_foldr_obj_iso (toSystem (braidStack w k) F R).mapDerivedPlus
    (fun a ↦ nonempty_closedPart_toSystem_iso F R (braidStack.letter w k a).openPart b)
      ((List.finRange w.length).filter (· ∈ J)) K
  obtain ⟨e''⟩ := nonempty_foldr_mapIso
    (fun a ↦ (Weil.restriction F (braidStack.letter w k a).openPart R).mapDerivedPlus ⋙
      Weil.extension F R _ false)
      ((List.finRange w.length).filter (· ∉ J)) e'
  exact ⟨e ≪≫ e''⟩

/-- The degrees of the restrictions to the strata. -/
theorem isLE_isGE_stratumPart_toSystem_iff {i : ℤ} :
    ((Weil.stratumPart J b ((toSystem _ F R).mapDerivedPlus.obj K)).IsLE i ↔
      (stratumPart J b K).IsLE i) ∧
    ((Weil.stratumPart J b ((toSystem _ F R).mapDerivedPlus.obj K)).IsGE i ↔
      (stratumPart J b K).IsGE i) := by
  obtain ⟨e⟩ := nonempty_stratumPart_toSystem_iso J b K
  rw [← isLE_mapDerivedPlus_iff (toSystem _ F R), ← isGE_mapDerivedPlus_iff (toSystem _ F R)]
  let t := Plus.TStructure.t (C := WeilSystem (braidStack w k) F R)
  exact ⟨⟨fun _ ↦ t.isLE_of_iso e.symm i, fun _ ↦ t.isLE_of_iso e i⟩,
    fun _ ↦ t.isGE_of_iso e.symm i, fun _ ↦ t.isGE_of_iso e i⟩

/-- Constant sheaves on a stratum, for sheaves on charts and for projective systems with a Frobenius
isomorphism. -/
theorem nonempty_toSystem_constant_iso (ℓ : ℕ) {V : ModuleCat.{0} R} (φ : Aut V) :
    Nonempty ((toSystem _ F R).obj ((Plus.homologyFunctor _ 0).obj (stratumPart J false
      ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf (S := braidStack w k) F
        ((adicSystem R ℓ).obj V) ((adicSystem R ℓ).mapIso φ) ∅)))) ≅
      (Plus.homologyFunctor _ 0).obj (Weil.stratumPart J false ((Plus.singleFunctor _ 0).obj
        (Weil.constantSystem _ F ((Weil.adicSystem ℓ).mapIso φ))))) := by
  let T := toSystem (braidStack w k) F R
  let C := locallyConstantSheaf (S := braidStack w k) F ((adicSystem R ℓ).obj V)
    ((adicSystem R ℓ).mapIso φ) ∅
  obtain ⟨e⟩ := nonempty_stratumPart_toSystem_iso J false ((Plus.singleFunctor _ 0).obj C)
  obtain ⟨e'⟩ := nonempty_stratumPart_iso J false ((singlePlusIso T).app C ≪≫
    (Plus.singleFunctor _ 0).mapIso (toSystemConstantIso ((adicSystem R ℓ).mapIso φ)))
  exact ⟨((T.mapDerivedPlusHomologyIso 0).app _).symm ≪≫
    (Plus.homologyFunctor _ 0).mapIso (e ≪≫ e')⟩

/-- Constant cohomology sheaves on a stratum, for sheaves on charts and for projective systems with
a Frobenius isomorphism. -/
theorem isConstantOn_stratumPart_toSystem_iff (ℓ : ℕ) (j : ℤ) {V : ModuleCat.{0} R} (φ : Aut V) :
    Weil.IsConstantOn ℓ J ((Plus.homologyFunctor _ j).obj
      (Weil.stratumPart J b ((toSystem _ F R).mapDerivedPlus.obj K))) φ ↔ HasFibre ℓ J b K j φ := by
  let T := toSystem (braidStack w k) F R
  obtain ⟨e⟩ := nonempty_stratumPart_toSystem_iso J b K
  obtain ⟨i'⟩ := nonempty_toSystem_constant_iso (k := k) (F := F) J ℓ φ
  let i := ((T.mapDerivedPlusHomologyIso j).app _).symm ≪≫ (Plus.homologyFunctor _ j).mapIso e
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_isogeny_iff_of_iso ℓ T i i'

end WebsterWilliamson
