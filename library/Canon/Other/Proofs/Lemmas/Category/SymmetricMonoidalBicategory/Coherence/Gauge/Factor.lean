import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.Closure
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.TwoPairsNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.MoveNatural

/-!
# Gauges as naturality along the 1-morphism of the pair

Inserted pairs are inserted units followed by one copy of the 1-morphism of the pair for each entry
and the bracketings of the products. The absorption of a doubled word by inserted pairs is the
absorption of the word on units, the naturality of the word along that 1-morphism, and its
splitting on the products. So a move respects gauges when it agrees with the two outer layers.

## Main definitions

* `unitsBracket`, `pairsBracket`: the outer layers.
* `unitsSquare`, `pairsSquare`: a word passes them.
* `pairsHomIso`: the inserted pairs in layers.

## Main results

* `pairsGauge_eq`: the gauge in layers.
* `respectsGauge_of_isCompatible`: the criterion for a move to respect gauges.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory BicatSquare

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

variable {O : Type o} (obj : O → M) (a b : O)

/-- The bracketings of the products of pairs. -/
@[reducible]
def pairsBracket : ∀ L : List Unit,
    nest (fun _ => tensorObj (obj a) (obj b)) L ⟶ nest obj (pairList a b L)
  | [] => 𝟙 _
  | _ :: L => tensorHom (𝟙 _) (pairsBracket L) ≫ (associator (obj a) (obj b) _).hom

/-- The insertion of a unit for each entry. -/
@[reducible]
def unitsBracket : ∀ L : List Unit, (unit : M) ⟶ nest (fun _ => (unit : M)) L
  | [] => 𝟙 _
  | _ :: L => unitsBracket L ≫ (leftUnitor _).inv

/-- A word on units absorbed by their insertions. -/
@[reducible]
def unitsSquare : ∀ {L L' : List Unit} (e : SwapWord L L'),
    BicatSquare (𝟙 (unit : M)) (e.eval fun _ => (unit : M)) (unitsBracket L) (unitsBracket L')
  | _, _, .id L => BicatSquare.id (unitsBracket L)
  | _, _, .swap _ _ L =>
      BicatSquare.changeSides (α_ _ _ _).symm (α_ _ _ _).symm
        (BicatSquare.comp (BicatSquare.id (unitsBracket L))
          (unitExchange (nest (fun _ => (unit : M)) L)))
  | _, _, .comp e e' =>
      BicatSquare.changeEdge (BicatSquare.paste (unitsSquare e) (unitsSquare e')) (λ_ (𝟙 unit))
  | _, _, .lift _ e => BicatSquare.comp (unitsSquare e) (leftUnitorNat (e.eval _)).mate.symm

/-- A word on products of pairs split into the doubled word. -/
@[reducible]
def pairsSquare : ∀ {L L' : List Unit} (e : SwapWord L L'),
    BicatSquare (e.eval fun _ => tensorObj (obj a) (obj b)) ((e.double a b).eval obj)
      (pairsBracket obj a b L) (pairsBracket obj a b L')
  | _, _, .id L => BicatSquare.id (pairsBracket obj a b L)
  | _, _, .swap _ _ L =>
      BicatSquare.changeSides
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (compTensorLeft (tensorObj (obj a) (obj b)) _ _) _)
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (compTensorLeft (tensorObj (obj a) (obj b)) _ _) _)
        (BicatSquare.comp
          (swapHeadNat (𝟙 (tensorObj (obj a) (obj b))) (𝟙 (tensorObj (obj a) (obj b)))
            (pairsBracket obj a b L))
          (pairExchange (obj a) (obj b) (nest obj (pairList a b L))))
  | _, _, .comp e e' => BicatSquare.paste (pairsSquare e) (pairsSquare e')
  | _, _, .lift _ e =>
      BicatSquare.comp (BicatSquare.tensor (BicatSquare.id (𝟙 _)) (pairsSquare e))
        (associatorNatThird (obj a) (obj b) _).symm

variable {obj a b} (c : unit ⟶ tensorObj (obj a) (obj b))

/-- The inserted pairs in layers. -/
def pairsHomIso : ∀ L : List Unit,
    unitsBracket L ≫ nestMap (obj := fun _ => (unit : M)) (fun _ : Unit => c) L ≫
      pairsBracket obj a b L ≅ pairsHom obj c L
  | [] => λ_ _ ≪≫ λ_ _
  | _ :: L =>
      pairStep c (unitsBracket L) (nestMap (obj := fun _ => (unit : M)) (fun _ : Unit => c) L)
          (pairsBracket obj a b L) ≪≫
        whiskerRightIso (pairsHomIso L) _

/-- The gauge is the naturality of the word along the 1-morphism of the pair. -/
theorem pairsGauge_eq (hU : ∀ z, UnitPassSplits (obj a) (obj b) z) {L L' : List Unit}
    (e : SwapWord L L') :
    pairsGauge obj c e ≪≫ (λ_ _).symm =
      BicatSquare.changeSides (pairsHomIso c L) (pairsHomIso c L')
        (BicatSquare.comp (unitsSquare e)
          (BicatSquare.comp (SwapWord.evalNat (obj := fun _ => (unit : M)) (fun _ : Unit => c) e)
            (pairsSquare obj a b e))) := by
  induction e with
  | id L =>
    simp only [pairsGauge, unitsSquare, pairsSquare, SwapWord.evalNat, BicatSquare.id_comp]
    exact (BicatSquare.isNatural_id (pairsHomIso c L).hom).changeSides_eq.symm
  | swap x y L =>
    let z := nest obj (pairList a b L)
    let U := unitsBracket (M := M) L
    let n := nestMap (obj := fun _ => (unit : M)) (fun _ : Unit => c) L
    let k := pairsBracket obj a b L
    have h := (isNatural_exchange_layers c U n k (hU z)).trans
      ((BicatSquare.isNatural_id (pairsHomIso c L).hom).comp
        (BicatSquare.isNatural_refl (twoPairsPass c z)))
    have e : pairsGauge obj c (SwapWord.swap x y L) ≪≫ (λ_ _).symm =
        BicatSquare.changeSides (α_ _ _ _).symm (α_ _ _ _).symm
          (BicatSquare.comp (BicatSquare.id (pairsHom obj c L)) (twoPairsPass c z)) := by
      simp only [pairsGauge, coevHeadTwiceBlockSwap_eq, z]
      generalize twoPairsPass c (nest obj (pairList a b L)) = T
      ext
      dsimp [whiskerLeftIso, whiskerRightIso]
      bicategory
    rw [e]
    have h' := h.trans (BicatSquare.isNatural_changeSides _ (α_ _ _ _).symm (α_ _ _ _).symm)
    refine Eq.symm (BicatSquare.IsNatural.changeSides_eq ?_)
    convert h' using 1
    all_goals
      simp only [pairsHomIso, U, n, k]
      generalize pairStep c (unitsBracket L ≫ (leftUnitor _).inv) _ _ = P₂,
        pairStep c (unitsBracket L) _ _ = P₁, pairsHomIso c L = P₀
      dsimp [whiskerLeftIso, whiskerRightIso]
      bicategory
  | comp e e' ih ih' =>
    simp only [unitsSquare, pairsSquare, SwapWord.evalNat, comp_changeEdge,
      ← BicatSquare.comp_paste, changeSides_changeEdge]
    rw [← BicatSquare.paste_changeSides _ (pairsHomIso c _), ← ih, ← ih']
    simp only [pairsGauge]
    ext
    simp
  | lift x e ih =>
    rename_i L L'
    have h := isNatural_pairStep c (unitsSquare e)
      (SwapWord.evalNat (obj := fun _ => (unit : M)) (fun _ : Unit => c) e) (pairsSquare obj a b e)
      (associatorNatThird (obj a) (obj b) ((e.double a b).eval obj)).symm
    have h' := h.changeSides_eq
    simp only [unitsSquare, pairsSquare, SwapWord.evalNat, pairsHomIso]
    rw [← BicatSquare.changeSides_changeSides, h', ← BicatSquare.comp_changeSides_left, ← ih]
    simp only [pairsGauge, coevHeadNat_eq]
    ext
    simp
    bicategory

/-- A move respects gauges when its cells on units and on pairs agree with it. -/
theorem respectsGauge_of_isCompatible (hU : ∀ z, UnitPassSplits (obj a) (obj b) z)
    {L L' : List Unit} {p q : SwapWord L L'} (k : SwapMove p q)
    (θ : (p.double a b).eval obj ≅ (q.double a b).eval obj)
    (hu : IsCompatible (unitsSquare p) (unitsSquare q) (Iso.refl _) (k.eval fun _ => (unit : M)))
    (hp : IsCompatible (pairsSquare obj a b p) (pairsSquare obj a b q)
      (k.eval fun _ => tensorObj (obj a) (obj b)) θ) :
    RespectsGauge c θ := by
  have h := (hu.comp ((k.eval_natural (obj := fun _ => (unit : M)) (fun _ : Unit => c)).comp
    hp)).changeSides (pairsHomIso c L) (pairsHomIso c L')
  rw [← pairsGauge_eq c hU, ← pairsGauge_eq c hU] at h
  simp only [IsCompatible] at h
  simp only [RespectsGauge]
  rw [← cancel_mono (λ_ (pairsHom obj c L')).inv]
  simpa using h

end Canon.SymmetricMonoidalBicategoryData
