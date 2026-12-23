import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.StrataSums
import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.SpreadMapAffine
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.Restriction
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.EntryPoint

/-!
# Linear functions on sections near finite subsets

Let `Z ⟶ B` be a family over a prestack `B`.  Over a `B`-local system on a curve with a finite
subset of the curve there are the sections of the family near the subset.  Functions on `Z`, linear
in a sheaf on `B`, have values at the points of the subset, and these are functions on the sections.

## Main definitions

* `MainEquivalence.valueAtMark`: the value of a local system at a mark of a finite subset.
* `MainEquivalence.nearSections`: sections near finite subsets.
* `MainEquivalence.IsSumOfValues`: the values of linear functions at the points of finite subsets.
-/

universe u

open CategoryTheory MonoidalCategory Limits AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral SatakeTheory
  SatakeTheory.MainEquivalence SatakeTheory.Tori

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- The value of a family of local systems at a mark of a finite subset. -/
def valueAtMark {S B : Prestack k} (σ : prod S (schemeDeRham X) ⟶ B) :
    prod S (markedRan X PUnit) ⟶ B :=
  prod.map (𝟙 S) (markedRan.tuple X PUnit ≫ entryPoint X PUnit.unit) ≫ σ

variable {B Z : Prestack k} {f : Z ⟶ B} (hf : SSet.leftFibrations (Hom.points f))

/-- Sections near finite subsets, of the family over a local system. -/
abbrev nearSections : Prestack k :=
  strictPullback (ranEvaluation X B) (ranSpreadMap X f) (leftFibrations_ranSpreadMap X hf)

/-- The local system with the finite subset. -/
abbrev nearSections.toBase : nearSections X hf ⟶ prod (localSystems X B) (ranSpace X) :=
  strictPullback.fst _ _ _

variable [CharZero k]

/-- The functions `α'` on sections near finite subsets, linear in `M`, are **the values of `α` at
the points**: over distinct points `M` is the sum of the inverse images of `N`, and there `α'` is
the value of `α`. -/
def IsSumOfValues {N : sheafColours B} (α : (colourPullback f).obj N ⟶ 𝟙_ _)
    {M : sheafColours (prod (localSystems X B) (ranSpace X))}
    (α' : (colourPullback (nearSections.toBase X hf)).obj M ⟶ 𝟙_ _) : Prop :=
  ∀ {K : Type u} [Finite K] [Nonempty K] {T : Prestack k}
    (s : T ⟶ prod (localSystems X B) (distinctTuples X K)),
    let t := s ≫ prod.map (𝟙 _) (distinctInclusion X K) ≫ restrictToTuple X B K
    ∃ e : ∀ i, (colourPullback (t ≫ entryValue X B i)).obj N ⟶
        (colourPullback (s ≫ prod.map (𝟙 _) (distinctRange X K))).obj M,
      Nonempty (IsColimit (Cofan.mk _ e)) ∧
      ∀ {R : Prestack k} {g : R ⟶ T} {q : R ⟶ spreadPrestack X Z K} {n : R ⟶ nearSections X hf}
        (w : n ≫ nearSections.toBase X hf = g ≫ s ≫ prod.map (𝟙 _) (distinctRange X K)),
        n ≫ strictPullback.snd _ _ _ = q ≫ spreadRange X Z K → q ≫ spreadMap X f K = g ≫ t →
        ∀ {i : K} (w' : (q ≫ entryValue X Z i) ≫ f = g ≫ t ≫ entryValue X B i),
          (colourPullback g).map (e i) ≫ restrictFunctions w α' = restrictFunctions w' α

end MainEquivalence

end
