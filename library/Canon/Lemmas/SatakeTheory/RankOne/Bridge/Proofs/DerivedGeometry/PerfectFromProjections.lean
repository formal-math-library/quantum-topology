import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.AffineSource
import Canon.Bridge.Proofs.DerivedGeometry.PerfectFromGenerators
import Canon.Lemmas.InfinityCat.Operators.Proofs.PerfectFromProjections
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.IntegralTransform.Mates

/-!
# Perfection from two projections

The sheaves on a prestack with maps to two perfect stacks are compactly generated, with the
dualisable ones as compact objects, when pullback along the first has a right adjoint preserving
small colimits and the tensor products of pullbacks of dualisable sheaves from the two detect zero
objects (Ben-Zvi, Francis and Nadler, proof of Proposition 3.24): the
unit is a pullback of a compact sheaf, and maps out of such a product are maps out of a sheaf on
the first stack.

## Main results

* `DerivedGeometry.Prestack.qcoh_perfect_of_projections`: the criterion.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open scoped Cardinal

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open _root_.DerivedGeometry _root_.DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k))
  (hsm : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
    IsSymmetricMonoidal (modProj (algebraVertex R)))
  (hpres : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
    ∃ h : Quasicategory (moduleCategory R), @InfinityCat.IsPresentable.{u} (moduleCategory R) h)
  (hst : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R}, IsStableCategory (moduleCategory R))
  (hmod : ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (K : SSet.{u + 1}),
    (∀ m, Small.{u} (K.obj m)) →
      IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u + 1}) (modProj (algebraVertex R)))
  (hadj : ∀ (R S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
    ∃ (F : (DerivedGeometry.Mod (algebraVertex R) : SSet.{u + 1}) ⟶
      DerivedGeometry.Mod (algebraVertex S))
      (F₁ : moduleCategory R ⟶ moduleCategory S) (G : moduleCategory S ⟶ moduleCategory R),
      IsAssociatedFunctor (moduleFamilyToAlgebra k) (algebraEdge φ) F ∧
        F₁ ≫ (underlying (modProj (algebraVertex S))).ι =
          (underlying (modProj (algebraVertex R))).ι ≫ F ∧
        ∃ (hR : Quasicategory (moduleCategory R)) (hS : Quasicategory (moduleCategory S)),
          Nonempty (InfinityCat.Adjunction (C := ⟨moduleCategory R, hR⟩)
            (D := ⟨moduleCategory S, hS⟩) (InducedCategory.homMk F₁)
              (InducedCategory.homMk G)))
  {W A B : Prestack k} (p : W ⟶ A) (q : W ⟶ B)

include hsm hmod hpres hst hadj in
/-- **Perfection from two projections.** -/
theorem qcoh_perfect_of_projections (hA : IsPerfectArtinStack A)
    (hB : IsPerfectArtinStack B) {hW₀ : Quasicategory (QCoh W : SSet.{u + 1})}
    {hA₀ : Quasicategory (QCoh A : SSet.{u + 1})}
    {G : (⟨(QCoh W : SSet.{u + 1}), hW₀⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hA₀⟩}
    (adj : InfinityCat.Adjunction (ObjectProperty.homMk (underlyingPullback p)) G)
    (hG : SSet.PreservesSmallColimits.{u} G.hom)
    (hdet : ∀ {ι κ : Type u}
      (m : ι → Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq A)))
      (n : κ → Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq B))),
      (∀ i, ∃ d, Nonempty (ExactPairing (m i) d)) → (∀ j, ∃ d, Nonempty (ExactPairing (n j) d)) →
      (∀ Z, (∀ i, Subsingleton (m i ⟶ Z)) → Limits.IsZero Z) →
      (∀ Z, (∀ j, Subsingleton (n j ⟶ Z)) → Limits.IsZero Z) →
      ∀ Z, (∀ i j, Subsingleton
        ((colourPullback hq p).obj (m i) ⊗ (colourPullback hq q).obj (n j) ⟶ Z)) →
          Limits.IsZero Z) :
    InfinityCat.IsCompactlyGenerated.{u} (QCoh W : SSet.{u + 1}) ∧
      ∀ x, SSet.IsCardinalCompact.{u} ℵ₀ x ↔ InfinityCat.IsDualisable (qcohProj W) x := by
  obtain ⟨ι, m, hm, hmdet⟩ := hA.exists_dualisable_detecting hq hsm hpres hst hmod hadj
  obtain ⟨κ, n, hn, hndet⟩ := hB.exists_dualisable_detecting hq hsm hpres hst hmod hadj
  obtain ⟨hstW, hcol, -⟩ := qcoh_stable_cocomplete hq.1 hpres hst hadj W
  exact compactlyGenerated_of_projections (A := qcohMonoidal hq A) (B := qcohMonoidal hq B)
    (W := qcohMonoidal hq W) (isSymMonFunctor_pullback hq p) (isSymMonFunctor_pullback hq q) hstW
    hcol (fun _ hT => preservesColimitsInEachVariable_qcoh hq hsm hpres hst hmod hadj W hT) adj hG
    hA.2.1 (fun _ hz => Prestack.isCardinalCompact_of_isUnitObject hq hA hz) m n hm hn
    (hdet m n hm hn hmdet hndet)

end SatakeTheory.RankOne.DerivedGeometry.Prestack
