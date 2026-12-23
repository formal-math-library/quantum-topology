import Canon.Lemmas.MainEquivalence.Lines.IntegralCharts
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.DivisorBounds
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.UniversalZeros
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.CoverCharts

/-!
# Bounds near the lines of a degree on integral charts

A crystal on the stack of lines is bounded above near the lines of degree `d` if each of them lies
in a smooth chart with this bound. The chart may be taken integral, with lines of degree `d`.

## Main result

* `MainEquivalence.isLENearDegree_of_integral`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement DerivedGeometry
open DerivedGeometry.Prestack SatakeTheory SatakeTheory.MainEquivalence SatakeTheory.CoarseFunctor.Joint

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **Bounds near the lines of degree `d`** follow from those on integral charts. -/
theorem isLENearDegree_of_integral
    {P : StableHomotopy (isStableCategory_qcoh (bunStack X (lineUnits k)).deRham)} {d b : ℤ}
    (h : ∀ {ℓ : BunPoint X (lineUnits k)} {T : SchemeTorsor (lineUnits k) (X ⊗ _)}
      (q : ℓ ⟶ ⟨.of k k, T⟩), (T.associatedBundle (FDComod.character k (1 : ℤ))).HasLineDegree
        (snd X ((algSpec (.of k)).obj (op (.of k k)))).left d →
      ∃ f, q.map f ≠ 0 ∧ ∀ {ℓ' : BunPoint X (lineUnits k)} [IsDomain ℓ'.algebra]
        [Algebra.Smooth k ℓ'.algebra] (g : ℓ ⟶ ℓ'),
          (bunStack X (lineUnits k)).HasInfinitesimalLifting ℓ' →
          HasFibreDegree (S := (algSpec (.of k)).obj (op ℓ'.algebra)) ℓ'.torsor.characterLine d →
          IsUnit (g.map f) →
            ((moduleCrystal k ℓ'.algebra).inv.obj ((restrictToLine ℓ').obj P)).IsLE b) :
    IsLENearDegree P d b := by
  intro ℓ _ hℓ T q hT
  obtain ⟨f₁, hf₁, h₁⟩ := h q hT
  have : Algebra.Smooth k (BunPoint.algebra ℓ) := ‹_›
  obtain ⟨f, hf, ℓ₁, g₁, _, hg₁, hu, hd, hf'⟩ := exists_integral_chart q hT hf₁
  have hs : Algebra.Smooth k ℓ₁.algebra := SatakeTheory.CoarseFunctor.smooth_of_hom
    (V := bunStack X (lineUnits k)) g₁ hg₁
  refine ⟨f, hf, fun ℓ' _ g _ hg => ?_⟩
  obtain ⟨s⟩ := hf' g hg
  have : Algebra.Smooth k ((bunStack X (lineUnits k)).p.obj ℓ₁) := hs
  obtain ⟨e⟩ := nonempty_chartComplex_iso (X := bunStack X (lineUnits k)) s
  have h₂ := h₁ g₁ (SatakeTheory.CoarseFunctor.hasInfinitesimalLifting_of_smooth hℓ g₁ hg₁) hd hu
  have h₃ := isLE_derivedPullback ((bunStack X (lineUnits k)).p.map s).hom h₂
  exact (DerivedCategory.isLE_iff _ _).2 fun i hi => ((DerivedCategory.isLE_iff _ _).1
    h₃ i hi).of_iso ((DerivedCategory.homologyFunctor _ i).mapIso (e.app P).symm)

end MainEquivalence

end
