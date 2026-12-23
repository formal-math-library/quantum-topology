/-
Constant Lie algebras of derivations on the localisations of the charts of framed bundles.
-/
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.GerbeVersal

/-!
# Constant Lie algebras on localised charts

The chart of framed bundles has a constant Lie algebra of derivations, and constant Lie algebras
lift along etale maps, so the localisations of the chart at one element have one.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.exists_isConstantAlgebra_of_away`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open ClassicalLanglands ClassicalLanglands.BunG LanglandsStatement
open ClassicalLanglands.Picard (TwoChartCover)
open LanglandsSpectral (FrameScheme)
open SatakeTheory.CoarseFunctor.Presentation

namespace SatakeTheory.CoarseFunctor.Joint

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The map of a localisation at one element is formally etale. -/
theorem formallyEtale_of_away {k : Type u} [CommRing k] {R S : CommAlgCat.{u} k} {g : R}
    {e : CommAlgCat.of k (Localization.Away g) ≅ S} {f : R ⟶ S}
    (hf : f = CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Localization.Away g)) ≫ e.hom) :
    f.hom.toRingHom.FormallyEtale := by
  algebraize [f.hom.toRingHom]
  have : IsLocalization (Submonoid.powers g) S :=
    IsLocalization.isLocalization_of_algEquiv (S := Localization.Away g) _
      { (CommAlgCat.algEquivOfIso e).toRingEquiv with
        commutes' := fun r ↦ (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hf) r).symm }
  exact Algebra.FormallyEtale.of_isLocalization (Submonoid.powers g)

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))} {n : ℕ}
  {c : Fin n → Fin n → H} {m : ℤ} {a : ℕ} {Q : FrameScheme C.toTwoChartCurve c m a}
  {p : SquareRootPoint L} {P : Restriction C p.point}
  {v : Fin a → P.family.P₀.rows c × P.family.P₁.rows c}
  {y : Fin (Nat.card Q.ι) → p.point.algebra} {δ : p.root}

/-- **A constant Lie algebra acts on each localisation of a chart** of framed bundles. -/
theorem exists_isConstantAlgebra_of_away (hc : FDComod.IsComatrix (k := k) c)
    (hp : IsGerbeChart Q P v y δ) {t : SquareRootPoint L} (T : Restriction C t.point) {f : p ⟶ t}
    {g : p.point.algebra} {e : CommAlgCat.of k (Localization.Away g) ≅ t.point.algebra}
    (hf : f.point.map =
      CommAlgCat.ofHom (IsScalarTower.toAlgHom k _ (Localization.Away g)) ≫ e.hom) :
    ∃ θ : (Matrix (Fin a) (Fin a) k × k) × (Fin (Nat.card Q.ι) → k) →ₗ⁅k⁆ Atiyah T.family,
      IsConstantAlgebra θ := by
  obtain ⟨θ₀, hθ₀, -⟩ := hp.exists_isConstantAlgebra hc
  obtain ⟨θ, -, hθ⟩ := hθ₀.exists_lift (formallyEtale_of_away hf) (P.hom T f.point)
  exact ⟨θ, hθ⟩

end SatakeTheory.CoarseFunctor.Joint
