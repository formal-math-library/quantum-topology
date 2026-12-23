import Canon.Lemmas.MainEquivalence.Parabolic.SmoothBundle
import Canon.MainEquivalence.LeviBundle

/-!
# Families of bundles induced from Levi subgroups

The bundle that a bundle for a Levi subgroup induces restricts, on two charts of the curve, to the
family of torsors that the family of the given bundle induces.

## Main definitions and results

* `LanglandsSpectral.HomAlong.trans`, `LanglandsSpectral.FamilyAlong.trans`: composites.
* `MainEquivalence.exists_hom_leviBundle`: the families of the induced bundles.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic
open ClassicalLanglands ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (Restriction restriction)

namespace LanglandsSpectral

variable {k H K L : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing K]
  [HopfAlgebra k K] [CommRing L] [HopfAlgebra k L] {r : H →ₐc[k] K} {s : K →ₐc[k] L}

/-- The composite of two maps of torsors along maps of groups. -/
def HomAlong.trans {B : Type u} [CommRing B] [Algebra k B] {T : AffineTorsor k H B}
    {U : AffineTorsor k K B} {V : AffineTorsor k L B} (v : HomAlong r (AlgHom.id k B) T U)
    (w : HomAlong s (AlgHom.id k B) U V) : HomAlong (s.comp r) (AlgHom.id k B) T V where
  toAlgHom := w.toAlgHom.comp v.toAlgHom
  coact_apply a := by
    rw [AlgHom.comp_apply, w.coact_apply, v.coact_apply]
    induction T.coaction.coact a using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x h => rfl
  map_algebraMap b := by simp [v.map_algebraMap, w.map_algebraMap]

/-- The composite of two reductions of families of torsors. -/
def FamilyAlong.trans {C : TwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R]
    {T : TwoChartTorsor H C R} {U : TwoChartTorsor K C R} {V : TwoChartTorsor L C R}
    (v : FamilyAlong r T U) (w : FamilyAlong s U V) : FamilyAlong (s.comp r) T V where
  hom₀ := v.hom₀.trans w.hom₀
  hom₁ := v.hom₁.trans w.hom₁
  hom := v.hom.trans w.hom
  comm₀ := by
    show (w.hom.toAlgHom.comp v.hom.toAlgHom).comp _ = AlgHom.comp _ (w.hom₀.toAlgHom.comp _)
    rw [AlgHom.comp_assoc, v.comm₀, ← AlgHom.comp_assoc, w.comm₀, AlgHom.comp_assoc]
  comm₁ := by
    show (w.hom.toAlgHom.comp v.hom.toAlgHom).comp _ = AlgHom.comp _ (w.hom₁.toAlgHom.comp _)
    rw [AlgHom.comp_assoc, v.comm₁, ← AlgHom.comp_assoc, w.comm₁, AlgHom.comp_assoc]

end LanglandsSpectral

open LanglandsSpectral (FamilyAlong ChartFamily)

namespace MainEquivalence

/-- **The family of the induced bundle is the induced family.** -/
theorem exists_hom_leviBundle {k : Type u} [Field k] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
    {C : TwoChartCover X.hom} {Λ : Type u} [AddCommGroup Λ] {t : CharacterAction k H Λ} {l : Λ →+ ℤ}
    {b : BunPoint X (leviGroup t l)} (hb : Function.Bijective (algebraMap k b.algebra))
    {W : Restriction C b} {f : b.algebra →ₐ[k] k}
    {U : TwoChartTorsor (H ⧸ fixedIdeal t l) C.toTwoChartCurve k}
    (h : TwoChartTorsor.Hom f W.family U) {T : TwoChartTorsor H C.toTwoChartCurve k}
    (r : FamilyAlong (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal t l)) T U) :
    ∃ W' : Restriction C (leviBundle b),
      Nonempty (TwoChartTorsor.Hom (Algebra.ofId k _) T W'.family) := by
  have := StatementNotions.isAffineHom_asOver k H
  have := StatementNotions.locallyOfFinitePresentation_asOver k H
  let W₁ := restriction C ((LanglandsTheory.BunPicard.inducedFunctor X (leviToParabolic t l)).obj b)
  let W' : Restriction C (leviBundle b) := restriction C _
  obtain ⟨v₁⟩ := nonempty_familyAlong_inducedFunctor
    (r := inclusionHom (k := k) (attractorIdeal_le_fixedIdeal t l)) W W₁
  obtain ⟨v₂⟩ := nonempty_familyAlong_inducedFunctor
    (r := Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal t l)) W₁ W'
  let v : FamilyAlong (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal t l)) W'.family
    W.family := v₂.trans v₁
  let F : ChartFamily H C.toTwoChartCurve := ⟨b.algebra, W'.family⟩
  let D : ChartFamily (H ⧸ fixedIdeal t l) C.toTwoChartCurve := ⟨CommAlgCat.of k k, U⟩
  let q : ⟨b.algebra, W.family⟩ ⟶ D := ⟨CommAlgCat.ofHom f, h⟩
  obtain ⟨g, -⟩ := r.exists_mapAlong_eq (B := CommAlgCat.of k k) ((v.mapAlong (𝟙 F)).comp q)
  have hg : AlgHom.id k b.algebra = (Algebra.ofId k b.algebra).comp g.base.hom := by
    refine AlgHom.ext fun x ↦ ?_
    obtain ⟨y, rfl⟩ := hb.2 x
    exact (congrArg (algebraMap k b.algebra) (g.base.hom.commutes y)).symm
  obtain ⟨e, -⟩ := g.map.exists_factor hg (TwoChartTorsor.Hom.id W'.family)
  exact ⟨W', ⟨e⟩⟩

end MainEquivalence

end
