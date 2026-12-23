import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.Integral
import Canon.Lemmas.MainEquivalence.Regular.BorelExpansion
import Canon.Lemmas.MainEquivalence.Regular.FrameDifferentials
import Canon.Lemmas.MainEquivalence.Regular.NormalForm
import Canon.Lemmas.MainEquivalence.Regular.SimpleCoefficients
import Canon.Lemmas.MainEquivalence.Torsors.FrameCovectors

/-!
# Covectors that are regular at one point

Let a covector of the stack of bundles be nilpotent at all points of the curve and regular nilpotent
at one of them. Then in some rational frame it is a combination of the coordinates at the positive
roots, with all simple ones. At each point this frame is a frame on the disc, moved by an element of
the opposite unipotent subgroup and a translation, so the covector is one of the Borel subgroup.

## Main definitions

* `HopfAlgebra.CellDatum.BorelForm.divisor`: the divisor of the parts in the torus.

## Main results

* `SatakeTheory.MainEquivalence.IsDifferential.act`: the linear map in another rational frame.
* `SatakeTheory.MainEquivalence.IsDifferential.exists_isCovectorAt`: frames in a Borel subgroup.
* `SatakeTheory.MainEquivalence.exists_isCovectorAt_loopUnipotent`: the covectors of a Borel subgroup.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry AlgebraicSet
  DerivedGeometry ClassicalLanglands LanglandsStatement HopfAlgebra CurveField KaehlerDifferential
  Opposite
open DerivedGeometry.ClassicalPrestack
open ClassicalLanglands.Picard (TwoChartCover)
open SatakeTheory.CoarseFunctor.Presentation (Restriction restriction)
open Multiplicative (ofAdd)

/-- The divisor of the parts in the torus. -/
def HopfAlgebra.CellDatum.BorelForm.divisor {k : Type u} [Field k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] {ι Λ Y : Type*} [AddCommGroup Λ] [AddCommGroup Y] {D : CellDatum k H ι Λ Y}
    {K : Type u} [Field K] [Algebra k K] {b : D.P.Base} (β : D.BorelForm K b) :
    Place k K →₀ (Λ →+ ℤ) :=
  .ofSupportFinite (fun x =>
    { toFun m := -ord x (β.torus x (ofAdd m))
      map_zero' := by simp
      map_add' m n := by
        have h (m : Λ) : β.torus x (ofAdd m) ≠ 0 := ((β.torus x).toHomUnits (ofAdd m)).ne_zero
        rw [ofAdd_add, map_mul, ord_mul x (h m) (h n), neg_add] })
    (β.finite_torus.subset fun x hx h => hx (AddMonoidHom.ext fun m => by simp [h]))

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}
  {ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k k, T⟩ : BunPoint X (hopfGroup k H))}

/-- **The linear map of a covector in another rational frame** is conjugated. -/
theorem IsDifferential.act {s : RationalFrame X ⟨.of k k, T⟩}
    {φ : tangentSpace k H (FunctionField X) →ₗ[FunctionField X] Ω[FunctionField X⁄k]}
    (hφ : IsDifferential s ξ φ) (a : Points k H (FunctionField X)) :
    IsDifferential (s.act a) ξ (φ ∘ₗ tangentAdjoint a) := by
  intro x t ht r g hg v f hf b
  obtain ⟨h, hh, -⟩ := existsUnique_isLoop s r
  obtain rfl := (existsUnique_isLoop _ r).unique hg (hh.act a)
  rw [tangentAdjoint_mul, LinearMap.comp_apply, map_smul, ← tangentMap_tangentAdjoint]
  exact hφ hh _ f hf b

variable [CharZero k] {ι Λ : Type u} [AddCommGroup Λ] [Fintype ι] [Module.Finite ℤ Λ]

/-- **Covectors of a Borel subgroup**: in the rational frame moved by `g` the covector is a
combination of the coordinates at the positive roots, and this frame differs from regular ones by
points of the opposite Borel subgroup. -/
theorem IsDifferential.exists_isCovectorAt [Algebra.FinitePresentation k H]
    {D : CellDatum k H ι Λ (Λ →+ ℤ)} {b b' : D.P.Base}
    (hev : ∀ x l, D.P.toLinearMap x l = l x) (hb' : ∀ i, b'.IsPos i ↔ ¬ b.IsPos i)
    {C : TwoChartCover X.hom} {B : Restriction C ⟨.of k k, T⟩}
    {s : B.family.RationalPoint (FunctionField.ofOverlap C)}
    {φ : tangentSpace k H (FunctionField X) →ₗ[FunctionField X] Ω[FunctionField X⁄k]}
    (hφ : IsDifferential (.ofPoint B s) ξ φ) {g : Points k H (FunctionField X)}
    {η : ι → Ω[FunctionField X⁄k]}
    (h : ∀ c a, φ (tangentAdjoint g (bigCellTangent D.isRootHom (c, a))) = ∑ i, a i • η i)
    (hη : ∀ i, ¬ b.IsPos i → η i = 0) (hη' : ∀ i ∈ b.support, η i ≠ 0)
    {β : D.BorelForm (FunctionField X) b'}
    (hβ : ∀ x, ((s.act g).act (β.point x)).IsRegularAt x) : ∃ p : RootPair X D b,
      p.divisor = β.divisor ∧ (∀ i, p.form i = η i) ∧
        IsCovectorAt (D.loopUnipotent b') {i | b.IsPos i} p ξ := by
  replace hφ : IsDifferential (.ofPoint B (s.act g)) ξ (D.rootDifferential η) := by
    have hφ' : φ ∘ₗ tangentAdjoint g = D.rootDifferential η := LinearMap.ext fun v => by
      obtain ⟨c, a, rfl⟩ := D.exists_bigCellTangent_eq v
      exact (h c a).trans (D.rootDifferential_bigCellTangent η c a).symm
    have h : IsDifferential ((RationalFrame.ofPoint B s).act g) ξ (φ ∘ₗ tangentAdjoint g) :=
      hφ.act g
    rwa [ofPoint_act, hφ'] at h
  refine ⟨{ divisor := β.divisor
            form i := η i
            form_ne_zero i := hη' i i.2
            nonneg i y := ?_ }, rfl, fun _ ↦ rfl, hφ.isCovectorAt (fun i => rfl) hη
              fun {x t} ht => ?_⟩
  · obtain ⟨x, rfl⟩ := FunctionField.exists_place_eq y
    have := CurveBridge.isIntegral X.hom
    have := CurveBridge.isDiscreteValuationRing_stalk X.hom (isClosed_singleton_ratPointImage x)
    obtain ⟨t, ht⟩ := exists_isUniformizerAt x
    obtain ⟨c, u, y, hu, hy, hc⟩ := exists_arc_mul_eq hev b' ht β
    obtain ⟨r, hr⟩ := (isRegularAt_act_iff ht _).1 (hβ (FunctionField.place x))
    choose f hf using fun i => exists_smul_eq_of_ne_zero (D_ofGerm_ne_zero ht) (η i)
    have hf₀ {i : ι} : f i = 0 ↔ η i = 0 := by
      rw [← hf, smul_eq_zero_iff_left (D_ofGerm_ne_zero ht)]
    have h₁ := D.le_order_of_forall_integral hb' (loopForm_integral (r.act c) ξ) hu (fun i hi => by
      rw [hf₀.2 (hη i hi), map_zero]) (hφ.loopForm_eq hf (isLoop_act_iff.2 (hc ▸ hr))) i.2
        ((map_ne_zero _).2 (hf₀.not.2 (hη' i i.2)))
    rw [← FunctionField.formOrder_smul_D ht (hf₀.not.2 (hη' i i.2)), hf, hev, hy] at h₁
    rw [map_neg]
    exact sub_nonneg.2 h₁
  · obtain ⟨c, u, y, hu, hy, hc⟩ := exists_arc_mul_eq hev b' ht β
    exact ⟨_, c, u, y, hβ _, hu, fun m => (hy m).symm.trans (hev _ _).symm, hc⟩

variable [ConnectedSpace (PrimeSpectrum H)]

/-- **Covectors that are regular at one point** and nilpotent at all points are those of a Borel
subgroup, with differentials at the simple roots. -/
theorem exists_isCovectorAt_loopUnipotent (hG : HopfAlgebra.IsReductive k H)
    {D : CellDatum k H ι Λ (Λ →+ ℤ)} [D.P.IsReduced] {b b' : D.P.Base}
    {F : RootDecomposition D.torus D.P} (hF : D.root = F.rootCurve)
    (hev : ∀ x l, D.P.toLinearMap x l = l x) (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
    (hb' : ∀ i, b'.IsPos i ↔ ¬ b.IsPos i)
    (hnil : ∀ (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
      (t : X.left.presheaf.stalk (ratPointImage x)) (ht : IsUniformizerAt x t), IsNilpotentAt ht ξ)
    {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
    {ht : IsUniformizerAt x t} (hreg : IsRegularAt D b' ht ξ) :
    ∃ p : RootPair X D b, IsCovectorAt (D.loopUnipotent b') {i | b.IsPos i} p ξ := by
  have : Algebra.Smooth k H := hG.1
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  let B := restriction C (⟨.of k k, T⟩ : BunPoint X (hopfGroup k H))
  obtain ⟨s₀⟩ := BunG.TwoChartTorsor.nonempty_rationalPoint hG B.family
    (isFunctionField_ofOverlap C).injective
  -- the covector in a rational frame
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  obtain ⟨l, hl⟩ := B.exists_adjointForm hμ ξ
  obtain ⟨φ, -, hφ⟩ := exists_differential hμ l s₀
  have hξ : l.covector hμ = ξ := Covector.ext_apply fun w g D => by
    obtain ⟨κ, hκ⟩ := BunG.TwoChartTorsor.exists_isLiftDifference hμ ((restriction C w).hom B g) D.2
    exact (l.covector_apply hμ hκ).trans (hl _ g D κ hκ).symm
  rw [hξ] at hφ
  obtain ⟨g, η, hη, hη', h⟩ := hφ.exists_normalForm hG hF hlpos hb' hnil hreg
  obtain ⟨β, hβ⟩ := (s₀.act g).exists_borelForm (D := D) b'
  obtain ⟨p, -, -, hp⟩ := hφ.exists_isCovectorAt hev hb' h hη hη' hβ
  exact ⟨p, hp⟩

end SatakeTheory.MainEquivalence
