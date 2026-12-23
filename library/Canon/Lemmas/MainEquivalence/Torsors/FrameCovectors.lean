import Canon.Lemmas.MainEquivalence.Regular.RootDifferentials
import Canon.Lemmas.MainEquivalence.Uniformisation.ChartFrames
import Canon.MainEquivalence.FrameDifferential
import Canon.MainEquivalence.SplitCovector

/-!
# Covectors in a rational frame, at the roots

The form of a covector of the stack of bundles in a rational frame is a linear map to differentials.
When it is a combination of the coordinates at the roots, the covector is the one of these
differentials at the roots.

## Main results

* `SatakeTheory.MainEquivalence.IsDifferential.loopForm_eq`: its residues at a point of the curve.
* `SatakeTheory.MainEquivalence.IsDifferential.isCovectorAt`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry AlgebraicSet
  DerivedGeometry ClassicalLanglands LanglandsStatement HopfAlgebra CurveField KaehlerDifferential
  Opposite
open DerivedGeometry.ClassicalPrestack
open ClassicalLanglands.Picard (TwoChartCover)
open SatakeTheory.CoarseFunctor.Presentation (Restriction)
open Multiplicative (ofAdd)
open scoped LaurentSeries

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}

/-- The differential of a uniformiser is not zero. -/
theorem D_ofGerm_ne_zero (ht : IsUniformizerAt x t) :
    KaehlerDifferential.D k (FunctionField X) (FunctionField.ofGerm t) ≠ 0 :=
  D_ne_zero_of_ord_eq_one _ (FunctionField.ord_ofGerm ht)

variable [CharZero k] {ι Λ Y : Type u} [AddCommGroup Λ] [AddCommGroup Y] [Fintype ι]
  {D : CellDatum k H ι Λ Y} [Module.Finite ℤ Λ]

/-- The form of a covector in a rational frame, in coordinates at the roots. -/
theorem IsDifferential.loopForm_eq {s : RationalFrame X ⟨.of k k, T⟩}
    {ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k k, T⟩ : BunPoint X (hopfGroup k H))}
    {η : ι → Ω[FunctionField X⁄k]} (hφ : IsDifferential s ξ (D.rootDifferential η))
    {ht : IsUniformizerAt x t} {f : ι → FunctionField X}
    (hf : ∀ i, f i • KaehlerDifferential.D k (FunctionField X) (FunctionField.ofGerm t) = η i)
    {r : DiscFrame ht ⟨.of k k, T⟩} {g : LoopGroup k H k} (hg : IsLoop s r g)
    (c : Λ →+ k⸨X⸩) (a : ι → k⸨X⸩) :
    loopForm r ξ (tangentAdjoint g (bigCellTangent D.isRootHom (c, a))) =
      ∑ i, (a i * FunctionField.expansion ht (f i)).coeff (-1) := by
  let θ : tangentSpace k H k⸨X⸩ →+ k := (loopForm r ξ).comp (tangentAdjoint g).toAddMonoidHom
  have hθ (v) (g : FunctionField X) (hv : g • KaehlerDifferential.D k (FunctionField X)
      (FunctionField.ofGerm t) = D.rootDifferential η v) (a : k⸨X⸩) :
      θ (a • tangentBaseChange (FunctionField.expansion ht) v) =
        (a * FunctionField.expansion ht g).coeff (-1) := hφ hg v g hv a
  have h := (D.forall_eq_rootResidue_iff (FunctionField.expansion ht) (D_ofGerm_ne_zero ht) hθ hf).2
    rfl
  have h' : θ (bigCellTangent D.isRootHom (c, a)) = loopForm r ξ (tangentAdjoint g
    (bigCellTangent D.isRootHom (c, a))) := rfl
  rw [← h', h, D.rootResidue_bigCellTangent]

/-- **From the form of a covector in a rational frame to a covector at the roots.** -/
theorem IsDifferential.isCovectorAt {C : TwoChartCover X.hom} {B : Restriction C ⟨.of k k, T⟩}
    {s : B.family.RationalPoint (FunctionField.ofOverlap C)} {b : D.P.Base}
    {ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k k, T⟩ : BunPoint X (hopfGroup k H))}
    {η : ι → Ω[FunctionField X⁄k]}
    (hφ : IsDifferential (.ofPoint B s) ξ (D.rootDifferential η)) {U : Subgroup (LoopGroup k H k)}
    {Φ : Set ι} {p : RootPair X D b} (hη : ∀ i : b.support, η i = p.form i) (hη' : ∀ i ∉ Φ, η i = 0)
    (hs : ∀ {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
      {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t),
      ∃ (g : Points k H (FunctionField X)) (c : ArcGroup k H k) (u : LoopGroup k H k) (y : Y),
        (s.act g).IsRegularAt (FunctionField.place x) ∧ u ∈ U ∧
        (∀ m, p.divisor (FunctionField.place x) m = D.P.toLinearMap m y) ∧
        (pointsMap k H (FunctionField.expansion ht) g)⁻¹ =
          ArcGroup.toLoopGroup k H k c * (u * D.tpow (ofAdd y))) : IsCovectorAt U Φ p ξ := by
  refine ⟨.ofPoint B s, η, hη, hη', fun x t ht ↦ ?_⟩
  obtain ⟨g, c, u, y, hg, hu, hy, hgc⟩ := hs ht
  obtain ⟨r, hr⟩ := (isRegularAt_act_iff ht g).1 hg
  rw [hgc] at hr
  choose f hf using fun i ↦ exists_smul_eq_of_ne_zero (D_ofGerm_ne_zero ht) (η i)
  exact ⟨r.act c, u, y, f, hu, hy, hf, isLoop_act_iff.2 hr, hφ.loopForm_eq hf (isLoop_act_iff.2 hr)⟩

end SatakeTheory.MainEquivalence
