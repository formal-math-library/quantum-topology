import Canon.Lemmas.MainEquivalence.Transversality.CharacterOrders
import Canon.Lemmas.MainEquivalence.Transversality.RationalPoints

/-!
# Bundles induced from a Levi subgroup have its degrees

The highest weights that are orthogonal to the roots of a Levi subgroup give lines for each bundle
under it. These lines are quotients of the bundles that the induced torsor associates with the
representations of highest weights.

## Main result

* `HopfAlgebra.CellDatum.HasLeviType.not_lineDegreeLE`
-/

noncomputable section

universe u

open AlgebraicSet CurveField HopfAlgebra LanglandsSpectral PositiveGradedBialgebra TensorProduct
open SatakeTheory.Parabolic
open ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor
open ClassicalLanglands.Picard (TwoChartCurve)

namespace HopfAlgebra.CellDatum.HasLeviType

variable {k H X Y F : Type u} {ι : Type*} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X]
  [AddCommGroup Y] [Module.Free ℤ X] [Finite ι]
  [Field F] [Algebra k F] [IsCurveField k F] {D : CellDatum k H ι X Y} [D.P.IsReduced]
  (R : RootDecomposition D.torus D.P) {b : D.P.Base} {n : b.support → ℕ}
  {V : ∀ i : b.support, D.FundamentalRep b i (n i)} {J : Set b.support}
  {l : X →+ ℤ} (hJ : ∀ j ∈ J, l (D.P.root j) < 0) (hJ' : ∀ j ∉ J, l (D.P.root j) = 0)
  {C : TwoChartCurve k} {ψ : k ⊗[k] C.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ)
  {δ : ℕ} (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.coord k))))

include R hJ hJ' hψ hδ in
/-- **Bundles induced from a Levi subgroup have its degrees.** -/
theorem not_lineDegreeLE {θ : b.support → ℤ}
    {W : TwoChartTorsor (H ⧸ fixedIdeal (innerAction D.torus) l) C k}
    (hW : HasLeviType V J δ (genus k F) θ W) {T : TwoChartTorsor H C k}
    (r : FamilyAlong (Bialgebra.Quotient.mkBialgHom (R := k)
      (fixedIdeal (innerAction D.torus) l)) T W) {j : b.support} (hj : j ∈ J) :
    ¬ T.LineDegreeLE (V j).c δ (genus k F) (θ j - 1) := by
  intro h
  obtain ⟨w, m, hm⟩ := exists_rationalPoint_forall_isRegularAt hψ (isReductive_fixed R l) W
  have hc := isComatrix_mk (V := V) hJ hJ' hj
  have h1 := finsum_ord_eq hJ hJ' hj hψ hδ hW hm
  have hg (x) : ((w.map r).act (Points.comap _ (m x))).IsRegularAt x :=
    w.map_act r (m x) ▸ (hm x).map
  have h2 := le_of_lineDegreeLE hψ (V j).isComatrix hg (a := Pi.single 0 1)
    (t := fun x ↦ pointHom (m x) (Ideal.Quotient.mk _ ((V j).c 0 0))) (by simp)
    (fun x ↦ left_ne_zero_of_mul_eq_one (RationalPoint.pointHom_mul_pointHom_inv hc (m x)))
    (RationalPoint.finite_support_ord hm hc) (fun x v hv ↦ ?_) hδ h
  · omega
  · have h0 (p) := ((V j).mk_fixed_eq_zero (apply_root_nonpos hJ hJ') j.2 (hJ j hj) p).2
    have h3 (p : Fin (n j)) : pointHom (Points.comap (Bialgebra.Quotient.mkBialgHom (R := k)
        (fixedIdeal (innerAction D.torus) l)) (m x)) ((V j).c p.succ 0) = 0 :=
      (congrArg (pointHom (m x)) (h0 p)).trans (map_zero _)
    have h4 := hv 0
    rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun p _ ↦ by rw [h3, mul_zero], add_zero] at h4
    have h5 : ∑ i, v i * (Pi.single 0 1 : Fin (n j + 1) → F) i = v 0 := by simp [Pi.single_apply]
    exact h5.symm ▸ h4

end HopfAlgebra.CellDatum.HasLeviType
