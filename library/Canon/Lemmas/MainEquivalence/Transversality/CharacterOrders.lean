import Canon.Lemmas.MainEquivalence.DeepBundles.HighestWeightBlocks
import Canon.Lemmas.MainEquivalence.Reduced.LineDegree
import Canon.Lemmas.MainEquivalence.Transversality.RegularPoints
import Canon.Lemmas.SatakeTheory.Parabolic.Levi
import Canon.MainEquivalence.LeviType

/-!
# Orders of characters

A rational point of a torsor on a curve has translates that are regular at the places. The values of
a character at these translates give the line that the character associates with the torsor. For a
bundle under a Levi subgroup, the orders of the highest coefficients add up to its degrees.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.RationalPoint.neg_finsum_ord_le`: the degree of the line
  of a character.
* `ClassicalLanglands.BunG.TwoChartTorsor.RationalPoint.eq_zero_of_cohomologyLE`: a bundle without
  first cohomology has no line quotients of small degree.
* `HopfAlgebra.CellDatum.HasLeviType.finsum_ord_eq`: the degrees of a bundle under a Levi subgroup.
-/

noncomputable section

universe u

open AlgebraicSet CurveField HopfAlgebra LanglandsSpectral PositiveGradedBialgebra TensorProduct
open SatakeTheory.Parabolic
open ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor
open ClassicalLanglands.Picard (TwoChartCurve)
open scoped Matrix

namespace HopfAlgebra.CellDatum

variable {k H F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Field F] [Algebra k F] {n : ℕ}
  {c : Fin (n + 1) → Fin (n + 1) → H}

/-- The first column of a matrix gives a functional on rows, with regular values at a place if the
matrix differs by an integral one from a matrix with only one entry in the first column. -/
theorem vecMul_mul_coeff_mem (hc : FDComod.IsComatrix (k := k) c) {p h m g : Points k H F}
    (hm : ∀ q : Fin n, pointHom m (c q.succ 0) = 0) (hg : p * g = h * m) {x : Place k F}
    (hgx : g ∈ integralPoints k H x) {v : Fin (n + 1) → F}
    (hv : ∀ q, (v ᵥ* pointMatrix c p) q ∈ x.ring) :
    (v ᵥ* pointMatrix c h) 0 * pointHom m (c 0 0) ∈ x.ring := by
  have h1 : (v ᵥ* pointMatrix c p ᵥ* pointMatrix c g) 0 =
      (v ᵥ* pointMatrix c h) 0 * pointHom m (c 0 0) := by
    rw [Matrix.vecMul_vecMul, ← pointMatrix_mul hc, hg, pointMatrix_mul hc, ← Matrix.vecMul_vecMul]
    have h2 : ∑ q : Fin n, (v ᵥ* pointMatrix c h) q.succ * pointHom m (c q.succ 0) = 0 :=
      Finset.sum_eq_zero fun q _ ↦ by rw [hm, mul_zero]
    exact (Fin.sum_univ_succ _).trans ((congrArg (_ + ·) h2).trans (add_zero _))
  rw [← h1]
  obtain ⟨g, rfl⟩ := hgx
  change ∑ q, (v ᵥ* pointMatrix c p) q * (pointHom g (c q 0) : F) ∈ x.ring
  exact sum_mem fun q _ ↦ mul_mem (hv q) (pointHom g (c q 0)).2

end HopfAlgebra.CellDatum

namespace ClassicalLanglands.BunG.TwoChartTorsor.RationalPoint

variable {k H F : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Field F] [Algebra k F] [IsCurveField k F] {C : TwoChartCurve k}
  {T : TwoChartTorsor H C k} {ψ : k ⊗[k] C.A →ₐ[k] F} {s : T.RationalPoint ψ}
  {g : Place k F → Points k H F} (hg : ∀ x, (s.act (g x)).IsRegularAt x)

include hg in
/-- A bundle whose twist has no first cohomology has no line quotients of small degree. -/
theorem eq_zero_of_cohomologyLE (hψ : TwoChartCurve.IsFunctionField ψ) {δ : ℕ}
    (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.coord k)))) {n : ℕ}
    {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c) {θ : ℤ}
    (h : T.CohomologyLE c ((θ - 2) / δ) 0) {a : Fin n → F} {t : Place k F → F}
    (ht0 : ∀ x, t x ≠ 0) (ht1 : (Function.support fun x ↦ ord x (t x)).Finite)
    (htθ : ∑ᶠ x, ord x (t x) = -θ) (ht : ∀ x (v : Fin n → F),
      (∀ j, ∑ i, v i * pointHom (g x) (c i j) ∈ x.ring) → (∑ i, v i * a i) * t x ∈ x.ring) :
    a = 0 := by
  by_contra ha
  have := isDedekindDomain_self_tensor k C.A₀
  have := isDedekindDomain_self_tensor k C.A₁
  have h1 := le_of_cohomologyLE hψ hc hg ha ht0 ht1 ht h
  have h2 := (poleDivisor_spec (k := k) hψ.transcendental).2.2
  rw [← hδ] at h1 h2
  have h3 := Int.ediv_mul_le (θ - 2) h2.ne'
  rw [htθ] at h1
  push_cast at h1
  omega

variable {χ : H} (hχ : FDComod.IsComatrix (k := k) fun _ _ : Fin 1 ↦ χ)

omit [IsAlgClosed k] [IsCurveField k F] in
include hχ in
/-- The values of a character at inverse points. -/
theorem pointHom_mul_pointHom_inv (g : Points k H F) : pointHom g χ * pointHom g⁻¹ χ = 1 := by
  have h := congrFun₂ (CellDatum.pointMatrix_mul hχ g g⁻¹) 0 0
  rw [mul_inv_cancel, CellDatum.pointMatrix_one hχ, Matrix.mul_apply, Fin.sum_univ_one] at h
  exact h.symm

variable [CharZero k] [Algebra.FiniteType k H]

include hg hχ

/-- The values of a character have order zero at almost all places. -/
theorem finite_support_ord : (Function.support fun x ↦ ord x (pointHom (g x) χ)).Finite := by
  have := HopfAlgebra.smooth_of_charZero (k := k) (H := H)
  refine s.finite_setOf_not_isRegularAt.subset fun x hx hs ↦ hx ?_
  have hmem {g : Points k H F} (hg : g ∈ integralPoints k H x) : pointHom g χ ∈ x.ring := by
    obtain ⟨g, rfl⟩ := hg
    exact (pointHom g χ).2
  have h := hs.mem_integralPoints (hg x)
  have h1 := pointHom_mul_pointHom_inv hχ (g x)
  have h2 := ord_mul x (left_ne_zero_of_mul_eq_one h1) (right_ne_zero_of_mul_eq_one h1)
  rw [h1, ord_one] at h2
  have h3 := (mem_ring_iff x (left_ne_zero_of_mul_eq_one h1)).1 (hmem h)
  have h4 := (mem_ring_iff x (right_ne_zero_of_mul_eq_one h1)).1 (hmem (inv_mem h))
  change ord x (pointHom (g x) χ) = 0
  omega

/-- The degree of the line of a character. -/
theorem neg_finsum_ord_le (hψ : TwoChartCurve.IsFunctionField ψ) {δ : ℕ}
    (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.coord k)))) {θ : ℤ}
    (h : T.LineDegreeLE (fun _ _ : Fin 1 ↦ χ) δ (genus k F) θ) :
    -∑ᶠ x, ord x (pointHom (g x) χ) ≤ θ :=
  le_of_lineDegreeLE hψ hχ hg (a := 1) one_ne_zero
    (fun x ↦ left_ne_zero_of_mul_eq_one (pointHom_mul_pointHom_inv hχ (g x)))
    (finite_support_ord hg hχ) (fun x v hv ↦ by simpa using hv 0) hδ h

end ClassicalLanglands.BunG.TwoChartTorsor.RationalPoint

namespace HopfAlgebra.CellDatum.HasLeviType

variable {k H X Y F : Type u} {ι : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  [AddCommGroup Y] [Field F] [Algebra k F] {D : CellDatum k H ι X Y} {b : D.P.Base}
  {n : b.support → ℕ} {V : ∀ i : b.support, D.FundamentalRep b i (n i)} {J : Set b.support}
  {l : X →+ ℤ} (hJ : ∀ j ∈ J, l (D.P.root j) < 0) (hJ' : ∀ j ∉ J, l (D.P.root j) = 0)

include hJ hJ'

/-- The cocharacter is not positive on the simple roots. -/
theorem apply_root_nonpos (j) (hj : j ∈ b.support) : l (D.P.root j) ≤ 0 := by
  by_cases h : (⟨j, hj⟩ : b.support) ∈ J
  · exact (hJ _ h).le
  · exact (hJ' _ h).le

variable {j : b.support} (hj : j ∈ J)

include hj

/-- The highest coefficient is a character of the Levi subgroup. -/
theorem isComatrix_mk : FDComod.IsComatrix (k := k) fun _ _ : Fin 1 ↦
    Ideal.Quotient.mk (fixedIdeal (innerAction D.torus) l) ((V j).c 0 0) :=
  (isComatrix_comp (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal (innerAction D.torus) l))
    (V j).isComatrix).zero_zero fun p ↦
      ((V j).mk_fixed_eq_zero (apply_root_nonpos hJ hJ') j.2 (hJ j hj) p).1

/-- The orders of the highest coefficient add up to the degree. -/
theorem finsum_ord_eq [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [IsCurveField k F]
    {C : TwoChartCurve k} {ψ : k ⊗[k] C.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ) {δ : ℕ}
    (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.coord k)))) {θ : b.support → ℤ}
    {W : TwoChartTorsor (H ⧸ fixedIdeal (innerAction D.torus) l) C k}
    (hW : HasLeviType V J δ (genus k F) θ W) {w : W.RationalPoint ψ}
    {m : Place k F → Points k (H ⧸ fixedIdeal (innerAction D.torus) l) F}
    (hm : ∀ x, (w.act (m x)).IsRegularAt x) :
    ∑ᶠ x, ord x (pointHom (m x) (Ideal.Quotient.mk _ ((V j).c 0 0))) = -θ j := by
  let π := Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal (innerAction D.torus) l)
  have h0 (p) := (V j).mk_fixed_eq_zero (apply_root_nonpos hJ hJ') j.2 (hJ j hj) p
  have hc := isComatrix_mk (V := V) hJ hJ' hj
  have hc' : FDComod.IsComatrix (k := k) fun _ _ : Fin 1 ↦
      Ideal.Quotient.mk (fixedIdeal (innerAction D.torus) l) (antipode k ((V j).c 0 0)) :=
    (isComatrix_comp π (V j).isComatrix.transpose_antipode).zero_zero fun p ↦ by
      have h : antipode k (π ((V j).c p.succ 0)) = π (antipode k ((V j).c p.succ 0)) := rfl
      exact h.symm.trans ((congrArg _ (h0 p).2).trans (map_zero _))
  have h1 := RationalPoint.neg_finsum_ord_le hm hc hψ hδ (hW.line_le j hj)
  have h2 := RationalPoint.neg_finsum_ord_le hm hc' hψ hδ (hW.le_line j hj)
  have h3 (x) : ord x (pointHom (m x) (Ideal.Quotient.mk _ (antipode k ((V j).c 0 0)))) =
      -ord x (pointHom (m x) (Ideal.Quotient.mk _ ((V j).c 0 0))) := by
    have h : pointHom (m x) (Ideal.Quotient.mk _ ((V j).c 0 0)) *
        pointHom (m x) (Ideal.Quotient.mk _ (antipode k ((V j).c 0 0))) = 1 := by
      have h := congrArg (pointHom (m x)) (hc.sum_mul_antipode 0 0)
      rw [Fin.sum_univ_one, if_pos rfl, map_mul, map_one] at h
      exact h
    have h' := ord_mul x (left_ne_zero_of_mul_eq_one h) (right_ne_zero_of_mul_eq_one h)
    rw [h, ord_one] at h'
    omega
  simp only [h3, finsum_neg_distrib] at h2
  omega

end HopfAlgebra.CellDatum.HasLeviType
