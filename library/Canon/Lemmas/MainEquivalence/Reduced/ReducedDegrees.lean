import Canon.Lemmas.MainEquivalence.Reduced.Degrees
import Canon.Lemmas.MainEquivalence.Reduced.HighestWeights
import Canon.Lemmas.MainEquivalence.Reduced.LineDegree

/-!
# Degrees of reduced Borel forms

A torsor under a reductive group on a curve has a Borel form in which the degrees of the simple
roots are bounded below. The bounds for the first cohomology of fundamental representations then
give the degrees of the highest weights, in a range that is deep in the dominant cone.

## Main results

* `HopfAlgebra.CellDatum.FundamentalRep.degree_le_of_lineDegreeLE`
* `HopfAlgebra.CellDatum.FundamentalRep.lineDegreeLE_of_degree_le`
* `HopfAlgebra.CellDatum.exists_forall_lineDegreeLE_iff`
-/

noncomputable section

universe u

open AlgebraicSet CurveField PositiveGradedBialgebra TensorProduct
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)
open Multiplicative (ofAdd)

namespace HopfAlgebra.CellDatum

variable {k H F : Type u} {ι X Y : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [AddCommGroup Y] [Field F] [Algebra k F] {D : CellDatum k H ι X Y} {b : D.P.Base}

/-- The matrix of the point of a Borel form. -/
theorem BorelForm.pointHom_point (β : D.BorelForm F b) {n : ℕ} {c : Fin n → Fin n → H}
    {χ : Fin n → X} (hc : FDComod.IsComatrix (k := k) c)
    (hχ : ∀ p q, D.torus (c p q) = if p = q then AddMonoidAlgebra.single (χ p) 1 else 0)
    (x : Place k F) (p q : Fin n) : pointHom (β.point x) (c p q) =
      pointMatrix c (β.unipotent x) p q * β.torus x (ofAdd (χ q)) := by
  change pointMatrix c (β.point x) p q = _
  rw [BorelForm.point, pointMatrix_mul hc, D.pointMatrix_tor hχ, Matrix.mul_diagonal]

variable [IsAlgClosed k] [IsCurveField k F] {C : TwoChartCurve k} {ψ : k ⊗[k] C.A →ₐ[k] F}
  (hψ : TwoChartCurve.IsFunctionField ψ) {T : TwoChartTorsor H C k} {s : T.RationalPoint ψ}
  {β : D.BorelForm F b} (hβ : ∀ x, (s.act (β.point x)).IsRegularAt x) {δ : ℕ}
  (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.coord k)))) [Finite ι] [D.P.IsReduced]

include hψ hβ hδ

/-- The bound for the first cohomology bounds the degree of the highest weight. -/
theorem FundamentalRep.degree_le_of_lineDegreeLE {i : ι} {n : ℕ} (V : D.FundamentalRep b i n)
    {θ : ℤ} (h : T.LineDegreeLE V.c δ (genus k F) θ) : β.degree (V.weight 0) ≤ θ := by
  obtain ⟨r, hr⟩ := b.exists_forall_root'_pos
  have h1 (x : Place k F) (p) : pointHom (β.point x) (V.c p 0) =
      if p = 0 then β.torus x (ofAdd (V.weight 0)) else 0 := by
    rw [β.pointHom_point V.isComatrix V.torus_c, D.pointMatrix_apply_of_le V.torus_c V.isComatrix hr
      (β.unipotent_mem x) (V.toLinearMap_weight_le hr p), Matrix.one_apply]
    split_ifs <;> simp
  refine TwoChartTorsor.le_of_lineDegreeLE hψ V.isComatrix hβ (a := Pi.single 0 1)
    (t := fun x ↦ β.torus x (ofAdd (V.weight 0))) (by simp)
    (fun x ↦ ((β.torus x).toHomUnits (ofAdd (V.weight 0))).ne_zero)
    (β.finite_torus.subset fun x hx h ↦ hx (by simp [h])) (fun x v hv ↦ ?_) hδ h
  simpa [h1, Pi.single_apply] using hv 0

/-- The bound for the first cohomology holds if the degree of the highest weight has it and the
degrees of the other weights are small. -/
theorem FundamentalRep.lineDegreeLE_of_degree_le [CharZero k] {i : ι} {n : ℕ}
    (V : D.FundamentalRep b i n) (hi : i ∈ b.support) {θ : ℤ} (h : β.degree (V.weight 0) ≤ θ)
    (h' : ∀ p ≠ 0, 2 * (genus k F : ℤ) - 2 + δ < θ - β.degree (V.weight p)) :
    T.LineDegreeLE V.c δ (genus k F) θ := by
  obtain ⟨r, hr⟩ := b.exists_forall_root'_pos
  let a (p) := D.P.toLinearMap (V.weight p) r
  have ha (p) : a p ≤ a 0 := V.toLinearMap_weight_le hr p
  have hdiag (x : Place k F) (p) : pointHom (β.point x) (V.c p p) =
      β.torus x (ofAdd (V.weight p)) := by
    rw [β.pointHom_point V.isComatrix V.torus_c, D.pointMatrix_apply_of_le V.torus_c V.isComatrix hr
      (β.unipotent_mem x) le_rfl, Matrix.one_apply_eq, one_mul]
  have hdeg (p) : β.degree (V.weight p) = -∑ᶠ x, ord x (pointHom (β.point x) (V.c p p)) := by
    simp only [hdiag]
    rfl
  refine TwoChartTorsor.lineDegreeLE_of_triangular hψ V.isComatrix hβ
    (deg := fun p ↦ (a 0 - a p).toNat) (fun x p q hpq ↦ ?_) hδ (e := 0) (fun p hp ↦ ?_)
    (hdeg 0 ▸ h) fun p hp ↦ ?_
  · by_contra hn
    rw [not_or, not_lt] at hn
    have h1 : a p ≤ a q := by
      have := ha p
      have := ha q
      omega
    rw [β.pointHom_point V.isComatrix V.torus_c, D.pointMatrix_apply_of_le V.torus_c V.isComatrix hr
      (β.unipotent_mem x) h1, Matrix.one_apply_ne hn.1, zero_mul] at hpq
    exact hpq rfl
  · obtain ⟨m, hm, h1⟩ := V.exists_eq_add p hp
    have h2 : a 0 = a p + ∑ j ∈ b.support, m j • D.P.root' j r := by
      simp only [a]
      rw [h1, map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply]
      exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by rw [map_nsmul, LinearMap.smul_apply])
    have h3 : 0 < ∑ j ∈ b.support, m j • D.P.root' j r :=
      Finset.sum_pos' (fun j hj ↦
        nsmul_nonneg (hr j (RootPairing.Base.isPos_of_mem_support hj)).le _)
        ⟨i, hi, nsmul_pos (hr i (RootPairing.Base.isPos_of_mem_support hi)) hm.ne'⟩
    omega
  · have h1 := h' p hp
    rw [hdeg] at h1
    have := isDedekindDomain_self_tensor k C.A₀
    have := isDedekindDomain_self_tensor k C.A₁
    have h2 := (poleDivisor_spec (k := k) hψ.transcendental).2.2
    rw [← hδ] at h2
    have h3 := Int.emod_lt_of_pos (θ - 1) h2
    have h4 := Int.mul_ediv_add_emod (θ - 1) δ
    linarith [mul_comm ((θ - 1) / δ) (δ : ℤ)]

omit hβ in
/-- **Degrees of reduced Borel forms.** For a vector that is deep in the dominant cone the bounds
for the first cohomology hold exactly if the degrees of the highest weights are at most its
entries. -/
theorem exists_forall_lineDegreeLE_iff [CharZero k] {n : b.support → ℕ}
    (V : ∀ i : b.support, D.FundamentalRep b i (n i)) :
    ∃ N : ℚ, ∀ θ : b.support → ℤ, (∀ i, N ≤ ∑ j, weightMatrix V i j * θ j) →
      ∀ (T : TwoChartTorsor H C k) (s : T.RationalPoint ψ) (β : D.BorelForm F b),
        (∀ x, (s.act (β.point x)).IsRegularAt x) →
        (∀ i ∈ b.support, -(2 * genus k F : ℤ) ≤ β.degree (D.P.root i)) →
        ((∀ i, T.LineDegreeLE (V i).c δ (genus k F) (θ i)) ↔
          ∀ i, β.degree ((V i).weight 0) ≤ θ i) ∧
        ((∀ i, β.degree ((V i).weight 0) ≤ θ i) → ∀ i,
          (T.LineDegreeLE (V i).c δ (genus k F) (θ i - 1) ↔
            β.degree ((V i).weight 0) ≤ θ i - 1)) := by
  obtain ⟨N, hN⟩ := exists_forall_lt_sub_weight V (c := 2 * genus k F) (by positivity)
    (2 * (genus k F : ℤ) - 1 + δ)
  refine ⟨N, fun θ hθ T s β hβ hred ↦ ⟨⟨fun h i ↦ (V i).degree_le_of_lineDegreeLE hψ hβ hδ (h i),
    fun h i ↦ (V i).lineDegreeLE_of_degree_le hψ hβ hδ i.2 (h i) fun p hp ↦ ?_⟩, fun h i ↦
      ⟨(V i).degree_le_of_lineDegreeLE hψ hβ hδ, fun h' ↦
        (V i).lineDegreeLE_of_degree_le hψ hβ hδ i.2 h' fun p hp ↦ ?_⟩⟩⟩
  all_goals
    have := hN θ hθ β.degree hred h i p hp
    omega

end HopfAlgebra.CellDatum

end
