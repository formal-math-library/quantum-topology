/-
Coordinates of a collar with given periods of the first coordinate and dense second periods.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.AdaptedData.Collar
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Real.Cardinality
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Irrational coordinates of a collar

Let `a₀, a₁` be the values of a class on two periods which generate the lattice of a collar, not
both zero.  For all but countably many `s` the numbers `-a₁ + s a₀`, `a₀ + s a₁` have irrational
quotient.  A linear change of the horizontal coordinates gives the first coordinate the periods
`a₀, a₁` and the second a multiple `±` of these two, the sign making the collar positive for a
given frame.  So the first coordinate field has irrational slope, and the model of the neck
applies.

## Main results

* `SeibergWitten.Cylinder.IsTorusCollar.exists_irrationalCoordinates`.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter Function Manifold

noncomputable section

namespace SeibergWitten.Cylinder

/-- A pair which is not zero turns, for all but countably many `s`, to one with irrational
quotient. -/
theorem exists_irrational_div {a₀ a₁ : ℝ} (h : a₀ ≠ 0 ∨ a₁ ≠ 0) :
    ∃ s : ℝ, Irrational ((-a₁ + s * a₀) / (a₀ + s * a₁)) := by
  have hsub : ∀ r : ℚ, {s : ℝ | -a₁ + s * a₀ = r * (a₀ + s * a₁)}.Subsingleton :=
      fun r s hs t ht => by
    rw [mem_ofPred_eq] at hs ht
    by_contra hst
    have h1 : a₀ - r * a₁ = 0 := by
      refine (mul_eq_zero.1 (?_ : (s - t) * (a₀ - r * a₁) = 0)).resolve_left (sub_ne_zero.2 hst)
      linear_combination hs - ht
    have h2 : a₁ * (1 + (r : ℝ) ^ 2) = 0 := by linear_combination -hs + (s - r) * h1
    have h3 : a₁ = 0 := (mul_eq_zero.1 h2).resolve_right (by positivity)
    rw [h3, mul_zero, sub_zero] at h1
    exact h.elim (· h1) (· h3)
  have hz : {s : ℝ | a₀ + s * a₁ = 0}.Subsingleton := fun s hs t ht => by
    rw [mem_ofPred_eq] at hs ht
    have ha₁ : a₁ ≠ 0 := fun h1 => h.elim (· (by simpa [h1] using hs)) (· h1)
    exact mul_right_cancel₀ ha₁ (by linarith)
  have hc : (Set.range ((↑) : ℚ → ℝ)).Countable := Set.countable_range _
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s ∉ (⋃ r : ℚ, {s : ℝ | -a₁ + s * a₀ = r * (a₀ + s * a₁)}) ∪
      {s : ℝ | a₀ + s * a₁ = 0} := by
    by_contra hall
    push Not at hall
    exact Cardinal.not_countable_real (((countable_iUnion fun r => (hsub r).countable).union
      hz.countable).mono fun s _ => hall s)
  refine ⟨s, fun ⟨r, hr⟩ => hs (Or.inl (mem_iUnion.2 ⟨r, ?_⟩))⟩
  rw [mem_ofPred_eq, hr, div_mul_cancel₀]
  exact fun h0 => hs (Or.inr h0)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A collar read through a linear change of coordinates which keeps the coordinate across. -/
theorem IsTorusCollar.comp_linear {Φ : (Fin 3 → ℝ) → M} {L : AddSubgroup (Fin 3 → ℝ)} {ℓ : ℝ}
    (hΦ : IsTorusCollar I Φ L ℓ) (A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (hA : ∀ y, A y 2 = y 2)
    (hbasis : ∃ b : Fin 2 → Fin 3 → ℝ, b 0 0 * b 1 1 - b 0 1 * b 1 0 ≠ 0 ∧
      ∀ l, l ∈ L.map (A : (Fin 3 → ℝ) →+ (Fin 3 → ℝ)) ↔
        ∃ n : Fin 2 → ℤ, l = (n 0 : ℝ) • b 0 + (n 1 : ℝ) • b 1) :
    IsTorusCollar I (Φ ∘ A.symm) (L.map (A : (Fin 3 → ℝ) →+ (Fin 3 → ℝ))) ℓ := by
  have hs : ∀ y, A.symm y 2 = y 2 := fun y => by
    conv_rhs => rw [← A.apply_symm_apply y]
    exact (hA _).symm
  have hmaps : MapsTo A.symm (slab ℓ) (slab ℓ) := fun y hy => by
    rwa [mem_slab, hs]
  have hAd : ∀ y, HasMFDerivAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) A.symm y
      (A.symm : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) := fun y =>
    hasMFDerivAt_iff_hasFDerivAt.2 A.symm.hasFDerivAt
  refine ⟨hΦ.contMDiffOn.comp A.symm.contDiff.contMDiff.contMDiffOn hmaps, fun y hy => ?_,
    ?_, fun y hy z hz => ?_, hbasis⟩
  · have h := ((hΦ.contMDiffAt (hmaps hy)).mdifferentiableAt (by simp)).hasMFDerivAt.comp y (hAd y)
    rw [h.mfderiv]
    exact (hΦ.bijective_mfderiv _ (hmaps hy)).comp A.symm.bijective
  · rintro l ⟨m, hm, rfl⟩
    exact (hA m).trans (hΦ.horizontal m hm)
  · show Φ (A.symm y) = Φ (A.symm z) ↔ _
    rw [hΦ.eq_iff _ (hmaps hy) _ (hmaps hz), ← map_sub]
    refine ⟨fun h => ⟨_, h, A.apply_symm_apply _⟩, ?_⟩
    rintro ⟨m, hm, hmz⟩
    rw [← hmz]
    exact (A.symm_apply_apply m).symm ▸ hm

/-- The matrix of the coordinate fields after a linear change of coordinates. -/
theorem IsTorusCollar.collarMatrix_comp_linear [IsManifold I ∞ M] {Φ : (Fin 3 → ℝ) → M}
    {L : AddSubgroup (Fin 3 → ℝ)} {ℓ : ℝ} (hΦ : IsTorusCollar I Φ L ℓ)
    {e : Fin 3 → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)
    (B : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) {y : Fin 3 → ℝ} (hy : B y ∈ slab ℓ) :
    collarMatrix he (Φ ∘ B) y =
      (Matrix.of fun j i => B (Pi.single j 1) i) * collarMatrix he Φ (B y) := by
  ext j k
  have hBd : HasMFDerivAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) B y B :=
    hasMFDerivAt_iff_hasFDerivAt.2 B.hasFDerivAt
  set D : (Fin 3 → ℝ) →L[ℝ] TangentSpace I (Φ (B y)) := mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ (B y) with hD
  have h := (((hΦ.contMDiffAt hy).mdifferentiableAt (by simp)).hasMFDerivAt.comp y hBd).mfderiv
  show he.coeff k (Φ (B y)) (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I (Φ ∘ B) y (Pi.single j 1)) = _
  rw [h, Matrix.mul_apply]
  show he.coeff k (Φ (B y)) (D (B (Pi.single j 1))) = _
  conv_lhs => rw [pi_eq_sum_univ' (B (Pi.single j 1))]
  simp only [map_sum, map_smul, smul_eq_mul, Matrix.of_apply]
  rfl

/-- A change of coordinates fixing the coordinate across, with given first two columns. -/
theorem exists_planeEquiv (u v : Fin 3 → ℝ) (hu : u 2 = 0) (hv : v 2 = 0)
    (h : u 0 * v 1 - u 1 * v 0 ≠ 0) :
    ∃ T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ), T (Pi.single 0 1) = u ∧ T (Pi.single 1 1) = v ∧
      T (Pi.single 2 1) = Pi.single 2 1 ∧ (∀ y, T y 2 = y 2) ∧
      LinearMap.det (T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) = u 0 * v 1 - u 1 * v 0 := by
  set P : Matrix (Fin 3) (Fin 3) ℝ := !![u 0, v 0, 0; u 1, v 1, 0; 0, 0, 1] with hP
  have hdet : P.det = u 0 * v 1 - u 1 * v 0 := by
    simp [hP, Matrix.det_fin_three]
    ring
  let T₀ := Matrix.toLinearEquiv' P (Matrix.invertibleOfIsUnitDet P (hdet ▸ isUnit_iff_ne_zero.2 h))
  have hT : ∀ y, T₀.toContinuousLinearEquiv y = Matrix.mulVec P y := fun y => rfl
  refine ⟨T₀.toContinuousLinearEquiv, ?_, ?_, ?_, fun y => ?_, ?_⟩
  · rw [hT, Matrix.mulVec_single_one]
    funext i
    fin_cases i <;> simp [hP, hu]
  · rw [hT, Matrix.mulVec_single_one]
    funext i
    fin_cases i <;> simp [hP, hv]
  · rw [hT, Matrix.mulVec_single_one]
    funext i
    fin_cases i <;> simp [hP]
  · rw [hT]
    simp [hP, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · rw [← hdet, ← LinearMap.det_toLin']
    rfl

/-- **Irrational coordinates**: the first coordinate takes the given values on the periods and
the periods of the second are dense. -/
theorem IsTorusCollar.exists_irrationalCoordinates [IsManifold I ∞ M] [FiniteDimensional ℝ E]
    [BoundarylessManifold I M] {Φ : (Fin 3 → ℝ) → M}
    {L : AddSubgroup (Fin 3 → ℝ)} {ℓ : ℝ} (hΦ : IsTorusCollar I Φ L ℓ)
    {b : Fin 2 → Fin 3 → ℝ} (hb : b 0 0 * b 1 1 - b 0 1 * b 1 0 ≠ 0)
    (hL : ∀ l, l ∈ L ↔ ∃ n : Fin 2 → ℤ, l = (n 0 : ℝ) • b 0 + (n 1 : ℝ) • b 1)
    {a₀ a₁ : ℝ} (ha : a₀ ≠ 0 ∨ a₁ ≠ 0)
    (hℓ : 0 < ℓ) {e : Fin 3 → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ) :
    ∃ A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ),
      (∀ y, A y 2 = y 2) ∧ A (Pi.single 2 1) = Pi.single 2 1 ∧ A (b 0) 0 = a₀ ∧ A (b 1) 0 = a₁ ∧
      IsTorusCollar I (Φ ∘ A.symm) (L.map (A : (Fin 3 → ℝ) →+ (Fin 3 → ℝ))) ℓ ∧
      (∀ y ∈ slab ℓ, 0 < (collarMatrix he (Φ ∘ A.symm) y).det) ∧
      Dense ((fun l : Fin 3 → ℝ => l 1) ''
        {l | l ∈ L.map (A : (Fin 3 → ℝ) →+ (Fin 3 → ℝ)) ∧ l 2 = 0}) := by
  set D := b 0 0 * b 1 1 - b 0 1 * b 1 0 with hD
  have hb2 : ∀ i, b i 2 = 0 := fun i => by
    refine hΦ.horizontal _ ((hL _).2 ⟨Pi.single i 1, ?_⟩)
    fin_cases i <;> simp
  set m : (Fin 3 → ℝ) → ℝ := fun y => (collarMatrix he Φ y).det with hm
  have h0 : (0 : Fin 3 → ℝ) ∈ slab ℓ := by simpa [mem_slab] using hℓ
  have hcont : ContinuousOn m (slab ℓ) := fun y hy => by
    refine ContinuousAt.continuousWithinAt ?_
    have h : ∀ j k, ContinuousAt (fun y => collarMatrix he Φ y j k) y := fun j k =>
      (hΦ.contDiffAt_collarMatrix he hy j k).continuousAt
    simp only [hm, Matrix.det_fin_three]
    fun_prop
  have hconn : IsPreconnected (slab ℓ) := by
    have h : slab ℓ = (LinearMap.proj 2 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) ⁻¹' Ioo (-ℓ) ℓ := by
      ext y
      simp [slab, abs_lt]
    rw [h]
    exact ((convex_Ioo _ _).linear_preimage _).isPreconnected
  have hne : ∀ y ∈ slab ℓ, m y ≠ 0 := fun y hy => hΦ.det_collarMatrix_ne_zero he hy
  have hsame : ∀ y ∈ slab ℓ, 0 < m 0 * m y := fun y hy => by
    rcases lt_or_gt_of_ne (hne 0 h0) with hn | hp
    · refine mul_pos_of_neg_of_neg hn ((hne y hy).lt_or_gt.resolve_right fun h => ?_)
      obtain ⟨z, hz, hz0⟩ := hconn.intermediate_value h0 hy hcont ⟨hn.le, h.le⟩
      exact hne z hz hz0
    · refine mul_pos hp ((hne y hy).lt_or_gt.resolve_left fun h => ?_)
      obtain ⟨z, hz, hz0⟩ := hconn.intermediate_value hy h0 hcont ⟨h.le, hp.le⟩
      exact hne z hz hz0
  obtain ⟨s, hs⟩ := exists_irrational_div ha
  set σ : ℝ := if 0 < D * m 0 then 1 else -1 with hσ
  have hσD : 0 < σ * (D * m 0) := by
    rcases lt_or_gt_of_ne (mul_ne_zero hb (hne 0 h0)) with h | h
    · rw [hσ, if_neg (not_lt.2 h.le)]; linarith
    · rw [hσ, if_pos h]; linarith
  set p : ℝ := σ * (-a₁ + s * a₀) with hp
  set q : ℝ := σ * (a₀ + s * a₁) with hq
  have hΔ : (a₀ * q - a₁ * p : ℝ) = σ * (a₀ ^ 2 + a₁ ^ 2) := by rw [hp, hq]; ring
  have hsq : 0 < a₀ ^ 2 + a₁ ^ 2 := by
    rcases ha with h | h <;> positivity
  have hΔ0 : (a₀ * q - a₁ * p : ℝ) ≠ 0 := by
    rw [hΔ]
    exact mul_ne_zero (left_ne_zero_of_mul hσD.ne') hsq.ne'
  obtain ⟨T, hT0, hT1, hTe, hT2, hTd⟩ := exists_planeEquiv (b 0) (b 1) (hb2 0) (hb2 1) hb
  obtain ⟨U, hU0, hU1, hUe, hU2, hUd⟩ :=
    exists_planeEquiv ![a₀, p, 0] ![a₁, q, 0] rfl rfl (by simpa [mul_comm p] using hΔ0)
  let A := T.symm.trans U
  have hA0 : A (b 0) = ![a₀, p, 0] := by
    show U (T.symm (b 0)) = _
    rw [← hT0, T.symm_apply_apply, hU0]
  have hA1 : A (b 1) = ![a₁, q, 0] := by
    show U (T.symm (b 1)) = _
    rw [← hT1, T.symm_apply_apply, hU1]
  have hA2 : ∀ y, A y 2 = y 2 := fun y => by
    show U (T.symm y) 2 = _
    rw [hU2, ← hT2 (T.symm y), T.apply_symm_apply]
  have hLA : ∀ l, l ∈ L.map (A : (Fin 3 → ℝ) →+ (Fin 3 → ℝ)) ↔
      ∃ n : Fin 2 → ℤ, l = (n 0 : ℝ) • A (b 0) + (n 1 : ℝ) • A (b 1) := fun l => by
    constructor
    · rintro ⟨m, hm, rfl⟩
      obtain ⟨n, rfl⟩ := (hL m).1 hm
      exact ⟨n, by show A _ = _; simp only [map_add, map_smul]⟩
    · rintro ⟨n, rfl⟩
      exact ⟨_, (hL _).2 ⟨n, rfl⟩, by show A _ = _; simp only [map_add, map_smul]⟩
  have hcol := hΦ.comp_linear A hA2 ⟨fun i => A (b i), by simpa [hA0, hA1, mul_comm] using hΔ0, hLA⟩
  have hAe : A (Pi.single 2 1) = Pi.single 2 1 := by
    show U (T.symm (Pi.single 2 1)) = _
    conv_lhs => rw [← hTe]
    rw [T.symm_apply_apply, hUe]
  refine ⟨A, hA2, hAe, by rw [hA0]; simp, by rw [hA1]; simp, hcol, fun y hy => ?_, ?_⟩
  · have hy' : A.symm y ∈ slab ℓ := by
      have h : A.symm y 2 = y 2 := by
        conv_rhs => rw [← A.apply_symm_apply y]
        exact (hA2 _).symm
      rwa [mem_slab, h]
    rw [show (Φ ∘ A.symm) = Φ ∘ (A.symm : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ) from rfl,
      hΦ.collarMatrix_comp_linear he _ hy', Matrix.det_mul]
    refine (mul_pos_iff_of_pos_right (mul_self_pos.2 (hne 0 h0))).1 ?_
    have hM : (Matrix.of fun j i => (A.symm : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ) (Pi.single j 1) i) =
        (LinearMap.toMatrix' (A.symm : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)))ᵀ := by
      ext j i
      simp [LinearMap.toMatrix'_apply]
    have hsymm : LinearMap.det (A.symm : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) *
        (a₀ * q - a₁ * p) = D := by
      have hUT : (A.symm : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) ∘ₗ (U : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
          = (T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) := by
        refine LinearMap.ext fun y => ?_
        show T (U.symm (U y)) = T y
        rw [U.symm_apply_apply]
      have := congrArg LinearMap.det hUT
      rw [LinearMap.det_comp, hUd, hTd] at this
      simpa [hD, mul_comm p] using this
    rw [hM, Matrix.det_transpose, LinearMap.det_toMatrix']
    have hΔσ : 0 < σ * (a₀ * q - a₁ * p) := by
      rw [hΔ, ← mul_assoc]
      exact mul_pos (mul_self_pos.2 (left_ne_zero_of_mul hσD.ne')) hsq
    rw [← hsymm] at hσD
    set d := LinearMap.det (A.symm : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
    have hd : 0 < d * m 0 := (mul_pos_iff_of_pos_right hΔσ).1 (by linarith)
    show 0 < d * m (A.symm y) * (m 0 * m 0)
    linarith [mul_pos hd (hsame _ hy')]
  · have hirr : Irrational (p / q) := by
      rw [hp, hq, mul_div_mul_left _ _ (left_ne_zero_of_mul hσD.ne')]
      exact hs
    refine (dense_addSubgroupClosure_pair_iff.2 hirr).mono ?_
    intro x hx
    obtain ⟨m, n, hmn⟩ := AddSubgroup.mem_closure_pair.1 hx
    refine ⟨(m : ℝ) • A (b 0) + (n : ℝ) • A (b 1), ⟨(hLA _).2 ⟨![m, n], by simp⟩, ?_⟩, ?_⟩
    · simp [hA0, hA1]
    · rw [← hmn]
      simp [hA0, hA1, zsmul_eq_mul]

end SeibergWitten.Cylinder
