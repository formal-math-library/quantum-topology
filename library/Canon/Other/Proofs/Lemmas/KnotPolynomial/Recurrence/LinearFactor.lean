import Canon.Other.Proofs.Lemmas.KnotPolynomial.CharacteristicVariety
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesExponents
import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.Limit
import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.Rationality.CutIndependence
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ConwayAlexander.Normalized
import Canon.Other.Proofs.Lemmas.Knot.Tangle.CodeReidemeister
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Recurrence.Eventually

/-!
# The factor `L - 1` of a recurrence polynomial at `t = -1`

A recurrence of the coloured Jones function at `A = -exp (θ / 4n)`, where `A ^ (2 n)` stays at
`exp (θ / 2)`, becomes for large `n` the recurrence at `t = -1` applied to the inverse of the
Alexander polynomial, which does not vanish for small `θ`. So `L = 1` is a root at `t = -1`.

## Main results

* `Canon.eval_one_reduceAtNegOne`
-/

noncomputable section

open Polynomial LaurentPolynomial Filter Topology

namespace Canon

open MelvinMorton QuantumTorus

/-- The values of an integral Laurent polynomial depend continuously on the point. -/
theorem tendsto_eval₂_units {ι : Type*} {F : Filter ι} {u : ι → ℂˣ} {u₀ : ℂˣ}
    (hu : Tendsto (fun i => (u i : ℂ)) F (𝓝 u₀)) (p : ℤ[T;T⁻¹]) :
    Tendsto (fun i => LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (u i) p) F
      (𝓝 (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) u₀ p)) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simpa using hp.add hq
  | C_mul_T n a =>
    simp only [LaurentPolynomial.eval₂_C_mul_T, Units.val_zpow_eq_zpow_val]
    exact (hu.zpow₀ n (.inl u₀.ne_zero)).const_mul _

/-- The coloured Jones polynomial of a knot takes the same value at opposite points. -/
theorem eval₂_coloredJones_neg {D : LinkDiagram} (hK : D.IsKnotDiagram) (hD : D.IsPlanar) (n : ℤ)
    (x : ℂˣ) :
    LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (-x) (D.coloredJones n) =
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ) x (D.coloredJones n) := by
  rw [← AddMonoidAlgebra.sum_coeff_single (D.coloredJones n), map_finsuppSum, map_finsuppSum]
  refine Finsupp.sum_congr fun e he => ?_
  have h4 : (4 : ℤ) ∣ e - 2 * (n - 1) :=
    by_contra fun h => Finsupp.mem_support_iff.1 he (D.coeff_coloredJones_eq_zero hK hD n h)
  have heven : Even e := by
    obtain ⟨k, hk⟩ := h4
    exact ⟨2 * k + (n - 1), by linarith⟩
  rw [LaurentPolynomial.single_eq_C_mul_T, LaurentPolynomial.eval₂_C_mul_T,
    LaurentPolynomial.eval₂_C_mul_T, Even.neg_zpow heven]

/-- At `t = -1` a recurrence polynomial of the coloured Jones function of a knot vanishes at
`L = 1`. -/
theorem eval_one_reduceAtNegOne {K : Knot} {D : LinkDiagram} (hD : D.Represents K.1)
    {α : (ℤ[T;T⁻¹])[X][X]}
    (hα : IsRecurrencePolynomial laurentComplexification variableSquare
      (fun n => laurentComplexification (D.coloredJones n)) α) :
    (reduceAtNegOne α).eval 1 = 0 := by
  classical
  obtain ⟨Δ, hΔ, -⟩ := K.existsUnique_isNormalizedAlexanderPolynomial
  obtain ⟨E, s, v₀, hE, h⟩ := exists_diagram_coloredJones_eq K
  obtain ⟨ε, hε, hΔ0, hlim⟩ := exists_tendstoUniformlyOn_reducedColoredJonesValue hE hΔ h
  have hk := hD.isKnotDiagram_iff.2 K.2
  obtain ⟨L', -, hL'⟩ := id hD
  have hplanar := hL'.isPlanar
  replace hlim := hlim D hD
  have hJ : ∀ N : ℕ, 1 ≤ N → ∀ x : ℂˣ, ((x : ℂ) ^ (2 : ℤ) - (x : ℂ) ^ (-2 : ℤ)) *
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ) x (D.coloredJones N) =
      ((x : ℂ) ^ (2 * N : ℤ) - (x : ℂ) ^ (-(2 * N) : ℤ)) *
        RatFunc.eval (Rat.castHom ℂ) (x : ℂ) (D.reducedColoredJones N) := by
    intro N hN x
    have hq : intLaurentToRatFunc (bracketQInt (N : ℤ)) ≠ 0 := by
      rw [map_ne_zero_iff _ QHolonomicity.intLaurentToRatFunc_injective]
      exact bracketQInt_natCast_ne_zero hN
    have he : D.coloredJones N = bracketQInt N * ∑ l ∈ cutBox E v₀ N,
        colourStateWeight E laurentVariable (laurentVariable ^ (N : ℤ)) s v₀ l := by
      rw [LinkDiagram.coloredJones_eq_of_isIsotopic hD hE (Link.isIsotopic_refl _) hk, h N hN]
    rw [LinkDiagram.reducedColoredJones, he, map_mul, map_mul, mul_div_cancel_left₀ _ hq,
      eval_intLaurentToRatFunc, ← mul_assoc]
    congr 1
    have h2 := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) x)
      (sub_inv_mul_qNat (isUnit_T (R := ℤ) 2).unit N)
    rw [bracketQInt, qInt_natCast]
    simp only [map_mul, map_sub] at h2
    have hT : ∀ k : ℤ, LaurentPolynomial.eval₂ (Int.castRingHom ℂ) x
        (((isUnit_T (R := ℤ) 2).unit ^ k : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = (x : ℂ) ^ (2 * k) := fun k => by
      have hu : Units.map (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) x).toMonoidHom
          (isUnit_T (R := ℤ) 2).unit = x ^ (2 : ℤ) := Units.ext (by simp)
      refine (congrArg Units.val ((map_zpow _ _ k).trans (by rw [hu, ← zpow_mul]))).trans ?_
      rw [Units.val_zpow_eq_zpow_val]
    have h1 := hT 1
    have h1' := hT (-1)
    have hn := hT (N : ℤ)
    have hn' := hT (-(N : ℤ))
    simp only [zpow_one, zpow_neg_one, mul_one, mul_neg] at h1 h1' hn'
    rw [h1, h1', hn, hn'] at h2
    exact h2
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∑ j ∈ α.support,
      (α.coeff j).eval (T (2 * (n : ℤ))) * D.coloredJones ((n : ℤ) + j) = 0 :=
    eventually_atTop.1 (Nat.cofinite_eq_atTop ▸
      Nat.cast_injective.tendsto_cofinite.eventually (eventually_sum_eq_zero hα))
  let r : ℂ → ℂ := fun z => ∑ j ∈ α.support, ((α.coeff j).map atNegOne).eval z
  suffices hr : ∀ θ : ℝ, 0 < θ → θ < ε → r (Complex.exp ((θ : ℂ) / 2)) = 0 by
    refine Polynomial.eq_zero_of_infinite_isRoot _ (((Set.Ioo_infinite hε).image ?_).mono
      (?_ : (fun θ : ℝ => Complex.exp ((θ : ℂ) / 2)) '' Set.Ioo 0 ε ⊆ _))
    · intro a _ b _ hab
      have := congrArg Norm.norm hab
      simp [Complex.norm_exp] at this
      linarith
    · rintro _ ⟨θ, hθ, rfl⟩
      have hsum : (reduceAtNegOne α).eval 1 = ∑ j ∈ α.support, (α.coeff j).map atNegOne := by
        rw [reduceAtNegOne, Polynomial.coe_mapRingHom, Polynomial.eval_map, Polynomial.eval₂_def,
          Polynomial.sum_def]
        simp
      simpa [hsum, Polynomial.eval_finsetSum, r] using hr θ hθ.1 hθ.2
  intro θ hθ0 hθε
  set z := Complex.exp ((θ : ℂ) / 2)
  let x : ℕ → ℂˣ := fun n => expC ((θ : ℂ) / (4 * n))
  let w : ℕ → ℕ → ℂ := fun n j =>
    (x n : ℂ) ^ (2 * ((n + j : ℕ) : ℤ)) - (x n : ℂ) ^ (-(2 * ((n + j : ℕ) : ℤ)))
  let v : ℕ → ℕ → ℂ := fun n j =>
    D.reducedColoredJonesValue ((n + j : ℕ) : ℤ) ((θ : ℂ) / n)
  have hx : Tendsto (fun n => (x n : ℂ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ => (θ : ℂ) / (4 * n)) atTop (𝓝 0) := by
      simpa [div_div] using tendsto_const_div_atTop_nhds_zero_nat ((θ : ℂ) / 4)
    simpa [x, Function.comp_def] using (Complex.continuous_exp.tendsto _).comp h0
  have hw : ∀ j, Tendsto (fun n => w n j) atTop (𝓝 (z - z⁻¹)) := fun j => by
    have h0 : Tendsto (fun n : ℕ => (x n : ℂ) ^ (2 * (j : ℤ))) atTop (𝓝 1) := by
      simpa using hx.zpow₀ (2 * (j : ℤ)) (.inl one_ne_zero)
    have h1 := ((h0.const_mul z).sub ((h0.const_mul z).inv₀ (by
      simp [z])))
    rw [mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hz : (x n : ℂ) ^ (2 * (n : ℤ)) = z := by
      rw [← Units.val_zpow_eq_zpow_val, expC_zpow, val_expC]
      congr 1
      have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
      push_cast
      field_simp
      ring
    simp only [w, zpow_neg, Nat.cast_add, mul_add, zpow_add₀ (x n).ne_zero, hz]
  have hv : ∀ j, Tendsto (fun n => v n j) atTop
      (𝓝 (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (expC θ) Δ)⁻¹) := fun j => by
    have hθmem : (θ : ℂ) ∈ Metric.ball (0 : ℂ) ε := by
      simpa [abs_of_pos hθ0] using hθε
    have hg : Tendsto (fun n : ℕ => (θ : ℂ) / n * ((n + j : ℕ) : ℂ)) atTop
        (𝓝[Metric.ball 0 ε] (θ : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h1 := (tendsto_const_div_atTop_nhds_zero_nat ((θ : ℂ) * j)).const_add (θ : ℂ)
        rw [add_zero] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with n hn
        have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
        push_cast
        field_simp
      · have h1 := (tendsto_const_div_atTop_nhds_zero_nat ((θ : ℂ) * j)).const_add (θ : ℂ)
        rw [add_zero] at h1
        filter_upwards [h1.eventually (Metric.isOpen_ball.mem_nhds hθmem),
          eventually_gt_atTop 0] with n hn hn0
        have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn0.ne'
        rw [show (θ : ℂ) / n * ((n + j : ℕ) : ℂ) = θ + θ * j / n by push_cast; field_simp]
        exact hn
    have hu : TendstoUniformlyOn (fun (n : ℕ) η => D.reducedColoredJonesValue (n + j : ℕ)
        (η / ((n + j : ℕ) : ℂ))) (fun η => (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (expC η)
          Δ)⁻¹) atTop (Metric.ball 0 ε) := fun U hU =>
      (tendsto_add_atTop_nat j).eventually (hlim U hU)
    refine (hu.tendsto_comp (((continuous_eval₂_expC Δ).continuousAt.inv₀
      (hΔ0 _ (mem_ball_zero_iff.1 hθmem))).continuousWithinAt) hg).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : ((n + j : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simp only [v]
    rw [mul_div_cancel_right₀ _ this]
  have hcoef : ∀ j, Tendsto (fun n : ℕ => LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (-x n)
      ((α.coeff j).eval (T (2 * (n : ℤ))))) atTop (𝓝 (((α.coeff j).map atNegOne).eval z)) := by
    intro j
    have hz : ∀ᶠ n in atTop, LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (-x n)
        (T (2 * (n : ℤ))) = z := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [eval₂_T, Even.neg_zpow (even_two_mul _), expC_zpow, val_expC]
      congr 1
      have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
      push_cast
      field_simp
      ring
    have hc : ∀ i, Tendsto (fun n : ℕ => LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (-x n)
        ((α.coeff j).coeff i)) atTop (𝓝 (atNegOne ((α.coeff j).coeff i))) := fun i =>
      tendsto_eval₂_units (u₀ := -1) (by simpa using hx.neg) _
    rw [Polynomial.eval_map, Polynomial.eval₂_def, Polynomial.sum_def]
    refine (tendsto_finsetSum _ fun i _ => (hc i).mul_const (z ^ i)).congr' ?_
    filter_upwards [hz] with n hn
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def, map_sum]
    simp only [map_mul, map_pow, hn]
  have hzero : Tendsto (fun n : ℕ => ∑ j ∈ α.support, LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
      (-x n) ((α.coeff j).eval (T (2 * (n : ℤ)))) * (w n j * v n j)) atTop (𝓝 0) := by
    refine (tendsto_const_nhds (x := (0 : ℂ))).congr' ?_
    filter_upwards [eventually_ge_atTop n₀, eventually_gt_atTop 0] with n hn hn0
    have e := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (-x n)) (hn₀ n hn)
    rw [map_sum, map_zero] at e
    have e2 := congrArg (((x n : ℂ) ^ (2 : ℤ) - (x n : ℂ) ^ (-2 : ℤ)) * ·) e
    simp only [mul_zero, Finset.mul_sum] at e2
    refine e2.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [map_mul, eval₂_coloredJones_neg hk hplanar, show (n : ℤ) + j = ((n + j : ℕ) : ℤ) by simp,
      mul_left_comm, hJ (n + j) (by omega)]
    congr 1
    simp only [w, v, LinkDiagram.reducedColoredJonesValue, x, val_expC,
      show D.numComponents = 1 from hk]
    rw [show (θ : ℂ) / n / 4 = θ / (4 * n) by ring]
    simp
  have hlimit := tendsto_nhds_unique hzero
    (tendsto_finsetSum α.support fun j _ => (hcoef j).mul ((hw j).mul (hv j)))
  rw [← Finset.sum_mul, eq_comm, mul_eq_zero] at hlimit
  refine hlimit.resolve_right (mul_ne_zero ?_ (inv_ne_zero (hΔ0 _ (by
    simpa [abs_of_pos hθ0] using hθε))))
  intro h0
  have h1 : z * z = 1 := by
    have := congrArg (· * z) h0
    simpa [z, sub_mul, sub_eq_zero] using this
  have h2 := congrArg Norm.norm h1
  rw [norm_mul, norm_one, Complex.norm_exp, ← Real.exp_add, Real.exp_eq_one_iff] at h2
  simp at h2
  linarith

end Canon

end
