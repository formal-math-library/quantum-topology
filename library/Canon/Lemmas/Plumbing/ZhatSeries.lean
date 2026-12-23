import Canon.Lemmas.Inertia.Basic
import Canon.Lemmas.Plumbing.VertexCoeff
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The q-series of a negative definite plumbing graph

For a negative definite plumbing graph the exponents of the series of a label lie in one coset
of `ℤ` and are bounded below, each is attained by finitely many vectors, the coefficient depends
only on the class of the label, and the coefficients are integers divided by `2 ^ s` that grow
polynomially, so that the series converges in the unit disc.

## Main statements

* `Plumbing.Graph.IsNegativeDefinite.posInertia_eq_zero`,
  `Plumbing.Graph.IsNegativeDefinite.signature_eq`: the sign and the prefactor of the series.
* `Plumbing.Graph.finite_support_zhatSummand`: every coefficient is a finite sum.
* `Plumbing.Graph.zhatCoeff_congr`: the series of equivalent labels agree.
* `Plumbing.Graph.exists_zhat_powerSeries`: integrality and convergence.
-/

open Matrix

namespace Plumbing

namespace Graph

variable {s : ℕ} {Γ : Graph s}

/-- The linking matrix over the rationals is symmetric. -/
theorem transpose_map_linkingMatrix : (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))ᵀ = (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ)) := by
  rw [← transpose_map, (linkingMatrix_isSymm Γ).eq]

/-- Minus a negative definite linking matrix is positive definite over the reals. -/
theorem IsNegativeDefinite.posDef_real (h : Γ.IsNegativeDefinite) :
    (-(Γ.linkingMatrix.map (Int.cast : ℤ → ℝ))).PosDef := by
  set A : Matrix (Fin s) (Fin s) ℝ := -(Γ.linkingMatrix.map (Int.cast : ℤ → ℝ)) with hA
  have hAq : A = (-(Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))).map (Rat.cast : ℚ → ℝ) := by
    ext i j
    simp [hA]
  have hsymm : Aᵀ = A := by
    rw [hA, transpose_neg, ← transpose_map, (linkingMatrix_isSymm Γ).eq]
  have hnonneg : ∀ x : Fin s → ℝ, 0 ≤ x ⬝ᵥ A *ᵥ x := by
    intro x
    have hc : IsClosed {y : Fin s → ℝ | 0 ≤ y ⬝ᵥ A *ᵥ y} :=
      isClosed_le continuous_const (by fun_prop)
    refine closure_minimal ?_ hc
      (DenseRange.piMap (fun _ : Fin s => Rat.denseRange_cast (𝕜 := ℝ)) x)
    rintro _ ⟨r, rfl⟩
    have h0 := (Matrix.PosDef.posSemidef h).dotProduct_mulVec_nonneg r
    have h1 : ((r ⬝ᵥ (-(Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))) *ᵥ r : ℚ) : ℝ) =
        Pi.map (fun _ (a : ℚ) => (a : ℝ)) r ⬝ᵥ A *ᵥ Pi.map (fun _ (a : ℚ) => (a : ℝ)) r := by
      simp [dotProduct, mulVec, hAq, Pi.map]
    show (0 : ℝ) ≤ _
    rw [← h1]
    exact_mod_cast (by simpa using h0)
  have hpsd : A.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, hsymm])
    (by simpa using hnonneg)
  refine hpsd.posDef_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det A).2 (IsUnit.mk0 _ ?_))
  have hdet : (-(Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.PosDef.isUnit h)).ne_zero
  rw [hAq, show (-(Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))).map (Rat.cast : ℚ → ℝ) = (Rat.castHom ℝ).mapMatrix (-(Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))) from rfl,
    ← RingHom.map_det]
  simpa using hdet

/-- A negative definite linking matrix has no positive eigenvalue. -/
theorem IsNegativeDefinite.posInertia_eq_zero (h : Γ.IsNegativeDefinite) :
    (Γ.linkingMatrix.map (Int.cast : ℤ → ℝ)).posInertia = 0 := by
  rw [posInertia_eq_negInertia_neg, negInertia_eq_card_of_isHermitian h.posDef_real.isHermitian,
    Fintype.card_eq_zero_iff]
  exact ⟨fun ⟨i, hi⟩ => (h.posDef_real.eigenvalues_pos i).le.not_gt hi⟩

/-- The signature of a negative definite linking matrix is minus the number of vertices. -/
theorem IsNegativeDefinite.signature_eq (h : Γ.IsNegativeDefinite) :
    (Γ.linkingMatrix.map (Int.cast : ℤ → ℝ)).signature = -(s : ℤ) := by
  rw [Matrix.signature, h.posInertia_eq_zero, negInertia_eq_posInertia_neg,
    posInertia_eq_card_of_isHermitian h.posDef_real.isHermitian,
    Fintype.card_of_subtype (Finset.univ : Finset (Fin s))
      fun i => by simp [h.posDef_real.eigenvalues_pos i]]
  simp

/-- A negative definite linking matrix is invertible over the rationals. -/
theorem IsNegativeDefinite.isUnit_det (h : Γ.IsNegativeDefinite) : IsUnit (Γ.linkingMatrix.map
    (Int.cast : ℤ → ℚ)).det := by
  refine (Matrix.isUnit_iff_isUnit_det _).1 ?_
  simpa using (Matrix.PosDef.isUnit h)

/-- The weights of a negative definite plumbing graph are negative. -/
theorem IsNegativeDefinite.weight_neg (h : Γ.IsNegativeDefinite) (i : Fin s) :
    Γ.weight i < 0 := by
  have h1 := Matrix.PosDef.diag_pos h (i := i)
  simp [linkingMatrix] at h1
  exact_mod_cast h1

/-- The exponent of a negative definite graph, with `σ = -s`. -/
theorem zhatExponent_eq (h : Γ.IsNegativeDefinite) (l : Fin s → ℤ) :
    Γ.zhatExponent l = (-3 * (s : ℚ) - ∑ v, (Γ.weight v : ℚ)) / 4 -
      (fun v => (l v : ℚ)) ⬝ᵥ (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ (fun v => (l v : ℚ))
          / 4 := by
  rw [zhatExponent, h.signature_eq]
  push_cast
  ring

/-- The square of an entry is bounded by the part of the exponent that depends on the vector. -/
theorem sq_le_dotProduct_inv (h : Γ.IsNegativeDefinite) (l : Fin s → ℤ) (i : Fin s) :
    ((fun v => (l v : ℚ)) ⬝ᵥ (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ (fun v => (l v : ℚ)) ≤
        0) ∧
      (l i : ℚ) ^ 2 ≤ (Γ.weight i : ℚ) *
        ((fun v => (l v : ℚ)) ⬝ᵥ (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ (fun v => (l v :
            ℚ))) := by
  set L : Fin s → ℚ := fun v => (l v : ℚ) with hL
  set y : Fin s → ℚ := (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ L with hy
  set Q : ℚ := L ⬝ᵥ y with hQ
  have hMy : (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ)) *ᵥ y = L := by rw
      [hy, mulVec_mulVec, mul_nonsing_inv _ h.isUnit_det, one_mulVec]
  have hquad : ∀ z : Fin s → ℚ, z ⬝ᵥ (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ)) *ᵥ z ≤ 0 := fun z
      => by
    have h0 := (Matrix.PosDef.posSemidef h).dotProduct_mulVec_nonneg z
    simpa [neg_mulVec] using h0
  have hsymm : ∀ a b : Fin s → ℚ, a ⬝ᵥ (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ)) *ᵥ b = b ⬝ᵥ
      (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ)) *ᵥ a := fun a b => by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm, transpose_map_linkingMatrix]
  have hyQ : y ⬝ᵥ L = Q := dotProduct_comm _ _
  have h0 : Q ≤ 0 := by
    have h1 := hquad y
    rwa [hMy, hyQ] at h1
  have hE : (Pi.single i 1 : Fin s → ℚ) ⬝ᵥ (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ)) *ᵥ Pi.single
      i 1 = (Γ.weight i : ℚ) := by
    rw [mulVec_single_one, single_dotProduct, one_mul]
    simp [linkingMatrix]
  refine ⟨h0, ?_⟩
  have hw : (Γ.weight i : ℚ) < 0 := by exact_mod_cast h.weight_neg i
  have h1 := hquad ((Γ.weight i : ℚ) • y - (l i : ℚ) • Pi.single i 1)
  rw [mulVec_sub, mulVec_smul, mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub] at h1
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul] at h1
  rw [hsymm y (Pi.single i 1), hE, hMy, hyQ, single_dotProduct, one_mul] at h1
  simp only [hL] at h1
  have hprod : (Γ.weight i : ℚ) * ((Γ.weight i : ℚ) * Q - (l i : ℚ) ^ 2) ≤ 0 := by
    nlinarith [h1]
  by_contra hlt
  nlinarith [mul_pos_of_neg_of_neg hw (sub_neg.2 (not_le.1 hlt))]

/-- The exponent is at least the prefactor, and an entry is bounded through the exponent. -/
theorem abs_le_zhatExponent (h : Γ.IsNegativeDefinite) (l : Fin s → ℤ) (i : Fin s) :
    (-3 * (s : ℚ) - ∑ v, (Γ.weight v : ℚ)) / 4 ≤ Γ.zhatExponent l ∧
      ((|l i| : ℤ) : ℚ) ≤ -4 * (Γ.weight i : ℚ) *
        (Γ.zhatExponent l - (-3 * (s : ℚ) - ∑ v, (Γ.weight v : ℚ)) / 4) := by
  obtain ⟨h0, h1⟩ := sq_le_dotProduct_inv h l i
  rw [zhatExponent_eq h]
  refine ⟨by linarith, ?_⟩
  have h2 : |l i| ≤ l i ^ 2 := by simpa using Int.le_self_sq |l i|
  have h3 : ((|l i| : ℤ) : ℚ) ≤ (l i : ℚ) ^ 2 := by exact_mod_cast h2
  linarith

/-- The exponent changes by an integer within a class. -/
theorem zhatExponent_add (h : Γ.IsNegativeDefinite) (a n : Fin s → ℤ) :
    Γ.zhatExponent (a + 2 • Γ.linkingMatrix *ᵥ n) =
      Γ.zhatExponent a - ((a ⬝ᵥ n + n ⬝ᵥ Γ.linkingMatrix *ᵥ n : ℤ) : ℚ) := by
  set A : Fin s → ℚ := fun v => (a v : ℚ) with hA
  set N : Fin s → ℚ := fun v => (n v : ℚ) with hN
  have hMN : (fun v => ((Γ.linkingMatrix *ᵥ n) v : ℚ)) = (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))
      *ᵥ N := by
    funext v
    simp [mulVec, dotProduct, hN]
  have hl : (fun v => ((a + 2 • Γ.linkingMatrix *ᵥ n) v : ℚ)) = A + (2 : ℚ) •
      ((Γ.linkingMatrix.map (Int.cast : ℤ → ℚ)) *ᵥ N) := by
    funext v
    simp [← hMN, hA, two_mul]
  have hint : ((a ⬝ᵥ n + n ⬝ᵥ Γ.linkingMatrix *ᵥ n : ℤ) : ℚ) = A ⬝ᵥ N + N ⬝ᵥ (Γ.linkingMatrix.map
      (Int.cast : ℤ → ℚ)) *ᵥ N := by
    rw [← hMN]
    simp [dotProduct, hA, hN]
  rw [zhatExponent_eq h, zhatExponent_eq h, hl, hint, mulVec_add, mulVec_smul, mulVec_mulVec,
    nonsing_inv_mul _ h.isUnit_det, one_mulVec, add_dotProduct, dotProduct_add, dotProduct_add]
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  have h1 : (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ)) *ᵥ N ⬝ᵥ (Γ.linkingMatrix.map (Int.cast : ℤ →
      ℚ))⁻¹ *ᵥ A = A ⬝ᵥ N := by
    rw [dotProduct_comm ((Γ.linkingMatrix.map (Int.cast : ℤ → ℚ)) *ᵥ N), dotProduct_mulVec, ← mulVec_transpose,
      transpose_map_linkingMatrix, mulVec_mulVec, mul_nonsing_inv _ h.isUnit_det, one_mulVec]
  have h2 : (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ)) *ᵥ N ⬝ᵥ N = N ⬝ᵥ (Γ.linkingMatrix.map
      (Int.cast : ℤ → ℚ)) *ᵥ N := dotProduct_comm _ _
  rw [h1, h2, ← hA]
  ring

/-- Distinct parameters give distinct vectors of a class. -/
theorem injective_add_mulVec (h : Γ.IsNegativeDefinite) (a : Fin s → ℤ) :
    Function.Injective fun n : Fin s → ℤ => a + 2 • Γ.linkingMatrix *ᵥ n := by
  intro n n' hn
  have h1 : Γ.linkingMatrix *ᵥ n = Γ.linkingMatrix *ᵥ n' := by
    funext v
    have := congrFun hn v
    simp [two_mul] at this
    omega
  have h2 : (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ)) *ᵥ (fun v => (n v : ℚ)) =
      (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ)) *ᵥ (fun v => (n' v : ℚ)) := by
    funext v
    have := congrArg (Int.cast : ℤ → ℚ) (congrFun h1 v)
    simpa [mulVec, dotProduct] using this
  have h3 := congrArg ((Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ ·) h2
  simp only [mulVec_mulVec, nonsing_inv_mul _ h.isUnit_det, one_mulVec] at h3
  exact funext fun v => Int.cast_injective (congrFun h3 v)

/-- The vectors below a bound on the exponent lie in a box. -/
theorem finite_zhatExponent_le (h : Γ.IsNegativeDefinite) (B : ℚ) :
    {l : Fin s → ℤ | Γ.zhatExponent l ≤ B}.Finite := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ i : Fin s, -4 * (Γ.weight i : ℚ) *
      (B - (-3 * (s : ℚ) - ∑ v, (Γ.weight v : ℚ)) / 4) ≤ N := by
    obtain ⟨N, hN⟩ := (Set.finite_range fun i : Fin s => -4 * (Γ.weight i : ℚ) *
      (B - (-3 * (s : ℚ) - ∑ v, (Γ.weight v : ℚ)) / 4)).bddAbove
    exact ⟨⌈N⌉₊, fun i => (hN ⟨i, rfl⟩).trans (Nat.le_ceil N)⟩
  refine (Set.Finite.pi fun _ : Fin s => Set.finite_Icc (-(N : ℤ)) N).subset fun l hl i _ => ?_
  obtain ⟨-, h1⟩ := abs_le_zhatExponent h l i
  have hw : (0 : ℚ) ≤ -4 * (Γ.weight i : ℚ) := by
    have : (Γ.weight i : ℚ) < 0 := by exact_mod_cast h.weight_neg i
    linarith
  have h2 : ((|l i| : ℤ) : ℚ) ≤ ((N : ℤ) : ℚ) := by
    rw [Int.cast_natCast]
    exact (h1.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hl _) hw)).trans (hN i)
  exact abs_le.1 (Int.cast_le.1 h2)

/-- Every coefficient of the series is a finite sum. -/
theorem finite_support_zhatSummand (h : Γ.IsNegativeDefinite) (a : Fin s → ℤ) (e : ℚ) :
    (Function.support fun n : Fin s → ℤ =>
      if Γ.zhatExponent (a + 2 • Γ.linkingMatrix *ᵥ n) = e then
        ∏ v, vertexCoeff (Γ.degree v) ((a + 2 • Γ.linkingMatrix *ᵥ n) v)
      else 0).Finite := by
  refine (Set.Finite.preimage ((injective_add_mulVec h a).injOn)
    (finite_zhatExponent_le h e)).subset fun n hn => ?_
  exact ((ite_ne_right_iff.1 hn).1).le

/-- The series of a negative definite graph, without the sign. -/
theorem zhatCoeff_eq (h : Γ.IsNegativeDefinite) (a : Fin s → ℤ) (e : ℚ) :
    Γ.zhatCoeff a e = ∑ᶠ n : Fin s → ℤ,
      if Γ.zhatExponent (a + 2 • Γ.linkingMatrix *ᵥ n) = e then
        ∏ v, vertexCoeff (Γ.degree v) ((a + 2 • Γ.linkingMatrix *ᵥ n) v)
      else 0 := by
  rw [zhatCoeff, h.posInertia_eq_zero, pow_zero, one_mul]

/-- The series depends only on the class of the label. -/
theorem zhatCoeff_congr {a a' : Fin s → ℤ} (hab : Γ.SameSpinCLabel a a') (e : ℚ) :
    Γ.zhatCoeff a' e = Γ.zhatCoeff a e := by
  obtain ⟨m, hm⟩ := hab
  have ha' : ∀ n, a' + 2 • Γ.linkingMatrix *ᵥ n = a + 2 • Γ.linkingMatrix *ᵥ (n + m) := fun n => by
    rw [mulVec_add, smul_add, sub_eq_iff_eq_add.1 hm]
    abel
  rw [zhatCoeff, zhatCoeff]
  congr 1
  exact finsum_eq_of_bijective (· + m) (Equiv.addRight m).bijective fun n => by rw [ha']

/-- **Integrality and convergence.**  The series of a label is `2^{-s} q^Δ` times a power series
in `q` with integer coefficients that converges in the unit disc. -/
theorem exists_zhat_powerSeries (h : Γ.IsNegativeDefinite) (b : Fin s → ℤ) :
    ∃ (Δ : ℚ) (a : ℕ → ℤ),
      (∀ n : ℕ, Γ.zhatCoeff b (Δ + n) = (a n : ℚ) / 2 ^ s) ∧
      (∀ e : ℚ, Γ.zhatCoeff b e ≠ 0 → ∃ n : ℕ, e = Δ + n) ∧
      ∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ => (a n : ℂ) * q ^ n := by
  set C : ℚ := (-3 * (s : ℚ) - ∑ v, (Γ.weight v : ℚ)) / 4 with hC
  have hC_le : ∀ l, C ≤ Γ.zhatExponent l := fun l => by
    rw [zhatExponent_eq h, hC]
    rcases s with _ | s
    · simp
    · linarith [(sq_le_dotProduct_inv h l 0).1]
  set Δ : ℚ := Γ.zhatExponent b + ⌊C - Γ.zhatExponent b⌋ with hΔ
  have hΔC : Δ ≤ C := by
    linarith [Int.floor_le (C - Γ.zhatExponent b)]
  have hint : ∀ e, ∃ z : ℤ, (2 : ℚ) ^ s * Γ.zhatCoeff b e = z := by
    intro e
    rw [zhatCoeff_eq h, finsum_eq_sum _ (finite_support_zhatSummand h b e), Finset.mul_sum]
    choose g hg using exists_int_two_mul_vertexCoeff
    refine ⟨∑ n ∈ (finite_support_zhatSummand h b e).toFinset,
      if Γ.zhatExponent (b + 2 • Γ.linkingMatrix *ᵥ n) = e then
        ∏ v, g (Γ.degree v) ((b + 2 • Γ.linkingMatrix *ᵥ n) v) else 0, ?_⟩
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs
    · rw [Int.cast_prod, ← Finset.prod_congr rfl fun v _ => hg _ _, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · simp
  choose z hz using hint
  refine ⟨Δ, fun n => z (Δ + n), fun n => ?_, fun e he => ?_, fun q hq => ?_⟩
  · rw [← hz, mul_div_cancel_left₀ _ (pow_ne_zero _ two_ne_zero)]
  · rw [zhatCoeff_eq h] at he
    obtain ⟨n, hn⟩ := Function.support_nonempty_iff.2
      fun h0 => he (finsum_eq_zero_of_forall_eq_zero fun n => congrFun h0 n)
    have hn' := (ite_ne_right_iff.1 hn).1
    rw [zhatExponent_add h] at hn'
    obtain ⟨j, hjdef⟩ : ∃ j : ℤ, b ⬝ᵥ n + n ⬝ᵥ Γ.linkingMatrix *ᵥ n = j := ⟨_, rfl⟩
    rw [hjdef] at hn'
    have hj : ⌊C - Γ.zhatExponent b⌋ ≤ -j := by
      have h1 := hC_le (b + 2 • Γ.linkingMatrix *ᵥ n)
      rw [zhatExponent_add h, hjdef] at h1
      have h2 : ((⌊C - Γ.zhatExponent b⌋ : ℤ) : ℚ) ≤ ((-j : ℤ) : ℚ) := by
        have := Int.floor_le (C - Γ.zhatExponent b)
        push_cast at h1 ⊢
        linarith
      exact_mod_cast h2
    obtain ⟨k, hk⟩ := Int.le.dest hj
    refine ⟨k, ?_⟩
    have hk' : ((⌊C - Γ.zhatExponent b⌋ : ℤ) : ℚ) + k = -(j : ℚ) := by exact_mod_cast hk
    linarith
  · obtain ⟨W, hW⟩ : ∃ W : ℕ, ∀ i, -4 * Γ.weight i ≤ (W : ℤ) :=
      ⟨∑ i, (-4 * Γ.weight i).natAbs, fun i => (Int.le_natAbs).trans (by
        exact_mod_cast Finset.single_le_sum (fun j _ => Nat.zero_le ((-4 * Γ.weight j).natAbs))
          (Finset.mem_univ i))⟩
    set D : ℕ := ∑ v, Γ.degree v with hD
    set K : ℝ := 2 ^ s * 4 ^ s * ((2 * W + 1 : ℕ) : ℝ) ^ (s + D) with hK
    have hbound : ∀ n : ℕ, |(z (Δ + n) : ℝ)| ≤ K * ((n : ℝ) + 1) ^ (s + D) := by
      intro n
      have hbox : ∀ l : Fin s → ℤ, Γ.zhatExponent l = Δ + n →
          ∀ i, |l i| ≤ (W : ℤ) * n := by
        intro l hl i
        obtain ⟨-, h1⟩ := abs_le_zhatExponent h l i
        have hw : (0 : ℚ) ≤ -4 * (Γ.weight i : ℚ) := by
          have : (Γ.weight i : ℚ) < 0 := by exact_mod_cast h.weight_neg i
          linarith
        have hWi : -4 * (Γ.weight i : ℚ) ≤ (W : ℚ) := by exact_mod_cast hW i
        have h2 : ((|l i| : ℤ) : ℚ) ≤ (((W : ℤ) * n : ℤ) : ℚ) := by
          rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
          refine h1.trans ((mul_le_mul_of_nonneg_left ?_ hw).trans
            (mul_le_mul_of_nonneg_right hWi (Nat.cast_nonneg n)))
          rw [hl, ← hC]
          linarith
        exact Int.cast_le.1 h2
      set P : ℚ := 4 ^ s * ((W : ℚ) * n + 1) ^ D with hP
      have hterm : ∀ l : Fin s → ℤ, Γ.zhatExponent l = Δ + n →
          |∏ v, vertexCoeff (Γ.degree v) (l v)| ≤ P := by
        intro l hl
        rw [Finset.abs_prod]
        calc ∏ v, |vertexCoeff (Γ.degree v) (l v)|
            ≤ ∏ v : Fin s, 4 * ((W : ℚ) * n + 1) ^ Γ.degree v := by
              refine Finset.prod_le_prod (fun v _ => abs_nonneg _) fun v _ =>
                (abs_vertexCoeff_le _ _).trans ?_
              have : ((|l v| : ℤ) : ℚ) ≤ (((W : ℤ) * n : ℤ) : ℚ) := Int.cast_le.2 (hbox l hl v)
              have h0 : (0 : ℚ) ≤ ((|l v| : ℤ) : ℚ) := by exact_mod_cast abs_nonneg (l v)
              push_cast at this ⊢
              gcongr
          _ = P := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                Finset.prod_pow_eq_pow_sum]
      have hcard : |Γ.zhatCoeff b (Δ + n)| ≤ ((2 * W * n + 1 : ℕ) : ℚ) ^ s * P := by
        rw [zhatCoeff_eq h, finsum_eq_sum _ (finite_support_zhatSummand h b _)]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ P ?_).trans ?_)
        · intro m hm
          rw [Set.Finite.mem_toFinset, Function.mem_support] at hm
          have hm' := (ite_ne_right_iff.1 hm).1
          rw [if_pos hm']
          exact hterm _ hm'
        · rw [nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hc := Finset.card_le_card_of_injOn
            (s := (finite_support_zhatSummand h b (Δ + n)).toFinset)
            (t := Fintype.piFinset fun _ : Fin s => Finset.Icc (-((W : ℤ) * n)) ((W : ℤ) * n))
            (fun m => b + 2 • Γ.linkingMatrix *ᵥ m) ?_ ((injective_add_mulVec h b).injOn)
          · refine le_trans (Nat.cast_le.2 hc) ?_
            rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              Int.card_Icc, show ((W : ℤ) * n + 1 - -((W : ℤ) * n)).toNat = 2 * W * n + 1 by
                have : ((2 * W * n + 1 : ℕ) : ℤ) = (W : ℤ) * n + 1 - -((W : ℤ) * n) := by
                  push_cast; ring
                rw [← this, Int.toNat_natCast]]
            push_cast
            exact le_rfl
          · intro m hm
            rw [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support] at hm
            rw [Finset.mem_coe, Fintype.mem_piFinset]
            exact fun i => Finset.mem_Icc.2 (abs_le.1 (hbox _ (ite_ne_right_iff.1 hm).1 i))
      have hreal : |(z (Δ + n) : ℝ)| ≤ 2 ^ s * (((2 * W * n + 1 : ℕ) : ℝ) ^ s *
          (4 ^ s * ((W : ℝ) * n + 1) ^ D)) := by
        have h1 : |(z (Δ + n) : ℚ)| ≤ 2 ^ s * (((2 * W * n + 1 : ℕ) : ℚ) ^ s * P) := by
          rw [← hz, abs_mul, abs_pow, abs_two]
          exact mul_le_mul_of_nonneg_left hcard (by positivity)
        rw [hP] at h1
        have h2 : ((|(z (Δ + n) : ℚ)| : ℚ) : ℝ) ≤ _ := Rat.cast_le.2 h1
        push_cast at h2 ⊢
        exact h2
      refine hreal.trans ?_
      have e1 : ((2 * W * n + 1 : ℕ) : ℝ) ≤ ((2 * W + 1 : ℕ) : ℝ) * ((n : ℝ) + 1) := by
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) W, Nat.cast_nonneg (α := ℝ) n]
      have e2 : (W : ℝ) * n + 1 ≤ ((2 * W + 1 : ℕ) : ℝ) * ((n : ℝ) + 1) := by
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) W, Nat.cast_nonneg (α := ℝ) n,
          mul_nonneg (Nat.cast_nonneg (α := ℝ) W) (Nat.cast_nonneg (α := ℝ) n)]
      calc (2 : ℝ) ^ s * (((2 * W * n + 1 : ℕ) : ℝ) ^ s * (4 ^ s * ((W : ℝ) * n + 1) ^ D))
          ≤ 2 ^ s * ((((2 * W + 1 : ℕ) : ℝ) * ((n : ℝ) + 1)) ^ s *
            (4 ^ s * (((2 * W + 1 : ℕ) : ℝ) * ((n : ℝ) + 1)) ^ D)) := by gcongr
        _ = K * ((n : ℝ) + 1) ^ (s + D) := by
            rw [hK, pow_add ((n : ℝ) + 1), pow_add ((2 * W + 1 : ℕ) : ℝ), mul_pow, mul_pow]
            ring
    set N : ℕ := s + D
    have hsum : Summable fun n : ℕ => (K * 2 ^ N) * ((n : ℝ) ^ N * ‖q‖ ^ n + ‖q‖ ^ n) :=
      ((summable_pow_mul_geometric_of_norm_lt_one N (by simpa using hq)).add
        (summable_geometric_of_lt_one (norm_nonneg q) hq)).mul_left _
    refine Summable.of_norm_bounded hsum fun n => ?_
    rw [norm_mul, norm_pow, Complex.norm_intCast]
    have hn : ((n : ℝ) + 1) ^ N ≤ 2 ^ N * ((n : ℝ) ^ N + 1) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · norm_num
        nlinarith [one_le_pow₀ (M₀ := ℝ) (n := N) one_le_two,
          pow_nonneg (le_refl (0 : ℝ)) N]
      · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        calc ((n : ℝ) + 1) ^ N ≤ (2 * (n : ℝ)) ^ N := by gcongr; linarith
          _ ≤ _ := by rw [mul_pow]; gcongr; linarith
    calc |(z (Δ + n) : ℝ)| * ‖q‖ ^ n ≤ K * ((n : ℝ) + 1) ^ N * ‖q‖ ^ n :=
          mul_le_mul_of_nonneg_right (hbound n) (by positivity)
      _ ≤ K * (2 ^ N * ((n : ℝ) ^ N + 1)) * ‖q‖ ^ n := by
          gcongr
      _ = _ := by ring

end Graph

end Plumbing
