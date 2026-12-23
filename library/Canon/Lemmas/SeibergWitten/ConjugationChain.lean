/-
Unit maps joined by a homotopy are conjugate by a smooth map to the unit quaternions.
-/
import Canon.Lemmas.SeibergWitten.DirectionDerivative
import Canon.Lemmas.SeibergWitten.SpinorConjugation
import Canon.Lemmas.SeibergWitten.UnitChain

/-!
# Conjugating homotopic unit maps into each other

Maps to the unit sphere of `ℝ³` are read as maps to the imaginary unit quaternions.

## Main results

* `SeibergWitten.star_turn_mul_imQ_mul_turn`: for unit vectors `a`, `b` which are not antipodal the
  quaternion `1 - a b`, divided by its norm, conjugates `a` into `b`.
* `SeibergWitten.exists_normSq_eq_one_conjugating`: any two unit vectors are conjugate by a unit
  quaternion.
* `SeibergWitten.exists_conjugating_of_continuousOn`: two smooth unit maps which are joined by a
  homotopy of unit maps over a compact set are conjugate, near that set, by a smooth map to the
  unit quaternions.
* `SeibergWitten.eq_re_add_smul_imQ_of_commute`: a quaternion commuting with a unit imaginary
  quaternion is a complex number of that imaginary unit.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Quaternion

noncomputable section

namespace SeibergWitten

/-- The squared norm of `1 - a b` for unit vectors `a` and `b`. -/
theorem normSq_one_sub_imQ_mul_imQ {a b : Fin 3 → ℝ} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) :
    normSq (1 - imQ a * imQ b) = 2 * (1 + a ⬝ᵥ b) := by
  simp only [dotProduct, Fin.sum_univ_three] at ha hb ⊢
  simp [Quaternion.normSq_def', imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  linear_combination (b 0 * b 0 + b 1 * b 1 + b 2 * b 2) * ha + hb

/-- The square of a unit imaginary quaternion is minus one. -/
theorem imQ_mul_self_of_dotProduct_self {a : Fin 3 → ℝ} (ha : a ⬝ᵥ a = 1) :
    imQ a * imQ a = -1 := by
  rw [imQ_mul_imQ_eq, ha, cross_self]
  ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]

/-- For unit vectors `a`, `b` which are not antipodal the quaternion `1 - a b`, divided by its
norm, conjugates `a` into `b`. -/
theorem star_turn_mul_imQ_mul_turn {a b : Fin 3 → ℝ} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1)
    (hab : 0 < 1 + a ⬝ᵥ b) :
    let q := (Real.sqrt (2 * (1 + a ⬝ᵥ b)))⁻¹ • (1 - imQ a * imQ b)
    normSq q = 1 ∧ imQ b = star q * imQ a * q := by
  intro q
  have hq : normSq q = 1 := by
    rw [Quaternion.normSq_smul, normSq_one_sub_imQ_mul_imQ ha hb, inv_pow,
      Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]
  refine ⟨hq, ?_⟩
  have hswap : imQ a * (1 - imQ a * imQ b) = (1 - imQ a * imQ b) * imQ b := by
    rw [mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, imQ_mul_self_of_dotProduct_self ha,
      mul_assoc, imQ_mul_self_of_dotProduct_self hb]
    noncomm_ring
  have h1 : imQ a * q = q * imQ b := by
    simp only [q, mul_smul_comm, smul_mul_assoc, hswap]
  rw [mul_assoc, h1, ← mul_assoc, Quaternion.star_mul_self, hq, Quaternion.coe_one, one_mul]

/-- Any two unit vectors are conjugate by a unit quaternion. -/
theorem exists_normSq_eq_one_conjugating {a b : Fin 3 → ℝ} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) :
    ∃ q : ℍ[ℝ], normSq q = 1 ∧ imQ b = star q * imQ a * q := by
  rcases lt_or_ge 0 (1 + a ⬝ᵥ b) with hab | hab
  · exact ⟨_, star_turn_mul_imQ_mul_turn ha hb hab⟩
  · have hb' : b = -a := by
      simp only [dotProduct, Fin.sum_univ_three] at ha hb hab
      have h0 : b 0 + a 0 = 0 := by
        nlinarith [sq_nonneg (b 0 + a 0), sq_nonneg (b 1 + a 1), sq_nonneg (b 2 + a 2)]
      have h1 : b 1 + a 1 = 0 := by
        nlinarith [sq_nonneg (b 0 + a 0), sq_nonneg (b 1 + a 1), sq_nonneg (b 2 + a 2)]
      have h2 : b 2 + a 2 = 0 := by
        nlinarith [sq_nonneg (b 0 + a 0), sq_nonneg (b 1 + a 1), sq_nonneg (b 2 + a 2)]
      funext j
      fin_cases j
      · exact eq_neg_of_add_eq_zero_left h0
      · exact eq_neg_of_add_eq_zero_left h1
      · exact eq_neg_of_add_eq_zero_left h2
    -- a unit vector orthogonal to `a`
    obtain ⟨c, hc, hac⟩ : ∃ c : Fin 3 → ℝ, c ⬝ᵥ c = 1 ∧ a ⬝ᵥ c = 0 := by
      by_cases h : a 0 = 0 ∧ a 1 = 0
      · exact ⟨![1, 0, 0], by simp [dotProduct, Fin.sum_univ_three],
          by simp [dotProduct, Fin.sum_univ_three, h.1]⟩
      · have hpos : 0 < a 0 ^ 2 + a 1 ^ 2 := by
          rcases not_and_or.1 h with h' | h'
          · nlinarith [sq_pos_of_ne_zero h', sq_nonneg (a 1)]
          · nlinarith [sq_pos_of_ne_zero h', sq_nonneg (a 0)]
        refine ⟨(Real.sqrt (a 0 ^ 2 + a 1 ^ 2))⁻¹ • ![-a 1, a 0, 0], ?_, ?_⟩
        · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
            ← mul_inv, Real.mul_self_sqrt hpos.le]
          simp [dotProduct, Fin.sum_univ_three]
          field_simp
          ring
        · rw [dotProduct_smul]
          simp [dotProduct, Fin.sum_univ_three]
          right
          ring
    refine ⟨imQ c, ?_, ?_⟩
    · simp only [dotProduct, Fin.sum_univ_three] at hc
      simp [Quaternion.normSq_def', imQ_re, imQ_imI, imQ_imJ, imQ_imK]
      linarith
    · subst hb'
      simp only [dotProduct, Fin.sum_univ_three] at hc hac
      ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
      · ring
      · linear_combination a 0 * hc - 2 * c 0 * hac
      · linear_combination a 1 * hc - 2 * c 1 * hac
      · linear_combination a 2 * hc - 2 * c 2 * hac

/-- A quaternion commuting with a unit imaginary quaternion `a` is the sum of a real multiple of
one and a real multiple of `a`, and its squared norm is the sum of their squares. -/
theorem eq_re_add_smul_imQ_of_commute {G : ℍ[ℝ]} {a : Fin 3 → ℝ} (ha : a ⬝ᵥ a = 1)
    (h : imQ a * G = G * imQ a) :
    G = (G.re : ℍ[ℝ]) + (imVec G ⬝ᵥ a) • imQ a ∧
      normSq G = G.re ^ 2 + (imVec G ⬝ᵥ a) ^ 2 := by
  have hI := congrArg QuaternionAlgebra.imI h
  have hJ := congrArg QuaternionAlgebra.imJ h
  have hK := congrArg QuaternionAlgebra.imK h
  simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] at hI hJ hK
  simp only [dotProduct, Fin.sum_univ_three] at ha
  have hx : G.imI = (imVec G ⬝ᵥ a) * a 0 := by
    simp [imVec, dotProduct, Fin.sum_univ_three]
    linear_combination -G.imI * ha - (a 1) * hK / 2 + (a 2) * hJ / 2
  have hy : G.imJ = (imVec G ⬝ᵥ a) * a 1 := by
    simp [imVec, dotProduct, Fin.sum_univ_three]
    linear_combination -G.imJ * ha - (a 2) * hI / 2 + (a 0) * hK / 2
  have hz : G.imK = (imVec G ⬝ᵥ a) * a 2 := by
    simp [imVec, dotProduct, Fin.sum_univ_three]
    linear_combination -G.imK * ha - (a 0) * hJ / 2 + (a 1) * hI / 2
  refine ⟨?_, ?_⟩
  · ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, ← hx, ← hy, ← hz]
  · rw [Quaternion.normSq_def', hx, hy, hz]
    linear_combination (imVec G ⬝ᵥ a) ^ 2 * ha

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A chain of smooth unit maps, consecutive ones nowhere antipodal, gives a smooth map to the
unit quaternions which conjugates the first into the last and is one where the chain is constant. -/
theorem exists_conjugating_of_chain_eq_one {W : Set M} {m : ℕ} {G : ℕ → M → Fin 3 → ℝ}
    (hG : ∀ i ≤ m, ContMDiffOn I 𝓘(ℝ, Fin 3 → ℝ) ∞ (G i) W ∧ ∀ y ∈ W, G i y ⬝ᵥ G i y = 1)
    (hGa : ∀ i < m, ∀ y ∈ W, 0 < 1 + G i y ⬝ᵥ G (i + 1) y) :
    ∀ k ≤ m, ∃ g : M → ℍ[ℝ], ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ g W ∧
      (∀ y ∈ W, normSq (g y) = 1 ∧ imQ (G k y) = star (g y) * imQ (G 0 y) * g y) ∧
        ∀ y ∈ W, (∀ i < k, G i y = G (i + 1) y) → g y = 1 := by
  intro k
  induction k with
  | zero => exact fun _ => ⟨fun _ => 1, contMDiffOn_const, fun y _ => by simp, fun y _ _ => rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨g, hg, hgW, hgo⟩ := ih (by omega)
    have ha := hG k (by omega)
    have hb := hG (k + 1) hk
    have hab := hGa k (by omega)
    have hc : ContMDiffOn I 𝓘(ℝ) ∞ (fun y => (Real.sqrt (2 * (1 + G k y ⬝ᵥ G (k + 1) y)))⁻¹) W := by
      intro y hy
      have h1 : 2 * (1 + G k y ⬝ᵥ G (k + 1) y) ≠ 0 := by linarith [hab y hy]
      have h2 : ContDiffAt ℝ ∞
          (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => (Real.sqrt (2 * (1 + p.1 ⬝ᵥ p.2)))⁻¹)
          (G k y, G (k + 1) y) := by
        refine ContDiffAt.inv (ContDiffAt.sqrt ?_ h1) ?_
        · simp only [dotProduct, Fin.sum_univ_three]
          fun_prop
        · exact Real.sqrt_ne_zero'.2 (by linarith [hab y hy])
      exact h2.comp_contMDiffWithinAt (f := fun y => (G k y, G (k + 1) y))
        ((ha.1 y hy).prodMk_space (hb.1 y hy))
    have hq : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => 1 - imQ (G k y) * imQ (G (k + 1) y)) W :=
      contMDiffOn_const.sub ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).contMDiff.comp_contMDiffOn
        (imQCLM.contMDiff.comp_contMDiffOn ha.1) |>.clm_apply
          (imQCLM.contMDiff.comp_contMDiffOn hb.1))
    refine ⟨fun y => g y * ((Real.sqrt (2 * (1 + G k y ⬝ᵥ G (k + 1) y)))⁻¹ •
      (1 - imQ (G k y) * imQ (G (k + 1) y))),
      ?_, fun y hy => ?_, fun y hy hc => ?_⟩
    · exact ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).contMDiff.comp_contMDiffOn hg).clm_apply
        (hc.smul hq)
    · obtain ⟨h1, h2⟩ := star_turn_mul_imQ_mul_turn (ha.2 y hy) (hb.2 y hy) (hab y hy)
      refine ⟨by rw [map_mul, (hgW y hy).1, h1, one_mul], ?_⟩
      dsimp only
      generalize (Real.sqrt (2 * (1 + G k y ⬝ᵥ G (k + 1) y)))⁻¹ •
        (1 - imQ (G k y) * imQ (G (k + 1) y)) = q at h2 ⊢
      rw [h2, show imQ (G k y) = star (g y) * imQ (G 0 y) * g y from (hgW y hy).2, star_mul]
      simp only [mul_assoc]
    · have h1 := ha.2 y hy
      have h2 : imQ (G k y) * imQ (G k y) = -1 := by
        rw [imQ_mul_imQ_eq, h1, cross_self]
        ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
      have h4 : Real.sqrt (2 * (1 + 1)) = 2 := by
        rw [show (2 : ℝ) * (1 + 1) = 2 * 2 by norm_num]
        exact Real.sqrt_mul_self (by norm_num)
      dsimp only
      rw [hgo y hy fun i hi => hc i (by omega), ← hc k (by omega), h1, h2, h4, one_mul,
        sub_neg_eq_add, ← two_smul ℝ (1 : ℍ[ℝ]), smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- A chain of smooth unit maps, consecutive ones nowhere antipodal, gives a smooth map to the
unit quaternions which conjugates the first into the last. -/
theorem exists_conjugating_of_chain {W : Set M} {m : ℕ} {G : ℕ → M → Fin 3 → ℝ}
    (hG : ∀ i ≤ m, ContMDiffOn I 𝓘(ℝ, Fin 3 → ℝ) ∞ (G i) W ∧ ∀ y ∈ W, G i y ⬝ᵥ G i y = 1)
    (hGa : ∀ i < m, ∀ y ∈ W, 0 < 1 + G i y ⬝ᵥ G (i + 1) y) :
    ∀ k ≤ m, ∃ g : M → ℍ[ℝ], ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ g W ∧
      ∀ y ∈ W, normSq (g y) = 1 ∧ imQ (G k y) = star (g y) * imQ (G 0 y) * g y := fun k hk =>
  let ⟨g, hg, hgW, _⟩ := exists_conjugating_of_chain_eq_one hG hGa k hk
  ⟨g, hg, hgW⟩

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

/-- Two smooth unit maps `n₀`, `n₁` joined over a compact set `K` by a homotopy of unit maps are
conjugate near `K` by a smooth map to the unit quaternions: `n₁ = star g * n₀ * g`. -/
theorem exists_conjugating_of_continuousOn {K : Set M} (hK : IsCompact K)
    {N : ℝ → M → Fin 3 → ℝ}
    (hN : ContinuousOn (fun p : ℝ × M => N p.1 p.2) (Icc 0 1 ×ˢ K))
    (hN1 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, N t y ⬝ᵥ N t y = 1)
    {n₀ n₁ : M → Fin 3 → ℝ} (hn₀ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n₀)
    (hn₁ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n₁) (h₀ : ∀ x, n₀ x ⬝ᵥ n₀ x = 1)
    (h₁ : ∀ x, n₁ x ⬝ᵥ n₁ x = 1) (hK₀ : ∀ y ∈ K, N 0 y = n₀ y) (hK₁ : ∀ y ∈ K, N 1 y = n₁ y) :
    ∃ (W : Set M) (g : M → ℍ[ℝ]), IsOpen W ∧ K ⊆ W ∧ ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ g W ∧
      ∀ y ∈ W, normSq (g y) = 1 ∧ imQ (n₁ y) = star (g y) * imQ (n₀ y) * g y := by
  obtain ⟨m, G, W, hW, hKW, hG0, hGm, hG, hGa⟩ :=
    exists_unit_chain_of_continuousOn I hK hN hN1 hn₀ hn₁ h₀ h₁ hK₀ hK₁
  obtain ⟨g, hg, hgW⟩ := exists_conjugating_of_chain hG hGa m le_rfl
  refine ⟨W, g, hW, hKW, hg, fun y hy => ⟨(hgW y hy).1, ?_⟩⟩
  have h := (hgW y hy).2
  rwa [hG0, hGm] at h

end SeibergWitten
