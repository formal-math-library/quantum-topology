/-
The sign of the clock of coupled equations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.ClockSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SlowClocks
import Canon.Lemmas.SeibergWitten.VortexSurface.CoupledDistance

/-!
# The sign of the clock of coupled equations

Two equations over a line are coupled as in `IsCoupledPair`, and each one has a clock. The solution
of the second equation for which the clock is one gives a term of the adjoint of the first one. The
clock of the first equation enters there with a negative coefficient.

## Main result

* `SeibergWitten.VortexSurface.exists_clock_lt_zero`: **the sign of the clock.**
-/

open ContinuousLinearMap MeasureTheory FurtherProofs.InstantonKnot Set
open scoped BoundedContinuousFunction RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

universe u v w

/-- Elements of a dense set, on which three operators are near to given values. -/
private theorem exists_mem_norm_sub_le {G X Y Z : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {s : Set G} (hs : Dense s) (S : G →L[ℝ] X)
    (T : G →L[ℝ] Y) (U : G →L[ℝ] Z) (e : G) {q : ℝ} (hq : 0 < q) :
    ∃ x ∈ s, ‖S x - S e‖ ≤ q ∧ ‖T x - T e‖ ≤ q ∧ ‖U x - U e‖ ≤ q := by
  obtain ⟨t, ht, hLt⟩ := exists_pos_mul_lt hq (‖S‖ + ‖T‖ + ‖U‖)
  obtain ⟨x, hx, hxe⟩ := hs.exists_dist_lt e ht
  rw [dist_comm, dist_eq_norm] at hxe
  have hS := norm_nonneg S
  have hT := norm_nonneg T
  have hU := norm_nonneg U
  refine ⟨x, hx, ?_, ?_, ?_⟩
  · rw [← map_sub]
    exact (S.le_opNorm_of_le hxe.le).trans (le_trans (by gcongr; linarith) hLt.le)
  · rw [← map_sub]
    exact (T.le_opNorm_of_le hxe.le).trans (le_trans (by gcongr; linarith) hLt.le)
  · rw [← map_sub]
    exact (U.le_opNorm_of_le hxe.le).trans (le_trans (by gcongr; linarith) hLt.le)

/-- The distance of a vector from the range of an operator, if the values on a dense set are near to
given ones. -/
private theorem half_le_norm_add {G X E : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] {T U : G →L[ℝ] X}
    {𝒱 : Set (X × E × X)} {η η₀ C K L : ℝ} {v v' : X} (hη : 0 ≤ η) (hK : 0 ≤ K)
    (h𝒱 : Dense {g | ∃ c ℓ, (U g, c, ℓ) ∈ 𝒱 ∧ ‖T g - ℓ‖ ≤ η * (‖U g‖ + ‖ℓ‖)})
    (h : ∀ {V c ℓ}, (V, c, ℓ) ∈ 𝒱 → η₀ ≤ ‖ℓ + v‖ ∧ ‖V‖ + ‖c‖ ≤ C * ‖ℓ + v‖ + K * ‖v‖)
    (hv : ‖v‖ ≤ L) (hL : η * ((K + 1) * L) ≤ η₀ / 16) (hC : η * (C + 1) ≤ 1 / 4)
    (hvv : ‖v' - v‖ ≤ η₀ / 8) (g : G) : η₀ / 2 ≤ ‖T g + v'‖ := by
  refine closure_minimal (t := {g : G | η₀ / 2 ≤ ‖T g + v'‖}) ?_ (isClosed_le continuous_const
    (by fun_prop)) (h𝒱 g)
  rintro g ⟨c, ℓ, hV, hℓ⟩
  obtain ⟨h1, h2⟩ := h hV
  have h3 : ‖ℓ‖ ≤ ‖ℓ + v‖ + ‖v‖ := by
    simpa using norm_sub_le (ℓ + v) v
  have h4 : ‖U g‖ + ‖ℓ‖ ≤ (C + 1) * ‖ℓ + v‖ + (K + 1) * L := by
    have := mul_le_mul_of_nonneg_left hv (by linarith : 0 ≤ K + 1)
    linarith [norm_nonneg c]
  have h5 := mul_le_mul_of_nonneg_left h4 hη
  have h6 := mul_le_mul_of_nonneg_right hC (norm_nonneg (ℓ + v))
  have h7 : ‖ℓ + v‖ ≤ ‖T g + v'‖ + (‖T g - ℓ‖ + ‖v' - v‖) := by
    have h8 : ℓ + v = T g + v' - ((T g - ℓ) + (v' - v)) := by abel
    rw [h8]
    exact (norm_sub_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
  change η₀ / 2 ≤ ‖T g + v'‖
  linarith [norm_nonneg (v' - v)]

/-- **The sign of the clock** `c` of the first one of two coupled equations. The solution `e` of the
second equation has the clock `θ` equal to one. Its coupling term is a value of the adjoint of the
first operator up to the multiple `r • c`, and `r` is negative. -/
theorem exists_clock_lt_zero {A B N : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hN : 0 ≤ N) :
    ∃ ε₁ > 0, ∀ K : ℝ, 0 ≤ K → ∃ ε > 0, ∀ C : ℝ, 0 ≤ C → ∃ η > 0,
      ∀ {H₁ : Type v} {H₂ : Type u} {E : Type w} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
      [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
      [NormedAddCommGroup E] {𝒱 : Set (SquarePaths H₂ × E × SquarePaths H₂)}
      {𝒜 : Set (SquarePaths H₁ × SquarePaths H₁ × SquarePaths H₁)}
      {F F' : SquarePaths H₁ →L[ℝ] SquarePaths H₂} {χ P Q : SquarePaths H₁ →L[ℝ] SquarePaths H₁},
      IsCoupledPair N B ε₁ K ε ε C 𝒱 𝒜 F F' χ P Q →
      ∀ {R₁ : SquarePaths H₁ →L[ℝ] SquarePaths H₁} {R₂ : SquarePaths H₂ →L[ℝ] SquarePaths H₂}
        {b₁ : ℝ →ᵇ H₁ →L[ℝ] H₁} {b₂ : ℝ →ᵇ H₂ →L[ℝ] H₂}
        {M : SquarePaths H₁ →L[ℝ] SquarePaths H₂} {θ : SquarePaths H₁ →L[ℝ] Fin 1 → ℝ}
        {c f : SquarePaths H₂} {m κ : ℝ}
        {S₂ : SquarePaths H₂ × (Fin 0 → ℝ) →L[ℝ] SquarePaths H₂ × (Fin 1 → ℝ)},
      -- the values of the operators
      Dense {x | ∃ b, (R₁ x, greenOperator R₁ b₁ x, b) ∈ 𝒜} →
      Dense {g | ∃ c ℓ, (adjoint R₂ g, c, ℓ) ∈ 𝒱 ∧
        ‖greenOperator (adjoint R₂) (adjointTerm b₂) g - ℓ‖ ≤ η * (‖adjoint R₂ g‖ + ‖ℓ‖)} →
      -- the coupling, the clock as a product with `f`, and the vectors on the way to `f`
      (∀ {a δ b}, (a, δ, b) ∈ 𝒜 → ‖M a - F (χ a)‖ ≤ η * (‖a‖ + ‖δ‖) ∧
        θ a 0 ≤ A * ⟪f, F a⟫ + η * (‖a‖ + ‖δ‖) ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ {V c ℓ}, (V, c, ℓ) ∈ 𝒱 →
          ‖V‖ + ‖c‖ ≤ C * ‖ℓ + (s • F (χ a) + (1 - s) • f)‖ +
            K * ‖s • F (χ a) + (1 - s) • f‖) →
      ‖f‖ ≤ A → ‖θ‖ ≤ A → (∀ x, ‖R₁ x‖ ≤ A * ‖clockOperator R₁ b₁ θ x‖) →
      (∀ x, S₂ x = (greenOperator R₂ b₂ x.1, fun _ => ⟪c, R₂ x.1⟫)) → S₂.IsInvertible → 0 < m →
      -- the clock is near to a negative multiple of `f`
      (∀ w, greenOperator R₂ b₂ w = 0 → |⟪c, R₂ w⟫ + m * ⟪f, R₂ w⟫| ≤ m * (η * ‖R₂ w‖)) →
      0 < κ → ∀ {e g} {r : ℝ}, clockOperator R₁ b₁ θ e = (0, 1) →
        greenOperator (adjoint R₂) (adjointTerm b₂) g + r • c = κ • M (R₁ e) → r < 0 := by
  obtain ⟨A', hA'⟩ : ∃ A', A' = 4 * A + 2 := ⟨_, rfl⟩
  have hA'0 : 0 < A' := by linarith
  obtain ⟨ε₁, hε₁, h⟩ := exists_le_norm_add.{u, v, w} hA'0 hB hN
  refine ⟨ε₁, hε₁, fun K hK => ?_⟩
  obtain ⟨ε, hε, h⟩ := h K hK
  refine ⟨ε, hε, fun C hC => ?_⟩
  obtain ⟨η₀, hη₀, h⟩ := h C hC
  obtain ⟨T, hT⟩ : ∃ T, T = (C + 1) * (K + 1) * (2 * A') := ⟨_, rfl⟩
  have hT1 : C + 1 ≤ T := by
    rw [hT, mul_assoc]
    exact le_mul_of_one_le_right (by linarith) (by nlinarith)
  have hT2 : 2 * A' ≤ T := by
    rw [hT]
    exact le_mul_of_one_le_left (by linarith) (by nlinarith)
  have hT3 : (K + 1) * (C * A' + A) ≤ T := by
    rw [hT]
    have k1 : 0 ≤ (K + 1) * (C * A' + (2 * A' - A)) := mul_nonneg (by linarith)
      (add_nonneg (by positivity) (by linarith))
    linarith
  have hT0 : 0 < T := by linarith
  obtain ⟨η, hη⟩ : ∃ η, η = min (1 / 4) (η₀ / 16) / T := ⟨_, rfl⟩
  have hη0 : 0 < η := hη ▸ div_pos (lt_min (by norm_num) (by positivity)) hT0
  have hηT : η * T = min (1 / 4) (η₀ / 16) := by rw [hη, div_mul_cancel₀ _ hT0.ne']
  have hη1 (x : ℝ) (hx : x ≤ T) : η * x ≤ 1 / 4 ∧ η * x ≤ η₀ / 16 :=
    have k := (mul_le_mul_of_nonneg_left hx hη0.le).trans_eq hηT
    ⟨k.trans (min_le_left _ _), k.trans (min_le_right _ _)⟩
  refine ⟨η, hη0, ?_⟩
  intro H₁ H₂ E _ _ _ _ _ _ _ 𝒱 𝒜 F F' χ P Q hP R₁ R₂ b₁ b₂ M θ c f m κ S₂ h𝒜 h𝒱 hM hf hθ hR₁ hS₂
    hS₂i hm hc hκ e g r he hg
  have he1 : greenOperator R₁ b₁ e = 0 := congrArg Prod.fst he
  have he2 : θ (R₁ e) = 1 := congrArg Prod.snd he
  have hx : ‖R₁ e‖ ≤ A := by
    refine (hR₁ e).trans_eq ?_
    rw [he, Prod.norm_mk, norm_zero, norm_one, max_eq_right zero_le_one, mul_one]
  obtain ⟨q, hq0, hq1, hq2⟩ : ∃ q > 0, A * q + q ≤ 1 / 4 ∧ A * q + q ≤ η₀ / 16 := by
    refine ⟨min (1 / 4) (η₀ / 16) / (A + 1), div_pos (lt_min (by norm_num) (by positivity))
      (by positivity), ?_⟩
    rw [← add_one_mul, mul_div_cancel₀ _ (by positivity)]
    exact ⟨min_le_left _ _, min_le_right _ _⟩
  have hAq : 0 ≤ A * q := by positivity
  obtain ⟨e', ⟨b, ha⟩, k1, k2, k3⟩ :=
    exists_mem_norm_sub_le h𝒜 R₁ (greenOperator R₁ b₁) (M ∘L R₁) e hq0
  rw [he1, sub_zero] at k2
  have haA : ‖R₁ e'‖ ≤ A + q := by linarith [norm_le_norm_add_norm_sub' (R₁ e') (R₁ e)]
  have hη2 := hη1 (‖R₁ e'‖ + ‖greenOperator R₁ b₁ e'‖) (by linarith)
  obtain ⟨m1, m2, m3⟩ := hM ha
  have hθa : 3 / 4 ≤ θ (R₁ e') 0 := by
    have k4 : ‖θ (R₁ e' - R₁ e)‖ ≤ A * q := (θ.le_opNorm_of_le k1).trans (by gcongr)
    have k5 := (norm_le_pi_norm (θ (R₁ e' - R₁ e)) 0).trans k4
    rw [map_sub, he2, Pi.sub_apply, Pi.one_apply, Real.norm_eq_abs] at k5
    linarith [neg_le_of_abs_le k5]
  have hθa2 : θ (R₁ e') 0 ≤ A * ‖R₁ e'‖ :=
    (le_abs_self _).trans ((norm_le_pi_norm (θ (R₁ e')) 0).trans (θ.le_of_opNorm_le hθ _))
  have hfa : 1 / 2 ≤ A * ⟪f, F (R₁ e')⟫ := by linarith
  have hfa0 : 0 < ⟪f, F (R₁ e')⟫ := pos_of_mul_pos_right (by linarith) hA.le
  have key (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) {V c ℓ} (hV : (V, c, ℓ) ∈ 𝒱) :=
    h hP ha (by linarith) (by rw [hA']; linarith [norm_nonneg (R₁ e')]) (by linarith)
      (hf.trans (by linarith)) (by rw [hA']; linarith) s hs hV (m3 s hs hV)
  have hlt : η < η₀ / 2 := by linarith [(hη1 1 (by linarith)).2]
  have h2 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (g : SquarePaths H₂) : η₀ / 2 ≤
      ‖greenOperator (adjoint R₂) (adjointTerm b₂) g + (s • M (R₁ e) + (1 - s) • f)‖ := by
    have hs0 := hs.1
    have hs1 : 0 ≤ 1 - s := sub_nonneg.2 hs.2
    have n1 : ‖F (χ (R₁ e'))‖ ≤ C * A' := by
      refine (hP.norm_apply_le _).1.trans (mul_le_mul_of_nonneg_left ?_ hC)
      have n3 := (hP.norm_cut_sq_le (R₁ e')).trans (real_inner_le_norm _ _)
      rw [sq] at n3
      rcases (norm_nonneg (χ (R₁ e'))).eq_or_lt with n4 | n4
      · exact n4.symm.trans_le hA'0.le
      · exact (le_of_mul_le_mul_left n3 n4).trans (by linarith)
    have n2 : ‖s • F (χ (R₁ e')) + (1 - s) • f‖ ≤ C * A' + A := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg hs0]
        exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans n1
      · rw [norm_smul, Real.norm_of_nonneg hs1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans hf
    have n3 : ‖(s • M (R₁ e) + (1 - s) • f) - (s • F (χ (R₁ e')) + (1 - s) • f)‖ ≤ η₀ / 8 := by
      rw [add_sub_add_right_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hs0]
      refine (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans ?_
      have n4 := norm_sub_le_norm_sub_add_norm_sub (M (R₁ e)) (M (R₁ e')) (F (χ (R₁ e')))
      have n5 : ‖M (R₁ e') - M (R₁ e)‖ ≤ q := k3
      rw [norm_sub_rev (M (R₁ e)) (M (R₁ e'))] at n4
      linarith
    exact half_le_norm_add hη0.le hK h𝒱 (fun hV => ⟨key s hs hV, m3 s hs hV⟩) n2 (hη1 _ hT3).2
      (hη1 _ hT1).1 n3 g
  exact lt_zero_of_isInvertible hS₂ hS₂i hm hκ hlt hc h2 hg

end SeibergWitten.VortexSurface
