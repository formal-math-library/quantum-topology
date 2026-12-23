import Canon.Lemmas.Quantum.NLTS.Depth.Clusters
import Canon.Lemmas.Quantum.NLTS.Depth.Uncertainty

/-!
# Low-energy states of a clustered code need wide light cones

Let a CSS code of rate at least a quarter have clustered approximate codewords on both sides. If
the output of a circuit violates on average at most `ε n` checks in the computational basis and at
most `ε n` in the Hadamard basis, then the light cone of the circuit has width at least a constant
times `√n`, with constants that depend on the clustering constants alone.
-/

namespace Quantum.NLTS

open Finset

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
lemma outMass_eq_sum_singleton (ψ : QubitSpace ι) (v : κ ↪ ι) (A : Finset (κ → ZMod 2)) :
    outMass ψ v A = ∑ z ∈ A, outMass ψ v {z} := by
  simp only [outMass, mem_singleton]
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun x : ι → ZMod 2 ↦ (fun j ↦ x (v j)) ∈ A)
    (t := A) (g := fun x j ↦ x (v j)) fun x hx ↦ (mem_filter.1 hx).2]
  refine sum_congr rfl fun z hz ↦ sum_congr ?_ fun x _ ↦ rfl
  ext x
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hz, h⟩⟩

/-- By Markov's inequality few outcomes have a large value. -/
lemma outMass_compl_le (ψ : QubitSpace ι) (hψ : ‖ψ‖ = 1) (v : κ ↪ ι)
    (g : (κ → ZMod 2) → ℝ) (hg : ∀ z, 0 ≤ g z) {t E : ℝ} (ht : 0 < t)
    (hE : ∑ x, g (fun j ↦ x (v j)) * ‖ψ.ofLp x‖ ^ 2 ≤ E) :
    1 - E / t ≤ outMass ψ v (univ.filter fun z ↦ g z ≤ t) := by
  have htot : ∑ x, ‖ψ.ofLp x‖ ^ 2 = 1 := by rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
  rw [outMass, sum_filter, sub_le_iff_le_add, ← htot, ← sub_le_iff_le_add', ← sum_sub_distrib,
    le_div_iff₀ ht, sum_mul]
  refine le_trans (sum_le_sum fun x _ ↦ ?_) hE
  simp only [mem_filter, mem_univ, true_and]
  split_ifs with h
  · rw [sub_self, zero_mul]; exact mul_nonneg (hg _) (sq_nonneg _)
  · rw [sub_zero, mul_comm]; exact mul_le_mul_of_nonneg_right (not_le.1 h).le (sq_nonneg _)


/-- **Width bound.** A circuit whose output has low energy for a clustered code of rate at least a
quarter has width at least a constant times the square root of the number of qubits. -/
theorem exists_width_bound {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ ε C : ℝ, 0 < ε ∧ 1 < C ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {n mX mZ : ℕ}
      (HX : Matrix (Fin mX) (Fin n) (ZMod 2)) (HZ : Matrix (Fin mZ) (Fin n) (ZMod 2)),
      HX * HZ.transpose = 0 → 4 * (mX + mZ) ≤ 3 * n →
      (∀ x : Fin n → ZMod 2, (hammingNorm x : ℝ) ≤ c₂ * n →
        ∃ u, (hammingNorm (x + Matrix.vecMul u HZ) : ℝ) ≤ c₁ * hammingNorm (HX.mulVec x)) →
      (∀ x : Fin n → ZMod 2, (hammingNorm x : ℝ) ≤ c₂ * n →
        ∃ u, (hammingNorm (x + Matrix.vecMul u HX) : ℝ) ≤ c₁ * hammingNorm (HZ.mulVec x)) →
      ∀ (v : Fin n ↪ ι) (U : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) (K : ℕ),
        1 ≤ K → HasCone U K →
        ∑ x, (hammingNorm (HZ.mulVec fun j ↦ x (v j)) : ℝ) *
          ‖((U : QubitSpace ι →L[ℂ] QubitSpace ι) (EuclideanSpace.single 0 1)).ofLp x‖ ^ 2 ≤
            ε * n →
        ∑ x, (hammingNorm (HX.mulVec fun j ↦ x (v j)) : ℝ) *
          ‖(((hadamardOn v * U : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) :
            QubitSpace ι →L[ℂ] QubitSpace ι) (EuclideanSpace.single 0 1)).ofLp x‖ ^ 2 ≤ ε * n →
        (n : ℝ) ≤ C * (K : ℝ) ^ 2 := by
  set δ := min (c₂ / (4 * c₁)) (1 / (512 * c₁)) with hδdef
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ₁ : 4 * c₁ * δ ≤ c₂ := by
    have := min_le_left (c₂ / (4 * c₁)) (1 / (512 * c₁))
    rw [← hδdef, le_div_iff₀ (by positivity)] at this
    linarith
  have hδ₂ : 512 * c₁ * δ ≤ 1 := by
    have := min_le_right (c₂ / (4 * c₁)) (1 / (512 * c₁))
    rw [← hδdef, le_div_iff₀ (by positivity)] at this
    linarith
  refine ⟨δ / 50, max 6 (100 / c₂ ^ 2), by positivity,
    lt_max_of_lt_left (by norm_num), ?_⟩
  intro ι _ _ n mX mZ HX HZ hcomm hrate hclX hclZ v U K hK hU hEZ hEX
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have trivial_case : (n : ℝ) ≤ 6 → (n : ℝ) ≤ max 6 (100 / c₂ ^ 2) * (K : ℝ) ^ 2 := fun h ↦ by
    refine le_trans (h.trans (le_max_left _ _)) (le_mul_of_one_le_right ?_ ?_)
    · exact le_trans (by norm_num) (le_max_left _ _)
    · nlinarith
  rcases le_or_gt n 5 with hn | hn
  · exact trivial_case (by exact_mod_cast hn.trans (by norm_num))
  -- A basis in which the weight splits gives the bound.
  have split_case : ∀ (V : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)), HasCone V K →
      ∀ A B : Finset (Fin n → ZMod 2),
      (1 / 50 : ℝ) ≤ outMass ((V : QubitSpace ι →L[ℂ] QubitSpace ι)
        (EuclideanSpace.single 0 1)) v A →
      (1 / 50 : ℝ) ≤ outMass ((V : QubitSpace ι →L[ℂ] QubitSpace ι)
        (EuclideanSpace.single 0 1)) v B →
      (∀ a ∈ A, ∀ b ∈ B, c₂ * Fintype.card (Fin n) < (hammingDist a b : ℝ)) →
      (n : ℝ) ≤ max 6 (100 / c₂ ^ 2) * (K : ℝ) ^ 2 := by
    intro V hV A B hA hB hAB
    have h := wellSpread_dist_le V hV v (u := ⌈c₂ * n⌉₊) (by norm_num) hA hB fun a ha b hb ↦ by
      rw [Nat.ceil_le]
      simpa using (hAB a ha b hb).le
    rw [Fintype.card_fin] at h
    have hceil : (c₂ * n) ^ 2 ≤ (⌈c₂ * n⌉₊ : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) 2
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_trans (by norm_num) hn)
    have key : c₂ ^ 2 * n ≤ 100 * (K : ℝ) ^ 2 := by
      refine le_of_mul_le_mul_right ?_ hn0
      calc c₂ ^ 2 * n * n = (c₂ * n) ^ 2 := by ring
        _ ≤ (⌈c₂ * n⌉₊ : ℝ) ^ 2 := hceil
        _ ≤ 100 * (K : ℝ) ^ 2 * n := by linarith
    calc (n : ℝ) ≤ 100 / c₂ ^ 2 * (K : ℝ) ^ 2 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
      _ ≤ _ := by gcongr; exact le_max_right _ _
  set ψ := (U : QubitSpace ι →L[ℂ] QubitSpace ι) (EuclideanSpace.single 0 1) with hψ
  set V := hadamardOn v * U with hV
  set φ := (V : QubitSpace ι →L[ℂ] QubitSpace ι) (EuclideanSpace.single 0 1) with hφ
  have hnorm : ∀ W : unitary (QubitSpace ι →L[ℂ] QubitSpace ι),
      ‖(W : QubitSpace ι →L[ℂ] QubitSpace ι) (EuclideanSpace.single 0 1)‖ = 1 := fun W ↦ by
    rw [norm_unitary_apply, PiLp.norm_single]; simp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_trans (by norm_num) hn)
  have markov : ∀ {r : ℕ} (H : Matrix (Fin r) (Fin n) (ZMod 2)) (χ : QubitSpace ι), ‖χ‖ = 1 →
      ∑ x, (hammingNorm (H.mulVec fun j ↦ x (v j)) : ℝ) * ‖χ.ofLp x‖ ^ 2 ≤ δ / 50 * n →
      (49 / 50 : ℝ) ≤ ∑ z with (hammingNorm (H.mulVec z) : ℝ) ≤ δ * Fintype.card (Fin n),
        outMass χ v {z} := by
    intro r H χ hχ hE
    rw [Fintype.card_fin, ← outMass_eq_sum_singleton]
    refine le_trans (le_of_eq ?_) (outMass_compl_le χ hχ v
      (fun z ↦ (hammingNorm (H.mulVec z) : ℝ)) (fun z ↦ Nat.cast_nonneg _)
      (mul_pos hδ0 hn0) hE)
    field_simp
    ring
  have hZX : HZ * HX.transpose = 0 := by
    have := congrArg Matrix.transpose hcomm
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at this
  rcases cluster_dichotomy HZ HX hZX hc₁.le
      (fun x hx ↦ hclZ x (by simpa using hx)) hδ₁ hδ₂ hδ0.le (fun z ↦ outMass ψ v {z})
      (markov HZ ψ (hnorm U) hEZ) with ⟨S, hS, hScard⟩ | ⟨A, B, hA, hB, hAB⟩
  swap
  · simp only [← outMass_eq_sum_singleton] at hA hB
    exact split_case U hU A B hA hB hAB
  rcases cluster_dichotomy HX HZ hcomm hc₁.le
      (fun x hx ↦ hclX x (by simpa using hx)) hδ₁ hδ₂ hδ0.le (fun z ↦ outMass φ v {z})
      (markov HX φ (hnorm V) hEX) with ⟨T, hT, hTcard⟩ | ⟨A, B, hA, hB, hAB⟩
  swap
  · simp only [← outMass_eq_sum_singleton] at hA hB
    exact split_case V (by simpa using (hasCone_hadamardOn v).mul hU) A B hA hB hAB
  -- Both bases concentrate: impossible for six or more qubits.
  exfalso
  simp only [← outMass_eq_sum_singleton] at hS hT
  have hunc := outMass_add_le v ψ (hnorm U) S T
  have hφψ : φ = ((hadamardOn v : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) :
      QubitSpace ι →L[ℂ] QubitSpace ι) ψ := rfl
  rw [← hφψ, Fintype.card_fin] at hunc
  set ball := (univ.filter fun x : Fin n → ZMod 2 ↦ 256 * hammingNorm x ≤ n).card with hball
  simp only [Fintype.card_fin] at hScard hTcard
  have hbb : ball ^ 32 ≤ 2 ^ (2 * n) := by
    simpa [hball] using card_ball_le (κ := Fin n)
  have hnat : (S.card * T.card) ^ 32 ≤ 2 ^ (28 * n) := by
    calc (S.card * T.card) ^ 32 ≤ (2 ^ (mX + mZ) * (ball * ball)) ^ 32 := by
          refine Nat.pow_le_pow_left ((Nat.mul_le_mul hScard hTcard).trans (le_of_eq ?_)) _
          rw [pow_add]; ring
      _ = 2 ^ (32 * (mX + mZ)) * (ball ^ 32 * ball ^ 32) := by
          rw [mul_pow, mul_pow, ← pow_mul, mul_comm (mX + mZ) 32]
      _ ≤ 2 ^ (24 * n) * (2 ^ (2 * n) * 2 ^ (2 * n)) := by
          exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega))
            (Nat.mul_le_mul hbb hbb)
      _ = 2 ^ (28 * n) := by rw [← pow_add, ← pow_add]; congr 1; ring
  set q : ℝ := (S.card : ℝ) * T.card / 2 ^ n with hq
  have hq0 : 0 ≤ q := by positivity
  have hq32 : q ^ 32 ≤ (1 / 2 : ℝ) ^ 24 := by
    have h₁ : ((S.card : ℝ) * T.card) ^ 32 ≤ (2 : ℝ) ^ (28 * n) := by exact_mod_cast hnat
    rw [hq, div_pow, div_le_iff₀ (by positivity), ← pow_mul, div_pow, one_pow,
      div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    calc ((S.card : ℝ) * T.card) ^ 32 * 2 ^ 24 ≤ (2 : ℝ) ^ (28 * n) * 2 ^ 24 := by gcongr
      _ ≤ 2 ^ (n * 32) := by
          rw [← pow_add]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hbig : (64 / 100 : ℝ) ≤ q := by
    have h := Real.le_sqrt' (x := 4 / 5) (y := q) (by norm_num) |>.1 (by linarith)
    linarith
  have : (64 / 100 : ℝ) ^ 32 ≤ q ^ 32 := pow_le_pow_left₀ (by norm_num) hbig 32
  have hcontra : ((1 / 2 : ℝ) ^ 24) < (64 / 100 : ℝ) ^ 32 := by norm_num
  linarith

end Quantum.NLTS
