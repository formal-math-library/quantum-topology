import Canon.Lemmas.Quantum.NLTS.Tanner.Code
import Canon.Lemmas.Quantum.NLTS.CayleyMixing
import Canon.Lemmas.Quantum.NLTS.LocalCode.Exists

/-!
# A family of quantum Tanner codes with clustering

Product-expanding local codes and mixing families together give quantum Tanner codes of unbounded
length with bounded weights, few checks and clustering of both sides.

## Main results

* `Quantum.NLTS.exists_clustered_tanner_codes`: the family.
-/

open Finset Matrix QuantumTanner

namespace Quantum.NLTS

variable {F G ι ρ ρ' : Type*} [Field F] [DecidableEq F] [DecidableEq G] [Fintype G] [Fintype ι]
  [Fintype ρ] [Fintype ρ']

omit [Fintype ρ] [Fintype ρ'] in
/-- A check at one vertex involves at most the squares there. -/
theorem hammingNorm_corner_row_le (τ : ι × ι → Equiv.Perm G) (H : Matrix ρ ι F)
    (K : Matrix ρ' ι F) (x : G × ρ × ρ') :
    hammingNorm (corner τ H K x) ≤ Fintype.card ι * Fintype.card ι := by
  rw [← Fintype.card_prod, ← card_univ]
  refine card_le_card_of_injOn (fun q => q.2) (fun _ _ => mem_univ _) fun q hq q' hq' h => ?_
  have key : ∀ z : G × ι × ι, corner τ H K x z ≠ 0 → τ z.2 x.1 = z.1 := fun z hz => by
    by_contra hc
    exact hz (by simp [corner, hc])
  refine Prod.ext ?_ h
  rw [← key q (mem_filter.1 hq).2, ← key q' (mem_filter.1 hq').2]
  exact congrArg (fun p => τ p x.1) h

omit [Fintype ι] in
/-- A square is involved in at most the checks at its vertex. -/
theorem hammingNorm_corner_col_le (τ : ι × ι → Equiv.Perm G) (H : Matrix ρ ι F)
    (K : Matrix ρ' ι F) (q : G × ι × ι) :
    hammingNorm ((corner τ H K).col q) ≤ Fintype.card ρ * Fintype.card ρ' := by
  rw [← Fintype.card_prod, ← card_univ]
  refine card_le_card_of_injOn (fun x => x.2) (fun _ _ => mem_univ _) fun x hx x' hx' h => ?_
  have key : ∀ z : G × ρ × ρ', (corner τ H K).col q z ≠ 0 → τ q.2 z.1 = q.1 := fun z hz => by
    by_contra hc
    exact hz (by simp [corner, hc])
  exact Prod.ext ((τ q.2).injective
    ((key x (mem_filter.1 hx).2).trans (key x' (mem_filter.1 hx').2).symm)) h

omit [DecidableEq G] [Fintype G] [Fintype ι] in
/-- The weight of a column of two matrices stacked is the sum of the weights. -/
theorem hammingNorm_col_fromRows {κ κ' : Type*} [Fintype κ] [Fintype κ'] (M : Matrix κ G F)
    (M' : Matrix κ' G F) (q : G) :
    hammingNorm ((fromRows M M').col q) = hammingNorm (M.col q) + hammingNorm (M'.col q) := by
  rw [hammingNorm, hammingNorm, hammingNorm, card_filter, card_filter, card_filter,
    Fintype.sum_sum_type]
  rfl

/-- **Clustered quantum Tanner codes.** Over some finite field of characteristic two there are
orthogonal pairs of check matrices of unbounded length with rows and columns of bounded weight, at
most three checks for four coordinates, and clustering of both sides. -/
theorem exists_clustered_tanner_codes :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F) (_ : CharP F 2) (w : ℕ)
      (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧ ∀ N : ℕ,
      ∃ (Q R R' : Type) (_ : Fintype Q) (_ : Fintype R) (_ : Fintype R') (HX : Matrix R Q F)
        (HZ : Matrix R' Q F), N ≤ Fintype.card Q ∧ HX * HZᵀ = 0 ∧
        (∀ x, hammingNorm (HX x) ≤ w) ∧ (∀ x, hammingNorm (HZ x) ≤ w) ∧
        (∀ q, hammingNorm (HX.col q) ≤ w) ∧ (∀ q, hammingNorm (HZ.col q) ≤ w) ∧
        4 * (Fintype.card R + Fintype.card R') ≤ 3 * Fintype.card Q ∧
        IsClustering HX HZ c₁ c₂ ∧ IsClustering HZ HX c₁ c₂ := by
  obtain ⟨κ, hκ, R₀, hcodes⟩ := exists_productExpanding_codes
  set M : ℝ := 3 + 2 / κ with hM
  have hM0 : 0 < M := by positivity
  set θ : ℝ := min (κ / (24 * M)) 1 with hθdef
  have hθ : 0 < θ := lt_min (by positivity) one_pos
  set ε : ℝ := θ * κ / (48 * M) with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨r, hr, hmix⟩ := exists_smallSetMixing_pair ε hε (max (max R₀ 1) ⌈1 / θ⌉₊)
  simp only [max_le_iff] at hr
  obtain ⟨⟨hrR, hr1⟩, hrθ⟩ := hr
  obtain ⟨F, _, _, _, _, HA, HA', HB, HB', hA, hB, hexp, hexp'⟩ := hcodes r hrR
  have : Nonempty (Fin (4 * r)) := ⟨⟨0, by omega⟩⟩
  set D : ℝ := ((4 * r : ℕ) : ℝ) with hDdef
  have hD : 0 < D := by rw [hDdef]; exact_mod_cast (by omega : 0 < 4 * r)
  have hh : 1 ≤ θ * D := by
    have h1 : 1 / θ ≤ (r : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.2 hrθ)
    rw [div_le_iff₀ hθ] at h1
    rw [hDdef, Nat.cast_mul]
    push_cast
    nlinarith
  refine ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, 16 * r * r,
    clusteringConst (Fin (4 * r)) κ, κ * ε / (2 * D), ?_, by positivity, fun N => ?_⟩
  · rw [clusteringConst, Fintype.card_fin]
    positivity
  obtain ⟨G, _, _, _, hN, α, β, hα, hβ⟩ := hmix N
  have hpar : ExpansionParameters α β κ (ε * Fintype.card G) (D * ε) (θ * D) := by
    refine ⟨hκ, hα, hβ, by positivity, hh, ?_⟩
    rw [Fintype.card_fin, ← hDdef]
    have h1 : 2 * θ * M ≤ κ / 12 := by
      have := mul_le_mul_of_nonneg_right (min_le_left (κ / (24 * M)) 1) hM0.le
      rw [← hθdef] at this
      have h2 : κ / (24 * M) * M = κ / 24 := by field_simp
      linarith
    have h2 : 4 * ε / θ * M = κ / 12 := by rw [hεdef]; field_simp; ring
    have h3 : ε * M ≤ κ / 12 := by
      have : ε * M = θ * κ / 48 := by rw [hεdef]; field_simp
      rw [this]
      nlinarith [min_le_right (κ / (24 * M)) (1 : ℝ)]
    have e : (3 + 2 * D / (κ * D)) * (D * ε + 2 * (θ * D) + 4 * D * (D * ε) / (θ * D)) =
        D * (ε * M + 2 * θ * M + 4 * ε / θ * M) := by
      rw [hM]; field_simp
    rw [e]
    nlinarith
  have hc₂ : 2 * (κ * ε / (2 * D) * Fintype.card (G × Fin (4 * r) × Fin (4 * r))) ≤
      κ * Fintype.card (Fin (4 * r)) * (ε * Fintype.card G) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_mul,
      ← hDdef]
    exact le_of_eq (by field_simp)
  have hrow : ∀ (τ : Fin (4 * r) × Fin (4 * r) → Equiv.Perm G) {σ σ' : Type} [Fintype σ]
      [Fintype σ'] (H : Matrix σ (Fin (4 * r)) F) (K : Matrix σ' (Fin (4 * r)) F)
      (x : G × σ × σ'), hammingNorm (corner τ H K x) ≤ 16 * r * r := fun τ _ _ _ _ H K x =>
    (hammingNorm_corner_row_le τ H K x).trans (le_of_eq (by rw [Fintype.card_fin]; ring))
  refine ⟨G × Fin (4 * r) × Fin (4 * r), _, _, inferInstance, inferInstance, inferInstance,
    evenChecks α β HA HB, oddChecks α β HA' HB', ?_,
    evenChecks_mul_transpose_oddChecks α β hA.mul_transpose hB.mul_transpose, ?_, ?_, ?_, ?_, ?_,
    isClustering_even hA hB hexp hpar hc₂, isClustering_odd hA hB hexp' hpar hc₂⟩
  · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    exact hN.trans (Nat.le_mul_of_pos_right _ (by positivity))
  · rintro (x | x)
    · exact hrow (fun _ => Equiv.refl G) HA HB x
    · exact hrow (fun p => (Equiv.mulLeft (α p.1)⁻¹).trans (Equiv.mulRight (β p.2)⁻¹)) HA HB x
  · rintro (x | x)
    · exact hrow (fun p => Equiv.mulLeft (α p.1)⁻¹) HA' HB' x
    · exact hrow (fun p => Equiv.mulRight (β p.2)⁻¹) HA' HB' x
  · intro q
    rw [evenChecks, hammingNorm_col_fromRows]
    refine (add_le_add (hammingNorm_corner_col_le _ _ _ q)
      (hammingNorm_corner_col_le _ _ _ q)).trans ?_
    simp only [Fintype.card_fin]
    nlinarith
  · intro q
    rw [oddChecks, hammingNorm_col_fromRows]
    refine (add_le_add (hammingNorm_corner_col_le _ _ _ q)
      (hammingNorm_corner_col_le _ _ _ q)).trans ?_
    simp only [Fintype.card_fin]
    nlinarith
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact le_of_eq (by ring)

end Quantum.NLTS
