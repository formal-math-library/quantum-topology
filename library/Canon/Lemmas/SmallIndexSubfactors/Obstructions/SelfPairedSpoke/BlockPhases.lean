import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# The branch block of the self-paired spoke of index five

The one-click rotation between the depth-four parts of a lattice whose two graphs are the 4-spoke
`S(1, 3, 3, 3)` with weights `3, 4, 4` at the branch is a matrix `γ` of size three with known
absolute values, constant weighted sums of its rows and columns and orthogonal rows. These
conditions alone determine `γ` up to complex conjugation and a scalar.

Two turns of two clicks are the duality up to a scalar, and the duality fixes the leaf, the only
branch of weight three; but two turns of `(0, 1, -1)` have a component at the leaf.

## Main results

* `SmallIndexSubfactors.spoke_block_units`: the block in units of its absolute values.
* `SmallIndexSubfactors.false_of_spoke_block`: the contradiction.
-/

open scoped ComplexConjugate

namespace SmallIndexSubfactors

/-- The weights at the branch of the spoke. -/
def spokeWeight : Fin 3 → ℂ := ![3, 4, 4]

/-- The squared absolute values of the block, in its smallest unit. -/
def spokeModuli : Fin 3 → Fin 3 → ℝ := ![![81, 144, 144], ![144, 16, 256], ![144, 256, 16]]

/-- Two clicks read through the block. -/
noncomputable def blockTurn (γ : Fin 3 → Fin 3 → ℂ) (x : Fin 3 → ℂ) (i : Fin 3) : ℂ :=
  ∑ j, γ j i / spokeWeight i * ((∑ k, γ j k * x k) / spokeWeight j)

/-- Two clicks are quadratic in the block. -/
theorem blockTurn_smul (γ : Fin 3 → Fin 3 → ℂ) (s : ℂ) (x : Fin 3 → ℂ) :
    blockTurn (fun j i => s * γ j i) x = fun i => s ^ 2 * blockTurn γ x i := by
  funext i
  simp only [blockTurn, Fin.sum_univ_three]
  ring

/-- Two clicks are homogeneous in the vector. -/
theorem blockTurn_smul_right (γ : Fin 3 → Fin 3 → ℂ) (s : ℂ) (x : Fin 3 → ℂ) :
    blockTurn γ (fun i => s * x i) = fun i => s * blockTurn γ x i := by
  funext i
  simp only [blockTurn, Fin.sum_univ_three]
  ring

/-- A number of absolute value one is not zero and its conjugate is its inverse. -/
private theorem unit_facts {p : ℂ} (hp : ‖p‖ = 1) : p ≠ 0 ∧ conj p = p⁻¹ :=
  ⟨fun h => by simp [h] at hp, (Complex.inv_eq_conj hp).symm⟩

/-- Two pairs of numbers of absolute value one with the same nonzero sum are the same pair. -/
private theorem eq_or_eq_of_add_eq {p q p' q' : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hp' : ‖p'‖ = 1) (hq' : ‖q'‖ = 1) (h : p + q = p' + q') (h0 : p + q ≠ 0) :
    p' = p ∧ q' = q ∨ p' = q ∧ q' = p := by
  obtain ⟨p0, pc⟩ := unit_facts hp
  obtain ⟨q0, qc⟩ := unit_facts hq
  obtain ⟨p0', pc'⟩ := unit_facts hp'
  obtain ⟨q0', qc'⟩ := unit_facts hq'
  have hc := congrArg conj h
  rw [map_add, map_add, pc, qc, pc', qc'] at hc
  field_simp at hc
  have hprod : p * q = p' * q' := by
    refine mul_left_cancel₀ h0 ?_
    linear_combination (-1 : ℂ) * hc + p * q * h
  have : (p' - p) * (p' - q) = 0 := by linear_combination hprod - p' * h
  rcases mul_eq_zero.1 this with e | e
  · exact .inl ⟨sub_eq_zero.1 e, by linear_combination -h - e⟩
  · exact .inr ⟨sub_eq_zero.1 e, by linear_combination -h - e⟩

/-- **The block in units.** With all sums normalised to `-1` and the two rows of weight four
orthogonal, the signs are forced except for a pair of conjugate numbers. -/
theorem spoke_block_units {a b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ : ℂ} (ha : ‖a‖ = 1) (hb₁ : ‖b₁‖ = 1)
    (hb₂ : ‖b₂‖ = 1) (hc₁ : ‖c₁‖ = 1) (hc₂ : ‖c₂‖ = 1) (hd₁ : ‖d₁‖ = 1) (he₁ : ‖e₁‖ = 1)
    (r₀ : 3 * a + 4 * b₁ + 4 * b₂ = -1) (r₁ : 3 * c₁ + d₁ + 4 * e₁ = -1)
    (r₂ : 3 * c₂ + d₂ + 4 * e₂ = -1) (k₀ : 3 * a + 4 * c₁ + 4 * c₂ = -1)
    (k₁ : 3 * b₁ + d₁ + 4 * e₂ = -1) (k₂ : 3 * b₂ + d₂ + 4 * e₁ = -1)
    (ho : 3 * c₁ * conj c₂ + d₁ * conj e₂ + e₁ * conj d₂ = -4) :
    a = -1 ∧ b₁ + b₂ = 1 / 2 ∧ b₁ * b₂ = 1 ∧ c₁ = b₂ ∧ c₂ = b₁ ∧ d₁ = 1 ∧ d₂ = 1 ∧
      4 * e₁ = -2 - 3 * b₂ ∧ 4 * e₂ = -2 - 3 * b₁ := by
  obtain ⟨u0, uc⟩ := unit_facts hb₁
  obtain ⟨v0, vc⟩ := unit_facts hb₂
  obtain ⟨d0, dc⟩ := unit_facts hd₁
  obtain ⟨e0, ec⟩ := unit_facts he₁
  have hlow : 2 ≤ ‖(3 : ℂ) * a + 1‖ := by
    have := norm_sub_norm_le ((3 : ℂ) * a) (-1)
    rw [sub_neg_eq_add, norm_mul, norm_neg, norm_one, ha] at this
    norm_num at this ⊢
    linarith
  have hS : b₁ + b₂ ≠ 0 := fun h => by
    have : (3 : ℂ) * a + 1 = 0 := by linear_combination r₀ - 4 * h
    rw [this, norm_zero] at hlow
    linarith
  have hne : b₁ ≠ b₂ := fun h => by
    have hh : (3 : ℂ) * a + 1 = -8 * b₁ := by linear_combination r₀ + 4 * h
    have := norm_add_le ((3 : ℂ) * a) 1
    rw [hh, norm_mul, norm_mul, hb₁, ha, norm_one] at this
    norm_num at this
  rcases eq_or_eq_of_add_eq hb₁ hb₂ hc₁ hc₂ (by linear_combination (1 / 4 : ℂ) * (r₀ - k₀)) hS
    with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain rfl : e₂ = e₁ := by linear_combination (1 / 4 : ℂ) * (k₁ - r₁)
    -- the product of two chords from `e₁` is real, so they are the same chord
    have h1 := congrArg conj r₂
    simp only [map_add, map_mul, map_neg, map_one, map_ofNat] at h1
    have hz : 3 * ((c₁ - e₂) * (conj c₂ - conj e₂)) = 7 + e₂ + conj e₂ := by
      have hee : e₂ * conj e₂ = 1 := by rw [ec, mul_inv_cancel₀ e0]
      linear_combination ho - e₂ * h1 - conj e₂ * r₁ + 11 * hee
    have hzc := congrArg conj hz
    simp only [map_add, map_mul, map_sub, Complex.conj_conj, map_ofNat] at hzc
    have hreal : (c₁ - e₂) * (conj c₂ - conj e₂) = (conj c₁ - conj e₂) * (c₂ - e₂) := by
      linear_combination (1 / 3 : ℂ) * (hz - hzc)
    have hx : (c₁ - e₂) * (c₂ - e₂) * (c₁ - c₂) = 0 := by
      rw [uc, vc, ec] at hreal
      field_simp at hreal
      linear_combination -hreal
    rcases mul_eq_zero.1 hx with h | h
    · have h7 : (7 : ℂ) + e₂ + conj e₂ = 0 := by
        rcases mul_eq_zero.1 h with h | h
        · rw [← hz, h]; ring
        · rw [← hz, show conj c₂ - conj e₂ = 0 by rw [← map_sub, h, map_zero]]; ring
      have hre := congrArg Complex.re h7
      have := Complex.abs_re_le_norm e₂
      rw [he₁] at this
      simp at hre
      linarith [(abs_le.1 this).1]
    · exact absurd (sub_eq_zero.1 h) hne
  · -- now the crossed pair
    have hdd : d₂ = d₁ := by linear_combination r₂ - k₁
    subst hdd
    have hoc := congrArg conj ho
    simp only [map_add, map_mul, map_neg, map_ofNat, Complex.conj_conj] at hoc
    have he : e₁ - e₂ = (3 / 4 : ℂ) * (c₂ - c₁) := by linear_combination (1 / 4 : ℂ) * (r₁ - k₁)
    have hec : conj e₁ - conj e₂ = (3 / 4 : ℂ) * (conj c₂ - conj c₁) := by
      have := congrArg conj he
      simpa [map_ofNat, map_div₀] using this
    have hrel : 3 * (c₁ * conj c₂ - c₂ * conj c₁) - 3 / 4 * (conj c₂ - conj c₁) * d₂ +
        3 / 4 * (c₂ - c₁) * conj d₂ = 0 := by
      linear_combination ho - hoc + d₂ * hec - conj d₂ * he
    rw [uc, vc, dc] at hrel
    field_simp at hrel
    have hkey : 4 * (c₂ + c₁) * d₂ = d₂ ^ 2 + c₂ * c₁ := by
      refine mul_left_cancel₀ (sub_ne_zero.2 hne.symm) ?_
      linear_combination (1 / 3 : ℂ) * hrel
    have hsum : (4 : ℂ) * (c₂ + c₁) = -(3 * a + 1) := by linear_combination r₀
    have hup : ‖(3 : ℂ) * a + 1‖ ≤ 2 := by
      have hn := norm_add_le (d₂ ^ 2) (c₂ * c₁)
      rw [← hkey, hsum, norm_mul, norm_neg, norm_pow, norm_mul, hb₁, hb₂, hd₁] at hn
      norm_num at hn
      linarith
    have ha1 : a = -1 := by
      have h2 : a.re * a.re + a.im * a.im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, ha, one_pow]
      have h3 := pow_le_pow_left₀ (norm_nonneg _) hup 2
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h3
      simp at h3
      have hre : a.re = -1 := by nlinarith
      have him : a.im = 0 := by nlinarith
      exact Complex.ext (by simpa using hre) (by simpa using him)
    subst ha1
    have hs : c₂ + c₁ = 1 / 2 := by linear_combination (1 / 4 : ℂ) * hsum
    have hsc := congrArg conj hs
    rw [map_add, uc, vc, map_div₀, map_one, map_ofNat] at hsc
    field_simp at hsc
    have hp : c₂ * c₁ = 1 := by linear_combination 2 * hs - hsc
    obtain rfl : d₂ = 1 := by
      have : (d₂ - 1) * (d₂ - 1) = 0 := by linear_combination -hkey + 4 * d₂ * hs - hp
      exact sub_eq_zero.1 (mul_self_eq_zero.1 this)
    exact ⟨rfl, hs, hp, rfl, rfl, rfl, rfl, by linear_combination r₁, by linear_combination r₂⟩

/-- The total of the sums has absolute value fixed by the orthogonality of the rows. -/
theorem normSq_spoke_sum {γ : Fin 3 → Fin 3 → ℂ} {κ : ℂ}
    (hcol : ∀ i, ∑ j, γ j i = κ * spokeWeight i)
    (horth : ∀ j k, ∑ i, γ j i * conj (γ k i) / spokeWeight i =
      (if j = k then 45 * spokeWeight j else 0) - 4 * spokeWeight j * spokeWeight k) :
    κ * conj κ = 1 := by
  have h : ∀ i, (∑ j, γ j i) * conj (∑ j, γ j i) =
      κ * conj κ * (spokeWeight i * conj (spokeWeight i)) := fun i => by
    rw [hcol, map_mul]; ring
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have o00 := horth 0 0
  have o01 := horth 0 1
  have o02 := horth 0 2
  have o10 := horth 1 0
  have o11 := horth 1 1
  have o12 := horth 1 2
  have o20 := horth 2 0
  have o21 := horth 2 1
  have o22 := horth 2 2
  simp [Fin.sum_univ_three, spokeWeight, map_ofNat] at h0 h1 h2
  simp [Fin.sum_univ_three, spokeWeight, Fin.ext_iff] at o00 o01 o02 o10 o11 o12 o20 o21 o22
  linear_combination -(1 / 33 : ℂ) * h0 - (1 / 44 : ℂ) * (h1 + h2) +
    (1 / 11 : ℂ) * (o00 + o01 + o02 + o10 + o11 + o12 + o20 + o21 + o22)

/-- **The contradiction.** For a block with the absolute values of the spoke, the vector
`(0, 1, -1)` is no eigenvector of two turns of two clicks. -/
theorem false_of_spoke_block {γ : Fin 3 → Fin 3 → ℂ} {κ : ℂ}
    (hnorm : ∀ j i, Complex.normSq (γ j i) = spokeModuli j i)
    (hrow : ∀ j, ∑ i, γ j i = κ * spokeWeight j) (hcol : ∀ i, ∑ j, γ j i = κ * spokeWeight i)
    (horth : ∀ j k, ∑ i, γ j i * conj (γ k i) / spokeWeight i =
      (if j = k then 45 * spokeWeight j else 0) - 4 * spokeWeight j * spokeWeight k)
    (c : ℂ) (hturn : blockTurn γ (blockTurn γ ![0, 1, -1]) 0 = c * ![(0 : ℂ), 1, -1] 0) :
    False := by
  have hκ := normSq_spoke_sum hcol horth
  have hκ0 : κ ≠ 0 := left_ne_zero_of_mul (by rw [hκ]; exact one_ne_zero)
  have hκn : ‖κ‖ = 1 := by
    have h := hκ
    rw [Complex.mul_conj'] at h
    exact (sq_eq_one_iff.1 (by exact_mod_cast h : ‖κ‖ ^ 2 = 1)).resolve_right
      fun h' => by linarith [norm_nonneg κ]
  set s : ℂ := -conj κ with hs
  have hsn : ‖s‖ = 1 := by rw [hs, norm_neg, Complex.norm_conj, hκn]
  have hsk : s * κ = -1 := by rw [hs, neg_mul, mul_comm, hκ]
  have hn : ∀ j i {r : ℝ}, 0 < r → spokeModuli j i = r ^ 2 → ‖s * γ j i / r‖ = 1 := by
    intro j i r hr hr2
    have : ‖γ j i‖ = r := (sq_eq_sq₀ (norm_nonneg _) hr.le).1 (by
      rw [← Complex.normSq_eq_norm_sq, hnorm, hr2])
    rw [norm_div, norm_mul, hsn, this, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      div_self hr.ne']
  have na := hn 0 0 (r := 9) (by norm_num) (by simp [spokeModuli]; norm_num)
  have nb₁ := hn 0 1 (r := 12) (by norm_num) (by simp [spokeModuli]; norm_num)
  have nb₂ := hn 0 2 (r := 12) (by norm_num) (by simp [spokeModuli]; norm_num)
  have nc₁ := hn 1 0 (r := 12) (by norm_num) (by simp [spokeModuli]; norm_num)
  have nc₂ := hn 2 0 (r := 12) (by norm_num) (by simp [spokeModuli]; norm_num)
  have nd₁ := hn 1 1 (r := 4) (by norm_num) (by simp [spokeModuli]; norm_num)
  have ne₁ := hn 1 2 (r := 16) (by norm_num) (by simp [spokeModuli]; norm_num)
  have R0 := hrow 0
  have R1 := hrow 1
  have R2 := hrow 2
  have K0 := hcol 0
  have K1 := hcol 1
  have K2 := hcol 2
  have o := horth 1 2
  simp [Fin.sum_univ_three, spokeWeight, Fin.ext_iff] at R0 R1 R2 K0 K1 K2 o
  have hss : s * conj s = 1 := by
    rw [hs, map_neg, Complex.conj_conj, neg_mul_neg, mul_comm, hκ]
  obtain ⟨ha, hsum, hprod, hc₁, hc₂, hd₁, hd₂, he₁, he₂⟩ := spoke_block_units
    (a := s * γ 0 0 / 9) (b₁ := s * γ 0 1 / 12) (b₂ := s * γ 0 2 / 12) (c₁ := s * γ 1 0 / 12)
    (c₂ := s * γ 2 0 / 12) (d₁ := s * γ 1 1 / 4) (d₂ := s * γ 2 2 / 4) (e₁ := s * γ 1 2 / 16)
    (e₂ := s * γ 2 1 / 16) (by simpa using na) (by simpa using nb₁) (by simpa using nb₂)
    (by simpa using nc₁) (by simpa using nc₂) (by simpa using nd₁) (by simpa using ne₁)
    (by linear_combination (s / 3) * R0 + hsk) (by linear_combination (s / 4) * R1 + hsk)
    (by linear_combination (s / 4) * R2 + hsk) (by linear_combination (s / 3) * K0 + hsk)
    (by linear_combination (s / 4) * K1 + hsk) (by linear_combination (s / 4) * K2 + hsk)
    (by
      simp only [map_div₀, map_mul, map_ofNat]
      linear_combination (s * conj s / 16) * o - 4 * hss)
  set u : ℂ := s * γ 0 1 / 12 with hu
  set v : ℂ := s * γ 0 2 / 12 with hv
  have hγ : (fun j i => s * γ j i) = ![![-9, 12 * u, 12 * v], ![12 * v, 4, -4 * (2 + 3 * v)],
      ![12 * u, -4 * (2 + 3 * u), 4]] := by
    funext j i
    fin_cases j <;> fin_cases i <;> simp
    · linear_combination 9 * ha
    · rw [hu]; ring
    · rw [hv]; ring
    · linear_combination 12 * hc₁
    · linear_combination 4 * hd₁
    · linear_combination 4 * he₁
    · linear_combination 12 * hc₂
    · linear_combination 4 * he₂
    · linear_combination 4 * hd₂
  have hT : blockTurn (fun j i => s * γ j i)
      (blockTurn (fun j i => s * γ j i) ![0, 1, -1]) 0 = 0 := by
    rw [blockTurn_smul γ s ![0, 1, -1], blockTurn_smul, blockTurn_smul_right]
    simp [hturn]
  rw [hγ] at hT
  simp [blockTurn, Fin.sum_univ_three, spokeWeight] at hT
  have hv' : v = 1 / 2 - u := by linear_combination hsum
  rw [hv'] at hT hprod
  have hfin : (2025 / 2 : ℂ) * (2 * u - 1 / 2) = 0 := by
    linear_combination hT + (990 - 3960 * u) * hprod
  have h4 : u = 1 / 4 := by linear_combination (1 / 2025 : ℂ) * hfin
  rw [h4] at hprod
  norm_num at hprod

end SmallIndexSubfactors
