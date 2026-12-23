import Canon.Lemmas.LowRank.Basic

/-!
# Modular data of rank five: the normal form under a double transposition

Let `N, S, d, θ` be modular data with Galois symmetry on the five labels `one, x, a, b, z`, and
let every Galois permutation be trivial or the double transposition that exchanges the unit
with `x` and `a` with `b`.  Then the `S`-matrix is determined by few numbers: with signs `k` and
`l` the row of `x` is `(d x, 1, k d b, k d a, l d z)`, the rows of `a` and `b` are exchanged by
the double transposition up to these signs, the column of the fixed label `z` is an integer
multiple of `d z`, and the combinations of the remaining entries that every field automorphism
of `ℂ` fixes are rational.

* `ModularData.IsCongruenceData.exists_normal_form_of_double_transposition`: the normal form.
-/

namespace ModularData.IsCongruenceData

variable {I : Type*} [Fintype I] [DecidableEq I] {N : I → I → I → ℕ} {dual : I → I} {one : I}
  {S : Matrix I I ℂ} {d θ : I → ℂ} {D γ : ℂ}

/-- A field automorphism with trivial Galois permutation has the same sign at all labels. -/
private theorem sign_eq_sign_one (h : IsCongruenceData N dual one S d θ D γ) {τ : ℂ ≃+* ℂ}
    (hτ : h.perm τ = 1) (y : I) : h.sign τ y = h.sign τ one := by
  have h1 := h.galois_symm (h.galois_perm τ) one y
  rw [hτ, Equiv.Perm.one_apply, Equiv.Perm.one_apply] at h1
  have hd : S one y ≠ 0 := by
    rw [h.pre.hsymm, h.pre.hone]
    exact h.pre.hd y
  exact mul_right_cancel₀ hd h1

/-- When the Galois permutation of a field automorphism is an involution with a fixed label,
the signs at a label and at its image agree. -/
private theorem sign_mul_sign_perm (h : IsCongruenceData N dual one S d θ D γ) {σ : ℂ ≃+* ℂ}
    (hinv : ∀ y, h.perm σ (h.perm σ y) = y) {z : I} (hz : h.perm σ z = z) (y : I) :
    h.sign σ y * h.sign σ (h.perm σ y) = 1 := by
  have hσσ : h.perm (σ * σ) = 1 := by
    rw [map_mul]
    exact Equiv.ext fun y => by rw [Equiv.Perm.mul_apply, hinv, Equiv.Perm.one_apply]
  have h1 : ∀ y, h.sign (σ * σ) y = h.sign σ y * h.sign σ (h.perm σ y) := h.sign_mul σ σ
  rw [← h1, h.sign_eq_sign_one hσσ y, ← h.sign_eq_sign_one hσσ z, h1, hz]
  rcases h.sign_eq_one_or σ z with e | e <;> rw [e] <;> norm_num

/-- The quotient `B / (1 - e)` is carried to itself by a field automorphism that carries `B`
to `-B / e` and `e` to its inverse. -/
private theorem neg_div_div_one_sub_inv (B e : ℂ) (he : e ≠ 0) :
    -B / e / (1 - e⁻¹) = B / (1 - e) := by
  by_cases h1 : 1 - e = 0
  · have e1 : e = 1 := by linear_combination -h1
    rw [e1]
    simp
  · have h2 : e - 1 ≠ 0 := fun h0 => h1 (by linear_combination -h0)
    field_simp
    ring

/-- When every Galois permutation is trivial or that of `σ`, which exchanges the unit with `x`
and `a` with `b`, a field automorphism fixes the dimensions and the values of the characters,
or moves them as `σ` does. -/
private theorem map_dim_or (h : IsCongruenceData N dual one S d θ D γ) {x a b z : I}
    {σ : ℂ ≃+* ℂ} (h1 : h.perm σ one = x) (hab : h.perm σ a = b) (hba : h.perm σ b = a)
    (hcyc : ∀ τ : ℂ ≃+* ℂ, h.perm τ = 1 ∨ h.perm τ = h.perm σ) {k l : ℂ} (hxx : S x x = 1)
    (hxa : S x a = k * d b) (hxb : S x b = k * d a) (hxz : S x z = l * d z) (τ : ℂ ≃+* ℂ) :
    (τ (d a) = d a ∧ τ (d b) = d b ∧ τ (d z) = d z ∧ τ (d x) = d x ∧
      τ (S a a / d a) = S a a / d a ∧ τ (S a b / d b) = S a b / d b) ∨
    (τ (d a) = k * d b / d x ∧ τ (d b) = k * d a / d x ∧ τ (d z) = l * d z / d x ∧
      τ (d x) = (d x)⁻¹ ∧ τ (S a a / d a) = S a b / d b ∧ τ (S a b / d b) = S a a / d a) := by
  have hdim := h.galois_dim_eq_div (h.galois_perm τ)
  have hchar := h.map_div_dim τ
  rcases hcyc τ with e | e
  · left
    simp only [e, Equiv.Perm.one_apply, h.pre.hone, h.pre.hd1, div_one] at hdim hchar
    exact ⟨hdim a, hdim b, hdim z, hdim x, hchar a a, hchar a b⟩
  · right
    simp only [e, h1] at hdim
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hdim, h.pre.hsymm a x, hxa]
    · rw [hdim, h.pre.hsymm b x, hxb]
    · rw [hdim, h.pre.hsymm z x, hxz]
    · rw [hdim, hxx, one_div]
    · rw [hchar, e, hab]
    · rw [hchar, e, hba]

/-- The normal form of modular data on five labels `one, x, a, b, z` all of whose Galois
permutations are trivial or the double transposition `(one x)(a b)`: the rows of the `S`-matrix
at `x`, `a`, `b` in terms of two signs `k`, `l`, the integers `ρ`, `ω` in the column of the fixed
label `z`, and the rationality of the combinations that every field automorphism fixes. -/
theorem exists_normal_form_of_double_transposition (h : IsCongruenceData N dual one S d θ D γ)
    {x a b z : I} (hmem : ∀ y, y = one ∨ y = x ∨ y = a ∨ y = b ∨ y = z) {σ : ℂ ≃+* ℂ}
    (h1 : h.perm σ one = x) (hx1 : h.perm σ x = one) (hab : h.perm σ a = b)
    (hba : h.perm σ b = a) (hz : h.perm σ z = z)
    (hcyc : ∀ τ : ℂ ≃+* ℂ, h.perm τ = 1 ∨ h.perm τ = h.perm σ) :
    ∃ (k l : ℂ) (ρ ω : ℤ), (k = 1 ∨ k = -1) ∧ (l = 1 ∨ l = -1) ∧ S x x = 1 ∧
      S x a = k * d b ∧ S x b = k * d a ∧ S x z = l * d z ∧ S b b = S a a ∧
      S b z = k * l * S a z ∧ S a z = ρ * d z ∧ S z z = ω * d z ∧
      (∃ q : ℚ, d a + k * l * d b = q * d z) ∧ (∃ q : ℚ, S a a + k * l * S a b = q * d z) ∧
      (∃ n : ℤ, d z ^ 2 = n * (l * d x)) ∧
      (∃ q : ℚ, (d a - k * l * d b) / (1 - l * d x) = q) ∧ σ (d x) = (d x)⁻¹ := by
  have hε := h.sign_eq_one_or σ
  have hgal := h.galois_perm σ
  have hinv : ∀ y, h.perm σ (h.perm σ y) = y := fun y => by
    rcases hmem y with rfl | rfl | rfl | rfl | rfl
    · rw [h1, hx1]
    · rw [hx1, h1]
    · rw [hab, hba]
    · rw [hba, hab]
    · rw [hz, hz]
  have hεε := h.sign_mul_sign_perm hinv hz
  have hsq : ∀ y, h.sign σ y * h.sign σ y = 1 := fun y => by
    rcases hε y with e | e <;> rw [e] <;> norm_num
  have hεx : h.sign σ x = h.sign σ one := by
    have e1 := hεε one
    rw [h1] at e1
    linear_combination h.sign σ one * e1 - h.sign σ x * hsq one
  have hεb : h.sign σ b = h.sign σ a := by
    have e1 := hεε a
    rw [hab] at e1
    linear_combination h.sign σ a * e1 - h.sign σ b * hsq a
  have hdx := h.pre.hd x
  have hdz := h.pre.hd z
  have hda := h.pre.hd a
  have hdb := h.pre.hd b
  -- the two signs
  have hk : h.sign σ one * h.sign σ a = 1 ∨ h.sign σ one * h.sign σ a = -1 := by
    rcases hε one with e | e <;> rcases hε a with e' | e' <;> rw [e, e'] <;> norm_num
  have hl : h.sign σ one * h.sign σ z = 1 ∨ h.sign σ one * h.sign σ z = -1 := by
    rcases hε one with e | e <;> rcases hε z with e' | e' <;> rw [e, e'] <;> norm_num
  -- the row of `x`
  have hxx : S x x = 1 := by
    have e1 := h.galois_S_one hε hgal x
    rw [h1, hx1, h.pre.hd1, hεx, hsq, mul_one] at e1
    exact e1
  have hxa : S x a = h.sign σ one * h.sign σ a * d b := by
    have e1 := h.galois_S_one hε hgal a
    rwa [h1, hab] at e1
  have hxb : S x b = h.sign σ one * h.sign σ a * d a := by
    have e1 := h.galois_S_one hε hgal b
    rwa [h1, hba, hεb] at e1
  have hxz : S x z = h.sign σ one * h.sign σ z * d z := by
    have e1 := h.galois_S_one hε hgal z
    rwa [h1, hz] at e1
  -- the rows of `a` and `b`
  have hbb : S b b = S a a := by
    have e1 := h.galois_symm hgal a b
    rw [hab, hba, hεb] at e1
    exact (mul_left_cancel₀ (h.galois_sign_ne_zero hgal a) e1).symm
  have hbz : S b z = h.sign σ one * h.sign σ a * (h.sign σ one * h.sign σ z) * S a z := by
    have e1 := h.galois_symm hgal a z
    rw [hab, hz] at e1
    linear_combination (-h.sign σ a) * e1 - S b z * hsq a
      - h.sign σ a * h.sign σ z * S a z * hsq one
  -- the column of the fixed label
  have hfix : ∀ τ : ℂ ≃+* ℂ, h.perm τ z = z := fun τ => by
    rcases hcyc τ with e | e <;> rw [e]
    · rfl
    · exact hz
  obtain ⟨ρ, hρ⟩ := h.exists_int_eq_div_dim hfix a
  obtain ⟨ω, hω⟩ := h.exists_int_eq_div_dim hfix z
  -- every field automorphism fixes the dimensions and the characters, or acts as `σ` does
  generalize h.sign σ one * h.sign σ a = k at hk hxa hxb hbz
  generalize h.sign σ one * h.sign σ z = l at hl hxz hbz
  have hkk : k * k = 1 := by rcases hk with e | e <;> rw [e] <;> norm_num
  have hll : l * l = 1 := by rcases hl with e | e <;> rw [e] <;> norm_num
  have hact := h.map_dim_or h1 hab hba hcyc hxx hxa hxb hxz
  have hτk : ∀ τ : ℂ ≃+* ℂ, τ k = k := fun τ => by
    rcases hk with e | e <;> rw [e] <;> simp
  have hτl : ∀ τ : ℂ ≃+* ℂ, τ l = l := fun τ => by
    rcases hl with e | e <;> rw [e] <;> simp
  -- the rational combinations
  have hA : ∃ q : ℚ, d a + k * l * d b = q * d z := by
    obtain ⟨q, hq⟩ := Complex.mem_range_algebraMap_rat_of_forall_ringEquiv
      (z := (d a + k * l * d b) / d z) fun τ => by
        rcases hact τ with ⟨ea, eb, ez, -, -, -⟩ | ⟨ea, eb, ez, -, -, -⟩
        · rw [map_div₀, map_add, map_mul, map_mul, hτk, hτl, ea, eb, ez]
        · rw [map_div₀, map_add, map_mul, map_mul, hτk, hτl, ea, eb, ez]
          rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> field_simp <;> ring
    refine ⟨q, ?_⟩
    rw [eq_ratCast] at hq
    rw [hq]
    field_simp
  have hP : ∃ q : ℚ, S a a + k * l * S a b = q * d z := by
    have e0 : (S a a + k * l * S a b) / d z
        = (S a a / d a * d a + k * l * (S a b / d b * d b)) / d z := by
      field_simp
    obtain ⟨q, hq⟩ := Complex.mem_range_algebraMap_rat_of_forall_ringEquiv
      (z := (S a a + k * l * S a b) / d z) fun τ => by
        rw [e0]
        rcases hact τ with ⟨ea, eb, ez, -, eaa, eab⟩ | ⟨ea, eb, ez, -, eaa, eab⟩
        · rw [map_div₀, map_add, map_mul, map_mul, map_mul, map_mul, hτk, hτl, ea, eb, ez, eaa,
            eab]
        · rw [map_div₀, map_add, map_mul, map_mul, map_mul, map_mul, hτk, hτl, ea, eb, ez, eaa,
            eab]
          rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> field_simp <;> ring
    refine ⟨q, ?_⟩
    rw [eq_ratCast] at hq
    rw [hq]
    field_simp
  have hn : ∃ n : ℤ, d z ^ 2 = n * (l * d x) := by
    have hint : IsIntegral ℤ (l * d z ^ 2 * (d x)⁻¹) := by
      have hl' : IsIntegral ℤ l := by
        rcases hl with e | e <;> rw [e]
        · exact isIntegral_one
        · exact isIntegral_one.neg
      have hinv' := h.isIntegral_inv_dim_galois_one hε hgal
      rw [h1] at hinv'
      exact (hl'.mul ((h.isIntegral_dim z).pow 2)).mul hinv'
    obtain ⟨n, hn⟩ := Complex.exists_intCast_eq_of_isIntegral_of_forall_ringEquiv hint
      fun τ => by
        rcases hact τ with ⟨-, -, ez, ex, -, -⟩ | ⟨-, -, ez, ex, -, -⟩
        · rw [map_mul, map_mul, map_pow, map_inv₀, hτl, ez, ex]
        · rw [map_mul, map_mul, map_pow, map_inv₀, hτl, ez, ex]
          rcases hl with rfl | rfl <;> field_simp
    refine ⟨n, ?_⟩
    rw [← hn]
    rcases hl with rfl | rfl <;> field_simp
  have hB : ∃ q : ℚ, (d a - k * l * d b) / (1 - l * d x) = q := by
    obtain ⟨q, hq⟩ := Complex.mem_range_algebraMap_rat_of_forall_ringEquiv
      (z := (d a - k * l * d b) / (1 - l * d x)) fun τ => by
        rcases hact τ with ⟨ea, eb, -, ex, -, -⟩ | ⟨ea, eb, -, ex, -, -⟩
        · rw [map_div₀, map_sub, map_sub, map_mul, map_mul, map_mul, map_one, hτk, hτl, ea, eb,
            ex]
        · rw [map_div₀, map_sub, map_sub, map_mul, map_mul, map_mul, map_one, hτk, hτl, ea, eb,
            ex]
          have hl0 : l ≠ 0 := fun h0 => by simp [h0] at hll
          have e1 : k * d b / d x - k * l * (k * d a / d x)
              = -(d a - k * l * d b) / (l * d x) := by
            rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> field_simp <;> ring
          have e2 : l * (d x)⁻¹ = (l * d x)⁻¹ := by
            rcases hl with rfl | rfl <;> field_simp
          rw [e1, e2]
          exact neg_div_div_one_sub_inv _ _ (mul_ne_zero hl0 hdx)
    exact ⟨q, by rw [← hq, eq_ratCast]⟩
  have hσx : σ (d x) = (d x)⁻¹ := by
    rw [h.galois_dim_eq_div hgal, h1, hxx, one_div]
  refine ⟨k, l, ρ, ω, hk, hl, hxx, hxa, hxb, hxz, hbb, hbz, ?_, ?_, hA, hP, hn, hB, hσx⟩
  · rw [← hρ]
    field_simp
  · rw [← hω]
    field_simp

end ModularData.IsCongruenceData
