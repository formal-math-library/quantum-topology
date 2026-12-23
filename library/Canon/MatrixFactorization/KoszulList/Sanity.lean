import Canon.MatrixFactorization.KoszulList
import Canon.MatrixFactorization.Koszul.Sanity
import Canon.Lemmas.MatrixFactorization.Computations

/-!
# Tests for the Koszul factorization of a sequence

The Koszul factorization of the empty sequence is the polynomial ring in parity `0` and degree
`0` with zero differential, and its cohomology is of dimension one. That of a sequence of `m`
pairs has `2 ^ m` basis elements, half of them even and half odd when `m ≥ 1`, and it is a
2-complex exactly when the sequence is orthogonal. That of a one term sequence has the form of
the rank one factorization of its term; its cohomology vanishes when the first polynomial has a
nonzero constant term, and has its two basis elements for a basis when both polynomials have no
constant term. That of a two term sequence has the four basis elements and the differential of
the tensor product.
-/

namespace MatrixFactorization

section

open TensorProduct

variable {ι : Type}

/-- Value. The Koszul factorization of the empty sequence is `R → 0 → R`: one basis element,
even and of degree `0`, and zero differential. -/
theorem koszulList_nil_form (n : ℕ) :
    ∃ g₀ : (koszulList (ι := ι) n []).Gen, (∀ g, g = g₀) ∧
      (koszulList (ι := ι) n []).parity g₀ = 0 ∧ (koszulList (ι := ι) n []).deg g₀ = 0 ∧
      (koszulList (ι := ι) n []).d = 0 :=
  ⟨(), fun _ => rfl, rfl, rfl, rfl⟩

/-- Value. The Koszul factorization of a sequence of `m` pairs has `2 ^ m` basis elements. -/
theorem koszulList_card (n : ℕ)
    (l : List {p : MvPolynomial ι ℚ × MvPolynomial ι ℚ × ℤ //
      HasDegree p.1 p.2.2 ∧ HasDegree p.2.1 (2 * (n + 1) - p.2.2)}) :
    Nat.card (koszulList n l).Gen = 2 ^ l.length := by
  induction l with
  | nil =>
    show Nat.card Unit = 2 ^ 0
    simp
  | cons p l ih =>
    show Nat.card (Fin 2 × (koszulList n l).Gen) = 2 ^ (l.length + 1)
    rw [Nat.card_prod, ih, Nat.card_fin, pow_succ, mul_comm]

/-- Property. The Koszul factorization of a sequence with the single term `(a, b)` has the form
of `{a, b}`: an even basis element `g₀` of degree `0` and an odd one `g₁` of degree
`n + 1 - k`, and no others; the differential takes `g₀` to `a g₁` and `g₁` to `b g₀`. -/
theorem koszulList_singleton_form (n : ℕ)
    (p : {p : MvPolynomial ι ℚ × MvPolynomial ι ℚ × ℤ //
      HasDegree p.1 p.2.2 ∧ HasDegree p.2.1 (2 * (n + 1) - p.2.2)}) :
    let K := koszulList n [p]
    let B := K.basis
    ∃ g₀ g₁ : K.Gen,
      (∀ g, g = g₀ ∨ g = g₁) ∧ K.parity g₀ = 0 ∧ K.parity g₁ = 1 ∧
      K.deg g₀ = 0 ∧ K.deg g₁ = n + 1 - p.1.2.2 ∧
      K.d (B g₀) = p.1.1 • B g₁ ∧ K.d (B g₁) = p.1.2.1 • B g₀ := by
  intro _ _
  show ∃ g₀ g₁ : (koszulList n [p]).Gen,
      (∀ g, g = g₀ ∨ g = g₁) ∧
      (koszulList n [p]).parity g₀ = 0 ∧ (koszulList n [p]).parity g₁ = 1 ∧
      (koszulList n [p]).deg g₀ = 0 ∧ (koszulList n [p]).deg g₁ = n + 1 - p.1.2.2 ∧
      (koszulList n [p]).d ((koszulList n [p]).basis g₀) = p.1.1 • (koszulList n [p]).basis g₁ ∧
      (koszulList n [p]).d ((koszulList n [p]).basis g₁)
        = p.1.2.1 • (koszulList n [p]).basis g₀
  obtain ⟨g₀, g₁, hall, hp0, hp1, hd0, hd1, h0, h1⟩ :=
    koszul_form n p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2
  obtain ⟨u₀, hu, hup, hud, hz⟩ := koszulList_nil_form (ι := ι) n
  refine ⟨(g₀, u₀), (g₁, u₀), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨g, u⟩
    rw [hu u]
    rcases hall g with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h])
  · show (koszul n p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2).parity g₀ + (koszulList n []).parity u₀ = 0
    rw [hp0, hup, add_zero]
  · show (koszul n p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2).parity g₁ + (koszulList n []).parity u₀ = 1
    rw [hp1, hup, add_zero]
  · show (koszul n p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2).deg g₀ + (koszulList n []).deg u₀ = 0
    rw [hd0, hud, add_zero]
  · show (koszul n p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2).deg g₁ + (koszulList n []).deg u₀
      = n + 1 - p.1.2.2
    rw [hd1, hud, add_zero]
  · show ((koszul n p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2).tensor (koszulList n [])).d
        (((koszul n p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2).tensor (koszulList n [])).basis (g₀, u₀))
      = p.1.1 • ((koszul n p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2).tensor (koszulList n [])).basis
          (g₁, u₀)
    rw [GradedFactorization.tensor_d_basis, GradedFactorization.tensor_basis, h0,
      TensorProduct.smul_tmul', hz, LinearMap.zero_apply, TensorProduct.tmul_zero]
    exact (add_zero _).trans (TensorProduct.smul_tmul' _ _ _)
  · show ((koszul n p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2).tensor (koszulList n [])).d
        (((koszul n p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2).tensor (koszulList n [])).basis (g₁, u₀))
      = p.1.2.1 • ((koszul n p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2).tensor (koszulList n [])).basis
          (g₀, u₀)
    rw [GradedFactorization.tensor_d_basis, GradedFactorization.tensor_basis, h1,
      TensorProduct.smul_tmul', hz, LinearMap.zero_apply, TensorProduct.tmul_zero]
    exact (add_zero _).trans (TensorProduct.smul_tmul' _ _ _)

/-- Value. The Koszul factorization of a sequence with two terms `(a₁, b₁)` and `(a₂, b₂)`, with
`a₁` of degree `k₁` and `a₂` of degree `k₂`, has four basis elements: `e`, even of degree `0`,
`e₁`, odd of degree `n + 1 - k₁`, `e₂`, odd of degree `n + 1 - k₂`, and `e₁₂`, even of degree
`2 (n + 1) - k₁ - k₂`. The differential of the tensor product is
`d e = a₁ e₁ + a₂ e₂`, `d e₁ = b₁ e - a₂ e₁₂`, `d e₂ = b₂ e + a₁ e₁₂` and
`d e₁₂ = b₁ e₂ - b₂ e₁`. -/
theorem koszulList_pair_form (n : ℕ) (a₁ b₁ a₂ b₂ : MvPolynomial ι ℚ) (k₁ k₂ : ℤ)
    (ha₁ : HasDegree a₁ k₁) (hb₁ : HasDegree b₁ (2 * (n + 1) - k₁)) (ha₂ : HasDegree a₂ k₂)
    (hb₂ : HasDegree b₂ (2 * (n + 1) - k₂)) :
    let K := koszulList n [⟨(a₁, b₁, k₁), ha₁, hb₁⟩, ⟨(a₂, b₂, k₂), ha₂, hb₂⟩]
    let G := K.Gen
    let P : G → ZMod 2 := K.parity
    let Q : G → ℤ := K.deg
    let B := K.basis
    let D := K.d
    ∃ e e₁ e₂ e₁₂ : G,
      (∀ g, g = e ∨ g = e₁ ∨ g = e₂ ∨ g = e₁₂) ∧
      P e = 0 ∧ P e₁ = 1 ∧ P e₂ = 1 ∧ P e₁₂ = 0 ∧
      Q e = 0 ∧ Q e₁ = n + 1 - k₁ ∧ Q e₂ = n + 1 - k₂ ∧ Q e₁₂ = 2 * (n + 1) - k₁ - k₂ ∧
      D (B e) = a₁ • B e₁ + a₂ • B e₂ ∧ D (B e₁) = b₁ • B e - a₂ • B e₁₂ ∧
      D (B e₂) = b₂ • B e + a₁ • B e₁₂ ∧ D (B e₁₂) = b₁ • B e₂ - b₂ • B e₁ := by
  intro _ _ _ _ _ _
  suffices key : ∀ p q : {p : MvPolynomial ι ℚ × MvPolynomial ι ℚ × ℤ //
      HasDegree p.1 p.2.2 ∧ HasDegree p.2.1 (2 * (n + 1) - p.2.2)},
    ∃ e e₁ e₂ e₁₂ : (koszulList n [p, q]).Gen,
      (∀ g, g = e ∨ g = e₁ ∨ g = e₂ ∨ g = e₁₂) ∧
      (koszulList n [p, q]).parity e = 0 ∧ (koszulList n [p, q]).parity e₁ = 1 ∧
      (koszulList n [p, q]).parity e₂ = 1 ∧ (koszulList n [p, q]).parity e₁₂ = 0 ∧
      (koszulList n [p, q]).deg e = 0 ∧ (koszulList n [p, q]).deg e₁ = n + 1 - p.1.2.2 ∧
      (koszulList n [p, q]).deg e₂ = n + 1 - q.1.2.2 ∧
      (koszulList n [p, q]).deg e₁₂ = 2 * (n + 1) - p.1.2.2 - q.1.2.2 ∧
      (koszulList n [p, q]).d ((koszulList n [p, q]).basis e)
        = p.1.1 • (koszulList n [p, q]).basis e₁ + q.1.1 • (koszulList n [p, q]).basis e₂ ∧
      (koszulList n [p, q]).d ((koszulList n [p, q]).basis e₁)
        = p.1.2.1 • (koszulList n [p, q]).basis e - q.1.1 • (koszulList n [p, q]).basis e₁₂ ∧
      (koszulList n [p, q]).d ((koszulList n [p, q]).basis e₂)
        = q.1.2.1 • (koszulList n [p, q]).basis e + p.1.1 • (koszulList n [p, q]).basis e₁₂ ∧
      (koszulList n [p, q]).d ((koszulList n [p, q]).basis e₁₂)
        = p.1.2.1 • (koszulList n [p, q]).basis e₂
          - q.1.2.1 • (koszulList n [p, q]).basis e₁
    from key ⟨(a₁, b₁, k₁), ha₁, hb₁⟩ ⟨(a₂, b₂, k₂), ha₂, hb₂⟩
  intro p q
  obtain ⟨k₀, k₁, hallK, hpK0, hpK1, hdK0, hdK1, hK0, hK1⟩ :=
    koszul_form n p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2
  obtain ⟨l₀, l₁, hallL, hpL0, hpL1, hdL0, hdL1, hL0, hL1⟩ := koszulList_singleton_form n q
  have hs0 : paritySign (0 : ZMod 2) = 1 := rfl
  have hs1 : paritySign (1 : ZMod 2) = -1 := rfl
  have hd : ∀ (k : (koszul n p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2).Gen) (l : (koszulList n [q]).Gen),
      (koszulList n [p, q]).d ((koszulList n [p, q]).basis (k, l))
        = (koszul n p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2).d
            ((koszul n p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2).basis k)
            ⊗ₜ[MvPolynomial ι ℚ] (koszulList n [q]).basis l
          + paritySign ((koszul n p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2).parity k)
            • ((koszul n p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2).basis k
              ⊗ₜ[MvPolynomial ι ℚ] (koszulList n [q]).d ((koszulList n [q]).basis l)) :=
    fun k l => GradedFactorization.tensor_d_basis _ _ k l
  have hb : ∀ (k : (koszul n p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2).Gen) (l : (koszulList n [q]).Gen),
      (koszulList n [p, q]).basis (k, l)
        = (koszul n p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2).basis k
          ⊗ₜ[MvPolynomial ι ℚ] (koszulList n [q]).basis l :=
    fun k l => GradedFactorization.tensor_basis _ _ k l
  refine ⟨(k₀, l₀), (k₁, l₀), (k₀, l₁), (k₁, l₁), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · rintro ⟨g, h⟩
    rcases hallK g with hg | hg <;> rcases hallL h with hh | hh
    · exact Or.inl (by rw [hg, hh])
    · exact Or.inr (Or.inr (Or.inl (by rw [hg, hh])))
    · exact Or.inr (Or.inl (by rw [hg, hh]))
    · exact Or.inr (Or.inr (Or.inr (by rw [hg, hh])))
  · show (koszul n p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2).parity k₀ + (koszulList n [q]).parity l₀ = 0
    rw [hpK0, hpL0, add_zero]
  · show (koszul n p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2).parity k₁ + (koszulList n [q]).parity l₀ = 1
    rw [hpK1, hpL0, add_zero]
  · show (koszul n p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2).parity k₀ + (koszulList n [q]).parity l₁ = 1
    rw [hpK0, hpL1, zero_add]
  · show (koszul n p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2).parity k₁ + (koszulList n [q]).parity l₁ = 0
    rw [hpK1, hpL1]
    rfl
  · show (koszul n p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2).deg k₀ + (koszulList n [q]).deg l₀ = 0
    rw [hdK0, hdL0, add_zero]
  · show (koszul n p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2).deg k₁ + (koszulList n [q]).deg l₀
      = n + 1 - p.1.2.2
    rw [hdK1, hdL0, add_zero]
  · show (koszul n p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2).deg k₀ + (koszulList n [q]).deg l₁
      = n + 1 - q.1.2.2
    rw [hdK0, hdL1, zero_add]
  · show (koszul n p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2).deg k₁ + (koszulList n [q]).deg l₁
      = 2 * (n + 1) - p.1.2.2 - q.1.2.2
    rw [hdK1, hdL1]
    ring
  · rw [hd, hb, hb, hK0, hL0, hpK0, hs0, one_smul]
    exact congrArg₂ (· + ·) (TensorProduct.smul_tmul' _ _ _).symm (TensorProduct.tmul_smul _ _ _)
  · rw [hd, hb, hb, hK1, hL0, hpK1, hs1, neg_one_smul]
    refine Eq.trans ?_ (sub_eq_add_neg _ _).symm
    exact congrArg₂ (· + ·) (TensorProduct.smul_tmul' _ _ _).symm
      (congrArg Neg.neg (TensorProduct.tmul_smul _ _ _))
  · rw [hd, hb, hb, hK0, hL1, hpK0, hs0, one_smul]
    refine Eq.trans ?_ (add_comm _ _)
    exact congrArg₂ (· + ·) (TensorProduct.smul_tmul' _ _ _).symm (TensorProduct.tmul_smul _ _ _)
  · rw [hd, hb, hb, hK1, hL1, hpK1, hs1, neg_one_smul]
    refine Eq.trans ?_ (sub_eq_add_neg _ _).symm
    exact congrArg₂ (· + ·) (TensorProduct.smul_tmul' _ _ _).symm
      (congrArg Neg.neg (TensorProduct.tmul_smul _ _ _))

/-- Value. In the Koszul factorization of a sequence of `m + 1` pairs the basis elements of each
parity are `2 ^ m` in number: half of them are even and half are odd. -/
theorem koszulList_cons_card_parity (n : ℕ)
    (p : {p : MvPolynomial ι ℚ × MvPolynomial ι ℚ × ℤ //
      HasDegree p.1 p.2.2 ∧ HasDegree p.2.1 (2 * (n + 1) - p.2.2)})
    (l : List {p : MvPolynomial ι ℚ × MvPolynomial ι ℚ × ℤ //
      HasDegree p.1 p.2.2 ∧ HasDegree p.2.1 (2 * (n + 1) - p.2.2)}) (ε : ZMod 2) :
    Nat.card {g // (koszulList n (p :: l)).parity g = ε} = 2 ^ l.length := by
  rw [← koszulList_card n l]
  have key : ∀ (ε q : ZMod 2) (g : Fin 2),
      (if g = 0 then (0 : ZMod 2) else 1) + q = ε ↔ g = if q = ε then 0 else 1 := by decide
  refine Nat.card_congr
    { toFun := fun x => x.1.2
      invFun := fun h => ⟨((if (koszulList n l).parity h = ε then 0 else 1 : Fin 2), h),
        (key ε _ _).mpr rfl⟩
      left_inv := ?_
      right_inv := fun h => rfl }
  rintro ⟨⟨g, h⟩, hx⟩
  exact Subtype.ext (Prod.ext ((key ε _ g).mp hx).symm rfl)

/-- Value. The cohomology of the Koszul factorization `R → 0 → R` of the empty sequence is of
dimension one in even parity and degree `0`, and zero elsewhere. -/
theorem finrank_cohomology_koszulList_nil (n : ℕ) (ε : ZMod 2) (j : ℤ) :
    Module.finrank ℚ ((koszulList (ι := ι) n []).cohomology ε j)
      = if ε = 0 ∧ j = 0 then 1 else 0 := by
  have h0 : (koszulList (ι := ι) n []).dBar = 0 := by
    refine GradedFactorization.dBar_eq_zero _ fun g h => ?_
    rw [(koszulList_nil_form (ι := ι) n).choose_spec.2.2.2, LinearMap.zero_apply, map_zero,
      Finsupp.zero_apply, map_zero]
  have hfin : Finite (koszulList (ι := ι) n []).Gen := inferInstanceAs (Finite Unit)
  rw [GradedFactorization.finrank_cohomology_of_dBar_eq_zero _ h0 ε j]
  by_cases h : ε = 0 ∧ j = 0
  · rw [if_pos h]
    obtain ⟨rfl, rfl⟩ := h
    have : Unique {g : Unit // (0 : ZMod 2) = 0 ∧ (0 : ℤ) = 0} := ⟨⟨⟨(), rfl, rfl⟩⟩, fun _ => rfl⟩
    show Nat.card {g : Unit // (0 : ZMod 2) = 0 ∧ (0 : ℤ) = 0} = 1
    exact Nat.card_unique
  · rw [if_neg h]
    have : IsEmpty {g : Unit // (0 : ZMod 2) = ε ∧ (0 : ℤ) = j} :=
      ⟨fun x => h ⟨x.2.1.symm, x.2.2.symm⟩⟩
    show Nat.card {g : Unit // (0 : ZMod 2) = ε ∧ (0 : ℤ) = j} = 0
    exact Nat.card_of_isEmpty

/-- Example. When `a` has a nonzero constant term, so that `a` and `b` generate the unit ideal,
the Koszul factorization of the one term sequence `(a, b)` has no cohomology. -/
theorem subsingleton_cohomology_koszulList_singleton (n : ℕ)
    (p : {p : MvPolynomial ι ℚ × MvPolynomial ι ℚ × ℤ //
      HasDegree p.1 p.2.2 ∧ HasDegree p.2.1 (2 * (n + 1) - p.2.2)})
    (hp : MvPolynomial.constantCoeff p.1.1 ≠ 0) (ε : ZMod 2) (j : ℤ) :
    Subsingleton ((koszulList n [p]).cohomology ε j) := by
  obtain ⟨g₀, g₁, hall, hp0, hp1, -, -, h0, -⟩ := koszulList_singleton_form n p
  have hne : g₀ ≠ g₁ := fun h => absurd (hp0.symm.trans (h ▸ hp1)) (by decide)
  exact GradedFactorization.subsingleton_cohomology_of_two _ g₀ g₁ hne hall _ h0 hp ε j

/-- Value. When `a` and `b` have no constant terms, the cohomology of the Koszul factorization of
the one term sequence `(a, b)`, with `a` of degree `k`, is of dimension one in even parity and
degree `0`, of dimension one in odd parity and degree `n + 1 - k`, and zero elsewhere. -/
theorem finrank_cohomology_koszulList_singleton (n : ℕ)
    (p : {p : MvPolynomial ι ℚ × MvPolynomial ι ℚ × ℤ //
      HasDegree p.1 p.2.2 ∧ HasDegree p.2.1 (2 * (n + 1) - p.2.2)})
    (ha : MvPolynomial.constantCoeff p.1.1 = 0) (hb : MvPolynomial.constantCoeff p.1.2.1 = 0)
    (ε : ZMod 2) (j : ℤ) :
    Module.finrank ℚ ((koszulList n [p]).cohomology ε j)
      = (if ε = 0 ∧ j = 0 then 1 else 0) + (if ε = 1 ∧ j = n + 1 - p.1.2.2 then 1 else 0) := by
  obtain ⟨g₀, g₁, hall, hp0, hp1, hd0, hd1, h0, h1⟩ := koszulList_singleton_form n p
  have hne : g₀ ≠ g₁ := fun h => absurd (hp0.symm.trans (h ▸ hp1)) (by decide)
  rw [GradedFactorization.finrank_cohomology_of_two _ g₀ g₁ hne hall _ _ h0 h1 ha hb, hp0, hp1,
    hd0, hd1]
  exact congrArg₂ (· + ·)
    (if_congr ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩ rfl rfl)
    (if_congr ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩ rfl rfl)

/-- Property. The Koszul factorization of a sequence is a 2-complex, its differential squares to
zero, exactly when the sequence is orthogonal: `∑ aᵢ bᵢ = 0`. -/
theorem koszulList_d_comp_d_eq_zero_iff (n : ℕ)
    (l : List {p : MvPolynomial ι ℚ × MvPolynomial ι ℚ × ℤ //
      HasDegree p.1 p.2.2 ∧ HasDegree p.2.1 (2 * (n + 1) - p.2.2)}) :
    (koszulList n l).d ∘ₗ (koszulList n l).d = 0
      ↔ (l.map fun p => p.1.1 * p.1.2.1).sum = 0 := by
  constructor
  · intro h
    have hpos : 0 < Nat.card (koszulList n l).Gen := by
      rw [koszulList_card]
      positivity
    obtain ⟨g⟩ := (Nat.card_pos_iff.mp hpos).1
    have e := (koszulList n l).d_sq ((koszulList n l).basis g)
    have h' : (koszulList n l).d ((koszulList n l).d ((koszulList n l).basis g)) = 0 :=
      LinearMap.congr_fun h _
    rw [h'] at e
    have e' := congrArg (fun v => (koszulList n l).basis.repr v g) e
    simpa using e'.symm
  · intro h
    refine LinearMap.ext fun m => ?_
    exact ((koszulList n l).d_sq m).trans ((congrArg (· • m) h).trans (zero_smul _ m))

end

end MatrixFactorization
