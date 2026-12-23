/-
Transitivity of the twist flows on one handle.
-/
import Canon.Lemmas.SU2Rep.Ergodicity.TwistFlow

/-!
# Twist flows on one handle

Elements of `SU(2)` solving linear conditions on traces, and the transitivity of the twist flows
along the two curves of a handle on the pairs with one given commutator other than `1`: given
`(a, b)` and `(a', b')`, some element commuting with `b⁻¹ b'` conjugates `b` to `a b a⁻¹`, so
three flows lead from the first pair to the second.

## Main definitions

* `SU2Rep.halfTrace`: half the trace of an element of `SU(2)`.
* `SU2Rep.TwistReach`: being joined by twist flows.

## Main statements

* `SU2Rep.twistReach_setHandle`: pairs with the same commutator other than `1` are joined.
-/

open Matrix WittenVolume
open scoped ComplexConjugate

noncomputable section

namespace SU2Rep

variable {g : ℕ}

/-- Half the trace of an element of `SU(2)`. -/
def halfTrace (A : (specialUnitaryGroup (Fin 2) ℂ)) : ℝ :=
  (A.1 0 0).re

/-- Conjugation does not change half the trace. -/
theorem halfTrace_conj (p A : (specialUnitaryGroup (Fin 2) ℂ)) : halfTrace (p * A * p⁻¹) =
    halfTrace A :=
  re_apply_zero_zero_conj p A

/-- Half the trace of a product does not depend on the order. -/
theorem halfTrace_mul_comm (A B : (specialUnitaryGroup (Fin 2) ℂ)) : halfTrace (A * B) = halfTrace
    (B * A) := by
  rw [← halfTrace_conj B (A * B)]
  congr 1
  group

/-- Half the trace of the inverse. -/
theorem halfTrace_inv (A : (specialUnitaryGroup (Fin 2) ℂ)) : halfTrace A⁻¹ = halfTrace A := by
  simp [halfTrace, coe_inv_su2, star_apply]

/-- Elements with the same half trace are conjugate. -/
theorem exists_conj_eq_of_halfTrace_eq {A B : (specialUnitaryGroup (Fin 2) ℂ)}
    (h : halfTrace A = halfTrace B) :
    ∃ p : (specialUnitaryGroup (Fin 2) ℂ), p * A * p⁻¹ = B :=
  isConj_iff.1 ((isConj_iff_re_eq A B).2 h)

/-- An element which does not commute with another one is not `±1`. -/
theorem noncentral_of_not_commute {γ δ : (specialUnitaryGroup (Fin 2) ℂ)} (h : ¬ Commute γ δ) : γ.1
    ≠ 1 ∧ γ.1 ≠ -1 := by
  constructor <;> intro he <;> apply h <;> refine Subtype.ext ?_ <;>
    show γ.1 * δ.1 = δ.1 * γ.1 <;> rw [he] <;> simp

/-- An element which is `±1` commutes with everything. -/
theorem commute_of_central {γ : (specialUnitaryGroup (Fin 2) ℂ)} (h : ¬(γ.1 ≠ 1 ∧ γ.1 ≠ -1))
    (δ : (specialUnitaryGroup (Fin 2) ℂ)) : Commute γ δ :=
  not_not.1 fun hn => h (noncentral_of_not_commute hn)

/-- Two elements commuting with one element which is not `±1` commute with each other. -/
theorem commute_of_commute_noncentral {γ δ ε : (specialUnitaryGroup (Fin 2) ℂ)}
    (hγ : γ.1 ≠ 1 ∧ γ.1 ≠ -1)
    (hδ : Commute δ γ) (hε : Commute ε γ) : Commute δ ε := by
  obtain ⟨s, rfl⟩ := exists_twistPower_eq hγ hδ
  obtain ⟨t, rfl⟩ := exists_twistPower_eq hγ hε
  rw [Commute, SemiconjBy, ← twistPower_add, ← twistPower_add, add_comm]

/-- A commutator is `1` exactly for commuting elements. -/
theorem commutator_eq_one_iff {G : Type*} [Group G] {a b : G} :
    a * b * a⁻¹ * b⁻¹ = 1 ↔ Commute a b := by
  rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul, commute_iff_eq]

/-- The entries of a conjugate by a diagonal element. -/
theorem su2Diag_conj_apply {ζ : ℂ} (hζ : Complex.normSq ζ = 1)
    (M : (specialUnitaryGroup (Fin 2) ℂ)) :
    (su2Diag ζ hζ * M * (su2Diag ζ hζ)⁻¹).1 0 0 = M.1 0 0 ∧
      (su2Diag ζ hζ * M * (su2Diag ζ hζ)⁻¹).1 0 1 = ζ * ζ * M.1 0 1 := by
  have h1 : ζ * conj ζ = 1 := by rw [Complex.mul_conj, hζ, Complex.ofReal_one]
  show ((su2Diag ζ hζ).1 * M.1 * star (su2Diag ζ hζ).1) 0 0 = _ ∧
    ((su2Diag ζ hζ).1 * M.1 * star (su2Diag ζ hζ).1) 0 1 = _
  rw [coe_su2Diag, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.mul_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_mul]
  simp only [Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.star_def,
    Complex.conj_conj]
  exact ⟨by linear_combination (M.1 0 0) * h1, by ring⟩

/-- The half trace of the product with a diagonal element. -/
theorem halfTrace_su2Diag_mul {w : ℂ} (hw : Complex.normSq w = 1)
    (M : (specialUnitaryGroup (Fin 2) ℂ)) :
    halfTrace (su2Diag w hw * M) = w.re * (M.1 0 0).re - w.im * (M.1 0 0).im := by
  show (((su2Diag w hw).1 * M.1) 0 0).re = _
  rw [coe_su2Diag, Matrix.diagonal_mul, Matrix.cons_val_zero, Complex.mul_re]

/-- If `b₁` has the traces of `b` alone and after multiplication by `d`, some element commuting
with `d` conjugates `b` to `b₁`. -/
theorem exists_commute_conj_eq {d b b₁ : (specialUnitaryGroup (Fin 2) ℂ)} (hd : d.1 ≠ 1 ∧ d.1 ≠ -1)
    (h1 : halfTrace b₁ = halfTrace b) (h2 : halfTrace (d * b₁) = halfTrace (d * b)) :
    ∃ z : (specialUnitaryGroup (Fin 2) ℂ), Commute z d ∧ z * b * z⁻¹ = b₁ := by
  obtain ⟨k, hk⟩ := exists_conj_eq_su2Diag d
  have hi := im_upperEigenvalue_ne_zero hd
  set w := upperEigenvalue d
  set M := k * b * k⁻¹
  set M₁ := k * b₁ * k⁻¹
  have e1 : (M₁.1 0 0).re = (M.1 0 0).re := by
    show halfTrace M₁ = halfTrace M
    rw [halfTrace_conj, halfTrace_conj, h1]
  have e2 : (M₁.1 0 0).im = (M.1 0 0).im := by
    have hp : ∀ c : (specialUnitaryGroup (Fin 2) ℂ), halfTrace
      (su2Diag w (normSq_upperEigenvalue d) * (k * c * k⁻¹)) =
        halfTrace (d * c) := fun c => by
      rw [← hk, ← halfTrace_conj k (d * c)]
      congr 1
      group
    have := hp b₁
    rw [h2, ← hp b, halfTrace_su2Diag_mul, halfTrace_su2Diag_mul] at this
    rw [show M₁ = k * b₁ * k⁻¹ from rfl, show M = k * b * k⁻¹ from rfl] at e1 ⊢
    rw [e1, sub_right_inj] at this
    exact mul_left_cancel₀ hi this
  have e00 : M₁.1 0 0 = M.1 0 0 := Complex.ext e1 e2
  have hnorm : Complex.normSq (M₁.1 0 1) = Complex.normSq (M.1 0 1) := by
    obtain ⟨-, -, hn⟩ := (mem_specialUnitaryGroup_fin_two_iff M.1).1 M.2
    obtain ⟨-, -, hn₁⟩ := (mem_specialUnitaryGroup_fin_two_iff M₁.1).1 M₁.2
    have hn' : Complex.normSq (M.1 0 0) + Complex.normSq (M.1 0 1) = 1 := by exact_mod_cast hn
    have hn₁' : Complex.normSq (M₁.1 0 0) + Complex.normSq (M₁.1 0 1) = 1 := by
      exact_mod_cast hn₁
    rw [e00] at hn₁'
    linarith
  obtain ⟨ζ, hζ, e01⟩ : ∃ ζ : ℂ, Complex.normSq ζ = 1 ∧ ζ * ζ * M.1 0 1 = M₁.1 0 1 := by
    rcases eq_or_ne (M.1 0 1) 0 with h0 | h0
    · refine ⟨1, Complex.normSq_one, ?_⟩
      rw [h0, map_zero, Complex.normSq_eq_zero] at hnorm
      simp [h0, hnorm]
    · set r := M₁.1 0 1 / M.1 0 1
      have hr : ‖r‖ = 1 := by
        rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← Complex.normSq_eq_norm_sq,
          map_div₀, hnorm, div_self (by rwa [Ne, Complex.normSq_eq_zero])]
      refine ⟨Complex.exp ((r.arg / 2 : ℝ) * Complex.I),
        by rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow], ?_⟩
      rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, add_halves]
      have := Complex.norm_mul_exp_arg_mul_I r
      rw [hr, Complex.ofReal_one, one_mul] at this
      rw [this, div_mul_cancel₀ _ h0]
  have hconj : su2Diag ζ hζ * M * (su2Diag ζ hζ)⁻¹ = M₁ := by
    obtain ⟨f0, f1⟩ := su2Diag_conj_apply hζ M
    exact su2_ext (f0.trans e00.symm) (f1.trans e01)
  have hdk : d = k⁻¹ * su2Diag w (normSq_upperEigenvalue d) * k := by rw [← hk]; group
  refine ⟨k⁻¹ * su2Diag ζ hζ * k, ?_, ?_⟩
  · rw [commute_iff_eq, hdk]
    calc _ = k⁻¹ * (su2Diag ζ hζ * su2Diag w (normSq_upperEigenvalue d)) * k := by group
      _ = k⁻¹ * (su2Diag w (normSq_upperEigenvalue d) * su2Diag ζ hζ) * k := by
        rw [su2Diag_mul, su2Diag_mul]
        congr 2
        exact su2Diag_congr (mul_comm _ _)
      _ = _ := by group
  · calc _ = k⁻¹ * (su2Diag ζ hζ * M * (su2Diag ζ hζ)⁻¹) * k := by
          simp only [M]; group
      _ = _ := by rw [hconj]; simp only [M₁]; group

/-- For an element `c` there is an element `b` with `b`, `c b` and `e b` of trace zero. -/
theorem exists_halfTrace_eq_zero (c e : (specialUnitaryGroup (Fin 2) ℂ)) :
    ∃ b : (specialUnitaryGroup (Fin 2) ℂ), halfTrace b = 0 ∧ halfTrace (c * b) = 0 ∧ halfTrace
    (e * b) = 0 := by
  obtain ⟨k, hk⟩ := exists_conj_eq_su2Diag c
  set q := (k * e * k⁻¹).1 0 1
  obtain ⟨β, hβ, hq⟩ : ∃ β : ℂ, Complex.normSq β = 1 ∧ (q * conj β).re = 0 := by
    refine ⟨Complex.exp ((q.arg + Real.pi / 2 : ℝ) * Complex.I),
      by rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow], ?_⟩
    have hp := Complex.norm_mul_exp_arg_mul_I q
    generalize q.arg = θ at hp ⊢
    rw [← hp, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_assoc,
      ← Complex.exp_add]
    have : (θ : ℂ) * Complex.I + ((θ + Real.pi / 2 : ℝ) : ℂ) * -Complex.I =
        ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg,
      Real.cos_pi_div_two, mul_zero]
  set u := su2Mk 0 β (by simp [hβ])
  have hu : ∀ A : (specialUnitaryGroup (Fin 2) ℂ), halfTrace (A * (k⁻¹ * u * k)) = halfTrace
    (k * A * k⁻¹ * u) := fun A => by
    rw [← halfTrace_conj k (A * (k⁻¹ * u * k))]
    congr 1
    group
  refine ⟨k⁻¹ * u * k, ?_, ?_, ?_⟩
  · have := hu 1
    rw [one_mul, mul_one, mul_inv_cancel, one_mul] at this
    rw [this]
    simp [halfTrace, u, su2Mk]
  · rw [hu, hk, halfTrace_su2Diag_mul]
    simp [u, su2Mk]
  · rw [hu]
    show (((k * e * k⁻¹).1 * u.1) 0 0).re = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    have : (k * e * k⁻¹).1 0 0 * u.1 0 0 + (k * e * k⁻¹).1 0 1 * u.1 1 0 = -(q * conj β) := by
      simp [u, su2Mk, q]
    rw [this, Complex.neg_re, hq, neg_zero]

/-- In the centraliser of `b` some element `k` gives `p k` and `q k` the same trace. -/
theorem exists_commute_halfTrace_eq (b p q : (specialUnitaryGroup (Fin 2) ℂ)) :
    ∃ k : (specialUnitaryGroup (Fin 2) ℂ), Commute k b ∧ halfTrace (p * k) = halfTrace (q * k) := by
  obtain ⟨l, hl⟩ := exists_conj_eq_su2Diag b
  set D := (l * p * l⁻¹).1 0 0 - (l * q * l⁻¹).1 0 0
  obtain ⟨κ, hκ, hD⟩ : ∃ κ : ℂ, Complex.normSq κ = 1 ∧ (κ * D).re = 0 := by
    refine ⟨Complex.exp ((Real.pi / 2 - D.arg : ℝ) * Complex.I),
      by rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow], ?_⟩
    have hp := Complex.norm_mul_exp_arg_mul_I D
    generalize D.arg = θ at hp ⊢
    rw [← hp, mul_left_comm, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, sub_add_cancel,
      Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_two, mul_zero]
  refine ⟨l⁻¹ * su2Diag κ hκ * l, ?_, ?_⟩
  · have hb : b = l⁻¹ * su2Diag _ (normSq_upperEigenvalue b) * l := by rw [← hl]; group
    rw [commute_iff_eq, hb]
    calc _ = l⁻¹ * (su2Diag κ hκ * su2Diag _ (normSq_upperEigenvalue b)) * l := by group
      _ = l⁻¹ * (su2Diag _ (normSq_upperEigenvalue b) * su2Diag κ hκ) * l := by
        rw [su2Diag_mul, su2Diag_mul]
        congr 2
        exact su2Diag_congr (mul_comm _ _)
      _ = _ := by group
  · have hk : ∀ A : (specialUnitaryGroup (Fin 2) ℂ), halfTrace (A * (l⁻¹ * su2Diag κ hκ * l)) =
        halfTrace (su2Diag κ hκ * (l * A * l⁻¹)) := fun A => by
      rw [← halfTrace_conj l (A * (l⁻¹ * su2Diag κ hκ * l)), halfTrace_mul_comm (su2Diag κ hκ)]
      congr 1
      group
    rw [hk, hk, halfTrace_su2Diag_mul, halfTrace_su2Diag_mul]
    simp only [D, Complex.mul_re, Complex.sub_re, Complex.sub_im] at hD
    linarith

/-! ### Being joined by twist flows -/

/-- Two tuples are joined by twist flows. -/
def TwistReach (x y : Fin g × Fin 2 → (specialUnitaryGroup (Fin 2) ℂ)) : Prop :=
  Relation.ReflTransGen (fun u v => ∃ T t, twistFlow T t u = v) x y

/-- Being joined by twist flows is reflexive. -/
theorem TwistReach.refl (x : Fin g × Fin 2 → (specialUnitaryGroup (Fin 2) ℂ)) : TwistReach x x :=
  Relation.ReflTransGen.refl

/-- Being joined by twist flows is transitive. -/
theorem TwistReach.trans {x y z : Fin g × Fin 2 → (specialUnitaryGroup (Fin 2) ℂ)}
    (h : TwistReach x y)
    (h' : TwistReach y z) : TwistReach x z :=
  Relation.ReflTransGen.trans h h'

/-- Being joined by twist flows is symmetric. -/
theorem TwistReach.symm {x y : Fin g × Fin 2 → (specialUnitaryGroup (Fin 2) ℂ)}
    (h : TwistReach x y) : TwistReach y x := by
  induction h with
  | refl => exact TwistReach.refl _
  | tail _ h' ih =>
    obtain ⟨T, t, rfl⟩ := h'
    exact Relation.ReflTransGen.head
      ⟨T, -t, by rw [← twistFlow_add, neg_add_cancel, twistFlow_zero]⟩ ih

/-- Twist flows keep the product of the commutators of joined tuples. -/
theorem TwistReach.relator_eq {x y : Fin g × Fin 2 → (specialUnitaryGroup (Fin 2) ℂ)}
    (h : TwistReach x y) :
    relator y g = relator x g := by
  induction h with
  | refl => rfl
  | tail _ h' ih =>
    obtain ⟨T, t, rfl⟩ := h'
    rw [relator_twistFlow, ih]

/-- A twist by an element commuting with the value of a curve which is not `±1` is a flow. -/
theorem twistReach_twistMove (T : TwistCurve g) {h : (specialUnitaryGroup (Fin 2) ℂ)}
    {x : Fin g × Fin 2 → (specialUnitaryGroup (Fin 2) ℂ)}
    (hT : (curveValue T x).1 ≠ 1 ∧ (curveValue T x).1 ≠ -1) (hc : Commute h (curveValue T x)) :
    TwistReach x (twistMove T h x) := by
  obtain ⟨t, ht⟩ := exists_twistPower_eq hT hc
  exact Relation.ReflTransGen.single ⟨T, t, by rw [twistFlow, ht]⟩

/-- The tuple with the handle `i` replaced. -/
def setHandle (x : Fin g × Fin 2 → (specialUnitaryGroup (Fin 2) ℂ)) (i : Fin g)
    (a b : (specialUnitaryGroup (Fin 2) ℂ)) : Fin g × Fin 2 → (specialUnitaryGroup (Fin 2) ℂ) :=
  Function.update (Function.update x (i, 0) a) (i, 1) b

/-- A replaced handle has the new commutator. -/
theorem handle_setHandle_self (x : Fin g × Fin 2 → (specialUnitaryGroup (Fin 2) ℂ)) (i : Fin g)
    (a b : (specialUnitaryGroup (Fin 2) ℂ)) :
    handle (setHandle x i a b) i = a * b * a⁻¹ * b⁻¹ := by
  simp [handle, setHandle]

/-- The other handles of a replaced handle are unchanged. -/
theorem handle_setHandle_of_ne (x : Fin g × Fin 2 → (specialUnitaryGroup (Fin 2) ℂ)) {i k : Fin g}
    (a b : (specialUnitaryGroup (Fin 2) ℂ)) (h : k ≠ i) :
    handle (setHandle x i a b) k = handle x k := by
  simp [handle, setHandle, h]

/-- The twist along the second curve of a handle replaces the first element. -/
theorem twistMove_second_eq (x : Fin g × Fin 2 → (specialUnitaryGroup (Fin 2) ℂ)) (i : Fin g)
    (h : (specialUnitaryGroup (Fin 2) ℂ)) :
    twistMove (.second i) h x = setHandle x i (x (i, 0) * h⁻¹) (x (i, 1)) := by
  funext p
  obtain ⟨j, r⟩ := p
  by_cases hj : j = i
  · subst hj; fin_cases r <;> simp [twistMove, setHandle]
  · simp [twistMove, setHandle, hj]

/-- The twist along the first curve of a handle replaces the second element. -/
theorem twistMove_first_eq (x : Fin g × Fin 2 → (specialUnitaryGroup (Fin 2) ℂ)) (i : Fin g)
    (h : (specialUnitaryGroup (Fin 2) ℂ)) :
    twistMove (.first i) h x = setHandle x i (x (i, 0)) (x (i, 1) * h⁻¹) := by
  funext p
  obtain ⟨j, r⟩ := p
  by_cases hj : j = i
  · subst hj; fin_cases r <;> simp [twistMove, setHandle]
  · simp [twistMove, setHandle, hj]

/-- Pairs in one handle with the same commutator other than `1` are joined by twist flows. -/
theorem twistReach_setHandle (x : Fin g × Fin 2 → (specialUnitaryGroup (Fin 2) ℂ)) (i : Fin g)
    (hi : handle x i ≠ 1)
    {a' b' : (specialUnitaryGroup (Fin 2) ℂ)} (h : a' * b' * a'⁻¹ * b'⁻¹ = handle x i) :
    TwistReach x (setHandle x i a' b') := by
  set a := x (i, 0)
  set b := x (i, 1)
  set c := handle x i
  have hc : c = a * b * a⁻¹ * b⁻¹ := rfl
  have hab : ¬ Commute a b := fun hh => hi (commutator_eq_one_iff.2 hh)
  have ha'b' : ¬ Commute a' b' := fun hh => hi (h ▸ commutator_eq_one_iff.2 hh)
  have hb := noncentral_of_not_commute (fun hh : Commute b a => hab hh.symm)
  set d := b⁻¹ * b'
  obtain ⟨z, hzd, hz⟩ : ∃ z : (specialUnitaryGroup (Fin 2) ℂ), Commute z d ∧ z * b * z⁻¹ = a * b *
    a⁻¹ := by
    by_cases hd : d.1 ≠ 1 ∧ d.1 ≠ -1
    · refine exists_commute_conj_eq hd (halfTrace_conj a b) ?_
      have h1 : halfTrace (d * (a * b * a⁻¹)) = halfTrace (c * b') := by
        rw [halfTrace_mul_comm]
        exact congrArg halfTrace (by rw [hc]; simp only [d]; group)
      have h2 : halfTrace (d * b) = halfTrace (c * b') := by
        have e : c * b' = a' * b' * a'⁻¹ := by rw [← h]; group
        rw [e, halfTrace_conj, ← halfTrace_conj b (d * b)]
        exact congrArg halfTrace (by simp only [d]; group)
      rw [h1, h2]
    · exact ⟨a, (commute_of_central hd a).symm, rfl⟩
  -- first flow: `(a, b)` to `(z, b)`
  have hh : Commute (z⁻¹ * a) b := by
    rw [commute_iff_eq]
    calc z⁻¹ * a * b = z⁻¹ * (a * b * a⁻¹) * a := by group
      _ = b * (z⁻¹ * a) := by rw [← hz]; group
  set x₁ := twistMove (.second i) (z⁻¹ * a) x
  have hx₁ : x₁ = setHandle x i z b := by
    rw [show x₁ = setHandle x i (a * (z⁻¹ * a)⁻¹) b from twistMove_second_eq x i _]
    congr 1
    group
  have r₁ : TwistReach x x₁ := twistReach_twistMove (.second i) hb hh
  have hc₁ : z * b * z⁻¹ * b⁻¹ = c := by rw [hz, hc]
  have hzn := noncentral_of_not_commute
    (fun hh : Commute z b => hi (hc₁ ▸ commutator_eq_one_iff.2 hh))
  have e0 : x₁ (i, 0) = z := by rw [hx₁]; simp [setHandle]
  have e1 : x₁ (i, 1) = b := by rw [hx₁]; simp [setHandle]
  -- second flow: `(z, b)` to `(z, b')`
  set x₂ := twistMove (.first i) d⁻¹ x₁
  have hd' : Commute d⁻¹ (curveValue (.first i) x₁) := by
    show Commute d⁻¹ (x₁ (i, 0))
    rw [e0]
    exact hzd.symm.inv_left
  have r₂ : TwistReach x₁ x₂ :=
    twistReach_twistMove (.first i) (show (x₁ (i, 0)).1 ≠ 1 ∧ (x₁ (i, 0)).1 ≠ -1 by rwa [e0]) hd'
  have hx₂ : x₂ = setHandle x i z b' := by
    have : x₂ = setHandle x₁ i z (b * d⁻¹⁻¹) := by
      rw [show x₂ = _ from twistMove_first_eq x₁ i _, e0, e1]
    rw [this, hx₁, inv_inv, show b * d = b' by simp [d]]
    funext p
    obtain ⟨j, r⟩ := p
    by_cases hj : j = i
    · subst hj; fin_cases r <;> simp [setHandle]
    · simp [setHandle, hj]
  have hc₂ : z * b' * z⁻¹ * b'⁻¹ = c := by
    rw [← hc₁]
    calc z * b' * z⁻¹ * b'⁻¹ = z * b * (d * z⁻¹ * d⁻¹) * b⁻¹ := by simp only [d]; group
      _ = z * b * z⁻¹ * b⁻¹ := by rw [hzd.symm.inv_right.eq, mul_inv_cancel_right]
  have e0' : x₂ (i, 0) = z := by rw [hx₂]; simp [setHandle]
  have e1' : x₂ (i, 1) = b' := by rw [hx₂]; simp [setHandle]
  -- third flow: `(z, b')` to `(a', b')`
  have hh' : Commute (a'⁻¹ * z) b' := by
    have he : z * b' * z⁻¹ = a' * b' * a'⁻¹ := by
      calc z * b' * z⁻¹ = c * b' := by rw [← hc₂]; group
        _ = _ := by rw [← h]; group
    rw [commute_iff_eq]
    calc a'⁻¹ * z * b' = a'⁻¹ * (z * b' * z⁻¹) * z := by group
      _ = b' * (a'⁻¹ * z) := by rw [he]; group
  have hb'n := noncentral_of_not_commute (fun hh : Commute b' a' => ha'b' hh.symm)
  have r₃ : TwistReach x₂ (twistMove (.second i) (a'⁻¹ * z) x₂) :=
    twistReach_twistMove (.second i) (show (x₂ (i, 1)).1 ≠ 1 ∧ (x₂ (i, 1)).1 ≠ -1 by rwa [e1'])
      (by show Commute _ (x₂ (i, 1)); rwa [e1'])
  have hx₃ : twistMove (.second i) (a'⁻¹ * z) x₂ = setHandle x i a' b' := by
    rw [twistMove_second_eq, e0', e1', hx₂, show z * (a'⁻¹ * z)⁻¹ = a' by group]
    funext p
    obtain ⟨j, r⟩ := p
    by_cases hj : j = i
    · subst hj; fin_cases r <;> simp [setHandle]
    · simp [setHandle, hj]
  exact hx₃ ▸ (r₁.trans r₂).trans r₃

end SU2Rep
