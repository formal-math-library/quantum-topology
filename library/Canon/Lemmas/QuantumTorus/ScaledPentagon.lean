import Canon.Lemmas.QuantumTorus.Pentagon
import Mathlib.Tactic.IntervalCases

/-!
# The pentagon relation for scaled quantum mutations

The coordinate change of Chekhov and Fock for a diagonal exchange is a quantum mutation of a
quantum torus with parameter `q`: it multiplies the monomials by dilogarithm ratios for the same
parameter `q`.  Hiatt's extension of that coordinate change to the square roots of the generators
is a mutation of another kind.  The quantum torus has the parameter `t`, with `q = t ^ 4`, the
direction of the mutation is twice a basis vector, and the index of the dilogarithm ratio is a
quarter of the form against the direction.  This file proves the pentagon relation for such
*scaled* mutations: the quantum torus has a parameter `t`, the dilogarithm ratios have the
parameter `q = t ^ c` for an integer `c ≠ 0`, and the index of the ratio is given by an additive
map `α` with `ω x a = c * α x`, where `a` is the direction.

The six lattices of the pentagon may be different: in the application they are the lattices of
balanced weights of six ideal triangulations.  Each of them carries the two distinguished vectors
of the pentagon.  They are taken in one universe.

For `c = 1` and `t = q` this is the relation `Skein.pentagon_of_recursion`.

## Main definitions and results

* `Skein.IsTwisted.comp_lattice`: a twisted family composed with an isometry of lattices.
* `Skein.IsScaledPentagonStep`: one of the five mutations of the pentagon, with its lattice data.
* `Skein.scaled_pentagon`: five scaled mutations, alternately in two directions, compose to the
  exchange of the two directions.
-/

universe v

namespace Skein

variable {K : Type*} [CommRing K] {D : Type*} [DivisionRing D] [Algebra K D]

/-- Composing a twisted family with an additive map from another lattice that carries a form
`ω'` to the form `ω` gives a family twisted by `ω'`. -/
theorem IsTwisted.comp_lattice {L L' : Type*} [AddCommGroup L] [AddCommGroup L'] {t : Kˣ}
    {ω : L →+ L →+ ℤ} {ω' : L' →+ L' →+ ℤ} {E : L → D} (h : IsTwisted t ω E) (P : L' →+ L)
    (hP : ∀ x y, ω (P x) (P y) = ω' x y) : IsTwisted t ω' (fun x => E (P x)) := by
  refine ⟨by simp only [_root_.map_zero, h.map_zero], fun x y => ?_⟩
  simp only [h.mul, hP, _root_.map_add]

section Step

variable {L L' : Type*} [AddCommGroup L] [AddCommGroup L']

/-- One step of the pentagon for scaled mutations.  The family `E'`, on the lattice `L'`, is
obtained from the family `E`, on the lattice `L`, by the mutation in the direction `a` along the
lattice map `M`: `E' x = F_(α (M x)) (E a) * E (M x)`, where `F` is the dilogarithm ratio for the
parameter `q` and `α` is the shift of the direction, `ω x a = c * α x`.  The map `M` carries the
form `ω'` to `ω`.  Each lattice has two distinguished vectors: `a`, `b` in `L` and `a'`, `b'` in
`L'`, where `a'` is the direction of the next step.  The map `M` sends `b'` to `-a`, and `a'` to
`b + a` or to `b` according as `α b` is `-1` or not. -/
structure IsScaledPentagonStep (t q : Kˣ) (c : ℤ) (ω : L →+ L →+ ℤ) (ω' : L' →+ L' →+ ℤ)
    (E : L → D) (E' : L' → D) (M : L' →+ L) (a b : L) (a' b' : L') (α : L →+ ℤ) : Prop where
  /-- The lattice map carries the form of the second lattice to the form of the first. -/
  isometry : ∀ x y, ω (M x) (M y) = ω' x y
  /-- The form against the direction is `c` times the shift. -/
  form_eq : ∀ x, ω x a = c * α x
  /-- The second distinguished vector of the new lattice goes to the opposite of the
  direction. -/
  map_snd : M b' = -a
  /-- The first distinguished vector of the new lattice goes to the second one of the old
  lattice, plus the direction when the shift of that vector is `-1`. -/
  map_fst : M a' = b + if α b = -1 then a else 0
  /-- The new family is the mutation of the old one. -/
  apply_eq : ∀ x, E' x = dilogRatio q (E a) (α (M x)) * E (M x)

namespace IsScaledPentagonStep

variable {t q : Kˣ} {c : ℤ} {ω : L →+ L →+ ℤ} {ω' : L' →+ L' →+ ℤ} {E : L → D} {E' : L' → D}
  {M : L' →+ L} {a b : L} {a' b' : L'} {α : L →+ ℤ}

/-- The shift of the direction vanishes on the direction. -/
theorem shift_self (h : IsScaledPentagonStep t q c ω ω' E E' M a b a' b' α) (hc : c ≠ 0)
    (hω : ∀ x, ω x x = 0) : α a = 0 := by
  have h1 := h.form_eq a
  rw [hω] at h1
  exact (mul_eq_zero.mp h1.symm).resolve_left hc

/-- The form of the new lattice is alternating when the form of the old one is. -/
theorem form_self (h : IsScaledPentagonStep t q c ω ω' E E' M a b a' b' α)
    (hω : ∀ x, ω x x = 0) (x : L') : ω' x x = 0 := by
  rw [← h.isometry, hω]

/-- The form of the new lattice against its second distinguished vector. -/
theorem form_snd (h : IsScaledPentagonStep t q c ω ω' E E' M a b a' b' α) (x : L') :
    ω' x b' = -(c * α (M x)) := by
  rw [← h.isometry, h.map_snd, map_neg, h.form_eq]

/-- The form of the new lattice against its first distinguished vector. -/
theorem form_fst (h : IsScaledPentagonStep t q c ω ω' E E' M a b a' b' α) (x : L') :
    ω' x a' = ω (M x) b + if α b = -1 then c * α (M x) else 0 := by
  rw [← h.isometry, h.map_fst, map_add]
  split_ifs
  · rw [h.form_eq]
  · rw [map_zero]

/-- The form of the new lattice on its two distinguished vectors. -/
theorem form_snd_fst (h : IsScaledPentagonStep t q c ω ω' E E' M a b a' b' α)
    (hω : ∀ x, ω x x = 0) : ω' b' a' = c * α b := by
  rw [← h.isometry, h.map_snd, h.map_fst, map_add, map_neg, AddMonoidHom.neg_apply,
    form_antisymm hω a b, neg_neg, h.form_eq]
  split_ifs
  · rw [AddMonoidHom.neg_apply, hω, neg_zero, add_zero]
  · rw [map_zero, add_zero]

/-- The shift of the next direction takes, on the second distinguished vector of the new
lattice, the value of the shift of the direction on the second distinguished vector of the old
lattice. -/
theorem shift_snd_eq (h : IsScaledPentagonStep t q c ω ω' E E' M a b a' b' α) (hc : c ≠ 0)
    (hω : ∀ x, ω x x = 0) {α' : L' →+ ℤ} (hα' : ∀ x, ω' x a' = c * α' x) : α' b' = α b := by
  have h1 := h.form_snd_fst hω
  rw [hα'] at h1
  exact mul_left_cancel₀ hc h1

/-- The new family at the second distinguished vector is the inverse of the old family at the
direction. -/
theorem apply_snd (h : IsScaledPentagonStep t q c ω ω' E E' M a b a' b' α) (hc : c ≠ 0)
    (hω : ∀ x, ω x x = 0) (hE : IsTwisted t ω E) : E' b' = (E a)⁻¹ := by
  rw [h.apply_eq, h.map_snd, map_neg, h.shift_self hc hω, neg_zero, dilogRatio_zero, one_mul,
    hE.map_neg hω]

/-- The new family at the first distinguished vector, when the shift of the second vector of the
old lattice is `1`. -/
theorem apply_fst_of_one (h : IsScaledPentagonStep t q c ω ω' E E' M a b a' b' α)
    (hb : α b = 1) : E' a' = (1 + (q : K) • E a) * E b := by
  have hne : ¬ α b = -1 := by
    rw [hb]
    norm_num
  rw [h.apply_eq, h.map_fst, if_neg hne, add_zero, hb, dilogRatio_one]

/-- The new family at the first distinguished vector, when the shift of the second vector of the
old lattice is `-1`. -/
theorem apply_fst_of_neg_one (h : IsScaledPentagonStep t q c ω ω' E E' M a b a' b' α)
    (hc : c ≠ 0) (hq : q = t ^ c) (hω : ∀ x, ω x x = 0) (hE : IsTwisted t ω E)
    (hb : α b = -1) :
    E' a' = (1 + ((q⁻¹ : Kˣ) : K) • E a)⁻¹ * ((q : K) • (E b * E a)) := by
  have h1 : α (b + a) = -1 := by
    rw [map_add, hb, h.shift_self hc hω, add_zero]
  have h2 : t ^ (-ω b a) = q := by
    rw [h.form_eq, hb, hq]
    congr 1
    ring
  rw [h.apply_eq, h.map_fst, if_pos hb, h1, dilogRatio_neg_one, hE.map_add b a, h2]

/-- The commutation relation of the old family at its two distinguished vectors. -/
theorem mul_comm_of_shift (h : IsScaledPentagonStep t q c ω ω' E E' M a b a' b' α)
    (hq : q = t ^ c) (hω : ∀ x, ω x x = 0) (hE : IsTwisted t ω E) :
    E a * E b = ((q ^ (-(2 * α b)) : Kˣ) : K) • (E b * E a) := by
  have h1 : t ^ (ω a b - ω b a) = q ^ (-(2 * α b)) := by
    rw [form_antisymm hω a b, h.form_eq, hq, ← zpow_mul]
    congr 1
    ring
  rw [hE.mul_comm' a b, h1]

/-- A vector of the new lattice on which the form vanishes against the two distinguished vectors
is carried by the lattice map to such a vector of the old lattice, and the mutation acts on it
by its monomial part. -/
theorem apply_of_form_eq_zero (h : IsScaledPentagonStep t q c ω ω' E E' M a b a' b' α)
    (hc : c ≠ 0) {z : L'} (hz₁ : ω' z a' = 0) (hz₂ : ω' z b' = 0) :
    ω (M z) a = 0 ∧ ω (M z) b = 0 ∧ E' z = E (M z) := by
  have h1 : α (M z) = 0 := by
    have h2 := h.form_snd z
    rw [hz₂, zero_eq_neg] at h2
    exact (mul_eq_zero.mp h2).resolve_left hc
  have h3 : ω (M z) a = 0 := by rw [h.form_eq, h1, mul_zero]
  refine ⟨h3, ?_, ?_⟩
  · have h4 := h.form_fst z
    rw [hz₁, h1, mul_zero, ite_self, add_zero] at h4
    exact h4.symm
  · rw [h.apply_eq, h1, dilogRatio_zero, one_mul]

end IsScaledPentagonStep

end Step

section Pentagon

variable {L₀ L₁ L₂ L₃ L₄ L₅ : Type v} [AddCommGroup L₀] [AddCommGroup L₁] [AddCommGroup L₂]
  [AddCommGroup L₃] [AddCommGroup L₄] [AddCommGroup L₅]

/-- **The pentagon relation for scaled quantum mutations.**  Six families `E₀, …, E₅` on six
lattices, twisted for the parameter `t` by forms `ω₀, …, ω₅`, are related by five scaled
mutations (`Skein.IsScaledPentagonStep`), whose dilogarithm ratios have the parameter
`q = t ^ c` with `c ≠ 0`.  Every lattice has two distinguished vectors `a`, `b`, the first being
the direction of the mutation that starts there, and the shift of the first mutation takes the
value `1` or `-1` on `b₀`.  Then the composite of the five mutations is the exchange of the two
distinguished vectors: for every additive map `P` from the last lattice to the first that
carries `ω₅` to `ω₀`, sends `a₅` to `a₀` and `b₅` to `b₀`, and agrees with the composite of the
five lattice maps on the vectors on which `ω₅` vanishes against `a₅` and `b₅`, one has
`E₅ x = E₀ (P x)`. -/
theorem scaled_pentagon {t q : Kˣ} {c : ℤ} (hc : c ≠ 0) (hq : q = t ^ c)
    {ω₀ : L₀ →+ L₀ →+ ℤ} {ω₁ : L₁ →+ L₁ →+ ℤ} {ω₂ : L₂ →+ L₂ →+ ℤ} {ω₃ : L₃ →+ L₃ →+ ℤ}
    {ω₄ : L₄ →+ L₄ →+ ℤ} {ω₅ : L₅ →+ L₅ →+ ℤ}
    {E₀ : L₀ → D} {E₁ : L₁ → D} {E₂ : L₂ → D} {E₃ : L₃ → D} {E₄ : L₄ → D} {E₅ : L₅ → D}
    {M₀ : L₁ →+ L₀} {M₁ : L₂ →+ L₁} {M₂ : L₃ →+ L₂} {M₃ : L₄ →+ L₃} {M₄ : L₅ →+ L₄}
    {a₀ b₀ : L₀} {a₁ b₁ : L₁} {a₂ b₂ : L₂} {a₃ b₃ : L₃} {a₄ b₄ : L₄} {a₅ b₅ : L₅}
    {α₀ : L₀ →+ ℤ} {α₁ : L₁ →+ ℤ} {α₂ : L₂ →+ ℤ} {α₃ : L₃ →+ ℤ} {α₄ : L₄ →+ ℤ}
    (hω₀ : ∀ x, ω₀ x x = 0)
    (hE₀ : IsTwisted t ω₀ E₀) (hE₁ : IsTwisted t ω₁ E₁) (hE₂ : IsTwisted t ω₂ E₂)
    (hE₃ : IsTwisted t ω₃ E₃) (hE₄ : IsTwisted t ω₄ E₄) (hE₅ : IsTwisted t ω₅ E₅)
    (h₀ : IsScaledPentagonStep t q c ω₀ ω₁ E₀ E₁ M₀ a₀ b₀ a₁ b₁ α₀)
    (h₁ : IsScaledPentagonStep t q c ω₁ ω₂ E₁ E₂ M₁ a₁ b₁ a₂ b₂ α₁)
    (h₂ : IsScaledPentagonStep t q c ω₂ ω₃ E₂ E₃ M₂ a₂ b₂ a₃ b₃ α₂)
    (h₃ : IsScaledPentagonStep t q c ω₃ ω₄ E₃ E₄ M₃ a₃ b₃ a₄ b₄ α₃)
    (h₄ : IsScaledPentagonStep t q c ω₄ ω₅ E₄ E₅ M₄ a₄ b₄ a₅ b₅ α₄)
    (hab : α₀ b₀ = 1 ∨ α₀ b₀ = -1)
    (P : L₅ →+ L₀) (hPa : P a₅ = a₀) (hPb : P b₅ = b₀)
    (hPiso : ∀ x y, ω₀ (P x) (P y) = ω₅ x y)
    (hPM : ∀ y, ω₅ y a₅ = 0 → ω₅ y b₅ = 0 → M₀ (M₁ (M₂ (M₃ (M₄ y)))) = P y) (x : L₅) :
    E₅ x = E₀ (P x) := by
  have hω₁ := h₀.form_self hω₀
  have hω₂ := h₁.form_self hω₁
  have hω₃ := h₂.form_self hω₂
  have hω₄ := h₃.form_self hω₃
  have hω₅ := h₄.form_self hω₄
  -- the shift of the second distinguished vector is the same at all levels
  have hε₁ : α₁ b₁ = α₀ b₀ := h₀.shift_snd_eq hc hω₀ h₁.form_eq
  have hε₂ : α₂ b₂ = α₀ b₀ := (h₁.shift_snd_eq hc hω₁ h₂.form_eq).trans hε₁
  have hε₃ : α₃ b₃ = α₀ b₀ := (h₂.shift_snd_eq hc hω₂ h₃.form_eq).trans hε₂
  have hε₄ : α₄ b₄ = α₀ b₀ := (h₃.shift_snd_eq hc hω₃ h₄.form_eq).trans hε₃
  -- the rank two part: the recursion of period five
  have hrank2 : E₅ a₅ = E₀ a₀ ∧ E₅ b₅ = E₀ b₀ := by
    rcases hab with h1 | h1
    · have hcomm : E₀ b₀ * E₀ a₀ = ((q : K) * q) • (E₀ a₀ * E₀ b₀) := by
        have h2 := h₀.mul_comm_of_shift hq hω₀ hE₀
        rw [h1] at h2
        have h3 : ((q ^ (-(2 * (1 : ℤ))) : Kˣ) : K) * ((q : K) * q) = 1 := by
          rw [← Units.val_mul, ← Units.val_mul, ← zpow_two, ← zpow_add]
          norm_num
        rw [h2, smul_smul, mul_comm, h3, one_smul]
      refine pentagon_period (q := (q : K))
        (fun k => match k with
          | 0 => E₀ a₀ | 1 => E₁ a₁ | 2 => E₂ a₂ | 3 => E₃ a₃ | 4 => E₄ a₄ | _ => E₅ a₅)
        (fun k => match k with
          | 0 => E₀ b₀ | 1 => E₁ b₁ | 2 => E₂ b₂ | 3 => E₃ b₃ | 4 => E₄ b₄ | _ => E₅ b₅)
        ?_ hcomm ?_ ?_
      · intro k hk
        interval_cases k
        · exact hE₀.ne_zero _
        · exact hE₁.ne_zero _
        · exact hE₂.ne_zero _
        · exact hE₃.ne_zero _
        · exact hE₄.ne_zero _
      · intro k hk
        interval_cases k
        · exact h₀.apply_fst_of_one h1
        · exact h₁.apply_fst_of_one (hε₁.trans h1)
        · exact h₂.apply_fst_of_one (hε₂.trans h1)
        · exact h₃.apply_fst_of_one (hε₃.trans h1)
        · exact h₄.apply_fst_of_one (hε₄.trans h1)
      · intro k hk
        interval_cases k
        · exact h₀.apply_snd hc hω₀ hE₀
        · exact h₁.apply_snd hc hω₁ hE₁
        · exact h₂.apply_snd hc hω₂ hE₂
        · exact h₃.apply_snd hc hω₃ hE₃
        · exact h₄.apply_snd hc hω₄ hE₄
    · have hq2 : ((q ^ (-(2 * (-1 : ℤ))) : Kˣ) : K) = (q : K) * q := by
        rw [← Units.val_mul, ← zpow_two]
        norm_num
      refine pentagon_period' q
        (fun k => match k with
          | 0 => E₀ a₀ | 1 => E₁ a₁ | 2 => E₂ a₂ | 3 => E₃ a₃ | 4 => E₄ a₄ | _ => E₅ a₅)
        (fun k => match k with
          | 0 => E₀ b₀ | 1 => E₁ b₁ | 2 => E₂ b₂ | 3 => E₃ b₃ | 4 => E₄ b₄ | _ => E₅ b₅)
        ?_ ?_ ?_ ?_
      · intro k hk
        interval_cases k
        · exact hE₀.ne_zero _
        · exact hE₁.ne_zero _
        · exact hE₂.ne_zero _
        · exact hE₃.ne_zero _
        · exact hE₄.ne_zero _
        · exact hE₅.ne_zero _
      · intro k hk
        interval_cases k
        · have h2 := h₀.mul_comm_of_shift hq hω₀ hE₀
          rw [h1, hq2] at h2
          exact h2
        · have h2 := h₁.mul_comm_of_shift hq hω₁ hE₁
          rw [hε₁, h1, hq2] at h2
          exact h2
        · have h2 := h₂.mul_comm_of_shift hq hω₂ hE₂
          rw [hε₂, h1, hq2] at h2
          exact h2
        · have h2 := h₃.mul_comm_of_shift hq hω₃ hE₃
          rw [hε₃, h1, hq2] at h2
          exact h2
        · have h2 := h₄.mul_comm_of_shift hq hω₄ hE₄
          rw [hε₄, h1, hq2] at h2
          exact h2
      · intro k hk
        interval_cases k
        · exact h₀.apply_fst_of_neg_one hc hq hω₀ hE₀ h1
        · exact h₁.apply_fst_of_neg_one hc hq hω₁ hE₁ (hε₁.trans h1)
        · exact h₂.apply_fst_of_neg_one hc hq hω₂ hE₂ (hε₂.trans h1)
        · exact h₃.apply_fst_of_neg_one hc hq hω₃ hE₃ (hε₃.trans h1)
        · exact h₄.apply_fst_of_neg_one hc hq hω₄ hE₄ (hε₄.trans h1)
      · intro k hk
        interval_cases k
        · exact h₀.apply_snd hc hω₀ hE₀
        · exact h₁.apply_snd hc hω₁ hE₁
        · exact h₂.apply_snd hc hω₂ hE₂
        · exact h₃.apply_snd hc hω₃ hE₃
        · exact h₄.apply_snd hc hω₄ hE₄
  -- vectors orthogonal to both distinguished vectors are carried along by the lattice maps
  have hperp : ∀ y, ω₅ y a₅ = 0 → ω₅ y b₅ = 0 → E₅ y = E₀ (P y) := by
    intro y hy₁ hy₂
    obtain ⟨h4a, h4b, e4⟩ := h₄.apply_of_form_eq_zero hc hy₁ hy₂
    obtain ⟨h3a, h3b, e3⟩ := h₃.apply_of_form_eq_zero hc h4a h4b
    obtain ⟨h2a, h2b, e2⟩ := h₂.apply_of_form_eq_zero hc h3a h3b
    obtain ⟨h1a, h1b, e1⟩ := h₁.apply_of_form_eq_zero hc h2a h2b
    obtain ⟨-, -, e0⟩ := h₀.apply_of_form_eq_zero hc h1a h1b
    rw [e4, e3, e2, e1, e0, hPM y hy₁ hy₂]
  -- the form of the last lattice against its two distinguished vectors
  have hε1 : α₀ b₀ * α₀ b₀ = 1 := by
    rcases hab with h | h <;> rw [h] <;> norm_num
  have h5ba : ω₅ b₅ a₅ = c * α₀ b₀ := by rw [h₄.form_snd_fst hω₄, hε₄]
  have h5ab : ω₅ a₅ b₅ = -(c * α₀ b₀) := by rw [form_antisymm hω₅, h5ba]
  have h5b : ∀ y, ω₅ y b₅ = -(c * α₄ (M₄ y)) := h₄.form_snd
  have h5a : ∀ y, ω₅ y a₅ =
      c * (-α₃ (M₃ (M₄ y)) + if α₄ b₄ = -1 then α₄ (M₄ y) else 0) := by
    intro y
    rw [h₄.form_fst, h₃.form_snd]
    split_ifs <;> ring
  -- decomposition of `x` along the distinguished vectors and their orthogonal
  set m : ℤ := α₀ b₀ * α₄ (M₄ x) with hm
  set n : ℤ := α₀ b₀ * (-α₃ (M₃ (M₄ x)) + if α₄ b₄ = -1 then α₄ (M₄ x) else 0) with hn
  have hx1 : ω₅ (x - m • a₅ - n • b₅) a₅ = 0 := by
    simp only [map_sub, map_zsmul, AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, hω₅, h5ba,
      h5a, smul_eq_mul, hn]
    linear_combination (c * (-α₃ (M₃ (M₄ x)) + if α₄ b₄ = -1 then α₄ (M₄ x) else 0)) * (-hε1)
  have hx2 : ω₅ (x - m • a₅ - n • b₅) b₅ = 0 := by
    simp only [map_sub, map_zsmul, AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, hω₅, h5ab,
      h5b, smul_eq_mul, hm]
    linear_combination (c * α₄ (M₄ x)) * hε1
  have hxdec : x = m • a₅ + n • b₅ + (x - m • a₅ - n • b₅) := by abel
  have hT0 : IsTwisted t ω₅ (fun y => E₀ (P y)) := hE₀.comp_lattice P hPiso
  have hagree_a : E₅ a₅ = E₀ (P a₅) := by rw [hPa]; exact hrank2.1
  have hagree_b : E₅ b₅ = E₀ (P b₅) := by rw [hPb]; exact hrank2.2
  have hfin := hE₅.eq_add hT0 (hE₅.eq_add hT0 (hE₅.eq_zsmul hT0 hω₅ hagree_a m)
    (hE₅.eq_zsmul hT0 hω₅ hagree_b n)) (hperp _ hx1 hx2)
  rw [← hxdec] at hfin
  exact hfin

end Pentagon

end Skein
