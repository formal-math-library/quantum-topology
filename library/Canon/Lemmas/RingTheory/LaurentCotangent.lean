/-
The cotangent space of a mixed Laurent polynomial ring at the identity.
-/
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Tactic.Abel
import Canon.RingTheory.Poisson.DeformationQuantization

/-!
# The cotangent space of `K[y][c, c⁻¹][x]` at the identity

For finite types `α`, `β` and a type `I` the algebra `AddMonoidAlgebra K ((α → ℕ) × (I →₀ ℤ) ×
(β → ℕ))` has the point `y = 0`, `c = 1`, `x = 0`.

## Main definitions

* `LaurentCotangent.aug`: evaluation at that point.
* `LaurentCotangent.lin`: the class of a function in the cotangent space at that point, in the
  coordinates `y_a`, `c_i - 1`, `x_b`.
* `LaurentCotangent.lift`: a linear section of `lin`.

## Main results

* `LaurentCotangent.mem_of_coordinates`: the coordinates `y_a`, `c_i^{±1}`, `x_b` generate.
* `LaurentCotangent.eq_comp_lin`: a derivation at the point factors through `lin`.
* `LaurentCotangent.lin_bracket`: a bracket that vanishes at the point induces one on the
  cotangent space.
-/

noncomputable section

open AddMonoidAlgebra

namespace LaurentCotangent

variable (K : Type*) [Field K] (α I β : Type*) [DecidableEq α] [Fintype α] [DecidableEq β]
  [Fintype β]

/-- Evaluation at `y = 0`, `c = 1`, `x = 0`. -/
def aug : AddMonoidAlgebra K ((α → ℕ) × (I →₀ ℤ) × (β → ℕ)) →ₐ[K] K :=
  AddMonoidAlgebra.lift K K _
    { toFun := fun s => if s.toAdd.1 = 0 ∧ s.toAdd.2.2 = 0 then 1 else 0
      map_one' := by simp
      map_mul' := fun s t => by
        by_cases h1 : s.toAdd.1 = 0 ∧ s.toAdd.2.2 = 0
        · rw [if_pos h1, one_mul]
          simp [toAdd_mul, h1.1, h1.2]
        · rw [if_neg h1, zero_mul, if_neg]
          rintro ⟨ha, hb⟩
          rw [toAdd_mul, Prod.fst_add] at ha
          rw [toAdd_mul, Prod.snd_add, Prod.snd_add] at hb
          exact h1 ⟨(add_eq_zero.1 ha).1, (add_eq_zero.1 hb).1⟩ }

omit [DecidableEq α] [DecidableEq β] in
/-- The monomial `y^a c^μ x^b` has value `1` at the point if `a = b = 0` and `0` otherwise. -/
theorem aug_single
    (s : (α → ℕ) × (I →₀ ℤ) × (β → ℕ)) (x : K) :
    aug K α I β (single s x) = if s.1 = 0 ∧ s.2.2 = 0 then x else 0 := by
  rw [aug, AddMonoidAlgebra.lift_single, smul_eq_mul]
  split_ifs with h <;> simp [h]

/-- The linear part at the point of a monomial. -/
def linCoordinates (s : (α → ℕ) × (I →₀ ℤ) × (β → ℕ)) : (α → K) × (I → K) × (β → K) :=
  (fun a => if s.1 = Pi.single a 1 ∧ s.2.2 = 0 then 1 else 0,
    fun i => if s.1 = 0 ∧ s.2.2 = 0 then (s.2.1 i : K) else 0,
    fun b => if s.1 = 0 ∧ s.2.2 = Pi.single b 1 then 1 else 0)

/-- The class of a function in the cotangent space at the point. -/
def lin : AddMonoidAlgebra K ((α → ℕ) × (I →₀ ℤ) × (β → ℕ)) →ₗ[K] (α → K) × (I → K) × (β → K) :=
  Finsupp.linearCombination K (linCoordinates K α I β) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

/-- The class of a monomial. -/
theorem lin_single (s : (α → ℕ) × (I →₀ ℤ) × (β → ℕ)) (x : K) :
    lin K α I β (single s x) = x • linCoordinates K α I β s := by
  simp [lin]

variable {K α I β}

omit [Fintype α] in
/-- A unit vector determines its index. -/
theorem single_one_eq_single_one_iff {a b : α} :
    (Pi.single a 1 : α → ℕ) = Pi.single b 1 ↔ a = b := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  by_contra hne
  have := congrFun h a
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at this
  exact one_ne_zero this

/-- An indicator of a sum of two nonnegative integer vectors being a unit vector. -/
theorem indicator_add_eq_single {γ δ : Type*} [DecidableEq γ] [Fintype γ] [Fintype δ]
    (a a' : γ → ℕ) (b b' : δ → ℕ) (r : γ) :
    ((if a + a' = Pi.single r 1 ∧ b + b' = 0 then 1 else 0 : K)) =
      (if a = 0 ∧ b = 0 then 1 else 0) * (if a' = Pi.single r 1 ∧ b' = 0 then 1 else 0) +
        (if a = Pi.single r 1 ∧ b = 0 then 1 else 0) * (if a' = 0 ∧ b' = 0 then 1 else 0) := by
  classical
  have hne : (Pi.single r 1 : γ → ℕ) ≠ 0 := by simp
  by_cases hb : b = 0 ∧ b' = 0
  · obtain ⟨rfl, rfl⟩ := hb
    by_cases ha : a = 0
    · subst ha
      simp [hne.symm]
    · by_cases ha' : a' = 0
      · subst ha'
        simp [ha]
      · have : a + a' ≠ Pi.single r 1 := fun h => by
          obtain ⟨p, hp⟩ := Function.ne_iff.1 ha
          obtain ⟨p', hp'⟩ := Function.ne_iff.1 ha'
          have e : ∀ t, a t + a' t = (Pi.single r 1 : γ → ℕ) t := fun t => congrFun h t
          have hsup : ∀ t, a t + a' t ≠ 0 → t = r := fun t ht => by
            by_contra htr
            exact ht (by rw [e, Pi.single_eq_of_ne htr])
          simp only [Pi.zero_apply] at hp hp'
          obtain rfl := hsup p (by omega)
          obtain rfl := hsup p' (by omega)
          have := e p'
          rw [Pi.single_eq_same] at this
          omega
        simp [ha, ha', this]
  · rw [if_neg fun h => hb (add_eq_zero.1 h.2)]
    rcases not_and_or.1 hb with h | h <;> simp [h]

/-- **`lin` is a derivation at the point.** -/
theorem lin_mul (f g : AddMonoidAlgebra K ((α → ℕ) × (I →₀ ℤ) × (β → ℕ))) :
    lin K α I β (f * g) = aug K α I β f • lin K α I β g + aug K α I β g • lin K α I β f := by
  classical
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f f' hf hf' =>
    rw [add_mul, map_add, hf, hf', map_add, map_add, add_smul, smul_add]
    abel
  | single s x =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add g g' hg hg' =>
      rw [mul_add, map_add, hg, hg', map_add, map_add, add_smul, smul_add]
      abel
    | single t y =>
      rw [AddMonoidAlgebra.single_mul_single, lin_single, lin_single, lin_single, aug_single,
        aug_single]
      obtain ⟨a, μ, b⟩ := s
      obtain ⟨a', μ', b'⟩ := t
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, linCoordinates,
          Prod.mk_add_mk] <;> funext r <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      · rw [indicator_add_eq_single]
        split_ifs <;> ring
      · by_cases h : a = 0 ∧ b = 0 ∧ a' = 0 ∧ b' = 0
        · obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          simp
          ring
        · rw [if_neg fun h' => h ⟨(add_eq_zero.1 h'.1).1, (add_eq_zero.1 h'.2).1,
            (add_eq_zero.1 h'.1).2, (add_eq_zero.1 h'.2).2⟩]
          split_ifs with h1 h2 <;> simp
          exact absurd ⟨h1.1, h1.2, h2.1, h2.2⟩ h
      · have := indicator_add_eq_single (K := K) b b' a a' r
        simp only [and_comm (a := a + a' = 0), and_comm (a := a = 0), and_comm (a := a' = 0)]
        rw [this]
        split_ifs <;> ring

theorem lin_one : lin K α I β 1 = 0 := by
  have h := lin_mul (K := K) (α := α) (I := I) (β := β) 1 1
  rw [mul_one, map_one (aug K α I β), one_smul] at h
  exact left_eq_add.1 h

variable [DecidableEq I] [Fintype I]

omit [DecidableEq I] [Fintype I] in
/-- A subalgebra that contains the coordinates `y_a`, `c_i`, `c_i⁻¹`, `x_b` is everything. -/
theorem mem_of_coordinates
    (A : Subalgebra K (AddMonoidAlgebra K ((α → ℕ) × (I →₀ ℤ) × (β → ℕ))))
    (gy : ∀ a, single (Pi.single a 1, 0, 0) 1 ∈ A)
    (gc : ∀ i, single (0, Finsupp.single i 1, 0) 1 ∈ A)
    (gc' : ∀ i, single (0, Finsupp.single i (-1), 0) 1 ∈ A)
    (gx : ∀ b, single (0, 0, Pi.single b 1) 1 ∈ A)
    (f : AddMonoidAlgebra K ((α → ℕ) × (I →₀ ℤ) × (β → ℕ))) : f ∈ A := by
  let M : AddSubmonoid ((α → ℕ) × (I →₀ ℤ) × (β → ℕ)) :=
    { carrier := {s | single s (1 : K) ∈ A}
      zero_mem' := by
        show single 0 (1 : K) ∈ A
        rw [← AddMonoidAlgebra.one_def]
        exact one_mem A
      add_mem' := fun {s t} hs ht => by
        have := mul_mem (show single s (1 : K) ∈ A from hs) (show single t (1 : K) ∈ A from ht)
        rwa [AddMonoidAlgebra.single_mul_single, one_mul] at this }
  have hy : ∀ a : α → ℕ, (a, (0 : I →₀ ℤ), (0 : β → ℕ)) ∈ M := fun a => by
    have : ∀ r n, (Pi.single r n, (0 : I →₀ ℤ), (0 : β → ℕ)) ∈ M := fun r n => by
      induction n with
      | zero => rw [Pi.single_zero]; exact M.zero_mem
      | succ n ih =>
        have h1 : (Pi.single r 1, (0 : I →₀ ℤ), (0 : β → ℕ)) ∈ M :=
          gy r
        simpa [Pi.single_add] using M.add_mem ih h1
    have e : (a, (0 : I →₀ ℤ), (0 : β → ℕ)) =
        ∑ r, (Pi.single r (a r), (0 : I →₀ ℤ), (0 : β → ℕ)) := by
      simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Finset.univ_sum_single]
    rw [e]
    exact sum_mem fun r _ => this r _
  have hx : ∀ b : β → ℕ, ((0 : α → ℕ), (0 : I →₀ ℤ), b) ∈ M := fun b => by
    have : ∀ r n, ((0 : α → ℕ), (0 : I →₀ ℤ), Pi.single r n) ∈ M := fun r n => by
      induction n with
      | zero => rw [Pi.single_zero]; exact M.zero_mem
      | succ n ih =>
        have h1 : ((0 : α → ℕ), (0 : I →₀ ℤ), Pi.single r 1) ∈ M :=
          gx r
        simpa [Pi.single_add] using M.add_mem ih h1
    have e : ((0 : α → ℕ), (0 : I →₀ ℤ), b) =
        ∑ r, ((0 : α → ℕ), (0 : I →₀ ℤ), Pi.single r (b r)) := by
      simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Finset.univ_sum_single]
    rw [e]
    exact sum_mem fun r _ => this r _
  have hc : ∀ μ : I →₀ ℤ, ((0 : α → ℕ), μ, (0 : β → ℕ)) ∈ M := fun μ => by
    induction μ using Finsupp.induction_linear with
    | zero => exact M.zero_mem
    | add μ ν hμ hν => simpa using M.add_mem hμ hν
    | single i n =>
      induction n using Int.induction_on with
      | zero => rw [Finsupp.single_zero]; exact M.zero_mem
      | succ n ih =>
        have h1 : ((0 : α → ℕ), Finsupp.single i (1 : ℤ), (0 : β → ℕ)) ∈ M :=
          gc i
        simpa [Finsupp.single_add] using M.add_mem ih h1
      | pred n ih =>
        have h1 : ((0 : α → ℕ), Finsupp.single i (-1 : ℤ), (0 : β → ℕ)) ∈ M :=
          gc' i
        simpa [sub_eq_add_neg, Finsupp.single_add] using M.add_mem ih h1
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => exact zero_mem A
  | add f g hf hg => exact add_mem hf hg
  | single s x =>
    obtain ⟨a, μ, b⟩ := s
    have e : (a, (0 : I →₀ ℤ), (0 : β → ℕ)) + (0, μ, 0) + (0, 0, b) = (a, μ, b) := by simp
    have h : single (a, μ, b) (1 : K) ∈ A := e ▸ M.add_mem (M.add_mem (hy a) (hc μ)) (hx b)
    rw [← mul_one x, ← smul_eq_mul, ← AddMonoidAlgebra.smul_single]
    exact A.smul_mem h x

variable (K α I β) in
/-- A linear section of `lin`: the coordinates themselves, and `c_i - 1` for the torus. -/
def lift : (α → K) × (I → K) × (β → K) →ₗ[K]
    AddMonoidAlgebra K ((α → ℕ) × (I →₀ ℤ) × (β → ℕ)) :=
  LinearMap.coprod (Fintype.linearCombination K fun a => single (Pi.single a 1, 0, 0) 1)
    (LinearMap.coprod (Fintype.linearCombination K fun i => single (0, Finsupp.single i 1, 0) 1 - 1)
      (Fintype.linearCombination K fun b => single (0, 0, Pi.single b 1) 1))

/-- `lift` is a section of `lin`. -/
theorem lin_lift (v : (α → K) × (I → K) × (β → K)) : lin K α I β (lift K α I β v) = v := by
  classical
  obtain ⟨u, c, x⟩ := v
  simp only [lift, LinearMap.coprod_apply, Fintype.linearCombination_apply, map_add, map_sum,
    map_smul, map_sub, lin_single, lin_one, sub_zero, one_smul, linCoordinates]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext r <;>
    simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, eq_comm (a := (0 : α → ℕ)),
      eq_comm (a := (0 : β → ℕ)), Finsupp.single_apply, single_one_eq_single_one_iff]

/-- **A derivation at the point factors through the cotangent space.** -/
theorem eq_comp_lin {W : Type*} [AddCommGroup W] [Module K W]
    (D : AddMonoidAlgebra K ((α → ℕ) × (I →₀ ℤ) × (β → ℕ)) →ₗ[K] W)
    (hD : ∀ f g, D (f * g) = aug K α I β f • D g + aug K α I β g • D f) :
    D = D ∘ₗ lift K α I β ∘ₗ lin K α I β := by
  classical
  have h1 : D 1 = 0 := by
    have h := hD 1 1
    rw [mul_one, map_one (aug K α I β), one_smul] at h
    exact left_eq_add.1 h
  let E := D ∘ₗ lift K α I β ∘ₗ lin K α I β
  have hE : ∀ f g, E (f * g) = aug K α I β f • E g + aug K α I β g • E f := fun f g => by
    simp only [E, LinearMap.comp_apply, lin_mul, map_add, map_smul]
  have hE1 : E 1 = 0 := by simp [E, lin_one]
  let A : Subalgebra K (AddMonoidAlgebra K ((α → ℕ) × (I →₀ ℤ) × (β → ℕ))) :=
    { carrier := {f | D f = E f}
      mul_mem' := fun {f g} (hf : D f = E f) (hg : D g = E g) => by
        show D (f * g) = E (f * g)
        rw [hD, hE, hf, hg]
      add_mem' := fun {f g} (hf : D f = E f) (hg : D g = E g) => by
        show D (f + g) = E (f + g)
        rw [map_add, map_add, hf, hg]
      algebraMap_mem' := fun r => by
        show D _ = E _
        rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, h1, hE1] }
  have key : ∀ i, D (single (0, Finsupp.single i 1, 0) 1) =
      E (single (0, Finsupp.single i 1, 0) 1) := fun i => by
    simp [E, lin_single, linCoordinates, lift, Fintype.linearCombination_apply,
      Finsupp.single_apply, map_sub, h1, ite_smul, eq_comm (a := (0 : α → ℕ)),
      eq_comm (a := (0 : β → ℕ)), Pi.single_eq_zero_iff]
  refine LinearMap.ext fun f => mem_of_coordinates A (fun a => ?_) key (fun i => ?_)
    (fun b => ?_) f
  · show D _ = E _
    simp [E, lin_single, linCoordinates, lift, Fintype.linearCombination_apply, single_one_eq_single_one_iff,
      ite_smul, eq_comm (a := (0 : β → ℕ)), Pi.single_eq_zero_iff]
  · show D _ = E _
    have e : (single ((0 : α → ℕ), Finsupp.single i (1 : ℤ), (0 : β → ℕ)) (1 : K)) *
        single (0, Finsupp.single i (-1), 0) 1 = 1 := by
      rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def, mul_one]
      simp
      rfl
    have d := hD (single (0, Finsupp.single i 1, 0) 1) (single (0, Finsupp.single i (-1), 0) 1)
    have e' := hE (single (0, Finsupp.single i 1, 0) 1) (single (0, Finsupp.single i (-1), 0) 1)
    rw [e, h1, aug_single, aug_single, if_pos ⟨rfl, rfl⟩, one_smul, one_smul,
      key i] at d
    rw [e, hE1, aug_single, aug_single, if_pos ⟨rfl, rfl⟩, one_smul, one_smul]
      at e'
    exact add_right_cancel (d.symm.trans e')
  · show D _ = E _
    simp [E, lin_single, linCoordinates, lift, Fintype.linearCombination_apply, single_one_eq_single_one_iff,
      ite_smul, eq_comm (a := (0 : α → ℕ)), Pi.single_eq_zero_iff]

/-- The values of a derivation at the point only see the class in the cotangent space. -/
theorem apply_eq_apply_lift {W : Type*} [AddCommGroup W] [Module K W]
    (D : AddMonoidAlgebra K ((α → ℕ) × (I →₀ ℤ) × (β → ℕ)) →ₗ[K] W)
    (hD : ∀ f g, D (f * g) = aug K α I β f • D g + aug K α I β g • D f)
    (f : AddMonoidAlgebra K ((α → ℕ) × (I →₀ ℤ) × (β → ℕ))) :
    D f = D (lift K α I β (lin K α I β f)) :=
  LinearMap.congr_fun (eq_comp_lin D hD) f

/-- A derivation at the point that kills the coordinates is zero. -/
theorem eq_zero_of_coordinates {W : Type*} [AddCommGroup W] [Module K W]
    (D : AddMonoidAlgebra K ((α → ℕ) × (I →₀ ℤ) × (β → ℕ)) →ₗ[K] W)
    (hD : ∀ f g, D (f * g) = aug K α I β f • D g + aug K α I β g • D f)
    (hy : ∀ a, D (single (Pi.single a 1, 0, 0) 1) = 0)
    (hc : ∀ i, D (single (0, Finsupp.single i 1, 0) 1) = 0)
    (hx : ∀ b, D (single (0, 0, Pi.single b 1) 1) = 0)
    (f : AddMonoidAlgebra K ((α → ℕ) × (I →₀ ℤ) × (β → ℕ))) : D f = 0 := by
  have h1 : D 1 = 0 := by
    have h := hD 1 1
    rw [mul_one, map_one (aug K α I β), one_smul] at h
    exact left_eq_add.1 h
  rw [apply_eq_apply_lift D hD f]
  simp only [lift, LinearMap.coprod_apply, Fintype.linearCombination_apply, map_add, map_sum,
    map_smul, map_sub, h1, hy, hc, hx, sub_zero, smul_zero, Finset.sum_const_zero, add_zero]

variable (P : PoissonAlgebra K (AddMonoidAlgebra K ((α → ℕ) × (I →₀ ℤ) × (β → ℕ))))

omit [DecidableEq α] [Fintype α] [DecidableEq β] [Fintype β] [DecidableEq I] [Fintype I] in
/-- The bracket in the other slot. -/
theorem bracket_swap (f g : AddMonoidAlgebra K ((α → ℕ) × (I →₀ ℤ) × (β → ℕ))) :
    P.bracket g f = -P.bracket f g := by
  have h := P.bracket_self (f + g)
  simp only [map_add, LinearMap.add_apply, P.bracket_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm] at h; rw [← h]; abel)

/-- **A bracket that vanishes at the point induces one on the cotangent space.** -/
theorem lin_bracket (h : ∀ f g, aug K α I β (P.bracket f g) = 0)
    (f g : AddMonoidAlgebra K ((α → ℕ) × (I →₀ ℤ) × (β → ℕ))) :
    lin K α I β (P.bracket f g) =
      lin K α I β (P.bracket (lift K α I β (lin K α I β f)) (lift K α I β (lin K α I β g))) := by
  have hright : ∀ f g, lin K α I β (P.bracket f g) =
      lin K α I β (P.bracket f (lift K α I β (lin K α I β g))) := fun f g =>
    apply_eq_apply_lift (lin K α I β ∘ₗ P.bracket f) (fun a b => by
      simp only [LinearMap.comp_apply]
      rw [P.leibniz, map_add, lin_mul, lin_mul, h, h, zero_smul, zero_smul, add_zero, zero_add,
        add_comm]) g
  rw [hright, bracket_swap, map_neg, hright, ← map_neg, ← bracket_swap]

end LaurentCotangent

end
