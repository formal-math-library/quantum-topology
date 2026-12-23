/-
The adjoint action of a quantum group on itself: the generators, a stable subspace of dimension
at most four, and an infinite string.
-/
import Canon.Lemmas.Hopf.Adjoint
import Canon.Lemmas.QuantumGroup.AntipodeSquare
import Canon.Lemmas.QuantumGroup.CartanIndependent
import Canon.Lemmas.QuantumGroup.PowerCenter
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# The adjoint action of `U_q(𝔤)` on itself

Writing `x ▷ y` for `Hopf.adjoint k x y = ∑ x₁ * y * S x₂`, `K_i = K (root i)`,
`K_i⁻¹ = K (-root i)` and `q_i = q ^ d_i`:

* `adjointSpan`: in an algebra with elements `e`, `f`, `κ` and a scalar `t`, the span of `κ`,
  `e`, `f κ` and `f e - t⁻¹ e f`; under the relations of `U_q(𝔰𝔩₂)` (`κ e = t e κ`,
  `κ f = t⁻¹ f κ`, `e f - f e = c (κ - κ⁻¹)`) it is stable under
  `y ↦ (e y - y e) κ⁻¹`, under `y ↦ f y - κ⁻¹ y κ f` and under conjugation by an invertible
  element that commutes with `κ` and rescales `e` and `f` by inverse scalars
  (`adjointSpan_E`, `adjointSpan_F`, `adjointSpan_conj`);
* `Uq.adjoint_E`, `Uq.adjoint_F`, `Uq.adjoint_K`: the generators act by
  `E_i ▷ y = (E_i y - y E_i) K_i⁻¹`, `F_i ▷ y = F_i y - K_i⁻¹ y K_i F_i` and
  `K_μ ▷ y = K_μ y K_μ⁻¹`;
* `Uq.adjoint_mem_of_generators`: a subspace stable under the action of the generators is stable
  under the action of every element;
* `Uq.adjoint_mem_adjointSubmodule`: in rank one the span of `K_α`, `E`, `F K_α` and
  `F E - q_i⁻² E F` is stable under the adjoint action;
* `Uq.adjoint_E_pow_mul_K`: `E_i ▷ (E_i ^ n K_ν) = (1 - q ^ ⟨ν, α_i⟩) E_i ^ (n + 1) K_(ν - α_i)`;
* `Uq.linearIndependent_E_pow_mul_K`: if no power of `E_i` vanishes, the elements
  `E_i ^ n K_(ν n)` are linearly independent, whatever the `ν n`.
-/

open scoped TensorProduct

namespace QuantumGroup

section Relations

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A] {e f κ κ' : A} {t c : k}

variable (k) in
/-- The span of `κ`, `e`, `f κ` and `f e - t⁻¹ e f` in an algebra. -/
def adjointSpan (e f κ : A) (t : k) : Submodule k A :=
  Submodule.span k {κ, e, f * κ, f * e - t⁻¹ • (e * f)}

/-- Under the relations `κ κ' = 1`, `κ e = t e κ`, `κ' e = t⁻¹ e κ'` and
`e f - f e = c (κ - κ')`, the span of `κ`, `e`, `f κ` and `z = f e - t⁻¹ e f` is stable under
`y ↦ (e y - y e) κ'`, which sends them to `(1 - t) e`, `0`, `-t z` and `c (t - t⁻¹) e`. -/
theorem adjointSpan_E (ht : t ≠ 0) (hκ : κ * κ' = 1) (hκe : κ * e = t • (e * κ))
    (hκ'e : κ' * e = t⁻¹ • (e * κ')) (hef : e * f - f * e = c • (κ - κ')) {w : A}
    (hw : w ∈ adjointSpan k e f κ t) : (e * w - w * e) * κ' ∈ adjointSpan k e f κ t := by
  have h1 : (e * κ - κ * e) * κ' = (1 - t) • e := by
    simp only [sub_mul, smul_mul_assoc, mul_assoc, hκe, hκ, mul_one]
    module
  have h2 : (e * e - e * e) * κ' = 0 := by rw [sub_self, zero_mul]
  have h3 : (e * (f * κ) - f * κ * e) * κ' = (-t) • (f * e - t⁻¹ • (e * f)) := by
    simp only [sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, mul_assoc, hκe, hκ, mul_one]
    match_scalars <;> field_simp
  have h4 : (e * (f * e - t⁻¹ • (e * f)) - (f * e - t⁻¹ • (e * f)) * e) * κ' =
      (c * (t - t⁻¹)) • e := by
    have h : e * (f * e - t⁻¹ • (e * f)) - (f * e - t⁻¹ • (e * f)) * e =
        (e * f - f * e) * e - t⁻¹ • (e * (e * f - f * e)) := by
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, mul_assoc]
      abel
    rw [h, hef]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, mul_assoc, hκe, hκ'e,
      hκ, mul_one]
    match_scalars <;> field_simp
    all_goals ring
  induction hw using Submodule.span_induction with
  | mem w hw =>
    rcases hw with rfl | rfl | rfl | rfl
    · rw [h1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [h2]
      exact Submodule.zero_mem _
    · rw [h3]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [h4]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  | zero => simp
  | add x y _ _ hx hy =>
    have h : (e * (x + y) - (x + y) * e) * κ' = (e * x - x * e) * κ' + (e * y - y * e) * κ' := by
      noncomm_ring
    rw [h]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_mul_assoc]
    exact Submodule.smul_mem _ _ hx

/-- Under the relations `κ' κ = 1`, `κ' e = t⁻¹ e κ'`, `κ f = t⁻¹ f κ`, `κ' f = t f κ'` and
`e f - f e = c (κ - κ')`, the span of `κ`, `e`, `f κ` and `z = f e - t⁻¹ e f` is stable under
`y ↦ f y - κ' y κ f`, which sends them to `(1 - t⁻¹) f κ`, `z`, `0` and
`-t⁻¹ c (t - t⁻¹) f κ`. -/
theorem adjointSpan_F (ht : t ≠ 0) (hκ' : κ' * κ = 1) (hκ'e : κ' * e = t⁻¹ • (e * κ'))
    (hκf : κ * f = t⁻¹ • (f * κ)) (hκ'f : κ' * f = t • (f * κ'))
    (hef : e * f - f * e = c • (κ - κ')) {w : A}
    (hw : w ∈ adjointSpan k e f κ t) : f * w - κ' * w * (κ * f) ∈ adjointSpan k e f κ t := by
  have hκ'κ : ∀ x : A, κ' * (κ * x) = x := fun x => by rw [← mul_assoc, hκ', one_mul]
  have hκ'ea : ∀ x : A, κ' * (e * x) = t⁻¹ • (e * (κ' * x)) := fun x => by
    rw [← mul_assoc, hκ'e, smul_mul_assoc, mul_assoc]
  have hκfa : ∀ x : A, κ * (f * x) = t⁻¹ • (f * (κ * x)) := fun x => by
    rw [← mul_assoc, hκf, smul_mul_assoc, mul_assoc]
  have hκ'fa : ∀ x : A, κ' * (f * x) = t • (f * (κ' * x)) := fun x => by
    rw [← mul_assoc, hκ'f, smul_mul_assoc, mul_assoc]
  have h1 : f * κ - κ' * κ * (κ * f) = (1 - t⁻¹) • (f * κ) := by
    simp only [mul_smul_comm, mul_assoc, hκf, hκ'κ]
    module
  have h2 : f * e - κ' * e * (κ * f) = f * e - t⁻¹ • (e * f) := by
    simp only [mul_assoc, hκ'ea, hκ'κ]
  have h3 : f * (f * κ) - κ' * (f * κ) * (κ * f) = 0 := by
    simp only [mul_smul_comm, smul_mul_assoc, mul_assoc, hκ'fa, hκfa, hκf, hκ'κ, smul_smul]
    match_scalars
    field_simp
    ring
  have h4 : f * (f * e - t⁻¹ • (e * f)) - κ' * (f * e - t⁻¹ • (e * f)) * (κ * f) =
      (-(t⁻¹ * (c * (t - t⁻¹)))) • (f * κ) := by
    have h : κ' * (f * e - t⁻¹ • (e * f)) * (κ * f) = (f * e - t⁻¹ • (e * f)) * f := by
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, hκ'ea, hκ'fa,
        hκ'κ, smul_smul]
      match_scalars <;> field_simp
    have h' : f * (f * e - t⁻¹ • (e * f)) - (f * e - t⁻¹ • (e * f)) * f =
        t⁻¹ • ((e * f - f * e) * f) - f * (e * f - f * e) := by
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, mul_assoc]
      abel
    rw [h, h', hef]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, hκf, hκ'f, smul_smul]
    match_scalars <;> field_simp
    all_goals ring
  induction hw using Submodule.span_induction with
  | mem w hw =>
    rcases hw with rfl | rfl | rfl | rfl
    · rw [h1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [h2]
      exact Submodule.subset_span (by simp)
    · rw [h3]
      exact Submodule.zero_mem _
    · rw [h4]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  | zero => simp
  | add x y _ _ hx hy =>
    have h : f * (x + y) - κ' * (x + y) * (κ * f) =
        f * x - κ' * x * (κ * f) + (f * y - κ' * y * (κ * f)) := by
      noncomm_ring
    rw [h]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have h : f * (a • x) - κ' * (a • x) * (κ * f) = a • (f * x - κ' * x * (κ * f)) := by
      simp only [mul_smul_comm, smul_mul_assoc, smul_sub]
    rw [h]
    exact Submodule.smul_mem _ _ hx

/-- The span of `κ`, `e`, `f κ` and `z = f e - t⁻¹ e f` is stable under the conjugation
`y ↦ g y g'` by an element `g` with `g g' = 1` that commutes with `κ` and has `g e = s e g` and
`g f = s⁻¹ f g`: it sends them to `κ`, `s e`, `s⁻¹ f κ` and `z`. -/
theorem adjointSpan_conj {g g' : A} {s : k} (hs : s ≠ 0) (hg : g * g' = 1)
    (hgκ : g * κ = κ * g) (hge : g * e = s • (e * g)) (hgf : g * f = s⁻¹ • (f * g)) {w : A}
    (hw : w ∈ adjointSpan k e f κ t) : g * w * g' ∈ adjointSpan k e f κ t := by
  have hgκa : ∀ x : A, g * (κ * x) = κ * (g * x) := fun x => by
    rw [← mul_assoc, hgκ, mul_assoc]
  have hgea : ∀ x : A, g * (e * x) = s • (e * (g * x)) := fun x => by
    rw [← mul_assoc, hge, smul_mul_assoc, mul_assoc]
  have hgfa : ∀ x : A, g * (f * x) = s⁻¹ • (f * (g * x)) := fun x => by
    rw [← mul_assoc, hgf, smul_mul_assoc, mul_assoc]
  have h1 : g * κ * g' = κ := by rw [hgκ, mul_assoc, hg, mul_one]
  have h2 : g * e * g' = s • e := by rw [hge, smul_mul_assoc, mul_assoc, hg, mul_one]
  have h3 : g * (f * κ) * g' = s⁻¹ • (f * κ) := by
    simp only [smul_mul_assoc, mul_assoc, hgfa, hgκa, hg, mul_one]
  have h4 : g * (f * e - t⁻¹ • (e * f)) * g' = f * e - t⁻¹ • (e * f) := by
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, hgfa, hgea, hg,
      mul_one, smul_smul]
    match_scalars <;> field_simp
  induction hw using Submodule.span_induction with
  | mem w hw =>
    rcases hw with rfl | rfl | rfl | rfl
    · rw [h1]
      exact Submodule.subset_span (by simp)
    · rw [h2]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [h3]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [h4]
      exact Submodule.subset_span (by simp)
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add, add_mul]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [mul_smul_comm, smul_mul_assoc]
    exact Submodule.smul_mem _ _ hx

end Relations

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ]
variable {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I} {R : LatticeDatum C Λ}

/-- `E_i` acts by `E_i ▷ y = (E_i y - y E_i) K_i⁻¹`. -/
theorem adjoint_E (i : I) (y : Uq k q R) :
    Hopf.adjoint k (E k q R i) y =
      (E k q R i * y - y * E k q R i) * K k q R (-R.root i) := by
  have h : Coalgebra.comul (R := k) (E k q R i) =
      E k q R i ⊗ₜ[k] K k q R (R.root i) + 1 ⊗ₜ[k] E k q R i := by
    rw [comul_apply, comul_E]
  rw [Hopf.adjoint_of_skewPrimitive (isGroupLikeElem_K _) h, hopfAntipode_K]

/-- `F_i` acts by `F_i ▷ y = F_i y - K_i⁻¹ y K_i F_i`. -/
theorem adjoint_F (i : I) (y : Uq k q R) :
    Hopf.adjoint k (F k q R i) y =
      F k q R i * y - K k q R (-R.root i) * y * (K k q R (R.root i) * F k q R i) := by
  rw [Hopf.adjoint_apply, comul_apply, comul_F, map_add, Hopf.adjointAux_tmul,
    Hopf.adjointAux_tmul, HopfAlgebra.antipode_one, mul_one, hopfAntipode_F, mul_neg,
    sub_eq_add_neg]

/-- `K_μ` acts by conjugation: `K_μ ▷ y = K_μ y K_μ⁻¹`. -/
theorem adjoint_K (μ : Λ) (y : Uq k q R) :
    Hopf.adjoint k (K k q R μ) y = K k q R μ * y * K k q R (-μ) := by
  rw [Hopf.adjoint_of_isGroupLikeElem (isGroupLikeElem_K μ), hopfAntipode_K]

/-- A subspace of `U_q(𝔤)` that is stable under the adjoint action of the generators `E_i`,
`F_i` and `K_μ` is stable under the adjoint action of every element. -/
theorem adjoint_mem_of_generators {W : Submodule k (Uq k q R)}
    (hE : ∀ i, ∀ w ∈ W, Hopf.adjoint k (E k q R i) w ∈ W)
    (hF : ∀ i, ∀ w ∈ W, Hopf.adjoint k (F k q R i) w ∈ W)
    (hK : ∀ μ, ∀ w ∈ W, Hopf.adjoint k (K k q R μ) w ∈ W) (x : Uq k q R) :
    ∀ w ∈ W, Hopf.adjoint k x w ∈ W := by
  induction x using induction_on with
  | algebraMap r =>
    intro w hw
    rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply, Hopf.adjoint_one_left]
    exact W.smul_mem r hw
  | E i => exact hE i
  | F i => exact hF i
  | K μ => exact hK μ
  | add x y hx hy =>
    intro w hw
    rw [map_add, LinearMap.add_apply]
    exact W.add_mem (hx w hw) (hy w hw)
  | mul x y hx hy =>
    intro w hw
    rw [Hopf.adjoint_mul_left]
    exact hx _ (hy w hw)

variable (k q R) in
/-- The span of `K_i`, `E_i`, `F_i K_i` and `F_i E_i - q_i⁻² E_i F_i` in `U_q(𝔤)`, where
`q_i² = q ^ (2 d_i)`. -/
noncomputable def adjointSubmodule (i : I) : Submodule k (Uq k q R) :=
  adjointSpan k (E k q R i) (F k q R i) (K k q R (R.root i)) ((q ^ (2 * (C.d i : ℤ)) : kˣ) : k)

/-- The span of `K_i`, `E_i`, `F_i K_i` and `F_i E_i - q_i⁻² E_i F_i` is stable under the adjoint
action of `E_i`. -/
theorem adjoint_E_mem_adjointSubmodule (i : I) {w : Uq k q R}
    (hw : w ∈ adjointSubmodule k q R i) :
    Hopf.adjoint k (E k q R i) w ∈ adjointSubmodule k q R i := by
  have hκe : K k q R (R.root i) * E k q R i =
      ((q ^ (2 * (C.d i : ℤ)) : kˣ) : k) • (E k q R i * K k q R (R.root i)) := by
    rw [K_mul_E, pairing_root_self]
  have hκ'e : K k q R (-R.root i) * E k q R i =
      ((q ^ (2 * (C.d i : ℤ)) : kˣ) : k)⁻¹ • (E k q R i * K k q R (-R.root i)) := by
    rw [K_mul_E, map_neg, pairing_root_self, zpow_neg, Units.val_inv_eq_inv_val]
  rw [adjoint_E]
  exact adjointSpan_E (Units.ne_zero _) (K_mul_K_neg _) hκe hκ'e (E_mul_F_sub i) hw

/-- The span of `K_i`, `E_i`, `F_i K_i` and `F_i E_i - q_i⁻² E_i F_i` is stable under the adjoint
action of `F_i`. -/
theorem adjoint_F_mem_adjointSubmodule (i : I) {w : Uq k q R}
    (hw : w ∈ adjointSubmodule k q R i) :
    Hopf.adjoint k (F k q R i) w ∈ adjointSubmodule k q R i := by
  have hκ'e : K k q R (-R.root i) * E k q R i =
      ((q ^ (2 * (C.d i : ℤ)) : kˣ) : k)⁻¹ • (E k q R i * K k q R (-R.root i)) := by
    rw [K_mul_E, map_neg, pairing_root_self, zpow_neg, Units.val_inv_eq_inv_val]
  have hκf : K k q R (R.root i) * F k q R i =
      ((q ^ (2 * (C.d i : ℤ)) : kˣ) : k)⁻¹ • (F k q R i * K k q R (R.root i)) := by
    rw [K_mul_F, pairing_root_self, zpow_neg, Units.val_inv_eq_inv_val]
  have hκ'f : K k q R (-R.root i) * F k q R i =
      ((q ^ (2 * (C.d i : ℤ)) : kˣ) : k) • (F k q R i * K k q R (-R.root i)) := by
    rw [K_mul_F, map_neg, neg_neg, pairing_root_self]
  rw [adjoint_F]
  exact adjointSpan_F (Units.ne_zero _) (K_neg_mul_K _) hκ'e hκf hκ'f (E_mul_F_sub i) hw

/-- The span of `K_i`, `E_i`, `F_i K_i` and `F_i E_i - q_i⁻² E_i F_i` is stable under the adjoint
action of every `K_μ`. -/
theorem adjoint_K_mem_adjointSubmodule (i : I) (μ : Λ) {w : Uq k q R}
    (hw : w ∈ adjointSubmodule k q R i) :
    Hopf.adjoint k (K k q R μ) w ∈ adjointSubmodule k q R i := by
  have hf : K k q R μ * F k q R i =
      ((q ^ R.pairing i μ : kˣ) : k)⁻¹ • (F k q R i * K k q R μ) := by
    rw [K_mul_F, zpow_neg, Units.val_inv_eq_inv_val]
  rw [adjoint_K]
  exact adjointSpan_conj (Units.ne_zero _) (K_mul_K_neg μ) (K_comm _ _) (K_mul_E μ i) hf hw

/-- In rank one the span of `K_α`, `E`, `F K_α` and `F E - q_i⁻² E F` is stable under the adjoint
action of `U_q(𝔤)`. -/
theorem adjoint_mem_adjointSubmodule [Unique I] (x : Uq k q R) {w : Uq k q R}
    (hw : w ∈ adjointSubmodule k q R default) :
    Hopf.adjoint k x w ∈ adjointSubmodule k q R default := by
  refine adjoint_mem_of_generators (fun i w hw => ?_) (fun i w hw => ?_) (fun μ w hw => ?_) x w hw
  · rw [Subsingleton.elim i default]
    exact adjoint_E_mem_adjointSubmodule default hw
  · rw [Subsingleton.elim i default]
    exact adjoint_F_mem_adjointSubmodule default hw
  · exact adjoint_K_mem_adjointSubmodule default μ hw

/-- `E_i ▷ (E_i ^ n K_ν) = (1 - q ^ ⟨ν, α_i⟩) E_i ^ (n + 1) K_(ν - α_i)`. -/
theorem adjoint_E_pow_mul_K (i : I) (n : ℕ) (ν : Λ) :
    Hopf.adjoint k (E k q R i) (E k q R i ^ n * K k q R ν) =
      (1 - ((q ^ R.pairing i ν : kˣ) : k)) •
        (E k q R i ^ (n + 1) * K k q R (ν - R.root i)) := by
  rw [adjoint_E, sub_mul, sub_smul, one_smul, ← mul_assoc, ← pow_succ', mul_assoc (E k q R i ^ n),
    K_mul_E, mul_smul_comm, ← mul_assoc, ← pow_succ, smul_mul_assoc, mul_assoc,
    K_mul_K, ← sub_eq_add_neg ν]

/-- If no power of `E_i` vanishes, the elements `E_i ^ n K_(ν n)` are linearly independent,
whatever the `ν n`: they are nonzero and homogeneous of the distinct degrees `n α_i`. -/
theorem linearIndependent_E_pow_mul_K (R : LatticeDatum C Λ) (i : I)
    (hE : ∀ n : ℕ, E k q R i ^ n ≠ 0) (ν : ℕ → Λ) :
    LinearIndependent k fun n : ℕ => E k q R i ^ n * K k q R (ν n) := by
  have hinj : Function.Injective fun n : ℕ => n • R.root i := by
    intro m n h
    have h' := congrArg (R.pairing i) h
    simp only [map_nsmul, pairing_root_self, nsmul_eq_mul] at h'
    have hd : (2 * (C.d i : ℤ)) ≠ 0 := by
      have := C.d_pos i
      omega
    exact_mod_cast mul_right_cancel₀ hd h'
  refine ((iSupIndep_gradedPart k q R).comp hinj).linearIndependent _ (fun n => ?_) fun n h => ?_
  · have h := SetLike.mul_mem_graded (SetLike.pow_mem_graded n (E_mem_gradedPart k q R i))
      (K_mem_gradedPart k q R (ν n))
    rwa [add_zero] at h
  · exact hE n (eq_zero_of_mul_K_eq_zero h)

end Uq

end QuantumGroup
