/-
The form on the positive part of a quantum group.
-/
import Canon.Lemmas.QuantumGroup.PBW.KernelAlgebra

/-!
# The form on the positive part

Let `U = U_q(𝔤)` for a root datum `R`, and assume that the kernel of `x ↦ x⁺ = Words.eval E x`
is the radical of the form on words (hypothesis `hker`).  The form on words then descends to a
symmetric bilinear form on the positive part `U⁺`.  To avoid subtypes it is extended to a
bilinear form `Uq.posForm` on `U` through a linear section of `x ↦ x⁺`; only its values on `U⁺`
matter.

## Main results

* `Uq.posForm_eval`: the values on `U⁺`, `(x⁺, y⁺) = (x, y)`.
* `Uq.posForm_E_mul`, `Uq.posForm_mul_E`: left and right multiplication by `E i` are adjoint to
  `c_i derL i` and `c_i derR i`.
* `Uq.posForm_conjK_root`: conjugation by `K_i` is self-adjoint.
* `Uq.posForm_E_E`: `(E_i, E_i) = c_i`.
-/

namespace QuantumGroup

namespace Uq

variable {I : Type*} [DecidableEq I] {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
  {k : Type*} [Field k] (q : kˣ) (R : LatticeDatum C Λ)

/-- The symmetric bilinear form of the positive part `U⁺`, with `(1, 1) = 1` and
`(E_i u, v) = c_i (u, derL i v)`, extended to a bilinear form on `U` through a linear section of
`x ↦ x⁺`. -/
noncomputable def posForm : Uq k q R →ₗ[k] Uq k q R →ₗ[k] k :=
  (Words.form q C).compl₁₂ (posSection q R) (posSection q R)

variable {q R}

/-- The form is symmetric. -/
theorem posForm_symm (u v : Uq k q R) : posForm q R u v = posForm q R v u :=
  Words.form_symm q C _ _

section ker

variable (hker : ∀ x : List I →₀ k, Words.eval (k := k) (E k q R) x = 0 ↔ x ∈ Words.radical q C)
include hker

/-- The form on the positive part: `(x⁺, y⁺) = (x, y)`. -/
theorem posForm_eval (x y : List I →₀ k) :
    posForm q R (Words.eval (k := k) (E k q R) x) (Words.eval (k := k) (E k q R) y) =
      Words.form q C x y := by
  have h : ∀ z : List I →₀ k,
      posSection q R (Words.eval (k := k) (E k q R) z) - z ∈ Words.radical q C := fun z => by
    rw [← hker, map_sub, eval_posSection, sub_self]
  have h1 := (Words.mem_radical q C).mp (h x) (posSection q R (Words.eval (k := k) (E k q R) y))
  have h2 := (Words.mem_radical q C).mp (h y) x
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h1 h2
  rw [posForm, LinearMap.compl₁₂_apply, h1, Words.form_symm, h2, Words.form_symm]

/-- The form is normalised by `(1, 1) = 1`. -/
theorem posForm_one_one : posForm q R (1 : Uq k q R) 1 = 1 := by
  have h : Words.eval (k := k) (E k q R) (Finsupp.single [] 1) = 1 := by
    rw [Words.eval_single, List.map_nil, List.prod_nil, one_smul]
  rw [← h, posForm_eval hker, Words.form_nil, Finsupp.single_eq_same, mul_one]

/-- Conjugation by `K_i` is self-adjoint for the form on the positive part. -/
theorem posForm_conjK_root (i : I) {u v : Uq k q R} (hu : u ∈ posSub q R)
    (hv : v ∈ posSub q R) :
    posForm q R (conjK q R (R.root i) u) v = posForm q R u (conjK q R (R.root i) v) := by
  obtain ⟨x, rfl⟩ := hu
  obtain ⟨y, rfl⟩ := hv
  rw [conjK_root_eval, conjK_root_eval, posForm_eval hker, posForm_eval hker, Words.form_twist]

/-- Conjugation by `K_i⁻¹` is self-adjoint for the form on the positive part. -/
theorem posForm_conjK_neg_root (i : I) {u v : Uq k q R} (hu : u ∈ posSub q R)
    (hv : v ∈ posSub q R) :
    posForm q R (conjK q R (-R.root i) u) v = posForm q R u (conjK q R (-R.root i) v) := by
  have h := posForm_conjK_root hker i (conjK_mem_posSub (-R.root i) hu)
    (conjK_mem_posSub (-R.root i) hv)
  rw [conjK_conjK_neg] at h
  rw [h, conjK_conjK_neg]

variable (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
include hq

/-- Left multiplication by `E i` is adjoint to `c_i derL i`. -/
theorem posForm_E_mul (i : I) {u v : Uq k q R} (hu : u ∈ posSub q R) (hv : v ∈ posSub q R) :
    posForm q R (E k q R i * u) v = Words.cst q C i * posForm q R u (derLU q R i v) := by
  obtain ⟨x, rfl⟩ := hu
  obtain ⟨y, rfl⟩ := hv
  rw [← Words.eval_consL, posForm_eval hker, Words.form_consL, derLU_eval hq hker,
    posForm_eval hker]

/-- Right multiplication by `E i` is adjoint to `c_i derR i`. -/
theorem posForm_mul_E (i : I) {u v : Uq k q R} (hu : u ∈ posSub q R) (hv : v ∈ posSub q R) :
    posForm q R (u * E k q R i) v = Words.cst q C i * posForm q R u (derRU q R i v) := by
  obtain ⟨x, rfl⟩ := hu
  obtain ⟨y, rfl⟩ := hv
  rw [← Words.eval_snocR, posForm_eval hker, Words.form_snocR, derRU_eval hq hker,
    posForm_eval hker]

/-- The form on a generator: `(E_i, E_i) = c_i`. -/
theorem posForm_E_E (i : I) :
    posForm q R (E k q R i) (E k q R i) = Words.cst q C i := by
  have h1 := posForm_E_mul hker hq i (one_mem_posSub (k := k) (q := q) (R := R))
    (E_mem_posSub i)
  have h2 := derLU_E_mul hq hker i i (one_mem_posSub (k := k) (q := q) (R := R))
  rw [mul_one, if_pos rfl, derLU_one hq hker, mul_zero, smul_zero, add_zero] at h2
  rw [mul_one, h2, posForm_one_one hker, mul_one] at h1
  exact h1

end ker

end Uq

end QuantumGroup
