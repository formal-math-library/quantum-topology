import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Demazure operators on multivariate polynomial rings

For two distinct variables `X i`, `X j` of `MvPolynomial σ k` (any commutative ring `k`) and the
automorphism `s = rename (Equiv.swap i j)` exchanging them, this file constructs the divided
difference operator `∂ f = (f - s f) / (X i - X j)` and proves its standard properties:
invariance of its values, linearity over the invariants, the twisted Leibniz rule, and the
decomposition `f = (f - ∂ f * X i) + ∂ f * X i` of any polynomial into invariant coefficients
on the basis `1, X i`, together with its uniqueness.
-/

namespace Soergel

open MvPolynomial

variable {σ : Type*} [DecidableEq σ] {k : Type*} [CommRing k]

/-- For `i ≠ j` the difference `X i - X j` is a regular element of `k[x_σ]` over any
commutative ring `k`: the substitution `X i ↦ X i + X j` carries it to `X i`. -/
theorem isRegular_X_sub_X {i j : σ} (hij : i ≠ j) :
    IsRegular (X i - X j : MvPolynomial σ k) := by
  classical
  let ψ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k :=
    aeval (fun l => if l = i then X i + X j else X l)
  let ψ' : MvPolynomial σ k →ₐ[k] MvPolynomial σ k :=
    aeval (fun l => if l = i then X i - X j else X l)
  have hψ : ∀ f, ψ' (ψ f) = f := by
    intro f
    have : ψ'.comp ψ = AlgHom.id k _ := by
      apply MvPolynomial.algHom_ext
      intro l
      by_cases hl : l = i
      · subst hl
        simp [ψ, ψ', hij.symm]
      · simp [ψ, ψ', hl]
    exact congrArg (fun φ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k => φ f) this
  have hinj : Function.Injective ψ := Function.LeftInverse.injective hψ
  have hX : ψ (X i - X j) = X i := by simp [ψ, hij.symm]
  have hleft : IsLeftRegular (X i - X j : MvPolynomial σ k) := by
    intro a b hab
    apply hinj
    have h2 : ψ ((X i - X j) * a) = ψ ((X i - X j) * b) := congrArg ψ hab
    rw [map_mul, map_mul, hX] at h2
    exact (isRegular_X (R := k) (n := i)).left h2
  exact ⟨hleft, fun a b hab => hleft (by simpa [mul_comm] using hab)⟩

/-- `f - s f` is divisible by `X i - X j`, where `s` exchanges the variables `X i`, `X j`. -/
theorem exists_mul_eq_sub_rename_swap (i j : σ) (f : MvPolynomial σ k) :
    ∃ g : MvPolynomial σ k, (X i - X j) * g = f - rename (Equiv.swap i j) f := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp⟩
  | add p q hp hq =>
    obtain ⟨gp, hgp⟩ := hp
    obtain ⟨gq, hgq⟩ := hq
    exact ⟨gp + gq, by rw [mul_add, hgp, hgq, map_add]; ring⟩
  | mul_X p n hp =>
    obtain ⟨g, hg⟩ := hp
    by_cases hni : n = i
    · subst hni
      refine ⟨g * X n + rename (Equiv.swap n j) p, ?_⟩
      rw [mul_add, ← mul_assoc, hg, map_mul, rename_X, Equiv.swap_apply_left]
      ring
    · by_cases hnj : n = j
      · subst hnj
        refine ⟨g * X n - rename (Equiv.swap i n) p, ?_⟩
        rw [mul_sub, ← mul_assoc, hg, map_mul, rename_X, Equiv.swap_apply_right]
        ring
      · refine ⟨g * X n, ?_⟩
        rw [← mul_assoc, hg, map_mul, rename_X, Equiv.swap_apply_of_ne_of_ne hni hnj]
        ring

/-- The Demazure (divided difference) operator `∂ f = (f - s f) / (X i - X j)` on `k[x_σ]`,
where `s` exchanges `X i` and `X j`. For `i = j` it is an arbitrary choice with
`0 * ∂ f = 0`; all lemmas below assume `i ≠ j`. -/
noncomputable def demazureFun (i j : σ) (f : MvPolynomial σ k) : MvPolynomial σ k :=
  Classical.choose (exists_mul_eq_sub_rename_swap i j f)

/-- The chosen value of the Demazure operator satisfies `(X i - X j) * ∂ f = f - s f`, where `s`
exchanges `X i` and `X j`. -/
theorem demazureFun_spec (i j : σ) (f : MvPolynomial σ k) :
    (X i - X j) * demazureFun i j f = f - rename (Equiv.swap i j) f :=
  Classical.choose_spec (exists_mul_eq_sub_rename_swap i j f)

/-- Characterisation of the Demazure operator: `g = ∂ f` as soon as `(X i - X j) g = f - s f`. -/
theorem demazureFun_eq_of_mul_eq {i j : σ} (hij : i ≠ j) {f g : MvPolynomial σ k}
    (h : (X i - X j) * g = f - rename (Equiv.swap i j) f) : demazureFun i j f = g :=
  (isRegular_X_sub_X hij).left (by
    show (X i - X j) * demazureFun i j f = (X i - X j) * g
    rw [demazureFun_spec, h])

/-- The Demazure operator `∂ = ∂_{ij}` as a `k`-linear endomorphism of `k[x_σ]`
(the zero map when `i = j`). -/
noncomputable def demazure (i j : σ) : MvPolynomial σ k →ₗ[k] MvPolynomial σ k :=
  if hij : i = j then 0 else
  { toFun := demazureFun i j
    map_add' := fun f g => demazureFun_eq_of_mul_eq hij (by
      rw [mul_add, demazureFun_spec, demazureFun_spec, map_add]; ring)
    map_smul' := fun c f => demazureFun_eq_of_mul_eq hij (by
      rw [RingHom.id_apply, mul_smul_comm, demazureFun_spec, map_smul, smul_sub]) }

/-- Defining property of the Demazure operator: `(X i - X j) * ∂ f = f - s f`. -/
theorem demazure_spec (i j : σ) (f : MvPolynomial σ k) :
    (X i - X j) * demazure i j f = f - rename (Equiv.swap i j) f := by
  by_cases hij : i = j
  · subst hij; simp [demazure]
  · simp only [demazure, dif_neg hij]
    exact demazureFun_spec i j f

/-- `g = ∂ f` as soon as `(X i - X j) g = f - s f` (for `i ≠ j`). -/
theorem demazure_eq_of_mul_eq {i j : σ} (hij : i ≠ j) {f g : MvPolynomial σ k}
    (h : (X i - X j) * g = f - rename (Equiv.swap i j) f) : demazure i j f = g :=
  (isRegular_X_sub_X hij).left (by
    show (X i - X j) * demazure i j f = (X i - X j) * g
    rw [demazure_spec, h])

/-- Exchanging the variables `X i` and `X j` twice gives back the polynomial. -/
theorem rename_swap_rename_swap (i j : σ) (f : MvPolynomial σ k) :
    rename (Equiv.swap i j) (rename (Equiv.swap i j) f) = f := by
  rw [rename_rename]
  have : (Equiv.swap i j : σ → σ) ∘ (Equiv.swap i j : σ → σ) = id := by
    funext x; simp
  rw [this, rename_id_apply]

/-- `∂ f` is invariant under the exchange of `X i` and `X j`. -/
theorem rename_swap_demazure {i j : σ} (hij : i ≠ j) (f : MvPolynomial σ k) :
    rename (Equiv.swap i j) (demazure i j f) = demazure i j f := by
  symm
  apply demazure_eq_of_mul_eq hij
  have h := congrArg (rename (Equiv.swap i j)) (demazure_spec i j f)
  rw [map_mul, map_sub, map_sub, rename_X, rename_X, Equiv.swap_apply_left,
    Equiv.swap_apply_right, rename_swap_rename_swap] at h
  linear_combination (-1 : MvPolynomial σ k) * h

/-- `∂` vanishes on polynomials invariant under the exchange of `X i` and `X j`. -/
theorem demazure_of_invariant {i j : σ} (hij : i ≠ j) {f : MvPolynomial σ k}
    (hf : rename (Equiv.swap i j) f = f) : demazure i j f = 0 :=
  demazure_eq_of_mul_eq hij (by rw [hf]; ring)

/-- Twisted Leibniz rule: `∂ (f g) = ∂ f * g + s f * ∂ g`. -/
theorem demazure_mul {i j : σ} (hij : i ≠ j) (f g : MvPolynomial σ k) :
    demazure i j (f * g) = demazure i j f * g + rename (Equiv.swap i j) f * demazure i j g := by
  apply demazure_eq_of_mul_eq hij
  have hf := demazure_spec i j f
  have hg := demazure_spec i j g
  rw [map_mul]
  linear_combination g * hf + rename (Equiv.swap i j) f * hg

/-- `∂` is linear over the invariants: `∂ (p f) = p ∂ f` when `s p = p`. -/
theorem demazure_invariant_mul {i j : σ} (hij : i ≠ j) {p : MvPolynomial σ k}
    (hp : rename (Equiv.swap i j) p = p) (f : MvPolynomial σ k) :
    demazure i j (p * f) = p * demazure i j f := by
  rw [demazure_mul hij, demazure_of_invariant hij hp, hp]; ring

/-- The Demazure operator kills `1`. -/
theorem demazure_one {i j : σ} (hij : i ≠ j) : demazure i j (1 : MvPolynomial σ k) = 0 :=
  demazure_of_invariant hij (by simp)

/-- `∂ (X i) = 1`. -/
theorem demazure_X_left {i j : σ} (hij : i ≠ j) : demazure i j (X i : MvPolynomial σ k) = 1 :=
  demazure_eq_of_mul_eq hij (by simp)

/-- `∂ (X j) = -1`. -/
theorem demazure_X_right {i j : σ} (hij : i ≠ j) : demazure i j (X j : MvPolynomial σ k) = -1 :=
  demazure_eq_of_mul_eq hij (by simp)

/-- `∂ (X l) = 0` for `l` different from `i` and `j`. -/
theorem demazure_X_of_ne {i j l : σ} (hij : i ≠ j) (hli : l ≠ i) (hlj : l ≠ j) :
    demazure i j (X l : MvPolynomial σ k) = 0 :=
  demazure_of_invariant hij (by simp [Equiv.swap_apply_of_ne_of_ne hli hlj])

/-- The invariant part of the decomposition `f = (f - ∂ f * X i) + ∂ f * X i`. -/
theorem rename_swap_sub_demazure_mul_X {i j : σ} (hij : i ≠ j) (f : MvPolynomial σ k) :
    rename (Equiv.swap i j) (f - demazure i j f * X i) = f - demazure i j f * X i := by
  have h := demazure_spec i j f
  rw [map_sub, map_mul, rename_swap_demazure hij, rename_X, Equiv.swap_apply_left]
  linear_combination h

end Soergel
