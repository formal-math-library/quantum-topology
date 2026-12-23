/-
The shifts of the currents preserve the relations of the Yangian.
-/
import Canon.QuantumGroup.Yangian.DrinfeldTensor
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.LinearAlgebra.Multilinear.Basis

/-!
# Shifted currents satisfy the relations of the Yangian

If the elements `y(u)` of a complex algebra satisfy Drinfeld's relations, then so do the shifted
ones `y(u - a)`.  A sequence `c` is extended to the linear map from polynomials that takes `X ^ r`
to `c r`; then the shifted sequence takes the values at `(X + a) ^ r`, and each relation is one of
multilinear maps on polynomials, known on monomials.

## Main results

* `StatementNotions.MeromorphicTensor.lift_eq_lift_of_shiftedOp`: shifted currents satisfy the
  relations.
* `StatementNotions.MeromorphicTensor.shiftedOp_shiftedOp`, `shiftedOp_zero`: shifts compose by
  addition.
-/

noncomputable section

namespace StatementNotions.MeromorphicTensor

open Finset Polynomial QuantumGroup QuantumGroup.Yangian

universe u v

section sequence

variable {M : Type v} [AddCommGroup M] [Module ℂ M]

/-- The linear map from polynomials that takes `X ^ r` to the term `c r`. -/
private def onPoly (c : ℕ → M) : ℂ[X] →ₗ[ℂ] M :=
  (Polynomial.basisMonomials ℂ).constr ℂ c

private theorem onPoly_X_pow (c : ℕ → M) (r : ℕ) : onPoly c (X ^ r) = c r := by
  rw [X_pow_eq_monomial, ← congrFun (Polynomial.coe_basisMonomials (R := ℂ)) r]
  exact (Polynomial.basisMonomials ℂ).constr_basis ℂ c r

/-- The shifted sequence is given by the powers of `X + a`. -/
private theorem shiftedOp_eq_onPoly (c : ℕ → M) (a : ℂ) (r : ℕ) :
    shiftedOp c a r = onPoly c ((X + C a) ^ r) := by
  rw [add_pow, map_sum, shiftedOp]
  refine sum_congr rfl fun k _ => ?_
  rw [← C_pow, ← map_natCast (C : ℂ →+* ℂ[X]), mul_assoc, ← C_mul, mul_comm (X ^ k),
    ← smul_eq_C_mul, map_smul, onPoly_X_pow, mul_comm]

/-- Two linear maps on polynomials that agree on the powers of the variable are equal. -/
private theorem lhom_ext_X_pow {f g : ℂ[X] →ₗ[ℂ] M} (h : ∀ r, f (X ^ r) = g (X ^ r)) : f = g :=
  Polynomial.lhom_ext' fun r => LinearMap.ext_ring (by simpa [X_pow_eq_monomial] using h r)

/-- Shifts of a sequence compose by addition. -/
theorem shiftedOp_shiftedOp (c : ℕ → M) (a b : ℂ) (r : ℕ) :
    shiftedOp (shiftedOp c a) b r = shiftedOp c (a + b) r := by
  rw [shiftedOp_eq_onPoly, shiftedOp_eq_onPoly]
  have h : onPoly (shiftedOp c a) = onPoly c ∘ₗ (taylor a) := lhom_ext_X_pow fun k => by
    rw [onPoly_X_pow, shiftedOp_eq_onPoly]
    simp [taylor_apply]
  rw [h]
  simp [taylor_apply, add_assoc]

/-- The shift by `0`. -/
theorem shiftedOp_zero (c : ℕ → M) (r : ℕ) : shiftedOp c 0 r = c r := by
  rw [shiftedOp_eq_onPoly, C_0, add_zero, onPoly_X_pow]

/-- Linear maps commute with shifts. -/
theorem apply_shiftedOp {N : Type*} [AddCommGroup N] [Module ℂ N] (f : M →ₗ[ℂ] N) (c : ℕ → M)
    (a : ℂ) (r : ℕ) : f (shiftedOp c a r) = shiftedOp (fun k => f (c k)) a r := by
  simp [shiftedOp]

end sequence

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type v} [Ring A] [Algebra ℂ A]

/-- The exchange relation of two sequences, for their values at polynomials. -/
private theorem exchange_onPoly {c z : ℕ → A} {κ : ℂ}
    (h : ∀ r s, ⁅c (r + 1), z s⁆ - ⁅c r, z (s + 1)⁆ = κ • (c r * z s + z s * c r)) (f g : ℂ[X]) :
    ⁅onPoly c (X * f), onPoly z g⁆ - ⁅onPoly c f, onPoly z (X * g)⁆ =
      κ • (onPoly c f * onPoly z g + onPoly z g * onPoly c f) := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ h₁ h₂ =>
    simp only [mul_add, map_add, add_lie, add_mul]
    linear_combination (norm := module) h₁ + h₂
  | monomial n a =>
    induction g using Polynomial.induction_on' with
    | add g₁ g₂ h₁ h₂ =>
      simp only [mul_add, map_add, lie_add, add_mul]
      linear_combination (norm := module) h₁ + h₂
    | monomial m b =>
      simp only [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, mul_smul_comm, ← pow_succ', map_smul,
        onPoly_X_pow, smul_lie, lie_smul, smul_mul_assoc]
      linear_combination (norm := module) (a * b) • h n m

/-- The exchange relation of two sequences holds for the shifted sequences. -/
private theorem exchange_shiftedOp {c z : ℕ → A} {κ : ℂ}
    (h : ∀ r s, ⁅c (r + 1), z s⁆ - ⁅c r, z (s + 1)⁆ = κ • (c r * z s + z s * c r)) (a : ℂ)
    (r s : ℕ) :
    ⁅shiftedOp c a (r + 1), shiftedOp z a s⁆ - ⁅shiftedOp c a r, shiftedOp z a (s + 1)⁆ =
      κ • (shiftedOp c a r * shiftedOp z a s + shiftedOp z a s * shiftedOp c a r) := by
  simp only [shiftedOp_eq_onPoly, pow_succ', add_mul (X : ℂ[X]), ← smul_eq_C_mul, map_add,
    map_smul, add_lie, lie_add, smul_lie, lie_smul]
  linear_combination (norm := module) exchange_onPoly h ((X + C a) ^ r) ((X + C a) ^ s)

/-- Sequences whose commutators depend only on the sum of the indices. -/
private theorem lie_onPoly {c z w : ℕ → A} (h : ∀ r s, ⁅c r, z s⁆ = w (r + s)) (f g : ℂ[X]) :
    ⁅onPoly c f, onPoly z g⁆ = onPoly w (f * g) := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ h₁ h₂ => simp only [map_add, add_lie, add_mul, h₁, h₂]
  | monomial n a =>
    induction g using Polynomial.induction_on' with
    | add g₁ g₂ h₁ h₂ => simp only [map_add, lie_add, mul_add, h₁, h₂]
    | monomial m b =>
      simp only [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, mul_smul_comm, smul_mul_assoc,
        ← pow_add, map_smul, onPoly_X_pow, smul_lie, lie_smul, h]

private theorem lie_shiftedOp {c z w : ℕ → A} (h : ∀ r s, ⁅c r, z s⁆ = w (r + s)) (a : ℂ)
    (r s : ℕ) : ⁅shiftedOp c a r, shiftedOp z a s⁆ = shiftedOp w a (r + s) := by
  rw [shiftedOp_eq_onPoly, shiftedOp_eq_onPoly, shiftedOp_eq_onPoly, lie_onPoly h, pow_add]

/-- The iterated bracket of a list is a product of inner derivations. -/
private theorem foldr_lie (L : List A) (b : A) :
    L.foldr (fun a b => ⁅a, b⁆) b = (L.map (LieAlgebra.ad ℂ A)).prod b := by
  induction L with
  | nil => simp
  | cons a L ih => rw [List.foldr_cons, ih, List.map_cons, List.prod_cons]; rfl

/-- A symmetrised relation in iterated brackets holds for the shifted sequences. -/
private theorem serre_shiftedOp {c z : ℕ → A} {m : ℕ}
    (h : ∀ (rs : Fin m → ℕ) (s : ℕ), ∑ π : Equiv.Perm (Fin m),
      (List.ofFn fun k => c (rs (π k))).foldr (fun a b => ⁅a, b⁆) (z s) = 0) (a : ℂ)
    (rs : Fin m → ℕ) (s : ℕ) : ∑ π : Equiv.Perm (Fin m),
      (List.ofFn fun k => shiftedOp c a (rs (π k))).foldr (fun a b => ⁅a, b⁆)
        (shiftedOp z a s) = 0 := by
  let T : MultilinearMap ℂ (fun _ : Fin m => ℂ[X]) (Module.End ℂ A) :=
    ∑ π : Equiv.Perm (Fin m), ((MultilinearMap.mkPiAlgebraFin ℂ m
      (Module.End ℂ A)).compLinearMap fun _ =>
        (LieAlgebra.ad ℂ A : A →ₗ[ℂ] Module.End ℂ A) ∘ₗ onPoly c).domDomCongr π
  have hT : ∀ (f : Fin m → ℂ[X]) (y : A), T f y = ∑ π : Equiv.Perm (Fin m),
      (List.ofFn fun k => onPoly c (f (π k))).foldr (fun a b => ⁅a, b⁆) y := fun f y => by
    simp only [T, foldr_lie, List.map_ofFn]
    simp [Function.comp_def]
  have h1 : ∀ (f : Fin m → ℂ[X]) (k : ℕ), T f (z k) = 0 := fun f k => by
    refine MultilinearMap.congr_fun (f := (LinearMap.applyₗ (z k) :
      Module.End ℂ A →ₗ[ℂ] A).compMultilinearMap T) (g := 0)
      (Module.Basis.ext_multilinear (fun _ => Polynomial.basisMonomials ℂ) fun v => ?_) f
    simp [hT, ← X_pow_eq_monomial, onPoly_X_pow, h]
  have h2 : ∀ f : Fin m → ℂ[X], T f ∘ₗ onPoly z = 0 := fun f =>
    lhom_ext_X_pow fun k => by simp [onPoly_X_pow, h1]
  have h3 := LinearMap.congr_fun (h2 fun k => (X + C a) ^ rs k) ((X + C a) ^ s)
  rw [LinearMap.comp_apply, hT, LinearMap.zero_apply] at h3
  simpa only [shiftedOp_eq_onPoly] using h3

/-- An algebra map commutes with brackets. -/
private theorem map_bracket {B : Type*} [Ring B] [Algebra ℂ B] (φ : B →ₐ[ℂ] A) (b b' : B) :
    φ ⁅b, b'⁆ = ⁅φ b, φ b'⁆ := by
  simp [Ring.lie_def]

/-- An algebra map commutes with iterated brackets. -/
private theorem map_foldr_bracket {B : Type*} [Ring B] [Algebra ℂ B] (φ : B →ₐ[ℂ] A) (L : List B)
    (b : B) : φ (L.foldr (fun a b => ⁅a, b⁆) b) = (L.map φ).foldr (fun a b => ⁅a, b⁆) (φ b) := by
  induction L with
  | nil => rfl
  | cons c L ih => rw [List.foldr_cons, map_bracket, ih, List.map_cons, List.foldr_cons]

/-- **Shifted currents satisfy Drinfeld's relations.**  If the elements `y` of a complex algebra
satisfy the relations of the Yangian, then so do the elements `y'` with the generating series
`y'(u) = y(u - a)`. -/
theorem lift_eq_lift_of_shiftedOp {I : Type u} {C : CartanDatum I} {ħ : ℂ} {y y' : Gen I → A}
    {a : ℂ} (hxi : ∀ i r, y' (.xi i r) = shiftedOp (fun k => y (.xi i k)) a r)
    (hx : ∀ ε i r, y' (.x ε i r) = shiftedOp (fun k => y (.x ε i k)) a r)
    (h : ∀ ⦃u v⦄, Rel C ħ u v → FreeAlgebra.lift ℂ y u = FreeAlgebra.lift ℂ y v)
    ⦃u v : FreeAlgebra ℂ (Gen I)⦄ (huv : Rel C ħ u v) :
    FreeAlgebra.lift ℂ y' u = FreeAlgebra.lift ℂ y' v := by
  cases huv with
  | xi_xi i j r s =>
    simp only [map_bracket, FreeAlgebra.lift_ι_apply, hxi, map_zero]
    exact (lie_shiftedOp (w := 0) (fun r s => by
      simpa [map_bracket] using h (.xi_xi i j r s)) a r s).trans (by simp [shiftedOp])
  | xi_zero_x ε i j s =>
    simp only [map_bracket, map_smul, FreeAlgebra.lift_ι_apply, hxi, hx]
    have h' : ∀ s, ⁅y (.xi i 0), y (.x ε j s)⁆ = (sgn ε * C.pairing i j : ℂ) • y (.x ε j s) :=
      fun s => by simpa [map_bracket] using h (.xi_zero_x ε i j s)
    simp [shiftedOp, lie_sum, h', smul_sum, smul_comm (sgn ε * C.pairing i j : ℂ)]
  | xi_x ε i j r s =>
    simp only [map_bracket, map_sub, map_add, map_mul, map_smul, FreeAlgebra.lift_ι_apply, hxi, hx]
    exact exchange_shiftedOp (fun r s => by simpa [map_bracket] using h (.xi_x ε i j r s)) a r s
  | x_x ε i j r s =>
    simp only [map_bracket, map_sub, map_add, map_mul, map_smul, FreeAlgebra.lift_ι_apply, hx]
    exact exchange_shiftedOp (fun r s => by simpa [map_bracket] using h (.x_x ε i j r s)) a r s
  | xPlus_xMinus i r s =>
    simp only [map_bracket, FreeAlgebra.lift_ι_apply, hxi, hx]
    exact lie_shiftedOp (fun r s => by simpa [map_bracket] using h (.xPlus_xMinus i r s)) a r s
  | xPlus_xMinus_of_ne i j hij r s =>
    simp only [map_bracket, FreeAlgebra.lift_ι_apply, hx, map_zero]
    exact (lie_shiftedOp (w := 0) (fun r s => by
      simpa [map_bracket] using h (.xPlus_xMinus_of_ne i j hij r s)) a r s).trans
        (by simp [shiftedOp])
  | serre ε i j hij rs s =>
    simp only [map_sum, map_foldr_bracket, List.map_ofFn, Function.comp_def,
      FreeAlgebra.lift_ι_apply, hx, map_zero]
    exact serre_shiftedOp (fun rs s => by
      simpa [map_foldr_bracket, Function.comp_def] using h (.serre ε i j hij rs s)) a rs s

end StatementNotions.MeromorphicTensor

end
