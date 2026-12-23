/-
Eigenvectors of an operator in a family of operators with two three-term relations.
-/
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# The recursion behind the eigenvectors of the meridian

In the skein algebra of the torus the curves `c_m` of slope `(m, 1)`, suitably scaled, and the
longitude `ℓ` of slope `(1, 0)` satisfy the two relations

`c_m ℓ = q⁻¹ c_{m+1} + q c_{m-1}` and `ℓ c_m = c_{m+1} + c_{m-1}`,

with `q = A²`, and on the empty skein `e` of the solid torus `c_0 e = -(q + q⁻¹) e` and
`c_1 e = -q⁻¹ ℓ e`.  This file proves, for operators on a module with these relations, that

`c_m S_n(ℓ) e = -q^(-(n+1)) S_{m+n}(ℓ) e + q^(n+1) S_{m-n-2}(ℓ) e`

for the Chebyshev polynomials `S_n`; in particular `S_n(ℓ) e` is an eigenvector of `c_0`, the
meridian, with the eigenvalue `-(q^(n+1) + q^(-(n+1)))`.

## Main statements

* `Skein.MeridianRecursion.apply_eq`: the formula for a family of vectors with the recursion of
  the Chebyshev polynomials.
* `Skein.MeridianRecursion.apply_aeval_S`: the eigenvectors, for an algebra acting on a module.
* `Skein.MeridianRecursion.map_apply_aeval`: a linear map which turns the action of an element
  into a scalar turns the action of its polynomials into their values.
* `Skein.MeridianRecursion.act_aeval_S_of_unit`, `act_aeval_of_act_eq_smul`,
  `pairing_act_aeval`: the same statements when the algebra acts through a bilinear map, the
  form in which curves of the torus act on the skeins of a solid torus.
-/

open Polynomial

namespace Skein

namespace MeridianRecursion

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- A family of vectors `d m`, indexed by the integers, with `L (d m) = d (m + 1) + d (m - 1)`
for an operator `L` and with `d 0 = d 1 = 0` vanishes. -/
theorem eq_zero_of_rec {L : Module.End R V} {d : ℤ → V}
    (hd : ∀ m, L (d m) = d (m + 1) + d (m - 1)) (h0 : d 0 = 0) (h1 : d 1 = 0) (m : ℤ) :
    d m = 0 := by
  suffices h : d m = 0 ∧ d (m + 1) = 0 from h.1
  induction m using Int.induction_on with
  | zero => exact ⟨h0, by rwa [zero_add]⟩
  | succ i ih =>
    refine ⟨ih.2, ?_⟩
    have h := hd (i + 1)
    rw [ih.2, map_zero, add_sub_cancel_right, ih.1, add_zero] at h
    exact h.symm
  | pred i ih =>
    have h := hd (-i)
    rw [ih.1, map_zero, ih.2, zero_add] at h
    exact ⟨h.symm, by rw [sub_add_cancel]; exact ih.1⟩

/-- Let `L` be an operator, `Φ m` a family of operators indexed by the integers and `w k` a
family of vectors indexed by the integers, with `L (w k) = w (k + 1) + w (k - 1)` and
`w (-1) = 0`.  Suppose that `Φ m ∘ L = p Φ (m + 1) + q Φ (m - 1)` and
`L ∘ Φ m = Φ (m + 1) + Φ (m - 1)` with `q p = 1`, that `Φ 0 (w 0) = -(q + p) w 0` and that
`Φ 1 (w 0) = -p w 1`.  Then `Φ m (w (k - 1)) = -p^k w (m + k - 1) + q^k w (m - k - 1)`. -/
theorem apply_eq {q p : R} (hqp : q * p = 1) {L : Module.End R V} {Φ : ℤ → Module.End R V}
    {w : ℤ → V} (hw : ∀ k, L (w k) = w (k + 1) + w (k - 1)) (hw1 : w (-1) = 0)
    (h₁ : ∀ m v, Φ m (L v) = p • Φ (m + 1) v + q • Φ (m - 1) v)
    (h₂ : ∀ m v, L (Φ m v) = Φ (m + 1) v + Φ (m - 1) v)
    (h0 : Φ 0 (w 0) = -((q + p) • w 0)) (h1 : Φ 1 (w 0) = -(p • w 1)) (k : ℕ) (m : ℤ) :
    Φ m (w (k - 1)) = -(p ^ k • w (m + k - 1)) + q ^ k • w (m - k - 1) := by
  have hw2 : w (-2) = -w 0 := by
    have h := hw (-1)
    rw [hw1, map_zero] at h
    have e : w (-1 + 1) + w (-1 - 1) = w 0 + w (-2) := by norm_num
    rw [e] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  -- the case `k = 1`, by the uniqueness of the solutions of the recursion
  have hone : ∀ m : ℤ, Φ m (w 0) = -(p • w m) + q • w (m - 2) := by
    intro m
    have hd : ∀ m : ℤ, L (Φ m (w 0) - (-(p • w m) + q • w (m - 2))) =
        (Φ (m + 1) (w 0) - (-(p • w (m + 1)) + q • w (m + 1 - 2))) +
          (Φ (m - 1) (w 0) - (-(p • w (m - 1)) + q • w (m - 1 - 2))) := by
      intro m
      have e1 : m - 2 + 1 = m + 1 - 2 := by ring
      have e2 : m - 2 - 1 = m - 1 - 2 := by ring
      rw [map_sub, map_add, map_neg, map_smul, map_smul, h₂, hw, hw, e1, e2]
      module
    have h := eq_zero_of_rec (d := fun m => Φ m (w 0) - (-(p • w m) + q • w (m - 2))) hd
      (by
        have e : (0 : ℤ) - 2 = -2 := by norm_num
        simp only [e]
        rw [h0, hw2]
        module)
      (by
        have e : (1 : ℤ) - 2 = -1 := by norm_num
        simp only [e]
        rw [h1, hw1]
        module) m
    exact sub_eq_zero.1 h
  induction k using Nat.twoStepInduction generalizing m with
  | zero =>
    have e : ((0 : ℕ) : ℤ) - 1 = -1 := by norm_num
    rw [e, hw1, map_zero, pow_zero, pow_zero, one_smul, one_smul, Nat.cast_zero, add_zero,
      sub_zero, neg_add_cancel]
  | one =>
    have e0 : ((1 : ℕ) : ℤ) - 1 = 0 := by norm_num
    have e1 : m + ((1 : ℕ) : ℤ) - 1 = m := by norm_num
    have e2 : m - ((1 : ℕ) : ℤ) - 1 = m - 2 := by push_cast; ring
    rw [e0, e1, e2, pow_one, pow_one]
    exact hone m
  | more k ih0 ih1 =>
    have e0 : ((k + 2 : ℕ) : ℤ) - 1 = (k : ℤ) + 1 := by push_cast; ring
    have hstep : w ((k : ℤ) + 1) = L (w k) - w ((k : ℤ) - 1) := by
      rw [hw]
      abel
    have a1 := ih1 (m + 1)
    have a2 := ih1 (m - 1)
    have a3 := ih0 m
    have c1 : ((k + 1 : ℕ) : ℤ) - 1 = k := by push_cast; ring
    have c2 : m + 1 + ((k + 1 : ℕ) : ℤ) - 1 = m + ((k + 2 : ℕ) : ℤ) - 1 := by push_cast; ring
    have c3 : m + 1 - ((k + 1 : ℕ) : ℤ) - 1 = m - (k : ℤ) - 1 := by push_cast; ring
    have c4 : m - 1 + ((k + 1 : ℕ) : ℤ) - 1 = m + (k : ℤ) - 1 := by push_cast; ring
    have c5 : m - 1 - ((k + 1 : ℕ) : ℤ) - 1 = m - ((k + 2 : ℕ) : ℤ) - 1 := by push_cast; ring
    rw [c1, c2, c3] at a1
    rw [c1, c4, c5] at a2
    have ep : p * q ^ (k + 1) = q ^ k := by
      rw [pow_succ]
      linear_combination q ^ k * hqp
    have eq : q * p ^ (k + 1) = p ^ k := by
      rw [pow_succ]
      linear_combination p ^ k * hqp
    rw [e0, hstep, map_sub, h₁, a1, a2, a3, smul_add, smul_add, smul_neg, smul_neg, smul_smul,
      smul_smul, smul_smul, smul_smul, ep, eq, ← pow_succ', ← pow_succ']
    abel

variable {K : Type*} [Ring K] [Algebra R K]

/-- **The eigenvectors of the meridian.**  Let an algebra act on a module, and let `ℓ` and
`C m`, for the integers `m`, be elements of the algebra with
`C m * ℓ = p C (m + 1) + q C (m - 1)` and `ℓ * C m = C (m + 1) + C (m - 1)`, where `q p = 1`.
If `C 0` acts on a vector `e` as the scalar `-(q + p)` and `C 1 e = -p (ℓ e)`, then `C 0` acts
on `S_n(ℓ) e`, for the Chebyshev polynomial `S_n`, as the scalar `-(q^(n+1) + p^(n+1))`. -/
theorem apply_aeval_S (φ : K →ₐ[R] Module.End R V) {q p : R} (hqp : q * p = 1) {ℓ : K}
    {C : ℤ → K} (h₁ : ∀ m, C m * ℓ = p • C (m + 1) + q • C (m - 1))
    (h₂ : ∀ m, ℓ * C m = C (m + 1) + C (m - 1)) {e : V}
    (h0 : φ (C 0) e = -((q + p) • e)) (h1 : φ (C 1) e = -(p • φ ℓ e)) (n : ℕ) :
    φ (C 0) (φ (aeval ℓ (Chebyshev.S R n)) e) =
      -((q ^ (n + 1) + p ^ (n + 1)) • φ (aeval ℓ (Chebyshev.S R n)) e) := by
  have hw0 : φ (aeval ℓ (Chebyshev.S R 0)) e = e := by
    rw [Chebyshev.S_zero, map_one, map_one, Module.End.one_apply]
  have key := apply_eq (V := V) hqp (L := φ ℓ) (Φ := fun m => φ (C m))
    (w := fun k => φ (aeval ℓ (Chebyshev.S R k)) e)
    (fun k => by
      rw [Chebyshev.S_add_one R k, map_sub, map_mul, aeval_X, map_sub, map_mul,
        LinearMap.sub_apply, Module.End.mul_apply, sub_add_cancel])
    (by
      rw [Chebyshev.S_neg_one, map_zero, map_zero, LinearMap.zero_apply])
    (fun m v => by
      rw [← Module.End.mul_apply, ← map_mul, h₁, map_add, map_smul, map_smul,
        LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply])
    (fun m v => by
      rw [← Module.End.mul_apply, ← map_mul, h₂, map_add, LinearMap.add_apply])
    (by rw [hw0, h0])
    (by rw [hw0, h1, Chebyshev.S_one, aeval_X])
    (n + 1) 0
  have e1 : (((n + 1 : ℕ) : ℤ)) - 1 = n := by push_cast; ring
  have e2 : (0 : ℤ) + ((n + 1 : ℕ) : ℤ) - 1 = n := by push_cast; ring
  have e3 : (0 : ℤ) - ((n + 1 : ℕ) : ℤ) - 1 = -(n : ℤ) - 2 := by push_cast; ring
  simp only [e1, e2, e3] at key
  rw [key, Chebyshev.S_neg_sub_two, map_neg, map_neg, LinearMap.neg_apply, smul_neg, add_smul]
  abel

/-- **The eigenvectors of the meridian, for curves of slope `(m, 1)`.**  Let an algebra act on
a module, let `A` be a unit of the ground ring, and let `ℓ` and `c m`, for the integers `m`, be
elements of the algebra with `c m * ℓ = A c (m - 1) + A⁻¹ c (m + 1)` and
`ℓ * c m = A c (m + 1) + A⁻¹ c (m - 1)`.  If `c 0` acts on a vector `e` as the scalar
`-(A² + A⁻²)` and `c 1 e = -A⁻³ (ℓ e)`, then `c 0` acts on `S_n(ℓ) e`, for the Chebyshev
polynomial `S_n`, as the scalar `-(A^(2(n+1)) + A^(-2(n+1)))`. -/
theorem apply_aeval_S_of_unit (φ : K →ₐ[R] Module.End R V) (A : Rˣ) {ℓ : K} {c : ℤ → K}
    (h₁ : ∀ m, c m * ℓ = (A : R) • c (m - 1) + ((A⁻¹ : Rˣ) : R) • c (m + 1))
    (h₂ : ∀ m, ℓ * c m = (A : R) • c (m + 1) + ((A⁻¹ : Rˣ) : R) • c (m - 1)) {e : V}
    (h0 : φ (c 0) e = -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • e))
    (h1 : φ (c 1) e = -(((A⁻¹ : Rˣ) : R) ^ 3 • φ ℓ e)) (n : ℕ) :
    φ (c 0) (φ (aeval ℓ (Chebyshev.S R n)) e) =
      -((((A : R) ^ 2) ^ (n + 1) + (((A⁻¹ : Rˣ) : R) ^ 2) ^ (n + 1)) •
        φ (aeval ℓ (Chebyshev.S R n)) e) := by
  have hAB : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := Units.mul_inv A
  have hqp : (A : R) ^ 2 * ((A⁻¹ : Rˣ) : R) ^ 2 = 1 := by rw [← mul_pow, hAB, one_pow]
  have hsucc : ∀ m : ℤ, ((A ^ (m + 1) : Rˣ) : R) = ((A ^ m : Rˣ) : R) * (A : R) := fun m => by
    rw [zpow_add_one, Units.val_mul]
  have hpred : ∀ m : ℤ, ((A ^ (m - 1) : Rˣ) : R) = ((A ^ m : Rˣ) : R) * ((A⁻¹ : Rˣ) : R) :=
    fun m => by rw [zpow_sub_one, Units.val_mul]
  have key := apply_aeval_S φ hqp (ℓ := ℓ) (C := fun m : ℤ => ((A ^ m : Rˣ) : R) • c m)
    (fun m => by
      have c1 : ((A⁻¹ : Rˣ) : R) ^ 2 * (((A ^ m : Rˣ) : R) * (A : R)) =
          ((A ^ m : Rˣ) : R) * ((A⁻¹ : Rˣ) : R) := by
        linear_combination (((A ^ m : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) * hAB
      have c2 : (A : R) ^ 2 * (((A ^ m : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) =
          ((A ^ m : Rˣ) : R) * (A : R) := by
        linear_combination (((A ^ m : Rˣ) : R) * (A : R)) * hAB
      rw [smul_mul_assoc, h₁, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, hsucc,
        hpred, c1, c2, add_comm])
    (fun m => by
      rw [mul_smul_comm, h₂, smul_add, smul_smul, smul_smul, hsucc, hpred])
    (e := e)
    (by rw [zpow_zero, Units.val_one, one_smul, sq, sq, h0])
    (by
      have e3 : (A : R) * ((A⁻¹ : Rˣ) : R) ^ 3 = ((A⁻¹ : Rˣ) : R) ^ 2 := by
        linear_combination (((A⁻¹ : Rˣ) : R) ^ 2) * hAB
      rw [zpow_one, map_smul, LinearMap.smul_apply, h1, smul_neg, smul_smul, e3])
    n
  rw [zpow_zero, Units.val_one, one_smul] at key
  exact key

/-- Let an algebra act on a module and let `ψ` be a linear map on the module with
`ψ (ℓ u) = δ ψ u` for an element `ℓ` of the algebra, a scalar `δ` and every vector `u`.  Then
`ψ (P(ℓ) u) = P(δ) ψ u` for every polynomial `P`. -/
theorem map_apply_aeval {W : Type*} [AddCommGroup W] [Module R W]
    (φ : K →ₐ[R] Module.End R V) (ψ : V →ₗ[R] W) {ℓ : K} {δ : R}
    (h : ∀ u, ψ (φ ℓ u) = δ • ψ u) (P : R[X]) (u : V) :
    ψ (φ (aeval ℓ P) u) = P.eval δ • ψ u := by
  induction P using Polynomial.induction_on generalizing u with
  | C a => rw [aeval_C, AlgHom.commutes, Module.algebraMap_end_apply, map_smul, eval_C]
  | add P Q hP hQ =>
    rw [map_add, map_add, LinearMap.add_apply, map_add, hP, hQ, eval_add, add_smul]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, map_mul, Module.End.mul_apply, ih, h,
      smul_smul, eval_mul_X]

/-! ### Bilinear actions

The same statements for an action given as a bilinear map `act : K →ₗ[R] V →ₗ[R] V` with
`act (x * y) u = act x (act y u)` and `act 1 u = u`. -/

section Act

variable {act : K →ₗ[R] V →ₗ[R] V} (hmul : ∀ x y u, act (x * y) u = act x (act y u))
  (hone : ∀ u, act 1 u = u)

include hmul hone

/-- **The eigenvectors of the meridian**, for an action given as a bilinear map: if
`c m * ℓ = A c (m - 1) + A⁻¹ c (m + 1)` and `ℓ * c m = A c (m + 1) + A⁻¹ c (m - 1)` for all
integers `m`, and `c 0` acts on `e` as the scalar `-(A² + A⁻²)` and `c 1 e = -A⁻³ (ℓ e)`, then
`c 0` acts on `S_n(ℓ) e` as the scalar `-(A^(2(n+1)) + A^(-2(n+1)))`. -/
theorem act_aeval_S_of_unit (A : Rˣ) {ℓ : K} {c : ℤ → K}
    (h₁ : ∀ m, c m * ℓ = (A : R) • c (m - 1) + ((A⁻¹ : Rˣ) : R) • c (m + 1))
    (h₂ : ∀ m, ℓ * c m = (A : R) • c (m + 1) + ((A⁻¹ : Rˣ) : R) • c (m - 1)) {e : V}
    (h0 : act (c 0) e = -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • e))
    (h1 : act (c 1) e = -(((A⁻¹ : Rˣ) : R) ^ 3 • act ℓ e)) (n : ℕ) :
    act (c 0) (act (aeval ℓ (Chebyshev.S R n)) e) =
      -((((A : R) ^ 2) ^ (n + 1) + (((A⁻¹ : Rˣ) : R) ^ 2) ^ (n + 1)) •
        act (aeval ℓ (Chebyshev.S R n)) e) :=
  apply_aeval_S_of_unit
    (AlgHom.ofLinearMap act (LinearMap.ext hone) fun x y => LinearMap.ext (hmul x y)) A h₁ h₂
    h0 h1 n

/-- If an element `x` acts on a vector `w` as the scalar `μ`, then `P(x)` acts on `w` as the
scalar `P(μ)`, for every polynomial `P`. -/
theorem act_aeval_of_act_eq_smul {x : K} {w : V} {μ : R} (h : act x w = μ • w) (P : R[X]) :
    act (aeval x P) w = P.eval μ • w := by
  have key : aeval (AlgHom.ofLinearMap act (LinearMap.ext hone)
      (fun x y => LinearMap.ext (hmul x y)) x) P w = P.eval μ • w :=
    Module.End.aeval_apply_of_mem_apply_eq_smul h
  rwa [aeval_algHom_apply] at key

/-- Let `B` be a bilinear pairing and `y` a vector with `B (ℓ u) y = δ B u y` for an element
`ℓ`, a scalar `δ` and every vector `u`.  Then `B (P(ℓ) u) y = P(δ) B u y` for every polynomial
`P`. -/
theorem pairing_act_aeval {W Z : Type*} [AddCommGroup W] [Module R W] [AddCommGroup Z]
    [Module R Z] (B : V →ₗ[R] W →ₗ[R] Z) {y : W} {ℓ : K} {δ : R}
    (h : ∀ u, B (act ℓ u) y = δ • B u y) (P : R[X]) (u : V) :
    B (act (aeval ℓ P) u) y = P.eval δ • B u y :=
  map_apply_aeval
    (AlgHom.ofLinearMap act (LinearMap.ext hone) fun x y => LinearMap.ext (hmul x y))
    (B.flip y) h P u

end Act

end MeridianRecursion

end Skein
