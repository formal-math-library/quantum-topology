import Canon.SU2Rep.SymplecticVolume
import Canon.Lemmas.SU2Rep.Goldman
import Canon.Lemmas.SU2Rep.SymplecticVolume

/-!
# The Goldman pairing: twist deformations and change of standard generators

Computations with the Goldman pairing `SU2Rep.goldmanForm` of a surface group.

The first part pairs a tangent vector `u` of a special kind with an arbitrary tangent vector `v`,
and computes the determinant of a matrix of pairings in the resulting block form.  Here
`B (X, Y) = -Re tr (X Y)`.

* `SU2Rep.goldmanForm_twist`: if `u` is the derivative of the deformation multiplying each
  `ρ (a i)` on the right by a one-parameter group commuting with `ρ (b i)`, with generator
  `Z i`, then the pairing of `u` and `v` is the sum of `B (Z i, v (b i))`.
* `SU2Rep.goldmanForm_conj_handle`: in genus two, if `u` is the derivative of the deformation
  conjugating `ρ (a 0)`, `ρ (b 0)` by a one-parameter group commuting with `ρ ⁅a 0, b 0⁆`, with
  generator `Z`, then the pairing of `u` and `v` is `B (Z, v ⁅a 0, b 0⁆)`.
* `SU2Rep.re_trace_sub_smul_mul_tangent`: the form `B` of `c (U - τ)` with the tangent
  `(∂U) U⁻¹` of a family `U` in `SU(2)` is minus `c` times the derivative of the trace of `U`.
* `SU2Rep.det_of_rows_cols`: the determinant of a `6 × 6` matrix of the shape of a symplectic
  form in coordinates `(q, p)` with `ω (∂/∂pₖ, ·) = dₖ dqₖ` is `(d₀ d₁ d₂)²`.

The second part shows that for the surface group `SU2Rep.SurfaceGroup g`, presented by generators
`a i`, `b i` and the relation `⁅a 0, b 0⁆ * ⋯ * ⁅a (g - 1), b (g - 1)⁆ = 1`, the pairing does not
depend, up to sign, on the system of standard generators.  The pairing is the value of a real
2-cocycle on the chain of the Fox derivatives of the relator (`SU2Rep.foxSum`).

* `SU2Rep.TwoCocycle.exists_eq_coboundary`: a real 2-cocycle of the surface group whose Fox sum
  on the generators vanishes is a coboundary; the central extension that it defines splits by
  the universal property of the presentation.
* `SU2Rep.exists_sign_foxSum`: the Fox sums on a second system of standard generators are `±`
  the Fox sums on the generators.  They are proportional by the previous result, and the factor
  is `±1` because the second system is a basis of the first homology group, on which the cup
  product of homomorphisms to `ℤ` is the intersection form.
* `SU2Rep.exists_sign_goldmanForm`, `SU2Rep.familyDensity_eq_of_isStandardGenerators`:
  the same for the Goldman pairing of crossed homomorphisms, and the symplectic density of a
  family of representations is the same for all systems of standard generators.
* `SU2Rep.isSymplecticVolume_surfaceGroup_iff`: for the surface group, a measure is a symplectic
  volume as soon as it has the required density for the generators of the presentation.
-/

open Matrix
open scoped ContDiff

namespace SU2Rep

variable {Γ : Type*} [Group Γ]

section Crossed

variable (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)

/-- Conjugation by `ρ x` after conjugation by `ρ y` is conjugation by `ρ (x * y)`. -/
theorem conj_map_mul (x y : Γ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (ρ (x * y)).1 * X * (ρ (x * y))⁻¹.1 =
      (ρ x).1 * ((ρ y).1 * X * (ρ y)⁻¹.1) * (ρ x)⁻¹.1 := by
  rw [map_mul, _root_.mul_inv_rev]
  simp only [Submonoid.coe_mul, mul_assoc]

/-- Conjugation by `ρ x⁻¹` undoes conjugation by `ρ x`. -/
theorem conj_map_inv_conj (x : Γ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (ρ x⁻¹).1 * ((ρ x).1 * X * (ρ x)⁻¹.1) * (ρ x⁻¹)⁻¹.1 = X := by
  rw [← conj_map_mul, inv_mul_cancel, map_one]
  simp

/-- A crossed homomorphism vanishes at `1`. -/
theorem crossed_one {u : Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (hu : ∀ x y : Γ, u (x * y) = u x + (ρ x).1 * u y * (ρ x)⁻¹.1) : u 1 = 0 := by
  have h := hu 1 1
  simpa using h

/-- The value of a crossed homomorphism at an inverse. -/
theorem crossed_inv {u : Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (hu : ∀ x y : Γ, u (x * y) = u x + (ρ x).1 * u y * (ρ x)⁻¹.1) (x : Γ) :
    u x⁻¹ = -((ρ x⁻¹).1 * u x * (ρ x⁻¹)⁻¹.1) := by
  have h := hu x⁻¹ x
  rw [inv_mul_cancel, crossed_one ρ hu] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- A crossed homomorphism that vanishes at `x` vanishes at `x⁻¹`. -/
theorem crossed_inv_eq_zero {u : Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (hu : ∀ x y : Γ, u (x * y) = u x + (ρ x).1 * u y * (ρ x)⁻¹.1) {x : Γ} (hx : u x = 0) :
    u x⁻¹ = 0 := by
  rw [crossed_inv ρ hu, hx]
  simp

/-- A crossed homomorphism `u` with `u b = 0` and `u a = ρ(a) Z ρ(a)⁻¹`, where `Z` commutes with
`ρ b`, vanishes at `a * b * a⁻¹`. -/
theorem crossed_conj_eq_zero {u : Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (hu : ∀ x y : Γ, u (x * y) = u x + (ρ x).1 * u y * (ρ x)⁻¹.1) {a b : Γ}
    {Z : Matrix (Fin 2) (Fin 2) ℂ} (hb : u b = 0) (ha : u a = (ρ a).1 * Z * (ρ a)⁻¹.1)
    (hZ : (ρ b).1 * Z * (ρ b)⁻¹.1 = Z) : u (a * b * a⁻¹) = 0 := by
  rw [hu, hu, hb, crossed_inv ρ hu a, ha, conj_map_inv_conj]
  rw [mul_neg, neg_mul, conj_map_mul, hZ]
  simp

/-- A crossed homomorphism `u` with `u b = 0` and `u a = ρ(a) Z ρ(a)⁻¹`, where `Z` commutes with
`ρ b`, vanishes at the commutator `a * b * a⁻¹ * b⁻¹`. -/
theorem crossed_commutator_eq_zero {u : Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (hu : ∀ x y : Γ, u (x * y) = u x + (ρ x).1 * u y * (ρ x)⁻¹.1) {a b : Γ}
    {Z : Matrix (Fin 2) (Fin 2) ℂ} (hb : u b = 0) (ha : u a = (ρ a).1 * Z * (ρ a)⁻¹.1)
    (hZ : (ρ b).1 * Z * (ρ b)⁻¹.1 = Z) : u (a * b * a⁻¹ * b⁻¹) = 0 := by
  rw [hu, crossed_conj_eq_zero ρ hu hb ha hZ, crossed_inv_eq_zero ρ hu hb]
  simp

/-- The Goldman pairing with a twist deformation.  Let `u` be a crossed homomorphism that
vanishes at every `b i` and with `u (a i) = ρ(a i) (Z i) ρ(a i)⁻¹`, where `Z i` commutes with
`ρ (b i)`: the derivative of the deformation that multiplies `ρ (a i)` on the right by a
one-parameter group commuting with `ρ (b i)`.  Then the pairing of `u` with any function `v` is
the sum of `B (Z i, v (b i))`, with `B (X, Y) = -Re tr (X Y)`. -/
theorem goldmanForm_twist {g : ℕ} (a b : Fin g → Γ)
    {u : Γ → Matrix (Fin 2) (Fin 2) ℂ} (v : Γ → Matrix (Fin 2) (Fin 2) ℂ)
    (hu : ∀ x y : Γ, u (x * y) = u x + (ρ x).1 * u y * (ρ x)⁻¹.1)
    (Z : Fin g → Matrix (Fin 2) (Fin 2) ℂ) (hb : ∀ i, u (b i) = 0)
    (ha : ∀ i, u (a i) = (ρ (a i)).1 * Z i * (ρ (a i))⁻¹.1)
    (hZ : ∀ i, (ρ (b i)).1 * Z i * (ρ (b i))⁻¹.1 = Z i) :
    goldmanForm a b ρ u v = ∑ i, -((Z i * v (b i)).trace).re := by
  have hC : ∀ k : ℕ, k ≤ g → u (commutatorProd a b k) = 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      have : commutatorProd a b 0 = 1 := prod_take_ofFn_zero _
      rw [this, crossed_one ρ hu]
    | succ k ih =>
      intro hk
      have hk' : k < g := hk
      have h := commutatorProd_succ a b ⟨k, hk'⟩
      simp only at h
      rw [h, hu, ih hk'.le,
        crossed_commutator_eq_zero ρ hu (hb ⟨k, hk'⟩) (ha ⟨k, hk'⟩) (hZ ⟨k, hk'⟩)]
      simp
  unfold goldmanForm
  refine Finset.sum_congr rfl fun i _ => ?_
  have h0 := hC i i.2.le
  have h1 : u (commutatorProd a b i * a i * b i * (a i)⁻¹) = 0 := by
    have e : commutatorProd a b i * a i * b i * (a i)⁻¹
        = commutatorProd a b i * (a i * b i * (a i)⁻¹) := by group
    rw [e, hu, h0, crossed_conj_eq_zero ρ hu (hb i) (ha i) (hZ i)]
    simp
  have h2 : u (commutatorProd a b i * a i)
      = (ρ (commutatorProd a b i * a i)).1 * Z i * (ρ (commutatorProd a b i * a i))⁻¹.1 := by
    rw [hu, h0, ha i, conj_map_mul, zero_add]
  have h3 : u (commutatorProd a b i * (a i * b i * (a i)⁻¹ * (b i)⁻¹)) = 0 := by
    rw [hu, h0, crossed_commutator_eq_zero ρ hu (hb i) (ha i) (hZ i)]
    simp
  unfold cupForm
  rw [h0, h1, h2, h3, trace_conj_mul_conj]
  simp

/-- If `u x = Z - ρ(x) Z ρ(x)⁻¹` and `u y = Z - ρ(y) Z ρ(y)⁻¹` for a crossed homomorphism `u`,
then the same holds at `x * y`. -/
theorem crossed_sub_conj_mul {u : Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (hu : ∀ x y : Γ, u (x * y) = u x + (ρ x).1 * u y * (ρ x)⁻¹.1)
    {Z : Matrix (Fin 2) (Fin 2) ℂ} {x y : Γ} (hx : u x = Z - (ρ x).1 * Z * (ρ x)⁻¹.1)
    (hy : u y = Z - (ρ y).1 * Z * (ρ y)⁻¹.1) :
    u (x * y) = Z - (ρ (x * y)).1 * Z * (ρ (x * y))⁻¹.1 := by
  rw [hu, hx, hy, conj_map_mul, mul_sub, sub_mul]
  abel

/-- If `u x = Z - ρ(x) Z ρ(x)⁻¹` for a crossed homomorphism `u`, then the same holds at
`x⁻¹`. -/
theorem crossed_sub_conj_inv {u : Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (hu : ∀ x y : Γ, u (x * y) = u x + (ρ x).1 * u y * (ρ x)⁻¹.1)
    {Z : Matrix (Fin 2) (Fin 2) ℂ} {x : Γ} (hx : u x = Z - (ρ x).1 * Z * (ρ x)⁻¹.1) :
    u x⁻¹ = Z - (ρ x⁻¹).1 * Z * (ρ x⁻¹)⁻¹.1 := by
  rw [crossed_inv ρ hu, hx, mul_sub, sub_mul, conj_map_inv_conj]
  abel

/-- The cup product at `(x, y)` when the first function takes the value `Z - ρ(x) Z ρ(x)⁻¹` at
`x`. -/
theorem cupForm_of_sub_conj {u : Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (v : Γ → Matrix (Fin 2) (Fin 2) ℂ) {Z : Matrix (Fin 2) (Fin 2) ℂ} {x : Γ}
    (hx : u x = Z - (ρ x).1 * Z * (ρ x)⁻¹.1) (y : Γ) :
    cupForm ρ u v x y
      = -((Z * ((ρ x).1 * v y * (ρ x)⁻¹.1)).trace).re + ((Z * v y).trace).re := by
  unfold cupForm
  rw [hx, sub_mul, trace_sub, trace_conj_mul_conj, Complex.sub_re]
  ring

/-- The cup product at `(x, y)` vanishes when the first function vanishes at `x`. -/
theorem cupForm_of_eq_zero {u : Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (v : Γ → Matrix (Fin 2) (Fin 2) ℂ) {x : Γ} (hx : u x = 0) (y : Γ) :
    cupForm ρ u v x y = 0 := by
  unfold cupForm
  rw [hx]
  simp

/-- The Goldman pairing, in genus two, with the deformation that conjugates the first handle.
Let `u` be a crossed homomorphism with `u x = Z - ρ(x) Z ρ(x)⁻¹` for `x = a 0` and `x = b 0`,
and `u (a 1) = u (b 1) = 0`, where `Z` commutes with `ρ` of the commutator of `a 0` and `b 0`:
the derivative of the deformation that conjugates `ρ (a 0)` and `ρ (b 0)` by a one-parameter
group commuting with `ρ ⁅a 0, b 0⁆` and leaves `ρ (a 1)`, `ρ (b 1)` alone.  Then the pairing of
`u` with a crossed homomorphism `v` is `B (Z, v ⁅a 0, b 0⁆)`, with `B (X, Y) = -Re tr (X Y)`. -/
theorem goldmanForm_conj_handle (a b : Fin 2 → Γ)
    {u v : Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (hu : ∀ x y : Γ, u (x * y) = u x + (ρ x).1 * u y * (ρ x)⁻¹.1)
    (hv : ∀ x y : Γ, v (x * y) = v x + (ρ x).1 * v y * (ρ x)⁻¹.1)
    (Z : Matrix (Fin 2) (Fin 2) ℂ)
    (ha0 : u (a 0) = Z - (ρ (a 0)).1 * Z * (ρ (a 0))⁻¹.1)
    (hb0 : u (b 0) = Z - (ρ (b 0)).1 * Z * (ρ (b 0))⁻¹.1)
    (ha1 : u (a 1) = 0) (hb1 : u (b 1) = 0)
    (hZ : (ρ (a 0 * b 0 * (a 0)⁻¹ * (b 0)⁻¹)).1 * Z * (ρ (a 0 * b 0 * (a 0)⁻¹ * (b 0)⁻¹))⁻¹.1
      = Z) :
    goldmanForm a b ρ u v = -((Z * v (a 0 * b 0 * (a 0)⁻¹ * (b 0)⁻¹)).trace).re := by
  have hC0 : commutatorProd a b 0 = 1 := prod_take_ofFn_zero _
  have hC1 : commutatorProd a b 1 = a 0 * b 0 * (a 0)⁻¹ * (b 0)⁻¹ := by
    have h := commutatorProd_succ a b (0 : Fin 2)
    simp only [Fin.val_zero, zero_add] at h
    rw [h, hC0, one_mul]
  -- the first handle
  have hx2 : u (a 0 * b 0 * (a 0)⁻¹) = Z - (ρ (a 0 * b 0 * (a 0)⁻¹)).1 * Z
      * (ρ (a 0 * b 0 * (a 0)⁻¹))⁻¹.1 :=
    crossed_sub_conj_mul ρ hu (crossed_sub_conj_mul ρ hu ha0 hb0) (crossed_sub_conj_inv ρ hu ha0)
  have hc : u (a 0 * b 0 * (a 0)⁻¹ * (b 0)⁻¹) = Z - (ρ (a 0 * b 0 * (a 0)⁻¹ * (b 0)⁻¹)).1 * Z
      * (ρ (a 0 * b 0 * (a 0)⁻¹ * (b 0)⁻¹))⁻¹.1 :=
    crossed_sub_conj_mul ρ hu hx2 (crossed_sub_conj_inv ρ hu hb0)
  have hc0 : u (a 0 * b 0 * (a 0)⁻¹ * (b 0)⁻¹) = 0 := by rw [hc, hZ, sub_self]
  -- the value of `v` at the commutator
  have hvc : v (a 0 * b 0 * (a 0)⁻¹ * (b 0)⁻¹)
      = v (a 0) + (ρ (a 0)).1 * v (b 0) * (ρ (a 0))⁻¹.1
        - (ρ (a 0 * b 0 * (a 0)⁻¹)).1 * v (a 0) * (ρ (a 0 * b 0 * (a 0)⁻¹))⁻¹.1
        - (ρ (a 0 * b 0 * (a 0)⁻¹ * (b 0)⁻¹)).1 * v (b 0)
          * (ρ (a 0 * b 0 * (a 0)⁻¹ * (b 0)⁻¹))⁻¹.1 := by
    rw [hv (a 0 * b 0 * (a 0)⁻¹) (b 0)⁻¹, hv (a 0 * b 0) (a 0)⁻¹, hv (a 0) (b 0),
      crossed_inv ρ hv (a 0), crossed_inv ρ hv (b 0)]
    simp only [mul_neg, neg_mul, ← conj_map_mul]
    abel
  -- the second handle
  have h1 : u (a 0 * b 0 * (a 0)⁻¹ * (b 0)⁻¹ * a 1 * b 1 * (a 1)⁻¹) = 0 := by
    have e : a 0 * b 0 * (a 0)⁻¹ * (b 0)⁻¹ * a 1 * b 1 * (a 1)⁻¹
        = a 0 * b 0 * (a 0)⁻¹ * (b 0)⁻¹ * (a 1 * b 1 * (a 1)⁻¹) := by group
    rw [e, hu, hc0, crossed_conj_eq_zero ρ hu (Z := 0) hb1 (by rw [ha1]; simp) (by simp)]
    simp
  have h2 : u (a 0 * b 0 * (a 0)⁻¹ * (b 0)⁻¹ * a 1) = 0 := by
    rw [hu, hc0, ha1]
    simp
  have h3 : u (a 0 * b 0 * (a 0)⁻¹ * (b 0)⁻¹ * (a 1 * b 1 * (a 1)⁻¹ * (b 1)⁻¹)) = 0 := by
    rw [hu, hc0,
      crossed_commutator_eq_zero ρ hu (Z := 0) hb1 (by rw [ha1]; simp) (by simp)]
    simp
  unfold goldmanForm
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, hC0, hC1, one_mul]
  rw [cupForm_of_eq_zero ρ v (crossed_one ρ hu), cupForm_of_sub_conj ρ v hx2,
    cupForm_of_sub_conj ρ v ha0, cupForm_of_sub_conj ρ v hc, cupForm_of_eq_zero ρ v hc0,
    cupForm_of_eq_zero ρ v h1, cupForm_of_eq_zero ρ v h2, cupForm_of_eq_zero ρ v h3, hvc]
  simp only [mul_sub, mul_add, trace_sub, trace_add, Complex.sub_re, Complex.add_re]
  ring

end Crossed

section Derivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of a differentiable function in the direction `v`, computed along the line
through `x` with direction `v`. -/
theorem fderiv_eq_of_hasDerivAt_line {f : E → ℂ} {x v : E} {F : ℝ → ℂ} {m : ℂ}
    (hf : DifferentiableAt ℝ f x) (hF : HasDerivAt F m 0)
    (h : ∀ᶠ t in nhds (0 : ℝ), f (x + t • v) = F t) : fderiv ℝ f x v = m := by
  have h1 : HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 :=
    hf.hasFDerivAt.hasLineDerivAt v
  have h2 : HasDerivAt (fun t : ℝ => f (x + t • v)) m 0 := hF.congr_of_eventuallyEq h
  exact h1.unique h2

/-- The matrix of the derivatives of the entries of a family of matrices in the direction `v`,
computed along the line through `x` with direction `v`. -/
theorem of_fderiv_eq_of_hasDerivAt_line {U : E → Matrix (Fin 2) (Fin 2) ℂ} {x v : E}
    {F : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : ∀ p q, DifferentiableAt ℝ (fun y => U y p q) x)
    (hF : ∀ p q, HasDerivAt (fun t => F t p q) (M p q) 0)
    (h : ∀ᶠ t in nhds (0 : ℝ), U (x + t • v) = F t) :
    (Matrix.of fun p q => fderiv ℝ (fun y => U y p q) x v) = M := by
  ext p q
  rw [Matrix.of_apply]
  exact fderiv_eq_of_hasDerivAt_line (hU p q) (hF p q) (h.mono fun t ht => by rw [ht])

/-- For a family `U` of matrices of `SU(2)`, the form `B (X, Y) = -Re tr (X Y)` of the matrix
`c (U x - τ)` with the derivative of the family times its inverse is `-c` times the derivative
of the trace of the family. -/
theorem re_trace_sub_smul_mul_tangent {U : E → specialUnitaryGroup (Fin 2) ℂ} {x : E}
    (hU : ∀ p q, DifferentiableAt ℝ (fun y => (U y).1 p q) x) (e : E) (c τ : ℝ) :
    (((c • ((U x).1 - τ • (1 : Matrix (Fin 2) (Fin 2) ℂ)))
        * ((Matrix.of fun p q => fderiv ℝ (fun y => (U y).1 p q) x e) * (U x)⁻¹.1)).trace).re
      = c * (fderiv ℝ (fun y => (U y).1.trace) x e).re := by
  set DU : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun p q => fderiv ℝ (fun y => (U y).1 p q) x e
    with hDU
  have h0 : (DU * (U x)⁻¹.1).trace = 0 := ((mem_su2_iff).1 (of_fderiv_mul_inv_mem_su2 hU e)).2
  have h1 : ((U x).1 * (DU * (U x)⁻¹.1)).trace = DU.trace := by
    rw [trace_mul_comm, mul_assoc, coe_inv_mul_self, mul_one]
  have h2 : DU.trace = fderiv ℝ (fun y => (U y).1.trace) x e := by
    have e1 : (fun y => (U y).1.trace) = fun y => (U y).1 0 0 + (U y).1 1 1 := by
      funext y
      rw [trace_fin_two]
    rw [e1, trace_fin_two, fderiv_fun_add (hU 0 0) (hU 1 1)]
    rfl
  rw [smul_mul_assoc, trace_smul, sub_mul, trace_sub, smul_mul_assoc, trace_smul, one_mul, h0,
    h1, h2, smul_zero, sub_zero, Complex.real_smul, Complex.re_ofReal_mul]

end Derivative

/-- The determinant of a `6 × 6` matrix whose last three rows and last three columns are
`±` the rows and columns of a diagonal matrix: the shape of a symplectic form in coordinates
`(q, p)` with `ω (∂/∂pₖ, ·) = dₖ dqₖ`. -/
theorem det_of_rows_cols {M : Matrix (Fin 6) (Fin 6) ℝ} {d₀ d₁ d₂ : ℝ}
    (h3 : ∀ j, M 3 j = if j = 0 then d₀ else 0) (h4 : ∀ j, M 4 j = if j = 1 then d₁ else 0)
    (h5 : ∀ j, M 5 j = if j = 2 then d₂ else 0) (c3 : ∀ i, M i 3 = if i = 0 then -d₀ else 0)
    (c4 : ∀ i, M i 4 = if i = 1 then -d₁ else 0) (c5 : ∀ i, M i 5 = if i = 2 then -d₂ else 0) :
    M.det = (d₀ * d₁ * d₂) ^ 2 := by
  set σ : Equiv.Perm (Fin 6) := Equiv.swap 0 3 * Equiv.swap 1 4 * Equiv.swap 2 5 with hσ
  have hsign : Equiv.Perm.sign σ = -1 := by
    rw [hσ]
    simp [Equiv.Perm.sign_mul]
  have hdet := Matrix.det_permute σ M
  have htri : (M.submatrix σ id).IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    fin_cases i <;> fin_cases j <;> simp at hij' <;>
      simp [hσ, Equiv.swap_apply_def, h3, h4, h5, c4, c5]
  rw [Matrix.det_of_isLowerTriangular _ htri, hsign] at hdet
  simp [Fin.prod_univ_succ, hσ, Equiv.swap_apply_def, h3, h4, h5, c3, c4, c5] at hdet
  linarith

/-! ### Real 2-cocycles, central extensions and the Fox sum -/

section Cocycle

variable {Γ : Type*} [Group Γ]

/-- A real 2-cocycle of the group `Γ`, with trivial action on the coefficients: a function `f` of
two group elements with `f (y, z) + f (x, y z) = f (x y, z) + f (x, y)`. -/
structure TwoCocycle (Γ : Type*) [Group Γ] where
  /-- The function of two group elements. -/
  toFun : Γ → Γ → ℝ
  /-- The cocycle identity. -/
  cocycle : ∀ x y z : Γ, toFun y z + toFun x (y * z) = toFun (x * y) z + toFun x y

namespace TwoCocycle

variable (f : TwoCocycle Γ)

/-- A 2-cocycle is constant on the pairs `(1, y)`. -/
theorem one_left (y : Γ) : f.toFun 1 y = f.toFun 1 1 := by
  have h := f.cocycle 1 1 y
  simp only [one_mul] at h
  linarith

/-- A 2-cocycle is constant on the pairs `(x, 1)`. -/
theorem one_right (x : Γ) : f.toFun x 1 = f.toFun 1 1 := by
  have h := f.cocycle x 1 1
  simp only [mul_one] at h
  linarith

/-- The values of a 2-cocycle at `(x⁻¹, x)` and `(x, x⁻¹)` agree. -/
theorem inv_left (x : Γ) : f.toFun x⁻¹ x = f.toFun x x⁻¹ := by
  have h := f.cocycle x x⁻¹ x
  rw [inv_mul_cancel, mul_inv_cancel, f.one_right x, f.one_left x] at h
  linarith

/-- The central extension of `Γ` by `ℝ` defined by a 2-cocycle `f`: pairs `(s, x)` with the
product `(s, x) (t, y) = (s + t + f (x, y), x y)`. -/
structure Ext (f : TwoCocycle Γ) where
  /-- The component in `ℝ`. -/
  val : ℝ
  /-- The component in `Γ`. -/
  elt : Γ

namespace Ext

variable {f}

/-- The product of the central extension. -/
instance : Mul f.Ext := ⟨fun p q => ⟨p.val + q.val + f.toFun p.elt q.elt, p.elt * q.elt⟩⟩

/-- The unit of the central extension is `(-f (1, 1), 1)`. -/
instance : One f.Ext := ⟨⟨-f.toFun 1 1, 1⟩⟩

/-- The inverse in the central extension. -/
instance : Inv f.Ext := ⟨fun p => ⟨-p.val - f.toFun p.elt p.elt⁻¹ - f.toFun 1 1, p.elt⁻¹⟩⟩

/-- The component in `ℝ` of a product. -/
theorem mul_val (p q : f.Ext) : (p * q).val = p.val + q.val + f.toFun p.elt q.elt := rfl

/-- The component in `Γ` of a product. -/
theorem mul_elt (p q : f.Ext) : (p * q).elt = p.elt * q.elt := rfl

/-- The component in `ℝ` of the unit. -/
theorem one_val : (1 : f.Ext).val = -f.toFun 1 1 := rfl

/-- The component in `Γ` of the unit. -/
theorem one_elt : (1 : f.Ext).elt = 1 := rfl

/-- The component in `ℝ` of an inverse. -/
theorem inv_val (p : f.Ext) : p⁻¹.val = -p.val - f.toFun p.elt p.elt⁻¹ - f.toFun 1 1 := rfl

/-- The component in `Γ` of an inverse. -/
theorem inv_elt (p : f.Ext) : p⁻¹.elt = p.elt⁻¹ := rfl

/-- Two elements of the central extension with the same components are equal. -/
theorem ext' {p q : f.Ext} (h1 : p.val = q.val) (h2 : p.elt = q.elt) : p = q := by
  cases p
  cases q
  simp only at h1 h2
  rw [h1, h2]

/-- The central extension is a group: associativity is the cocycle identity. -/
instance : Group f.Ext :=
  Group.ofLeftAxioms
    (fun p q r => by
      apply ext'
      · simp only [mul_val, mul_elt]
        have h := f.cocycle p.elt q.elt r.elt
        linarith
      · simp only [mul_elt, mul_assoc])
    (fun p => by
      apply ext'
      · simp only [mul_val, one_val, one_elt, f.one_left p.elt]
        ring
      · simp only [mul_elt, one_elt, one_mul])
    (fun p => by
      apply ext'
      · simp only [mul_val, inv_val, inv_elt, one_val, f.inv_left]
        ring
      · simp only [mul_elt, inv_elt, one_elt, inv_mul_cancel])

/-- The projection of the central extension onto `Γ`. -/
def proj (f : TwoCocycle Γ) : f.Ext →* Γ where
  toFun p := p.elt
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Multiplying on the right by the lift `(0, x)` adds the value `f (p, x)`. -/
theorem mul_mk_zero (p : f.Ext) (x : Γ) :
    p * (⟨0, x⟩ : f.Ext) = ⟨p.val + f.toFun p.elt x, p.elt * x⟩ := by
  apply ext'
  · simp only [mul_val]
    ring
  · rfl

/-- Multiplying on the right by the inverse of the lift `(0, x)` subtracts the value
`f (p x⁻¹, x)`. -/
theorem mul_mk_zero_inv (p : f.Ext) (x : Γ) :
    p * (⟨0, x⟩ : f.Ext)⁻¹ = ⟨p.val - f.toFun (p.elt * x⁻¹) x, p.elt * x⁻¹⟩ := by
  apply ext'
  · simp only [mul_val, inv_val, inv_elt]
    have h := f.cocycle (p.elt * x⁻¹) x x⁻¹
    rw [inv_mul_cancel_right, mul_inv_cancel, f.one_right (p.elt * x⁻¹)] at h
    linarith
  · rfl

end Ext

/-- The Fox sum of a function `c` of two group elements as a sum over a range of natural
numbers, written with the partial products of commutators. -/
theorem foxSum_eq_sum_range {g : ℕ} (a b : Fin g → Γ) (c : Γ → Γ → ℝ) :
    foxSum a b c = ∑ i ∈ Finset.range g, if h : i < g then
      (c (commutatorProd a b i) (a ⟨i, h⟩)
        - c (commutatorProd a b i * a ⟨i, h⟩ * b ⟨i, h⟩ * (a ⟨i, h⟩)⁻¹) (a ⟨i, h⟩)
        + c (commutatorProd a b i * a ⟨i, h⟩) (b ⟨i, h⟩)
        - c (commutatorProd a b i * (a ⟨i, h⟩ * b ⟨i, h⟩ * (a ⟨i, h⟩)⁻¹ * (b ⟨i, h⟩)⁻¹))
          (b ⟨i, h⟩)) else 0 := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < g then
      (c (commutatorProd a b i) (a ⟨i, h⟩)
        - c (commutatorProd a b i * a ⟨i, h⟩ * b ⟨i, h⟩ * (a ⟨i, h⟩)⁻¹) (a ⟨i, h⟩)
        + c (commutatorProd a b i * a ⟨i, h⟩) (b ⟨i, h⟩)
        - c (commutatorProd a b i * (a ⟨i, h⟩ * b ⟨i, h⟩ * (a ⟨i, h⟩)⁻¹ * (b ⟨i, h⟩)⁻¹))
          (b ⟨i, h⟩)) else 0) g]
  unfold foxSum
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dif_pos i.2]
  rfl

/-- The partial products of the commutators of the lifts `(0, a i)`, `(0, b i)` in the central
extension defined by a 2-cocycle `f`: the component in `ℝ` is `-f (1, 1)` plus the partial Fox
sum of `f`. -/
theorem commutatorProd_lift {g : ℕ} (a b : Fin g → Γ) (k : ℕ) (hk : k ≤ g) :
    commutatorProd (fun i => (⟨0, a i⟩ : f.Ext)) (fun i => (⟨0, b i⟩ : f.Ext)) k
      = ⟨-f.toFun 1 1 + ∑ i ∈ Finset.range k, if h : i < g then
          (f.toFun (commutatorProd a b i) (a ⟨i, h⟩)
            - f.toFun (commutatorProd a b i * a ⟨i, h⟩ * b ⟨i, h⟩ * (a ⟨i, h⟩)⁻¹) (a ⟨i, h⟩)
            + f.toFun (commutatorProd a b i * a ⟨i, h⟩) (b ⟨i, h⟩)
            - f.toFun (commutatorProd a b i
                * (a ⟨i, h⟩ * b ⟨i, h⟩ * (a ⟨i, h⟩)⁻¹ * (b ⟨i, h⟩)⁻¹)) (b ⟨i, h⟩)) else 0,
          commutatorProd a b k⟩ := by
  induction k with
  | zero =>
    have h1 : commutatorProd (fun i => (⟨0, a i⟩ : f.Ext)) (fun i => (⟨0, b i⟩ : f.Ext)) 0 = 1 :=
      prod_take_ofFn_zero _
    have h2 : commutatorProd a b 0 = 1 := prod_take_ofFn_zero _
    rw [h1, h2, Finset.sum_range_zero, add_zero]
    rfl
  | succ k ih =>
    have hk' : k < g := hk
    have h1 := commutatorProd_succ (fun i => (⟨0, a i⟩ : f.Ext)) (fun i => (⟨0, b i⟩ : f.Ext))
      ⟨k, hk'⟩
    have h2 := commutatorProd_succ a b ⟨k, hk'⟩
    simp only at h1 h2
    rw [h1, ih hk'.le, ← mul_assoc, ← mul_assoc, ← mul_assoc, Ext.mul_mk_zero, Ext.mul_mk_zero,
      Ext.mul_mk_zero_inv, Ext.mul_mk_zero_inv, Finset.sum_range_succ, dif_pos hk', h2]
    apply Ext.ext'
    · simp only [mul_assoc]
      ring
    · simp only [mul_assoc]

/-- The value of the full product of the commutators of the lifts in the central extension. -/
theorem commutatorProd_lift_self {g : ℕ} (a b : Fin g → Γ) :
    commutatorProd (fun i => (⟨0, a i⟩ : f.Ext)) (fun i => (⟨0, b i⟩ : f.Ext)) g
      = ⟨-f.toFun 1 1 + foxSum a b f.toFun, commutatorProd a b g⟩ := by
  rw [commutatorProd_lift f a b g le_rfl, foxSum_eq_sum_range]

/-- The difference of a 2-cocycle and a multiple of another one. -/
def subSMul (f f₀ : TwoCocycle Γ) (t : ℝ) : TwoCocycle Γ where
  toFun x y := f.toFun x y + -(t * f₀.toFun x y)
  cocycle x y z := by
    have h := f.cocycle x y z
    have h₀ := f₀.cocycle x y z
    linear_combination h - t * h₀

end TwoCocycle

end Cocycle

/-! ### The surface group and its real 2-cocycles -/

section SurfaceGroup

open TwoCocycle

/-- The group with generators `a 0, …, a (g - 1), b 0, …, b (g - 1)` and the single relation
`⁅a 0, b 0⁆ * ⋯ * ⁅a (g - 1), b (g - 1)⁆ = 1`: the fundamental group of the closed orientable
surface of genus `g`. -/
abbrev SurfaceGroup (g : ℕ) : Type :=
  PresentedGroup {commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j : Fin g ⊕ Fin g))
    (fun j : Fin g => FreeGroup.of (Sum.inr j : Fin g ⊕ Fin g)) g}

variable {g : ℕ}

/-- The generators `a j` of the surface group. -/
def surfaceA (j : Fin g) : SurfaceGroup g := PresentedGroup.of (Sum.inl j)

/-- The generators `b j` of the surface group. -/
def surfaceB (j : Fin g) : SurfaceGroup g := PresentedGroup.of (Sum.inr j)

/-- The generators of the surface group satisfy its relation. -/
theorem commutatorProd_surfaceA_surfaceB :
    commutatorProd (surfaceA (g := g)) surfaceB g = 1 := by
  have h := lift_commutatorProd (Γ := SurfaceGroup g) surfaceA surfaceB g
  rw [← h]
  have h2 : (FreeGroup.lift (Sum.elim (surfaceA (g := g)) surfaceB) :
      FreeGroup (Fin g ⊕ Fin g) →* _) = QuotientGroup.mk' _ := by
    ext x
    cases x <;> rfl
  rw [h2]
  exact (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure (Set.mem_singleton _))

/-- The generators generate the surface group. -/
theorem closure_range_surfaceA_union_range_surfaceB :
    Subgroup.closure (Set.range (surfaceA (g := g)) ∪ Set.range surfaceB) = ⊤ := by
  have h := PresentedGroup.closure_range_of
    ({commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j : Fin g ⊕ Fin g))
      (fun j : Fin g => FreeGroup.of (Sum.inr j : Fin g ⊕ Fin g)) g} : Set _)
  rw [← h]
  congr 1
  ext γ
  constructor
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Sum.inl j, rfl⟩
    · exact ⟨Sum.inr j, rfl⟩
  · rintro ⟨j | j, rfl⟩
    · exact Or.inl ⟨j, rfl⟩
    · exact Or.inr ⟨j, rfl⟩

/-- The generators of the surface group are standard generators. -/
theorem isStandardGenerators_surface : IsStandardGenerators (surfaceA (g := g)) surfaceB :=
  isStandardGenerators_presentedGroup g

/-- The universal property of the surface group: elements `A j`, `B j` of a group whose
commutators have product `1` are the images of the generators under a homomorphism. -/
theorem exists_surfaceGroup_hom {H : Type*} [Group H] (A B : Fin g → H)
    (h : commutatorProd A B g = 1) :
    ∃ φ : SurfaceGroup g →* H, (∀ j, φ (surfaceA j) = A j) ∧ ∀ j, φ (surfaceB j) = B j := by
  refine ⟨PresentedGroup.toGroup (f := Sum.elim A B) (by
    intro r hr
    rw [Set.mem_singleton_iff.1 hr, lift_commutatorProd]
    exact h), fun j => ?_, fun j => ?_⟩
  · unfold surfaceA
    rw [PresentedGroup.toGroup.of]
    rfl
  · unfold surfaceB
    rw [PresentedGroup.toGroup.of]
    rfl

/-- Two homomorphisms from the surface group that agree on the generators are equal. -/
theorem surfaceGroup_hom_ext {H : Type*} [Group H] {φ ψ : SurfaceGroup g →* H}
    (ha : ∀ j, φ (surfaceA j) = ψ (surfaceA j)) (hb : ∀ j, φ (surfaceB j) = ψ (surfaceB j)) :
    φ = ψ := by
  apply PresentedGroup.ext
  rintro (j | j)
  · exact ha j
  · exact hb j

/-- A real 2-cocycle of the surface group whose Fox sum on the generators vanishes is a
coboundary: the central extension that it defines splits, by the universal property of the
surface group. -/
theorem TwoCocycle.exists_eq_coboundary (f : TwoCocycle (SurfaceGroup g))
    (hf : foxSum (surfaceA (g := g)) surfaceB f.toFun = 0) :
    ∃ h : SurfaceGroup g → ℝ, ∀ x y, f.toFun x y = h (x * y) - h x - h y := by
  have h1 : commutatorProd (fun i => (⟨0, surfaceA i⟩ : f.Ext))
      (fun i => (⟨0, surfaceB i⟩ : f.Ext)) g = 1 := by
    rw [f.commutatorProd_lift_self, hf, add_zero, commutatorProd_surfaceA_surfaceB]
    rfl
  obtain ⟨φ, hA, hB⟩ := exists_surfaceGroup_hom _ _ h1
  have h2 : (Ext.proj f).comp φ = MonoidHom.id _ :=
    surfaceGroup_hom_ext (fun j => by simp [hA, Ext.proj]) (fun j => by simp [hB, Ext.proj])
  have h3 : ∀ x, (φ x).elt = x := fun x => congrArg (fun ψ : SurfaceGroup g →* _ => ψ x) h2
  refine ⟨fun x => (φ x).val, fun x y => ?_⟩
  have h4 := congrArg Ext.val (map_mul φ x y)
  rw [Ext.mul_val, h3, h3] at h4
  linarith

/-- The Fox sums of the real 2-cocycles of the surface group on two systems of standard
generators are proportional: for elements `a' j`, `b' j` whose commutators have product `1`, the
Fox sum on `a'`, `b'` is a fixed multiple of the Fox sum on the generators. -/
theorem foxSum_eq_mul_foxSum (a' b' : Fin g → SurfaceGroup g)
    (h' : commutatorProd a' b' g = 1) (f f₀ : TwoCocycle (SurfaceGroup g))
    (h₀ : foxSum (surfaceA (g := g)) surfaceB f₀.toFun ≠ 0) :
    foxSum a' b' f.toFun = foxSum a' b' f₀.toFun / foxSum surfaceA surfaceB f₀.toFun
      * foxSum surfaceA surfaceB f.toFun := by
  set t : ℝ := foxSum surfaceA surfaceB f.toFun / foxSum surfaceA surfaceB f₀.toFun with ht
  have e : ∀ a b : Fin g → SurfaceGroup g, foxSum a b (f.subSMul f₀ t).toFun
      = foxSum a b f.toFun - t * foxSum a b f₀.toFun := by
    intro a b
    have := foxSum_add a b f.toFun (fun x y => -(t * f₀.toFun x y))
    rw [foxSum_neg, foxSum_smul] at this
    rw [sub_eq_add_neg, ← this]
    rfl
  have h1 : foxSum surfaceA surfaceB (f.subSMul f₀ t).toFun = 0 := by
    rw [e, ht]
    field_simp
    ring
  obtain ⟨h, hh⟩ := (f.subSMul f₀ t).exists_eq_coboundary h1
  have h2 : foxSum a' b' (f.subSMul f₀ t).toFun = 0 := by
    rw [foxSum_congr a' b' hh, foxSum_coboundary, ← prod_take_ofFn_self]
    have : ((List.ofFn fun j : Fin g => a' j * b' j * (a' j)⁻¹ * (b' j)⁻¹).take g).prod = 1 := h'
    rw [this, sub_self]
  rw [e] at h2
  rw [ht] at h2
  field_simp
  field_simp at h2
  linarith

/-! ### The sign of a change of standard generators -/

/-- The cup product of two homomorphisms to `ℤ`, as a real 2-cocycle:
`(x, y) ↦ α (x) β (y)`. -/
def TwoCocycle.cup {Γ : Type*} [Group Γ] (α β : Γ →* Multiplicative ℤ) : TwoCocycle Γ where
  toFun x y := ((α x).toAdd : ℝ) * ((β y).toAdd : ℝ)
  cocycle x y z := by
    simp only [map_mul, toAdd_mul, Int.cast_add]
    ring

/-- The Fox sum of the cup product of two homomorphisms to `ℤ` is the intersection form
`∑ᵢ α (aᵢ) β (bᵢ) - α (bᵢ) β (aᵢ)`. -/
theorem foxSum_cup {Γ : Type*} [Group Γ] (a b : Fin g → Γ) (α β : Γ →* Multiplicative ℤ) :
    foxSum a b (TwoCocycle.cup α β).toFun = ∑ i : Fin g,
      (((α (a i)).toAdd : ℝ) * ((β (b i)).toAdd : ℝ)
        - ((α (b i)).toAdd : ℝ) * ((β (a i)).toAdd : ℝ)) := by
  unfold foxSum
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [TwoCocycle.cup, map_mul, map_inv, toAdd_mul, toAdd_inv, Int.cast_add, Int.cast_neg]
  ring

/-- The homomorphisms of the surface group to `ℤ` dual to the generators. -/
theorem exists_dualHom (k : Fin g ⊕ Fin g) : ∃ α : SurfaceGroup g →* Multiplicative ℤ,
    (∀ j, α (surfaceA j) = Multiplicative.ofAdd (if k = Sum.inl j then 1 else 0)) ∧
      ∀ j, α (surfaceB j) = Multiplicative.ofAdd (if k = Sum.inr j then 1 else 0) :=
  exists_surfaceGroup_hom _ _ (commutatorProd_eq_one_of_commute _ _ (fun _ => mul_comm _ _) g)

/-- The entries of `A J Aᵀ`, for the standard skew-symmetric matrix `J`. -/
theorem mul_J_mul_transpose_apply (A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ)
    (k l : Fin g ⊕ Fin g) :
    (A * Matrix.J (Fin g) ℝ * Aᵀ) k l
      = ∑ i : Fin g, (A k (Sum.inr i) * A l (Sum.inl i) - A k (Sum.inl i) * A l (Sum.inr i)) := by
  have h1 : ∀ j : Fin g, (A * Matrix.J (Fin g) ℝ) k (Sum.inl j) = A k (Sum.inr j) := by
    intro j
    simp [Matrix.mul_apply, Matrix.J, Fintype.sum_sum_type, Matrix.one_apply]
  have h2 : ∀ j : Fin g, (A * Matrix.J (Fin g) ℝ) k (Sum.inr j) = -A k (Sum.inl j) := by
    intro j
    simp [Matrix.mul_apply, Matrix.J, Fintype.sum_sum_type, Matrix.one_apply]
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [h1, h2, Matrix.transpose_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The Fox sums of the real 2-cocycles of the surface group on any system of standard
generators and on the generators of the presentation agree up to a sign that depends only on
the system: the fundamental class of the surface group is determined up to sign. -/
theorem exists_sign_foxSum (a' b' : Fin g → SurfaceGroup g) (h' : IsStandardGenerators a' b') :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ f : TwoCocycle (SurfaceGroup g),
      foxSum a' b' f.toFun = ε * foxSum surfaceA surfaceB f.toFun := by
  rcases Nat.eq_zero_or_pos g with hg | hg
  · subst hg
    exact ⟨1, Or.inl rfl, fun f => by simp [foxSum]⟩
  choose α hαA hαB using exists_dualHom (g := g)
  -- the matrix of the new generators in the first homology group
  set M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
    fun k l => (α k (Sum.elim a' b' l)).toAdd with hM
  -- it is invertible over the integers, since the new generators generate
  have hspan : ∀ γ : SurfaceGroup g, ∃ n : Fin g ⊕ Fin g → ℤ,
      ∀ k, (α k γ).toAdd = ∑ l, M k l * n l := by
    intro γ
    have hγ : γ ∈ Subgroup.closure (Set.range a' ∪ Set.range b') := by
      rw [h'.closure_eq_top]
      trivial
    induction hγ using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact ⟨Pi.single (Sum.inl j) 1, fun k => by simp [hM, Pi.single_apply]⟩
      · exact ⟨Pi.single (Sum.inr j) 1, fun k => by simp [hM, Pi.single_apply]⟩
    | one => exact ⟨0, fun k => by simp⟩
    | mul x y _ _ hx hy =>
      obtain ⟨n₁, h₁⟩ := hx
      obtain ⟨n₂, h₂⟩ := hy
      refine ⟨n₁ + n₂, fun k => ?_⟩
      rw [map_mul, toAdd_mul, h₁, h₂, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [mul_add]
    | inv x _ hx =>
      obtain ⟨n, h⟩ := hx
      refine ⟨-n, fun k => ?_⟩
      rw [map_inv, toAdd_inv, h, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp
  choose n hn using fun l : Fin g ⊕ Fin g => hspan (Sum.elim surfaceA surfaceB l)
  have hMN : M * (Matrix.of fun m l => n l m) = 1 := by
    ext k l
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply]
    rw [← hn l k]
    cases l with
    | inl j =>
      simp only [Sum.elim_inl, hαA, toAdd_ofAdd, Matrix.one_apply]
    | inr j =>
      simp only [Sum.elim_inr, hαB, toAdd_ofAdd, Matrix.one_apply]
  have hdet : M.det = 1 ∨ M.det = -1 := by
    have h := congrArg Matrix.det hMN
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact Int.eq_one_or_neg_one_of_mul_eq_one h
  -- the factor of proportionality, computed on a cup product
  set f₀ : TwoCocycle (SurfaceGroup g) :=
    TwoCocycle.cup (α (Sum.inl ⟨0, hg⟩)) (α (Sum.inr ⟨0, hg⟩)) with hf₀
  have hS : ∀ k l : Fin g ⊕ Fin g,
      foxSum surfaceA surfaceB (TwoCocycle.cup (α k) (α l)).toFun
        = -(Matrix.J (Fin g) ℝ) k l := by
    intro k l
    rw [foxSum_cup]
    simp only [hαA, hαB, toAdd_ofAdd]
    rcases k with p | p <;> rcases l with q | q <;>
      simp [Matrix.J, Matrix.one_apply, Finset.sum_ite_eq, eq_comm]
  have h₀ : foxSum surfaceA surfaceB f₀.toFun = 1 := by
    rw [hf₀, hS]
    simp [Matrix.J]
  set ε : ℝ := foxSum a' b' f₀.toFun with hε
  have hprop : ∀ f : TwoCocycle (SurfaceGroup g),
      foxSum a' b' f.toFun = ε * foxSum surfaceA surfaceB f.toFun := by
    intro f
    have h := foxSum_eq_mul_foxSum a' b' h'.commutatorProd_eq_one f f₀ (by rw [h₀]; exact one_ne_zero)
    rw [h₀, div_one] at h
    exact h
  refine ⟨ε, ?_, hprop⟩
  -- the matrix identity `M J Mᵀ = ε J`
  set MR : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ := (Int.castRingHom ℝ).mapMatrix M with hMR
  have hMRapp : ∀ k l, MR k l = ((α k (Sum.elim a' b' l)).toAdd : ℝ) := fun k l => rfl
  have hJ : MR * Matrix.J (Fin g) ℝ * MRᵀ = ε • Matrix.J (Fin g) ℝ := by
    ext k l
    have h1 := hprop (TwoCocycle.cup (α k) (α l))
    rw [hS, foxSum_cup] at h1
    rw [mul_J_mul_transpose_apply, Matrix.smul_apply, smul_eq_mul]
    have h2 : ∑ i : Fin g, (MR k (Sum.inr i) * MR l (Sum.inl i)
        - MR k (Sum.inl i) * MR l (Sum.inr i))
        = -∑ i : Fin g, (((α k (a' i)).toAdd : ℝ) * ((α l (b' i)).toAdd : ℝ)
          - ((α k (b' i)).toAdd : ℝ) * ((α l (a' i)).toAdd : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hMRapp, Sum.elim_inl, Sum.elim_inr]
      ring
    rw [h2, h1]
    ring
  have hdetR : MR.det * MR.det = 1 := by
    rw [hMR, ← RingHom.map_det]
    rcases hdet with h | h <;> rw [h] <;> simp
  have hdJ := Matrix.J_det_mul_J_det (Fin g) ℝ
  have hJ0 : (Matrix.J (Fin g) ℝ).det ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdJ
    exact zero_ne_one hdJ
  have h3 := congrArg Matrix.det hJ
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul] at h3
  have h4 : ε ^ Fintype.card (Fin g ⊕ Fin g) = 1 := by
    have : (Matrix.J (Fin g) ℝ).det * (MR.det * MR.det)
        = ε ^ Fintype.card (Fin g ⊕ Fin g) * (Matrix.J (Fin g) ℝ).det := by
      linear_combination h3
    rw [hdetR, mul_one] at this
    exact (mul_right_cancel₀ hJ0 (by rw [one_mul]; exact this)).symm
  have h5 : |ε| = 1 := by
    have h6 : |ε| ^ Fintype.card (Fin g ⊕ Fin g) = 1 := by rw [← abs_pow, h4, abs_one]
    refine (pow_eq_one_iff_of_nonneg (abs_nonneg ε) ?_).1 h6
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  exact (abs_eq zero_le_one).1 h5

/-! ### The Goldman pairing and the symplectic density -/

/-- The cup product of two crossed homomorphisms into `2 × 2` matrices, twisted by `Ad ρ` and
followed by the form `B (X, Y) = -Re tr (X Y)`, is a real 2-cocycle. -/
def TwoCocycle.ofCupForm {Γ : Type*} [Group Γ] (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)
    {u v : Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (hu : ∀ x y : Γ, u (x * y) = u x + (ρ x).1 * u y * (ρ x)⁻¹.1)
    (hv : ∀ x y : Γ, v (x * y) = v x + (ρ x).1 * v y * (ρ x)⁻¹.1) : TwoCocycle Γ where
  toFun := cupForm ρ u v
  cocycle x y z := by
    unfold cupForm
    rw [hu x y, hv y z, conj_map_mul, add_mul, trace_add, trace_conj_mul_conj, mul_add, add_mul,
      mul_add, trace_add]
    simp only [Complex.add_re]
    ring

/-- The Goldman pairings of crossed homomorphisms of the surface group formed with any system of
standard generators and with the generators of the presentation agree up to a sign that depends
only on the system. -/
theorem exists_sign_goldmanForm (a' b' : Fin g → SurfaceGroup g)
    (h' : IsStandardGenerators a' b') :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ (ρ : SurfaceGroup g →* specialUnitaryGroup (Fin 2) ℂ)
        (u v : SurfaceGroup g → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ x y, u (x * y) = u x + (ρ x).1 * u y * (ρ x)⁻¹.1) →
        (∀ x y, v (x * y) = v x + (ρ x).1 * v y * (ρ x)⁻¹.1) →
        goldmanForm a' b' ρ u v = ε * goldmanForm surfaceA surfaceB ρ u v := by
  obtain ⟨ε, hε, h⟩ := exists_sign_foxSum a' b' h'
  exact ⟨ε, hε, fun ρ u v hu hv => h (TwoCocycle.ofCupForm ρ hu hv)⟩

/-- The symplectic density of a family of representations of the surface group does not depend
on the system of standard generators, at a parameter where the matrix entries of the family are
differentiable. -/
theorem familyDensity_eq_of_isStandardGenerators {n : ℕ} (a' b' : Fin g → SurfaceGroup g)
    (h' : IsStandardGenerators a' b')
    (ρ : EuclideanSpace ℝ (Fin n) → SurfaceGroup g →* specialUnitaryGroup (Fin 2) ℂ)
    {x : EuclideanSpace ℝ (Fin n)}
    (hρ : ∀ (γ : SurfaceGroup g) (p q : Fin 2), DifferentiableAt ℝ (fun y => (ρ y γ).1 p q) x) :
    familyDensity a' b' ρ x = familyDensity surfaceA surfaceB ρ x := by
  obtain ⟨ε, hε, h⟩ := exists_sign_goldmanForm a' b' h'
  have hc : ∀ i : Fin n, ∀ γ δ : SurfaceGroup g,
      tangentCocycle ρ x i (γ * δ) = tangentCocycle ρ x i γ
        + (ρ x γ).1 * tangentCocycle ρ x i δ * (ρ x γ)⁻¹.1 :=
    fun i γ δ => of_fderiv_map_mul_inv ρ hρ _ γ δ
  have hm : (Matrix.of fun i j : Fin n => goldmanForm a' b' (ρ x) (tangentCocycle ρ x i)
        (tangentCocycle ρ x j))
      = ε • Matrix.of fun i j : Fin n => goldmanForm surfaceA surfaceB (ρ x)
        (tangentCocycle ρ x i) (tangentCocycle ρ x j) := by
    ext i j
    rw [Matrix.smul_apply, Matrix.of_apply, Matrix.of_apply, smul_eq_mul]
    exact h (ρ x) _ _ (hc i) (hc j)
  unfold familyDensity
  rw [hm, Matrix.det_smul, abs_mul, abs_pow]
  rcases hε with h1 | h1 <;> rw [h1] <;> simp

/-- For the surface group, a measure is a symplectic volume as soon as it has the required
density for the generators of the presentation: the condition for the other systems of standard
generators follows. -/
theorem isSymplecticVolume_surfaceGroup_iff [MeasurableSpace ↥(irreducibleLocus (SurfaceGroup g))]
    [BorelSpace ↥(irreducibleLocus (SurfaceGroup g))]
    (ν : MeasureTheory.Measure ↥(irreducibleLocus (SurfaceGroup g))) :
    IsSymplecticVolume g ν ↔
      ∀ (V : Set (EuclideanSpace ℝ (Fin (6 * g - 6))))
        (ρ : EuclideanSpace ℝ (Fin (6 * g - 6)) → SurfaceGroup g →*
          specialUnitaryGroup (Fin 2) ℂ),
        IsOpen V →
        (∀ (γ : SurfaceGroup g) (p q : Fin 2), ContDiffOn ℝ ∞ (fun x => (ρ x γ).1 p q) V) →
        (∀ x ∈ V, IsIrreducible (ρ x)) →
        Set.InjOn (fun x => RepSpace.mk (ρ x)) V →
        ∀ W : Set (EuclideanSpace ℝ (Fin (6 * g - 6))), W ⊆ V → MeasurableSet W →
          ν {c | ∃ x ∈ W, (c : RepSpace (SurfaceGroup g)) = RepSpace.mk (ρ x)} =
            ∫⁻ x in W, ENNReal.ofReal (familyDensity surfaceA surfaceB ρ x) := by
  rw [isSymplecticVolume_iff]
  constructor
  · intro h
    exact h.2 surfaceA surfaceB isStandardGenerators_surface
  · intro h
    refine ⟨⟨surfaceA, surfaceB, isStandardGenerators_surface⟩, ?_⟩
    intro a b hab V ρ hV hs hi hinj W hW hm
    rw [h V ρ hV hs hi hinj W hW hm]
    refine MeasureTheory.setLIntegral_congr_fun hm fun x hx => ?_
    rw [familyDensity_eq_of_isStandardGenerators a b hab ρ fun γ p q =>
      ((hs γ p q).contDiffAt (hV.mem_nhds (hW hx))).differentiableAt (by simp)]

end SurfaceGroup

end SU2Rep
