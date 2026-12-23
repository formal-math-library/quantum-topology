import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Finsupp.Weight
import Mathlib.RingTheory.TensorProduct.Maps
import Canon.Lemmas.Soergel.TwistedRing
import Canon.Soergel.ExtensionPiece

/-!
# Operators on a module with polynomial coefficients

For a module `V` and polynomial variables indexed by `ι`, operators on `k[y] ⊗ V`: multiplication
by a variable, the partial derivatives, the operators of `V`, the differential `d + ∑ y ξ` and
the operators `∑ g ∂/∂y + u`.

## Main definitions

* `Soergel.coeffMulX`, `Soergel.coeffDeriv`, `Soergel.scalarEnd`.
* `Soergel.extensionDifferential`, `Soergel.extensionClass`.
-/

open TensorProduct

noncomputable section

namespace Soergel

variable {k : Type} [CommRing k] {ι : Type} {V : Type} [AddCommGroup V] [Module k V]

/-- An operator of `V` acting on `k[y] ⊗ V`. -/
def scalarEnd (ι : Type) : Module.End k V →ₐ[k] Module.End k (MvPolynomial ι k ⊗[k] V) :=
  Module.End.lTensorAlgHom k V (MvPolynomial ι k)

/-- An operator of the polynomial ring acting on `k[y] ⊗ V`. -/
def coeffEnd (V : Type) [AddCommGroup V] [Module k V] :
    Module.End k (MvPolynomial ι k) →ₐ[k] Module.End k (MvPolynomial ι k ⊗[k] V) :=
  Module.End.rTensorAlgHom k (MvPolynomial ι k) V

/-- Multiplication of the coefficients by a variable. -/
def coeffMulX (V : Type) [AddCommGroup V] [Module k V] (c : ι) :
    Module.End k (MvPolynomial ι k ⊗[k] V) :=
  coeffEnd V (LinearMap.mulLeft k (MvPolynomial.X c))

/-- The partial derivative of the coefficients by a variable. -/
def coeffDeriv (V : Type) [AddCommGroup V] [Module k V] (c : ι) :
    Module.End k (MvPolynomial ι k ⊗[k] V) :=
  coeffEnd V (MvPolynomial.pderiv c).toLinearMap

theorem scalarEnd_tmul (f : Module.End k V) (p : MvPolynomial ι k) (v : V) :
    scalarEnd ι f (p ⊗ₜ[k] v) = p ⊗ₜ[k] f v :=
  rfl

theorem coeffEnd_tmul (g : Module.End k (MvPolynomial ι k)) (p : MvPolynomial ι k) (v : V) :
    coeffEnd V g (p ⊗ₜ[k] v) = g p ⊗ₜ[k] v :=
  rfl

theorem commute_coeffEnd_scalarEnd (g : Module.End k (MvPolynomial ι k)) (f : Module.End k V) :
    Commute (coeffEnd V g) (scalarEnd ι f) :=
  TensorProduct.ext' fun _ _ => rfl

theorem commute_coeffMulX (c c' : ι) : Commute (coeffMulX (k := k) V c) (coeffMulX V c') :=
  Commute.map (LinearMap.ext fun p => by simp [mul_left_comm]) (coeffEnd V)

theorem commute_coeffDeriv (c c' : ι) : Commute (coeffDeriv (k := k) V c) (coeffDeriv V c') := by
  classical
  refine Commute.map (f := coeffEnd V) (LinearMap.ext fun p => ?_)
  simp only [Module.End.mul_apply, Derivation.coeFn_coe]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [MvPolynomial.pderiv_mul, map_add, hp, MvPolynomial.pderiv_X, Pi.single_apply]
    split_ifs <;> simp [add_comm, add_left_comm]

/-- The commutator of a derivative with a multiplication by a variable. -/
theorem coeffDeriv_mul_coeffMulX [DecidableEq ι] (c c' : ι) :
    coeffDeriv (k := k) V c * coeffMulX V c' =
      coeffMulX V c' * coeffDeriv V c + if c = c' then 1 else 0 := by
  rw [coeffDeriv, coeffMulX, ← map_mul, ← map_mul,
    show (if c = c' then 1 else 0 : Module.End k (MvPolynomial ι k ⊗[k] V)) =
      coeffEnd V (if c = c' then 1 else 0) by split_ifs <;> simp, ← map_add]
  congr 1
  refine LinearMap.ext fun p => ?_
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.mulLeft_apply,
    Derivation.coeFn_coe, MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_X, Pi.single_apply]
  rcases eq_or_ne c c' with rfl | h
  · simp [add_comm]
  · simp [h, h.symm]

variable {κ : Type} [Fintype κ]

/-- The differential `d + ∑ i, y (c i) ξ i`. -/
def extensionDifferential (c : κ → ι) (d : Module.End k V) (ξ : κ → Module.End k V) :
    Module.End k (MvPolynomial ι k ⊗[k] V) :=
  scalarEnd ι d + ∑ i, coeffMulX V (c i) * scalarEnd ι (ξ i)

/-- The operator `∑ i, g i ∂/∂y (c i) + u`. -/
def extensionClass (c : κ → ι) (g : κ → Module.End k V) (u : Module.End k V) :
    Module.End k (MvPolynomial ι k ⊗[k] V) :=
  (∑ i, coeffDeriv V (c i) * scalarEnd ι (g i)) + scalarEnd ι u

theorem commute_coeffMulX_extensionDifferential (a : ι) (c : κ → ι) (d : Module.End k V)
    (ξ : κ → Module.End k V) : Commute (coeffMulX V a) (extensionDifferential c d ξ) :=
  (commute_coeffEnd_scalarEnd _ _).add_right (Commute.sum_right _ _ _ fun _ _ =>
    (commute_coeffMulX a _).mul_right (commute_coeffEnd_scalarEnd _ _))

theorem commute_scalarEnd_extensionDifferential {f d : Module.End k V} {ξ : κ → Module.End k V}
    (hd : Commute f d) (hξ : ∀ i, Commute f (ξ i)) (c : κ → ι) :
    Commute (scalarEnd ι f) (extensionDifferential c d ξ) :=
  (hd.map _).add_right (Commute.sum_right _ _ _ fun i _ =>
    (commute_coeffEnd_scalarEnd _ f).symm.mul_right ((hξ i).map _))

section Ring

variable {A : Type*} [Ring A]

omit [Fintype κ] in
theorem sum_anticomm_sq (s : Finset κ) (a : κ → A) (hsq : ∀ i, a i * a i = 0)
    (hanti : ∀ i j, a i * a j = -(a j * a i)) :
    (∑ i ∈ s, a i) * (∑ i ∈ s, a i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, mul_add, add_mul, add_mul, hsq, ih, zero_add, add_zero,
      Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ => by rw [hanti j b, neg_add_cancel]

/-- The square of `d + ∑ X ξ` for central-like `X`. -/
theorem add_sum_mul_self (X ξ r : κ → A) (d : A) (hdd : d * d = 0) (hsq : ∀ i, ξ i * ξ i = 0)
    (hanti : ∀ i j, ξ i * ξ j = -(ξ j * ξ i)) (hdξ : ∀ i, d * ξ i + ξ i * d = r i)
    (hX : ∀ i j, Commute (X i) (X j)) (hd : ∀ i, Commute (X i) d)
    (hξ : ∀ i j, Commute (X i) (ξ j)) :
    (d + ∑ i, X i * ξ i) * (d + ∑ i, X i * ξ i) = ∑ i, X i * r i := by
  rw [mul_add, add_mul, add_mul, hdd, zero_add,
    sum_anticomm_sq Finset.univ (fun i => X i * ξ i) (fun i => ?_) (fun i j => ?_), add_zero,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc d, ← (hd i).eq, mul_assoc, mul_assoc, ← mul_add, add_comm, hdξ]
  · rw [(hξ i i).symm.mul_mul_mul_comm, hsq, mul_zero]
  · rw [(hξ j i).symm.mul_mul_mul_comm, (hξ i j).symm.mul_mul_mul_comm, hanti i j, mul_neg,
      (hX i j).eq]

/-- `∑ P g + u` commutes with `d + ∑ X ξ` when the commutators of the `P` with the `X` are
scalars `e` and the commutator of `d` with `u` is `∑ e g ξ`. -/
theorem commute_sum_add_sum (P X g ξ : κ → A) (d u : A) (e : κ → κ → A)
    (hPX : ∀ i j, P i * X j = X j * P i + e i j)
    (hPd : ∀ i, Commute (P i) d) (hPξ : ∀ i j, Commute (P i) (ξ j))
    (hXu : ∀ j, Commute (X j) u) (hXg : ∀ i j, Commute (X j) (g i))
    (hgd : ∀ i, Commute (g i) d) (hgξ : ∀ i j, Commute (g i) (ξ j))
    (huξ : ∀ j, Commute u (ξ j))
    (hdu : d * u - u * d = ∑ i, ∑ j, e i j * (g i * ξ j)) :
    Commute ((∑ i, P i * g i) + u) (d + ∑ j, X j * ξ j) := by
  have h1 : ∀ i, P i * g i * d = d * (P i * g i) := fun i =>
    ((hPd i).mul_left (hgd i)).eq
  have h2 : ∀ j, u * (X j * ξ j) = X j * ξ j * u := fun j =>
    ((hXu j).symm.mul_right (huξ j)).eq
  have h3 : ∀ i j, P i * g i * (X j * ξ j) - X j * ξ j * (P i * g i) = e i j * (g i * ξ j) := by
    intro i j
    rw [(hXg i j).symm.mul_mul_mul_comm, (hPξ i j).symm.mul_mul_mul_comm, ← (hgξ i j).eq, hPX,
      add_mul, add_sub_cancel_left]
  have key : ((∑ i, P i * g i) + u) * (d + ∑ j, X j * ξ j) -
      (d + ∑ j, X j * ξ j) * ((∑ i, P i * g i) + u) =
      (((∑ i, P i * g i) * (∑ j, X j * ξ j) - (∑ j, X j * ξ j) * ∑ i, P i * g i) -
        (d * u - u * d)) + (((∑ i, P i * g i) * d - d * ∑ i, P i * g i) +
        (u * (∑ j, X j * ξ j) - (∑ j, X j * ξ j) * u)) := by
    noncomm_ring
  rw [commute_iff_eq, ← sub_eq_zero, key, hdu, Finset.sum_mul _ _ d, Finset.mul_sum _ _ d,
    Finset.sum_mul _ _ u, Finset.mul_sum _ _ u]
  simp only [h1, h2, sub_self, add_zero]
  rw [sub_eq_zero, Finset.sum_mul_sum, Finset.sum_mul_sum,
    Finset.sum_comm (f := fun j i => X j * ξ j * (P i * g i)), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => h3 i j

end Ring

/-- The curvature of `d + ∑ y ξ`. -/
theorem extensionDifferential_mul_self {σ : Equiv.Perm κ} {x y : κ → Module.End k V}
    {d : Module.End k V} {ξ : κ → Module.End k V} {u : ℕ → Module.End k V}
    {N : ℕ∞} (h : IsTwistedAction σ x y d ξ u (fun _ => ⊤) N) (c : κ → ι) :
    extensionDifferential c d ξ * extensionDifferential c d ξ =
      ∑ i, coeffMulX V (c i) * scalarEnd ι (x i - y (σ i)) := by
  exact add_sum_mul_self (fun i => coeffMulX V (c i)) (fun i => scalarEnd ι (ξ i))
    (fun i => scalarEnd ι (x i - y (σ i))) (scalarEnd ι d) (by rw [← map_mul, h.d_d, map_zero])
    (fun i => by rw [← map_mul, h.ξ_sq, map_zero])
    (fun i j => by rw [← map_mul, ← map_mul, h.ξ_ξ i j, map_neg])
    (fun i => by rw [← map_mul, ← map_mul, ← map_add, h.d_ξ])
    (fun i j => commute_coeffMulX _ _) (fun i => commute_coeffEnd_scalarEnd _ _)
    (fun i j => commute_coeffEnd_scalarEnd _ _)

/-- `∑ g ∂/∂y + u` commutes with `d + ∑ y ξ` when the commutator of `d` with `u` is
`∑ g ξ`. -/
theorem commute_extensionClass_extensionDifferential (c : κ → ι) {d u : Module.End k V}
    {g ξ : κ → Module.End k V} (hgd : ∀ i, Commute (g i) d) (hgξ : ∀ i j, Commute (g i) (ξ j))
    (huξ : ∀ i, Commute u (ξ i)) [DecidableEq ι]
    (hdu : d * u - u * d = ∑ i, ∑ j, if c i = c j then g i * ξ j else 0) :
    Commute (extensionClass c g u) (extensionDifferential c d ξ) := by
  have hc : ∀ (q : Module.End k (MvPolynomial ι k)) (f : Module.End k V),
      Commute (coeffEnd V q) (scalarEnd ι f) := commute_coeffEnd_scalarEnd
  refine commute_sum_add_sum (fun i => coeffDeriv V (c i)) (fun j => coeffMulX V (c j))
    (fun i => scalarEnd ι (g i)) (fun j => scalarEnd ι (ξ j)) (scalarEnd ι d) (scalarEnd ι u)
    (fun i j => if c i = c j then 1 else 0) (fun i j => coeffDeriv_mul_coeffMulX _ _)
    (fun i => hc _ _) (fun i j => hc _ _) (fun j => hc _ _) (fun i j => hc _ _)
    (fun i => (hgd i).map _) (fun i j => (hgξ i j).map _) (fun j => (huξ j).map _) ?_
  have := congrArg (scalarEnd ι) hdu
  simp only [map_sub, map_mul, map_sum, apply_ite (scalarEnd ι), map_zero] at this
  simp only [ite_mul, one_mul, zero_mul]
  exact this

theorem monomial_tmul_mem_extensionPiece {P : ℤ → ℤ → Submodule k V} {a b : ℤ} (m : ι →₀ ℕ)
    {v : V} (hv : v ∈ P (a + 2 * m.degree) (b - 2 * m.degree)) :
    MvPolynomial.monomial m (1 : k) ⊗ₜ[k] v ∈ extensionPiece P a b :=
  Submodule.subset_span ⟨m, v, hv, rfl⟩

theorem scalarEnd_mem_extensionPiece {P : ℤ → ℤ → Submodule k V} {f : Module.End k V} {p q : ℤ}
    (hf : ∀ a b v, v ∈ P a b → f v ∈ P (a + p) (b + q)) {a b : ℤ}
    {t : MvPolynomial ι k ⊗[k] V} (ht : t ∈ extensionPiece P a b) :
    scalarEnd ι f t ∈ extensionPiece P (a + p) (b + q) := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨m, v, hv, rfl⟩ := ht
    rw [scalarEnd_tmul]
    refine monomial_tmul_mem_extensionPiece m ?_
    have := hf _ _ v hv
    rwa [add_right_comm, add_sub_right_comm]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

theorem coeffMulX_mem_extensionPiece {P : ℤ → ℤ → Submodule k V} (c : ι) {a b : ℤ}
    {t : MvPolynomial ι k ⊗[k] V} (ht : t ∈ extensionPiece P a b) :
    coeffMulX V c t ∈ extensionPiece P (a - 2) (b + 2) := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨m, v, hv, rfl⟩ := ht
    rw [coeffMulX, coeffEnd_tmul, LinearMap.mulLeft_apply, MvPolynomial.X,
      MvPolynomial.monomial_mul, one_mul]
    refine monomial_tmul_mem_extensionPiece _ ?_
    rw [map_add, Finsupp.degree_single]
    push_cast
    rwa [show a - 2 + 2 * (1 + (m.degree : ℤ)) = a + 2 * m.degree by ring,
      show b + 2 - 2 * (1 + (m.degree : ℤ)) = b - 2 * m.degree by ring]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- Setting all the variables to zero. -/
def constantPart (ι : Type) (V : Type) [AddCommGroup V] [Module k V] :
    MvPolynomial ι k ⊗[k] V →ₗ[k] V :=
  (TensorProduct.lid k V).toLinearMap ∘ₗ
    LinearMap.rTensor V (MvPolynomial.aeval (fun _ : ι => (0 : k))).toLinearMap

theorem constantPart_tmul (p : MvPolynomial ι k) (v : V) :
    constantPart ι V (p ⊗ₜ[k] v) = MvPolynomial.aeval (fun _ : ι => (0 : k)) p • v :=
  rfl

theorem constantPart_scalarEnd (f : Module.End k V) (t : MvPolynomial ι k ⊗[k] V) :
    constantPart ι V (scalarEnd ι f t) = f (constantPart ι V t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul p v => rw [scalarEnd_tmul, constantPart_tmul, constantPart_tmul, map_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem constantPart_coeffMulX (c : ι) (t : MvPolynomial ι k ⊗[k] V) :
    constantPart ι V (coeffMulX V c t) = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul p v =>
    rw [coeffMulX, coeffEnd_tmul, constantPart_tmul, LinearMap.mulLeft_apply, map_mul,
      MvPolynomial.aeval_X, zero_mul, zero_smul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

end Soergel
