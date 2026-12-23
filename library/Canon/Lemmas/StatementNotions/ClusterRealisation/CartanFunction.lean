import Canon.Lemmas.StatementNotions.ClusterRealisation.LogarithmModule

/-!
# The Cartan factor as a function of logarithms

Let `D_n ⊗ D_n` and the functions of the logarithms `H i`, `H' i` of the images of the `K i`, `K' i`
act in one algebra.  The function `q ^ (∑ c i j H i ⊗ H' j)` of the logarithms then conjugates
`D_n ⊗ D_n` by `adCartan`.

## Main results

* `StatementNotions.ClusterRealisation.exponential_sum`: the exponentials of combinations of the
  logarithms.
* `StatementNotions.ClusterRealisation.cartanFunction_mul`: the conjugation.
-/

namespace StatementNotions.ClusterRealisation

open QuantumGroup QuantumGroup.ClusterRealisation Cluster Skein

variable {n : ℕ} {k : Type*} [Field k] {v : kˣ} {B : Type*} [Ring B] [Algebra k B]
  {T : DoubleTorus k v n →ₐ[k] B} {F : ((Bool × Bool × Fin n → ℤ) → k) →ₐ[k] B}

/-- The monomials of the whole paths commute. -/
theorem form_cartanPath (x y : Bool × Bool × Fin n) :
    quiverForm (doubleMatrix n) (cartanPath x) (cartanPath y) = 0 := by
  rw [← logarithmValue_logarithmShift, logarithmShift_cartanPath, map_zero]

/-- The monomials of combinations of the whole paths multiply without scalars. -/
theorem e_sum_cartanPath_mul (c d : Bool × Bool × Fin n → ℤ) :
    (QuantumTorus.e v _ (∑ x, c x • cartanPath x) : DoubleTorus k v n) *
        QuantumTorus.e v _ (∑ x, d x • cartanPath x) =
      QuantumTorus.e v _ (∑ x, (c + d) x • cartanPath x) := by
  have h0 : quiverForm (doubleMatrix n) (∑ x, c x • cartanPath x)
      (∑ x, d x • cartanPath x) = 0 := by
    simp only [map_sum, map_zsmul, AddMonoidHom.finsetSum_apply, AddMonoidHom.coe_smul,
      Pi.smul_apply, form_cartanPath, smul_zero, Finset.sum_const_zero]
  rw [QuantumTorus.e_mul_e, h0, zpow_zero, Units.val_one, one_smul, ← Finset.sum_add_distrib]
  simp only [Pi.add_apply, add_smul]

/-- The monomial of a combination of whole paths is the exponential of that of the logarithms. -/
theorem exponential_sum (hK : ∀ x, T (QuantumTorus.e v _ (cartanPath x)) =
      F fun w => (((v ^ 2) ^ logarithmValue x w : kˣ) : k)) (c : Bool × Bool × Fin n → ℤ) :
    T (QuantumTorus.e v _ (∑ x, c x • cartanPath x)) =
      F fun w => (((v ^ 2) ^ (∑ x, c x * logarithmValue x w) : kˣ) : k) := by
  have hF : ∀ c d : Bool × Bool × Fin n → ℤ,
      F (fun w => (((v ^ 2) ^ (∑ x, c x * logarithmValue x w) : kˣ) : k)) *
          F (fun w => (((v ^ 2) ^ (∑ x, d x * logarithmValue x w) : kˣ) : k)) =
        F fun w => (((v ^ 2) ^ (∑ x, (c + d) x * logarithmValue x w) : kˣ) : k) := fun c d => by
    rw [← map_mul]
    congr 1
    ext w
    simp [add_mul, Finset.sum_add_distrib, zpow_add]
  have h1 : (QuantumTorus.e v _ (∑ x, (0 : Bool × Bool × Fin n → ℤ) x • cartanPath x) :
      DoubleTorus k v n) = 1 := by
    simp [QuantumTorus.e_zero]
  have hF1 : F (fun w => (((v ^ 2) ^ (∑ x, (0 : Bool × Bool × Fin n → ℤ) x *
      logarithmValue x w) : kˣ) : k)) = 1 := by
    rw [← map_one F]
    congr 1
    ext w
    simp
  let S : AddSubgroup (Bool × Bool × Fin n → ℤ) :=
    { carrier := {c | T (QuantumTorus.e v _ (∑ x, c x • cartanPath x)) =
        F fun w => (((v ^ 2) ^ (∑ x, c x * logarithmValue x w) : kˣ) : k)}
      zero_mem' := (congrArg T h1).trans ((map_one T).trans hF1.symm)
      add_mem' := fun {c d} (hc : T _ = F _) (hd : T _ = F _) => by
        show T _ = F _
        rw [← hF, ← hc, ← hd, ← map_mul, e_sum_cartanPath_mul]
      neg_mem' := fun {c} (hc : T _ = F _) => by
        show T _ = F _
        rw [← mul_one (T _), ← hF1, ← add_neg_cancel c, ← hF, ← mul_assoc, ← hc, ← map_mul,
          e_sum_cartanPath_mul, neg_add_cancel, h1, map_one, one_mul] }
  have hS : ∀ x, Pi.single x 1 ∈ S := fun x => by
    show T _ = F _
    rw [Finset.sum_eq_single x (fun y _ h => by rw [Pi.single_eq_of_ne h, zero_smul]) (by simp),
      Pi.single_eq_same, one_smul, hK]
    congr 1
    ext w
    rw [Finset.sum_eq_single x (fun y _ h => by rw [Pi.single_eq_of_ne h, zero_mul]) (by simp),
      Pi.single_eq_same, one_mul]
  have hc : c = ∑ x, c x • Pi.single x 1 := by
    ext y
    simp [Finset.sum_apply, Pi.single_apply]
  have : c ∈ S := hc ▸ S.sum_mem fun x _ => S.zsmul_mem (hS x) (c x)
  exact this

/-- The value of `∑ c i j H i ⊗ H' j` at a point of the root lattice. -/
def cartanExponent (w : Bool × Bool × Fin n → ℤ) : ℤ :=
  ∑ i, w (false, false, i) * logarithmValue (true, true, i) w

/-- The coefficients of the logarithms by which a shift changes the exponent of the Cartan
factor. -/
def shiftCoefficients (s : Bool × Bool × Fin n → ℤ) (x : Bool × Bool × Fin n) : ℤ :=
  if x.1 = x.2.1 then s (!x.1, !x.1, x.2.2) else 0

/-- A sum over the two families of logarithms in the exponent of the Cartan factor. -/
theorem sum_shiftCoefficients {M : Type*} [AddCommGroup M] (s : Bool × Bool × Fin n → ℤ)
    (f : Bool × Bool × Fin n → M) : ∑ x, shiftCoefficients s x • f x =
      ∑ i, s (false, false, i) • f (true, true, i) +
        ∑ i, s (true, true, i) • f (false, false, i) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Fintype.sum_bool, Fintype.sum_bool]
  simp [shiftCoefficients]

/-- The exponent of the Cartan factor is symmetric in the two families. -/
theorem cartanExponent_symm (w s : Bool × Bool × Fin n → ℤ) :
    ∑ i, w (false, false, i) * logarithmValue (true, true, i) s =
      ∑ i, s (true, true, i) * logarithmValue (false, false, i) w := by
  show ∑ i, w (false, false, i) * ∑ l, CartanMatrix.A n i l * s (true, true, l) =
    ∑ i, s (true, true, i) * ∑ l, CartanMatrix.A n i l * w (false, false, l)
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [cartanA_comm i j]
  ring

/-- The exponent of the Cartan factor at a shifted point. -/
theorem cartanExponent_add (w s : Bool × Bool × Fin n → ℤ) :
    cartanExponent (w + s) = cartanExponent w + ∑ x, shiftCoefficients s x * logarithmValue x w +
      cartanExponent s := by
  have h := sum_shiftCoefficients s fun x => logarithmValue x w
  simp only [smul_eq_mul] at h
  rw [h, ← cartanExponent_symm w s]
  simp only [cartanExponent, map_add, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  ring

/-- The shift by the Cartan factor moves an exponent along the whole paths. -/
theorem cartanShift_eq_add (a : DiscVertex n ⊕ DiscVertex n → ℤ) :
    cartanShift a = a + ∑ x, shiftCoefficients (logarithmShift n a) x • cartanPath x := by
  rw [cartanShift_eq, sum_shiftCoefficients]
  ext (y | y) <;>
  simp [logarithmShift, cartanPath, wholePath, Finset.sum_apply, sub_eq_add_neg]

/-- **The function `q ^ (∑ c i j H i ⊗ H' j)` conjugates `D_n ⊗ D_n` by `adCartan`.** -/
theorem cartanFunction_mul (hK : ∀ x, T (QuantumTorus.e v _ (cartanPath x)) =
      F fun w => (((v ^ 2) ^ logarithmValue x w : kˣ) : k))
    (hF : ∀ g a, F g * T (QuantumTorus.e v _ a) =
      T (QuantumTorus.e v _ a) * F fun w => g (w + logarithmShift n a)) (y : DoubleTorus k v n) :
    F (fun w => (((v ^ 2) ^ cartanExponent w : kˣ) : k)) * T y =
      T (adCartan v y) * F fun w => (((v ^ 2) ^ cartanExponent w : kˣ) : k) := by
  have he : ∀ a, F (fun w => (((v ^ 2) ^ cartanExponent w : kˣ) : k)) * T (QuantumTorus.e v _ a) =
      T (QuantumTorus.e v _ (cartanShift a)) *
        F fun w => (((v ^ 2) ^ cartanExponent w : kˣ) : k) := by
    intro a
    set s := logarithmShift n a with hs
    have h1 : (fun w => (((v ^ 2) ^ cartanExponent (w + s) : kˣ) : k)) =
        (((v ^ 2) ^ cartanExponent s : kˣ) : k) •
          ((fun w => (((v ^ 2) ^ (∑ x, shiftCoefficients s x * logarithmValue x w) : kˣ) : k)) *
            fun w => (((v ^ 2) ^ cartanExponent w : kˣ) : k)) := by
      ext w
      rw [cartanExponent_add]
      simp only [zpow_add, Units.val_mul, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
      ring
    have h2 : quiverForm (doubleMatrix n) a (∑ x, shiftCoefficients s x • cartanPath x) =
        -(2 * cartanExponent s) := by
      have h := sum_shiftCoefficients s fun x => logarithmValue x s
      simp only [smul_eq_mul] at h
      rw [form_doubleMatrix_swap, neg_inj]
      simp only [map_sum, map_zsmul, AddMonoidHom.finsetSum_apply, AddMonoidHom.coe_smul,
        Pi.smul_apply, ← logarithmValue_logarithmShift, ← hs, smul_eq_mul]
      rw [h, ← cartanExponent_symm s s, two_mul]
      rfl
    rw [hF, h1, map_smul, map_mul, ← exponential_sum hK, mul_smul_comm, ← mul_assoc, ← map_mul,
      QuantumTorus.e_mul_e, h2, ← cartanShift_eq_add, map_smul, smul_mul_assoc, smul_smul,
      ← Units.val_mul, zpow_neg, zpow_mul, zpow_ofNat, mul_inv_cancel, Units.val_one, one_smul]
  have hlin : (LinearMap.mulLeft k (F fun w => (((v ^ 2) ^ cartanExponent w : kˣ) : k))).comp
        T.toLinearMap =
      ((LinearMap.mulRight k (F fun w => (((v ^ 2) ^ cartanExponent w : kˣ) : k))).comp
        T.toLinearMap).comp (adCartan v) :=
    (QuantumTorus.basis v (quiverForm (doubleMatrix n))).ext fun a => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, adCartan, Module.Basis.constr_basis,
        QuantumTorus.basis_apply]
      exact he a
  exact LinearMap.congr_fun hlin y

end StatementNotions.ClusterRealisation
