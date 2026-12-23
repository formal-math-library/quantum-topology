import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Canon.Lemmas.Soergel.Basic
import Canon.Soergel.CartanRouquier
import Canon.Soergel.RootRealization

/-!
# The polynomial ring over the polynomials fixed by a simple reflection

For a Cartan datum and a field of characteristic zero, the simple reflection `s = s_i` of the
polynomial ring `R` in the simple roots is an involution and sends `α = α_i` to `-α`. Hence `R` is
free over the fixed polynomials `R^s` with basis `1`, `α`: every `f` is `e + α o` for unique fixed
`e` and `o`, the linear maps `Soergel.evenPart` and `Soergel.oddPart` (the second one is half of
the Demazure operator of `α`).
-/

open TensorProduct MvPolynomial

noncomputable section

namespace Soergel

variable (k : Type) [Field k] [CharZero k] {n : ℕ} (C : QuantumGroup.CartanDatum (Fin n))

omit [CharZero k] in
/-- In the Cartan realization the root `α_i` is the variable `i`. -/
theorem rootPoly_rootRealization (i : Fin n) :
    rootPoly k (C.rootRealization k) i = X i := by
  rw [rootPoly, Finset.sum_eq_single i]
  · simp [QuantumGroup.CartanDatum.rootRealization]
  · intro j _ h
    simp [QuantumGroup.CartanDatum.rootRealization, Pi.single_eq_of_ne (Ne.symm h)]
  · simp

omit [CharZero k] in
/-- In the Cartan realization the element `α ⊗ 1 + 1 ⊗ α` is that of the variable. -/
theorem rootUnitElement_rootRealization (i : Fin n) :
    rootUnitElement k (C.rootRealization k) i =
      X i ⊗ₜ[fixedPoly (rootReflection k (C.rootRealization k) i)] 1 + 1 ⊗ₜ X i := by
  rw [rootUnitElement, rootPoly_rootRealization]

omit [CharZero k] in
/-- The simple reflection on a variable. -/
theorem rootReflection_X (i j : Fin n) :
    rootReflection k (C.rootRealization k) i (X j) = X j - (C.cartan i j : k) • X i := by
  rw [rootReflection, aeval_X, rootPoly_rootRealization]
  rfl

omit [CharZero k] in
/-- A simple reflection negates its own root. -/
theorem rootReflection_X_self (i : Fin n) : rootReflection k (C.rootRealization k) i (X i) = -X i :=
    by
  rw [rootReflection_X, C.cartan_diag i, show ((2 : ℤ) : k) = 2 by norm_num, two_smul]
  abel

omit [CharZero k] in
/-- A simple reflection is an involution. -/
theorem rootReflection_rootReflection (i : Fin n) (f : MvPolynomial (Fin n) k) :
    rootReflection k (C.rootRealization k) i (rootReflection k (C.rootRealization k) i f) = f := by
  have h : (rootReflection k (C.rootRealization k) i).comp
      (rootReflection k (C.rootRealization k) i) = AlgHom.id k _ := by
    refine algHom_ext fun j => ?_
    rw [AlgHom.comp_apply, rootReflection_X, map_sub, map_smul, rootReflection_X,
      rootReflection_X_self, smul_neg, AlgHom.id_apply]
    abel
  exact AlgHom.congr_fun h f

omit [CharZero k] in
/-- A polynomial and its reflection differ by a multiple of the root. -/
theorem X_dvd_sub_rootReflection (i : Fin n) (f : MvPolynomial (Fin n) k) :
    X i ∣ f - rootReflection k (C.rootRealization k) i f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [← algebraMap_eq, AlgHom.commutes, sub_self]; exact dvd_zero _
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p j hp =>
    rw [map_mul, rootReflection_X, smul_eq_C_mul]
    have e : p * X j - rootReflection k (C.rootRealization k) i p *
        (X j - MvPolynomial.C (C.cartan i j : k) * X i) =
        (p - rootReflection k (C.rootRealization k) i p) * X j +
          X i * (MvPolynomial.C (C.cartan i j : k) * rootReflection k (C.rootRealization k) i p) :=
              by ring
    rw [e]
    exact dvd_add (hp.mul_right _) (dvd_mul_right _ _)

/-- The part of a polynomial fixed by `s_i`: half of the sum of the polynomial and its
reflection. -/
def evenPart (i : Fin n) : MvPolynomial (Fin n) k →ₗ[k] MvPolynomial (Fin n) k :=
  (2⁻¹ : k) • (LinearMap.id + (rootReflection k (C.rootRealization k) i).toLinearMap)

/-- The fixed coefficient of the root in a polynomial: the polynomial minus its reflection,
divided by twice the root. -/
def oddPart (i : Fin n) : MvPolynomial (Fin n) k →ₗ[k] MvPolynomial (Fin n) k where
  toFun f := ((2⁻¹ : k) • (f - rootReflection k (C.rootRealization k) i f)).divMonomial
      (Finsupp.single i 1)
  map_add' f g := by
    rw [← add_divMonomial, map_add, add_sub_add_comm, smul_add]
  map_smul' c f := by
    ext d
    simp only [map_smul, ← smul_sub, smul_comm (2⁻¹ : k) c, coeff_divMonomial, coeff_smul,
      RingHom.id_apply]

/-- A polynomial is the sum of its fixed part and the root times the fixed coefficient. -/
theorem evenPart_add_X_mul_oddPart (i : Fin n) (f : MvPolynomial (Fin n) k) :
    evenPart k C i f + X i * oddPart k C i f = f := by
  obtain ⟨g, hg⟩ := X_dvd_sub_rootReflection k C i f
  have h : oddPart k C i f = (2⁻¹ : k) • g := by
    change ((2⁻¹ : k) • (f - rootReflection k (C.rootRealization k) i f)).divMonomial _ = _
    rw [hg, ← mul_smul_comm, X_mul_divMonomial]
  rw [h, mul_smul_comm, ← hg]
  change (2⁻¹ : k) • (f + rootReflection k (C.rootRealization k) i f) + (2⁻¹ : k) •
      (f - rootReflection k (C.rootRealization k) i f) = f
  rw [← smul_add, show f + rootReflection k (C.rootRealization k) i f +
      (f - rootReflection k (C.rootRealization k) i f) = (2 : k) • f by
    rw [two_smul]; abel, smul_smul, inv_mul_cancel₀ (two_ne_zero), one_smul]

omit [CharZero k] in
/-- The fixed part is fixed. -/
theorem evenPart_mem (i : Fin n) (f : MvPolynomial (Fin n) k) :
    evenPart k C i f ∈ fixedPoly (rootReflection k (C.rootRealization k) i) := by
  change rootReflection k (C.rootRealization k) i ((2⁻¹ : k) •
      (f + rootReflection k (C.rootRealization k) i f)) =
    (2⁻¹ : k) • (f + rootReflection k (C.rootRealization k) i f)
  rw [map_smul, map_add, rootReflection_rootReflection, add_comm]

/-- The coefficient of the root is fixed. -/
theorem oddPart_mem (i : Fin n) (f : MvPolynomial (Fin n) k) :
    oddPart k C i f ∈ fixedPoly (rootReflection k (C.rootRealization k) i) := by
  have h := congrArg (rootReflection k (C.rootRealization k) i) (evenPart_add_X_mul_oddPart k C i f)
  rw [map_add, map_mul, rootReflection_X_self, (mem_fixedPoly.1 (evenPart_mem k C i f))] at h
  have h2 := evenPart_add_X_mul_oddPart k C i f
  have h3 : rootReflection k (C.rootRealization k) i f = evenPart k C i f - X i * oddPart k C i f :=
      by
    have e : evenPart k C i f = (2⁻¹ : k) • (f + rootReflection k (C.rootRealization k) i f) := rfl
    have e2 : (2 : k) • evenPart k C i f = f + rootReflection k (C.rootRealization k) i f := by
      rw [e, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
    calc rootReflection k (C.rootRealization k) i f
        = (2 : k) • evenPart k C i f - f := by rw [e2]; abel
      _ = (2 : k) • evenPart k C i f - (evenPart k C i f + X i * oddPart k C i f) := by rw [h2]
      _ = _ := by rw [two_smul]; abel
  rw [h3] at h
  rw [mem_fixedPoly]
  refine mul_left_cancel₀ (X_ne_zero i) ?_
  rw [neg_mul, ← sub_eq_add_neg, sub_right_inj] at h
  exact h

/-- The decomposition `f = e + α o` with fixed `e` and `o` is unique. -/
theorem evenPart_oddPart_unique {i : Fin n} {e o : MvPolynomial (Fin n) k}
    (he : e ∈ fixedPoly (rootReflection k (C.rootRealization k) i))
        (ho : o ∈ fixedPoly (rootReflection k (C.rootRealization k) i)) :
    evenPart k C i (e + X i * o) = e ∧ oddPart k C i (e + X i * o) = o := by
  have hev : evenPart k C i (e + X i * o) = e := by
    change (2⁻¹ : k) • (e + X i * o + rootReflection k (C.rootRealization k) i (e + X i * o)) = e
    rw [map_add, map_mul, mem_fixedPoly.1 he, mem_fixedPoly.1 ho, rootReflection_X_self,
      show e + X i * o + (e + -X i * o) = (2 : k) • e by rw [two_smul]; ring, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]
  refine ⟨hev, mul_left_cancel₀ (X_ne_zero i) ?_⟩
  have h := evenPart_add_X_mul_oddPart k C i (e + X i * o)
  rw [hev] at h
  exact add_left_cancel h

/-- A fixed polynomial is its own fixed part. -/
theorem evenPart_of_mem {i : Fin n} {e : MvPolynomial (Fin n) k}
    (he : e ∈ fixedPoly (rootReflection k (C.rootRealization k) i)) : evenPart k C i e = e := by
  simpa using (evenPart_oddPart_unique k C he (zero_mem _)).1

/-- A fixed polynomial has no coefficient of the root. -/
theorem oddPart_of_mem {i : Fin n} {e : MvPolynomial (Fin n) k}
    (he : e ∈ fixedPoly (rootReflection k (C.rootRealization k) i)) : oddPart k C i e = 0 := by
  simpa using (evenPart_oddPart_unique k C he (zero_mem _)).2

/-- Taking the fixed part is linear over the fixed polynomials. -/
theorem evenPart_fixed_mul {i : Fin n} {u : MvPolynomial (Fin n) k}
    (hu : u ∈ fixedPoly (rootReflection k (C.rootRealization k) i)) (f : MvPolynomial (Fin n) k) :
    evenPart k C i (u * f) = u * evenPart k C i f := by
  have h := evenPart_oddPart_unique k C (mul_mem hu (evenPart_mem k C i f))
    (mul_mem hu (oddPart_mem k C i f))
  rw [mul_left_comm, ← mul_add, evenPart_add_X_mul_oddPart] at h
  exact h.1

/-- Taking the coefficient of the root is linear over the fixed polynomials. -/
theorem oddPart_fixed_mul {i : Fin n} {u : MvPolynomial (Fin n) k}
    (hu : u ∈ fixedPoly (rootReflection k (C.rootRealization k) i)) (f : MvPolynomial (Fin n) k) :
    oddPart k C i (u * f) = u * oddPart k C i f := by
  have h := evenPart_oddPart_unique k C (mul_mem hu (evenPart_mem k C i f))
    (mul_mem hu (oddPart_mem k C i f))
  rw [mul_left_comm, ← mul_add, evenPart_add_X_mul_oddPart] at h
  exact h.2

omit [CharZero k] in
/-- The square of the root is fixed. -/
theorem X_mul_X_mem_fixedPoly (i : Fin n) :
    (X i * X i : MvPolynomial (Fin n) k) ∈ fixedPoly (rootReflection k (C.rootRealization k) i) :=
        by
  rw [mem_fixedPoly, map_mul, rootReflection_X_self, neg_mul_neg]

/-- The fixed part of the root times a polynomial. -/
theorem evenPart_X_mul_self (i : Fin n) (f : MvPolynomial (Fin n) k) :
    evenPart k C i (X i * f) = X i * X i * oddPart k C i f := by
  have h := evenPart_oddPart_unique k C
    (mul_mem (X_mul_X_mem_fixedPoly k C i) (oddPart_mem k C i f)) (evenPart_mem k C i f)
  rw [mul_assoc, add_comm, ← mul_add, evenPart_add_X_mul_oddPart, ← mul_assoc] at h
  exact h.1

/-- The coefficient of the root in the root times a polynomial. -/
theorem oddPart_X_mul_self (i : Fin n) (f : MvPolynomial (Fin n) k) :
    oddPart k C i (X i * f) = evenPart k C i f := by
  have h := evenPart_oddPart_unique k C
    (mul_mem (X_mul_X_mem_fixedPoly k C i) (oddPart_mem k C i f)) (evenPart_mem k C i f)
  rw [mul_assoc, add_comm, ← mul_add, evenPart_add_X_mul_oddPart] at h
  exact h.2

/-- The fixed part of `1` is `1`. -/
@[simp]
theorem evenPart_one (i : Fin n) : evenPart k C i 1 = 1 :=
  evenPart_of_mem k C (one_mem _)

/-- The polynomial `1` has no coefficient of the root. -/
@[simp]
theorem oddPart_one (i : Fin n) : oddPart k C i 1 = 0 :=
  oddPart_of_mem k C (one_mem _)

omit [CharZero k] in
/-- Half of the Cartan number `a_ij`, the coefficient of `α_i` in `α_j` over the fixed
polynomials. -/
def halfCartan (i j : Fin n) : k := (C.cartan i j : k) / 2

/-- Half of the Cartan number on the diagonal is one. -/
@[simp]
theorem halfCartan_self (i : Fin n) : halfCartan k C i i = 1 := by
  rw [halfCartan, C.cartan_diag i, show ((2 : ℤ) : k) = 2 by norm_num,
    div_self two_ne_zero]

/-- The variable `α_j` minus `a_ij / 2` times `α_i` is fixed by `s_i`. -/
theorem X_sub_halfCartan_mem (i j : Fin n) :
    (X j - halfCartan k C i j • X i : MvPolynomial (Fin n) k) ∈
      fixedPoly (rootReflection k (C.rootRealization k) i) := by
  rw [mem_fixedPoly, map_sub, map_smul, rootReflection_X, rootReflection_X_self, smul_neg]
  have e : (C.cartan i j : k) = halfCartan k C i j + halfCartan k C i j := by
    rw [halfCartan]; ring
  rw [e, add_smul]
  abel

/-- The fixed part of a variable. -/
theorem evenPart_X (i j : Fin n) :
    evenPart k C i (X j) = X j - halfCartan k C i j • X i := by
  have h := (evenPart_oddPart_unique k C (X_sub_halfCartan_mem k C i j)
    (Subalgebra.algebraMap_mem _ (halfCartan k C i j))).1
  rwa [algebraMap_eq, mul_comm (X i), ← smul_eq_C_mul, sub_add_cancel] at h

/-- The coefficient of the root in a variable. -/
theorem oddPart_X (i j : Fin n) :
    oddPart k C i (X j) = MvPolynomial.C (halfCartan k C i j) := by
  have h := (evenPart_oddPart_unique k C (X_sub_halfCartan_mem k C i j)
    (Subalgebra.algebraMap_mem _ (halfCartan k C i j))).2
  rwa [algebraMap_eq, mul_comm (X i), ← smul_eq_C_mul, sub_add_cancel] at h

omit [CharZero k] in
/-- Taking the fixed part preserves the degree. -/
theorem evenPart_mem_polyPiece (i : Fin n) {a : ℤ} {f : MvPolynomial (Fin n) k}
    (hf : f ∈ polyPiece k n a) : evenPart k C i f ∈ polyPiece k n a :=
  Submodule.smul_mem _ _ (add_mem hf (isDegreePreserving_rootReflection k (C.rootRealization k) i a
      f hf))

omit [CharZero k] in
/-- Taking the coefficient of the root lowers the degree by two. -/
theorem oddPart_mem_polyPiece (i : Fin n) {a : ℤ} {f : MvPolynomial (Fin n) k}
    (hf : f ∈ polyPiece k n a) : oddPart k C i f ∈ polyPiece k n (a - 2) := by
  rw [mem_polyPiece_iff]
  intro d hd
  have hg : (2⁻¹ : k) • (f - rootReflection k (C.rootRealization k) i f) ∈ polyPiece k n a :=
    Submodule.smul_mem _ _ (sub_mem hf (isDegreePreserving_rootReflection k (C.rootRealization k) i
        a f hf))
  have h := (mem_polyPiece_iff k n).mp hg (Finsupp.single i 1 + d) hd
  rw [map_add, Finsupp.degree_single] at h
  push_cast at h
  omega

end Soergel
