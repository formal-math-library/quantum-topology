/-
The defining relations and the universal property of the unrolled quantum group of `sl(2)`.
-/
import Canon.QuantumGroup.Unrolled
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The unrolled quantum group: relations and universal property

The nine defining relations of `QuantumGroup.UnrolledSl2 k q` as identities between the
generators, the universal property (`UnrolledSl2.lift`: five elements of an algebra that satisfy
the relations determine an algebra map; `UnrolledSl2.hom_ext`: an algebra map is determined by
its values on the generators), and the commutation rules that follow from the relations.
-/

namespace QuantumGroup

universe u v

namespace UnrolledSl2

variable {k : Type u} [Field k] {q : kˣ}

/-- Related elements of the free algebra have the same image. -/
theorem mk_rel {a b : FreeAlgebra k (Fin 5)} (h : rel q a b) :
    (mk a : UnrolledSl2 k q) = mk b :=
  RingQuot.mkAlgHom_rel k h

/-- The quotient map is surjective. -/
theorem mk_surjective :
    Function.Surjective (mk : FreeAlgebra k (Fin 5) → UnrolledSl2 k q) :=
  RingQuot.mkAlgHom_surjective k (rel q)

/-! ### The defining relations -/

/-- `H K = K H`. -/
theorem H_mul_K : (H * K : UnrolledSl2 k q) = K * H := by
  simpa [H, K] using mk_rel (q := q) (Or.inl ⟨rfl, rfl⟩)

/-- `H K⁻¹ = K⁻¹ H`. -/
theorem H_mul_Kinv : (H * Kinv : UnrolledSl2 k q) = Kinv * H := by
  simpa [H, Kinv] using mk_rel (q := q) (Or.inr (Or.inl ⟨rfl, rfl⟩))

/-- `H E - E H = 2 E`. -/
theorem H_mul_E_sub : (H * E - E * H : UnrolledSl2 k q) = (2 : k) • E := by
  simpa [H, E] using mk_rel (q := q) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))

/-- `H F - F H = -2 F`. -/
theorem H_mul_F_sub : (H * F - F * H : UnrolledSl2 k q) = (-2 : k) • F := by
  simpa [H, F] using mk_rel (q := q) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))

/-- `K K⁻¹ = 1`. -/
theorem K_mul_Kinv : (K * Kinv : UnrolledSl2 k q) = 1 := by
  simpa [K, Kinv] using mk_rel (q := q) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))

/-- `K⁻¹ K = 1`. -/
theorem Kinv_mul_K : (Kinv * K : UnrolledSl2 k q) = 1 := by
  simpa [K, Kinv] using
    mk_rel (q := q) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))

/-- `K E K⁻¹ = q² E`. -/
theorem K_mul_E_mul_Kinv : (K * E * Kinv : UnrolledSl2 k q) = ((q : k) ^ 2) • E := by
  simpa [K, Kinv, E] using
    mk_rel (q := q) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))

/-- `K F K⁻¹ = q⁻² F`. -/
theorem K_mul_F_mul_Kinv : (K * F * Kinv : UnrolledSl2 k q) = ((q : k)⁻¹ ^ 2) • F := by
  simpa [K, Kinv, F] using
    mk_rel (q := q)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))

/-- `E F - F E = (q - q⁻¹)⁻¹ (K - K⁻¹)`. -/
theorem E_mul_F_sub :
    (E * F - F * E : UnrolledSl2 k q) = ((q : k) - (q : k)⁻¹)⁻¹ • (K - Kinv) := by
  simpa [K, Kinv, E, F] using
    mk_rel (q := q)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))))

/-! ### The universal property -/

section lift

variable {B : Type v} [Ring B] [Algebra k B]

/-- The universal property of the unrolled quantum group: five elements `e`, `f`, `κ`, `κ'`, `h`
of a `k`-algebra `B` that satisfy the nine defining relations determine an algebra map to `B`
sending `E`, `F`, `K`, `K⁻¹`, `H` to them. -/
noncomputable def lift (e f κ κ' h : B) (hK : h * κ = κ * h) (hK' : h * κ' = κ' * h)
    (hE : h * e - e * h = (2 : k) • e) (hF : h * f - f * h = (-2 : k) • f)
    (hκ : κ * κ' = 1) (hκ' : κ' * κ = 1)
    (hKE : κ * e * κ' = ((q : k) ^ 2) • e) (hKF : κ * f * κ' = ((q : k)⁻¹ ^ 2) • f)
    (hEF : e * f - f * e = ((q : k) - (q : k)⁻¹)⁻¹ • (κ - κ')) :
    UnrolledSl2 k q →ₐ[k] B :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k ![e, f, κ, κ', h], by
    rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simpa using hK
    · simpa using hK'
    · simpa using hE
    · simpa using hF
    · simpa using hκ
    · simpa using hκ'
    · simpa using hKE
    · simpa using hKF
    · simpa using hEF⟩

variable (e f κ κ' h : B) (hK : h * κ = κ * h) (hK' : h * κ' = κ' * h)
    (hE : h * e - e * h = (2 : k) • e) (hF : h * f - f * h = (-2 : k) • f)
    (hκ : κ * κ' = 1) (hκ' : κ' * κ = 1)
    (hKE : κ * e * κ' = ((q : k) ^ 2) • e) (hKF : κ * f * κ' = ((q : k)⁻¹ ^ 2) • f)
    (hEF : e * f - f * e = ((q : k) - (q : k)⁻¹)⁻¹ • (κ - κ'))

/-- The lift, on the class of an element of the free algebra. -/
theorem lift_mk (x : FreeAlgebra k (Fin 5)) :
    lift (q := q) e f κ κ' h hK hK' hE hF hκ hκ' hKE hKF hEF (mk x) =
      FreeAlgebra.lift k ![e, f, κ, κ', h] x :=
  RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ x

/-- The lift sends `E` to `e`. -/
@[simp] theorem lift_E : lift (q := q) e f κ κ' h hK hK' hE hF hκ hκ' hKE hKF hEF E = e := by
  simp [E, lift_mk]

/-- The lift sends `F` to `f`. -/
@[simp] theorem lift_F : lift (q := q) e f κ κ' h hK hK' hE hF hκ hκ' hKE hKF hEF F = f := by
  simp [F, lift_mk]

/-- The lift sends `K` to `κ`. -/
@[simp] theorem lift_K : lift (q := q) e f κ κ' h hK hK' hE hF hκ hκ' hKE hKF hEF K = κ := by
  simp [K, lift_mk]

/-- The lift sends `K⁻¹` to `κ'`. -/
@[simp] theorem lift_Kinv :
    lift (q := q) e f κ κ' h hK hK' hE hF hκ hκ' hKE hKF hEF Kinv = κ' := by
  simp [Kinv, lift_mk]

/-- The lift sends `H` to `h`. -/
@[simp] theorem lift_H : lift (q := q) e f κ κ' h hK hK' hE hF hκ hκ' hKE hKF hEF H = h := by
  simp [H, lift_mk]

/-- Two algebra maps out of the unrolled quantum group agree as soon as they agree on the five
generators. -/
theorem hom_ext {φ ψ : UnrolledSl2 k q →ₐ[k] B} (hE : φ E = ψ E) (hF : φ F = ψ F)
    (hK : φ K = ψ K) (hK' : φ Kinv = ψ Kinv) (hH : φ H = ψ H) : φ = ψ := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext i
  fin_cases i
  · exact hE
  · exact hF
  · exact hK
  · exact hK'
  · exact hH

end lift

/-! ### Commutation rules -/

/-- `K E = q² E K`. -/
theorem K_mul_E : (K * E : UnrolledSl2 k q) = ((q : k) ^ 2) • (E * K) := by
  have h := congrArg (· * (K : UnrolledSl2 k q)) (K_mul_E_mul_Kinv (k := k) (q := q))
  simpa [mul_assoc, Kinv_mul_K] using h

/-- `K F = q⁻² F K`. -/
theorem K_mul_F : (K * F : UnrolledSl2 k q) = ((q : k)⁻¹ ^ 2) • (F * K) := by
  have h := congrArg (· * (K : UnrolledSl2 k q)) (K_mul_F_mul_Kinv (k := k) (q := q))
  simpa [mul_assoc, Kinv_mul_K] using h

/-- `E K⁻¹ = q² K⁻¹ E`. -/
theorem E_mul_Kinv : (E * Kinv : UnrolledSl2 k q) = ((q : k) ^ 2) • (Kinv * E) := by
  have h := congrArg ((Kinv : UnrolledSl2 k q) * ·) (K_mul_E_mul_Kinv (k := k) (q := q))
  simpa [← mul_assoc, Kinv_mul_K] using h

/-- `F K⁻¹ = q⁻² K⁻¹ F`. -/
theorem F_mul_Kinv : (F * Kinv : UnrolledSl2 k q) = ((q : k)⁻¹ ^ 2) • (Kinv * F) := by
  have h := congrArg ((Kinv : UnrolledSl2 k q) * ·) (K_mul_F_mul_Kinv (k := k) (q := q))
  simpa [← mul_assoc, Kinv_mul_K] using h

/-- `H E = E H + 2 E`. -/
theorem H_mul_E : (H * E : UnrolledSl2 k q) = E * H + (2 : k) • E := by
  rw [← H_mul_E_sub]; abel

/-- `H F = F H - 2 F`. -/
theorem H_mul_F : (H * F : UnrolledSl2 k q) = F * H + (-2 : k) • F := by
  rw [← H_mul_F_sub]; abel

/-- `E F = F E + (q - q⁻¹)⁻¹ (K - K⁻¹)`. -/
theorem E_mul_F :
    (E * F : UnrolledSl2 k q) = F * E + ((q : k) - (q : k)⁻¹)⁻¹ • (K - Kinv) := by
  rw [← E_mul_F_sub]; abel

/-- `K (K⁻¹ x) = x`. -/
theorem K_mul_Kinv_mul (x : UnrolledSl2 k q) : K * (Kinv * x) = x := by
  rw [← mul_assoc, K_mul_Kinv, one_mul]

/-- `K⁻¹ (K x) = x`. -/
theorem Kinv_mul_K_mul (x : UnrolledSl2 k q) : Kinv * (K * x) = x := by
  rw [← mul_assoc, Kinv_mul_K, one_mul]

/-- `K (E K⁻¹) = q² E`. -/
theorem K_mul_E_mul_Kinv' : (K * (E * Kinv) : UnrolledSl2 k q) = ((q : k) ^ 2) • E := by
  rw [← mul_assoc, K_mul_E_mul_Kinv]

/-- `K (F K⁻¹) = q⁻² F`. -/
theorem K_mul_F_mul_Kinv' : (K * (F * Kinv) : UnrolledSl2 k q) = ((q : k)⁻¹ ^ 2) • F := by
  rw [← mul_assoc, K_mul_F_mul_Kinv]

/-- `q⁻² q² = 1`. -/
theorem inv_sq_mul_sq : ((q : k)⁻¹ ^ 2) * ((q : k) ^ 2) = 1 := by
  rw [← mul_pow, inv_mul_cancel₀ q.ne_zero, one_pow]

end UnrolledSl2

end QuantumGroup
