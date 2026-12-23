/-
The defining relations of the quantum group of `sl₂` between its generators.
-/
import Canon.RepresentationTheory.QuantumGroup.Forms.StandardRep

/-!
# Relations in `U_q(sl₂)`

For a unit `q` of a commutative ring `k`, the algebra `QuantumGroup.Uqsl2 q` is presented by the
generators `E`, `F`, `K`, `K⁻¹`. This file states its relations as equations between the
generators, with the commutation rules of `K⁻¹` that follow, and shows through the standard
representation that `E` and `F` are not zero and that `K` is not its own inverse when
`q ≠ q⁻¹`.
-/

noncomputable section

universe u

namespace QuantumGroup

namespace Uqsl2

variable {k : Type u} [CommRing k] (q : kˣ)

/-- In `Uqsl2 q`, the product of the generators `K` and `K⁻¹` is `1`. -/
theorem gen_K_mul_gen_Kinv :
    (UqAt.gen _ 1 q (.K ()) : Uqsl2 q) * UqAt.gen _ 1 q (.Kinv ()) = 1 := by
  have h := RingQuot.mkAlgHom_rel k
    (UqAt.Rel.K_Kinv (k := k) (A := (.of fun _ _ => 2 : Matrix Unit Unit ℤ)) (d := 1) (q := q) ())
  rw [map_mul, map_one] at h
  exact h

/-- In `Uqsl2 q`, the product of the generators `K⁻¹` and `K` is `1`. -/
theorem gen_Kinv_mul_gen_K :
    (UqAt.gen _ 1 q (.Kinv ()) : Uqsl2 q) * UqAt.gen _ 1 q (.K ()) = 1 := by
  have h := RingQuot.mkAlgHom_rel k
    (UqAt.Rel.Kinv_K (k := k) (A := (.of fun _ _ => 2 : Matrix Unit Unit ℤ)) (d := 1) (q := q) ())
  rw [map_mul, map_one] at h
  exact h

/-- `K E = q² E K`. -/
theorem gen_K_mul_gen_E :
    (UqAt.gen _ 1 q (.K ()) : Uqsl2 q) * UqAt.gen _ 1 q (.E ()) =
      ((q ^ 2 : kˣ) : k) • (UqAt.gen _ 1 q (.E ()) * UqAt.gen _ 1 q (.K ())) := by
  have h := RingQuot.mkAlgHom_rel k
    (UqAt.Rel.K_E (k := k) (A := (.of fun _ _ => 2 : Matrix Unit Unit ℤ)) (d := 1) (q := q) () ())
  rw [map_mul, map_smul, map_mul] at h
  rw [show (q ^ 2 : kˣ) = (q ^ (1 : Unit → ℕ) ()) ^
    (Matrix.of fun _ _ => 2 : Matrix Unit Unit ℤ) () () by simp]
  exact h

/-- `K F = q⁻² F K`. -/
theorem gen_K_mul_gen_F :
    (UqAt.gen _ 1 q (.K ()) : Uqsl2 q) * UqAt.gen _ 1 q (.F ()) =
      (((q ^ 2)⁻¹ : kˣ) : k) • (UqAt.gen _ 1 q (.F ()) * UqAt.gen _ 1 q (.K ())) := by
  have h := RingQuot.mkAlgHom_rel k
    (UqAt.Rel.K_F (k := k) (A := (.of fun _ _ => 2 : Matrix Unit Unit ℤ)) (d := 1) (q := q) () ())
  rw [map_mul, map_smul, map_mul] at h
  rw [show ((q ^ 2)⁻¹ : kˣ) = (q ^ (1 : Unit → ℕ) ()) ^
    (-(Matrix.of fun _ _ => 2 : Matrix Unit Unit ℤ) () ()) by simp]
  exact h

/-- `(q - q⁻¹) (E F - F E) = K - K⁻¹`. -/
theorem sub_smul_gen_E_mul_gen_F_sub :
    ((q : k) - ((q⁻¹ : kˣ) : k)) • ((UqAt.gen _ 1 q (.E ()) : Uqsl2 q) * UqAt.gen _ 1 q (.F ()) -
        UqAt.gen _ 1 q (.F ()) * UqAt.gen _ 1 q (.E ())) =
      UqAt.gen _ 1 q (.K ()) - UqAt.gen _ 1 q (.Kinv ()) := by
  have h := RingQuot.mkAlgHom_rel k
    (UqAt.Rel.E_F (k := k) (A := (.of fun _ _ => 2 : Matrix Unit Unit ℤ)) (d := 1) (q := q) ())
  rw [map_smul, map_sub, map_sub, map_mul, map_mul] at h
  rw [show ((q : k) - ((q⁻¹ : kˣ) : k)) = ((q ^ (1 : Unit → ℕ) () : kˣ) : k) -
    (((q ^ (1 : Unit → ℕ) ())⁻¹ : kˣ) : k) by simp]
  exact h

/-- If `K x = c x K` for a unit `c` then `K⁻¹ x = c⁻¹ x K⁻¹`. -/
theorem gen_Kinv_mul_of_gen_K_mul {x : Uqsl2 q} (c : kˣ)
    (h : UqAt.gen _ 1 q (.K ()) * x = (c : k) • (x * UqAt.gen _ 1 q (.K ()))) :
    UqAt.gen _ 1 q (.Kinv ()) * x = ((c⁻¹ : kˣ) : k) • (x * UqAt.gen _ 1 q (.Kinv ())) := by
  have h1 : x * UqAt.gen _ 1 q (.K ()) = ((c⁻¹ : kˣ) : k) • (UqAt.gen _ 1 q (.K ()) * x) := by
    rw [h, smul_smul, Units.inv_mul, one_smul]
  calc UqAt.gen _ 1 q (.Kinv ()) * x
      = UqAt.gen _ 1 q (.Kinv ()) * (x * UqAt.gen _ 1 q (.K ())) * UqAt.gen _ 1 q (.Kinv ()) := by
        rw [mul_assoc, mul_assoc, gen_K_mul_gen_Kinv, mul_one]
    _ = ((c⁻¹ : kˣ) : k) • (x * UqAt.gen _ 1 q (.Kinv ())) := by
        rw [h1, mul_smul_comm, smul_mul_assoc, ← mul_assoc, gen_Kinv_mul_gen_K, one_mul]

/-- `K⁻¹ E = q⁻² E K⁻¹`. -/
theorem gen_Kinv_mul_gen_E :
    (UqAt.gen _ 1 q (.Kinv ()) : Uqsl2 q) * UqAt.gen _ 1 q (.E ()) =
      (((q ^ 2)⁻¹ : kˣ) : k) • (UqAt.gen _ 1 q (.E ()) * UqAt.gen _ 1 q (.Kinv ())) :=
  gen_Kinv_mul_of_gen_K_mul q (q ^ 2) (gen_K_mul_gen_E q)

/-- `K⁻¹ F = q² F K⁻¹`. -/
theorem gen_Kinv_mul_gen_F :
    (UqAt.gen _ 1 q (.Kinv ()) : Uqsl2 q) * UqAt.gen _ 1 q (.F ()) =
      ((q ^ 2 : kˣ) : k) • (UqAt.gen _ 1 q (.F ()) * UqAt.gen _ 1 q (.Kinv ())) := by
  have h := gen_Kinv_mul_of_gen_K_mul q (q ^ 2)⁻¹ (gen_K_mul_gen_F q)
  rwa [inv_inv] at h

/-- The standard representation sends a generator to its matrix. -/
theorem standardRep_gen (g : Gen Unit) :
    standardRep q (UqAt.gen _ 1 q g) = Matrix.toLin' (standardMatrix q g) :=
  congrArg Matrix.toLin' ((RingQuot.liftAlgHom_mkAlgHom_apply ..).trans
    (FreeAlgebra.lift_ι_apply ..))

/-- The standard representation in matrices: the algebra map to the two by two matrices that
sends each generator to its matrix. -/
def standardMatrixHom : Uqsl2 q →ₐ[k] Matrix (Fin 2) (Fin 2) k :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) k ≃ₐ[k] _).symm.toAlgHom.comp (standardRep q)

/-- The standard representation `standardMatrixHom q` sends each generator `g` to its matrix
`standardMatrix q g`. -/
theorem standardMatrixHom_gen (g : Gen Unit) :
    standardMatrixHom q (UqAt.gen _ 1 q g) = standardMatrix q g := by
  change (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) k ≃ₐ[k] _).symm
    (standardRep q (UqAt.gen _ 1 q g)) = _
  rw [standardRep_gen]
  exact (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) k ≃ₐ[k] _).symm_apply_apply _

/-- The generator `E` is not zero. -/
theorem gen_E_ne_zero [Nontrivial k] : (UqAt.gen _ 1 q (.E ()) : Uqsl2 q) ≠ 0 := fun h => by
  have h1 := congrArg (fun f => f ![0, 1] 0) ((standardRep_gen q (.E ())).symm.trans
    ((congrArg (standardRep q) h).trans (map_zero _)))
  simp [standardMatrix] at h1

/-- The generator `F` is not zero. -/
theorem gen_F_ne_zero [Nontrivial k] : (UqAt.gen _ 1 q (.F ()) : Uqsl2 q) ≠ 0 := fun h => by
  have h1 := congrArg (fun f => f ![1, 0] 1) ((standardRep_gen q (.F ())).symm.trans
    ((congrArg (standardRep q) h).trans (map_zero _)))
  simp [standardMatrix] at h1

/-- A scalar multiple of the unit of `U_q(sl₂)` vanishes only when the scalar does. -/
theorem smul_one_eq_zero_iff (c : k) : c • (1 : Uqsl2 q) = 0 ↔ c = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, zero_smul]⟩
  have h1 := congrArg (fun f => f ![1, 0] 0) ((map_smul (standardRep q) c 1).symm.trans
    ((congrArg (standardRep q) h).trans (map_zero _)))
  simpa using h1

/-- The generator `K` is not its own inverse when `q ≠ q⁻¹`. -/
theorem gen_K_ne_gen_Kinv (hq : (q : k) ≠ ((q⁻¹ : kˣ) : k)) :
    (UqAt.gen _ 1 q (.K ()) : Uqsl2 q) ≠ UqAt.gen _ 1 q (.Kinv ()) := fun h => by
  have h1 := congrArg (fun f => f ![1, 0] 0) ((standardRep_gen q (.K ())).symm.trans
    ((congrArg (standardRep q) h).trans (standardRep_gen q (.Kinv ()))))
  simp [standardMatrix] at h1
  exact hq h1

end Uqsl2

end QuantumGroup
