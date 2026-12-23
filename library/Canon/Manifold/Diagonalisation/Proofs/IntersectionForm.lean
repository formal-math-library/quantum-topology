/-
The intersection form of a closed oriented four-manifold modulo torsion.
-/
import Canon.Bordism.Lagrangian
import Canon.Bridge.Proofs.Manifold.PoincareDualMap
import Canon.Lemmas.AlgebraicTopology.CochainCupComm
import Canon.Lemmas.Bordism.IntersectionFormEnds
import Canon.Lemmas.LinearAlgebra.IntegralPositiveMatrix
import Canon.Lemmas.SingularCohomology.IntegralExtension
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Quotient.Bilinear

/-!
# The intersection form of a closed oriented four-manifold

On a closed oriented four-manifold the pairing `(a, b) ↦ ⟨a, PD b⟩` is the cup product pairing of
the second integral cohomology.  It passes to the quotient by torsion, a finite free group, where
it is symmetric and, by Poincaré duality and the universal coefficient theorem, unimodular.  A
negative definite form has, in a basis, minus a symmetric positive definite matrix of determinant
one.

## Main results

* `BordismB.ClosedOrientedManifold.existsUnique_intersectionForm`
* `BordismB.ClosedOrientedManifold.intersectionForm_comm`
* `BordismB.ClosedOrientedManifold.intersectionForm_bijective`
* `BordismB.ClosedOrientedManifold.exists_basis_posDef_matrix`
-/

open AlgebraicTopology Module Matrix

noncomputable section

namespace BordismB.ClosedOrientedManifold

variable {M : ClosedOrientedManifold (2 + 2)}

/-- The pairing of a class with the Poincaré dual of another is a cup product pairing. -/
theorem isCupPairing_kronecker_poincareDualMap (M : ClosedOrientedManifold (2 + 2)) :
    M.IsCupPairing (p := 2) (q := 2) ℤ
      ((singularCohomologyB.kronecker ℤ M.carrier ℤ 2).compl₂
        (M.poincareDualMap (q := 2) (p := 2))) := by
  obtain ⟨z, hz⟩ := M.exists_isFundamentalCycle
  exact ⟨z, hz, fun φ ψ =>
    (isPoincareDual_poincareDualMap (Submodule.Quotient.mk ψ)).kronecker_eq_linearCombination φ hz⟩

/-- The cup product pairing of the second cohomology of a closed oriented four-manifold is
symmetric. -/
theorem IsCupPairing.comm_two
    {β : LinearMap.BilinForm ℤ (singularCohomologyB ℤ M.carrier ℤ 2)}
    (h : M.IsCupPairing ℤ β) (a b : singularCohomologyB ℤ M.carrier ℤ 2) : β a b = β b a := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq b
  obtain ⟨z, hz, hβ⟩ := h
  have hm := cochainCupAux_sub_mem_singularCoboundaries (LinearMap.mul ℤ ℤ) (p := 2) (q := 2)
    φ.2 ψ.2
  obtain ⟨χ, hχ⟩ := mem_singularCoboundaries_succ.mp hm
  have h0 := congrArg (fun θ => Finsupp.linearCombination ℤ θ z) hχ
  simp only [LinearMap.flip_mul] at h0
  rw [linearCombination_singularCoboundary_eq, Manifold.IsFundamentalCycle.boundary_eq_zero hz,
    map_zero] at h0
  rw [hβ, hβ]
  have h1 : (-1 : ℤ) ^ (2 * 2) = 1 := by norm_num
  rw [h1, one_smul] at h0
  have h2 : ∀ f g : singularCochain M.carrier ℤ (2 + 2),
      Finsupp.linearCombination ℤ (f - g) z =
        Finsupp.linearCombination ℤ f z - Finsupp.linearCombination ℤ g z := fun f g => by
    simp only [Finsupp.linearCombination_apply, Pi.sub_apply, smul_sub, Finsupp.sum_sub]
  exact sub_eq_zero.1 ((h2 _ _).symm.trans h0.symm)

variable (M) in
/-- **The intersection form exists and is unique**: exactly one bilinear form on the second
cohomology modulo torsion induces the cup product pairing. -/
theorem existsUnique_intersectionForm :
    ∃! Q : LinearMap.BilinForm ℤ (singularCohomologyB ℤ M.carrier ℤ 2 ⧸
        Submodule.torsion ℤ (singularCohomologyB ℤ M.carrier ℤ 2)),
      M.IsCupPairing ℤ (Q.compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _)) := by
  set β : LinearMap.BilinForm ℤ (singularCohomologyB ℤ M.carrier ℤ 2) :=
    (singularCohomologyB.kronecker ℤ M.carrier ℤ 2).compl₂ (M.poincareDualMap (q := 2) (p := 2))
  have hker : ∀ γ : singularCohomologyB ℤ M.carrier ℤ 2 →ₗ[ℤ]
      Module.Dual ℤ (singularCohomologyB ℤ M.carrier ℤ 2),
      Submodule.torsion ℤ (singularCohomologyB ℤ M.carrier ℤ 2) ≤ LinearMap.ker γ := by
    intro γ a ha
    obtain ⟨r, hr⟩ := (Submodule.mem_torsion_iff a).1 ha
    refine LinearMap.mem_ker.2 (LinearMap.ext fun b => ?_)
    have h0 : (r : ℤ) * γ a b = 0 := by
      rw [← smul_eq_mul, ← LinearMap.smul_apply, ← map_smul,
        show (r : ℤ) • a = 0 from hr, map_zero, LinearMap.zero_apply]
    exact (mul_left_mem_nonZeroDivisors_eq_zero_iff r.2).1 h0
  refine ⟨β.liftQ₂ _ _ (hker β) (hker β.flip), ?_, fun Q hQ => ?_⟩
  · exact isCupPairing_kronecker_poincareDualMap M
  · have h := IsCupPairing.eq (k := 2) hQ (isCupPairing_kronecker_poincareDualMap M)
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ y
    exact LinearMap.congr_fun₂ h a b

variable (M) in
/-- The second cohomology modulo torsion is finitely generated. -/
theorem finite_cohomology_mod_torsion :
    Module.Finite ℤ (singularCohomologyB ℤ M.carrier ℤ 2 ⧸
      Submodule.torsion ℤ (singularCohomologyB ℤ M.carrier ℤ 2)) :=
  have : Module.Finite ℤ (singularCohomologyB ℤ M.carrier ℤ 2) :=
    finite_singularCohomologyB_of_pos (q := 1) (p := 1) M
  Module.Finite.of_surjective _ (Submodule.mkQ_surjective _)

variable (M) in
/-- The second cohomology modulo torsion is free. -/
theorem free_cohomology_mod_torsion :
    Module.Free ℤ (singularCohomologyB ℤ M.carrier ℤ 2 ⧸
      Submodule.torsion ℤ (singularCohomologyB ℤ M.carrier ℤ 2)) :=
  have := finite_cohomology_mod_torsion M
  inferInstance

variable {Q : LinearMap.BilinForm ℤ (singularCohomologyB ℤ M.carrier ℤ 2 ⧸
  Submodule.torsion ℤ (singularCohomologyB ℤ M.carrier ℤ 2))}

/-- The intersection form is symmetric. -/
theorem intersectionForm_comm
    (hQ : M.IsCupPairing ℤ (Q.compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _)))
    (x y : singularCohomologyB ℤ M.carrier ℤ 2 ⧸
      Submodule.torsion ℤ (singularCohomologyB ℤ M.carrier ℤ 2)) : Q x y = Q y x := by
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ y
  exact IsCupPairing.comm_two hQ a b

/-- **The intersection form is unimodular**: it identifies the second cohomology modulo torsion
with its dual. -/
theorem intersectionForm_bijective
    (hQ : M.IsCupPairing ℤ (Q.compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _))) :
    Function.Bijective Q := by
  have hsurj : Function.Surjective Q := by
    intro f
    let D := LinearEquiv.ofBijective _ (bijective_poincareDualMap (q := 1) (p := 1) M)
    obtain ⟨φ, hφ⟩ := exists_singularCocycleEval_eq
      ((f ∘ₗ Submodule.mkQ _) ∘ₗ D.symm.toLinearMap)
    refine ⟨Submodule.mkQ _ (Submodule.Quotient.mk φ), LinearMap.ext fun y => ?_⟩
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ y
    have h := IsCupPairing.eq (k := 2) hQ (isCupPairing_kronecker_poincareDualMap M)
    refine (LinearMap.congr_fun₂ h (Submodule.Quotient.mk φ) b).trans ?_
    refine (LinearMap.congr_fun hφ _).trans ?_
    exact congrArg (fun c => f (Submodule.mkQ _ c)) (D.symm_apply_apply b)
  have := finite_cohomology_mod_torsion M
  have := free_cohomology_mod_torsion M
  let e := (Module.Free.chooseBasis ℤ (singularCohomologyB ℤ M.carrier ℤ 2 ⧸
    Submodule.torsion ℤ (singularCohomologyB ℤ M.carrier ℤ 2))).toDualEquiv
  have hinj : Function.Injective (e.symm.toLinearMap ∘ₗ Q) :=
    OrzechProperty.injective_of_surjective_endomorphism _ (e.symm.surjective.comp hsurj)
  exact ⟨fun x y h => hinj (congrArg e.symm h), hsurj⟩

/-- **The matrix of a negative definite intersection form**: in a basis it is minus a symmetric
matrix of determinant one that is positive definite over the real numbers. -/
theorem exists_basis_posDef_matrix
    (hQ : M.IsCupPairing ℤ (Q.compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _)))
    (hneg : ∀ x, x ≠ 0 → Q x x < 0) :
    ∃ (n : ℕ) (b : Basis (Fin n) ℤ (singularCohomologyB ℤ M.carrier ℤ 2 ⧸
        Submodule.torsion ℤ (singularCohomologyB ℤ M.carrier ℤ 2)))
      (A : Matrix (Fin n) (Fin n) ℤ),
      A.IsSymm ∧ A.det = 1 ∧ (A.map (Int.castRingHom ℝ)).PosDef ∧
        ∀ x y, -Q x y = b.repr x ⬝ᵥ A *ᵥ b.repr y := by
  have := finite_cohomology_mod_torsion M
  have := free_cohomology_mod_torsion M
  let b := Module.finBasis ℤ (singularCohomologyB ℤ M.carrier ℤ 2 ⧸
    Submodule.torsion ℤ (singularCohomologyB ℤ M.carrier ℤ 2))
  set A := LinearMap.BilinForm.toMatrix b (-Q) with hAdef
  have hval : ∀ x y, -Q x y = b.repr x ⬝ᵥ A *ᵥ b.repr y := fun x y => by
    rw [hAdef, ← LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec]
    rfl
  have hA : A.IsSymm := Matrix.IsSymm.ext fun i j => by
    rw [hAdef, LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.toMatrix_apply]
    exact congrArg Neg.neg (intersectionForm_comm hQ _ _)
  have hdet : IsUnit A.det := by
    have hb : Function.Bijective ⇑(-Q) := neg_involutive.bijective.comp
      (intersectionForm_bijective hQ)
    let E := LinearEquiv.ofBijective (-Q) hb
    have hM : LinearMap.toMatrix b b.dualBasis E.toLinearMap = A := by
      ext i j
      rw [LinearMap.toMatrix_apply, Basis.dualBasis_repr, hAdef,
        LinearMap.BilinForm.toMatrix_apply]
      exact congrArg Neg.neg (intersectionForm_comm hQ (b j) (b i))
    rw [← hM]
    exact LinearEquiv.isUnit_det E b b.dualBasis
  have hpos : ∀ v : Fin _ → ℤ, v ≠ 0 → 0 < v ⬝ᵥ A *ᵥ v := fun v hv => by
    have hx : b.equivFun.symm v ≠ 0 := fun h => hv (b.equivFun.symm.injective (h.trans (map_zero _).symm))
    have h := hval (b.equivFun.symm v) (b.equivFun.symm v)
    rw [show ⇑(b.repr (b.equivFun.symm v)) = v from b.equivFun.apply_symm_apply v] at h
    rw [← h]
    exact neg_pos.2 (hneg _ hx)
  exact ⟨_, b, A, hA, Matrix.det_eq_one_of_forall_pos hA hdet hpos,
    Matrix.posDef_map_intCast_of_forall_pos hA hdet hpos, hval⟩

end BordismB.ClosedOrientedManifold

end
