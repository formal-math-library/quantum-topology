/-
The torsion of the coordinate mapping cone after extension of scalars.
-/
import Canon.Lemmas.Torsion.ConeQuasiIso
import Canon.Lemmas.Torsion.TwoTerm

/-!
# The torsion of the cone of based free complexes

If the source of a chain map of based free complexes becomes acyclic over a field, the torsion of
the mapping cone is, up to sign, the quotient of the torsions of target and source, whether or not
the target becomes acyclic.  With `Torsion.exists_coneMatrix_quasiIso` this is the multiplicativity
of torsion in a short exact sequence of complexes given only up to quasi-isomorphism.
-/

open CategoryTheory

namespace Torsion

universe u

section Field

variable {F : Type u} [Field F] {N N' : ℕ → ℕ}
  (A : ∀ i, Matrix (Fin (N i)) (Fin (N (i + 1))) F) (hA : ∀ i, A i * A (i + 1) = 0)
  (A' : ∀ i, Matrix (Fin (N' i)) (Fin (N' (i + 1))) F) (hA' : ∀ i, A' i * A' (i + 1) = 0)
  (φ : ∀ i, Matrix (Fin (N i)) (Fin (N' i)) F) (hφ : ∀ i, A i * φ (i + 1) = φ i * A' i)

/-- The cone of a chain map of acyclic complexes of matrices is acyclic. -/
theorem acyclic_coneMatrix (hC : (matrixComplex A hA).Acyclic)
    (hC' : (matrixComplex A' hA').Acyclic) :
    (matrixComplex (coneMatrix A A' φ) (coneMatrix_mul A A' φ hA hA' hφ)).Acyclic := by
  rw [acyclic_matrixComplex_iff_forall_exists] at hC hC' ⊢
  obtain ⟨a0, a1⟩ := hC
  obtain ⟨b0, b1⟩ := hC'
  refine ⟨fun v => ?_, fun i v hv => ?_⟩
  · obtain ⟨x, y, rfl⟩ := exists_eq_append v
    obtain ⟨w, hw⟩ := a0 x
    refine ⟨Fin.append w (0 : Fin (shiftRank N' (0 + 1)) → F), ?_⟩
    refine (coneMatrix_mulVec_append _ _ _ 0 w _).trans ?_
    simp only [Matrix.mulVec_zero, smul_zero, add_zero, hw]
    exact append_eq_append_iff.2 ⟨rfl, funext fun j => j.elim0⟩
  · obtain ⟨x, y, rfl⟩ := exists_eq_append v
    rw [coneMatrix_mulVec_append, ← append_zero_zero, append_eq_append_iff] at hv
    obtain ⟨t, ht⟩ : ∃ t, (shiftMatrix A' (i + 1)).mulVec t = y := by
      cases i with
      | zero => exact b0 y
      | succ k => exact b1 k y hv.2
    have hx : (A i).mulVec (x - (-1 : F) ^ (i + 1) • (φ (i + 1)).mulVec t) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hφ i,
        ← Matrix.mulVec_mulVec, show (A' i).mulVec t = y from ht, pow_succ, mul_neg_one, neg_smul,
        sub_neg_eq_add]
      exact hv.1
    obtain ⟨w, hw⟩ := a1 i _ hx
    refine ⟨Fin.append w t, ?_⟩
    rw [coneMatrix_mulVec_append, hw, ht, sub_add_cancel]

/-- **The torsion of a mapping cone with acyclic source** is, up to sign, the quotient of the
torsions of target and source; both sides vanish unless the target is acyclic. -/
theorem exists_acyclicTorsion_coneMatrix_eq_div (hC' : (matrixComplex A' hA').Acyclic) (m : ℕ)
    (hm : ∀ i, m < i → N i = 0) (hm' : ∀ i, m < i → N' i = 0) :
    ∃ ν : ℕ,
      acyclicTorsion (matrixComplex (coneMatrix A A' φ) (coneMatrix_mul A A' φ hA hA' hφ))
          (matrixBasis _ _ fun _ => Equiv.refl _) =
        (-1) ^ ν * (acyclicTorsion (matrixComplex A hA) (matrixBasis _ _ fun _ => Equiv.refl _) *
          (acyclicTorsion (matrixComplex A' hA') (matrixBasis _ _ fun _ => Equiv.refl _))⁻¹) := by
  by_cases hC : (matrixComplex A hA).Acyclic
  · exact exists_acyclicTorsion_coneMatrix_eq A hA A' hA' φ hφ hC hC'
      (acyclic_coneMatrix A hA A' hA' φ hφ hC hC') m hm hm'
  · refine ⟨0, ?_⟩
    have hcone : ¬ (matrixComplex (coneMatrix A A' φ) (coneMatrix_mul A A' φ hA hA' hφ)).Acyclic :=
      fun h => hC ((acyclic_iff_of_acyclic_cone A hA A' hA' φ hφ h).2 hC')
    have hmc : ∀ i, m + 1 < i → N i + shiftRank N' i = 0 := by
      intro i hi
      cases i with
      | zero => omega
      | succ i =>
        have h1 := hm (i + 1) (by omega)
        have h2 := hm' i (by omega)
        show N (i + 1) + N' i = 0
        omega
    rw [(acyclicTorsion_eq_zero_iff _ (m + 1) hmc).2 hcone,
      (acyclicTorsion_eq_zero_iff _ m hm).2 hC, zero_mul, mul_zero]

end Field

section Coord

variable {R : Type u} [CommRing R] {K : Type u} [Field K] (ι : R →+* K)
  {P Q : ChainComplex (ModuleCat.{u} R) ℕ} {N N' : ℕ → ℕ}
  (c : ∀ n, Module.Basis (Fin (N' n)) R (P.X n)) (b : ∀ n, Module.Basis (Fin (N n)) R (Q.X n))

/-- The standard basis of a coordinate complex. -/
noncomputable def coordBasis {L : ℕ → ℕ} (M : ∀ i, Matrix (Fin (L i)) (Fin (L (i + 1))) R)
    (hM : ∀ i, M i * M (i + 1) = 0) (n : ℕ) :
    Module.Basis (Fin (L n)) R ((coordComplex M hM).X n) :=
  Pi.basisFun R (Fin (L n))

/-- The differentials of a coordinate complex have the given matrices in the standard bases. -/
theorem basisMatrix_coordComplex {L : ℕ → ℕ} (M : ∀ i, Matrix (Fin (L i)) (Fin (L (i + 1))) R)
    (hM : ∀ i, M i * M (i + 1) = 0) :
    basisMatrix (coordComplex M hM) (coordBasis M hM) = M := by
  funext i
  ext a j
  unfold basisMatrix
  rw [LinearMap.toMatrix_apply]
  refine (congrArg (fun w => (coordBasis M hM i).repr w a)
    (coordComplex_d_hom M hM i (coordBasis M hM (i + 1) j))).trans ?_
  change (Pi.basisFun R (Fin (L i))).repr ((M i).mulVec (Pi.basisFun R (Fin (L (i + 1))) j)) a = _
  rw [Pi.basisFun_apply, Pi.basisFun_repr, Matrix.mulVec_single_one]
  rfl

/-- **Multiplicativity**: after extension of scalars the torsion of the coordinate cone is, up to
sign, the quotient of the torsions of target and source. -/
theorem exists_acyclicTorsion_extendScalars_cone_eq
    (f : ∀ i, Matrix (Fin (N i)) (Fin (N' i)) R)
    (hf : ∀ i, basisMatrix Q b i * f (i + 1) = f i * basisMatrix P c i) (m : ℕ)
    (hm : ∀ i, m < i → N i = 0) (hm' : ∀ i, m < i → N' i = 0)
    (hP : acyclicTorsion (ExtendScalars.complex ι P) (fun n => ExtendScalars.basis ι (c n)) ≠ 0) :
    ∃ ν : ℕ,
      acyclicTorsion
          (ExtendScalars.complex ι (coordComplex (coneMatrix (basisMatrix Q b) (basisMatrix P c) f)
            (coneMatrix_mul _ _ f (basisMatrix_mul Q b) (basisMatrix_mul P c) hf)))
          (fun n => ExtendScalars.basis ι (coordBasis _ _ n)) =
        (-1) ^ ν *
          (acyclicTorsion (ExtendScalars.complex ι Q) (fun n => ExtendScalars.basis ι (b n)) *
            (acyclicTorsion (ExtendScalars.complex ι P)
              (fun n => ExtendScalars.basis ι (c n)))⁻¹) := by
  have hmc : ∀ i, m + 1 < i → N i + shiftRank N' i = 0 := by
    intro i hi
    cases i with
    | zero => omega
    | succ i =>
      have h1 := hm (i + 1) (by omega)
      have h2 := hm' i (by omega)
      show N (i + 1) + N' i = 0
      omega
  have hφ : ∀ i, (basisMatrix Q b i).map ι * (f (i + 1)).map ι =
      (f i).map ι * (basisMatrix P c i).map ι := fun i => by
    rw [← Matrix.map_mul, ← Matrix.map_mul, hf i]
  obtain ⟨hiffP, hτP⟩ := acyclicTorsion_extendScalars_eq_matrixComplex ι P c m hm'
  rw [hτP] at hP ⊢
  have hC' : (matrixComplex (fun i => (basisMatrix P c i).map ι)
      (map_mul_map_eq_zero ι (basisMatrix_mul P c))).Acyclic := by
    by_contra h
    exact hP ((acyclicTorsion_eq_zero_iff _ m hm').2 h)
  obtain ⟨ν, hν⟩ := exists_acyclicTorsion_coneMatrix_eq_div _
    (map_mul_map_eq_zero ι (basisMatrix_mul Q b)) _ _ (fun i => (f i).map ι) hφ hC' m hm hm'
  refine ⟨ν, ?_⟩
  rw [(acyclicTorsion_extendScalars_eq_matrixComplex ι Q b m hm).2,
    (acyclicTorsion_extendScalars_eq_matrixComplex ι _ (coordBasis _ _) (m + 1) hmc).2, ← hν]
  have e : (fun i => (basisMatrix (coordComplex (coneMatrix (basisMatrix Q b) (basisMatrix P c) f)
      (coneMatrix_mul _ _ f (basisMatrix_mul Q b) (basisMatrix_mul P c) hf)) (coordBasis _ _) i).map
      ι) = coneMatrix (fun i => (basisMatrix Q b i).map ι) (fun i => (basisMatrix P c i).map ι)
        fun i => (f i).map ι := by
    rw [basisMatrix_coordComplex]
    exact funext fun i => coneMatrix_map _ _ _ ι i
  congr! 2

end Coord

end Torsion
