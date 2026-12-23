/-
Quasi-isomorphic complexes of based free modules have the same torsion up to a unit.
-/
import Canon.Lemmas.Torsion.Contraction
import Canon.Lemmas.Torsion.MappingCone

/-!
# The torsion of quasi-isomorphic complexes of based free modules

Let `f : C' → C` be a chain map of complexes of matrices over a commutative ring `R` that vanish
above some degree, and suppose that `f` induces an isomorphism on the homology. The mapping cone
of `f` is then an exact complex of free modules, hence contractible
(`Torsion.exists_contraction_of_exact`), so that after every change of scalars to a field `K` it
is acyclic and its torsion is the image of a unit of `R`
(`Torsion.exists_unit_acyclicTorsion_of_contraction`). Since the torsion of the cone is, up to the
sign, the quotient of the torsions of `K ⊗ C` and `K ⊗ C'`
(`Torsion.exists_acyclicTorsion_coneMatrix_eq`), these two torsions differ by the image of a unit
of `R`: `Torsion.exists_unit_acyclicTorsion_eq_of_quasiIso`.
-/

open CategoryTheory

namespace Torsion

section QuasiIso

variable {R : Type*} [CommRing R] {K : Type*} [Field K] (ι : R →+* K)

/-- **Quasi-isomorphic complexes of based free modules have the same torsion up to a unit.**
Let `C` and `C'` be complexes of matrices over a commutative ring `R` that vanish above degree
`m`, and `f : C' → C` a chain map that induces an isomorphism on the homology. Then, for every
homomorphism `ι` from `R` to a field `K`, the complex `K ⊗ C` is acyclic exactly when `K ⊗ C'`
is, and the torsions of the two complexes in the standard bases differ by the image of a unit
of `R`. -/
theorem exists_unit_acyclicTorsion_eq_of_quasiIso {N N' : ℕ → ℕ}
    (M : ∀ i, Matrix (Fin (N i)) (Fin (N (i + 1))) R) (hM : ∀ i, M i * M (i + 1) = 0)
    (M' : ∀ i, Matrix (Fin (N' i)) (Fin (N' (i + 1))) R) (hM' : ∀ i, M' i * M' (i + 1) = 0)
    (f : ∀ i, Matrix (Fin (N i)) (Fin (N' i)) R) (hf : ∀ i, M i * f (i + 1) = f i * M' i)
    (hsurj₀ : ∀ x : Fin (N 0) → R, ∃ y w, x = (f 0).mulVec y + (M 0).mulVec w)
    (hinj₀ : ∀ y : Fin (N' 0) → R, (∃ w, (f 0).mulVec y = (M 0).mulVec w) →
      ∃ v, y = (M' 0).mulVec v)
    (hsurj : ∀ i (x : Fin (N (i + 1)) → R), (M i).mulVec x = 0 →
      ∃ y w, (M' i).mulVec y = 0 ∧ x = (f (i + 1)).mulVec y + (M (i + 1)).mulVec w)
    (hinj : ∀ i (y : Fin (N' (i + 1)) → R), (M' i).mulVec y = 0 →
      (∃ w, (f (i + 1)).mulVec y = (M (i + 1)).mulVec w) → ∃ v, y = (M' (i + 1)).mulVec v)
    (m : ℕ) (hm : ∀ i, m < i → N i = 0) (hm' : ∀ i, m < i → N' i = 0) :
    ((matrixComplex (fun i => (M i).map ι) (map_mul_map_eq_zero ι hM)).Acyclic ↔
        (matrixComplex (fun i => (M' i).map ι) (map_mul_map_eq_zero ι hM')).Acyclic) ∧
      ∃ u : Rˣ,
        acyclicTorsion (matrixComplex (fun i => (M i).map ι) (map_mul_map_eq_zero ι hM))
            (matrixBasis _ _ fun _ => Equiv.refl _) =
          ι u * acyclicTorsion (matrixComplex (fun i => (M' i).map ι) (map_mul_map_eq_zero ι hM'))
            (matrixBasis _ _ fun _ => Equiv.refl _) := by
  -- the mapping cone over `R` is exact, hence contractible, hence has a unit for torsion
  have hMc := coneMatrix_mul M M' f hM hM' hf
  obtain ⟨s, hs0, hs⟩ := exists_contraction_of_exact (coneMatrix M M' f) hMc
    (exists_coneMatrix_mulVec_eq_zero M M' f hsurj₀)
    (exists_coneMatrix_mulVec_eq M M' f hf hinj₀ hsurj hinj)
  have hmc : ∀ i, m + 1 < i → N i + shiftRank N' i = 0 := by
    intro i hi
    cases i with
    | zero => omega
    | succ i =>
      have h1 := hm (i + 1) (by omega)
      have h2 := hm' i (by omega)
      show N (i + 1) + N' i = 0
      omega
  obtain ⟨hcone, u, hu⟩ := exists_unit_acyclicTorsion_of_contraction ι (coneMatrix M M' f) hMc s
    hs0 hs (m + 1) hmc
  -- the mapping cone over `K`
  have hφ : ∀ i, (M i).map ι * (f (i + 1)).map ι = (f i).map ι * (M' i).map ι := fun i => by
    rw [← Matrix.map_mul, ← Matrix.map_mul, hf i]
  have key : ∀ (Mc : ∀ i, Matrix (Fin (N i + shiftRank N' i))
      (Fin (N (i + 1) + shiftRank N' (i + 1))) K) (hMc' : ∀ i, Mc i * Mc (i + 1) = 0),
      Mc = coneMatrix (fun i => (M i).map ι) (fun i => (M' i).map ι) (fun i => (f i).map ι) →
      (matrixComplex Mc hMc').Acyclic → ∀ t : K,
      acyclicTorsion (matrixComplex Mc hMc') (matrixBasis _ _ fun _ => Equiv.refl _) = t →
      ((matrixComplex (fun i => (M i).map ι) (map_mul_map_eq_zero ι hM)).Acyclic ↔
        (matrixComplex (fun i => (M' i).map ι) (map_mul_map_eq_zero ι hM')).Acyclic) ∧
      ((matrixComplex (fun i => (M i).map ι) (map_mul_map_eq_zero ι hM)).Acyclic →
        (matrixComplex (fun i => (M' i).map ι) (map_mul_map_eq_zero ι hM')).Acyclic →
        ∃ ν : ℕ, t = (-1) ^ ν *
          (acyclicTorsion (matrixComplex (fun i => (M i).map ι) (map_mul_map_eq_zero ι hM))
              (matrixBasis _ _ fun _ => Equiv.refl _) *
            (acyclicTorsion (matrixComplex (fun i => (M' i).map ι) (map_mul_map_eq_zero ι hM'))
              (matrixBasis _ _ fun _ => Equiv.refl _))⁻¹)) := by
    rintro _ _ rfl hcone' t ht
    refine ⟨acyclic_iff_of_acyclic_cone _ _ _ _ _ hφ hcone', fun hC hC' => ?_⟩
    obtain ⟨ν, hν⟩ := exists_acyclicTorsion_coneMatrix_eq _ _ _ _ _ hφ hC hC' hcone' m hm hm'
    exact ⟨ν, ht ▸ hν⟩
  obtain ⟨hiff, htors⟩ := key _ (map_mul_map_eq_zero ι hMc)
    (funext fun i => coneMatrix_map M M' f ι i) hcone _ hu
  refine ⟨hiff, ?_⟩
  by_cases hC : (matrixComplex (fun i => (M i).map ι) (map_mul_map_eq_zero ι hM)).Acyclic
  · obtain ⟨ν, hν⟩ := htors hC (hiff.1 hC)
    have hu0 : ι u ≠ 0 := (u.isUnit.map ι).ne_zero
    have hτ' : acyclicTorsion (matrixComplex (fun i => (M' i).map ι) (map_mul_map_eq_zero ι hM'))
        (matrixBasis _ _ fun _ => Equiv.refl _) ≠ 0 := by
      intro h0
      rw [h0, inv_zero, mul_zero, mul_zero] at hν
      exact hu0 hν
    have hsq : ((-1 : K) ^ ν) * ((-1 : K) ^ ν) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    refine ⟨(-1) ^ ν * u, ?_⟩
    rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, map_mul, map_pow,
      map_neg, map_one, hν, ← mul_assoc, hsq, one_mul, inv_mul_cancel_right₀ hτ']
  · exact ⟨1, by
      rw [acyclicTorsion_of_not_acyclic _ hC,
        acyclicTorsion_of_not_acyclic _ fun h => hC (hiff.2 h), mul_zero]⟩

end QuasiIso

end Torsion
