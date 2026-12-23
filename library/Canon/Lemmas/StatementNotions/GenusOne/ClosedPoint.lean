/-
Points over the closed point of a local ring.
-/
import Canon.Lemmas.StatementNotions.GenusOne.ChartRing
import Canon.Lemmas.StatementNotions.GenusOne.TorusOrbits
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Points over the closed point

A projective scheme over a local ring has a point over the closed point. A finite covering that has
one rational point over the closed point is still local after a base change.

## Main results

* `StatementNotions.GenusOne.exists_comap_chartRing_eq`
* `StatementNotions.GenusOne.isLocalRing_tensorProduct`, `isLocalRing_tensorProduct_torusGerm`
-/

open IsLocalRing TensorProduct

namespace StatementNotions.GenusOne

/-- **A projective scheme over a local ring has a point over the closed point.** -/
theorem exists_comap_chartRing_eq {R L : Type*} [CommRing R] [IsLocalRing R] [Field L]
    [Algebra R L] {ι : Type*} [Finite ι] [Nonempty ι] (x : ι → L) :
    ∃ (l : ι) (P : Ideal (chartRing R x l)), P.IsPrime ∧
      P.comap (algebraMap R (chartRing R x l)) = maximalIdeal R := by
  obtain ⟨A, h, hA⟩ := IsLocalRing.exists_factor_valuationRing (algebraMap R L)
  obtain ⟨l, hl⟩ := Finite.exists_max fun i => A.valuation (x i)
  have h1 (y : chartRing R x l) : (y : L) ∈ A := by
    refine Algebra.adjoin_induction ?_ h (fun _ _ _ _ => add_mem) (fun _ _ _ _ => mul_mem) y.2
    rintro _ ⟨j, rfl⟩
    rw [← A.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (hl j) zero_le
  refine ⟨l, (maximalIdeal A).comap ((chartRing R x l).val.toRingHom.codRestrict A h1),
    inferInstance, ?_⟩
  rw [Ideal.comap_comap]
  exact maximalIdeal_comap (S := A) ((algebraMap R L).codRestrict A.toSubring h)

/-- **A finite covering with one rational point over the closed point** is local after a base
change. -/
theorem isLocalRing_tensorProduct {A S K : Type*} [CommRing A] [IsLocalRing A] [CommRing S]
    [IsLocalRing S] [CommRing K] [IsLocalRing K] [Algebra A S] [Algebra A K]
    [IsLocalHom (algebraMap A S)] [IsLocalHom (algebraMap A K)] [Algebra.IsIntegral A K]
    (hK : ∀ y : K, ∃ a : A, y - algebraMap A K a ∈ maximalIdeal K) : IsLocalRing (S ⊗[A] K) := by
  have : Nontrivial (S ⊗[A] K) := by
    let e : ResidueField A ≃+* ResidueField K :=
      .ofBijective (ResidueField.map (algebraMap A K)) ⟨RingHom.injective _, fun y => by
        obtain ⟨y, rfl⟩ := residue_surjective y
        obtain ⟨a, ha⟩ := hK y
        exact ⟨residue A a, (ResidueField.map_residue _ a).trans
          (Ideal.Quotient.eq.2 (sub_mem_comm_iff.1 ha))⟩⟩
    let g : K →ₐ[A] ResidueField S :=
      { ((ResidueField.map (algebraMap A S)).comp e.symm.toRingHom).comp (residue K) with
        commutes' a := (congrArg (ResidueField.map (algebraMap A S)) (e.symm_apply_eq.2
          (ResidueField.map_residue (algebraMap A K) a).symm : e.symm _ = residue A a)).trans
            (ResidueField.map_residue _ a) }
    exact (Algebra.TensorProduct.lift (IsScalarTower.toAlgHom A S (ResidueField S)) g
      fun _ _ => .all _ _).toRingHom.domain_nontrivial
  have hS (P : Ideal (S ⊗[A] K)) (hP : P.IsMaximal) :
      P.comap (algebraMap S (S ⊗[A] K)) = maximalIdeal S :=
    eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P)
  have hP (P : Ideal (S ⊗[A] K)) (hP : P.IsMaximal) :
      P.comap (Algebra.TensorProduct.includeRight : K →ₐ[A] S ⊗[A] K) = maximalIdeal K := by
    refine eq_maximalIdeal (Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := A) _ ?_)
    have h1 : (P.comap (Algebra.TensorProduct.includeRight : K →ₐ[A] S ⊗[A] K)).comap
        (algebraMap A K) = (P.comap (algebraMap S (S ⊗[A] K))).comap (algebraMap A S) := by
      ext a
      simp [Ideal.mem_comap]
    rw [h1, hS P hP, maximalIdeal_comap]
    infer_instance
  have key (t : S ⊗[A] K) : ∃ s : S, ∀ P : Ideal (S ⊗[A] K), P.IsMaximal → t - s ⊗ₜ 1 ∈ P := by
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, fun P _ => by simp⟩
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, fun P h => by
        rw [add_tmul, add_sub_add_comm]
        exact add_mem (ha P h) (hb P h)⟩
    | tmul s y =>
      obtain ⟨a, ha⟩ := hK y
      refine ⟨a • s, fun P h => ?_⟩
      have h1 := P.mul_mem_left (s ⊗ₜ 1) ((hP P h).ge ha)
      have h2 : s ⊗ₜ[A] (1 : K) * 1 ⊗ₜ (y - algebraMap A K a) = s ⊗ₜ y - (a • s) ⊗ₜ 1 := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, tmul_sub, smul_tmul,
          Algebra.algebraMap_eq_smul_one]
      exact h2 ▸ h1
  obtain ⟨P, h1⟩ := Ideal.exists_maximal (S ⊗[A] K)
  refine .of_unique_max_ideal ⟨P, h1, fun Q h2 => Ideal.ext fun t => ?_⟩
  obtain ⟨s, hs⟩ := key t
  have h3 (Q : Ideal (S ⊗[A] K)) (h : Q.IsMaximal) : t ∈ Q ↔ s ∈ maximalIdeal S := by
    rw [← hS Q h, Ideal.mem_comap, ← sub_add_cancel t (s ⊗ₜ 1), Q.add_mem_iff_right (hs Q h)]
    rfl
  rw [h3 Q h2, h3 P h1]

/-- **The functions on the pairs of a point and an eigenvalue** are local after a base change. -/
theorem isLocalRing_tensorProduct_torusGerm {k Λ : Type*} [Field k] [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {W : Subgroup (Λ ≃ₗ[ℤ] Λ)} [Finite W]
    {s : Multiplicative Λ →* kˣ} {R S : Type*} [CommRing R] [Algebra (stableGerms W s) R]
    [IsLocalHom (algebraMap (stableGerms W s) R)] [CommRing S] [IsLocalRing S] [Algebra R S]
    [IsLocalHom (algebraMap R S)] : IsLocalRing (S ⊗[R] (R ⊗[stableGerms W s] torusGerm k Λ)) := by
  let _ : Algebra (stableGerms W s) S := ((algebraMap R S).comp (algebraMap _ R)).toAlgebra
  have : IsScalarTower (stableGerms W s) R S := .of_algebraMap_eq fun _ => rfl
  have : IsLocalHom (algebraMap (stableGerms W s) S) :=
    RingHom.isLocalHom_comp (algebraMap R S) (algebraMap _ R)
  have := isLocalRing_tensorProduct (A := stableGerms W s) (S := S) (K := torusGerm k Λ) fun y =>
    (torusGerm.exists_sub_algebraMap_mem_maximalIdeal y).imp' (algebraMap k _) fun _ h => h
  exact (Algebra.TensorProduct.cancelBaseChange (stableGerms W s) R R S
    (torusGerm k Λ)).symm.toRingEquiv.isLocalRing

end StatementNotions.GenusOne
