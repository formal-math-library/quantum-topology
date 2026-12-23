import Canon.Lemmas.RingTheory.SymmetricAlgebraSmooth
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis

/-!
# Linear equations in a finite projective module

The solutions of linear equations in the extensions of scalars of a finite projective module are the
points of an algebra of finite type.

* `SymmetricAlgebra.exists_universal_solution`: the universal solution.
* `SymmetricAlgebra.exists_isDomain_universal_solution`: over a field, if there is a solution, the
  algebra is smooth and a domain.
-/

open TensorProduct

universe u v

variable {R : Type u} [CommRing R]

/-- The values of a functional on extensions of scalars are natural. -/
theorem AlgHom.rid_lTensor_rTensor {M A B : Type*} [AddCommMonoid M] [Module R M] [CommRing A]
    [Algebra R A] [CommRing B] [Algebra R B] (g : A →ₐ[R] B) (p : Module.Dual R M) (z : A ⊗[R] M) :
    TensorProduct.rid R B (p.lTensor B (g.toLinearMap.rTensor M z)) =
      g (TensorProduct.rid R A (p.lTensor A z)) := by
  induction z with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x m => simp

/-- **The universal solution of linear equations** in a finite projective module. -/
theorem SymmetricAlgebra.exists_universal_solution {M : Type u} [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] {ι : Type v} (p : ι → Module.Dual R M) (s : ι → R) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S) (u : S ⊗[R] M), Algebra.FiniteType R S ∧
      (∀ i, TensorProduct.rid R S ((p i).lTensor S u) = algebraMap R S (s i)) ∧
        ∀ (T : Type u) [CommRing T] [Algebra R T] (t : T ⊗[R] M),
          (∀ i, TensorProduct.rid R T ((p i).lTensor T t) = algebraMap R T (s i)) →
            ∃! g : S →ₐ[R] T, g.toLinearMap.rTensor M u = t := by
  obtain ⟨u, hu⟩ := exists_universal_tensor R M
  have := smooth (R := R) (M := Module.Dual R M)
  let I := Ideal.span (Set.range fun i ↦
    TensorProduct.rid R _ ((p i).lTensor _ u) - algebraMap R _ (s i))
  refine ⟨_ ⧸ I, inferInstance, inferInstance, (Ideal.Quotient.mkₐ R I).toLinearMap.rTensor M u,
    inferInstance, fun i ↦ ?_, fun T _ _ t ht ↦ ?_⟩
  · rw [AlgHom.rid_lTensor_rTensor, ← sub_eq_zero, ← (Ideal.Quotient.mkₐ R I).commutes, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩)
  · obtain ⟨g, hg, hgu⟩ := hu T t
    have hI : ∀ x ∈ I, g x = 0 := (Ideal.span_le (I := RingHom.ker g)).2 (by
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, g.commutes, ← g.rid_lTensor_rTensor, hg, ht,
        sub_self])
    have hmk (g' : (_ ⧸ I) →ₐ[R] T) :
        g'.toLinearMap.rTensor M ((Ideal.Quotient.mkₐ R I).toLinearMap.rTensor M u) =
          (g'.comp (Ideal.Quotient.mkₐ R I)).toLinearMap.rTensor M u :=
      (LinearMap.rTensor_comp_apply M _ _ u).symm
    refine ⟨Ideal.Quotient.liftₐ I g hI, (hmk _).trans ?_, fun g' hg' ↦ ?_⟩
    · rw [Ideal.Quotient.liftₐ_comp, hg]
    · exact Ideal.Quotient.algHom_ext _ ((hgu _ ((hmk g').symm.trans hg')).trans
        (Ideal.Quotient.liftₐ_comp I g hI).symm)

/-- **The solutions of solvable linear equations** over a field are the points of an affine
space. -/
theorem SymmetricAlgebra.exists_isDomain_universal_solution {K M : Type u} [Field K]
    [AddCommGroup M] [Module K M] [Module.Finite K M] {ι : Type v} [Finite ι]
    (p : ι → Module.Dual K M) (m : M) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra K S) (u : S ⊗[K] M), IsDomain S ∧
      Algebra.Smooth K S ∧
      (∀ i, TensorProduct.rid K S ((p i).lTensor S u) = algebraMap K S (p i m)) ∧
        ∀ (T : Type u) [CommRing T] [Algebra K T] (t : T ⊗[K] M),
          (∀ i, TensorProduct.rid K T ((p i).lTensor T t) = algebraMap K T (p i m)) →
            ∃! g : S →ₐ[K] T, g.toLinearMap.rTensor M u = t := by
  classical
  have := Fintype.ofFinite ι
  let N := LinearMap.ker (LinearMap.pi p)
  obtain ⟨u, hu⟩ := exists_universal_tensor K N
  have hm {T : Type u} [CommRing T] [Algebra K T] (i : ι) :
      TensorProduct.rid K T ((p i).lTensor T (1 ⊗ₜ m)) = algebraMap K T (p i m) := by
    simp [Algebra.algebraMap_eq_smul_one]
  have hN {T : Type u} [CommRing T] [Algebra K T] (t : T ⊗[K] M) :
      (∀ i, TensorProduct.rid K T ((p i).lTensor T t) = 0) ↔ ∃ s, N.subtype.lTensor T s = t := by
    refine Iff.trans ?_ (Module.Flat.lTensor_exact T (LinearMap.exact_subtype_ker_map _) t)
    rw [← (piScalarRight K K T ι).map_eq_zero_iff, funext_iff]
    refine forall_congr' fun i ↦ Eq.congr ?_ rfl
    induction t with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, Pi.add_apply]
    | tmul x y => simp
  refine ⟨_, inferInstance, inferInstance, N.subtype.lTensor _ u + 1 ⊗ₜ m, inferInstance, smooth,
    fun i ↦ ?_, fun T _ _ t ht ↦ ?_⟩
  · rw [map_add, map_add, (hN _).2 ⟨u, rfl⟩ i, hm, zero_add]
  · obtain ⟨s, hs⟩ := (hN (t - 1 ⊗ₜ m)).1 fun i ↦ by rw [map_sub, map_sub, ht, hm, sub_self]
    have h (g : SymmetricAlgebra K (Module.Dual K N) →ₐ[K] T) :
        g.toLinearMap.rTensor M (N.subtype.lTensor _ u + 1 ⊗ₜ m) = t ↔
          g.toLinearMap.rTensor N u = s := by
      rw [map_add, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one, ← eq_sub_iff_add_eq,
        ← hs, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
        ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply]
      exact (Module.Flat.lTensor_preserves_injective_linearMap _ N.injective_subtype).eq_iff
    simpa only [h] using hu T s
