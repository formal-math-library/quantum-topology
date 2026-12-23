import Canon.Lemmas.Supplements.EtaleCohomology.FiniteClasses
import Canon.Lemmas.StatementNotions.EtaleCohomology.RestrictScalars

/-!
# Torsion classes of an algebra with finite cohomology

## Main results

* `Supplements.EtaleCohomology.HasFiniteClasses.exists_finite`: finitely many elements represent
  all torsion classes.
* `Supplements.EtaleCohomology.exists_isTorsionBoundary_pow`: the torsion classes for all powers
  of a number vanish in large degrees.
-/

open StatementNotions.EtaleCohomology ComparisonTheorems.GeometricCanonicalBasis CategoryTheory

namespace Supplements.EtaleCohomology

universe u v

variable {k A : Type u} [CommRing k] [CommRing A] [i : Algebra k A] {N : ℕ}

section

variable {J : FlasqueComplex.{u, v} k}

/-- If the cohomology is finite, then finitely many elements represent all torsion classes. -/
theorem HasFiniteClasses.exists_finite (h : HasFiniteClasses (J.torsionComplex N) (.of k A))
    (n : ℕ) : ∃ s : Set (J.obj n A), s.Finite ∧ ∀ w, N • w = 0 → J.d n _ w = 0 →
      ∃ w' ∈ s, J.IsTorsionBoundary N n (w - w') :=
  match n with
  | 0 => by
    obtain ⟨m, b, hb⟩ := h.1 (.negSucc 0)
    let b' : Fin m → (nsmulAddMonoidHom N : J.obj 0 A →+ J.obj 0 A).ker := b
    refine ⟨_, Set.finite_range fun i ↦ (b' i).1, fun w hw hw' ↦ ?_⟩
    obtain ⟨i, y, hy⟩ := hb (⟨w, hw⟩ : (nsmulAddMonoidHom N : J.obj 0 A →+ J.obj 0 A).ker)
      (Subtype.ext hw')
    exact ⟨_, ⟨i, rfl⟩, (congr_arg Subtype.val hy).symm⟩
  | n + 1 => by
    obtain ⟨m, b, hb⟩ := h.1 n
    let b' : Fin m → (nsmulAddMonoidHom N : J.obj (n + 1) A →+ J.obj (n + 1) A).ker := b
    refine ⟨_, Set.finite_range fun i ↦ (b' i).1, fun w hw hw' ↦ ?_⟩
    obtain ⟨i, y, hy⟩ :=
      hb (⟨w, hw⟩ : (nsmulAddMonoidHom N : J.obj (n + 1) A →+ J.obj (n + 1) A).ker)
        (Subtype.ext hw')
    exact ⟨_, ⟨i, rfl⟩, y.1, y.2, congr_arg Subtype.val hy⟩

/-- If the cohomology is finite, then it vanishes in large degrees. -/
theorem HasFiniteClasses.exists_isTorsionBoundary
    (h : HasFiniteClasses (J.torsionComplex N) (.of k A)) :
    ∃ b, ∀ n ≥ b, ∀ w : J.obj (n + 1) A, N • w = 0 → J.d (n + 1) _ w = 0 →
      J.IsTorsionBoundary N (n + 1) w := by
  obtain ⟨b, hb⟩ := h.2
  refine ⟨b.toNat, fun n hn w hw hw' ↦ ?_⟩
  obtain ⟨y, hy⟩ := hasClassesLE_one_iff.1 (hb n (by omega))
    (⟨w, hw⟩ : (nsmulAddMonoidHom N : J.obj (n + 1) A →+ J.obj (n + 1) A).ker) (Subtype.ext hw')
  exact ⟨y.1, y.2, congr_arg Subtype.val hy⟩

/-- Restriction of scalars preserves the finiteness of the cohomology. -/
theorem HasFiniteClasses.of_restrictScalars {R : Type u} [CommRing R] [Algebra k R] [Algebra R A]
    [IsScalarTower k R A]
    (h : HasFiniteClasses ((J.restrictScalars R).torsionComplex N) (.of R A)) :
    HasFiniteClasses (J.torsionComplex N) (.of k A) := by
  have hi : ((algebraMap R A).comp (algebraMap k R)).toAlgebra = i :=
    Algebra.algebra_ext _ _ fun r ↦ (IsScalarTower.algebraMap_apply k R A r).symm
  let i' : Algebra k A := ((algebraMap R A).comp (algebraMap k R)).toAlgebra
  obtain rfl : i' = i := hi
  have key (n : ℤ) (m : ℕ)
      (h : HasClassesLE ((J.restrictScalars R).torsionComplex N) n m (.of R A)) :
      HasClassesLE (J.torsionComplex N) n m (.of k A) :=
    match n with
    | .ofNat n => h
    | .negSucc 0 => h
    | .negSucc 1 => h
    | .negSucc (n + 2) => h
  exact ⟨fun n ↦ (h.1 n).imp fun m ↦ key n m, h.2.imp fun b h n hn ↦ key n 1 (h n hn)⟩

end

/-- If the cohomology of the `N`-torsion elements is finite, then the torsion classes for all powers
of `N` vanish in large degrees. -/
theorem exists_isTorsionBoundary_pow {J : UnitsResolution.{u, v} k} (hN : N ≠ 0)
    (h : HasFiniteClasses (J.torsionComplex N) (.of k A)) :
    ∃ b, ∀ n ≥ b, ∀ (m : ℕ) (w : J.obj (n + 1) A), N ^ m • w = 0 → J.d (n + 1) _ w = 0 →
      J.IsTorsionBoundary (N ^ m) (n + 1) w := by
  obtain ⟨b, hb⟩ := h.exists_isTorsionBoundary
  refine ⟨b, fun n hn m ↦ ?_⟩
  induction m with
  | zero => exact fun w hw _ ↦ ⟨0, smul_zero _, by simpa using hw.symm⟩
  | succ m ih =>
    intro w hw hw'
    obtain ⟨y, hy, hyw⟩ := ih (N • w) (by rwa [smul_smul, ← pow_succ])
      (by rw [map_nsmul, hw', smul_zero])
    obtain ⟨y, rfl⟩ := J.exists_nsmul_eq hN y
    obtain ⟨z, hz, hzw⟩ := hb n hn (w - J.d n A y)
      (by rw [smul_sub, ← hyw, map_nsmul, sub_self]) (by rw [map_sub, hw', J.d_d, sub_self])
    refine ⟨y + z, ?_, ?_⟩
    · rw [smul_add, pow_succ, mul_smul, hy, mul_smul, hz, smul_zero, add_zero]
    · rw [map_add, hzw, add_sub_cancel]

end Supplements.EtaleCohomology
