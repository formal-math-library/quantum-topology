/-
Affine varieties with an action as closed subsets of affine spaces.
-/
import Canon.Lemmas.MatrixFactorization.ProductSpace
import Mathlib.RingTheory.Nullstellensatz

/-!
# Spaces with an action of `G × B^ℓ × T_sc` as closed subsets

An affine variety, given by its points and its regular functions, is a closed subset of an affine
space, and its regular functions are the restrictions of the polynomials.  So the affine varieties
with an action of `G × B^ℓ × T_sc` are the closed subsets of affine spaces on which this group acts
so that the coordinates of `h • z` are regular functions of `h` and `z`.

## Main results

* `MatrixFactorization.isCoordinateRing_iff`
* `MatrixFactorization.BorelSpace.exists_equiv_iff`
-/

open Function MvPolynomial Set

namespace MatrixFactorization

section CoordinateRing

variable {Z : Type*} {R : Subalgebra ℂ (Z → ℂ)} {N : ℕ}

/-- Polynomials in functions, evaluated at a point. -/
private theorem apply_eq_aeval (φ : MvPolynomial (Fin N) ℂ →ₐ[ℂ] Z → ℂ)
    (p : MvPolynomial (Fin N) ℂ) (z : Z) : φ p z = aeval (fun i => φ (X i) z) p := by
  have h : (Pi.evalAlgHom ℂ (fun _ : Z => ℂ) z).comp φ = aeval fun i => φ (X i) z :=
    algHom_ext fun i => by simp
  exact DFunLike.congr_fun h p

/-- **Coordinate rings** are the restrictions of the polynomials to closed subsets of affine
spaces. -/
theorem isCoordinateRing_iff : IsCoordinateRing R ↔ ∃ (N : ℕ) (e : Z → Fin N → ℂ), Injective e ∧
    (∃ I : Ideal (MvPolynomial (Fin N) ℂ), range e = zeroLocus ℂ I) ∧
      R = Algebra.adjoin ℂ (range fun i z => e z i) := by
  constructor
  · rintro ⟨hR, inj, surj⟩
    obtain ⟨N, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1
      ((Subalgebra.fg_iff_finiteType R).1 hR)
    have h := apply_eq_aeval (R.val.comp φ)
    refine ⟨N, fun z i => (φ (X i)).1 z, fun z z' hz => inj (AlgHom.ext fun a => ?_),
      ⟨RingHom.ker φ, Subset.antisymm ?_ fun x hx => ?_⟩, ?_⟩
    · obtain ⟨p, rfl⟩ := hφ a
      exact (h p z).trans ((congrArg (fun x => aeval x p) hz).trans (h p z').symm)
    · rintro _ ⟨z, rfl⟩ p hp
      exact (h p z).symm.trans (congrArg (fun a : R => a.1 z) hp)
    · obtain ⟨z, hz⟩ := surj (φ.liftOfSurjective hφ (aeval x) hx)
      exact ⟨z, funext fun i => (DFunLike.congr_fun hz (φ (X i))).trans
        ((AlgHom.liftOfSurjective_apply ..).trans (aeval_X ..))⟩
    · have h1 : R.val.comp φ = aeval fun i => (φ (X i)).1 := algHom_ext fun i => by simp
      rw [Algebra.adjoin_range_eq_range_aeval, ← h1, AlgHom.range_comp,
        (AlgHom.range_eq_top φ).2 hφ, Algebra.map_top, Subalgebra.range_val]
  · rintro ⟨N, e, he, ⟨I, hI⟩, rfl⟩
    refine isCoordinateRing_adjoin (Subalgebra.fg_def.2 ⟨_, finite_range _, rfl⟩)
      (fun z z' hz => he (funext fun i => hz _ ⟨i, rfl⟩)) fun χ => ?_
    let φ : MvPolynomial (Fin N) ℂ →ₐ[ℂ] Algebra.adjoin ℂ (range fun i (z : Z) => e z i) :=
      aeval fun i => ⟨_, Algebra.subset_adjoin ⟨i, rfl⟩⟩
    obtain ⟨z, hz⟩ : (fun i => χ (φ (X i))) ∈ range e := by
      rw [hI]
      intro p hp
      have h1 : φ p = 0 := Subtype.ext <| funext fun z => by
        refine (apply_eq_aeval ((Subalgebra.val _).comp φ) p z).trans ?_
        simpa [φ] using hI.subset ⟨z, rfl⟩ p hp
      have h2 : χ.comp φ = aeval fun i => χ (φ (X i)) := algHom_ext fun i => by simp
      exact (DFunLike.congr_fun h2 p).symm.trans ((congrArg χ h1).trans (map_zero χ))
    refine ⟨z, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact ((congrFun hz i).trans (congrArg χ (aeval_X ..))).symm

end CoordinateRing

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ}

/-- **Affine varieties with an action** of `G × B^ℓ × T_sc` are the closed subsets of affine spaces
on which the group acts so that the coordinates of `h • z` are regular functions of `h` and `z`. -/
theorem BorelSpace.exists_equiv_iff (hG : IsAlgebraicGroup R₀) {Z : Type}
    [MulAction (EquivGroup G n ℓ) Z] {R : Subalgebra ℂ (Z → ℂ)} :
    (∃ (S : BorelSpace G R₀ n ℓ) (φ : S.Point ≃ Z),
      (∀ (h : EquivGroup G n ℓ) z, φ (h • z) = h • φ z) ∧ ∀ f, f ∈ R ↔ f ∘ φ ∈ S.ring) ↔
      ∃ (N : ℕ) (e : Z → Fin N → ℂ), Injective e ∧
        (∃ I : Ideal (MvPolynomial (Fin N) ℂ), range e = zeroLocus ℂ I) ∧
          R = Algebra.adjoin ℂ (range fun i z => e z i) ∧
            ∀ i, (fun p : EquivGroup G n ℓ × Z => e (p.1 • p.2) i) ∈
              prodRing (equivGroupRing R₀ n ℓ) R := by
  constructor
  · rintro ⟨S, φ, hφ, hR⟩
    obtain ⟨N, e, he, ⟨I, hI⟩, h⟩ := isCoordinateRing_iff.1 S.variety
    let ψ : (S.Point → ℂ) →ₐ[ℂ] Z → ℂ := AlgHom.pi fun z => Pi.evalAlgHom ℂ (fun _ => ℂ) (φ.symm z)
    have hψ : S.ring.map ψ = R := SetLike.ext fun f => by
      rw [hR]
      refine ⟨?_, fun hf => ⟨_, hf, funext fun z => congrArg f (φ.apply_symm_apply z)⟩⟩
      rintro ⟨g, hg, rfl⟩
      simpa [ψ, comp_def] using hg
    refine ⟨N, fun z => e (φ.symm z), he.comp φ.symm.injective,
      ⟨I, (φ.symm.surjective.range_comp e).trans hI⟩, ?_, fun i => ?_⟩
    · rw [← hψ, h, AlgHom.map_adjoin, ← range_comp]
      rfl
    · have h1 := prodRing_comp_map (R := equivGroupRing R₀ n ℓ) (R₁' := R) id φ.symm
        (fun _ h => h) (fun b hb => hψ ▸ ⟨b, hb, rfl⟩)
        (S.regular_smul (fun z => e z i) (h ▸ Algebra.subset_adjoin ⟨i, rfl⟩))
      convert h1 using 4 with p
      rw [Equiv.symm_apply_eq, hφ, Equiv.apply_symm_apply, id]
  · rintro ⟨N, e, he, hI, rfl, h⟩
    refine ⟨⟨Z, _, isCoordinateRing_iff.2 ⟨N, e, he, hI, rfl⟩, hG.1, hG.2, fun a ha => ?_⟩, .refl Z,
      fun _ _ => rfl, fun _ => Iff.rfl⟩
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact h i
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

end MatrixFactorization
