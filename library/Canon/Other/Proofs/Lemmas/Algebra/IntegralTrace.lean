import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# The trace of an operator that preserves a lattice

An endomorphism of a finite-dimensional vector space that maps a finitely generated spanning
submodule over a subring into itself is killed by a monic polynomial over the subring, so its
eigenvalues and its trace are integral over the subring.
-/

noncomputable section

open Polynomial

namespace Canon

/-- The trace of an endomorphism that preserves a finitely generated spanning `A`-submodule is
integral over `A`. -/
lemma isIntegral_trace_of_map_le {A K V : Type*} [CommRing A] [Field K] [Algebra A K]
    [AddCommGroup V] [Module A V] [Module K V] [IsScalarTower A K V] [FiniteDimensional K V]
    (f : Module.End K V) {L : Submodule A V} (hfg : L.FG)
    (hspan : Submodule.span K (L : Set V) = ⊤) (h : ∀ x ∈ L, f x ∈ L) :
    IsIntegral A (LinearMap.trace K V f) := by
  classical
  have : Module.Finite A L := Module.Finite.iff_fg.2 hfg
  obtain ⟨p, hp, hpf⟩ :=
    LinearMap.exists_monic_and_aeval_eq_zero A ((f.restrictScalars A).restrict h)
  have hiter : ∀ (q : A[X]) (x : L),
      aeval f (q.map (algebraMap A K)) (x : V) =
        (aeval ((f.restrictScalars A).restrict h) q x : V) := by
    intro q
    induction q using Polynomial.induction_on' with
    | add q r hq hr => intro x; simp only [Polynomial.map_add, map_add, LinearMap.add_apply, hq,
        hr, Submodule.coe_add]
    | monomial n a =>
      intro x
      simp only [Polynomial.map_monomial, aeval_monomial, Module.End.mul_apply,
        Module.algebraMap_end_apply, SetLike.val_smul, algebraMap_smul]
      congr 1
      induction n generalizing x with
      | zero => rfl
      | succ n ih => rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ← ih]; rfl
  have h0 : aeval f (p.map (algebraMap A K)) = 0 := LinearMap.ext_on hspan fun x hx => by
    rw [hiter p ⟨x, hx⟩, hpf]; rfl
  let b := Module.finBasis K V
  let M := LinearMap.toMatrix b b f
  have hM : aeval M (p.map (algebraMap A K)) = 0 := by
    rw [show M = LinearMap.toMatrixAlgEquiv b f from rfl, aeval_algEquiv, AlgHom.comp_apply, h0,
      map_zero]
  let φ := Algebra.ofId K (AlgebraicClosure K)
  let M' := φ.mapMatrix M
  have hM' : aeval M' (p.map (algebraMap A (AlgebraicClosure K))) = 0 := by
    rw [IsScalarTower.algebraMap_eq A K (AlgebraicClosure K), ← Polynomial.map_map,
      aeval_map_algebraMap, show M' = φ.mapMatrix M from rfl, aeval_algHom_apply, hM, map_zero]
  rw [LinearMap.trace_eq_matrix_trace K b f, ← isIntegral_algebraMap_iff
    (B := AlgebraicClosure K) (algebraMap K (AlgebraicClosure K)).injective]
  have htr : algebraMap K (AlgebraicClosure K) M.trace = M'.trace := by
    simp [M', φ, Matrix.trace]
  rw [htr, Matrix.trace_eq_sum_roots_charpoly]
  refine IsIntegral.multiset_sum fun r hr => ⟨p, hp, ?_⟩
  have hr' : r ∈ spectrum (AlgebraicClosure K) M' :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.2 (isRoot_of_mem_roots hr)
  have := spectrum.subset_polynomial_aeval M' (p.map (algebraMap A (AlgebraicClosure K)))
    ⟨r, hr', rfl⟩
  rw [hM'] at this
  rcases isEmpty_or_nonempty (Fin (Module.finrank K V)) with hn | hn
  · exact absurd hr' (by simp [spectrum.of_subsingleton])
  · rw [spectrum.zero_eq, Set.mem_singleton_iff] at this
    rw [← Polynomial.eval_map]
    exact this

end Canon

end
