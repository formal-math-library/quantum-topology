/-
Points of a projective spectrum, and the semi-invariants of the trivial character.
-/
import Canon.Lemmas.ShortProofs.QuiverReduction.SemiInvariants
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.RingTheory.GradedAlgebra.Radical

/-!
# Points of projective spectra

A map from a graded algebra to a field that does not kill a homogeneous element of positive degree
gives a point of the projective spectrum.  With the trivial character one is a semi-invariant of
every degree.

## Main results

* `ShortProofs.QuiverReduction.exists_mem_basicOpen`: a value at a field gives a point of `Proj`.
* `ShortProofs.QuiverReduction.nonempty_proj`: the same for a graded algebra of polynomials.
* `ShortProofs.QuiverReduction.one_semiInvariant_zero`: one has every degree.
-/

noncomputable section

open AlgebraicGeometry QuantumGroup ReductiveDatum
open scoped Polynomial

namespace ShortProofs.QuiverReduction

section Proj

variable {A : Type*} [CommRing A] [Algebra ℂ A] (𝒜 : ℕ → Submodule ℂ A) [GradedRing 𝒜]

/-- A map to a field that does not kill a homogeneous element of positive degree gives a point of
its basic open set. -/
theorem exists_mem_basicOpen {K : Type*} [Field K] (φ : A →+* K) {f : A} {m : ℕ} (hm : 0 < m)
    (hf : f ∈ 𝒜 m) (hφ : φ f ≠ 0) : ∃ p : Proj 𝒜, p ∈ Proj.basicOpen 𝒜 f := by
  classical
  let P := RingHom.ker φ
  have hP : P.IsPrime := RingHom.ker_isPrime φ
  have hmem : f ∉ (P.homogeneousCore 𝒜).toIdeal := fun h => hφ (P.toIdeal_homogeneousCore_le 𝒜 h)
  refine ⟨⟨P.homogeneousCore 𝒜, hP.homogeneousCore, fun h => hmem (h ?_)⟩, ?_⟩
  · change f ∈ (HomogeneousIdeal.irrelevant 𝒜).toIdeal
    refine (HomogeneousIdeal.mem_irrelevant_iff 𝒜 f).2 ?_
    rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_ne 𝒜 hf hm.ne']
  · exact (Proj.mem_basicOpen _ _ _).2 hmem

/-- For a graded algebra of polynomials it is enough that a coefficient does not vanish. -/
theorem nonempty_proj {R K : Type*} [CommRing R] [Algebra ℂ R] [Field K] {S : Subalgebra ℂ R[X]}
    (𝒜 : ℕ → Submodule ℂ S) [GradedRing 𝒜] (x : R →+* K) {m : ℕ} (hm : 0 < m) {r : R}
    (hr : Polynomial.monomial m r ∈ S) (hf : ⟨_, hr⟩ ∈ 𝒜 m) (hx : x r ≠ 0) :
    Nonempty (Proj 𝒜) :=
  (exists_mem_basicOpen 𝒜 ((Polynomial.eval₂RingHom x 1).comp S.val.toRingHom) hm hf
    (by simpa using hx)).nonempty

end Proj

/-- With trivial character one has every weight. -/
theorem one_semiInvariant_zero {Z : Type*} [CommRing Z] [Algebra ℂ Z] {Q : SourceTargetQuiver}
    {d : Q.I₀ → ℕ} (σ : GlModuleAlgebra d Z) (I : Ideal Z) (m : ℕ) :
    (1 : Z) ∈ σ.semiInvariants I 0 m :=
  fun v => ⟨fun μ => by
      rw [show (fun _ : Fin (d v) => (0 : Q.I₀ → ℤ) v) = 0 from rfl, map_zero, Int.cast_zero,
        mul_zero]
      simp [Bialgebra.ModuleAlgebra.act_one, envelopingAlgebra.counit_ι],
    fun p => by simp [Bialgebra.ModuleAlgebra.act_one, envelopingAlgebra.counit_ι]⟩

/-- With trivial character the semi-invariants do not depend on the degree. -/
theorem semiInvariants_zero_eq {Z : Type*} [CommRing Z] [Algebra ℂ Z] {Q : SourceTargetQuiver}
    {d : Q.I₀ → ℕ} (σ : GlModuleAlgebra d Z) (I : Ideal Z) (m n : ℕ) :
    σ.semiInvariants I 0 m = σ.semiInvariants I 0 n := by
  have h : ∀ (v : Q.I₀) (μ : (Fin (d v) → ℤ) →+ ℤ) (k : ℕ),
      ((k : ℂ) * (μ (fun _ => (0 : Q.I₀ → ℤ) v) : ℂ)) = 0 := fun v μ k => by
    rw [show (fun _ : Fin (d v) => (0 : Q.I₀ → ℤ) v) = 0 from rfl, map_zero, Int.cast_zero,
      mul_zero]
  unfold GlModuleAlgebra.semiInvariants
  simp only [h]

end ShortProofs.QuiverReduction

end
