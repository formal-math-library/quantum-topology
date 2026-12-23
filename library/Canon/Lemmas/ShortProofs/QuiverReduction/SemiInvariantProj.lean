/-
Homogeneous semi-invariants and the projective spectrum.
-/
import Canon.Lemmas.ShortProofs.QuiverReduction.SheafExamples
import Canon.QuantumGroup.QuantumQuiver.Reduction.Variety

/-!
# The projective spectrum of the semi-invariants

The homogeneous elements of the algebra of semi-invariants are the classes of semi-invariants.  Its
projective spectrum is empty if those of positive degree vanish on the fibre, and for the trivial
character it is the basic open set of one.

## Main results

* `ShortProofs.QuiverReduction.exists_eq_homogeneous`: lifts of homogeneous elements.
* `ShortProofs.QuiverReduction.isEmpty_proj`: when the spectrum is empty.
* `ShortProofs.QuiverReduction.basicOpen_oneClass`: the trivial character.
-/

noncomputable section

open QuantumGroup AlgebraicGeometry

namespace ShortProofs.QuiverReduction

variable {Q : SourceTargetQuiver} {d : Q.I₀ → ℕ} {Z : Type*} [CommRing Z] [Algebra ℂ Z]
  {σ : GlModuleAlgebra d Z} {I : Ideal Z} {θ : Q.I₀ → ℤ}

/-- Every element of degree `m` is the class of a semi-invariant. -/
theorem exists_eq_homogeneous {m : ℕ} {s : σ.semiInvariantAlgebra I θ}
    (hs : s ∈ σ.semiInvariantGrading I θ m) : ∃ z, s = σ.homogeneous I θ m z := by
  obtain ⟨z, hz, he⟩ := s.2 m
  refine ⟨⟨z, hz⟩, Subtype.ext (Polynomial.ext fun n => ?_)⟩
  change s.1.coeff n = (Polynomial.monomial m _).coeff n
  rw [Polynomial.coeff_monomial]
  split_ifs with h
  · subst h; exact he.symm
  · exact hs n (Ne.symm h)

/-- A homogeneous ideal that contains the semi-invariants of positive degree contains the irrelevant
ideal. -/
theorem irrelevant_le (P : HomogeneousIdeal (σ.semiInvariantGrading I θ))
    (h : ∀ m, 0 < m → ∀ z, σ.homogeneous I θ m z ∈ P) :
    HomogeneousIdeal.irrelevant (σ.semiInvariantGrading I θ) ≤ P := by
  classical
  intro a ha
  rw [← DirectSum.sum_support_decompose (σ.semiInvariantGrading I θ) a]
  refine Ideal.sum_mem _ fun i _ => ?_
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have h0 := (HomogeneousIdeal.mem_irrelevant_iff _ _).1 ha
    rw [GradedRing.proj_apply] at h0
    rw [h0]
    exact Submodule.zero_mem _
  · obtain ⟨z, hz⟩ := exists_eq_homogeneous
      (DirectSum.decompose (σ.semiInvariantGrading I θ) a i).2
    rw [hz]
    exact h i hi z

/-- If all semi-invariants of positive degree are zero on the fibre, the spectrum is empty. -/
theorem isEmpty_proj (h : ∀ m, 0 < m → ∀ z ∈ σ.semiInvariants I θ m, z ∈ I) :
    IsEmpty (Proj (σ.semiInvariantGrading I θ)) := by
  refine ⟨fun p => p.not_irrelevant_le (irrelevant_le _ fun i hi z => ?_)⟩
  have e : σ.homogeneous I θ i z = 0 := Subtype.ext (by
    simp [GlModuleAlgebra.homogeneous, Ideal.Quotient.eq_zero_iff_mem.2 (h i hi z.1 z.2)])
  rw [e]
  exact Submodule.zero_mem _

variable (σ I) in
/-- One, as a semi-invariant of degree one for the trivial character. -/
abbrev oneClass : σ.semiInvariants I (0 : Q.I₀ → ℤ) 1 :=
  ⟨1, one_semiInvariant_zero _ _ _⟩

variable (σ I) in
/-- For the trivial character one generates in degree one. -/
theorem basicOpen_oneClass : Proj.basicOpen (σ.semiInvariantGrading I (0 : Q.I₀ → ℤ))
    (σ.homogeneous I 0 1 (oneClass σ I)) = ⊤ := by
  refine top_le_iff.1 fun p _ => (Proj.mem_basicOpen _ _ _).2 fun ht =>
    p.not_irrelevant_le (irrelevant_le _ fun i hi z => ?_)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have e : σ.homogeneous I (0 : Q.I₀ → ℤ) (j + 1) z = σ.homogeneous I 0 1 (oneClass σ I) *
      σ.homogeneous I 0 j ⟨z, semiInvariants_zero_eq σ I (j + 1) j ▸ z.2⟩ :=
    Subtype.ext (by
      simp [GlModuleAlgebra.homogeneous, Polynomial.monomial_mul_monomial, add_comm 1 j])
  rw [e]
  exact Ideal.mul_mem_right _ _ ht

end ShortProofs.QuiverReduction

end
