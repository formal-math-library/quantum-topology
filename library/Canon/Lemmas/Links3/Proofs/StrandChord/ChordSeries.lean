import Canon.Lemmas.Links3.Proofs.StrandChord.ChordAlgebras
import Canon.Lemmas.RingTheory.GradedCompletion
import Canon.StrandChord.Completion

/-!
# The two algebras of series of chord diagrams on strands

The graded completion of an algebra is defined twice, by the same power series.  Hence the two
algebras of series of chord diagrams on strands are isomorphic, degree by degree.

## Main results

* `Published3.Links.completionEquiv`: an isomorphism of graded algebras extends to the completions.
* `Published3.Links.StrandWord.seriesEquiv`: the isomorphism of the algebras of series.
-/

noncomputable section

namespace Published3.Links

section Completion

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
  {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜] {ℬ : ℕ → Submodule R B} [SetLike.GradedMonoid ℬ]

/-- The two definitions of the graded completion agree. -/
theorem gradedCompletion_eq : Canon.gradedCompletion 𝒜 = GradedCompletion 𝒜 :=
  Subalgebra.ext fun _ => Iff.rfl

/-- An isomorphism of graded algebras extends to the completions. -/
def completionEquiv (e : A ≃ₐ[R] B) (h : ∀ n, (𝒜 n).map e.toLinearMap = ℬ n) :
    Canon.gradedCompletion 𝒜 ≃ₐ[R] GradedCompletion ℬ :=
  (Subalgebra.equivOfEq _ _ gradedCompletion_eq).trans <| .ofAlgHom
    (GradedCompletion.map (e : A →ₐ[R] B) fun n _ ha => h n ▸ Submodule.mem_map_of_mem ha)
    (GradedCompletion.map (e.symm : B →ₐ[R] A) fun n b hb => by
      obtain ⟨a, ha, rfl⟩ := (h n).ge hb
      exact (e.symm_apply_apply a).symm ▸ ha)
    (AlgHom.ext fun x => GradedCompletion.ext fun d => by
      rw [AlgHom.comp_apply, GradedCompletion.component_map, GradedCompletion.component_map]
      exact e.apply_symm_apply _)
    (AlgHom.ext fun x => GradedCompletion.ext fun d => by
      rw [AlgHom.comp_apply, GradedCompletion.component_map, GradedCompletion.component_map]
      exact e.symm_apply_apply _)

/-- The extended isomorphism acts on the terms of every degree. -/
@[simp]
theorem component_completionEquiv (e : A ≃ₐ[R] B) (h : ∀ n, (𝒜 n).map e.toLinearMap = ℬ n)
    (x : Canon.gradedCompletion 𝒜) (n : ℕ) :
    GradedCompletion.component ℬ n (completionEquiv e h x) =
      e (Canon.GradedCompletion.component n x) :=
  GradedCompletion.component_map (e : A →ₐ[R] B)
    (fun n _ ha => h n ▸ Submodule.mem_map_of_mem ha) n _

end Completion

namespace StrandWord

open StrandChord Canon.FiniteType

variable (R : Type*) [CommRing R] (m : ℕ)

/-- **The two algebras of series of chord diagrams on strands are isomorphic.** -/
def seriesEquiv : ChordSeries R m ≃ₐ[R] CompletedChordAlgebra R (Fin m) :=
  completionEquiv (algebraEquiv R m) (map_chordGrading_algebraEquiv R)

variable {R m}

/-- The isomorphism sends the term of every degree to its official class. -/
theorem component_seriesEquiv (x : ChordSeries R m) (n : ℕ) :
    GradedCompletion.component (ChordAlgebra.degreePart R (Fin m)) n (seriesEquiv R m x) =
      officialClass R m n (ChordSeries.component R m n x) := by
  refine (component_completionEquiv ..).trans ?_
  obtain ⟨a, ha⟩ := Canon.GradedCompletion.component_mem n x
  rw [ChordSeries.component, LinearMap.comp_apply, ← ha, algebraEquiv_lof,
    DirectSum.component.lof_self]

end StrandWord

end Published3.Links
