/-
Values of flasque complexes of functors on the algebras of an étale cover.
-/
import Canon.Lemmas.StatementNotions.EtaleCohomology.Framework

/-!
# Descent for flasque complexes of functors

For an étale cover `R → S` the retraction of a flasque functor `J` gives the beginning of the exact
sequence `0 → J(R) → J(S) → J(S ⊗ S) → J(S ⊗ S ⊗ S)`.

## Main results

* `EtaleCohomology.FlasqueComplex.map_algebraMap_injective`: exactness at `J(R)`.
* `EtaleCohomology.FlasqueComplex.exists_map_eq`: exactness at `J(S)`.
* `EtaleCohomology.FlasqueComplex.exists_map_sub_map_eq`: exactness at `J(S ⊗ S)`.
-/

universe u

open TensorProduct Algebra.TensorProduct

namespace StatementNotions.EtaleCohomology.FlasqueComplex

variable {k : Type u} [CommRing k] (J : FlasqueComplex k) (n : ℕ)

section Cover

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra k R] [Algebra R S] [Algebra.Etale R S]
  [Module.FaithfullyFlat R S]

/-- The retraction of a cover, in terms of `FlasqueComplex.map`. -/
lemma exists_retraction : ∃ ρ : ∀ (E : Type u) [CommRing E] [Algebra k E] [Algebra R E]
    [IsScalarTower k R E], J.obj n (E ⊗[R] S) →+ J.obj n E,
    (∀ (E : Type u) [CommRing E] [Algebra k E] [Algebra R E] [IsScalarTower k R E]
      (x : J.obj n E), ρ E (J.map n (includeLeft : E →ₐ[k] E ⊗[R] S) x) = x) ∧
    ∀ (E E' : Type u) [CommRing E] [Algebra k E] [Algebra R E] [IsScalarTower k R E]
      [CommRing E'] [Algebra k E'] [Algebra R E'] [IsScalarTower k R E'] (f : E →ₐ[R] E')
      (x : J.obj n (E ⊗[R] S)), J.map n (f.restrictScalars k) (ρ E x) =
        ρ E' (J.map n ((Algebra.TensorProduct.map f (AlgHom.id R S)).restrictScalars k) x) :=
  (J.isFlasque n).exists_retraction R S

variable {R S} [Algebra k S] [IsScalarTower k R S]

/-- Restriction to a cover is injective. -/
lemma map_algebraMap_injective :
    Function.Injective (J.map n (IsScalarTower.toAlgHom k R S)) := by
  obtain ⟨ρ, h1, -⟩ := J.exists_retraction n R S
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have h : (includeLeft : R →ₐ[k] R ⊗[R] S) =
      ((includeRight : S →ₐ[R] R ⊗[R] S).restrictScalars k).comp
        (IsScalarTower.toAlgHom k R S) := by
    ext r
    simp [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul']
  rw [← h1 R x, h, map_comp, hx, map_zero, map_zero]

/-- Sections on a cover with equal pull-backs descend. -/
lemma exists_map_eq {x : J.obj n S} (hx : J.map n (includeLeft : S →ₐ[k] S ⊗[R] S) x =
    J.map n ((includeRight : S →ₐ[R] S ⊗[R] S).restrictScalars k) x) :
    ∃ y, J.map n (IsScalarTower.toAlgHom k R S) y = x := by
  obtain ⟨ρ, h1, h2⟩ := J.exists_retraction n R S
  refine ⟨ρ R (J.map n ((includeRight : S →ₐ[R] R ⊗[R] S).restrictScalars k) x), ?_⟩
  have h := h2 R S (Algebra.ofId R S)
    (J.map n ((includeRight : S →ₐ[R] R ⊗[R] S).restrictScalars k) x)
  rw [← map_comp] at h
  have h3 : ((Algebra.TensorProduct.map (Algebra.ofId R S) (AlgHom.id R S)).restrictScalars k).comp
      ((includeRight : S →ₐ[R] R ⊗[R] S).restrictScalars k) =
      (includeRight : S →ₐ[R] S ⊗[R] S).restrictScalars k := by
    ext s
    simp
  rw [h3, ← hx, h1] at h
  exact h

/-- Cocycles of a cover are coboundaries. -/
lemma exists_map_sub_map_eq {x : J.obj n (S ⊗[R] S)}
    (hx : J.map n ((Algebra.TensorProduct.map (includeLeft : S →ₐ[R] S ⊗[R] S)
      (AlgHom.id R S)).restrictScalars k) x =
      J.map n (includeLeft : S ⊗[R] S →ₐ[k] (S ⊗[R] S) ⊗[R] S) x +
        J.map n ((Algebra.TensorProduct.map (includeRight : S →ₐ[R] S ⊗[R] S)
      (AlgHom.id R S)).restrictScalars k) x) :
    ∃ y : J.obj n S, J.map n (includeLeft : S →ₐ[k] S ⊗[R] S) y -
      J.map n ((includeRight : S →ₐ[R] S ⊗[R] S).restrictScalars k) y = x := by
  obtain ⟨ρ, h1, h2⟩ := J.exists_retraction n R S
  refine ⟨ρ S x, ?_⟩
  have h3 := h2 S (S ⊗[R] S) includeLeft x
  have h4 := h2 S (S ⊗[R] S) includeRight x
  rw [hx, map_add, h1] at h3
  rw [h4]
  exact sub_eq_of_eq_add h3

end Cover

end StatementNotions.EtaleCohomology.FlasqueComplex
