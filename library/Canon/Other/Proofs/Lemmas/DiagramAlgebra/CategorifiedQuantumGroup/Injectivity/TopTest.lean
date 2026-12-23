import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Surjectivity.SortedRing

/-!
# Tests of the top layer

Fix `λ` and colours `ν`, `ν'` of upward and downward strands, `n` of them in all. A sequence is
lower if it has at most `n` entries and is not a rearrangement of the sorted sequences of these
colours. A test of these colours in degrees at most `d` is a subspace of the 2-arrows between the
sorted sequences which holds all those through lower sequences, in which closed diagrams act by
scalars, and which meets `R(ν) ⊗ R(ν')` in degrees at most `d` trivially. The kernel of an action
of the 2-category, seen on the sorted sequences, gives one.

## Main definitions

* `Canon.CategorifiedQuantumGroup.IsTopTest`: the tests.
* `Canon.CategorifiedQuantumGroup.HasTopTests`: every colour and degree has one.

## Main statements

* `Canon.CategorifiedQuantumGroup.isTopTest_ker`: the kernel of an action is a test.
-/

noncomputable section

open TensorProduct

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [Field k] {D : CartanDatum I}
  (R : RootDatum D X) (P : KLRParameters D k)

namespace CategorifiedQuantumGroup

open TwoPresentation KLR SignedIndex

open scoped Classical

/-- A sequence with at most as many entries as the sorted sequences of `ν` and `ν'` that is not a
rearrangement of them. -/
def IsLower (ν ν' : I →₀ ℕ) (z : SignedSequence I) : Prop :=
  z.length ≤ (Finsupp.toMultiset ν).card + (Finsupp.toMultiset ν').card ∧
    (z : Multiset (SignedIndex I)) ≠
      (Finsupp.toMultiset ν).map pos + (Finsupp.toMultiset ν').map neg

/-- The 2-arrows between the sorted sequences through lower sequences. -/
def lowerSpan (lam : X) (ν ν' : I →₀ ℕ) :
    Submodule k ((presentation R P).PathRing lam (sortedPaths (I := I) ν ν')) :=
  Submodule.span k {q | ∃ (s t : Seq ν × (Seq ν' × Unit)) (z : SignedSequence I),
    IsLower ν ν' z ∧ ∃ (a b : (quiver R).DiagramAlgebra k)
      (ha : a ∈ (quiver R).diagrams k (sortedPaths ν ν' s) z)
      (hb : b ∈ (quiver R).diagrams k z (sortedPaths ν ν' t)),
      PathRing.mk (S := presentation R P) (lam := lam) (π := sortedPaths (I := I) ν ν')
        (PathRing.single (S := presentation R P) s t (a * b)
          (GradedTwoQuiver.mul_mem_diagrams ha hb)) = q}

/-- `R(ν) ⊗ R(ν')`. -/
abbrev LayerAlgebra (ν ν' : I →₀ ℕ) := KLRAlgebra P ν ⊗[k] KLRAlgebra P ν'

/-- Its grading. -/
abbrev layerPiece (ν ν' : I →₀ ℕ) : ℤ → Submodule k (LayerAlgebra P ν ν') :=
  tensorPiece (degreePiece P ν) (degreePiece P ν')

/-- `R(ν) ⊗ R(ν')` acting on the sorted sequences, without closed diagrams. -/
def layerMap (lam : X) (ν ν' : I →₀ ℕ) : LayerAlgebra P ν ν' →ₐ[k]
    (presentation R P).PathRing lam (sortedPaths (I := I) ν ν') :=
  (sortedMap R P lam ν ν').comp
    (Algebra.TensorProduct.map (AlgHom.id k _) Algebra.TensorProduct.includeLeft)

lemma layerMap_tmul (lam : X) (ν ν' : I →₀ ℕ) (a : KLRAlgebra P ν) (b : KLRAlgebra P ν') :
    layerMap R P lam ν ν' (a ⊗ₜ b) = sortedMap R P lam ν ν' (a ⊗ₜ (b ⊗ₜ 1)) :=
  rfl

/-- A test of the top layer in degrees at most `d`. -/
structure IsTopTest (lam : X) (ν ν' : I →₀ ℕ) (d : ℤ)
    (K : Submodule k ((presentation R P).PathRing lam (sortedPaths (I := I) ν ν'))) : Prop where
  lowerSpan_le : lowerSpan R P lam ν ν' ≤ K
  exists_scalar : ∃ c : CircleRing R P lam → k, ∀ a b π,
    sortedMap R P lam ν ν' (a ⊗ₜ (b ⊗ₜ π)) - c π • layerMap R P lam ν ν' (a ⊗ₜ b) ∈ K
  eq_zero_of_mem : ∀ x ∈ ⨆ e ≤ d, layerPiece P ν ν' e, layerMap R P lam ν ν' x ∈ K → x = 0

/-- Every colour and degree has a test. -/
def HasTopTests (lam : X) : Prop :=
  ∀ (ν ν' : I →₀ ℕ) (d : ℤ), ∃ K, IsTopTest R P lam ν ν' d K

variable {R P}

/-- The kernel of an action of the 2-arrows between the sorted sequences is a test if lower
sequences and closed diagrams act trivially, resp. by scalars, and the layer acts faithfully in
the degrees at most `d`. -/
theorem isTopTest_ker {lam : X} {ν ν' : I →₀ ℕ} {d : ℤ} {B : Type*} [Ring B] [Algebra k B]
    (ψ : (presentation R P).PathRing lam (sortedPaths (I := I) ν ν') →ₐ[k] B)
    (hlow : ∀ (s t : Seq ν × (Seq ν' × Unit)) (z : SignedSequence I), IsLower ν ν' z →
      ∀ (a b : (quiver R).DiagramAlgebra k)
        (ha : a ∈ (quiver R).diagrams k (sortedPaths ν ν' s) z)
        (hb : b ∈ (quiver R).diagrams k z (sortedPaths ν ν' t)),
        ψ (PathRing.mk (PathRing.single (S := presentation R P) s t (a * b)
          (GradedTwoQuiver.mul_mem_diagrams ha hb))) = 0)
    (hcircle : ∀ π : CircleRing R P lam, ∃ c : k,
      ψ (sortedMap R P lam ν ν' (1 ⊗ₜ (1 ⊗ₜ π))) = algebraMap k B c)
    (hinj : ∀ x ∈ ⨆ e ≤ d, layerPiece P ν ν' e, ψ (layerMap R P lam ν ν' x) = 0 → x = 0) :
    IsTopTest R P lam ν ν' d (LinearMap.ker ψ.toLinearMap) where
  lowerSpan_le := Submodule.span_le.2 fun _ ⟨s, t, z, hz, a, b, ha, hb, e⟩ =>
    e ▸ hlow s t z hz a b ha hb
  exists_scalar := by
    choose c hc using hcircle
    refine ⟨c, fun a b π => ?_⟩
    have e : a ⊗ₜ[k] (b ⊗ₜ[k] π) = a ⊗ₜ (b ⊗ₜ (1 : CircleRing R P lam)) *
        (1 : KLRAlgebra P ν) ⊗ₜ ((1 : KLRAlgebra P ν') ⊗ₜ π) := by
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    show ψ _ = 0
    rw [map_sub, map_smul, e, map_mul, map_mul, hc, layerMap_tmul, Algebra.smul_def,
      Algebra.commutes, sub_self]
  eq_zero_of_mem := hinj

end CategorifiedQuantumGroup

end Canon

end
