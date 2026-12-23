import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.PairPaths
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.StraightExistence

/-!
# Disjoint thickened manifolds with labels

Disjointly embedded closed manifolds, thickened over one grid and labelled apart, are an object at
`⟨m⟩`. Its image along a map to `⟨1⟩` is a thickening of every manifold embedded onto the union of
the members with label `1`. Parts of an embedded disjoint union are embedded.

## Main results

* `Canon.Bordism.exists_labelledThickening`, `Canon.Bordism.isThickening_map_labelled`.
-/

open CategoryTheory Simplicial Opposite Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Bordism

variable {d m : ℕ} {k : Fin 1 → ℕ}

section Embedded

variable {M M' : ClosedManifold d}

/-- The first part of an embedded disjoint union is embedded. -/
theorem isEmbedded_comp_inl {e : (M.disjointUnion M').carrier → ℕ → ℝ}
    (he : ∃ N : ℕ, (∀ x j, N ≤ j → e x j = 0) ∧
      _root_.Manifold.IsSmoothEmbedding (𝓡 d) 𝓘(ℝ, Fin N → ℝ) ∞ fun x (j : Fin N) ↦ e x j) :
    ∃ N : ℕ, (∀ x j, N ≤ j → e (Sum.inl x) j = 0) ∧
      _root_.Manifold.IsSmoothEmbedding (𝓡 d) 𝓘(ℝ, Fin N → ℝ) ∞
        fun x (j : Fin N) ↦ e (Sum.inl x) j :=
  (IsEmbeddingFamily.of_isSmoothEmbedding (l := 0) he).comp_inl.exists_isSmoothEmbedding
    (stdSimplex.vertex 0)

/-- The second part of an embedded disjoint union is embedded. -/
theorem isEmbedded_comp_inr {e : (M.disjointUnion M').carrier → ℕ → ℝ}
    (he : ∃ N : ℕ, (∀ x j, N ≤ j → e x j = 0) ∧
      _root_.Manifold.IsSmoothEmbedding (𝓡 d) 𝓘(ℝ, Fin N → ℝ) ∞ fun x (j : Fin N) ↦ e x j) :
    ∃ N : ℕ, (∀ x j, N ≤ j → e (Sum.inr x) j = 0) ∧
      _root_.Manifold.IsSmoothEmbedding (𝓡 d) 𝓘(ℝ, Fin N → ℝ) ∞
        fun x (j : Fin N) ↦ e (Sum.inr x) j :=
  (IsEmbeddingFamily.of_isSmoothEmbedding (l := 0) he).comp_inr.exists_isSmoothEmbedding
    (stdSimplex.vertex 0)

/-- An embedded manifold is embedded by each manifold diffeomorphic to it. -/
theorem isEmbedded_comp_diffeomorph {e : M.carrier → ℕ → ℝ}
    (he : ∃ N : ℕ, (∀ x j, N ≤ j → e x j = 0) ∧
      _root_.Manifold.IsSmoothEmbedding (𝓡 d) 𝓘(ℝ, Fin N → ℝ) ∞ fun x (j : Fin N) ↦ e x j)
    (ψ : Diffeomorph (𝓡 d) (𝓡 d) M'.carrier M.carrier ∞) :
    ∃ N : ℕ, (∀ x j, N ≤ j → e (ψ x) j = 0) ∧
      _root_.Manifold.IsSmoothEmbedding (𝓡 d) 𝓘(ℝ, Fin N → ℝ) ∞
        fun x (j : Fin N) ↦ e (ψ x) j :=
  let ⟨N, h0, h⟩ := he
  ⟨N, fun x j hj ↦ h0 (ψ x) j hj, Canon.isSmoothEmbedding_comp_diffeomorph h ψ⟩

end Embedded

/-- Disjointly embedded closed manifolds, thickened over one grid and labelled apart, form an
object at `⟨m⟩`. -/
theorem exists_labelledThickening (I : IntervalGrid k 0) {A : Fin m → Set (ℕ → ℝ)}
    (hA : ∀ β, ∃ (M : ClosedManifold d) (e : M.carrier → ℕ → ℝ), range e = A β ∧
      ∃ N : ℕ, (∀ x j, N ≤ j → e x j = 0) ∧
        _root_.Manifold.IsSmoothEmbedding (𝓡 d) 𝓘(ℝ, Fin N → ℝ) ∞ fun x (j : Fin N) ↦ e x j)
    (hd : Pairwise (Function.onFun Disjoint A)) :
    ∃ w : BordismFamilyOfDim (d + 1) 1 m k 0, w.intervals = I ∧
      ∀ β, w.part β = {p | timeParam p ∈ w.intervals.box ∧ p.1.1 ∈ A β} := by
  refine ⟨{ intervals := I
            part := fun β ↦ {p | timeParam p ∈ I.box ∧ p.1.1 ∈ A β}
            isBordismFamily := fun β ↦ ?_
            disjoint := fun i j h ↦ disjoint_left.2 fun p hp hp' ↦
              disjoint_left.1 (hd h) hp.2 hp'.2 }, rfl, fun β ↦ rfl⟩
  obtain ⟨M, e, he, hemb⟩ := hA β
  rw [← he]
  exact isBordismFamilyOfDim_thickening I (IsEmbeddingFamily.of_isSmoothEmbedding (l := 0) hemb)

/-- The image of labelled thickened manifolds along a map to `⟨1⟩` is a thickening of each
manifold embedded onto the union of the members with label `1`. -/
theorem isThickening_map_labelled
    {w : (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk m)) _⦋0⦌) _⦋0⦌}
    {A : Fin m → Set (ℕ → ℝ)}
    (hw : ∀ β, BordismFamilyOfDim.part w β =
      {p | timeParam p ∈ (BordismFamilyOfDim.intervals w).box ∧ p.1.1 ∈ A β})
    (f : SegalGamma.mk m ⟶ SegalGamma.mk 1) {M : ClosedManifold d} {e : M.carrier → ℕ → ℝ}
    (he : ∃ N : ℕ, (∀ x j, N ≤ j → e x j = 0) ∧
      _root_.Manifold.IsSmoothEmbedding (𝓡 d) 𝓘(ℝ, Fin N → ℝ) ∞ fun x (j : Fin N) ↦ e x j)
    (hr : ∀ q, q ∈ range e ↔ ∃ β, f.toFun β = some 0 ∧ q ∈ A β) :
    IsThickening ((((PBordOfDim (d + 1) 1).segalSpaces.map f).app (op ⦋0⦌)).app (op ⦋0⦌) w)
      M e := by
  rw [segalSpaces_pBordOfDim_map f ⦋0⦌ ⦋0⦌ w]
  refine ⟨he, ?_⟩
  ext p
  simp only [BordismFamilyOfDim.reindex, reindexPart, IntervalGrid.reindex_id,
    TopologicalSimplex.map_id]
  constructor
  · rintro ⟨hp, β, hβ, hq⟩
    exact ⟨hp, (hr _).2 ⟨β, hβ, ((hw β).le hq).2⟩⟩
  · rintro ⟨hp, hq⟩
    obtain ⟨β, hβ, hA⟩ := (hr _).1 hq
    exact ⟨hp, β, hβ, (hw β).ge ⟨hp, hA⟩⟩

end Canon.Bordism
