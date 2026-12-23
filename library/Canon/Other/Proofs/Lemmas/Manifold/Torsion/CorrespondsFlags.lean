import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CorrespondsSubdivide
import Canon.Other.Proofs.Lemmas.Manifold.Triangulation.FlagSubdivision
import Canon.Other.Proofs.Lemmas.Manifold.Triangulation.NeighbourhoodSubdivision

/-!
# The correspondence at the last subdivisions of a setup

A linear subdivision of a triangulation, in which given sets of vertices span subcomplexes, has a
further one with small stars about these subcomplexes, and this has its subdivision along flags.
Composed with the first one, both subdivide the cells of the given triangulation, so a field keeps
its Euler structure on both.

## Main results

* `Canon.SmoothTriangulation.Corresponds.exists_neighbourhood_flags`
-/

noncomputable section

open Set Topology
open scoped Manifold

namespace Canon.SmoothTriangulation

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M]

/-- A linear subdivision of a linear subdivision is one of the first triangulation. -/
theorem exists_linear_trans {T T₁ T₂ : SmoothTriangulation n M}
    {p₁ : Fin T₁.numVertices → Fin T.numVertices → ℝ}
    (hp₁ : ∀ x : geometricRealization T₁.complex, ∃ y : geometricRealization T.complex,
      (y : Fin T.numVertices → ℝ) = ∑ v, (x : Fin T₁.numVertices → ℝ) v • p₁ v ∧
        T₁.homeo x = T.homeo y)
    {p₂ : Fin T₂.numVertices → Fin T₁.numVertices → ℝ}
    (hp₂ : ∀ x : geometricRealization T₂.complex, ∃ y : geometricRealization T₁.complex,
      (y : Fin T₁.numVertices → ℝ) = ∑ v, (x : Fin T₂.numVertices → ℝ) v • p₂ v ∧
        T₂.homeo x = T₁.homeo y)
    (x : geometricRealization T₂.complex) :
    ∃ y : geometricRealization T.complex,
      (y : Fin T.numVertices → ℝ) =
          ∑ v, (x : Fin T₂.numVertices → ℝ) v • ∑ w, p₂ v w • p₁ w ∧
        T₂.homeo x = T.homeo y := by
  obtain ⟨y, hy, hxy⟩ := hp₂ x
  obtain ⟨z, hz, hyz⟩ := hp₁ y
  refine ⟨z, ?_, hxy.trans hyz⟩
  simp only [hz, hy, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul,
    Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

variable [Nonempty M] [T2Space M] [CompactSpace M] [CWComplex (univ : Set M)]
  [RelCWComplex.Finite (univ : Set M)]

/-- A linear subdivision of a triangulation whose cells carry the Euler structure of a field has a
neighbourhood subdivision about given subcomplexes, and this a subdivision along flags, both with
cells subdividing the given ones and both carrying the transported Euler structure to the same
field. -/
theorem Corresponds.exists_neighbourhood_flags {T : SmoothTriangulation n M} {e : EulerStructure M}
    {u : NonsingularVectorField n M} (hu : T.Corresponds e u)
    {T₁ : SmoothTriangulation n M} (X₁ : CellularSubdivision M)
    (h₁ : letI := X₁.cw; T₁.IsBarycentricCellStructure)
    {p₁ : Fin T₁.numVertices → Fin T.numVertices → ℝ}
    (hp₁ : ∀ x : geometricRealization T₁.complex, ∃ y : geometricRealization T.complex,
      (y : Fin T.numVertices → ℝ) = ∑ v, (x : Fin T₁.numVertices → ℝ) v • p₁ v ∧
        T₁.homeo x = T.homeo y) {β : Type*} [Fintype β]
    (Q : β → Finset (Fin T₁.numVertices)) (O : β → Set M) (hO : ∀ b, IsOpen (O b))
    (hQO : ∀ b, T₁.simplex (Q b) ⊆ O b) :
    ∃ (T' : SmoothTriangulation n M) (X' : CellularSubdivision M)
      (Q' : β → Finset (Fin T'.numVertices)) (T'' : SmoothTriangulation n M)
      (X'' : CellularSubdivision M) (F : Fin T''.numVertices → Finset (Fin T'.numVertices)),
      (letI := X'.cw; T'.IsBarycentricCellStructure) ∧
      @SmoothTriangulation.Corresponds n M _ _ _ _ T' X'.cw X'.finite_space (X'.eulerEquiv e) u ∧
      (∀ b, T'.simplex (Q' b) = T₁.simplex (Q b)) ∧
      T'.simplex (Finset.univ.biUnion Q') = (⋃ b, T'.simplex (Q' b)) ∧
      (∀ t ∈ T'.complex.faces, t ⊆ Finset.univ.biUnion Q' → ∃ b, t ⊆ Q' b) ∧
      (∀ b, ∀ t ∈ T'.complex.faces, (T'.simplex t ∩ T'.simplex (Q' b)).Nonempty →
        T'.simplex t ⊆ O b) ∧
      (letI := X''.cw; T''.IsBarycentricCellStructure) ∧
      @SmoothTriangulation.Corresponds n M _ _ _ _ T'' X''.cw X''.finite_space
        (X''.eulerEquiv e) u ∧
      (∀ x : geometricRealization T''.complex, ∃ y : geometricRealization T'.complex,
        (y : Fin T'.numVertices → ℝ) =
            ∑ v, (x : Fin T''.numVertices → ℝ) v • simplexBarycentre (F v) ∧
          T''.homeo x = T'.homeo y) ∧
      (∀ v, (F v).Nonempty) ∧ Function.Injective F ∧ range F = T'.complex.faces ∧
      (∀ s, s ∈ T''.complex.faces ↔ s.Nonempty ∧ ∀ v ∈ s, ∀ w ∈ s, F v ⊆ F w ∨ F w ⊆ F v) ∧
      ∀ P : Finset (Fin T'.numVertices),
        T''.simplex (Finset.univ.filter fun v => F v ⊆ P) = T'.simplex P := by
  obtain ⟨T', X', p, Q', hbar, hp, hset, hunion, hface, hstar⟩ :=
    T.exists_neighbourhood_subdivision_trans X₁ h₁ hp₁ Q O hO hQO
  obtain ⟨T'', X₂, F, hbar₂, hp₂, hne, hinj, hrange, hchain, hfull⟩ :=
    @exists_flagSubdivision n M _ _ _ _ X'.cw T' hbar.1
  exact ⟨T', X', Q', T'', X'.trans X₂, F, hbar, hu.subdivide T' X' p hbar hp, hset, hunion, hface,
    hstar, hbar₂, hu.subdivide T'' (X'.trans X₂) _ hbar₂ (exists_linear_trans hp hp₂), hp₂, hne,
    hinj, hrange, hchain, hfull⟩

end Canon.SmoothTriangulation
