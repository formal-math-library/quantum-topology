/-
Models of vertices without fibre from marks of their edges.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.VertexModel

/-!
# Models from the marks of the edges

Let a listed group present the stabiliser of a vertex, let finitely many neighbours meet every
orbit once, each with a mark of the stabiliser of its edge, and let some reflections of the
stabiliser be listed.  Then they give a model of the vertex with all ends glued and without fibre.
This is the model of a lattice vertex.

## Main results

* `LowDimensionalTopology.Refuter.exists_vertexModel_of_edgeMarks`.
-/

open LowDimensionalTopology.GraphSystems MulAction

noncomputable section

namespace LowDimensionalTopology.Refuter

variable {O : Type} [Group O] {X : Type} [MulAction O X] {T : SimpleGraph X}
  {χ : O →* Multiplicative (ZMod 2)} {x : X}

/-- **Marks of the edges at a vertex give a model without fibre.** -/
theorem exists_vertexModel_of_edgeMarks {Q : Presentation} (φ : listedGroup Q ≃* stabilizer O x)
    {n : ℕ} (y : Fin n → X) (m : Fin n → MarkedEnd (stabilizer O x))
    (hadj : ∀ j, T.Adj x (y j)) (hm : ∀ j, (m j).Injective)
    (hrange : ∀ j g, g ∈ (m j).range ↔ (g : O) • y j = y j)
    (hinj : ∀ (j j' : Fin n) (g : stabilizer O x), (g : O) • y j = y j' → j = j')
    (hcover : ∀ z, T.Adj x z → ∃ (j : Fin n) (g : stabilizer O x), (g : O) • y j = z)
    (refl : List (stabilizer O x)) :
    ∃ M : VertexModel T χ x, M.presentation = Q ∧ M.glued = List.range n ∧
      M.vertex.ends = List.range n ∧ M.vertex.fibre = 1 ∧
      M.vertex.mirrors = List.range refl.length ∧
      (∀ j : Fin n, M.edge j = y j ∧ (M.vertex.mark j).map M.equiv.toMonoidHom = m j) ∧
      ∀ k < refl.length, M.equiv (M.vertex.mirror k) = refl.getD k 1 := by
  classical
  let mk : ℕ → MarkedEnd (listedGroup Q) := fun i =>
    if h : i < n then (m ⟨i, h⟩).map φ.symm.toMonoidHom else .inl 1
  have hmk : ∀ j : Fin n, mk j = (m j).map φ.symm.toMonoidHom := fun j => dif_pos j.2
  have hback : ∀ j : Fin n, (mk j).map φ.toMonoidHom = m j := fun j => by
    rw [hmk]
    rcases m j with p | p <;>
      exact congrArg _ (MonoidHom.ext fun v => φ.apply_symm_apply (p v))
  let ed : ℕ → X := fun i => if h : i < n then y ⟨i, h⟩ else x
  have hed : ∀ j : Fin n, ed j = y j := fun j => dif_pos j.2
  have hlt : ∀ i ∈ List.range n, ∃ j : Fin n, (j : ℕ) = i := fun i hi =>
    ⟨⟨i, List.mem_range.1 hi⟩, rfl⟩
  let M : VertexModel T χ x :=
    { presentation := Q
      equiv := φ
      vertex :=
        { parity := χ.comp ((stabilizer O x).subtype.comp φ.toMonoidHom)
          mark := mk
          ends := List.range n
          mirror := fun k => φ.symm (refl.getD k 1)
          mirrors := List.range refl.length
          fibre := 1 }
      glued := List.range n
      edge := ed
      glued_subset := fun _ hi => hi
      nodup := List.nodup_range
      parity_eq := fun _ => rfl
      injective := fun i hi => by
        obtain ⟨j, rfl⟩ := hlt i hi
        show (mk j).Injective
        have hj := hm j
        rw [hmk]
        rcases hmj : m j with p | p <;> rw [hmj] at hj <;> exact φ.symm.injective.comp hj
      adj := fun i hi => by
        obtain ⟨j, rfl⟩ := hlt i hi
        rw [hed]
        exact hadj j
      range_iff := fun i hi g => by
        obtain ⟨j, rfl⟩ := hlt i hi
        show g ∈ (mk j).range ↔ _
        rw [hed, ← hrange, ← hback, MarkedEnd.range_map]
        exact ⟨fun hg => ⟨g, hg, rfl⟩, fun ⟨z, hz, e⟩ => φ.injective e ▸ hz⟩
      orbit_inj := fun i hi i' hi' g hg => by
        obtain ⟨j, rfl⟩ := hlt i hi
        obtain ⟨j', rfl⟩ := hlt i' hi'
        rw [hed, hed] at hg
        rw [hinj j j' (φ g) hg]
      orbit_cover := fun z hz => by
        obtain ⟨j, g, hg⟩ := hcover z hz
        exact ⟨j, List.mem_range.2 j.2, φ.symm g, by rw [hed, φ.apply_symm_apply]; exact hg⟩
      fibre_coord := fun h => absurd rfl h }
  exact ⟨M, rfl, rfl, rfl, rfl, rfl, fun j => ⟨hed j, hback j⟩,
    fun k _ => φ.apply_symm_apply _⟩

end LowDimensionalTopology.Refuter

end
