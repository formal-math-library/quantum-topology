/-
Small vertices of modelled codes pass the test of small vertices.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.SmallKindExists
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.VertexModel

/-!
# Small vertices of modelled codes

A marked vertex without fibre with one end is small when it is a Klein vertex without mirrors, a
mirrored cusp, or a Moebius vertex with the first reflection of its end as its mirror.  The models
of small vertices are such vertices, and a vertex of a code modelled on one passes the test of
small vertices.

## Main definitions

* `LowDimensionalTopology.Refuter.IsSmallVertexKind`.

## Main results

* `LowDimensionalTopology.Refuter.isSmallVertexKind_klein`, `LowDimensionalTopology.Refuter.isSmallVertexKind_cusp`,
  `LowDimensionalTopology.Refuter.isSmallVertexKind_moebius`.
* `LowDimensionalTopology.Refuter.IsModelledCode.exists_smallKindTest`.
-/

open DihedralGroup LowDimensionalTopology.GraphSystems LowDimensionalTopology.Fibred MulAction

noncomputable section

namespace LowDimensionalTopology.Refuter

/-- **A small vertex** without fibre, of Klein type or not. -/
def IsSmallVertexKind {G : Type} [Group G] (X : MarkedVertex G) (klein : Prop) : Prop :=
  X.fibre = 1 ∧ ∃ e, X.ends = [e] ∧
    ((klein ∧ X.mirrors = [] ∧ ∃ ι a t, X.mark e = .inl ι ∧ IsKleinVertex ι.range a t ∧
        ι firstVec = a ∧ ι secondVec = t * t ∧ ∀ g, X.parity g = 1) ∨
      (¬ klein ∧ ∃ ι r, X.mark e = .inl ι ∧ Function.Injective ι ∧ IsMirroredCusp ι.range r ∧
        ∀ g, X.parity g = 1 ↔ g ∈ ι.range) ∨
      (¬ klein ∧ ∃ ι g j, X.mark e = .inr ι ∧ IsMoebiusVertex ι g ∧
        (∀ i, X.parity (ι (1, sr i)) ≠ 1) ∧ X.mirrors = [j] ∧ X.mirror j = ι (1, sr 0)))

variable {O : Type} [Group O] {X : Type} [MulAction O X] {T : SimpleGraph X}
  {χ : O →* Multiplicative (ZMod 2)}

/-- A mark with a given image is the image under the inverse. -/
theorem eq_map_symm {G H : Type} [Group G] [Group H] {e : G ≃* H} {a : MarkedEnd G}
    {b : MarkedEnd H} (h : a.map e.toMonoidHom = b) : a = b.map e.symm.toMonoidHom := by
  subst h
  rcases a with a | a <;> simp only [MarkedEnd.map, ← MonoidHom.comp_assoc] <;>
    congr 1 <;> ext x <;> simp

section Models

variable {s : X} {M : VertexModel T χ s} {e : ℕ} (he : M.vertex.ends = [e])
  (hf : M.vertex.fibre = 1)

include he hf

/-- A model with the mark of a Klein vertex of even elements is small. -/
theorem isSmallVertexKind_klein {klein : Prop} (hk : klein) (hmir : M.vertex.mirrors = [])
    {m : TorusEnd →* stabilizer O s} {a t : stabilizer O s} (hK : IsKleinVertex m.range a t)
    (ha : m firstVec = a) (ht : m secondVec = t * t)
    (hm : (M.vertex.mark e).map M.equiv.toMonoidHom = .inl m)
    (hχ : ∀ g ∈ stabilizer O s, χ g = 1) : IsSmallVertexKind M.vertex klein := by
  refine ⟨hf, e, he, Or.inl ⟨hk, hmir, M.equiv.symm.toMonoidHom.comp m, _, _, eq_map_symm hm,
    ?_, congrArg M.equiv.symm ha, (congrArg M.equiv.symm ht).trans (map_mul _ _ _),
    fun g => (M.parity_eq g).trans (hχ _ (M.equiv g).2)⟩⟩
  rw [MonoidHom.range_comp]
  exact hK.map M.equiv.symm

/-- A model with the mark of a mirrored cusp of its even elements is small. -/
theorem isSmallVertexKind_cusp {klein : Prop} (hk : ¬ klein)
    {m : TorusEnd →* stabilizer O s} {r : stabilizer O s} (hinj : Function.Injective m)
    (hC : IsMirroredCusp m.range r)
    (hm : (M.vertex.mark e).map M.equiv.toMonoidHom = .inl m)
    (hχ : ∀ g : stabilizer O s, χ g = 1 ↔ g ∈ m.range) : IsSmallVertexKind M.vertex klein := by
  refine ⟨hf, e, he, Or.inr (Or.inl ⟨hk, M.equiv.symm.toMonoidHom.comp m, M.equiv.symm r,
    eq_map_symm hm, M.equiv.symm.injective.comp hinj, ?_, fun g => ?_⟩)⟩
  · rw [MonoidHom.range_comp]
    exact hC.map M.equiv.symm
  · rw [M.parity_eq, hχ, MonoidHom.range_comp, Subgroup.mem_map_equiv, MulEquiv.symm_symm]

/-- A model with the mark of a Moebius vertex with odd reflections and its first reflection as
mirror is small. -/
theorem isSmallVertexKind_moebius {klein : Prop} (hk : ¬ klein) {j : ℕ}
    (hmir : M.vertex.mirrors = [j]) {m : AnnulusEnd →* stabilizer O s} {t : stabilizer O s}
    (hM : IsMoebiusVertex m t) (hj : M.equiv (M.vertex.mirror j) = m (1, sr 0))
    (hm : (M.vertex.mark e).map M.equiv.toMonoidHom = .inr m)
    (hχ : ∀ i, χ (m (1, sr i) : O) ≠ 1) : IsSmallVertexKind M.vertex klein := by
  refine ⟨hf, e, he, Or.inr (Or.inr ⟨hk, M.equiv.symm.toMonoidHom.comp m, M.equiv.symm t, j,
    eq_map_symm hm, hM.map M.equiv.symm, fun i => ?_, hmir, ?_⟩)⟩
  · rw [M.parity_eq, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, M.equiv.apply_symm_apply]
    exact hχ i
  · exact M.equiv.eq_symm_apply.2 hj

end Models

variable {M : ∀ x, VertexModel T χ x} {small klein : Set X} {c : PieceCode}
  {χc : listedGroup c.1.toGraphCode.presentation →* Multiplicative (ZMod 2)}
  {m : ∀ e : ℕ × ℕ, MarkedEnd (listedGroup (c.1.toGraphCode.vertex e.1))}
  {Ψ : listedGroup c.1.toGraphCode.presentation ≃* O}
  {pos : Fin c.1.toGraphCode.numVertices → X}

/-- **A small vertex of a modelled code passes the test of small vertices.** -/
theorem IsModelledCode.exists_smallKindTest (h : IsModelledCode M small klein c χc m Ψ pos)
    {v : Fin c.1.toGraphCode.numVertices} (hv : pos v ∈ small)
    (hX : IsSmallVertexKind (M (pos v)).vertex (pos v ∈ klein)) :
    ∃ κ, smallKindTest c v κ = true := by
  obtain ⟨hf, e, he, hkinds⟩ := hX
  obtain ⟨ψ, σ, τ, -, -, hren, -, -⟩ := h.exists_renumbering v
  have hs : c.isSmall v = true := (h.isSmall_iff v).2 hv
  obtain ⟨hends, -, -⟩ := gluedVertex_ends (χ := χc) (m := m) h.isStandard hs
  have hσ : σ (c.1.endNumber (v, 0)) = e := by
    simpa [hends, he] using hren.ends_eq
  have hmark : m ((v : ℕ), 0) = ((M (pos v)).vertex.mark e).map ψ.symm.toMonoidHom := by
    refine eq_map_symm ?_
    rw [← hσ, hren.mark_eq _ (by simp [hends]), PieceCode.mark_endNumber]
  have hmk := (h.hasMarks ((v : ℕ), 0) (by simp [PieceCode.numEnds_of_isSmall h.isStandard hs])).1
  have hpar : ∀ g, χc (c.1.toGraphCode.incl v g) = (M (pos v)).vertex.parity (ψ g) := fun g =>
    (hren.parity_eq g).symm
  have hkind : ∀ b, (c.kind v).2.2 = some b → (b = true ↔ pos v ∈ klein) := fun b hb => by
    have h1 := h.klein_iff v
    rw [hb, Option.some.injEq] at h1
    exact h1.trans (and_iff_right hv)
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hs
  refine Refuter.exists_smallKindTest h.isCodeParity hs (h.fibre_none v hf) hmk ?_
  rw [hmark] at hmk ⊢
  rcases hkinds with ⟨hk, hmir, ι, a, t, hm, hK, ha, ht, hp⟩ | ⟨hk, ι, r, hm, hinj, hC, hp⟩ |
    ⟨hk, ι, g, j, hm, hM, hodd, hmir, hj⟩ <;> rw [hm] at hmk ⊢
  · obtain rfl : b = true := (hkind b hb).2 hk
    refine Or.inl ⟨hb, ?_, ψ.symm.toMonoidHom.comp ι, _, _, rfl, ?_, congrArg ψ.symm ha,
      (congrArg ψ.symm ht).trans (map_mul _ _ _), fun x => (hpar x).trans (hp _)⟩
    · have h1 := congrArg List.length (hren.mirrors_eq.trans hmir)
      simpa [PieceCode.markedVertex] using h1
    · rw [MonoidHom.range_comp]
      exact hK.map ψ.symm
  · obtain rfl : b = false := by simpa using mt (hkind b hb).1 hk
    refine Or.inr (Or.inl ⟨by simp [PieceCode.isCusp, hb, hmk.1],
      ψ.symm.toMonoidHom.comp ι, ψ.symm r, rfl, ψ.symm.injective.comp hinj, ?_, fun x => ?_⟩)
    · rw [MonoidHom.range_comp]
      exact hC.map ψ.symm
    · rw [hpar, hp, MonoidHom.range_comp, Subgroup.mem_map_equiv, MulEquiv.symm_symm]
  · obtain rfl : b = false := by simpa using mt (hkind b hb).1 hk
    refine Or.inr (Or.inr ⟨hb, by simp [PieceCode.isCusp, hmk.1],
      ψ.symm.toMonoidHom.comp ι, ψ.symm g, rfl, hM.map ψ.symm, fun i => ?_, ?_⟩)
    · rw [hpar, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ψ.apply_symm_apply]
      exact hodd i
    · have h1 := hren.mirrors_eq.trans hmir
      have h2 : (c.kind v).1.length = 1 := by
        simpa [PieceCode.markedVertex] using congrArg List.length h1
      obtain ⟨w, hw⟩ := List.length_eq_one_iff.1 h2
      refine ⟨w, hw, ψ.injective ?_⟩
      have hτ : τ (c.mirrorOffset v) = j := by
        simpa [PieceCode.markedVertex, hw] using h1
      have h3 := hren.mirror_eq (c.mirrorOffset v) (by simp [PieceCode.markedVertex, hw])
      rw [hτ, hj] at h3
      simpa [PieceCode.markedVertex, hw] using h3.symm

end LowDimensionalTopology.Refuter
