/-
The triangles of the bent surface of an edge up to its symmetries.
-/
import Canon.Lemmas.Hyperbolic.Reflection.WallTransport
import Canon.Lemmas.Kleinian.Gluing.Pairing.CornerCount
import Canon.Lemmas.Manifold3.Pattern.EdgeStabiliser
import Canon.Lemmas.Manifold3.Pattern.Step.EdgeClass

/-!
# Cells of an edge up to symmetries

The planes of the new faces of an edge and of the kept faces touching them form the bent surface
of the edge.  Their orthogonal pairs are finitely many up to the stabiliser of the edge, so the
triangles of the subdivision of the surface are too.

## Main results

* `Manifold3.Pattern.TreeOfPieces.exists_finite_sides`: the sides up to the stabiliser.
* `Manifold3.Pattern.TreeOfPieces.exists_finite_midCells_edgeFaces`: the triangles.
-/

open Hyperbolic Kleinian.Gluing.Pairing MulAction Set

noncomputable section

namespace Manifold3.Pattern.TreeOfPieces

variable {G F V K N : Type} [Group G] [MulAction G F] {D : SimpleGraph F}
  {σ : F → F → F → SignType} [MulAction G V] [MulAction G K] [MulAction G N]
  (𝒯 : TreeOfPieces G D σ V K N) {x y : V}

/-- The pairs of a new face of an edge and a face adjacent to it are finitely many up to the
stabiliser of the edge. -/
theorem exists_finite_sides (x y : V) :
    ∃ E : Set (𝒯.Child x × 𝒯.Child x), E.Finite ∧ ∀ n ∈ 𝒯.edgeFaces x y, ∀ m,
      𝒯.D'.Adj n.1 m.1 → ∃ g : stabilizer G x, (g : G) • y = y ∧ (g • n, g • m) ∈ E := by
  obtain ⟨R, hR, -, hRrep⟩ := 𝒯.exists_finite_touch (x, y)
  obtain ⟨E, hE⟩ := 𝒯.finite_adj
  have hpairs : {p : N × N | ((Sum.inr p.1 : K ⊕ N), (Sum.inr p.2 : K ⊕ N)) ∈ E}.Finite :=
    E.finite_toSet.preimage fun p _ q _ h => by
      simp only [Prod.mk.injEq, Sum.inr.injEq] at h
      exact Prod.ext h.1 h.2
  obtain ⟨W, -, hW, hWrep⟩ := 𝒯.exists_finite_of_finite (x, y) hpairs
    {p | 𝒯.edge p.1 = (x, y) ∧ 𝒯.D'.Adj (.inr p.1) (.inr p.2)}
    (fun p hp => (hE _ _ hp.2).imp fun g hg => hg) (fun p hp => hp.1)
  let S : Set ((K ⊕ N) × (K ⊕ N)) := (fun p : N × K => (Sum.inr p.1, Sum.inl p.2)) '' R ∪
    (fun p : N × N => (Sum.inr p.1, Sum.inr p.2)) '' W
  have hS : S.Finite := (hR.image _).union (hW.image _)
  refine ⟨(fun p => (p.1.1, p.2.1)) ⁻¹' S, hS.preimage (fun p _ q _ h =>
    Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))), ?_⟩
  rintro ⟨_, hnx⟩ ⟨n, rfl, hn⟩ ⟨m, hmx⟩ hadj
  have hmem : ∀ g : G, g ∈ stabilizer G (x, y) → g • x = x ∧ g • y = y := fun g hg =>
    ⟨congrArg Prod.fst (mem_stabilizer_iff.1 hg), congrArg Prod.snd (mem_stabilizer_iff.1 hg)⟩
  rcases m with k | m
  · obtain ⟨g, hg, hgR⟩ := hRrep k n hn hadj.symm
    exact ⟨⟨g, (hmem g hg).1⟩, (hmem g hg).2, Or.inl ⟨_, hgR, rfl⟩⟩
  · obtain ⟨g, hg, hgW⟩ := hWrep (n, m) ⟨hn, hadj⟩
    exact ⟨⟨g, (hmem g hg).1⟩, (hmem g hg).2, Or.inr ⟨_, hgW, rfl⟩⟩

/-- The stabiliser of an edge keeps its new faces. -/
theorem smul_mem_edgeFaces_iff {g : stabilizer G x} (hg : (g : G) • y = y) (a : 𝒯.Child x) :
    g • a ∈ 𝒯.edgeFaces x y ↔ a ∈ 𝒯.edgeFaces x y := by
  suffices h : ∀ (g : stabilizer G x), (g : G) • y = y → ∀ b : 𝒯.Child x,
      b ∈ 𝒯.edgeFaces x y → g • b ∈ 𝒯.edgeFaces x y by
    refine ⟨fun ha => ?_, h g hg a⟩
    have := h g⁻¹ (by rw [Subgroup.coe_inv, inv_smul_eq_iff, hg]) _ ha
    rwa [inv_smul_smul] at this
  rintro g hg ⟨_, hb⟩ ⟨n, rfl, hn⟩
  exact ⟨(g : G) • n, rfl, by rw [𝒯.edge_smul, hn]; exact Prod.ext g.2 hg⟩

variable (R : Realisation (stabilizer G x) (𝒯.childGraph x) (𝒯.childSign x))

/-- The stabiliser of an edge keeps the planes of its bent surface: the new faces and the kept
faces touching them. -/
theorem smul_mem_union_orthogonalPlanes {g : stabilizer G x} (hg : (g : G) • y = y)
    (a : 𝒯.Child x) :
    g • a ∈ 𝒯.edgeFaces x y ∪ R.walls.orthogonalPlanes (𝒯.keptFaces x) (𝒯.edgeFaces x y) ↔
      a ∈ 𝒯.edgeFaces x y ∪ R.walls.orthogonalPlanes (𝒯.keptFaces x) (𝒯.edgeFaces x y) := by
  suffices h : ∀ (g : stabilizer G x), (g : G) • y = y → ∀ a : 𝒯.Child x,
      a ∈ 𝒯.edgeFaces x y ∪ R.walls.orthogonalPlanes (𝒯.keptFaces x) (𝒯.edgeFaces x y) →
      g • a ∈ 𝒯.edgeFaces x y ∪ R.walls.orthogonalPlanes (𝒯.keptFaces x) (𝒯.edgeFaces x y) by
    refine ⟨fun ha => ?_, h g hg a⟩
    have := h g⁻¹ (by rw [Subgroup.coe_inv, inv_smul_eq_iff, hg]) _ ha
    rwa [inv_smul_smul] at this
  intro g hg a ha
  have hE := fun b => (𝒯.smul_mem_edgeFaces_iff hg b).2
  rcases ha with ha | ⟨⟨k, hk⟩, b, hb, hab⟩
  · exact Or.inl (hE a ha)
  · refine Or.inr ⟨⟨(g : G) • k, ?_⟩, g • b, hE b hb, (R.inner_wall_eq_zero_iff _ _).2
      (𝒯.isInvariant_childGraph x g ((R.inner_wall_eq_zero_iff b a).1 hab))⟩
    show Sum.map _ _ a.1 = _
    rw [hk]
    rfl

/-- **Finitely many triangles up to the symmetries of the edge.** -/
theorem exists_finite_midCells_edgeFaces (y : V) :
    let T := 𝒯.edgeFaces x y ∪ R.walls.orthogonalPlanes (𝒯.keptFaces x) (𝒯.edgeFaces x y)
    let P := R.walls.restrict T
    let A : Set T := Subtype.val ⁻¹' 𝒯.edgeFaces x y
    ∃ Q ⊆ midCells P A, Q.Finite ∧ ∀ c ∈ midCells P A, ∃ g : stabilizer G x, (g : G) • y = y ∧
      ∃ σ : T ≃ T, (∀ i, (σ i).1 = g • i.1) ∧
        c.map (Equiv.sumCongr σ σ.finsetCongr).finsetCongr.toEmbedding ∈ Q := by
  intro T P A
  let Γ : Set (T ≃ T) :=
    {σ | ∃ g : stabilizer G x, (g : G) • y = y ∧ ∀ i, (σ i).1 = g • i.1}
  obtain ⟨E, hE, hErep⟩ := 𝒯.exists_finite_sides x y
  have hA : ∀ σ ∈ Γ, ∀ i, σ i ∈ A ↔ i ∈ A := by
    rintro σ ⟨g, hg, e⟩ i
    show (σ i).1 ∈ 𝒯.edgeFaces x y ↔ i.1 ∈ 𝒯.edgeFaces x y
    rw [e]
    exact 𝒯.smul_mem_edgeFaces_iff hg i.1
  have hσ : ∀ σ ∈ Γ, ∀ i j, (P.wall (σ i)).inner (P.wall (σ j)) =
      (P.wall i).inner (P.wall j) := by
    rintro σ ⟨g, -, e⟩ i j
    show (R.walls.wall (σ i).1).inner (R.walls.wall (σ j).1) = _
    rw [e, e]
    exact Wall.inner_eq_of_value_apply_eq (R.value_smul g i.1) (R.value_smul g j.1)
  have hrep : ∀ n ∈ A, ∀ m, IsOrth P n m →
      ∃ σ ∈ Γ, (σ n, σ m) ∈ (fun p : T × T => (p.1.1, p.2.1)) ⁻¹' E := by
    intro n hn m hnm
    obtain ⟨g, hg, hgE⟩ := hErep n.1 hn m.1 ((R.inner_wall_eq_zero_iff n.1 m.1).1 hnm)
    exact ⟨(MulAction.toPerm g).subtypeEquiv fun a =>
      (𝒯.smul_mem_union_orthogonalPlanes R hg a).symm, ⟨g, hg, fun i => rfl⟩, hgE⟩
  obtain ⟨Q, hQ, hQfin, hQrep⟩ := exists_finite_midCells hσ hA
    (hE.preimage fun p _ q _ h =>
      Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))) hrep
  refine ⟨Q, hQ, hQfin, fun c hc => ?_⟩
  obtain ⟨σ, ⟨g, hg, e⟩, hc'⟩ := hQrep c hc
  exact ⟨g, hg, σ, e, hc'⟩

end Manifold3.Pattern.TreeOfPieces

end
