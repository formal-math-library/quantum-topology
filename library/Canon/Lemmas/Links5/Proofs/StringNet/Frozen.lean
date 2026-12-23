/-
Isotopies of topological graphs that change nothing in a set.
-/
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Position.Moves
import Canon.Other.Proofs.QuantumInvariant.StringNet.Space

/-!
# Isotopies relative to a set

Two positions of the vertices and edges of a graph coincide in a set when what one of them puts
there the other puts at the same place. An isotopy relative to the set keeps the part of the graph
in it.

## Main definitions

* `Links5.StringNet.SameIn`: positions of vertices and edges that coincide in a set.
* `Links5.StringNet.IsIsotopicRel`: isotopies relative to a set.

## Main results

* `Links5.StringNet.isIsotopicRel_mapMove`: moves that fix the set give such isotopies.
-/

open CategoryTheory MonoidalCategory Set Topology Function

namespace Links5.StringNet

open Canon.StringNet (BoundaryValue ColouredGraph IsMoveFamily)

universe s v u

section Positions

variable {S : Type s} {ι κ : Type*}

/-- The positions `p` and `q` of vertices and edges coincide in the set `F`. -/
def SameIn (F : Set S) (p q : (ι → S) × (κ → ℝ → S)) : Prop :=
  (∀ v, p.1 v ∈ F ∨ q.1 v ∈ F → q.1 v = p.1 v) ∧
    ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, p.2 e t ∈ F ∨ q.2 e t ∈ F → q.2 e t = p.2 e t

theorem SameIn.refl (F : Set S) (p : (ι → S) × (κ → ℝ → S)) : SameIn F p p :=
  ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem SameIn.symm {F : Set S} {p q : (ι → S) × (κ → ℝ → S)} (h : SameIn F p q) : SameIn F q p :=
  ⟨fun v hv => (h.1 v hv.symm).symm, fun e t ht he => (h.2 e t ht he.symm).symm⟩

theorem SameIn.trans {F : Set S} {p q r : (ι → S) × (κ → ℝ → S)} (h : SameIn F p q)
    (h' : SameIn F q r) : SameIn F p r := by
  refine ⟨fun v hv => ?_, fun e t ht he => ?_⟩
  · rcases hv with hv | hv
    · have h1 := h.1 v (.inl hv)
      exact (h'.1 v (.inl (h1 ▸ hv))).trans h1
    · have h1 := h'.1 v (.inr hv)
      exact h1.trans (h.1 v (.inr (h1 ▸ hv)))
  · rcases he with he | he
    · have h1 := h.2 e t ht (.inl he)
      exact (h'.2 e t ht (.inl (h1 ▸ he))).trans h1
    · have h1 := h'.2 e t ht (.inr he)
      exact h1.trans (h.2 e t ht (.inr (h1 ▸ he)))

theorem SameIn.mono {F F' : Set S} {p q : (ι → S) × (κ → ℝ → S)} (h : SameIn F p q)
    (hF : F' ⊆ F) : SameIn F' p q :=
  ⟨fun v hv => h.1 v (hv.imp (hF ·) (hF ·)), fun e t ht he => h.2 e t ht (he.imp (hF ·) (hF ·))⟩

end Positions

variable {S : Type s} [TopologicalSpace S] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {o : Canon.SurfaceOrientation S} {U F : Set S} {B : BoundaryValue S C}
  {G G' : ColouredGraph o U B}

/-- Two graphs are isotopic relative to the set `F` when an isotopy leads from one to the other that
changes nothing in `F`. -/
def IsIsotopicRel (F : Set S) (G G' : ColouredGraph o U B) : Prop :=
  ∃ (p : ℝ → Fin G.numVertices → S) (γ : ℝ → Fin G.numEdges → ℝ → S),
    (∀ v, ContinuousOn (fun t => p t v) (Icc 0 1)) ∧
    (∀ e, ContinuousOn (fun x : ℝ × ℝ => γ x.1 e x.2) (Icc 0 1 ×ˢ Icc 0 1)) ∧
    (p 0 = G.vertex ∧ γ 0 = G.edge) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, SameIn F (G.vertex, G.edge) (p t, γ t) ∧ ∃ H : ColouredGraph o U B,
      H.toGraphData = { G.toGraphData with vertex := p t, edge := γ t }) ∧
    G'.toGraphData = { G.toGraphData with vertex := p 1, edge := γ 1 }

theorem IsIsotopicRel.isIsotopic (h : IsIsotopicRel F G G') : G.IsIsotopic G' :=
  let ⟨p, γ, hp, hγ, h0, h, h1⟩ := h
  ⟨p, γ, hp, hγ, h0, fun t ht => (h t ht).2, h1⟩

/-- An isotopy relative to a set is one relative to its parts. -/
theorem IsIsotopicRel.mono {F' : Set S} (h : IsIsotopicRel F G G') (hF : F' ⊆ F) :
    IsIsotopicRel F' G G' :=
  let ⟨p, γ, hp, hγ, h0, h, h1⟩ := h
  ⟨p, γ, hp, hγ, h0, fun t ht => ⟨(h t ht).1.mono hF, (h t ht).2⟩, h1⟩

/-- Isotopies are isotopies relative to the empty set. -/
theorem isIsotopicRel_empty : IsIsotopicRel ∅ G G' ↔ G.IsIsotopic G' :=
  ⟨IsIsotopicRel.isIsotopic, fun ⟨p, γ, hp, hγ, h0, h, h1⟩ => ⟨p, γ, hp, hγ, h0, fun t ht =>
    ⟨⟨fun _ h => (or_self_iff.1 h).elim, fun _ _ _ h => (or_self_iff.1 h).elim⟩, h t ht⟩, h1⟩⟩

variable [T2Space S]

/-- A family of moves that fixes a set moves a graph by an isotopy relative to that set. -/
theorem isIsotopicRel_mapMove (G : ColouredGraph o U B) {H : ℝ → S → S}
    (hH : IsMoveFamily o U (range B.point) H) (hF : ∀ t, ∀ x ∈ F, H t x = x) :
    IsIsotopicRel F G (G.mapMove (hH.isMove 1)) := by
  have key : ∀ t x, x ∈ F ∨ H t x ∈ F → H t x = x := fun t x h => h.elim (hF t x) fun h =>
    (hH.isMove t).injective (hF t _ h)
  refine ⟨fun t v => H t (G.vertex v), fun t e s => H t (G.edge e s), fun v => ?_, fun e => ?_,
    ⟨funext fun v => hH.zero _, funext fun e => funext fun s => hH.zero _⟩, fun t ht =>
    ⟨⟨fun v => key t _, fun e s _ => key t _⟩, G.mapMove (hH.isMove t), rfl⟩, rfl⟩
  · exact (hH.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
  · exact hH.continuous.comp_continuousOn (continuousOn_fst.prodMk
      ((G.continuousOn_edge e).comp continuousOn_snd fun x hx => hx.2))

end Links5.StringNet
