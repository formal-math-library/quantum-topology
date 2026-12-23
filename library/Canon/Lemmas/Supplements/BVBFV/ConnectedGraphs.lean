/-
The sum over Feynman graphs as the exponential of the connected ones.
-/
import Canon.Lemmas.FieldTheory.BVBFV.GraphSum
import Canon.Lemmas.Supplements.BVBFV.ExponentialFormula
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleGaugeData
import Canon.Lemmas.StatementNotions.BVBFV.ConnectedGraphs

/-!
# The sum over Feynman graphs as the exponential of the connected ones

On a manifold of dimension at least two the sum over all Feynman graphs is the sum over those
without fields times the exponential of the sum over the connected graphs with fields.  Without
fields it is the exponential of the connected graphs in the variable that counts vertices.

## Main definitions

* `Supplements.connectedGraphSum`: the sum over the connected graphs.

## Main results

* `Supplements.isConnectedPairing_next`: connected graphs and connected pairings.
* `Supplements.derivative_graphSum_nil`: **the sum over graphs without fields.**
* `Supplements.graphSum_eq_mul_exponential`: **the sum over graphs on a list of fields.**

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Function
open BVBFV BVBFV.FeynmanGraph FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} (W : ResidualSpace P)
  {V : BFLikeTheory n P.M (1 : ι → ℤ)} {k : ℕ} {l : List (W.fields ι).Point}
  {Γ : FeynmanGraph V k (boundaryWord l)} (δ : Γ.Decoration)

/-- The place of a vertex: a bulk vertex, or the field of a boundary vertex. -/
def vertexPlace (l : List (W.fields ι).Point) :
    Fin k ⊕ Fin (boundaryVertices l).length → Fin k ⊕ Fin l.length :=
  Sum.map id (boundaryVertices l).get

/-- The vertex of a place: a residual field stands at the vertex of its leaf. -/
theorem exists_vertex_place (p : Fin k ⊕ Fin l.length) :
    ∃ v, (∀ w, vertexPlace W l w = p → w = v) ∧
      (∀ h a, δ.next h = Sum.inr a → Sum.inr a = p → h.vertex = v) ∧
      (vertexPlace W l v = p ∨ ∃ h a, δ.next h = Sum.inr a ∧ Sum.inr a = p ∧ h.vertex = v) := by
  have hg := W.isGraph_next δ
  rcases p with v | i
  · refine ⟨Sum.inl v, fun w hw => ?_, fun _ _ _ e => (Sum.inr_ne_inl e).elim, .inl rfl⟩
    rcases w with w | w
    · exact congrArg Sum.inl (Sum.inl_injective hw)
    · cases hw
  · have hb (b) : (CompositeIndex.block? (l.get ((boundaryVertices l).get b)).1).isSome :=
      (List.mem_filter.1 (List.get_mem (boundaryVertices l) b)).2
    by_cases hi : CompositeIndex.block? (l.get i).1 = none
    · obtain ⟨(h : FeynmanGraph.HalfEdge V Γ.monomial (boundaryWord l)), hh, hu⟩ := hg.2.2 i hi
      refine ⟨h.vertex, fun w hw => ?_, fun h' a e ha => ?_, .inr ⟨h, i, hh, rfl, rfl⟩⟩
      · rcases w with w | w
        · cases hw
        · have hw' : (boundaryVertices l).get w = i := Sum.inr_injective hw
          have := hb w
          rw [hw', hi] at this
          cases this
      · cases ha
        exact congrArg FeynmanGraph.HalfEdge.vertex (hu h' e)
    · have him : i ∈ boundaryVertices l :=
        List.mem_filter.2 ⟨List.mem_finRange _, Option.isSome_iff_ne_none.2 hi⟩
      obtain ⟨b, hb'⟩ := List.get_of_mem him
      refine ⟨Sum.inr b, fun w hw => ?_, fun h a e ha => ?_, .inl (congrArg Sum.inr hb')⟩
      · rcases w with w | w
        · cases hw
        · exact congrArg Sum.inr ((List.nodup_finRange _).filter _ |>.injective_get
            ((Sum.inr_injective hw).trans hb'.symm))
      · cases ha
        exact absurd (block_eq_none_of_isGraph hg h i e) hi

/-- **A decorated graph is connected** if and only if its pairing is. -/
theorem isConnectedPairing_next :
    IsConnectedPairing (V := V.toInteraction) (G := W.gaugeData) k Γ.monomial l δ.next ↔
      Γ.IsConnected := by
  classical
  choose own h1 h2 h3 using exists_vertex_place W δ
  have hown (v) : own (vertexPlace W l v) = v := (h1 _ v rfl).symm
  have hplace : insertionPlace (V := V.toInteraction) (G := W.gaugeData) (τ := Γ.monomial)
      (l := l) = fun h : FeynmanGraph.HalfEdge V Γ.monomial (boundaryWord l) =>
        vertexPlace W l h.vertex := by
    funext h
    rcases h with h | h <;> rfl
  have hdiv (φ : Fin k ⊕ Fin l.length → Bool) :
      IsDivision (V := V.toInteraction) (G := W.gaugeData) δ.next φ ↔
        ∀ h : FeynmanGraph.HalfEdge V Γ.monomial (boundaryWord l),
          φ ((δ.next h).elim (fun h => vertexPlace W l h.vertex) Sum.inr) =
            φ (vertexPlace W l h.vertex) :=
    Iff.of_eq (congrArg (fun f : FeynmanGraph.HalfEdge V Γ.monomial (boundaryWord l) →
      Fin k ⊕ Fin l.length => ∀ h, φ ((δ.next h).elim f Sum.inr) = φ (f h)) hplace)
  let S : SimpleGraph (Fin k ⊕ Fin (boundaryVertices l).length) :=
    SimpleGraph.fromRel fun a b => ∃ h h', Γ.partner h = some h' ∧ h.vertex = a ∧ h'.vertex = b
  constructor
  · rintro ⟨⟨p⟩, hc⟩
    refine (SimpleGraph.connected_iff _).2 ⟨fun a b => ?_, ⟨own p⟩⟩
    have h := hc (fun p => decide (S.Reachable a (own p))) ((hdiv _).2 fun h => ?_)
      (vertexPlace W l a) (vertexPlace W l b)
    · rw [hown, hown] at h
      exact of_decide_eq_true (h.symm.trans (decide_eq_true (SimpleGraph.Reachable.refl a)))
    · refine decide_eq_decide.2 ?_
      rcases e : δ.next h with h' | i
      · have e := Decoration.next_eq_inl.1 e
        have hr : S.Reachable h.vertex h'.vertex := SimpleGraph.Adj.reachable
          ((SimpleGraph.fromRel_adj _ _ _).2
            ⟨(Γ.vertex_partner e).symm, .inl ⟨h, h', e, rfl, rfl⟩⟩)
        rw [Sum.elim_inl, hown, hown]
        exact ⟨fun h => h.trans hr.symm, fun h => h.trans hr⟩
      · rw [Sum.elim_inr, hown, h2 _ h i e rfl]
  · intro hc
    refine ⟨⟨vertexPlace W l hc.nonempty.some⟩, fun φ hφ => ?_⟩
    rw [hdiv] at hφ
    have hv (a b) : φ (vertexPlace W l a) = φ (vertexPlace W l b) := by
      induction (SimpleGraph.reachable_iff_reflTransGen _ _).1 (hc.preconnected a b) with
      | refl => rfl
      | tail _ h ih =>
        have key {h h'} (e : Γ.partner h = some h') :
            φ (vertexPlace W l h'.vertex) = φ (vertexPlace W l h.vertex) := by
          have := hφ h
          rwa [Decoration.next_eq_inl.2 e] at this
        rcases ((SimpleGraph.fromRel_adj _ _ _).1 h).2 with
          ⟨h, h', e, rfl, rfl⟩ | ⟨h, h', e, rfl, rfl⟩
        exacts [ih.trans (key e).symm, ih.trans (key e)]
    have hp (p) : φ p = φ (vertexPlace W l (own p)) := by
      rcases h3 p with h | ⟨h, a, e, rfl, hv⟩
      · rw [h]
      · have := hφ h
        rw [e, Sum.elim_inr] at this
        rw [← hv, this]
    exact fun p q => (hp p).trans ((hv _ _).trans (hp q).symm)

variable (V) in
open Classical in
/-- The sum over the connected Feynman graphs. -/
def connectedGraphSum (l : List (W.fields ι).Point) : StateRing :=
  PowerSeries.mk fun k => (k.factorial : ℂ)⁻¹ • ∑ Γ : FeynmanGraph V k (boundaryWord l),
    if Γ.IsConnected then ∑ δ : Γ.Decoration, W.graphWeight Γ δ else 0

end Supplements

namespace Supplements

open QuantisationTheory.BVBFV QuantisationTheory.BVBFV.ClusterLimit StatementNotions.BVBFV

variable {n : ℕ} {P : PolarisedManifold (n + 1)} {ι : Type} (W : ResidualSpace P)
  (V : BFLikeTheory (n + 1) P.M (1 : ι → ℤ))

/-- It is the sum over the connected pairings. -/
theorem connectedGraphSum_eq : connectedGraphSum W V =
    graphClassState V.toInteraction W.gaugeData (IsConnectedPairing (G := W.gaugeData)) := by
  classical
  funext l
  refine PowerSeries.ext fun k => ?_
  rw [connectedGraphSum, graphClassState, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  refine congrArg _ ?_
  simp only [← Finset.sum_filter]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => ⟨x.1.monomial, x.2.next⟩) (fun x hx => ?_)
    (fun x _ y _ h => eq_of_next_eq h) (fun x hx => ?_) fun x _ => (W.graphWeight_next x.2).symm
  · exact Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_filter.2
      ⟨Finset.mem_univ _, W.isGraph_next x.2⟩, (isConnectedPairing_next W x.2).2
        (Finset.mem_filter.1 (Finset.mem_sigma.1 hx).1).2⟩⟩
  · obtain ⟨hx, hc⟩ := Finset.mem_filter.1 (Finset.mem_sigma.1 hx).2
    obtain ⟨Γ, δ, h⟩ := W.exists_next_eq (Finset.mem_filter.1 hx).2
    refine ⟨⟨Γ, δ⟩, Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (isConnectedPairing_next W δ).1 ?_⟩, Finset.mem_univ _⟩, h⟩
    obtain ⟨τ, p⟩ := x
    cases h
    exact hc

/-- **The sum over graphs with fields** is that over graphs without fields times the exponential of
the connected graphs. -/
theorem graphSum_eq_mul_exponential (l : List (W.fields ι).Point) :
    W.graphSum V l = W.graphSum V [] *
      exponential (fun l => if l.length = 0 then 0 else connectedGraphSum W V l) rfl l := by
  rw [W.graphSum_eq_feynmanState V, connectedGraphSum_eq W V]
  exact feynmanState_eq_mul_exp W.deg_le (feynmanStateConverges W V.toInteraction) l

/-- Without fields a graph is connected if every closed set of vertices has the first one. -/
theorem isRootedGraph_iff {V : Interaction (n + 1) P.M ι} {G : GaugeData (n + 1) P.M P.N} {k : ℕ}
    {τ : Fin (k + 1) → V.Monomial}
    {Γ : BVBFV.HalfEdge V G τ ([] : List (G.variables ι).Point) →
      BVBFV.HalfEdge V G τ [] ⊕ Fin ([] : List (G.variables ι).Point).length}
    (hΓ : IsGraph V G τ [] Γ) :
    IsRootedGraph (k + 1) τ [] Γ ↔ IsConnectedPairing (k + 1) τ [] Γ := by
  classical
  have hmem {g : BVBFV.HalfEdge V G τ ([] : List (G.variables ι).Point)} {β : Finset (Fin (k + 1))}
      {φ : Fin (k + 1) ⊕ Fin ([] : List (G.variables ι).Point).length → Bool}
      (hφ : ∀ v, φ (Sum.inl v) = true ↔ v ∈ β) :
      g.vertex ∈ β.disjSum ∅ ↔ φ (insertionPlace g) = true := by
    rcases g with g | g
    · exact Finset.inl_mem_disjSum.trans (hφ g.1).symm
    · exact g.1.elim0
  have hdiv {β : Finset (Fin (k + 1))}
      {φ : Fin (k + 1) ⊕ Fin ([] : List (G.variables ι).Point).length → Bool}
      (hφ : ∀ v, φ (Sum.inl v) = true ↔ v ∈ β) : IsClosedCluster Γ β ↔ IsDivision Γ φ := by
    refine ⟨fun h g => ?_, fun h g hg => ?_⟩ <;> rcases e : Γ g with g' | i
    · refine Bool.eq_iff_iff.2 ⟨fun h' => ?_, fun h' => ?_⟩
      · obtain ⟨g'', e', h''⟩ := h g' ((hmem hφ).2 h')
        rw [(hΓ.1 g g' e).1] at e'
        exact (hmem hφ).1 (Sum.inl_injective e' ▸ h'')
      · obtain ⟨g'', e', h''⟩ := h g ((hmem hφ).2 h')
        rw [e] at e'
        exact (hmem hφ).1 (Sum.inl_injective e' ▸ h'')
    · exact i.elim0
    · have := h g
      rw [e] at this
      exact ⟨g', rfl, (hmem hφ).2 (this.trans ((hmem hφ).1 hg))⟩
    · exact i.elim0
  constructor
  · refine fun h => ⟨⟨Sum.inl 0⟩, fun φ hφ => ?_⟩
    have key (v) : φ (Sum.inl v) = φ (Sum.inl 0) := by
      by_contra hv
      obtain ⟨w, hw, h0⟩ := h (Finset.univ.filter fun v => φ (Sum.inl v) ≠ φ (Sum.inl 0))
        ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩⟩
        ((hdiv (φ := fun z => φ z != φ (Sum.inl 0)) (by simp)).2
          fun g => congrArg (· != φ (Sum.inl 0)) (hφ g))
      exact (Finset.mem_filter.1 hw).2 (by rw [show w = 0 from Fin.ext h0])
    rintro (v | i) (w | j)
    exacts [(key v).trans (key w).symm, j.elim0, i.elim0, i.elim0]
  · rintro ⟨-, h⟩ β ⟨v, hv⟩ hβ
    have := h (Sum.elim (fun v => decide (v ∈ β)) fun _ => true) ((hdiv (by simp)).1 hβ)
      (Sum.inl v) (Sum.inl 0)
    exact ⟨0, of_decide_eq_true (this.symm.trans (decide_eq_true hv)), rfl⟩

/-- **The sum over graphs without fields** is the exponential of the connected ones in the variable
that counts vertices. -/
theorem derivative_graphSum_nil :
    PowerSeries.derivative (LaurentPolynomial ℂ) (W.graphSum V []) = W.graphSum V [] *
      PowerSeries.derivative (LaurentPolynomial ℂ) (connectedGraphSum W V []) := by
  classical
  rw [W.graphSum_eq_feynmanState V, connectedGraphSum_eq W V, derivative_feynmanState_nil W.deg_le
    fun k τ Γ hΓ => feynmanStateConverges W V.toInteraction k τ [] Γ hΓ]
  refine congrArg _ (PowerSeries.ext fun k => ?_)
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative, graphClassState, graphClassState,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  refine congrArg (_ • · * _) (Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun Γ hΓ => ?_)
  rw [if_congr (isRootedGraph_iff (Finset.mem_filter.1 hΓ).2) rfl rfl]

end Supplements
