/-
The sum over Feynman graphs as a sum over isomorphism classes.
-/
import Canon.Lemmas.FieldTheory.BVBFV.GraphIsomorphisms
import Canon.Lemmas.Supplements.BVBFV.ConnectedGraphs
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.ClosedSplit
import Canon.Lemmas.FieldTheoryResults.BVBFV.EmptyGraph

/-!
# The sum over isomorphism classes of Feynman graphs

The weight of a Feynman graph does not depend on the numbers of its bulk vertices.  So the sum over
the graphs with `k` numbered vertices, divided by `k!`, is the sum over the isomorphism classes of
oriented graphs, each divided by the number of its automorphisms.  An oriented graph is decorated in
all possible ways: at each bulk vertex the half-edges are matched with the fields of a monomial of
the interaction, which gives the vertex tensors, the boundary vertices carry the boundary fields and
the leaves the residual fields.

## Main results

* `Supplements.graphWeight_renumberGraph`: the weight of a graph with renumbered vertices.
* `Supplements.coeff_graphSum`: **the sum over isomorphism classes.**
* `Supplements.coeff_connectedGraphSum`: the sum over those of connected graphs.

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements

open BVBFV BVBFV.FeynmanGraph FieldTheoryResults.BVBFV QuantisationTheory.BVBFV QuantisationTheory.BVBFV.Union

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} (W : ResidualSpace P)
  {V : BFLikeTheory n P.M (1 : ι → ℤ)} {k : ℕ} {l : List (W.fields ι).Point}

/-- The leaves of a graph with renumbered vertices. -/
def renumberedLeaf (p : Equiv.Perm (Fin k)) (Γ : FeynmanGraph V k (boundaryWord l)) :
    {h // (renumberGraph p Γ).partner h = none} ≃ {h // Γ.partner h = none} :=
  (relabelHalfEdge Γ.monomial p).subtypeEquiv fun _ => Option.map_eq_none_iff

/-- The decorations of a graph with renumbered vertices. -/
def renumberedDecoration (p : Equiv.Perm (Fin k)) (Γ : FeynmanGraph V k (boundaryWord l)) :
    Γ.Decoration ≃ (renumberGraph p Γ).Decoration :=
  (Equiv.equivCongr (renumberedLeaf W p Γ).symm (Equiv.refl _)).subtypeEquiv fun δ => by
    refine (renumberedLeaf W p Γ).surjective.forall.trans (forall_congr' fun h => ?_)
    refine exists_congr fun i => exists_congr fun r => ?_
    rw [show (renumberedLeaf W p Γ h).1.field = h.1.field from
      field_relabelHalfEdge _ _ h.1]
    rfl

/-- Where a half-edge of the renumbered graph leads. -/
theorem next_renumberedDecoration (p : Equiv.Perm (Fin k))
    {Γ : FeynmanGraph V k (boundaryWord l)} (δ : Γ.Decoration)
    (h : FeynmanGraph.HalfEdge V (renumberGraph p Γ).monomial (boundaryWord l)) :
    δ.next (relabelHalfEdge Γ.monomial p h) =
      ((renumberedDecoration W p Γ δ).next h).map
        (relabelHalfEdge Γ.monomial p) id := by
  rcases e : (renumberedDecoration W p Γ δ).next h with h' | a
  · rw [Decoration.next_eq_inl] at e
    exact Decoration.next_eq_inl.2 (((FeynmanDiagram.relabelIso p _).partner_halfEdge h).trans
      (congrArg (Option.map _) e))
  · obtain ⟨e', rfl⟩ := Decoration.next_eq_inr.1 e
    exact Decoration.next_eq_inr.2 ⟨((FeynmanDiagram.relabelIso p _).partner_halfEdge h).trans
      (Option.map_eq_none_iff.2 e'), rfl⟩

section

variable {V : Interaction n P.M ι} {G : GaugeData n P.M P.N} {l : List (G.variables ι).Point}
  {a : ℕ}

/-- With all variables on one side the insertions at boundary vertices stay. -/
theorem outer_insertion_closedSplit_inr (f : Fin a → Fin k) {τ : Fin k → V.Monomial}
    (h : Σ b : Fin (boundaryCount G l), Fin (blockAt G l b).2.length) :
    (closedSplit (G := G) l).outer.insertion (V := V) (τ := τ) f (Sum.inr h) = Sum.inr h := by
  obtain ⟨b, i⟩ := h
  have hv : (closedSplit (G := G) l).outer.vertex b = b :=
    List.Nodup.injective_get (l := boundaryPositions G l)
      ((List.nodup_finRange _).filter _) ((closedSplit (G := G) l).outer.get_vertex b)
  exact congrArg Sum.inr (Sigma.ext hv
    ((Fin.heq_ext_iff ((closedSplit (G := G) l).outer.length_blockAt_vertex b)).2 rfl))

/-- **The weight of a graph with renumbered vertices.** -/
theorem graphWeight_eq_of_perm (hdeg : ∀ r, G.deg r ≤ n + 1)
    (hint : FeynmanStateConverges V G P.orientation P.boundaryOrientation)
    (p : Equiv.Perm (Fin k)) {τ : Fin k → V.Monomial}
    {Γ : _root_.BVBFV.HalfEdge V G τ l → _root_.BVBFV.HalfEdge V G τ l ⊕ Fin l.length}
    {Γ' : _root_.BVBFV.HalfEdge V G (fun i => τ (p i)) l →
      _root_.BVBFV.HalfEdge V G (fun i => τ (p i)) l ⊕ Fin l.length}
    (hΓ' : IsGraph V G _ l Γ') (h : ∀ g, Γ ((closedSplit l).outer.insertion p g) =
      (Γ' g).map ((closedSplit l).outer.insertion p) id) :
    _root_.BVBFV.graphWeight V G P.orientation P.boundaryOrientation τ l Γ =
      _root_.BVBFV.graphWeight V G P.orientation P.boundaryOrientation _ l Γ' := by
  let e : Fin 0 ⊕ Fin k ≃ Fin k := (Equiv.emptySum _ _).trans p
  let L := closedSplit (G := G) l
  have hE := isEmpty_halfEdge_nil (V := V) (G := G) fun i => τ ((e ∘ Sum.inl) i)
  let Q₂ : L.InnerEdge (V := V) e τ → L.InnerEdge (V := V) e τ ⊕
      Fin ([] : List (G.variables ι).Point).length := fun h => (hE.false h).elim
  have hQ₂ : IsGraph V G _ [] Q₂ :=
    ⟨fun h => (hE.false h).elim, fun h => (hE.false h).elim, fun a => a.elim0⟩
  have hs : splitGraph L e Γ' Q₂ = Γ := funext fun g => by
    obtain ⟨g | g, rfl⟩ := (L.insertionEquiv e).surjective g
    · exact (hE.false g).elim
    · exact (isSubgraph_outer L e _ _ g).trans (h g).symm
  have h := graphWeight_splitGraph L e hdeg (.inr (inferInstanceAs (IsEmpty (Fin 0)))) hΓ' hQ₂
    (hint _ _ _ _ hΓ') (hint _ _ _ _ hQ₂)
  rwa [splittingSign_eq_one L fun _ j => j.elim0, graphWeight_empty, Units.val_one, Int.cast_one,
    one_mul, one_mul, hs] at h

end

/-- **The weight of a graph does not depend on the numbers of its vertices.** -/
theorem graphWeight_renumberGraph (p : Equiv.Perm (Fin k))
    {Γ : FeynmanGraph V k (boundaryWord l)} (δ : Γ.Decoration) :
    W.graphWeight (renumberGraph p Γ) (renumberedDecoration W p Γ δ) = W.graphWeight Γ δ := by
  let ρ : _root_.BVBFV.HalfEdge V.toInteraction W.gaugeData (fun i => Γ.monomial (p i)) l →
      _root_.BVBFV.HalfEdge V.toInteraction W.gaugeData Γ.monomial l :=
    relabelHalfEdge (J := boundaryWord l) Γ.monomial p
  have hins : (closedSplit (G := W.gaugeData) l).outer.insertion p = ρ := funext fun h => by
    rcases h with h | h
    · rfl
    · exact outer_insertion_closedSplit_inr p h
  refine (W.graphWeight_next _).symm.trans (Eq.trans ?_ (W.graphWeight_next δ))
  refine (graphWeight_eq_of_perm W.deg_le (feynmanStateConverges W _) p
    (W.isGraph_next (renumberedDecoration W p Γ δ)) fun g => ?_).symm
  rw [hins]
  exact next_renumberedDecoration W p δ g

/-- The sum over the decorations of a graph with renumbered vertices. -/
theorem sum_graphWeight_renumberGraph (p : Equiv.Perm (Fin k))
    (Γ : FeynmanGraph V k (boundaryWord l)) :
    ∑ δ : (renumberGraph p Γ).Decoration, W.graphWeight (renumberGraph p Γ) δ =
      ∑ δ : Γ.Decoration, W.graphWeight Γ δ :=
  ((renumberedDecoration W p Γ).sum_comp _).symm.trans
    (Finset.sum_congr rfl fun δ _ => graphWeight_renumberGraph W p δ)

variable (V l)

open Classical in
/-- **The sum over isomorphism classes**: the coefficient of `k` vertices in the sum over Feynman
graphs is the sum over the isomorphism classes of oriented graphs with `k` bulk vertices, each
divided by the number of its automorphisms, of the weights of all ways to decorate the graph. -/
theorem coeff_graphSum (k : ℕ) : PowerSeries.coeff k (W.graphSum V l) =
    ∑ c : Quotient (isomorphismSetoid
        (toFeynmanDiagram : FeynmanGraph V k (boundaryWord l) → FeynmanDiagram V k _)),
      (Nat.card (FeynmanDiagram.Iso c.out.toFeynmanDiagram c.out.toFeynmanDiagram) : ℂ)⁻¹ •
        ∑ Γ : FeynmanGraph V k (boundaryWord l),
          Nat.card {φ : FeynmanDiagram.Iso c.out.toFeynmanDiagram Γ.toFeynmanDiagram //
            φ.vertex = 1} • ∑ δ : Γ.Decoration, W.graphWeight Γ δ := by
  rw [ResidualSpace.graphSum, PowerSeries.coeff_mk]
  exact sum_eq_sum_isomorphismClasses (u := toFeynmanDiagram) renumberGraph (fun _ _ => rfl)
    toFeynmanDiagram_injective fun p Γ => sum_graphWeight_renumberGraph W p Γ

open Classical in
/-- The same for the sum over graphs with named vertices. -/
theorem coeff_feynmanState_eq_sum_isomorphismClasses (k : ℕ) :
    PowerSeries.coeff k
        (feynmanState V.toInteraction W.gaugeData P.orientation P.boundaryOrientation l) =
    ∑ c : Quotient (isomorphismSetoid
        (toFeynmanDiagram : FeynmanGraph V k (boundaryWord l) → FeynmanDiagram V k _)),
      (Nat.card (FeynmanDiagram.Iso c.out.toFeynmanDiagram c.out.toFeynmanDiagram) : ℂ)⁻¹ •
        ∑ Γ : FeynmanGraph V k (boundaryWord l),
          Nat.card {φ : FeynmanDiagram.Iso c.out.toFeynmanDiagram Γ.toFeynmanDiagram //
            φ.vertex = 1} • ∑ δ : Γ.Decoration, W.graphWeight Γ δ := by
  rw [← W.graphSum_eq_feynmanState]
  exact coeff_graphSum W V l k

open Classical in
/-- **The sum over the isomorphism classes of connected graphs**: the exponent of the state, each
graph divided by the number of its automorphisms. -/
theorem coeff_connectedGraphSum (k : ℕ) : PowerSeries.coeff k (connectedGraphSum W V l) =
    ∑ c : Quotient (isomorphismSetoid
        (toFeynmanDiagram : FeynmanGraph V k (boundaryWord l) → FeynmanDiagram V k _)),
      if c.out.IsConnected then
        (Nat.card (FeynmanDiagram.Iso c.out.toFeynmanDiagram c.out.toFeynmanDiagram) : ℂ)⁻¹ •
          ∑ Γ : FeynmanGraph V k (boundaryWord l),
            Nat.card {φ : FeynmanDiagram.Iso c.out.toFeynmanDiagram Γ.toFeynmanDiagram //
              φ.vertex = 1} • ∑ δ : Γ.Decoration, W.graphWeight Γ δ
      else 0 := by
  rw [connectedGraphSum, PowerSeries.coeff_mk]
  refine (sum_eq_sum_isomorphismClasses (u := toFeynmanDiagram) renumberGraph (fun _ _ => rfl)
    toFeynmanDiagram_injective fun p Γ => ?_).trans (Finset.sum_congr rfl fun c _ => ?_)
  · refine if_congr (FeynmanDiagram.relabelIso p Γ.toFeynmanDiagram).isConnected_iff
      (sum_graphWeight_renumberGraph W p Γ) rfl
  · split_ifs with hc
    · refine congrArg _ (Finset.sum_congr rfl fun Γ _ => ?_)
      rcases isEmpty_or_nonempty {φ : FeynmanDiagram.Iso c.out.toFeynmanDiagram
        Γ.toFeynmanDiagram // φ.vertex = 1} with h | ⟨φ, _⟩
      · rw [Nat.card_of_isEmpty, zero_smul, zero_smul]
      · rw [if_pos (φ.isConnected_iff.1 hc)]
    · refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun Γ _ => ?_)
      rcases isEmpty_or_nonempty {φ : FeynmanDiagram.Iso c.out.toFeynmanDiagram
        Γ.toFeynmanDiagram // φ.vertex = 1} with h | ⟨φ, _⟩
      · rw [Nat.card_of_isEmpty, zero_smul]
      · rw [if_neg fun h => hc (φ.isConnected_iff.2 h), smul_zero]

end Supplements
