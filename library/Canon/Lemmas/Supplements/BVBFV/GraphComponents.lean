/-
The components of a Feynman graph.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.SplitGraph

/-!
# The components of a Feynman graph

The bulk vertices and the variables of a graph may be divided into two parts that are not joined
to each other.  The component of a place is what no such division separates from it, and the graph
is this component, which is connected, beside the rest.

## Main definitions

* `Supplements.IsDivision`: the divisions into two parts.
* `Supplements.IsConnectedPairing`: the graphs without such a division.
* `Supplements.outsideComponent`: the places outside a component.

## Main results

* `Supplements.outsideComponent_splitGraph`: a connected graph beside another one is a component.
* `Supplements.exists_eq_splitGraph_outsideComponent`: a graph is a component beside the rest.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Function
open BVBFV QuantisationTheory.BVBFV QuantisationTheory.BVBFV.Union

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  {l : List (G.variables ι).Point} {K : ℕ} {τ : Fin K → V.Monomial}

/-- The place of an insertion: a bulk vertex, or the variable of a boundary vertex. -/
def insertionPlace : HalfEdge V G τ l → Fin K ⊕ Fin l.length :=
  Sum.map Sigma.fst fun b => (boundaryPositions G l).get b.1

/-- A **division** of the bulk vertices and variables of a graph into two parts, neither of which is
joined to the other. -/
def IsDivision (Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)
    (φ : Fin K ⊕ Fin l.length → Bool) : Prop :=
  ∀ h, φ ((Γ h).elim insertionPlace Sum.inr) = φ (insertionPlace h)

/-- A graph that is not empty is **connected** if it has no division into two parts. -/
def IsConnectedPairing (K : ℕ) (τ : Fin K → V.Monomial) (l : List (G.variables ι).Point)
    (Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) : Prop :=
  Nonempty (Fin K ⊕ Fin l.length) ∧ ∀ φ, IsDivision Γ φ → ∀ p q, φ p = φ q

open Classical in
/-- What is not in the component of `r`: the places that a division separates from it. -/
def outsideComponent (Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)
    (r p : Fin K ⊕ Fin l.length) : Bool :=
  decide (∃ φ, IsDivision Γ φ ∧ φ r = false ∧ φ p = true)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The component of a place has it. -/
theorem outsideComponent_self (Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)
    (r : Fin K ⊕ Fin l.length) : outsideComponent Γ r r = false := by
  classical
  exact decide_eq_false fun ⟨_, _, h, h'⟩ => Bool.false_ne_true (h.symm.trans h')

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A component is not joined to the rest. -/
theorem isDivision_outsideComponent (Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)
    (r : Fin K ⊕ Fin l.length) : IsDivision Γ (outsideComponent Γ r) := by
  classical
  exact fun h => decide_eq_decide.2 (exists_congr fun φ => and_congr_right fun hφ => by rw [hφ h])

section Split

variable {S R : List (G.variables ι).Point} (L : ListSplit S R l) {a o : ℕ}
  (e : Fin a ⊕ Fin o ≃ Fin K)
  {Q₁ : L.OuterEdge e τ → L.OuterEdge e τ ⊕ Fin R.length}
  {Q₂ : L.InnerEdge e τ → L.InnerEdge e τ ⊕ Fin S.length}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The place of an insertion of a part. -/
theorem insertionPlace_insertion (f : VariableEmbedding S l) (ev : Fin a → Fin K)
    (g : HalfEdge V G (fun i => τ (ev i)) S) :
    insertionPlace (f.insertion ev g) = Sum.map ev f.position (insertionPlace g) := by
  rcases g with g | g
  · rfl
  · exact congrArg Sum.inr (f.get_vertex g.1)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A division of two graphs side by side is one of each. -/
theorem isDivision_splitGraph {φ : Fin K ⊕ Fin l.length → Bool} :
    IsDivision (splitGraph L e Q₁ Q₂) φ ↔
      IsDivision Q₂ (φ ∘ Sum.map (e ∘ Sum.inl) L.inner.position) ∧
        IsDivision Q₁ (φ ∘ Sum.map (e ∘ Sum.inr) L.outer.position) := by
  have hpart : ∀ {X : List (G.variables ι).Point} (f : VariableEmbedding X l) {b : ℕ}
      (ev : Fin b → Fin K) {Q}, IsSubgraph f ev (splitGraph L e Q₁ Q₂) Q → ∀ g,
      (φ (((splitGraph L e Q₁ Q₂) (f.insertion ev g)).elim insertionPlace Sum.inr) =
        φ (insertionPlace (f.insertion ev g)) ↔
        φ (Sum.map ev f.position ((Q g).elim insertionPlace Sum.inr)) =
          φ (Sum.map ev f.position (insertionPlace g))) := fun f b ev Q hQ g => by
    rw [hQ g, insertionPlace_insertion]
    rcases Q g with u | u
    · simp only [Sum.map_inl, Sum.elim_inl, insertionPlace_insertion]
    · simp only [Sum.map_inr, Sum.elim_inr]
  exact (forall_insertion L e).trans (and_congr
    (forall_congr' (hpart L.inner _ (isSubgraph_inner L e Q₁ Q₂)))
    (forall_congr' (hpart L.outer _ (isSubgraph_outer L e Q₁ Q₂))))

include L e in
omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A place is one of a part. -/
theorem forall_place {p : Fin K ⊕ Fin l.length → Prop} :
    (∀ z, p z) ↔ (∀ z, p (Sum.map (e ∘ Sum.inl) L.inner.position z)) ∧
      ∀ z, p (Sum.map (e ∘ Sum.inr) L.outer.position z) := by
  refine ⟨fun h => ⟨fun z => h _, fun z => h _⟩, fun h z => ?_⟩
  rcases z with v | i
  · obtain ⟨v | v, rfl⟩ := e.surjective v
    exacts [h.1 (Sum.inl v), h.2 (Sum.inl v)]
  · obtain ⟨i | i, rfl⟩ := L.bijective.2 i
    exacts [h.1 (Sum.inr i), h.2 (Sum.inr i)]

/-- A function on the places of each part. -/
def joinPlaces (φ : Fin a ⊕ Fin S.length → Bool) (ψ : Fin o ⊕ Fin R.length → Bool) :
    Fin K ⊕ Fin l.length → Bool :=
  Sum.elim (fun v => (e.symm v).elim (φ ∘ Sum.inl) (ψ ∘ Sum.inl))
    fun i => ((Equiv.ofBijective _ L.bijective).symm i).elim (φ ∘ Sum.inr) (ψ ∘ Sum.inr)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- On the first part it is the first function. -/
theorem joinPlaces_inner (φ : Fin a ⊕ Fin S.length → Bool) (ψ : Fin o ⊕ Fin R.length → Bool)
    (z : Fin a ⊕ Fin S.length) :
    joinPlaces L e φ ψ (Sum.map (e ∘ Sum.inl) L.inner.position z) = φ z := by
  rcases z with v | i
  · simp [joinPlaces]
  · have h : (Equiv.ofBijective _ L.bijective).symm (L.inner.position i) = Sum.inl i :=
      (Equiv.symm_apply_eq _).2 rfl
    simp [joinPlaces, h]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- On the second part it is the second function. -/
theorem joinPlaces_outer (φ : Fin a ⊕ Fin S.length → Bool) (ψ : Fin o ⊕ Fin R.length → Bool)
    (z : Fin o ⊕ Fin R.length) :
    joinPlaces L e φ ψ (Sum.map (e ∘ Sum.inr) L.outer.position z) = ψ z := by
  rcases z with v | i
  · simp [joinPlaces]
  · have h : (Equiv.ofBijective _ L.bijective).symm (L.outer.position i) = Sum.inr i :=
      (Equiv.symm_apply_eq _).2 rfl
    simp [joinPlaces, h]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A division of each of two graphs side by side. -/
theorem isDivision_joinPlaces {φ : Fin a ⊕ Fin S.length → Bool}
    {ψ : Fin o ⊕ Fin R.length → Bool} :
    IsDivision (splitGraph L e Q₁ Q₂) (joinPlaces L e φ ψ) ↔ IsDivision Q₂ φ ∧ IsDivision Q₁ ψ := by
  rw [isDivision_splitGraph, show joinPlaces L e φ ψ ∘ Sum.map (e ∘ Sum.inl) L.inner.position =
    φ from funext (joinPlaces_inner L e φ ψ), show joinPlaces L e φ ψ ∘ Sum.map (e ∘ Sum.inr)
      L.outer.position = ψ from funext (joinPlaces_outer L e φ ψ)]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A connected graph beside another one is a component. -/
theorem outsideComponent_splitGraph (h₁ : IsConnectedPairing o _ R Q₁)
    (r : Fin o ⊕ Fin R.length) :
    outsideComponent (splitGraph L e Q₁ Q₂) (Sum.map (e ∘ Sum.inr) L.outer.position r) =
      joinPlaces L e (fun _ => true) fun _ => false := by
  classical
  refine funext ((forall_place L e).2 ⟨fun z => ?_, fun z => ?_⟩)
  · rw [joinPlaces_inner]
    exact decide_eq_true ⟨joinPlaces L e (fun _ => true) fun _ => false,
      (isDivision_joinPlaces L e).2 ⟨fun _ => rfl, fun _ => rfl⟩, joinPlaces_outer ..,
      joinPlaces_inner ..⟩
  · rw [joinPlaces_outer]
    refine decide_eq_false fun ⟨φ, hφ, hr, hz⟩ => ?_
    have h := h₁.2 _ ((isDivision_splitGraph L e).1 hφ).2 r z
    exact Bool.false_ne_true (hr.symm.trans (h.trans hz))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **A graph is its component beside the rest.** -/
theorem exists_eq_splitGraph_outsideComponent
    {Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length} (hΓ : IsGraph V G τ l Γ)
    {r : Fin o ⊕ Fin R.length}
    (h : outsideComponent Γ (Sum.map (e ∘ Sum.inr) L.outer.position r) =
      joinPlaces L e (fun _ => true) fun _ => false) :
    ∃ Q₁ Q₂, Γ = splitGraph L e Q₁ Q₂ ∧ IsConnectedPairing o _ R Q₁ := by
  classical
  have hd := isDivision_outsideComponent Γ (Sum.map (e ∘ Sum.inr) L.outer.position r)
  rw [h] at hd
  have hi : ∀ g, joinPlaces L e (fun _ => true) (fun _ => false)
      (insertionPlace (L.innerInsertion (V := V) (τ := τ) e g)) = true := fun g =>
    (congrArg _ (insertionPlace_insertion L.inner _ g)).trans (joinPlaces_inner ..)
  have ho : ∀ g, joinPlaces L e (fun _ => true) (fun _ => false)
      (insertionPlace (L.outerInsertion (V := V) (τ := τ) e g)) = false := fun g =>
    (congrArg _ (insertionPlace_insertion L.outer _ g)).trans (joinPlaces_outer ..)
  obtain ⟨Q₁, Q₂, rfl⟩ := exists_eq_splitGraph L e hΓ (fun g g' hg => by
      have := hd (L.innerInsertion e g)
      rw [hg, Sum.elim_inl, hi, ho] at this
      cases this)
    (fun g i hg => by
      have := hd (L.innerInsertion e g)
      rw [hg, Sum.elim_inr, hi] at this
      exact Bool.false_ne_true ((joinPlaces_outer L e _ _ (Sum.inr i)).symm.trans this))
    (fun g i hg => by
      have := hd (L.outerInsertion e g)
      rw [hg, Sum.elim_inr, ho] at this
      exact Bool.false_ne_true (this.symm.trans (joinPlaces_inner L e _ _ (Sum.inr i))))
  refine ⟨Q₁, Q₂, rfl, ⟨r⟩, fun ψ hψ => ?_⟩
  have key : ∀ z, ψ z = ψ r := fun z => by
    by_contra hz
    have hz' := congrFun h (Sum.map (e ∘ Sum.inr) L.outer.position z)
    rw [joinPlaces_outer] at hz'
    exact of_decide_eq_false hz' ⟨joinPlaces L e (fun _ => true) fun z => ψ z != ψ r,
      (isDivision_joinPlaces L e).2 ⟨fun _ => rfl, fun g => congrArg (· != ψ r) (hψ g)⟩,
      (joinPlaces_outer ..).trans (bne_self_eq_false _),
      (joinPlaces_outer ..).trans (bne_iff_ne.2 hz)⟩
  exact fun p q => (key p).trans (key q).symm

end Split

end Supplements
