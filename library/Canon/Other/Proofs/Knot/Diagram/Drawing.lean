import Canon.Other.Proofs.Knot.Diagram.Projection

/-!
# Drawings of codes on links

The data behind the statement that a code is the projection of a link: where each crossing lies
on the link and which component each free circle is. Once a drawing is chosen, every crossing is a
point of the plane and every slot and free circle names an edge of the picture.
-/

noncomputable section

namespace Canon

namespace LinkDiagram

variable (D : LinkDiagram) (L : Link)

/-- A placing of the two strands through each crossing on a link in general position of which the
diagram is the projection.

-/
structure Visits where
  generic : L.IsGeneric
  /-- The component and parameter of a strand; `true` is the upper one. -/
  strand : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ
  injective : Function.Injective strand
  mem_range : ∀ p, p ∈ Set.range strand ↔ p.2 ∈ Set.Ico (0 : ℝ) 1 ∧ L.IsDoublePoint p
  meets : ∀ c, L.shadow (strand (c, true)).1 (strand (c, true)).2 =
    L.shadow (strand (c, false)).1 (strand (c, false)).2
  higher : ∀ c, L.curve (strand (c, false)).1 (strand (c, false)).2 2 <
    L.curve (strand (c, true)).1 (strand (c, true)).2 2
  positive : ∀ c, (D.isPositive c = true ↔
    0 < Link.planeCross (deriv (L.shadow (strand (c, true)).1) (strand (c, true)).2)
      (deriv (L.shadow (strand (c, false)).1) (strand (c, false)).2))
  next : ∀ c b, ∃ c' b', D.edge (c, D.outSlot c b) = (c', D.inSlot c' b') ∧
    (strand (c', b')).1 = (strand (c, b)).1 ∧
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ (∃ k : ℤ, (strand (c, b)).2 + δ = (strand (c', b')).2 + k) ∧
      ∀ u ∈ Set.Ioo (strand (c, b)).2 ((strand (c, b)).2 + δ),
        ¬ L.IsDoublePoint ((strand (c, b)).1, u)
  free : D.numFreeCircles = Nat.card {i : Fin L.numComponents // ∀ x, (strand x).1 ≠ i}

/-- A drawing of the code on the link: a placing of the two strands through each crossing,
together with the component that each free circle is.

-/
structure Drawing extends D.Visits L where
  /-- The component of each free circle, those being the components that meet no crossing. -/
  freeCircle : Fin D.numFreeCircles ≃ {i : Fin L.numComponents // ∀ x, (strand x).1 ≠ i}

variable {D L}

/-- The strands through the crossings of a projection of a link can be placed on it. -/
lemma IsProjectionOf.nonempty_visits (h : D.IsProjectionOf L) : Nonempty (D.Visits L) :=
  let ⟨hg, s, hinj, hrange, hc, hedge, hfree⟩ := h
  ⟨⟨hg, s, hinj, hrange, fun c => (hc c).1, fun c => (hc c).2.1, fun c => (hc c).2.2, hedge,
    hfree⟩⟩

/-- A code that is the projection of a link has a drawing on it. -/
lemma IsProjectionOf.nonempty_drawing (h : D.IsProjectionOf L) : Nonempty (D.Drawing L) :=
  let ⟨V⟩ := h.nonempty_visits
  ⟨⟨V, ((Finite.equivFin _).trans (finCongr V.free.symm)).symm⟩⟩

/-- A code whose strands are placed on a link is its projection. -/
lemma Visits.isProjectionOf (V : D.Visits L) : D.IsProjectionOf L :=
  ⟨V.generic, V.strand, V.injective, V.mem_range,
    fun c => ⟨V.meets c, V.higher c, V.positive c⟩, V.next, V.free⟩

namespace Drawing

variable (V : D.Drawing L)

/-- The point of the plane at which a crossing is drawn. -/
def crossingPoint (c : Fin D.numCrossings) : ℝ × ℝ :=
  L.shadow (V.strand (c, true)).1 (V.strand (c, true)).2

/-- The parameter `p` lies on the edge that a slot begins, or on the free circle, of the marked
point `r`. For a slot the edge is followed from its crossing, forwards if the slot is outgoing and
backwards if not, until the next visit of a crossing.

-/
def LiesOn : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles →
    Fin L.numComponents × ℝ → Prop
  | .inl x, p =>
      let b : Bool := x.2 = 1 ∨ x.2 = 3
      let dir : ℝ := if x.2 = D.outSlot x.1 b then 1 else -1
      p.1 = (V.strand (x.1, b)).1 ∧
        ∃ δ : ℝ, 0 < δ ∧ (∃ k : ℤ, p.2 = (V.strand (x.1, b)).2 + dir * δ + k) ∧
          ∀ ε ∈ Set.Ioc 0 δ, ¬ L.IsDoublePoint (p.1, (V.strand (x.1, b)).2 + dir * ε)
  | .inr k, p => p.1 = (V.freeCircle k).1

/-- The whole edge at a slot is drawn inside the set `U` of the plane. -/
def EdgeInside (x : Fin D.numCrossings × Fin 4) (U : Set (ℝ × ℝ)) : Prop :=
  ∀ p, V.LiesOn (.inl x) p → L.shadow p.1 p.2 ∈ U

/-- Two drawings on one link are matched by the bijections `σ` of crossings and `τ` of free
circles when these carry each strand and each free circle to one at the same place.
-/
def IsMatched {D' : LinkDiagram} (V' : D'.Drawing L)
    (σ : Fin D.numCrossings ≃ Fin D'.numCrossings)
    (τ : Fin D.numFreeCircles ≃ Fin D'.numFreeCircles) : Prop :=
  (∀ c b, V'.strand (σ c, b) = V.strand (c, b)) ∧
    ∀ k, ((V'.freeCircle (τ k)).1 : Fin L.numComponents) = (V.freeCircle k).1

end Drawing

end LinkDiagram

end Canon
