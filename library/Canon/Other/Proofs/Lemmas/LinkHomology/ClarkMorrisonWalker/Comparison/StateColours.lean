import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LeeValue.Colour
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.PointTransfer

/-!
# Coloured surfaces between disoriented smoothings

Colours of the circles and of the sides of marks at both ends colour a surface if they extend to
its regions so that the two sides of each seam differ. A colouring of a diagram that is canonical
at the oriented resolution colours every disoriented smoothing, changing at each mark, and a
surface on common points is coloured as soon as each of its classes has one colour.

## Main results

* `ClarkMorrisonWalker.stateColour_eq`;
* `ClarkMorrisonWalker.IsPointSurface.isColouredBy`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open BarNatan LinkHomology Function Sum

variable {S T : DisorientedSmoothing}

namespace DisorientedSurface

/-- The colour of an atom, from those of the ends and of the fringed sides of the seams. -/
def atomColour {Z : Type} (cS : S.Circle ⊕ S.Mark × Bool → Bool)
    (cT : T.Circle ⊕ T.Mark × Bool → Bool) (c : Z → Bool) : SurfaceAtom S T Z → Bool :=
  Sum.elim (cS ∘ inl) (Sum.elim (cT ∘ inl) fun x => bif x.2 then c x.1 else !c x.1)

/-- Colours of the ends extend to the regions, with the two sides of each seam different. -/
def IsColouredBy (f : DisorientedSurface S T) (cS : S.Circle ⊕ S.Mark × Bool → Bool)
    (cT : T.Circle ⊕ T.Mark × Bool → Bool) : Prop :=
  ∃ c : f.Seam → Bool,
    (∀ R ∈ f.regions, ∀ a ∈ R.boundary, ∀ b ∈ R.boundary,
      atomColour cS cT c a = atomColour cS cT c b) ∧
    (∀ m b, atomColour cS cT c (inr (inr (f.seamOf (inl m), b))) = cS (inr (m, b))) ∧
    ∀ m b, atomColour cS cT c (inr (inr (f.seamOf (inr m), b))) = cT (inr (m, b))

end DisorientedSurface

variable {D D' : LinkDiagram} {B : Finset (Fin D.numCrossings)} {k : PointColouring D}

/-- The colour of a circle or of the side of a mark: that of a point on it. -/
def stateColour (k : PointColouring D) (B : Finset (Fin D.numCrossings))
    (a : (disorientedSmoothing D B).Circle ⊕ StateMark D B × Bool) : Bool :=
  k (exists_point a).choose

/-- A colouring of the oriented resolution is constant on strands, whatever is cut. -/
theorem colour_eq_of_cutSetoid
    (hk : IsColoured D (Finset.univ.filter fun c => D.isPositive c = false) k)
    {P : Fin D.numCrossings → Prop} {p p' : MarkedPoint D.toUnorientedDiagram}
    (h : cutSetoid D P p p') : k p = k p' :=
  Setoid.ker_def.1 ((cutSetoid_le_iff (s := Setoid.ker k)).2
    ⟨fun x => (hk.edge x).symm, fun x _ => (hk.smoothPartner x).symm⟩ h)

/-- A cell has the colour of each of its points. -/
theorem stateColour_eq (hk : IsColoured D (Finset.univ.filter fun c => D.isPositive c = false) k)
    {p : MarkedPoint D.toUnorientedDiagram}
    {a : (disorientedSmoothing D B).Circle ⊕ StateMark D B × Bool} (h : LiesOn D B p a) :
    stateColour k B a = k p := by
  have h' := (exists_point a).choose_spec
  unfold stateColour
  generalize (exists_point a).choose = p' at h'
  rcases a with (⟨S, hS⟩ | i) | y
  · obtain ⟨x, hx, rfl⟩ := h
    obtain ⟨x', hx', rfl⟩ := h'
    exact colour_eq_of_cutSetoid hk (cutSetoid_of_strandStep (strandStep_of_mem_closure
      ((Finset.ext_iff.1 (eq_closure_of_mem_unmarkedCircle hS hx').1 x).1 hx)))
  · exact congrArg k (h'.trans h.symm)
  · exact colour_eq_of_cutSetoid hk
      (Setoid.trans' _ (Setoid.symm' _ (cutSetoid_markSlot_of_liesOn h'))
        (cutSetoid_markSlot_of_liesOn h))

/-- The two sides of a mark differ if the colours change at its crossing. -/
theorem stateColour_mark_not_of_ne
    (hk : IsColoured D (Finset.univ.filter fun c => D.isPositive c = false) k)
    {m : StateMark D B} (hne : k (inl (m.1.1, 0)) ≠ k (inl (m.1.1, 2))) (b : Bool) :
    stateColour k B (inr (m, !b)) = !stateColour k B (inr (m, b)) := by
  rw [stateColour_eq hk (liesOn_markSlot _), stateColour_eq hk (liesOn_markSlot _)]
  obtain ⟨⟨c, hc⟩, t⟩ := m
  have h₀ := hk.smoothPartner (c, 0)
  have h₂ := hk.smoothPartner (c, 2)
  have hne' := hne.symm
  cases hp : D.isPositive c <;> cases t <;> cases b <;>
    simp_all [markSlot, UnorientedDiagram.smoothPartner, Bool.eq_not]

/-- At canonical colours the two sides of a mark differ. -/
theorem stateColour_mark_not
    (hk : IsCanonicalColour D (Finset.univ.filter fun c => D.isPositive c = false) k)
    (m : StateMark D B) (b : Bool) :
    stateColour k B (inr (m, !b)) = !stateColour k B (inr (m, b)) :=
  stateColour_mark_not_of_ne hk.toIsColoured (hk.ne _) b

namespace IsPointSurface

variable {B' : Finset (Fin D'.numCrossings)} {k' : PointColouring D'} {E : Type} [Fintype E]
  {Y : DisorientedSurface (disorientedSmoothing D B) (disorientedSmoothing D' B')}
  {p : E → Option (MarkedPoint D.toUnorientedDiagram)}
  {q : E → Option (MarkedPoint D'.toUnorientedDiagram)} {j : Setoid E} {w : E → ℤ}

/-- A surface on common points is coloured by colours of cells that change at marks and come from
colours of classes of points. -/
theorem isColouredBy_of_cells (h : IsPointSurface Y p q j w)
    {cS : (disorientedSmoothing D B).Circle ⊕ StateMark D B × Bool → Bool}
    {cT : (disorientedSmoothing D' B').Circle ⊕ StateMark D' B' × Bool → Bool}
    (hS : ∀ m b, cS (inr (m, !b)) = !cS (inr (m, b)))
    (hT : ∀ m b, cT (inr (m, !b)) = !cT (inr (m, b))) (γ : E → Bool) (hj : j ≤ Setoid.ker γ)
    (hp : ∀ e P c, p e = some P → LiesOn D B P c → cS c = γ e)
    (hq : ∀ e Q c, q e = some Q → LiesOn D' B' Q c → cT c = γ e) :
    Y.IsColouredBy cS cT := by
  obtain ⟨L, hL, hreg⟩ := h.exists_label
  let γ' : Quotient j → Bool := Quotient.lift γ fun _ _ e => hj e
  have key : ∀ e z c, IsEndAt p q e z → EndLiesOn B B' z c →
      γ' (L (endAtom B B' Y.seamOf c)) = Sum.elim cS cT c := by
    intro e z c hz hc
    rw [hL e _ ⟨z, c, hz, hc, rfl⟩]
    rcases z with P | Q <;> rcases c with c | c <;> simp only [EndLiesOn] at hc
    · exact (hp e P _ hz hc).symm
    · exact (hq e Q _ hz hc).symm
  have hcell : ∀ c, γ' (L (endAtom B B' Y.seamOf c)) =
      Sum.elim cS cT c := by
    rintro (c | c) <;> obtain ⟨P, hP⟩ := exists_point c
    · obtain ⟨e, he⟩ := h.exists_lower P
      exact key e (inl P) (inl c) he hP
    · obtain ⟨e, he⟩ := h.exists_upper P
      exact key e (inr P) (inr c) he hP
  have hside : ∀ z b, γ' (L (inr (inr (z, b)))) =
      bif b then γ' (L (inr (inr (z, true)))) else !γ' (L (inr (inr (z, true)))) := by
    intro z b
    cases b
    · obtain ⟨m | m, rfl⟩ := h.seamOf_surjective z
      · exact ((hcell (inl (inr (m, false)))).trans (hS m true)).trans
          (congrArg (!·) (hcell (inl (inr (m, true)))).symm)
      · exact ((hcell (inr (inr (m, false)))).trans (hT m true)).trans
          (congrArg (!·) (hcell (inr (inr (m, true)))).symm)
    · rfl
  have hatom : ∀ a, DisorientedSurface.atomColour cS cT
      (fun z => γ' (L (inr (inr (z, true))))) a = γ' (L a) := by
    rintro (c | c | ⟨z, b⟩)
    · exact (hcell (inl (inl c))).symm
    · exact (hcell (inr (inl c))).symm
    · exact (hside z b).symm
  refine ⟨_, fun R hR a ha b hb => ?_, fun m b => (hatom _).trans (hcell (inl (inr (m, b)))),
    fun m b => (hatom _).trans (hcell (inr (inr (m, b))))⟩
  obtain ⟨a₀, rfl⟩ := mem_labelComponents.1 (hreg ▸ hR)
  rw [hatom, hatom, (Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 hb).2]

/-- A surface on common points is coloured by colourings of which each class has one colour. -/
theorem isColouredBy (h : IsPointSurface Y p q j w)
    (hk : IsCanonicalColour D (Finset.univ.filter fun c => D.isPositive c = false) k)
    (hk' : IsCanonicalColour D' (Finset.univ.filter fun c => D'.isPositive c = false) k')
    (γ : E → Bool) (hj : j ≤ Setoid.ker γ) (hp : ∀ e P, p e = some P → k P = γ e)
    (hq : ∀ e Q, q e = some Q → k' Q = γ e) :
    Y.IsColouredBy (stateColour k B) (stateColour k' B') :=
  h.isColouredBy_of_cells (stateColour_mark_not hk) (stateColour_mark_not hk') γ hj
    (fun e P _ he hc => (stateColour_eq hk.toIsColoured hc).trans (hp e P he))
    fun e Q _ he hc => (stateColour_eq hk'.toIsColoured hc).trans (hq e Q he)

end IsPointSurface

end Canon.ClarkMorrisonWalker

end
