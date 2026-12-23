import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Primitive
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.SpannedSurfaces
import Canon.Other.Proofs.Lemmas.LinkHomology.StateSaddle

/-!
# Coloured points of formal smoothings

A colouring of the marked points of a diagram colours a state when it is constant on each of its
circles, and then each surface between coloured states has a value in Lee's theory. A surface of
linked points has value zero unless linked points have one colour, and otherwise a unit. The
colourings that change at every crossing are the canonical ones: at their states all edges of the
cube have value zero.

## Main definitions

* `LinkHomology.IsColoured`, `LinkHomology.IsCanonicalColour`: the colourings;
* `LinkHomology.colourEntry`: the value of a morphism between coloured states.

## Main results

* `LinkHomology.colourEntry_comp`, `LinkHomology.colourEntry_pointSurface_eq_zero`,
  `LinkHomology.isUnit_colourEntry_pointSurface`;
* `LinkHomology.IsCanonicalColour.colourEntry_edgeEntry_left`.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory Sum
open VirtualTangleDiagram (ofLinkDiagram)

variable {D D' D'' : LinkDiagram} (hD : (ofLinkDiagram D).IsPlanar)
  (hD' : (ofLinkDiagram D').IsPlanar) (hD'' : (ofLinkDiagram D'').IsPlanar)

/-- A colour for each slot and free circle. -/
abbrev PointColouring (D : LinkDiagram) : Type :=
  MarkedPoint D.toUnorientedDiagram → Bool

/-- The colouring is constant on each circle of the state. -/
structure IsColoured (D : LinkDiagram) (B : Finset (Fin D.numCrossings))
    (k : PointColouring D) : Prop where
  /-- An edge has one colour. -/
  edge : ∀ x, k (inl (D.edge x)) = k (inl x)
  /-- A smoothed strand has one colour. -/
  smoothPartner : ∀ x, k (inl (D.smoothPartner B x)) = k (inl x)

/-- The colouring is constant on each circle of the state and changes at every crossing. -/
structure IsCanonicalColour (D : LinkDiagram) (B : Finset (Fin D.numCrossings))
    (k : PointColouring D) : Prop extends IsColoured D B k where
  /-- The two strands at a crossing differ. -/
  ne : ∀ c, k (inl (c, 0)) ≠ k (inl (c, 2))

/-- The colours of the circles of a state. -/
def circleValue (B : Finset (Fin D.numCrossings)) (k : PointColouring D)
    (C : (stateSmoothing hD B).Circle) : Bool :=
  k (Function.surjInv (closedCircleOf_surjective hD) C)

variable {hD}

theorem IsColoured.eq_of_closedCircleOf_eq {B : Finset (Fin D.numCrossings)}
    {k : PointColouring D} (h : IsColoured D B k) {p q : MarkedPoint D.toUnorientedDiagram}
    (he : closedCircleOf hD B p = closedCircleOf hD B q) : k p = k q := by
  have hinv : ∀ x y, D.toUnorientedDiagram.stateSetoid B x y → k (inl x) = k (inl y) := by
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
      rcases hxy with rfl | rfl
      exacts [(h.edge x).symm, (h.smoothPartner x).symm]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have e := (closedCircleOf_eq_iff hD p q).1 he
  rcases p with x | i <;> rcases q with y | j
  · exact hinv x y ((D.toUnorientedDiagram.circleThrough_eq_iff B).1 e)
  · exact (nomatch he)
  · exact (nomatch he)
  · exact congrArg (k ∘ inr) (inr_injective he)

theorem IsColoured.circleValue_closedCircleOf {B : Finset (Fin D.numCrossings)}
    {k : PointColouring D} (h : IsColoured D B k) (p : MarkedPoint D.toUnorientedDiagram) :
    circleValue hD B k (closedCircleOf hD B p) = k p :=
  h.eq_of_closedCircleOf_eq (Function.surjInv_eq (closedCircleOf_surjective hD) _)

/-- The colours of the points of a coloured state. -/
theorem isColoured_comp_closedCircleOf (B : Finset (Fin D.numCrossings))
    (z : (stateSmoothing hD B).Circle → Bool) : IsColoured D B (z ∘ closedCircleOf hD B) where
  edge x := congrArg z ((closedCircleOf_eq_iff hD _ _).2
    (D.toUnorientedDiagram.circleThrough_edge B x))
  smoothPartner x := congrArg z ((closedCircleOf_eq_iff hD _ _).2
    (D.toUnorientedDiagram.circleThrough_smoothPartner B x))

theorem circleValue_comp_closedCircleOf (B : Finset (Fin D.numCrossings))
    (z : (stateSmoothing hD B).Circle → Bool) :
    circleValue hD B (z ∘ closedCircleOf hD B) = z :=
  funext fun C => congrArg z (Function.surjInv_eq (closedCircleOf_surjective hD) C)

variable {hD'} {hD''} {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}
  {B'' : Finset (Fin D''.numCrossings)}

/-- The value of a morphism between two states under colourings of their points. -/
abbrev colourEntry (k : PointColouring D) (k' : PointColouring D') :
    StateHom ℤ hD hD' B B' →+ GaussianInt :=
  undottedColour (circleValue hD B k) (circleValue hD' B' k') Fin.elim0

open scoped Classical in
/-- The value of a composite is the sum over the colourings of the middle state. -/
theorem colourEntry_comp (k : PointColouring D) (k'' : PointColouring D'')
    (x : StateHom ℤ hD hD' B B') (y : StateHom ℤ hD' hD'' B' B'') :
    colourEntry k k'' (x ≫ y) =
      ∑ k' ∈ Finset.univ.filter (IsColoured D' B'), colourEntry k k' x * colourEntry k' k'' y := by
  refine (undottedColour_comp x y _ _ _).trans ?_
  refine Finset.sum_nbij' (fun z => z ∘ closedCircleOf hD' B') (circleValue hD' B') ?_
    (fun _ _ => Finset.mem_univ _) (fun z _ => circleValue_comp_closedCircleOf B' z)
    (fun k' hk' => funext fun p =>
      (Finset.mem_filter.1 hk').2.circleValue_closedCircleOf p) fun z _ => ?_
  · exact fun z _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, isColoured_comp_closedCircleOf B' z⟩
  · simp only [colourEntry, circleValue_comp_closedCircleOf]

theorem colourEntry_ofCobordism (k : PointColouring D) (k' : PointColouring D')
    (f : Cobordism (stateSmoothing hD B) (stateSmoothing hD' B')) (hf : f.IsUndotted) :
    colourEntry k k' (UndottedCob.ofCobordism (k := ℤ) f hf) =
      cobordismColour f (circleValue hD B k) (circleValue hD' B' k') Fin.elim0 :=
  undottedColour_ofCobordism f hf _ _ _

theorem colourEntry_pointSurface (k : PointColouring D) (k' : PointColouring D')
    (R : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop)
    (H : Finset (MarkedPoint D'.toUnorientedDiagram)) :
    colourEntry k k' (pointSurface ℤ hD hD' B B' R H) =
      colourValue (boundaryColour (circleValue hD B k) (circleValue hD' B' k') Fin.elim0)
        (Cobordism.spanned
          (fun C C' => ∃ p q, R p q ∧ closedCircleOf hD B p = C ∧ closedCircleOf hD' B' q = C')
          (Sum.elim (fun _ => 0) (Sum.elim
            (fun C' => (H.filter fun q => closedCircleOf hD' B' q = C').card)
              fun _ => 0))).components :=
  colourEntry_ofCobordism k k' _ _

variable {k : PointColouring D} {k' : PointColouring D'}

/-- Linked points of different colours kill a surface. -/
theorem colourEntry_pointSurface_eq_zero (hk : IsColoured D B k) (hk' : IsColoured D' B' k')
    {R : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop}
    (H : Finset (MarkedPoint D'.toUnorientedDiagram)) {p : MarkedPoint D.toUnorientedDiagram}
    {q : MarkedPoint D'.toUnorientedDiagram} (hR : R p q) (hne : k p ≠ k' q) :
    colourEntry k k' (pointSurface ℤ hD hD' B B' R H) = 0 := by
  classical
  rw [colourEntry_pointSurface]
  set L := fun C C' => ∃ p q, R p q ∧ closedCircleOf hD B p = C ∧ closedCircleOf hD' B' q = C'
  have hl := Cobordism.linkClass_eq_of_link L (C := closedCircleOf hD B p)
    (C' := closedCircleOf hD' B' q) ⟨p, q, hR, rfl, rfl⟩
  refine colourValue_eq_zero _ (Multiset.mem_map.2 ⟨_, Finset.mem_image.2
    ⟨inl (closedCircleOf hD B p), Finset.mem_univ _, rfl⟩, rfl⟩) ?_
  refine componentColourValue_eq_zero _ (a := inl (closedCircleOf hD B p))
    (b := inr (inl (closedCircleOf hD' B' q))) ?_ ?_ ?_
  · exact (Cobordism.mem_linkClass L).2 (.refl _)
  · exact (Cobordism.linkClass_eq_iff L).1 hl
  · simpa [boundaryColour, hk.circleValue_closedCircleOf, hk'.circleValue_closedCircleOf] using hne

/-- Surfaces that join equal colours have units as values. -/
theorem isUnit_colourEntry_pointSurface (hk : IsColoured D B k) (hk' : IsColoured D' B' k')
    {R : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop}
    (H : Finset (MarkedPoint D'.toUnorientedDiagram)) (hR : ∀ p q, R p q → k p = k' q) :
    IsUnit (colourEntry k k' (pointSurface ℤ hD hD' B B' R H)) := by
  classical
  rw [colourEntry_pointSurface]
  refine isUnit_colourValue _ fun P hP => ?_
  obtain ⟨K, hK, rfl⟩ := Multiset.mem_map.1 hP
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hK
  refine ⟨a, (Cobordism.mem_linkClass _).2 (.refl a), fun b hb => ?_⟩
  refine (Cobordism.label_eq_of_mem_linkClass _ ?_ hb).symm
  rintro _ _ ⟨p, q, hpq, rfl, rfl⟩
  simpa [boundaryColour, hk.circleValue_closedCircleOf, hk'.circleValue_closedCircleOf]
    using hR p q hpq

section Edges

variable {S T : Finset (Fin D.numCrossings)} {l l' : PointColouring D}

theorem colourEntry_edgeEntry (h : S ⋖ T) :
    colourEntry l l' (edgeEntry ℤ hD S T) =
      ((-1) ^ (∑ a ∈ T \ S, (S.filter fun c => c < a).card) : ℤ) •
        colourEntry l l' (pointSurface ℤ hD hD S T Eq) := by
  rw [← map_zsmul, pointSurface_eq_stateSaddle ℤ hD h]
  exact congrArg (colourEntry l l') (dif_pos h)

theorem colourEntry_edgeEntry_of_not_covBy (h : ¬S ⋖ T) :
    colourEntry l l' (edgeEntry ℤ hD S T) = 0 :=
  (congrArg (colourEntry l l') (edgeEntry_of_not_covBy h)).trans (map_zero _)

/-- An edge of the cube keeps colours. -/
theorem eq_of_colourEntry_edgeEntry_ne_zero (hl : IsColoured D S l) (hl' : IsColoured D T l')
    (h : colourEntry l l' (edgeEntry ℤ hD S T) ≠ 0) : l = l' := by
  by_cases hST : S ⋖ T
  · rw [colourEntry_edgeEntry hST] at h
    by_contra hne
    obtain ⟨p, hp⟩ := Function.ne_iff.1 hne
    exact h (by rw [colourEntry_pointSurface_eq_zero hl hl' ∅ (p := p) (q := p) rfl hp, smul_zero])
  · exact absurd (colourEntry_edgeEntry_of_not_covBy hST) h

/-- An edge between states with one colouring has a unit as value. -/
theorem isUnit_colourEntry_edgeEntry (hS : IsColoured D S l) (hT : IsColoured D T l)
    (h : S ⋖ T) : IsUnit (colourEntry l l (edgeEntry ℤ hD S T)) := by
  rw [colourEntry_edgeEntry h, zsmul_eq_mul]
  refine IsUnit.mul ?_ (isUnit_colourEntry_pointSurface hS hT ∅ fun p q e => congrArg l e)
  push_cast
  exact (isUnit_one.neg).pow _

/-- A canonical colouring colours one state only. -/
theorem IsCanonicalColour.eq_of_isColoured (h : IsCanonicalColour D S l) (hT : IsColoured D T l) :
    T = S := by
  ext c
  have h₁ := h.smoothPartner (c, 0)
  have h₂ := hT.smoothPartner (c, 0)
  have h₃ := h.smoothPartner (c, 2)
  have h₄ := hT.smoothPartner (c, 2)
  have hne := h.ne c
  by_cases hS : c ∈ S <;> by_cases hT' : c ∈ T <;>
    simp_all [UnorientedDiagram.smoothPartner]

/-- At a canonical colouring the edges into it and out of it have value zero. -/
theorem IsCanonicalColour.colourEntry_edgeEntry_left (h : IsCanonicalColour D S l)
    (hl' : IsColoured D T l') : colourEntry l l' (edgeEntry ℤ hD S T) = 0 := by
  by_contra hne
  obtain rfl := eq_of_colourEntry_edgeEntry_ne_zero h.toIsColoured hl' hne
  obtain rfl := h.eq_of_isColoured hl'
  exact hne (colourEntry_edgeEntry_of_not_covBy fun e => e.lt.ne rfl)

theorem IsCanonicalColour.colourEntry_edgeEntry_right (h : IsCanonicalColour D T l')
    (hl : IsColoured D S l) : colourEntry l l' (edgeEntry ℤ hD S T) = 0 := by
  by_contra hne
  obtain rfl := eq_of_colourEntry_edgeEntry_ne_zero hl h.toIsColoured hne
  obtain rfl := h.eq_of_isColoured hl
  exact hne (colourEntry_edgeEntry_of_not_covBy fun e => e.lt.ne rfl)

/-- The same for any colours of the circles at the other end. -/
theorem IsCanonicalColour.undottedColour_edgeEntry_left (h : IsCanonicalColour D S l)
    (w : (stateSmoothing hD T).Circle → Bool) :
    undottedColour (circleValue hD S l) w Fin.elim0 (edgeEntry ℤ hD S T) = 0 := by
  conv_lhs => rw [← circleValue_comp_closedCircleOf (hD := hD) T w]
  exact h.colourEntry_edgeEntry_left (isColoured_comp_closedCircleOf T w)

/-- The same for any colours of the circles at the first end. -/
theorem IsCanonicalColour.undottedColour_edgeEntry_right (h : IsCanonicalColour D T l')
    (w : (stateSmoothing hD S).Circle → Bool) :
    undottedColour w (circleValue hD T l') Fin.elim0 (edgeEntry ℤ hD S T) = 0 := by
  conv_lhs => rw [← circleValue_comp_closedCircleOf (hD := hD) S w]
  exact h.colourEntry_edgeEntry_right (isColoured_comp_closedCircleOf S w)

/-- A colouring that is not canonical has a crossing of one colour, at which both smoothings keep
it. -/
theorem IsColoured.exists_toggle (h : IsColoured D S l) (hl : ¬IsCanonicalColour D S l) :
    ∃ c, ∀ U V, (∀ d, d ≠ c → (d ∈ U ↔ d ∈ V)) → IsColoured D U l → IsColoured D V l := by
  obtain ⟨c, hc⟩ : ∃ c, l (inl (c, 0)) = l (inl (c, 2)) := by
    by_contra! hne
    exact hl ⟨h, hne⟩
  have hall : ∀ s, l (inl (c, s)) = l (inl (c, 0)) := by
    have h₁ := h.smoothPartner (c, 0)
    have h₂ := h.smoothPartner (c, 2)
    intro s
    by_cases hS : c ∈ S <;> fin_cases s <;> simp_all [UnorientedDiagram.smoothPartner]
  refine ⟨c, fun U V hUV hU => ⟨h.edge, ?_⟩⟩
  rintro ⟨d, s⟩
  rcases eq_or_ne d c with rfl | hd
  · exact (hall _).trans (hall s).symm
  · rw [show D.toUnorientedDiagram.smoothPartner V (d, s) =
        D.toUnorientedDiagram.smoothPartner U (d, s)
      from (D.toUnorientedDiagram.smoothPartner_of_iff (hUV d hd)).symm]
    exact hU.smoothPartner _

end Edges

end Canon.LinkHomology
