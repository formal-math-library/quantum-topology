import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.DisorientedLayerSurfaces
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.JoinedColours
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.StackValues

/-!
# A saddle and the saddle back

From an oriented state a saddle to a state that is disoriented at one crossing, followed by the
saddle back, closes a seam there and has true degree `-4`. So its value at colours that change at
the crossing is the sign of that seam times `-i`, and zero at all others.

## Main definitions

* `ClarkMorrisonWalker.markSign`;
* `ClarkMorrisonWalker.pointColour`: the colour of the points given by those of the circles.

## Main results

* `ClarkMorrisonWalker.hasWeight_saddle_stack_saddle`,
  `ClarkMorrisonWalker.seamedColour_saddle_stack_saddle`;
* `ClarkMorrisonWalker.homColour_doubleSaddle`,
  `ClarkMorrisonWalker.homColour_doubleSaddle_eq_zero`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open CategoryTheory LinkHomology Function Sum DisorientedSurface

variable {D : LinkDiagram} {k : PointColouring D} {O E : Finset (Fin D.numCrossings)}
  {c : Fin D.numCrossings}

/-- The sign of the seam closed at a disoriented crossing. -/
def markSign (k : PointColouring D) {B : Finset (Fin D.numCrossings)} {c : Fin D.numCrossings}
    (hc : IsDisorientedAt D B c) : ℂ :=
  fringeSign (k (inl (markSlot D B (⟨c, hc⟩, true) true)))

/-- **A saddle and the saddle back** close one seam and have true degree `-4`. -/
theorem hasWeight_saddle_stack_saddle
    (hk : IsColoured D (Finset.univ.filter fun c => D.isPositive c = false) k)
    (hne : k (inl (c, 0)) ≠ k (inl (c, 2))) (hO : ∀ x, ¬IsDisorientedAt D O x)
    (hE : ∀ x, IsDisorientedAt D E x ↔ x = c) :
    ((stateSurface (isSeamPairing_crossingMate (Equiv.refl _) O E) (samePoint D)).stack
      (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) E O) (samePoint D))).HasWeight
        (stateColour k O) (stateColour k O) (markSign k ((hE c).2 rfl)) (-4) := by
  have : IsEmpty (StateMark D O) := ⟨fun m => hO _ m.1.2⟩
  have hd : ∀ x, (IsDisorientedAt D O x ↔ IsDisorientedAt D E x) ↔ x ≠ c := fun x => by
    simp [hO x, hE]
  have hne' : ∀ x, IsDisorientedAt D O x ∨ IsDisorientedAt D E x →
      k (inl (x, 0)) ≠ k (inl (x, 2)) := fun x hx => by
    obtain rfl := (hE x).1 (hx.resolve_left (hO x))
    exact hne
  have h₁ := hasWeight_saddle_of_ne hk hne' hd
  have h₂ := hasWeight_saddle_of_ne hk (fun x hx => hne' x hx.symm)
    (fun x => iff_comm.trans (hd x))
  have h := h₁.stack_crossings isCapped_crossingMate h₂
    (spansFromBelow_saddle.stack spansFromBelow_saddle).spans
  rw [Finset.prod_eq_single_of_mem (⟨c, (hE c).2 rfl⟩, true)
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, hO _⟩) ?_, one_mul, one_mul,
    stateColour_eq hk (liesOn_markSlot _)] at h
  · exact h
  · rintro ⟨⟨x, hx⟩, b⟩ hr hne₀
    obtain rfl := (hE x).1 hx
    obtain ⟨-, rfl, -⟩ := Finset.mem_filter.1 hr
    exact absurd rfl hne₀

/-- Its value at the colours. -/
theorem seamedColour_saddle_stack_saddle [IsEmpty (StateMark D O)]
    (hk : IsColoured D (Finset.univ.filter fun c => D.isPositive c = false) k)
    (hne : k (inl (c, 0)) ≠ k (inl (c, 2))) (hO : ∀ x, ¬IsDisorientedAt D O x)
    (hE : ∀ x, IsDisorientedAt D E x ↔ x = c) :
    haveI : IsEmpty (disorientedSmoothing D O).Mark := ‹IsEmpty (StateMark D O)›
    ((stateSurface (isSeamPairing_crossingMate (Equiv.refl _) O E) (samePoint D)).stack
      (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) E O) (samePoint D))).seamedColour
        (fun s => stateColour k O (inl s)) (fun s => stateColour k O (inl s)) =
      markSign k ((hE c).2 rfl) * -Complex.I := by
  have : IsEmpty (disorientedSmoothing D O).Mark := ‹IsEmpty (StateMark D O)›
  obtain ⟨n, hn, hv⟩ := (hasWeight_saddle_stack_saddle hk hne hO hE).seamedColour_eq
    ((isUndotted_ofLinks _ _).stack (isUndotted_ofLinks _ _))
    (spansFromBelow_saddle.stack spansFromBelow_saddle).spans
  obtain rfl : n = -1 := by omega
  exact hv.trans (by rw [zpow_neg_one, Complex.inv_I])

section point

variable {B : Finset (Fin D.numCrossings)} [IsEmpty (StateMark D B)]

/-- The colour of a point: that of its circle, in a state without marks. -/
def pointColour (y : (disorientedSmoothing D B).Circle → Bool) : PointColouring D := fun P =>
  Sum.elim y (fun m => isEmptyElim m.1) (exists_liesOn B P).choose

/-- A point on a circle has its colour. -/
theorem pointColour_eq (y : (disorientedSmoothing D B).Circle → Bool)
    {P : MarkedPoint D.toUnorientedDiagram} {s : (disorientedSmoothing D B).Circle}
    (h : LiesOn D B P (inl s)) : pointColour y P = y s := by
  rcases eq_or_interval_of_cutSetoid (Setoid.refl' _ P) (exists_liesOn B P).choose_spec h with
    e | ⟨m, -, -⟩
  · exact congrArg (Sum.elim y fun m => isEmptyElim m.1) e
  · exact isEmptyElim m.1

/-- Points on one strand have one colour. -/
theorem pointColour_eq_of_cutSetoid (y : (disorientedSmoothing D B).Circle → Bool)
    {P Q : MarkedPoint D.toUnorientedDiagram} (h : cutSetoid D (IsDisorientedAt D B) P Q) :
    pointColour y P = pointColour y Q := by
  rcases eq_or_interval_of_cutSetoid h (exists_liesOn B P).choose_spec
    (exists_liesOn B Q).choose_spec with e | ⟨m, -, -⟩
  · exact congrArg (Sum.elim y fun m => isEmptyElim m.1) e
  · exact isEmptyElim m.1

/-- So they colour the oriented resolution. -/
theorem isColoured_pointColour (hB : IsOrientedState D B)
    (y : (disorientedSmoothing D B).Circle → Bool) :
    IsColoured D (Finset.univ.filter fun c => D.isPositive c = false) (pointColour y) where
  edge x := (pointColour_eq_of_cutSetoid y (cutSetoid_edge x)).symm
  smoothPartner x := (pointColour_eq_of_cutSetoid y (cutSetoid_orientedPartner (hB x.1))).symm

/-- The circles keep their colours. -/
theorem stateColour_pointColour (y : (disorientedSmoothing D B).Circle → Bool)
    (s : (disorientedSmoothing D B).Circle) : stateColour (pointColour y) B (inl s) = y s :=
  pointColour_eq y (exists_point (inl s : _ ⊕ StateMark D B × Bool)).choose_spec

end point

/-- A seam has a sign. -/
theorem markSign_ne_zero {B : Finset (Fin D.numCrossings)} (hc : IsDisorientedAt D B c) :
    markSign k hc ≠ 0 := by
  unfold markSign fringeSign
  split <;> norm_num

variable (hO : ∀ x, ¬IsDisorientedAt D O x) (hE : ∀ x, IsDisorientedAt D E x ↔ x = c)

include hO hE

/-- A colouring of a saddle from an oriented state changes at the crossing. -/
theorem not_isColouredBy_saddle [IsEmpty (StateMark D O)]
    {y : (disorientedSmoothing D O).Circle → Bool}
    (heq : pointColour y (inl (c, 0)) = pointColour y (inl (c, 2)))
    (cT : (disorientedSmoothing D E).Circle ⊕ StateMark D E × Bool → Bool) :
    ¬(stateSurface (isSeamPairing_crossingMate (Equiv.refl _) O E) (samePoint D)).IsColouredBy
      (Sum.elim y fun m => isEmptyElim (α := StateMark D O) m.1) cT := by
  set m : StateMark D E := (⟨c, (hE c).2 rfl⟩, true)
  refine not_isColouredBy_of_joined_upper m (P := fun b => inl (markSlot D E m b))
    (fun b => ⟨_, rfl, rfl⟩) (fun b => (exists_liesOn O _).choose_spec) ?_
  show pointColour y _ = pointColour y _
  have hk := isColoured_pointColour hO y
  have h₀ := hk.smoothPartner (c, 0)
  have h₂ := hk.smoothPartner (c, 2)
  cases hp : D.isPositive c <;>
    simp_all [m, markSlot, UnorientedDiagram.smoothPartner]

/-- **A saddle and back at colours that change there** is worth the sign of the seam times `-i`
at equal colours, and zero at others. -/
theorem homColour_doubleSaddle [IsEmpty (disorientedSmoothing D O).Mark]
    (hk : IsColoured D (Finset.univ.filter fun c => D.isPositive c = false) k)
    (hne : k (inl (c, 0)) ≠ k (inl (c, 2))) (z : (disorientedSmoothing D O).Circle → Bool) :
    homColour (X := ⟨disorientedSmoothing D O, stateShift D O⟩)
      (Y := ⟨disorientedSmoothing D O, stateShift D O⟩) (fun s => stateColour k O (inl s)) z
      (stateHom GaussianInt gaussianUnitI (isSeamPairing_crossingMate (Equiv.refl _) O E)
          (samePoint D) ≫
        stateHom GaussianInt gaussianUnitI (isSeamPairing_crossingMate (Equiv.refl _) E O)
          (samePoint D)) =
      if z = (fun s => stateColour k O (inl s)) then markSign k ((hE c).2 rfl) * -Complex.I
      else 0 := by
  have : IsEmpty (StateMark D O) := ‹IsEmpty (disorientedSmoothing D O).Mark›
  set f := stateSurface (isSeamPairing_crossingMate (Equiv.refl _) O E) (samePoint D)
  set g := stateSurface (isSeamPairing_crossingMate (Equiv.refl _) E O) (samePoint D)
  have huf : f.IsUndotted := isUndotted_ofLinks _ _
  have hug : g.IsUndotted := isUndotted_ofLinks _ _
  rw [show stateHom GaussianInt gaussianUnitI (isSeamPairing_crossingMate (Equiv.refl _) O E)
      (samePoint D) ≫ stateHom GaussianInt gaussianUnitI
        (isSeamPairing_crossingMate (Equiv.refl _) E O) (samePoint D) =
    UndottedDisorientedCob.ofSurface (f.stack g) (huf.stack hug) from
      ofSurface_comp_ofSurface huf hug, homColour_ofSurface]
  split_ifs with h
  · subst h
    exact seamedColour_saddle_stack_saddle hk hne hO hE
  · have hd : ∀ x, (IsDisorientedAt D O x ↔ IsDisorientedAt D E x) ↔ x ≠ c := fun x => by
      simp [hO x, hE]
    have hne' : ∀ x, IsDisorientedAt D O x ∨ IsDisorientedAt D E x →
        k (inl (x, 0)) ≠ k (inl (x, 2)) := fun x hx => by
      obtain rfl := (hE x).1 (hx.resolve_left (hO x))
      exact hne
    exact seamedColour_stack_eq_zero_of_ne (hasWeight_saddle_of_ne hk hne' hd).isColouredBy
      (hasWeight_saddle_of_ne hk (fun x hx => hne' x hx.symm)
        fun x => iff_comm.trans (hd x)).isColouredBy
      spansFromBelow_saddle spansFromBelow_saddle h

/-- At colours that do not change there they are worth zero. -/
theorem homColour_doubleSaddle_eq_zero [IsEmpty (disorientedSmoothing D O).Mark]
    {y : (disorientedSmoothing D O).Circle → Bool}
    (heq : haveI : IsEmpty (StateMark D O) := ‹IsEmpty (disorientedSmoothing D O).Mark›
      pointColour y (inl (c, 0)) = pointColour y (inl (c, 2)))
    (z : (disorientedSmoothing D O).Circle → Bool) :
    homColour (X := ⟨disorientedSmoothing D O, stateShift D O⟩)
      (Y := ⟨disorientedSmoothing D O, stateShift D O⟩) y z
      (stateHom GaussianInt gaussianUnitI (isSeamPairing_crossingMate (Equiv.refl _) O E)
          (samePoint D) ≫
        stateHom GaussianInt gaussianUnitI (isSeamPairing_crossingMate (Equiv.refl _) E O)
          (samePoint D)) = 0 :=
  haveI : IsEmpty (StateMark D O) := ‹IsEmpty (disorientedSmoothing D O).Mark›
  homColour_ofSurface_comp_eq_zero (X := ⟨disorientedSmoothing D O, stateShift D O⟩)
    (Y := ⟨disorientedSmoothing D E, stateShift D E⟩)
    (Z := ⟨disorientedSmoothing D O, stateShift D O⟩)
    (f := stateSurface (isSeamPairing_crossingMate (Equiv.refl _) O E) (samePoint D))
    (isUndotted_ofLinks _ _) (not_isColouredBy_saddle hO hE heq) z _

end Canon.ClarkMorrisonWalker

end
