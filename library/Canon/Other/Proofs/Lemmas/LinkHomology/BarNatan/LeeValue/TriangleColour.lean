import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LeeValue.FirstMove
import Canon.Other.Proofs.Lemmas.LinkHomology.TriangleCover

/-!
# Canonical colourings at a triangle

At a triangle a canonical colouring is given by one colour for each of the three strands at its
ends, both before and after the slide, and these colours fix the smoothings at the corners.

## Main definitions

* `Triangle.strandColour`, `Triangle.strandBits`: the colours at the twelve slots, the smoothings;
* `ReidemeisterThreeData.AgreesOffTriangle`: equal colours off the sides of the triangle.

## Main results

* `ReidemeisterThreeData.colour_localSlot`, `ReidemeisterThreeData.colour_slid_localSlot`;
* `ReidemeisterThreeData.AgreesOffTriangle.eq_left`,
  `ReidemeisterThreeData.AgreesOffTriangle.eq_right`.
-/

noncomputable section

namespace Canon.LinkHomology

namespace Triangle

/-- The colours at the slots of the triangle for the colours of the three strands at their ends:
a side has the colour that the ends of its strand have not. -/
def strandColour (x y z : Bool) (l : Fin 3 × Fin 4) : Bool :=
  if l = (0, 3) ∨ l = (1, 3) then x
  else if l = (0, 1) ∨ l = (1, 1) then !x
  else if l = (1, 0) ∨ l = (2, 2) then y
  else if l = (1, 2) ∨ l = (2, 0) then !y
  else if l = (2, 3) ∨ l = (0, 2) then z
  else !z

/-- The smoothings at the corners that strands of these colours allow. -/
def strandBits (x y z : Bool) : Fin 3 → Bool := bits (x != z) (x == y) (y != z)

theorem bits_eq_of_pairing : ∀ x y z a b c,
    (∀ l, strandColour x y z (pairing (bits a b c) l) = strandColour x y z l) →
      bits a b c = strandBits x y z := by
  decide +kernel

theorem bits_eq_of_slidPairing : ∀ x y z a b c,
    (∀ l, strandColour x y z (slidPairing (bits a b c) l) = strandColour x y z l) →
      bits a b c = strandBits x y z ∘ Equiv.swap 0 1 := by
  decide +kernel

theorem strandColour_bigon : ∀ x y, x ≠ y → ∀ l,
    strandColour x y y (bigon l) = strandColour x y y l := by
  decide

theorem strandColour_isotopy : ∀ x y z, y ≠ z → ∀ l,
    strandColour x y z (isotopy l) = strandColour x y z l := by
  decide

/-- Colours that are kept along the sides and change along the strands at the corners. -/
theorem eq_strandColour {κ : Fin 3 × Fin 4 → Bool} {opp : Fin 3 × Fin 4 → Fin 3 × Fin 4}
    (hside : ∀ l, κ (side l) = κ l) (hopp : ∀ l, κ (opp l) ≠ κ l)
    (hends : opp (0, 3) = (0, 1) ∧ opp (1, 3) = (1, 1) ∧ opp (1, 0) = (1, 2) ∧
        opp (2, 2) = (2, 0) ∧ opp (2, 3) = (2, 1) ∧ opp (0, 2) = (0, 0))
    (l : Fin 3 × Fin 4) : κ l = strandColour (κ (0, 3)) (κ (1, 0)) (κ (2, 3)) l := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hends
  have n₁ := hopp (0, 3); have n₂ := hopp (1, 3); have n₃ := hopp (1, 0)
  have n₄ := hopp (2, 2); have n₅ := hopp (2, 3); have n₆ := hopp (0, 2)
  rw [h₁] at n₁; rw [h₂] at n₂; rw [h₃] at n₃; rw [h₄] at n₄; rw [h₅] at n₅; rw [h₆] at n₆
  have e₁ : κ (1, 1) = κ (0, 1) := hside (0, 1)
  have e₂ : κ (2, 0) = κ (1, 2) := hside (1, 2)
  have e₃ : κ (0, 0) = κ (2, 1) := hside (2, 1)
  rw [e₁] at n₂; rw [e₂] at n₄; rw [e₃] at n₆
  obtain ⟨m₁, m₂, m₃, m₄, m₅, m₆⟩ := And.intro (Bool.eq_not.2 n₁) <| And.intro (Bool.eq_not.2 n₂)
    <| And.intro (Bool.eq_not.2 n₃) <| And.intro (Bool.eq_not.2 n₄) <|
      And.intro (Bool.eq_not.2 n₅) (Bool.eq_not.2 n₆)
  have k₁ : κ (1, 3) = κ (0, 3) := Bool.not_inj (m₂.symm.trans m₁)
  have k₂ : κ (2, 2) = κ (1, 0) := Bool.not_inj (m₄.symm.trans m₃)
  have k₃ : κ (0, 2) = κ (2, 3) := Bool.not_inj (m₆.symm.trans m₅)
  obtain ⟨i, r⟩ := l
  fin_cases i <;> fin_cases r <;> simp [strandColour] <;> simp_all

/-- The end opposite to a slot in the slid triangle, read back along the slide. -/
def slidOpposite (l : Fin 3 × Fin 4) : Fin 3 × Fin 4 :=
  slide ((slide l).1, (slide l).2 + 2)

theorem slidOpposite_ends :
    slidOpposite (0, 3) = (0, 1) ∧ slidOpposite (1, 3) = (1, 1) ∧ slidOpposite (1, 0) = (1, 2) ∧
      slidOpposite (2, 2) = (2, 0) ∧ slidOpposite (2, 3) = (2, 1) ∧
        slidOpposite (0, 2) = (0, 0) := by
  decide

end Triangle

namespace ReidemeisterThreeData

open Sum Triangle

variable {D D' : LinkDiagram} (M : ReidemeisterThreeData D D') {B : Finset (Fin D.numCrossings)}
  {B' : Finset (Fin D'.numCrossings)} {k : PointColouring D} {k' : PointColouring D'}

theorem orient_add_two (r v : Fin 4) : M.orient (r + 2) + v = M.orient r + v + 2 := by
  unfold orient
  generalize M.s = s
  revert s r v
  decide

theorem opposite_localSlot (l : Fin 3 × Fin 4) :
    D.opposite (M.localSlot l) = M.localSlot (l.1, l.2 + 2) :=
  Prod.ext rfl (M.orient_add_two l.2 (M.base l.1)).symm

theorem opposite_slid_localSlot (l : Fin 3 × Fin 4) :
    D'.opposite (M.slideEquiv (M.localSlot l)) =
      M.slideEquiv (M.localSlot (slidOpposite l)) := by
  rw [slidOpposite, M.slideEquiv_slide, M.slideEquiv_localSlot]
  exact Prod.ext rfl (M.orient_add_two _ _).symm

/-- The colours of the strands of a canonical colouring at the ends of the triangle. -/
abbrev strands (k : PointColouring D) (l : Fin 3 × Fin 4) : Bool :=
  strandColour (k (inl (M.localSlot (0, 3)))) (k (inl (M.localSlot (1, 0))))
    (k (inl (M.localSlot (2, 3)))) l

/-- At the triangle a canonical colouring has the colours of its strands. -/
theorem colour_localSlot (hk : IsCanonicalColour D B k) (l : Fin 3 × Fin 4) :
    k (inl (M.localSlot l)) = M.strands k l := by
  refine eq_strandColour (κ := fun l => k (inl (M.localSlot l)))
    (opp := fun l => (l.1, l.2 + 2)) (fun m => ?_) (fun m => ?_) (by decide) l
  · by_cases h : Triangle.side m = m
    · rw [h]
    · exact (congrArg (k ∘ inl) (M.side_localSlot m h)).symm.trans (hk.edge _)
  · rw [← M.opposite_localSlot]
    exact hk.ne_opposite _

/-- At the slid triangle a canonical colouring has the colours of its strands. -/
theorem colour_slid_localSlot (hk' : IsCanonicalColour D' B' k') (l : Fin 3 × Fin 4) :
    k' (M.slidPoint (inl (M.localSlot l))) = M.strands (k' ∘ M.slidPoint) l := by
  refine eq_strandColour (κ := fun l => k' (M.slidPoint (inl (M.localSlot l))))
    (opp := slidOpposite) (fun m => ?_) (fun m => ?_) slidOpposite_ends l
  · by_cases h : Triangle.side m = m
    · rw [h]
    · simp only [M.slidPoint_inl, ← M.side_localSlot m h, ← M.edge_slideEquiv]
      exact hk'.edge _
  · simp only [M.slidPoint_inl, ← M.opposite_slid_localSlot]
    exact hk'.ne_opposite _

theorem cornerBits_eq_strandBits (hk : IsCanonicalColour D B k) :
    M.cornerBits B = strandBits (k (inl (M.localSlot (0, 3)))) (k (inl (M.localSlot (1, 0))))
      (k (inl (M.localSlot (2, 3)))) := by
  rw [M.cornerBits_eq]
  refine bits_eq_of_pairing _ _ _ _ _ _ fun m => ?_
  have h := hk.smoothPartner (M.localSlot m)
  rw [(M.isLocalPicture B).partner m, M.colour_localSlot hk, M.colour_localSlot hk,
    M.cornerBits_eq] at h
  exact h

theorem cornerBits'_eq_strandBits (hk' : IsCanonicalColour D' B' k') :
    M.cornerBits' B' = strandBits (k' (M.slidPoint (inl (M.localSlot (0, 3)))))
      (k' (M.slidPoint (inl (M.localSlot (1, 0)))))
      (k' (M.slidPoint (inl (M.localSlot (2, 3))))) ∘ Equiv.swap 0 1 := by
  rw [M.cornerBits'_eq]
  refine bits_eq_of_slidPairing _ _ _ _ _ _ fun m => ?_
  have h := hk'.smoothPartner (M.slideEquiv (M.localSlot m))
  have hp := (M.isLocalPicture' B').partner m
  rw [pulledPartner, Equiv.symm_apply_eq] at hp
  rw [hp, ← M.slidPoint_inl, ← M.slidPoint_inl, M.colour_slid_localSlot hk',
    M.colour_slid_localSlot hk', M.cornerBits'_eq] at h
  exact h

theorem not_isSidePoint_of_not {x : Fin D.numCrossings × Fin 4} (hx : ∀ j, M.corner j ≠ x.1) :
    ¬ M.IsSidePoint (inl x) := by
  rintro ⟨l, -, e⟩
  exact hx l.1 (congrArg Prod.fst (inl_injective e)).symm

theorem slidPoint_surjective : Function.Surjective M.slidPoint := by
  rintro (y | j)
  · obtain ⟨x, rfl⟩ := M.slideEquiv.surjective y
    exact ⟨inl x, M.slidPoint_inl x⟩
  · exact ⟨inr (Fin.cast M.numFreeCircles_eq.symm j), congrArg inr (Fin.ext rfl)⟩

/-- The colours agree at all points off the sides of the triangle. -/
def AgreesOffTriangle (k : PointColouring D) (k' : PointColouring D') : Prop :=
  ∀ p, ¬ M.IsSidePoint p → k' (M.slidPoint p) = k p

variable {M}

theorem AgreesOffTriangle.strands_eq (h : M.AgreesOffTriangle k k') :
    M.strands (k' ∘ M.slidPoint) = M.strands k := by
  have e : ∀ l, Triangle.side l = l →
      k' (M.slidPoint (inl (M.localSlot l))) = k (inl (M.localSlot l)) := fun l hl =>
    h _ fun hs => (M.isSidePoint_inl_iff l).1 hs hl
  funext l
  show strandColour _ _ _ l = strandColour _ _ _ l
  simp only [Function.comp_apply, e (0, 3) (by decide), e (1, 0) (by decide),
    e (2, 3) (by decide)]

/-- Colours agree at the sides as well, as these have the colours that the ends have not. -/
theorem AgreesOffTriangle.apply_eq (h : M.AgreesOffTriangle k k')
    (hk : IsCanonicalColour D B k) (hk' : IsCanonicalColour D' B' k')
    (p : MarkedPoint D.toUnorientedDiagram) : k' (M.slidPoint p) = k p := by
  by_cases hp : M.IsSidePoint p
  · obtain ⟨l, -, rfl⟩ := hp
    rw [M.colour_slid_localSlot hk', h.strands_eq, M.colour_localSlot hk]
  · exact h p hp

theorem AgreesOffTriangle.eq_left (h : M.AgreesOffTriangle k k') {l : PointColouring D}
    {C : Finset (Fin D.numCrossings)} (h' : M.AgreesOffTriangle l k')
    (hk : IsCanonicalColour D B k) (hl : IsCanonicalColour D C l)
    (hk' : IsCanonicalColour D' B' k') : k = l :=
  funext fun p => (h.apply_eq hk hk' p).symm.trans (h'.apply_eq hl hk' p)

theorem AgreesOffTriangle.eq_right (h : M.AgreesOffTriangle k k') {l' : PointColouring D'}
    {C' : Finset (Fin D'.numCrossings)} (h' : M.AgreesOffTriangle k l')
    (hk : IsCanonicalColour D B k) (hk' : IsCanonicalColour D' B' k')
    (hl' : IsCanonicalColour D' C' l') : k' = l' := by
  funext q
  obtain ⟨p, rfl⟩ := M.slidPoint_surjective q
  rw [h.apply_eq hk hk' p, h'.apply_eq hk hl' p]

/-- Where colours agree, the states agree outside the triangle. -/
theorem AgreesOffTriangle.agreeOutside (h : M.AgreesOffTriangle k k')
    (hk : IsCanonicalColour D B k) (hk' : IsCanonicalColour D' B' k') : M.AgreeOutside B B' :=
  fun c hc => hk.mem_iff_mem hk' fun s => by
    have := h (inl (c, s)) (M.not_isSidePoint_of_not hc)
    rwa [M.slidPoint_inl, M.slideEquiv_of_not (x := (c, s)) hc] at this

/-- Where colours agree, the slid smoothings are those of the strands of the triangle. -/
theorem AgreesOffTriangle.cornerBits'_eq (h : M.AgreesOffTriangle k k')
    (hk : IsCanonicalColour D B k) (hk' : IsCanonicalColour D' B' k') :
    M.cornerBits' B' = M.cornerBits B ∘ Equiv.swap 0 1 := by
  rw [M.cornerBits'_eq_strandBits hk', M.cornerBits_eq_strandBits hk, h.apply_eq hk hk',
    h.apply_eq hk hk', h.apply_eq hk hk']

/-- The points that the slide puts in the place of a point have its colour. -/
theorem AgreesOffTriangle.apply_localPoint (h : M.AgreesOffTriangle k k')
    (hk : IsCanonicalColour D B k) (hk' : IsCanonicalColour D' B' k')
    {ψ : Fin 3 × Fin 4 → Fin 3 × Fin 4} (hcol : ∀ l, M.strands k (ψ l) = M.strands k l)
    (p : MarkedPoint D.toUnorientedDiagram) :
    k' (M.slidPoint (M.localPoint ψ p)) = k p := by
  rw [h.apply_eq hk hk']
  rcases p with x | i
  swap
  · rfl
  simp only [localPoint, Sum.map_inl]
  by_cases hx : ∃ l, M.localSlot l = x
  · obtain ⟨l, rfl⟩ := hx
    rw [extendLocal_apply M.localSlot_injective, M.colour_localSlot hk, M.colour_localSlot hk,
      hcol]
  · rw [extendLocal_of_not _ fun l hl => hx ⟨l, hl⟩]

end ReidemeisterThreeData

end Canon.LinkHomology
