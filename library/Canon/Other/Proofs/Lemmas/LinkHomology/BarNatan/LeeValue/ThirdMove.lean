import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LeeValue.TriangleRows

/-!
# Values of a third Reidemeister move at canonical colourings

A map of a third move has value zero unless the colours agree off the sides of the triangle, and
then a unit. At a state of the common retract this is read off the two links. Where the three
strands have one colour the state cuts off the small circle, and the rows next to it give the
value, as the values of a chain map form a cocycle on the states of the filled colouring.

## Main results

* `ReidemeisterThreeData.colour_eq_of_chainEntry`,
  `ReidemeisterThreeData.isUnit_colourEntry_chainEntry`.
-/

noncomputable section

namespace Canon.LinkHomology.ReidemeisterThreeData

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory Sum
open VirtualTangleDiagram (ofLinkDiagram)

variable {D D' : LinkDiagram} (M : ReidemeisterThreeData D D') {hD : (ofLinkDiagram D).IsPlanar}
  {hD' : (ofLinkDiagram D').IsPlanar}

theorem slidPoint_injective : Function.Injective M.slidPoint := by
  rintro (x | i) (y | j) h
  · rw [M.slidPoint_inl, M.slidPoint_inl] at h
    exact congrArg inl (M.slideEquiv.injective (inl_injective h))
  · simp [slidPoint] at h
  · simp [slidPoint] at h
  · exact congrArg inr (Fin.cast_injective _ (inr_injective h))

theorem not_isSlidSidePoint {p : MarkedPoint D.toUnorientedDiagram} (hp : ¬ M.IsSidePoint p) :
    ¬ M.IsSlidSidePoint (M.slidPoint p) :=
  fun ⟨l, hl, e⟩ => hp ⟨l, hl, M.slidPoint_injective e⟩

theorem eq_of_mem_samePlace {X Y : Finset (Fin D'.numCrossings)}
    (h : ∀ c, M.samePlace c ∈ X ↔ M.samePlace c ∈ Y) : X = Y :=
  Finset.ext fun y => h (Fin.cast M.numCrossings_eq.symm y)

theorem mem_corners {B : Finset (Fin D.numCrossings)} {k : PointColouring D}
    (hk : IsCanonicalColour D B k) :
    (M.crossingA ∈ B ↔ k (inl (M.localSlot (0, 3))) ≠ k (inl (M.localSlot (2, 3)))) ∧
      (M.crossingB ∈ B ↔ k (inl (M.localSlot (0, 3))) = k (inl (M.localSlot (1, 0)))) ∧
      (M.crossingC ∈ B ↔ k (inl (M.localSlot (1, 0))) ≠ k (inl (M.localSlot (2, 3)))) := by
  have h := M.cornerBits_eq_strandBits hk
  rw [M.cornerBits_eq] at h
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
  simp [Triangle.bits, Triangle.strandBits, Matrix.cons_val_one, Matrix.cons_val_two] at h0 h1 h2
  refine ⟨?_, ?_, ?_⟩
  · generalize k (inl (M.localSlot (0, 3))) = x at *
    generalize k (inl (M.localSlot (2, 3))) = z at *
    cases x <;> cases z <;> simp_all
  · generalize k (inl (M.localSlot (0, 3))) = x at *
    generalize k (inl (M.localSlot (1, 0))) = y at *
    cases x <;> cases y <;> simp_all
  · generalize k (inl (M.localSlot (1, 0))) = y at *
    generalize k (inl (M.localSlot (2, 3))) = z at *
    cases y <;> cases z <;> simp_all

/-- Where colours agree, the smoothings at the slid corners. -/
theorem mem_slid_corners {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}
    {k : PointColouring D} {k' : PointColouring D'} (h : M.AgreesOffTriangle k k')
    (hk : IsCanonicalColour D B k) (hk' : IsCanonicalColour D' B' k') :
    (M.samePlace M.crossingA ∈ B' ↔ M.crossingB ∈ B) ∧
      (M.samePlace M.crossingB ∈ B' ↔ M.crossingA ∈ B) ∧
      (M.samePlace M.crossingC ∈ B' ↔ M.crossingC ∈ B) := by
  have e := h.cornerBits'_eq hk hk'
  rw [M.cornerBits'_eq, M.cornerBits_eq] at e
  have h0 := congrFun e 0; have h1 := congrFun e 1; have h2 := congrFun e 2
  simp [Triangle.bits, Equiv.swap_apply_of_ne_of_ne, Matrix.cons_val_one,
    Matrix.cons_val_two] at h0 h1 h2
  exact ⟨h0, h1, h2⟩

variable {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}
  {l : PointColouring D} {k' : PointColouring D'}

/-- The link after the slide kills colours that differ off the sides. -/
theorem colourEntry_rightLink_eq_zero (hS : M.InSummand B) (hl : IsColoured D B l)
    (hk' : IsColoured D' B' k') {p : MarkedPoint D.toUnorientedDiagram}
    (hp : ¬ M.IsSidePoint p) (hne : k' (M.slidPoint p) ≠ l p) :
    colourEntry l k' (linkEntry ℤ hD hD' B B' (M.rightLink B B')) = 0 := by
  have hfix : ∀ m, Triangle.side m = m → Triangle.bigon m = m := by decide
  have hfix' : ∀ m, Triangle.side m = m → Triangle.isotopy m = m := by decide
  have hbp : M.bigonPoint p = M.slidPoint p := by
    rw [M.bigonPoint_eq]; exact M.point_of_not_side _ hp hfix
  rw [rightLink]
  split_ifs with hc h₁ h₂ h₃
  · refine colourEntry_pointSurface_eq_zero hl hk' ∅ (p := p) (q := M.slidPoint p) ?_ hne.symm
    rw [M.isotopyPoint_eq]
    exact (M.point_of_not_side _ hp hfix').symm
  · exact map_zero _
  · exact colourEntry_pointSurface_eq_zero hl hk' ∅ (p := p) (q := M.slidPoint p) hbp.symm
      hne.symm
  · refine colourEntry_pointSurface_eq_zero hl hk' ∅ (p := p) (q := M.slidPoint p)
      ⟨congrArg (markedCircle · _) hbp, fun e => M.not_isSlidSidePoint hp ?_⟩ hne.symm
    rw [← M.localSlot_eq.2.2.2.2.2.1] at e
    refine (M.markedCircle_slid_sides ?_ _).1 e
    obtain ⟨ha, hb⟩ := hS.resolve_left hc
    subst h₃
    simp [M.cornerBits'_eq, M.samePlace_injective.mem_finset_image, ha, hb, hc]
  · exact map_zero _

/-- At a state of the retract the link after the slide has a unit as value where colours agree. -/
theorem isUnit_colourEntry_rightLink {k : PointColouring D} (hS : M.InSummand B)
    (h : M.AgreesOffTriangle k k') (hk : IsCanonicalColour D B k)
    (hk' : IsCanonicalColour D' B' k') :
    IsUnit (colourEntry k k' (linkEntry ℤ hD hD' B B' (M.rightLink B B'))) := by
  obtain ⟨ha, hb, hc⟩ := M.mem_corners hk
  obtain ⟨ha', hb', hc'⟩ := M.mem_slid_corners h hk hk'
  have ho := h.agreeOutside hk hk'
  by_cases hcB : M.crossingC ∈ B
  · have hyz := hc.1 hcB
    have hab : M.crossingA ∈ B ↔ M.crossingB ∈ B := by
      rw [ha, hb]
      revert hyz
      cases k (inl (M.localSlot (0, 3))) <;> cases k (inl (M.localSlot (1, 0))) <;>
        cases k (inl (M.localSlot (2, 3))) <;> simp
    have hB' : B' = B.image M.samePlace := M.eq_of_mem_samePlace fun c => by
      rw [M.samePlace_injective.mem_finset_image]
      by_cases hx : ∀ j, M.corner j ≠ c
      · exact ho c hx
      · push Not at hx
        obtain ⟨j, rfl⟩ := hx
        fin_cases j
        exacts [ha'.trans hab.symm, hb'.trans hab, hc']
    rw [rightLink, if_pos hcB, if_pos hB']
    refine isUnit_colourEntry_pointSurface hk.toIsColoured hk'.toIsColoured _ ?_
    rintro p q rfl
    rw [M.isotopyPoint_eq]
    exact (h.apply_localPoint hk hk' (Triangle.strandColour_isotopy _ _ _ hyz) p).symm
  · obtain ⟨haB, hbB⟩ := hS.resolve_left hcB
    have hyz : k (inl (M.localSlot (2, 3))) = k (inl (M.localSlot (1, 0))) :=
      (not_not.1 (mt hc.2 hcB)).symm
    have hB' : B' = insert (M.samePlace M.crossingB)
        ((B.image M.samePlace).erase (M.samePlace M.crossingA)) := M.eq_of_mem_samePlace fun c => by
      simp only [Finset.mem_insert, Finset.mem_erase, M.samePlace_injective.mem_finset_image,
        ne_eq, M.samePlace_injective.eq_iff]
      by_cases hx : ∀ j, M.corner j ≠ c
      · rw [ho c hx]
        simp [show c ≠ M.crossingA from (hx 0).symm, show c ≠ M.crossingB from (hx 1).symm]
      · push Not at hx
        obtain ⟨j, rfl⟩ := hx
        obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
        fin_cases j
        · exact ha'.trans (by simp [hbB, hab, show M.corner 0 = M.crossingA from rfl])
        · exact hb'.trans (by simp [haB, show M.corner 1 = M.crossingB from rfl])
        · exact hc'.trans (by simp [hcB, hbc.symm, show M.corner 2 = M.crossingC from rfl])
    rw [rightLink, if_neg hcB, if_pos hB']
    refine isUnit_colourEntry_pointSurface hk.toIsColoured hk'.toIsColoured _ ?_
    rintro p q rfl
    rw [M.bigonPoint_eq]
    refine (h.apply_localPoint hk hk' (fun m => ?_) p).symm
    show Triangle.strandColour _ _ _ _ = Triangle.strandColour _ _ _ _
    rw [hyz]
    exact Triangle.strandColour_bigon _ _ (mt hb.2 hbB) m

/-- At a state of the retract the link of the inclusion into another state has value zero at a
canonical colouring. -/
theorem colourEntry_leftLink_eq_zero {k : PointColouring D} (hS : M.InSummand B)
    (hk : IsCanonicalColour D B k) {A : Finset (Fin D.numCrossings)} (hne : A ≠ B)
    {m : PointColouring D} (hm : IsColoured D A m) :
    colourEntry k m (linkEntry ℤ hD hD B A (M.leftLink B A)) = 0 := by
  by_cases hc : M.crossingC ∈ B
  · rw [leftLink, if_neg hne, if_neg fun e => e.1 hc]
    exact map_zero _
  by_cases hA' : A = insert M.crossingB (B.erase M.crossingA)
  swap
  · exact M.colourEntry_leftLink_of_ne hne hA' _ _
  by_contra h0
  have hkm : ∀ p, ¬ M.IsSidePoint p → k p = m p := fun p hp =>
    M.eq_of_colourEntry_leftLink hc hA' hne hk.toIsColoured hm h0 hp
  have hb : M.crossingB ∈ A := hA'.symm ▸ Finset.mem_insert_self _ _
  have hp : Triangle.pairing (M.cornerBits A) (1, 0) = (1, 3) := by
    rw [M.cornerBits_eq, decide_eq_true hb]
    rfl
  have hxy := hm.smoothPartner (M.localSlot (1, 0))
  rw [(M.isLocalPicture A).partner, hp,
    ← hkm _ fun h => (M.isSidePoint_inl_iff _).1 h (by decide),
    ← hkm _ fun h => (M.isSidePoint_inl_iff _).1 h (by decide), M.colour_localSlot hk (1, 3)]
    at hxy
  exact (hS.resolve_left hc).2 ((M.mem_corners hk).2.1.2 hxy)

section Small

/-- A state off the retract that has a canonical colouring cuts off the small circle, and its
three ends have one colour. -/
theorem of_not_inSummand {k : PointColouring D} (hk : IsCanonicalColour D B k)
    (hS : ¬ M.InSummand B) :
    (M.crossingA ∉ B ∧ M.crossingB ∈ B ∧ M.crossingC ∉ B) ∧
      k (inl (M.localSlot (1, 0))) = k (inl (M.localSlot (0, 3))) ∧
      k (inl (M.localSlot (2, 3))) = k (inl (M.localSlot (0, 3))) := by
  obtain ⟨ha, hb, hc⟩ := M.mem_corners hk
  have hcB : M.crossingC ∉ B := fun h => hS (.inl h)
  have hyz := not_not.1 (mt hc.2 hcB)
  have hxy : k (inl (M.localSlot (0, 3))) = k (inl (M.localSlot (1, 0))) := by
    by_contra hne
    exact hS (.inr ⟨ha.2 (hyz ▸ hne), mt hb.1 hne⟩)
  exact ⟨⟨fun h => ha.1 h (hxy.trans hyz), hb.2 hxy, hcB⟩, hxy.symm, (hxy.trans hyz).symm⟩

/-- The filled colouring colours the states that differ from a state off the retract at the
triangle only. -/
theorem isColoured_fillTriangle_of_not {k : PointColouring D} (hk : IsCanonicalColour D B k)
    (hS : ¬ M.InSummand B) {S : Finset (Fin D.numCrossings)}
    (h : ∀ c, (∀ j, M.corner j ≠ c) → (c ∈ S ↔ c ∈ B)) :
    IsColoured D S (M.fillTriangle k) :=
  M.isColoured_fillTriangle hk (M.of_not_inSummand hk hS).2.1 (M.of_not_inSummand hk hS).2.2 h

/-- The filled colouring takes both smoothings at a corner of the triangle. -/
theorem isColoured_fillTriangle_toggle {k : PointColouring D} (hk : IsCanonicalColour D B k)
    (hy : k (inl (M.localSlot (1, 0))) = k (inl (M.localSlot (0, 3))))
    (hz : k (inl (M.localSlot (2, 3))) = k (inl (M.localSlot (0, 3))))
    {S T : Finset (Fin D.numCrossings)} (hST : ∀ c, c ≠ M.crossingA → (c ∈ S ↔ c ∈ T))
    (h : IsColoured D S (M.fillTriangle k)) : IsColoured D T (M.fillTriangle k) := by
  refine ⟨h.edge, fun x => ?_⟩
  by_cases hx : x.1 = M.crossingA
  · have hall : ∀ u,
        M.fillTriangle k (inl (M.crossingA, u)) = k (inl (M.localSlot (0, 3))) := fun u => by
      obtain ⟨m, hm⟩ := (M.corner_or_not (M.crossingA, u)).2 ⟨0, rfl⟩
      rw [← hm]
      exact M.fillTriangle_localSlot hk hy hz m
    obtain ⟨c, u⟩ := x
    obtain rfl : c = M.crossingA := hx
    exact (hall _).trans (hall u).symm
  · rw [← D.toUnorientedDiagram.smoothPartner_of_iff (hST _ hx)]
    exact h.smoothPartner x

theorem outer_iff {j : Fin D.numCrossings} (hj : ∀ c, (∀ i, M.corner i ≠ c) → c ≠ j)
    (B : Finset (Fin D.numCrossings)) (c : Fin D.numCrossings) (hc : ∀ i, M.corner i ≠ c) :
    c ∈ insert j (B.erase M.crossingB) ↔ c ∈ B := by
  simp [hj c hc, show c ≠ M.crossingB from (hc 1).symm]

include hD in
/-- Where the small circle is cut off, colours that agree off the sides with a canonical colouring
are that colouring or the filled one. -/
theorem eq_or_eq_fillTriangle {k : PointColouring D} (hk : IsCanonicalColour D B k)
    (hS : ¬ M.InSummand B) {m : PointColouring D} (hm : IsColoured D B m)
    (h : ∀ p, ¬ M.IsSidePoint p → k p = m p) : m = k ∨ m = M.fillTriangle k := by
  obtain ⟨⟨haB, hbB, hcB⟩, hy, hz⟩ := M.of_not_inSummand hk hS
  have hcolB : IsColoured D B (M.fillTriangle k) :=
    M.isColoured_fillTriangle hk hy hz fun c _ => Iff.rfl
  have hk₁ : k (inl (M.localSlot (1, 1))) = !(M.fillTriangle k (inl (M.localSlot (1, 1)))) := by
    rw [M.colour_localSlot hk, M.fillTriangle_localSlot hk hy hz]
    show Triangle.strandColour _ _ _ _ = _
    simp [Triangle.strandColour]
  have hside : ∀ {n : PointColouring D}, IsColoured D B n → ∀ {p}, M.IsSidePoint p →
      n p = n (inl (M.localSlot (1, 1))) := fun hn p hp =>
    hn.eq_of_closedCircleOf_eq (hD := hD) ((closedCircleOf_eq_iff hD _ _).2
      ((M.markedCircle_sides (by simp [M.cornerBits_eq, haB, hbB, hcB]) _).2 hp))
  by_cases hx : m (inl (M.localSlot (1, 1))) = M.fillTriangle k (inl (M.localSlot (1, 1)))
  · refine .inr (funext fun p => ?_)
    by_cases hp : M.IsSidePoint p
    · rw [hside hm hp, hside hcolB hp, hx]
    · exact (h p hp).symm.trans (M.fillTriangle_of_not hp).symm
  · refine .inl (funext fun p => ?_)
    by_cases hp : M.IsSidePoint p
    · rw [hside hm hp, hside hk.toIsColoured hp, hk₁]
      exact Bool.eq_not.2 hx
    · exact (h p hp).symm

theorem fillTriangle_ne {k : PointColouring D} (hk : IsCanonicalColour D B k)
    (hS : ¬ M.InSummand B) : k ≠ M.fillTriangle k := by
  intro e
  have := congrFun e (inl (M.localSlot (1, 1)))
  rw [M.colour_localSlot hk, M.fillTriangle_localSlot hk (M.of_not_inSummand hk hS).2.1
    (M.of_not_inSummand hk hS).2.2] at this
  simp [Triangle.strandColour] at this

include hD in
/-- The colours that the link into the state of the small circle reaches are the canonical and the
filled one. -/
theorem sum_coloured_small {k : PointColouring D} (hk : IsCanonicalColour D B k)
    (hS : ¬ M.InSummand B) (F : PointColouring D → GaussianInt) [DecidablePred (IsColoured D B)]
    (hF : ∀ m, IsColoured D B m → F m ≠ 0 →
      ∀ p, ¬ M.IsSidePoint p → M.fillTriangle k p = m p) :
    ∑ m ∈ Finset.univ.filter (IsColoured D B), F m = F k + F (M.fillTriangle k) := by
  classical
  have hcolB : IsColoured D B (M.fillTriangle k) :=
    M.isColoured_fillTriangle_of_not hk hS fun c _ => Iff.rfl
  refine (Finset.sum_subset (s₁ := {k, M.fillTriangle k}) ?_ fun m hm hm' => ?_).symm.trans
    (Finset.sum_pair (M.fillTriangle_ne hk hS))
  · simp [Finset.insert_subset_iff, hk.toIsColoured, hcolB]
  by_contra h0
  have hm := (Finset.mem_filter.1 hm).2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm'
  exact (M.eq_or_eq_fillTriangle (hD := hD) hk hS hm fun p hp =>
    (M.fillTriangle_of_not hp).symm.trans (hF m hm h0 p hp)).elim hm'.1 hm'.2

include hD' in
open scoped Classical in
/-- The link to the small circle in terms of the edges out of the state below, by the square
there and as the row commutes with the edges. -/
theorem colourEntry_leftLink_mul_edgeEntry {k : PointColouring D}
    (hk : IsCanonicalColour D B k) (hS : ¬ M.InSummand B) {S₀ S₁ : Finset (Fin D.numCrossings)}
    (h₀ : S₀ = B.erase M.crossingB) (h₁ : S₁ = insert M.crossingA S₀) :
    colourEntry (M.fillTriangle k) (M.fillTriangle k) (edgeEntry ℤ hD S₀ S₁) *
        colourEntry (M.fillTriangle k) (M.fillTriangle k)
          (linkEntry ℤ hD hD S₁ B (M.leftLink S₁ B)) =
      colourEntry (M.fillTriangle k) (M.fillTriangle k)
          (linkEntry ℤ hD hD S₁ S₁ (M.leftLink S₁ S₁)) *
        colourEntry (M.fillTriangle k) (M.fillTriangle k) (edgeEntry ℤ hD S₀ B) := by
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  obtain ⟨⟨haB, hbB, hcB⟩, hy, hz⟩ := M.of_not_inSummand hk hS
  set l := M.fillTriangle k with hldef
  have col : ∀ {S : Finset (Fin D.numCrossings)},
      (∀ c, (∀ j, M.corner j ≠ c) → (c ∈ S ↔ c ∈ B)) → IsColoured D S l :=
    fun h => M.isColoured_fillTriangle hk hy hz h
  have haS₀ : M.crossingA ∉ S₀ := fun h => haB (Finset.mem_of_mem_erase (h₀ ▸ h))
  have hBins : insert M.crossingB S₀ = B := h₀ ▸ Finset.insert_erase hbB
  set U := insert M.crossingA B with hU
  have hcol0 : IsColoured D S₀ l := col fun c h => by
    simp [h₀, show c ≠ M.crossingB from (h 1).symm]
  have hcol1 : IsColoured D S₁ l := col fun c h => by
    simp [h₁, h₀, show c ≠ M.crossingA from (h 0).symm, show c ≠ M.crossingB from (h 1).symm]
  have hcolB : IsColoured D B l := col fun c _ => Iff.rfl
  have hcolU : IsColoured D U l := col fun c h => by
    simp [U, show c ≠ M.crossingA from (h 0).symm]
  have hc1 : M.crossingC ∉ S₁ := by simp [h₁, h₀, hac.symm, hcB]
  have hb1 : M.crossingB ∉ S₁ := by simp [h₁, h₀, hab.symm]
  have hB1 : B = insert M.crossingB (S₁.erase M.crossingA) := by
    rw [h₁, Finset.erase_insert haS₀, hBins]
  have hne1 : B ≠ S₁ := fun e => hb1 (e ▸ hbB)
  -- the row commutes with the edges into `110`
  have com := congrArg (colourEntry l l) (M.sum_leftLink_comp_edgeEntry hD hD' (S := S₁) (U := U)
    (.inr ⟨h₁ ▸ Finset.mem_insert_self _ _, hb1⟩)
    (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hbB) (by simp [U, hcB, hac.symm]))
  rw [map_sum, map_zero, Finset.sum_eq_add_of_mem S₁ B (Finset.mem_univ _) (Finset.mem_univ _)
      hne1.symm fun A _ hA => ?_, colourEntry_comp, colourEntry_comp,
    Finset.sum_eq_single_of_mem l (Finset.mem_filter.2 ⟨Finset.mem_univ _, hcol1⟩) fun m hm hml =>
      mul_eq_zero_of_left (M.colourEntry_leftLink_self_eq_zero hcol1 (Finset.mem_filter.1 hm).2
        hml.symm) _,
    M.sum_coloured_small (hD := hD) hk hS _ fun m hm h p hp => M.eq_of_colourEntry_leftLink hc1
      hB1 hne1 hcol1 hm (left_ne_zero_of_mul h) hp,
    hk.colourEntry_edgeEntry_left hcolU, mul_zero, zero_add] at com
  swap
  · refine (colourEntry_comp l l _ _).trans (Finset.sum_eq_zero fun m _ => ?_)
    exact mul_eq_zero_of_left (M.colourEntry_leftLink_of_ne hA.1
      (fun e => hA.2 (e.trans hB1.symm)) _ _) _
  -- the square at `000`
  have htog : ∀ S, M.crossingA ∉ S →
      (IsColoured D (insert M.crossingA S) l ↔ IsColoured D S l) := fun S _ =>
    ⟨M.isColoured_fillTriangle_toggle hk hy hz fun c hc => by simp [hc],
      M.isColoured_fillTriangle_toggle hk hy hz fun c hc => by simp [hc]⟩
  have sq := keyEdge_square (hD := hD) htog haS₀ haB
  have cov₁ : S₀ ⋖ B := hBins ▸ Finset.covBy_insert (h₀ ▸ Finset.notMem_erase _ _)
  have cov₂ : B ⋖ U := Finset.covBy_insert haB
  have cov₃ : S₀ ⋖ S₁ := h₁ ▸ Finset.covBy_insert haS₀
  have cov₄ : S₁ ⋖ U := Finset.covBy_iff_exists_insert.2
    ⟨M.crossingB, hb1, by rw [h₁, hU, Finset.insert_comm, hBins]⟩
  rw [← h₁, ← hU] at sq
  simp only [keyEdge, cov₁, cov₂, cov₃, cov₄, hcol0, hcol1, hcolB, hcolU, if_true] at sq
  rw [← hldef] at com
  refine mul_right_cancel₀ (isUnit_colourEntry_edgeEntry (hD := hD) hcolB hcolU cov₂).ne_zero ?_
  linear_combination colourEntry l l (edgeEntry ℤ hD S₀ S₁) * com -
    colourEntry l l (linkEntry ℤ hD hD S₁ S₁ (M.leftLink S₁ S₁)) * sq

/-- A colouring of two states one below the other is the filled one only at the triangle. -/
theorem corner_of_isColoured_insert {k : PointColouring D} (hk : IsCanonicalColour D B k)
    {S : Finset (Fin D.numCrossings)} {o : Fin D.numCrossings} (ho : o ∉ S)
    (hS : IsColoured D S (M.fillTriangle k)) (hT : IsColoured D (insert o S) (M.fillTriangle k)) :
    ∃ j, M.corner j = o := by
  by_contra! hx
  have hn := hk.ne o
  rw [← M.fillTriangle_of_not (k := k) (M.not_isSidePoint_of_not (x := (o, 0)) hx),
    ← M.fillTriangle_of_not (k := k) (M.not_isSidePoint_of_not (x := (o, 2)) hx)] at hn
  have h₁ := hS.smoothPartner (o, 0)
  have h₂ := hS.smoothPartner (o, 2)
  have h₃ := hT.smoothPartner (o, 0)
  simp_all [UnorientedDiagram.smoothPartner]

theorem leftLink_eq_none_of_mem {S A : Finset (Fin D.numCrossings)} (hc : M.crossingC ∈ S)
    (h : A ≠ S) : M.leftLink S A = none := by
  rw [leftLink, if_neg h, if_neg fun e => e.1 hc]

/-- The link after the slide has a unit as value from the filled colouring into a colouring that
agrees with the canonical one. -/
theorem isUnit_colourEntry_rightLink_small {k : PointColouring D}
    (h : M.AgreesOffTriangle k k') (hk : IsCanonicalColour D B k) (hS : ¬ M.InSummand B)
    (hk' : IsCanonicalColour D' B' k') {S₁ : Finset (Fin D.numCrossings)}
    (hS₁ : S₁ = insert M.crossingA (B.erase M.crossingB)) :
    IsUnit (colourEntry (M.fillTriangle k) k'
      (linkEntry ℤ hD hD' S₁ B' (M.rightLink S₁ B'))) ∧
    colourEntry (M.fillTriangle k) k' (linkEntry ℤ hD hD'
      (insert M.crossingC (B.erase M.crossingB)) B'
        (M.rightLink (insert M.crossingC (B.erase M.crossingB)) B')) = 0 := by
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  obtain ⟨⟨haB, hbB, hcB⟩, hy, hz⟩ := M.of_not_inSummand hk hS
  obtain ⟨ha', hb', hc'⟩ := M.mem_slid_corners h hk hk'
  have ho := h.agreeOutside hk hk'
  set l := M.fillTriangle k
  subst hS₁
  set S₁ := insert M.crossingA (B.erase M.crossingB) with hS₁
  have hcol1 : IsColoured D S₁ l :=
    M.isColoured_fillTriangle hk hy hz (M.outer_iff (fun c hi => (hi 0).symm) B)
  refine ⟨?_, ?_⟩
  swap
  · rw [rightLink, if_pos (Finset.mem_insert_self _ _), if_neg fun e => hcB (hc'.1 ?_)]
    · exact map_zero _
    · rw [e, Finset.image_insert]
      exact Finset.mem_insert_self _ _
  have hsame : B' = S₁.image M.samePlace := M.eq_of_mem_samePlace fun c => by
    rw [M.samePlace_injective.mem_finset_image]
    by_cases hx : ∀ j, M.corner j ≠ c
    · rw [ho c hx]
      exact (M.outer_iff (fun c hi => (hi 0).symm) B c hx).symm
    · push Not at hx
      obtain ⟨j, rfl⟩ := hx
      fin_cases j
      · exact ha'.trans (by simp [S₁, hbB, show M.corner 0 = M.crossingA from rfl])
      · exact hb'.trans (by simp [S₁, haB, hab.symm, show M.corner 1 = M.crossingB from rfl])
      · exact hc'.trans (by simp [S₁, hcB, hac.symm, show M.corner 2 = M.crossingC from rfl])
  have hc1 : M.crossingC ∉ S₁ := by simp [S₁, hac.symm, hcB]
  rw [rightLink, if_neg hc1, if_neg, if_pos hsame]
  swap
  · rw [← hsame]
    intro e
    exact haB (hb'.1 (e.symm ▸ Finset.mem_insert_self _ _))
  refine isUnit_colourEntry_pointSurface hcol1 hk'.toIsColoured _ ?_
  rintro p q ⟨hpq, hq⟩
  obtain ⟨p₀, rfl⟩ := M.slidPoint_surjective q
  have hbits' : M.cornerBits' B' = Triangle.bits true false false := by
    simp [M.cornerBits'_eq, ha', hb', hc', hbB, haB, hcB]
  have hp₀ : ¬ M.IsSidePoint p₀ := fun ⟨m, hm, e⟩ => hq <| by
    rw [← M.localSlot_eq.2.2.2.2.2.1]
    exact (M.markedCircle_slid_sides hbits' _).2 ⟨m, hm, congrArg M.slidPoint e⟩
  have hagree : CirclesAgree (M.slidPoint ∘ M.localPoint Triangle.bigon) S₁
      (insert (M.samePlace M.crossingB)
        ((S₁.image M.samePlace).erase (M.samePlace M.crossingA))) := by
    refine M.circlesAgree_slid (χ := Triangle.collapse (2, 2) (0, 3) (0, 3)) (fun c hx => ?_) ?_
    · simp [M.samePlace_injective.eq_iff, show c ≠ M.crossingA from (hx 0).symm,
        show c ≠ M.crossingB from (hx 1).symm]
    · rw [M.cornerBits_eq, M.cornerBits'_eq]
      have hbS : M.crossingB ∉ S₁ := by simp [S₁, hab.symm]
      simp [hc1, hbS, M.samePlace_injective.eq_iff, hab, hbc.symm, show M.crossingA ∈ S₁
        from Finset.mem_insert_self _ _]
      exact Triangle.match_bigon
  rw [← M.point_of_not_side _ hp₀ (by decide : ∀ m, Triangle.side m = m → Triangle.bigon m = m),
    M.bigonPoint_eq] at hpq
  rw [h p₀ hp₀, ← M.fillTriangle_of_not (k := k) hp₀]
  exact hcol1.eq_of_closedCircleOf_eq (hD := hD)
    ((closedCircleOf_eq_iff hD _ _).2 ((hagree p p₀).1 hpq))

end Small

variable {φ : (ofLinkDiagram D).bracket ℤ hD ⟶ (ofLinkDiagram D').bracket ℤ hD'}
  (hφ : (ReidemeisterMove.three M).IsFormalMoveMap ℤ hD hD' φ)
include hφ

open scoped Classical in
/-- At a state of the retract the value of the map is that of the link after the slide, over that
of the identity. -/
theorem colourEntry_row_of_inSummand {r : ℤ} {B : (ofLinkDiagram D).Layer r}
    {B' : (ofLinkDiagram D').Layer r} (hS : M.InSummand B.1) {k : PointColouring D}
    (hk : IsCanonicalColour D B.1 k) :
    colourEntry k k (linkEntry ℤ hD hD B.1 B.1 (M.leftLink B.1 B.1)) *
        colourEntry k k' (chainEntry ℤ hD hD' φ r B B') =
      colourEntry k k' (linkEntry ℤ hD hD' B.1 B'.1 (M.rightLink B.1 B'.1)) := by
  rw [← M.sum_leftLink_comp_chainEntry hφ hS k k',
    Finset.sum_eq_single_of_mem B (Finset.mem_univ _) fun A _ hA => ?_,
    Finset.sum_eq_single_of_mem k (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk.toIsColoured⟩)
      fun m hm hmk => ?_]
  · exact mul_eq_zero_of_left (M.colourEntry_leftLink_self_eq_zero hk.toIsColoured
      (Finset.mem_filter.1 hm).2 hmk.symm) _
  · exact Finset.sum_eq_zero fun m hm => mul_eq_zero_of_left
      (M.colourEntry_leftLink_eq_zero hS hk (fun e => hA (Subtype.ext e))
        (Finset.mem_filter.1 hm).2) _

open scoped Classical in
/-- Where the three strands have one colour, the value follows from the rows next to the state. -/
theorem colourEntry_row_of_small {q : ℤ} {B : (ofLinkDiagram D).Layer (q + 1)}
    {B' : (ofLinkDiagram D').Layer (q + 1)} {X : Finset (Fin D.numCrossings)} (hX : B.1 = X)
    {k : PointColouring D} (hk : IsCanonicalColour D X k) (hk' : IsCanonicalColour D' B'.1 k')
    (hS : ¬ M.InSummand X) {S₁ S₃ : Finset (Fin D.numCrossings)}
    (hS₁ : S₁ = insert M.crossingA (X.erase M.crossingB))
    (hS₃ : S₃ = insert M.crossingC (X.erase M.crossingB))
    (h3 : colourEntry (M.fillTriangle k) k'
      (linkEntry ℤ hD hD' S₃ B'.1 (M.rightLink S₃ B'.1)) = 0) :
    colourEntry (M.fillTriangle k) k (linkEntry ℤ hD hD S₁ X (M.leftLink S₁ X)) *
        colourEntry k k' (chainEntry ℤ hD hD' φ (q + 1) B B') =
      colourEntry (M.fillTriangle k) k' (linkEntry ℤ hD hD' S₁ B'.1 (M.rightLink S₁ B'.1)) := by
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  obtain ⟨⟨haB, hbB, hcB⟩, hy, hz⟩ := M.of_not_inSummand hk hS
  set l := M.fillTriangle k with hldef
  obtain ⟨S₀, hS₀⟩ : ∃ S₀, S₀ = X.erase M.crossingB := ⟨_, rfl⟩
  rw [← hS₀] at hS₁ hS₃
  have haS₀ : M.crossingA ∉ S₀ := fun h => haB (Finset.mem_of_mem_erase (hS₀ ▸ h))
  have hcS₀ : M.crossingC ∉ S₀ := fun h => hcB (Finset.mem_of_mem_erase (hS₀ ▸ h))
  have hBins : insert M.crossingB S₀ = X := hS₀ ▸ Finset.insert_erase hbB
  have col : ∀ {S : Finset (Fin D.numCrossings)},
      (∀ c, (∀ j, M.corner j ≠ c) → (c ∈ S ↔ c ∈ X)) → IsColoured D S l :=
    fun h => M.isColoured_fillTriangle hk hy hz h
  have hcol0 : IsColoured D S₀ l := col fun c h => by
    simp [hS₀, show c ≠ M.crossingB from (h 1).symm]
  have hcol1 : IsColoured D S₁ l := col fun c h => by
    rw [hS₁, hS₀]; exact M.outer_iff (fun c hi => (hi 0).symm) X c h
  have hcol3 : IsColoured D S₃ l := col fun c h => by
    rw [hS₃, hS₀]; exact M.outer_iff (fun c hi => (hi 2).symm) X c h
  have hcolB : IsColoured D X l := col fun c _ => Iff.rfl
  have hc1 : M.crossingC ∉ S₁ := by simp [hS₁, hac.symm, hcS₀]
  have hb1 : M.crossingB ∉ S₁ := by simp [hS₁, hS₀, hab.symm]
  have hB1 : X = insert M.crossingB (S₁.erase M.crossingA) := by
    rw [hS₁, Finset.erase_insert haS₀, hBins]
  have hne1 : X ≠ S₁ := fun e => hb1 (e ▸ hbB)
  have hne3 : X ≠ S₃ := fun e => hcB (e ▸ hS₃ ▸ Finset.mem_insert_self _ _)
  have hne13 : S₁ ≠ S₃ := fun e => hc1 (e ▸ hS₃ ▸ Finset.mem_insert_self _ _)
  have hdeg : (X.card : ℤ) - (ofLinkDiagram D).numNegative = q + 1 :=
    (congrArg (fun Y : Finset (Fin D.numCrossings) =>
      (Y.card : ℤ) - (ofLinkDiagram D).numNegative) hX).symm.trans B.2
  have hcard : (S₀.card : ℤ) + 1 = X.card := by
    rw [← hBins, Finset.card_insert_of_notMem (hS₀ ▸ Finset.notMem_erase _ _)]
    push_cast
    rfl
  have hsum1 : M.InSummand S₁ := .inr ⟨by rw [hS₁]; exact Finset.mem_insert_self _ _, hb1⟩
  have hm3 : M.crossingC ∈ S₃ := by rw [hS₃]; exact Finset.mem_insert_self _ _
  let L₁ : (ofLinkDiagram D).Layer (q + 1) := ⟨S₁, by
    show (S₁.card : ℤ) - (ofLinkDiagram D).numNegative = q + 1
    rw [hS₁, Finset.card_insert_of_notMem haS₀]
    push_cast
    omega⟩
  let L₃ : (ofLinkDiagram D).Layer (q + 1) := ⟨S₃, by
    show (S₃.card : ℤ) - (ofLinkDiagram D).numNegative = q + 1
    rw [hS₃, Finset.card_insert_of_notMem hcS₀]
    push_cast
    omega⟩
  let L₀ : (ofLinkDiagram D).Layer q := ⟨S₀, by
    show (S₀.card : ℤ) - (ofLinkDiagram D).numNegative = q
    omega⟩
  have d₁ : L₁ ≠ B := fun e => hne1 (((congrArg Subtype.val e).trans hX).symm)
  have d₃ : B ≠ L₃ := fun e => hne3 (hX.symm.trans (congrArg Subtype.val e))
  have d₁₃ : L₁ ≠ L₃ := fun e => hne13 (congrArg Subtype.val e)
  -- the row at `100`
  have row₁ := M.sum_leftLink_comp_chainEntry hφ (S := L₁) (B' := B')
    hsum1 l k'
  rw [Finset.sum_eq_add_of_mem L₁ B (Finset.mem_univ _) (Finset.mem_univ _) d₁ fun A _ hA =>
        Finset.sum_eq_zero fun m _ => mul_eq_zero_of_left (M.colourEntry_leftLink_of_ne
          (fun e => hA.1 (Subtype.ext e))
          (fun e => hA.2 (Subtype.ext ((e.trans hB1.symm).trans hX.symm))) _ _) _,
    Finset.sum_eq_single_of_mem l (Finset.mem_filter.2 ⟨Finset.mem_univ _, hcol1⟩) fun m hm hml =>
      mul_eq_zero_of_left (M.colourEntry_leftLink_self_eq_zero hcol1 (Finset.mem_filter.1 hm).2
        hml.symm) _] at row₁
  subst hX
  have htwo := M.sum_coloured_small (hD := hD) hk hS (fun m =>
    colourEntry l m (linkEntry ℤ hD hD S₁ B.1 (M.leftLink S₁ B.1)) *
      colourEntry m k' (chainEntry ℤ hD hD' φ (q + 1) B B')) fun m hm h p hp =>
    M.eq_of_colourEntry_leftLink hc1 hB1 hne1 hcol1 hm (left_ne_zero_of_mul h) hp
  replace row₁ := (congrArg (_ + ·) htwo.symm).trans row₁
  -- the row at `001`
  have row₃ := M.sum_leftLink_comp_chainEntry hφ (S := L₃) (B' := B')
    (.inl hm3) l k'
  rw [Finset.sum_eq_single_of_mem L₃ (Finset.mem_univ _) fun A _ hA => Finset.sum_eq_zero
      fun m _ => mul_eq_zero_of_left ((congrArg (fun o => colourEntry l m
        (linkEntry ℤ hD hD S₃ A.1 o)) (M.leftLink_eq_none_of_mem
          hm3 fun e => hA (Subtype.ext e))).trans (map_zero _)) _,
    Finset.sum_eq_single_of_mem l (Finset.mem_filter.2 ⟨Finset.mem_univ _, hcol3⟩) fun m hm hml =>
      mul_eq_zero_of_left (M.colourEntry_leftLink_self_eq_zero hcol3 (Finset.mem_filter.1 hm).2
        hml.symm) _] at row₃
  have v₃ : colourEntry l k' (chainEntry ℤ hD hD' φ (q + 1) L₃ B') = 0 :=
    (mul_eq_zero.1 (row₃.trans h3)).resolve_left
      (M.isUnit_colourEntry_leftLink_self hcol3).ne_zero
  -- the values form a cocycle
  have coc := sum_keyEdge_mul_colourEntry φ (S := L₀) (B := B') (k := l) hk' hcol0
  rw [← Finset.sum_subset (s₁ := ({L₁, B, L₃} : Finset ((ofLinkDiagram D).Layer (q + 1))))
      (Finset.subset_univ _) fun T _ hT => ?_,
    Finset.sum_insert (by simp [d₁, d₁₃]), Finset.sum_pair d₃,
    if_pos hcol1, if_pos hcolB, if_pos hcol3, v₃, mul_zero, add_zero] at coc
  swap
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hT
    split_ifs with hTl
    · refine mul_eq_zero_of_left (colourEntry_edgeEntry_of_not_covBy fun hcov => ?_) _
      obtain ⟨o, ho, e⟩ := Finset.covBy_iff_exists_insert.1 hcov
      change o ∉ S₀ at ho
      change insert o S₀ = T.1 at e
      obtain ⟨j, rfl⟩ := M.corner_of_isColoured_insert hk ho hcol0 (e.symm ▸ hTl)
      fin_cases j
      exacts [hT.1 (Subtype.ext (e.symm.trans hS₁.symm)),
        hT.2.1 (Subtype.ext (e.symm.trans hBins)), hT.2.2 (Subtype.ext (e.symm.trans hS₃.symm))]
    · rfl
  have hb := M.colourEntry_leftLink_mul_edgeEntry (hD := hD) (hD' := hD') hk hS hS₀ hS₁
  rw [← hldef] at hb
  refine mul_left_cancel₀ (isUnit_colourEntry_edgeEntry (hD := hD) hcol0 hcol1
    (hS₁ ▸ Finset.covBy_insert haS₀)).ne_zero ?_
  linear_combination colourEntry l l (edgeEntry ℤ hD S₀ S₁) * row₁ -
    colourEntry l l (linkEntry ℤ hD hD S₁ S₁ (M.leftLink S₁ S₁)) * coc -
    colourEntry l k' (chainEntry ℤ hD hD' φ (q + 1) B B') * hb

/-- A value other than zero makes the colours agree off the sides of the triangle. -/
theorem colour_eq_of_chainEntry {r : ℤ} {B : (ofLinkDiagram D).Layer r}
    {B' : (ofLinkDiagram D').Layer r} {k : PointColouring D} (hk : IsCanonicalColour D B.1 k)
    (hk' : IsCanonicalColour D' B'.1 k')
    (h : colourEntry k k' (chainEntry ℤ hD hD' φ r B B') ≠ 0) : M.AgreesOffTriangle k k' := by
  intro p hp
  by_contra hne
  refine h ?_
  by_cases hS : M.InSummand B.1
  · exact (mul_eq_zero.1 ((M.colourEntry_row_of_inSummand hφ hS hk).trans
      (M.colourEntry_rightLink_eq_zero hS hk.toIsColoured hk'.toIsColoured hp hne))).resolve_left
        (M.isUnit_colourEntry_leftLink_self hk.toIsColoured).ne_zero
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  obtain ⟨X, hX⟩ : ∃ X : Finset (Fin D.numCrossings), B.1 = X := ⟨_, rfl⟩
  have hk₀ : IsCanonicalColour D X k := hX ▸ hk
  have hS₀ : ¬ M.InSummand X := hX ▸ hS
  obtain ⟨⟨haB, hbB, hcB⟩, -, -⟩ := M.of_not_inSummand hk₀ hS₀
  have hne' : k' (M.slidPoint p) ≠ M.fillTriangle k p := by rwa [M.fillTriangle_of_not hp]
  have col : ∀ j, (∀ c, (∀ i, M.corner i ≠ c) → c ≠ j) →
      IsColoured D (insert j (X.erase M.crossingB)) (M.fillTriangle k) := fun j hj =>
    M.isColoured_fillTriangle_of_not hk₀ hS₀ (M.outer_iff hj X)
  have hsum1 : M.InSummand (insert M.crossingA (X.erase M.crossingB)) :=
    .inr ⟨Finset.mem_insert_self _ _, by simp [M.crossing_ne.1.symm]⟩
  have h₁ := M.colourEntry_row_of_small hφ hX hk₀ hk' hS₀ rfl rfl
    (M.colourEntry_rightLink_eq_zero (.inl (Finset.mem_insert_self _ _))
      (col _ fun c hi => (hi 2).symm) hk'.toIsColoured hp hne')
  rw [M.colourEntry_rightLink_eq_zero hsum1 (col _ fun c hi => (hi 0).symm) hk'.toIsColoured hp
    hne'] at h₁
  refine (mul_eq_zero.1 h₁).resolve_left (IsUnit.ne_zero ?_)
  refine M.isUnit_colourEntry_leftLink (by simp [M.crossing_ne.2.1.symm, hcB]) ?_ ?_
    (col _ fun c hi => (hi 0).symm) hk₀.toIsColoured fun x hx => M.fillTriangle_of_not hx
  · rw [Finset.erase_insert fun e => haB (Finset.mem_of_mem_erase e), Finset.insert_erase hbB]
  · exact fun e => haB (e ▸ Finset.mem_insert_self _ _)

/-- Where colours agree off the sides, the value is a unit. -/
theorem isUnit_colourEntry_chainEntry {r : ℤ} {B : (ofLinkDiagram D).Layer r}
    {B' : (ofLinkDiagram D').Layer r} {k : PointColouring D} (hk : IsCanonicalColour D B.1 k)
    (hk' : IsCanonicalColour D' B'.1 k') (h : M.AgreesOffTriangle k k') :
    IsUnit (colourEntry k k' (chainEntry ℤ hD hD' φ r B B')) := by
  by_cases hS : M.InSummand B.1
  · have hu := M.isUnit_colourEntry_rightLink (hD := hD) (hD' := hD') hS h hk hk'
    rw [← M.colourEntry_row_of_inSummand hφ hS hk] at hu
    exact isUnit_of_mul_isUnit_right hu
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  obtain ⟨X, hX⟩ : ∃ X : Finset (Fin D.numCrossings), B.1 = X := ⟨_, rfl⟩
  have hk₀ : IsCanonicalColour D X k := hX ▸ hk
  have hS₀ : ¬ M.InSummand X := hX ▸ hS
  obtain ⟨hu, h3⟩ := M.isUnit_colourEntry_rightLink_small (hD := hD) (hD' := hD') h hk₀ hS₀ hk'
    rfl
  rw [← M.colourEntry_row_of_small hφ hX hk₀ hk' hS₀ rfl rfl h3] at hu
  exact isUnit_of_mul_isUnit_right hu

end Canon.LinkHomology.ReidemeisterThreeData
