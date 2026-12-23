import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.Section

/-!
# Sections over a time without events

When no event takes place during an interval, the motions of all its columns carry the crossings
and the components alike, and one relabelling follows them. So between two sections the map of any
column between their times given by a renumbering map over its disc is that of a renumbering map
between the two sections.

## Main results

* `LinkCobordism.ColumnMotion.planeMap_crossingPoint_eq`,
  `LinkCobordism.ColumnMotion.spaceMap_image_curve_eq`: two columns move alike;
* `LinkCobordism.ColumnMotion.exists_relabelling`: the relabelling that follows a motion;
* `LinkCobordism.ColumnCut.Section.exists_eventless`.
-/

noncomputable section

open Set Function

namespace Canon.LinkCobordism

variable {L₀ L₁ L L' : Link} {T : LinkCobordism L₀ L₁}

namespace ColumnMotion

variable {c c' c₀ c₀' : ℝ × ℝ} {r r' ρ ρ' a b : ℝ} (M : T.ColumnMotion c r c₀ ρ a b)
  (M' : T.ColumnMotion c' r' c₀' ρ' a b) (hgen : ∀ τ ∈ Icc a b, T.IsGenericOver τ univ)
include hgen

/-- Without events two columns of one time carry each crossing to one crossing. -/
theorem planeMap_crossingPoint_eq (hL : T.IsSliceAt a L) (hab : a ≤ b) {D : LinkDiagram}
    (V : D.Drawing L) (k : Fin D.numCrossings) :
    M.planeMap (V.crossingPoint k) = M'.planeMap (V.crossingPoint k) := by
  set x := L.curve (V.strand (k, true)).1 (V.strand (k, true)).2 with hx
  set y := L.curve (V.strand (k, false)).1 (V.strand (k, false)).2 with hy
  have hne : x ≠ y := fun e => (V.higher k).ne' (congrArg (fun z => z 2) e)
  have hmem : ∀ z ∈ L.image, ∀ σ ∈ Icc a b, ((M'.spaceAt σ z, σ) : SpaceTime) ∈ T.carrier :=
    fun z hz σ hσ => by
      obtain ⟨h, ht, -⟩ := M'.orbit_mem (p := (z, a)) (hL.1.symm.subset hz)
        (left_mem_Icc.2 hab) (.inr hgen) hσ
      exact (show M'.flow (σ - a) (z, a) = (M'.spaceAt σ z, σ) from Prod.ext rfl ht) ▸ h
  have h := M.spaceMap_eq_of_crossingPath hL hab V (M'.continuous_spaceAt x).continuousOn
    (hmem x (mem_iUnion.2 ⟨_, _, rfl⟩)) (hmem y (mem_iUnion.2 ⟨_, _, rfl⟩))
    (fun σ _ => (M'.spaceAt_injective σ).ne hne)
    (fun σ _ => (M'.spaceAt_shadow σ x).trans
      ((congrArg (M'.planeAt σ) (V.meets k)).trans (M'.spaceAt_shadow σ y).symm))
    fun _ _ => .inr hgen
  rw [M'.spaceAt_start, M'.spaceAt_end, id] at h
  have hk : ((x 0, x 1) : ℝ × ℝ) = V.crossingPoint k := V.shadow_strand k true
  rw [← hk, ← M.spaceMap_shadow, ← M'.spaceMap_shadow, h]

/-- Without events two columns of one time carry each component to one set. -/
theorem spaceMap_image_curve_eq (hL : T.IsSliceAt a L) (hab : a ≤ b) (i : Fin L.numComponents) :
    M.spaceMap '' range (L.curve i) = M'.spaceMap '' range (L.curve i) := by
  have key : ∀ {c₁ c₂ d₁ d₂ : ℝ × ℝ} {r₁ r₂ ρ₁ ρ₂ : ℝ} (N : T.ColumnMotion c₁ r₁ d₁ ρ₁ a b)
      (N' : T.ColumnMotion c₂ r₂ d₂ ρ₂ a b),
      N'.spaceMap '' range (L.curve i) ⊆ N.spaceMap '' range (L.curve i) := by
    rintro c₁ c₂ d₁ d₂ r₁ r₂ ρ₁ ρ₂ N N' _ ⟨x, hx, rfl⟩
    refine ⟨_, ?_, N.spaceMap.apply_symm_apply _⟩
    have h := N.spaceMap_symm_mem_range_of_path hL hab (i := i)
      (N'.continuous_spaceAt x).continuousOn (fun σ hσ => by
        obtain ⟨h, ht, -⟩ := N'.orbit_mem (p := (x, a)) (hL.1.symm.subset (mem_iUnion.2 ⟨i, hx⟩))
          (left_mem_Icc.2 hab) (.inr hgen) hσ
        exact (show N'.flow (σ - a) (x, a) = (N'.spaceAt σ x, σ) from Prod.ext rfl ht) ▸ h)
      (fun _ _ => .inr hgen) (by rwa [N'.spaceAt_start])
    rwa [N'.spaceAt_end] at h
  exact (key M' M).antisymm (key M M')

/-- Without events a relabelling between any drawings follows a motion whose large disc holds
the pictures. -/
theorem exists_relabelling (hcol : T.IsColumn c r a b) (hL : T.IsSliceAt a L)
    (hL' : T.IsSliceAt b L') (hρ : 0 < ρ)
    (hin : ∀ p ∈ T.carrier, p.2 ∈ Icc a b → shadowPoint p ∈ openRoundDisc c₀ ρ)
    {D D' : LinkDiagram} (V : D.Drawing L) (V' : D'.Drawing L') :
    ∃ Rl : D.Relabelling D',
      (∀ x, V'.crossingPoint (Rl.crossing x) = M.planeMap (V.crossingPoint x)) ∧
        ∀ z, V'.circleSet (Rl.circle z) = M.spaceMap '' V.circleSet z := by
  have hopen : ∀ t x, (M.planeFlow t x).1 ∈ openRoundDisc c₀ ρ ↔ x.1 ∈ openRoundDisc c₀ ρ := by
    refine fun t x => ⟨fun h => by_contra fun hx => hx (M.eq_of_notMem t x hx ▸ h),
      fun hx => by_contra fun h => h ?_⟩
    have he := M.eq_of_notMem (-t) (M.planeFlow t x) h
    rw [← M.planeFlow_add, neg_add_cancel, M.planeFlow_zero] at he
    exact he ▸ hx
  have hclosed : ∀ t x, (M.planeFlow t x).1 ∈ roundDisc c₀ ρ ↔ x.1 ∈ roundDisc c₀ ρ := by
    intro t x
    by_cases hx : x.1 ∈ openRoundDisc c₀ ρ
    · exact iff_of_true (le_of_lt (α := ℝ) ((hopen t x).2 hx)) (le_of_lt (α := ℝ) hx)
    · rw [M.eq_of_notMem t x hx]
  have hkeep := M.isFilling_map_of_keeps hcol hL hL' (c₁ := c₀) (r₁ := ρ) (fun _ _ => .inr hgen)
    (fun p hp hpt heq => absurd heq (hin p hp hpt).ne)
    ⟨hopen, hclosed, fun x θ hx => ⟨fun _ => θ, continuous_const, rfl, fun u => by
      rw [M.eq_of_notMem u x (fun h => ne_of_lt (α := ℝ) h ?_), hx]
      rw [hx]
      show (c₀.1 + ρ * Real.cos θ - c₀.1) ^ 2 + (c₀.2 + ρ * Real.sin θ - c₀.2) ^ 2 = _
      linear_combination ρ ^ 2 * Real.cos_sq_add_sin_sq θ⟩⟩
    (V.isTangleIn_ofLinkDiagram hρ fun i s => hin (L.curve i s, a)
      (hL.1.symm.subset (mem_iUnion.2 ⟨i, s, rfl⟩)) (left_mem_Icc.2 hcol.lt.le)).isFilling
  have hV' := (V'.isTangleIn_ofLinkDiagram hρ fun i s => hin (L'.curve i s, b)
    (hL'.1.symm.subset (mem_iUnion.2 ⟨i, s, rfl⟩)) (right_mem_Icc.2 hcol.lt.le)).isFilling
  rw [show (fun o : Fin 0 => Prod.map M.spaceMap id (o.elim0 : PictureEnd)) = fun o => o.elim0
    from funext fun o => o.elim0] at hkeep
  obtain ⟨σ, τ, hpoint, -, hcircle, hsign, hσ⟩ := hkeep.exists_renumbering hV'
  exact ⟨⟨σ, τ, hsign, fun x => Sum.inl.inj (hσ (Sum.inl x))⟩, hpoint, hcircle⟩

end ColumnMotion

namespace ColumnCut.Section

open CategoryTheory BarNatan LinkHomology

variable {c c' : ℝ × ℝ} {r r' a b s t : ℝ} {X Y W W' : DrawnDiagram}
  {K : T.ColumnCut c r a b X.drawing Y.drawing}

/-- **Without events** a column between the times of two sections gives the map of a renumbering
map between them. -/
theorem exists_eventless (S : K.Section s W) (S' : K.Section t W') (hcol : T.IsColumn c r a b)
    (hX : T.IsSliceAt a X.link) (hgen : ∀ τ ∈ Icc s t, T.IsGenericOver τ univ)
    (hcol' : T.IsColumn c' r' s t) (K' : T.ColumnCut c' r' s t W.drawing W'.drawing) :
    ∃ (f : S.discBracket ⟶ S'.discBracket) (f' : K'.discBracket ⟶ K'.discBracket'),
      VirtualTangleDiagram.IsRenumberingMap f ∧ VirtualTangleDiagram.IsRenumberingMap f' ∧
        S.map S' f = K'.map f' := by
  have hst := hcol'.lt
  have hsub := Icc_subset_Icc S.time_mem.1 S'.time_mem.2
  let C := S.columnCut S' hcol hX hst
  obtain ⟨Rl, hcross, hcircle⟩ := C.motion.exists_relabelling hgen (S.isColumn hcol hst S')
    S.isSliceAt S'.isSliceAt K.isPiece.proper.radius_pos
    (fun p hp hpt => K.shadow_mem hX hcol.lt.le hp (hsub hpt)) W.drawing W'.drawing
  obtain ⟨ψ, hψ⟩ := exists_isFormalStepMap_relabel ℤ W.drawing.isPlanar_ofLinkDiagram
    W'.drawing.isPlanar_ofLinkDiagram Rl
  obtain ⟨f, hf, hmap⟩ := C.exists_renumberingMap (S.isColumn hcol hst S') S.isSliceAt
    S'.isSliceAt hgen hcross hcircle hψ
  obtain ⟨f', hf', hmap'⟩ := K'.exists_renumberingMap hcol' S.isSliceAt S'.isSliceAt hgen
    (fun x => (hcross x).trans
      (C.motion.planeMap_crossingPoint_eq K'.motion hgen S.isSliceAt hst.le W.drawing x))
    (fun z => (hcircle z).trans
      (C.motion.spaceMap_image_curve_eq K'.motion hgen S.isSliceAt hst.le _)) hψ
  exact ⟨f, f', hf, hf', hmap.symm.trans hmap'⟩

end ColumnCut.Section

end Canon.LinkCobordism

end
