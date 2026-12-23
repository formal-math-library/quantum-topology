import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.FilledEdges

/-!
# The runs through a disc on which the visits of the crossings lie

Each parameter drawn over a region lies on one run through it. The visits at the two ends of an
edge of the tangle over a disc lie on one run, and an edge to a rim point leads to an end of the
run of its visit.

## Main definitions

* `Link.IsOnRun`: a parameter lies inside a run of the link through a region.

## Main results

* `Link.IsOnRun.unique`, `Link.exists_isOnRun`;
* `Link.IsFilling.isOnRun_edge`, `Link.IsFilling.rim_eq_of_isOnRun`.
-/

noncomputable section

open Set Function Sum

namespace Canon.Link

variable {L : Link} {U : Set (ℝ × ℝ)} {p q : Fin L.numComponents × ℝ}
  {x y x' y' : EuclideanSpace ℝ (Fin 3)}

variable (L) in
/-- The parameter `p` lies inside a run of the link through `U` from `x` to `y`. -/
def IsOnRun (U : Set (ℝ × ℝ)) (p : Fin L.numComponents × ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ s δ : ℝ, 0 < δ ∧ L.curve p.1 s = x ∧ L.curve p.1 (s + δ) = y ∧ L.shadow p.1 s ∉ U ∧
    L.shadow p.1 (s + δ) ∉ U ∧ (∀ u ∈ Ioo s (s + δ), L.shadow p.1 u ∈ U) ∧
    p.2 ∈ Ioo s (s + δ)

theorem IsOnRun.runsThrough (h : L.IsOnRun U p x y) : L.RunsThrough U x y :=
  let ⟨s, δ, hδ, hx, hy, hsU, heU, hin, _⟩ := h
  ⟨p.1, s, δ, hδ, hx, hy, hsU, heU, hin⟩

theorem IsOnRun.shadow_mem (h : L.IsOnRun U p x y) : L.shadow p.1 p.2 ∈ U :=
  let ⟨_, _, _, _, _, _, _, hin, hp⟩ := h
  hin _ hp

/-- Whether a parameter lies on a run depends only on its point. -/
theorem IsOnRun.of_curve_eq (h : L.IsOnRun U p x y)
    (hq : L.curve q.1 q.2 = L.curve p.1 p.2) : L.IsOnRun U q x y := by
  obtain ⟨s, δ, hδ, hx, hy, hsU, heU, hin, hp⟩ := h
  obtain ⟨e, n, hn⟩ := L.eq_imp _ _ _ _ hq
  unfold IsOnRun
  rw [e]
  refine ⟨s - n, δ, hδ, ?_, ?_, ?_, ?_, fun u hu => ?_, by constructor <;> linarith [hp.1, hp.2]⟩
  · rwa [← L.curve_add_int _ _ n, sub_add_cancel]
  · rwa [← L.curve_add_int _ _ n, show s - n + δ + n = s + δ by ring]
  · rwa [← L.shadow_add_int _ _ n, sub_add_cancel]
  · rwa [← L.shadow_add_int _ _ n, show s - n + δ + n = s + δ by ring]
  · rw [← L.shadow_add_int _ _ n]
    exact hin _ ⟨by linarith [hu.1], by linarith [hu.2]⟩

/-- A run goes on along a stretch over the region. -/
theorem IsOnRun.extend (h : L.IsOnRun U p x y) {t : ℝ}
    (hin : ∀ u ∈ uIcc p.2 t, L.shadow p.1 u ∈ U) : L.IsOnRun U (p.1, t) x y := by
  obtain ⟨s, δ, hδ, hx, hy, hsU, heU, hins, hp⟩ := h
  refine ⟨s, δ, hδ, hx, hy, hsU, heU, hins, ?_, ?_⟩
  · by_contra! hle
    exact hsU (hin s (Icc_subset_uIcc' ⟨hle, hp.1.le⟩))
  · by_contra! hle
    exact heU (hin _ (Icc_subset_uIcc ⟨hp.2.le, hle⟩))

/-- The first point off the region forwards ends the run. -/
theorem IsOnRun.eq_right (h : L.IsOnRun U p x y) {t : ℝ} (ht : p.2 < t)
    (hin : ∀ u ∈ Ioo p.2 t, L.shadow p.1 u ∈ U) (hout : L.shadow p.1 t ∉ U) :
    L.curve p.1 t = y := by
  obtain ⟨s, δ, hδ, -, hy, -, heU, hins, hp⟩ := h
  rcases lt_trichotomy t (s + δ) with hlt | rfl | hgt
  · exact absurd (hins t ⟨hp.1.trans ht, hlt⟩) hout
  · exact hy
  · exact absurd (hin _ ⟨hp.2, hgt⟩) heU

/-- The first point off the region backwards begins the run. -/
theorem IsOnRun.eq_left (h : L.IsOnRun U p x y) {t : ℝ} (ht : t < p.2)
    (hin : ∀ u ∈ Ioo t p.2, L.shadow p.1 u ∈ U) (hout : L.shadow p.1 t ∉ U) :
    L.curve p.1 t = x := by
  obtain ⟨s, δ, hδ, hx, -, hsU, -, hins, hp⟩ := h
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · exact absurd (hins t ⟨hlt, ht.trans hp.2⟩) hout
  · exact hx
  · exact absurd (hin _ ⟨hgt, hp.1⟩) hsU

/-- A parameter lies on one run. -/
theorem IsOnRun.unique (h : L.IsOnRun U p x y) (h' : L.IsOnRun U p x' y') : x = x' ∧ y = y' := by
  obtain ⟨s, δ, hδ, hx, hy, hsU, heU, hin, hp⟩ := h
  exact ⟨hx.symm.trans (h'.eq_left hp.1 (fun u hu => hin u ⟨hu.1, hu.2.trans hp.2⟩) hsU),
    hy.symm.trans (h'.eq_right hp.2 (fun u hu => hin u ⟨hp.1.trans hu.1, hu.2⟩) heU)⟩

/-- A parameter over an open region lies on a run if each component leaves the region. -/
theorem exists_isOnRun (hU : IsOpen U) (hesc : ∀ i, ∃ u, L.shadow i u ∉ U)
    (hp : L.shadow p.1 p.2 ∈ U) : ∃ x y, L.IsOnRun U p x y := by
  obtain ⟨v, hv⟩ := hesc p.1
  have hclosed : IsClosed {u : ℝ | L.shadow p.1 u ∉ U} :=
    (hU.preimage (L.contDiff_shadow_infty p.1).continuous).isClosed_compl
  have hout : ∀ n : ℤ, L.shadow p.1 (v + n) ∉ U := fun n => by rwa [L.shadow_add_int]
  have hn := Int.lt_floor_add_one (p.2 - v)
  have hn' := Int.floor_le (p.2 - v)
  have hlo : p.2 - 1 ≤ v + (⌊p.2 - v⌋ : ℤ) := by linarith
  have hhi : v + ((⌊p.2 - v⌋ + 1 : ℤ) : ℝ) ∈ Icc p.2 (p.2 + 1) := by
    constructor <;> push_cast <;> linarith
  obtain ⟨s, ⟨hs, hsU⟩, hsmax⟩ := ((isCompact_Icc (a := p.2 - 1) (b := p.2)).inter_right
    hclosed).exists_isGreatest ⟨_, ⟨hlo, by linarith⟩, hout _⟩
  obtain ⟨t, ⟨ht, htU⟩, htmin⟩ := ((isCompact_Icc (a := p.2) (b := p.2 + 1)).inter_right
    hclosed).exists_isLeast ⟨_, hhi, hout _⟩
  have hs' : s < p.2 := hs.2.lt_of_ne fun e => hsU (e ▸ hp)
  have ht' : p.2 < t := ht.1.lt_of_ne fun e => htU (e.symm ▸ hp)
  refine ⟨L.curve p.1 s, L.curve p.1 t, s, t - s, by linarith, rfl, by rw [add_sub_cancel],
    hsU, by rwa [add_sub_cancel], fun u hu => ?_, hs', by rwa [add_sub_cancel]⟩
  rw [add_sub_cancel] at hu
  by_contra hno
  rcases le_total u p.2 with h | h
  · exact (hsmax ⟨⟨hs.1.trans hu.1.le, h⟩, hno⟩).not_gt hu.1
  · exact (htmin ⟨⟨h, hu.2.le.trans ht.2⟩, hno⟩).not_gt hu.2

section filling

variable {D : LinkDiagram} (V : D.Drawing L) {c : ℝ × ℝ} {r : ℝ} {m : ℕ}
  {e : Fin m → PictureEnd} {T : VirtualTangleDiagram m}
  {point : Fin T.numCrossings → ℝ × ℝ} {ends : Fin T.numCrossings → Fin 4 → PictureEnd}
  {circle : Fin T.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  (h : L.IsFilling (.disc c r) e T point ends circle)
  (f : Fin T.numCrossings → Fin D.numCrossings)

include h

/-- The stretch of the link along an edge of the tangle that sets off at a point. -/
private theorem IsFilling.exists_stretch
    {z : ArcCode.Point (fun _ : Fin T.numCrossings => 4) m}
    (hz : (setsOff (fun x => ends x) e z).2 = true) :
    ∃ i s δ, 0 < δ ∧ L.curve i s = (setsOff (fun x => ends x) e z).1 ∧
      L.curve i (s + δ) = (setsOff (fun x => ends x) e (tangleArc T z)).1 ∧
      ∀ u ∈ Ioo s (s + δ), L.shadow i u ∈ openRoundDisc c r :=
  let ⟨i, s, δ, hδ, hs, ht, _, _, hin⟩ := h.isPiece.runsThrough z hz
  ⟨i, s, δ, hδ, hs, ht, fun u hu => (hin u hu).1⟩

variable (hf : ∀ x, V.crossingPoint (f x) = point x)
include hf

private theorem IsFilling.setsOff_slot (x : Fin T.numCrossings) (j : Fin 4) :
    setsOff (fun x => ends x) e (inl ⟨x, j⟩) = V.slotEnd (f x) j := by
  simp [setsOff, h.ends_eq_slotEnd V (hf x)]

private theorem IsFilling.crossingPoint_mem (x : Fin T.numCrossings) :
    V.crossingPoint (f x) ∈ openRoundDisc c r :=
  (hf x).symm ▸ h.isPiece.proper.subset x rfl

/-- The visits at the two ends of an edge of the tangle lie on one run through the disc. -/
theorem IsFilling.isOnRun_edge {x x' : Fin T.numCrossings} {j j' : Fin 4}
    (hedge : T.edge (inl (x, j)) = inl (x', j')) {a b : EuclideanSpace ℝ (Fin 3)}
    (hrun : L.IsOnRun (openRoundDisc c r) (V.strand (f x, LinkDiagram.isUpper (f x, j))) a b) :
    L.IsOnRun (openRoundDisc c r) (V.strand (f x', LinkDiagram.isUpper (f x', j'))) a b := by
  have harc : tangleArc T (inl ⟨x, j⟩) = inl ⟨x', j'⟩ := by
    simp [tangleArc, ArcCode.crossingPointEquiv, hedge]
  set P := V.strand (f x, LinkDiagram.isUpper (f x, j))
  set P' := V.strand (f x', LinkDiagram.isUpper (f x', j'))
  suffices ∃ i s t, L.curve i s = L.curve P.1 P.2 ∧ L.curve i t = L.curve P'.1 P'.2 ∧
      ∀ u ∈ uIcc s t, L.shadow i u ∈ openRoundDisc c r by
    obtain ⟨i, s, t, hs, ht, hin⟩ := this
    exact ((hrun.of_curve_eq (q := (i, s)) hs).extend hin).of_curve_eq ht.symm
  -- the stretch from the end that sets off
  have hcl : ∀ {i : Fin L.numComponents} {s δ : ℝ} {y y' : Fin T.numCrossings} {k k' : Fin 4},
      L.curve i s = (setsOff (fun x => ends x) e (inl ⟨y, k⟩)).1 →
      L.curve i (s + δ) = (setsOff (fun x => ends x) e (inl ⟨y', k'⟩)).1 →
      (∀ u ∈ Ioo s (s + δ), L.shadow i u ∈ openRoundDisc c r) →
      ∀ u ∈ Icc s (s + δ), L.shadow i u ∈ openRoundDisc c r := by
    intro i s δ y y' k k' hs ht hin u hu
    rcases hu.1.eq_or_lt with rfl | h₁
    · rw [Link.shadow, hs, h.setsOff_slot V f hf]
      exact Set.mem_of_eq_of_mem (V.shadow_strand (f y) _) (h.crossingPoint_mem V f hf y)
    rcases hu.2.eq_or_lt with rfl | h₂
    · rw [Link.shadow, ht, h.setsOff_slot V f hf]
      exact Set.mem_of_eq_of_mem (V.shadow_strand (f y') _) (h.crossingPoint_mem V f hf y')
    exact hin u ⟨h₁, h₂⟩
  cases hflag : (setsOff (fun x => ends x) e (inl ⟨x, j⟩)).2
  · have hflag' : (setsOff (fun x => ends x) e (inl ⟨x', j'⟩)).2 = true := by
      have := h.isPiece.arc_flag (inl ⟨x, j⟩)
      rw [show (setsOff (fun x => ends x) e (inl ⟨x, j⟩)).2 = false from hflag] at this
      rw [← harc]
      exact this
    obtain ⟨i, s, δ, hδ, hs, ht, hin⟩ := h.exists_stretch hflag'
    rw [← harc, show tangleArc T (tangleArc T (inl ⟨x, j⟩)) = inl ⟨x, j⟩ from
      h.isPiece.arc_arc _] at ht
    refine ⟨i, s + δ, s, by rw [ht, h.setsOff_slot V f hf]; rfl,
      by rw [hs, h.setsOff_slot V f hf]; rfl, ?_⟩
    rw [uIcc_of_ge (by linarith : s ≤ s + δ)]
    exact hcl hs ht hin
  · obtain ⟨i, s, δ, hδ, hs, ht, hin⟩ := h.exists_stretch hflag
    rw [harc] at ht
    refine ⟨i, s, s + δ, by rw [hs, h.setsOff_slot V f hf]; rfl,
      by rw [ht, h.setsOff_slot V f hf]; rfl, ?_⟩
    rw [uIcc_of_le (by linarith : s ≤ s + δ)]
    exact hcl hs ht hin

/-- An edge from a crossing to the rim leads to the end of the run if the slot sets off and to its
beginning otherwise. -/
theorem IsFilling.rim_eq_of_isOnRun {x : Fin T.numCrossings} {j : Fin 4} {o : Fin m}
    (hedge : T.edge (inl (x, j)) = inr o) {a b : EuclideanSpace ℝ (Fin 3)}
    (hrun : L.IsOnRun (openRoundDisc c r) (V.strand (f x, LinkDiagram.isUpper (f x, j))) a b) :
    (e o).1 = if D.isOutgoing (f x, j) then b else a := by
  have harc : tangleArc T (inl ⟨x, j⟩) = inr o := by
    simp [tangleArc, ArcCode.crossingPointEquiv, hedge]
  have hout : ∀ {i : Fin L.numComponents} {t : ℝ}, L.curve i t = (e o).1 →
      L.shadow i t ∉ openRoundDisc c r := fun {i t} ht => by
    rw [Link.shadow, ht]
    exact h.isPiece.isRimList.notMem_openRoundDisc o
  have hflag := h.setsOff_slot V f hf x j
  cases hD : D.isOutgoing (f x, j)
  · rw [if_neg (by simp)]
    have hflag' : (setsOff (fun x => ends x) e (inr o)).2 = true := by
      have := h.isPiece.arc_flag (inl ⟨x, j⟩)
      rw [hflag, show (V.slotEnd (f x) j).2 = false from hD] at this
      rw [← harc]
      exact this
    obtain ⟨i, s, δ, hδ, hs, ht, hin⟩ := h.exists_stretch hflag'
    rw [← harc, show tangleArc T (tangleArc T (inl ⟨x, j⟩)) = inl ⟨x, j⟩ from
      h.isPiece.arc_arc _, hflag] at ht
    replace hs : L.curve i s = (e o).1 := hs
    exact hs.symm.trans
      ((hrun.of_curve_eq (q := (i, s + δ)) ht).eq_left (t := s) (lt_add_of_pos_right s hδ) hin
        (hout hs))
  · rw [if_pos rfl]
    obtain ⟨i, s, δ, hδ, hs, ht, hin⟩ := h.exists_stretch
      (z := inl ⟨x, j⟩) ((congrArg Prod.snd hflag).trans hD)
    rw [harc] at ht
    rw [hflag] at hs
    replace ht : L.curve i (s + δ) = (e o).1 := ht
    exact ht.symm.trans
      ((hrun.of_curve_eq (q := (i, s)) hs).eq_right (lt_add_of_pos_right s hδ) hin (hout ht))

end filling

end Canon.Link

end
