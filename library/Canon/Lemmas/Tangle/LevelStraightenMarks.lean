/-
Straightening a framed tangle near finitely many regular levels, with marks: the tangle becomes
vertical near every level of a finite set, and keeps its items, its regular levels, the heights
of its marks, its framing numbers, self-linking numbers and blackboard numbers.
-/
import Canon.Lemmas.Tangle.BoardInvariance
import Canon.Lemmas.Tangle.LevelStraighten

/-!
# Straightening near finitely many regular levels

The straightening of a framed tangle over a band of regular levels
(`FramedTangleB.levelStraighten`) moves the points of the band, level by level, onto vertical
lines, and moves nothing outside the band.  It keeps the parameters and the heights of all
points, and the order of the points of every level.  Hence a mark of a marked diagram stays a
mark with the same reading, also when it lies in the band, every level carries the same item
as before, and the framing numbers, the self-linking numbers and the blackboard numbers of the
components, which are constant along the straightening, are kept component by component.

Straightening over thin bands around the levels of a finite set, one level after the other and
each band away from the levels already treated, makes the tangle vertical near all of them.

## Main results

* `TangleB.IsMarkAt.of_band`, `TangleB.IsItemAt.of_bandMove`: a move inside a band of regular
  levels keeps the marks of the band and the items of all levels.
* `FramedTangleB.framingNumber_levelStraighten`, `FramedTangleB.selfLinking_levelStraighten`,
  `TangleB.boardNumber_levelStraighten`: the numbers of the components of a straightened tangle.
* `FramedTangleB.exists_fixedEndIsotopic_isVerticalAt_of_pos`: straightening at one regular
  level, within a band as thin as one likes.
* `FramedTangleB.exists_fixedEndIsotopic_isVerticalAt_of_marks`: straightening near finitely
  many regular levels.
-/

open Set Filter Autonomous.WordCat
open scoped Topology ContDiff

namespace TangleB

variable {a c : ℕ}

/-- A band of regular levels contains the thinner bands around the same level. -/
theorem IsLevelBand.mono {S : TangleB a c} {ζ δ δ' : ℝ} {ξ : ℝ → ℝ} (hB : S.IsLevelBand ζ δ ξ)
    (hδ' : 0 < δ') (h : δ' ≤ δ) : S.IsLevelBand ζ δ' ξ where
  pos := hδ'
  lt_level := lt_of_le_of_lt h hB.lt_level
  level_add_lt := by
    have := hB.level_add_lt
    exact (add_le_add le_rfl h).trans_lt this
  contDiff := hB.contDiff
  vert_ne_zero j hj hz := hB.vert_ne_zero j hj (lt_of_lt_of_le hz h)
  deriv_eq_zero p hp hz := hB.deriv_eq_zero p hp (lt_of_lt_of_le hz h)
  apply_mem p hp hz := hB.apply_mem p hp (lt_of_lt_of_le hz h)
  fst_ne p hp q hq hz := hB.fst_ne p hp q hq (lt_of_lt_of_le hz h)
  apply_lt p hp q hq hz := hB.apply_lt p hp q hq (lt_of_lt_of_le hz h)

/-! ### Moves inside a band: marks and items -/

section BandMove

variable {S S' : TangleB a c} {ζ δ : ℝ}
  {Ψ : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}

/-- On a level of the band, a point of the tangle lies on the same side of a point that is
alone over its point of the plane before and after the move, or it is that point. -/
theorem lt_and_lt_or_eq_or_lt_and_lt_of_band
    (hord : ∀ j ∈ S.jets, ∀ j' ∈ S.jets, |j.1.2.2 - ζ| < δ → j'.1.2.2 = j.1.2.2 →
      j.1.1 < j'.1.1 → (Ψ j).1.1 < (Ψ j').1.1)
    {j₀ j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj₀ : j₀ ∈ S.jets) (hj : j ∈ S.jets)
    (hz : |j₀.1.2.2 - ζ| < δ) (hzz : j.1.2.2 = j₀.1.2.2)
    (huniq : ∀ j' ∈ S.jets, proj j'.1 = proj j₀.1 → j'.1 = j₀.1) :
    (j.1.1 < j₀.1.1 ∧ (Ψ j).1.1 < (Ψ j₀).1.1) ∨ j = j₀ ∨
      (j₀.1.1 < j.1.1 ∧ (Ψ j₀).1.1 < (Ψ j).1.1) := by
  rcases lt_trichotomy j.1.1 j₀.1.1 with h | h | h
  · exact Or.inl ⟨h, hord j hj j₀ hj₀ (by rwa [hzz]) hzz.symm h⟩
  · have e : j.1 = j₀.1 := huniq j hj (Prod.ext h hzz)
    exact Or.inr (Or.inl (Prod.ext e (snd_eq_of_mem_jets hj hj₀ e)))
  · exact Or.inr (Or.inr ⟨h, hord j₀ hj₀ j hj hz hzz h⟩)

/-- A window of a level of the band reads in the moved tangle the sign word it reads in the
tangle, if the move carries the points of the level inside the window, and no others, into the
new window. -/
theorem IsStrandWord.of_band
    (hjet : ∀ κ t, (S'.comp κ t, deriv (S'.comp κ) t) = Ψ (S.comp κ t, deriv (S.comp κ) t))
    (hvert : ∀ j, (Ψ j).1.2.2 = j.1.2.2 ∧ (Ψ j).2.2.2 = j.2.2.2)
    (hord : ∀ j ∈ S.jets, ∀ j' ∈ S.jets, |j.1.2.2 - ζ| < δ → j'.1.2.2 = j.1.2.2 →
      j.1.1 < j'.1.1 → (Ψ j).1.1 < (Ψ j').1.1)
    {z : ℝ} (hz : |z - ζ| < δ) {x₀ x₁ y₀ y₁ : ℝ}
    (hwin : ∀ j ∈ S.jets, j.1.2.2 = z →
      (x₀ < j.1.1 ∧ j.1.1 < x₁ ↔ y₀ < (Ψ j).1.1 ∧ (Ψ j).1.1 < y₁))
    {l : List Bool} (h : S.IsStrandWord x₀ x₁ z l) : S'.IsStrandWord y₀ y₁ z l := by
  obtain ⟨js, hmem, hpw, hne, rfl⟩ := h
  have hlev : ∀ j ∈ js, j ∈ S.jets ∧ j.1.2.2 = z := fun j hj =>
    ⟨((hmem j).1 hj).1, ((hmem j).1 hj).2.1⟩
  refine ⟨js.map Ψ, fun j' => ⟨fun hj' => ?_, fun hj' => ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hj'
    have hjS' : Ψ j ∈ S'.jets :=
      (mem_jets_iff_of_forall_comp_eq hjet).2 ⟨j, (hlev j hj).1, rfl⟩
    exact ⟨hjS', (hvert j).1.trans (hlev j hj).2,
      (hwin j (hlev j hj).1 (hlev j hj).2).1 ((hmem j).1 hj).2.2⟩
  · obtain ⟨hjS', hz', hwin'⟩ := hj'
    obtain ⟨j, hj, rfl⟩ := (mem_jets_iff_of_forall_comp_eq hjet).1 hjS'
    have hzj : j.1.2.2 = z := (hvert j).1.symm.trans hz'
    exact List.mem_map_of_mem ((hmem j).2 ⟨hj, hzj, (hwin j hj hzj).2 hwin'⟩)
  · rw [List.pairwise_map]
    refine hpw.imp_of_mem fun {j j'} hj hj' hlt => ?_
    exact hord j (hlev j hj).1 j' (hlev j' hj').1 (by rw [(hlev j hj).2]; exact hz)
      ((hlev j' hj').2.trans (hlev j hj).2.symm) hlt
  · intro j' hj'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hj'
    rw [(hvert j).2]
    exact hne j hj
  · unfold jetSigns
    rw [List.map_map]
    refine List.map_congr_left fun j _ => ?_
    show decide (j.2.2.2 < 0) = decide ((Ψ j).2.2.2 < 0)
    rw [(hvert j).2]

/-- A mark at a level of the band of a move is a mark of the moved tangle, read as the same
slabs: the marked point keeps its parameter, its height and its vertical velocity, it stays
alone over its point of the plane, and the points of the level on its two sides stay on their
sides, in the same order. -/
theorem IsMarkAt.of_band
    (hjet : ∀ κ t, (S'.comp κ t, deriv (S'.comp κ) t) = Ψ (S.comp κ t, deriv (S.comp κ) t))
    (hvert : ∀ j, (Ψ j).1.2.2 = j.1.2.2 ∧ (Ψ j).2.2.2 = j.2.2.2)
    (hord : ∀ j ∈ S.jets, ∀ j' ∈ S.jets, |j.1.2.2 - ζ| < δ → j'.1.2.2 = j.1.2.2 →
      j.1.1 < j'.1.1 → (Ψ j).1.1 < (Ψ j').1.1)
    {z : ℝ} (hz : |z - ζ| < δ) {m : Mark a c} {ws : List (Slab RibbonCat.sig)}
    (h : S.IsMarkAt 0 S.width z m ws) : S'.IsMarkAt 0 S'.width z m ws := by
  obtain ⟨-, hdom, hht, -, -, hd, huniq, L, R, hL, hR, hws⟩ := h
  have hht' : (S.comp m.comp m.param).2.2 = z := hht
  -- the marked point with its velocity, before and after the move
  have hj₀ : (S.comp m.comp m.param, deriv (S.comp m.comp) m.param) ∈ S.jets :=
    S.comp_mem_jets m.comp hdom
  have hj₀' : (S'.comp m.comp m.param, deriv (S'.comp m.comp) m.param) ∈ S'.jets :=
    S'.comp_mem_jets m.comp hdom
  have e := hjet m.comp m.param
  have ec : S'.comp m.comp m.param =
      (Ψ (S.comp m.comp m.param, deriv (S.comp m.comp) m.param)).1 := congrArg Prod.fst e
  have ev : (deriv (S'.comp m.comp) m.param).2.2 = (deriv (S.comp m.comp) m.param).2.2 := by
    have e2 : deriv (S'.comp m.comp) m.param =
        (Ψ (S.comp m.comp m.param, deriv (S.comp m.comp) m.param)).2 := congrArg Prod.snd e
    rw [e2]
    exact (hvert _).2
  have hside := fun (j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) (hj : j ∈ S.jets) (hjz : j.1.2.2 = z) =>
    lt_and_lt_or_eq_or_lt_and_lt_of_band (Ψ := Ψ) hord hj₀ hj (by rwa [hht'])
      (hjz.trans hht'.symm) huniq
  have hbox : ∀ j ∈ S.jets, 0 < (Ψ j).1.1 ∧ (Ψ j).1.1 < S'.width := fun j hj =>
    S'.fst_mem_Ioo_of_mem_jets ((mem_jets_iff_of_forall_comp_eq hjet).2 ⟨j, hj, rfl⟩)
  refine ⟨S'.isClearLevel_zero_width z, hdom, ?_, (S'.fst_mem_Ioo_of_mem_jets hj₀').1,
    (S'.fst_mem_Ioo_of_mem_jets hj₀').2, ?_, ?_, L, R, ?_, ?_, ?_⟩
  · exact (Mark.height_eq_of_bandMove hjet hvert m).trans hht
  · rw [ev]
    exact hd
  · intro j' hj' hq
    obtain ⟨j, hj, rfl⟩ := (mem_jets_iff_of_forall_comp_eq hjet).1 hj'
    rw [ec] at hq ⊢
    have hjz : j.1.2.2 = z := by
      have h1 := congrArg Prod.snd hq
      change (Ψ j).1.2.2 =
        (Ψ (S.comp m.comp m.param, deriv (S.comp m.comp) m.param)).1.2.2 at h1
      rw [(hvert j).1, (hvert _).1] at h1
      exact h1.trans hht'
    have hx := congrArg Prod.fst hq
    change (Ψ j).1.1 = (Ψ (S.comp m.comp m.param, deriv (S.comp m.comp) m.param)).1.1 at hx
    rcases hside j hj hjz with ⟨-, h1⟩ | h1 | ⟨-, h1⟩
    · exact absurd hx h1.ne
    · rw [h1]
    · exact absurd hx h1.ne'
  · rw [ec]
    refine hL.of_band hjet hvert hord hz fun j hj hjz => ?_
    have h0 := (S.fst_mem_Ioo_of_mem_jets hj).1
    have h0' := (hbox j hj).1
    rcases hside j hj hjz with ⟨h1, h2⟩ | h1 | ⟨h1, h2⟩
    · exact ⟨fun _ => ⟨h0', h2⟩, fun _ => ⟨h0, h1⟩⟩
    · rw [h1]
      exact ⟨fun h' => absurd h'.2 (lt_irrefl _), fun h' => absurd h'.2 (lt_irrefl _)⟩
    · exact ⟨fun h' => absurd h'.2 (lt_asymm h1), fun h' => absurd h'.2 (lt_asymm h2)⟩
  · rw [ec]
    refine hR.of_band hjet hvert hord hz fun j hj hjz => ?_
    have h0 := (S.fst_mem_Ioo_of_mem_jets hj).2
    have h0' := (hbox j hj).2
    rcases hside j hj hjz with ⟨h1, h2⟩ | h1 | ⟨h1, h2⟩
    · exact ⟨fun h' => absurd h'.1 (lt_asymm h1), fun h' => absurd h'.1 (lt_asymm h2)⟩
    · rw [h1]
      exact ⟨fun h' => absurd h'.1 (lt_irrefl _), fun h' => absurd h'.1 (lt_irrefl _)⟩
    · exact ⟨fun _ => ⟨h2, h0'⟩, fun _ => ⟨h1, h0⟩⟩
  · rw [ev]
    exact hws

/-- **A move inside a band of regular levels keeps the items.** The tangle `S'` is the image of
`S`, parameter by parameter, under a map `Ψ` of points with velocities that keeps the heights
and the vertical velocities, is the identity outside the band of the heights within `δ` of `ζ`,
and keeps the order of the points from left to right on every level of the band; all levels of
the band are regular levels of `S`.  Then every level carries in `S'`, with any marks, the item
it carries in `S`: the nodes lie outside the band, and a mark in the band stays a mark. -/
theorem IsItemAt.of_bandMove (hw : S'.width = S.width)
    (hjet : ∀ κ t, (S'.comp κ t, deriv (S'.comp κ) t) = Ψ (S.comp κ t, deriv (S.comp κ) t))
    (hvert : ∀ j, (Ψ j).1.2.2 = j.1.2.2 ∧ (Ψ j).2.2.2 = j.2.2.2)
    (hfix : ∀ j, ¬ |j.1.2.2 - ζ| < δ → Ψ j = j)
    (hord : ∀ j ∈ S.jets, ∀ j' ∈ S.jets, |j.1.2.2 - ζ| < δ → j'.1.2.2 = j.1.2.2 →
      j.1.1 < j'.1.1 → (Ψ j).1.1 < (Ψ j').1.1)
    (hreg : ∀ z, |z - ζ| < δ → ∃ l, S.IsLevelWord 0 S.width z l) {M : List (Mark a c)} {z : ℝ}
    {ws : List (Slab RibbonCat.sig)} (h : S.IsItemAt 0 S.width M z ws) :
    S'.IsItemAt 0 S'.width M z ws := by
  have hht : ∀ m : Mark a c, m.height S' = m.height S := Mark.height_eq_of_bandMove hjet hvert
  rcases h with ⟨hno, s, hs, rfl⟩ | ⟨m, hm, hmark, huniq⟩
  · have hz : ¬ |z - ζ| < δ := fun hz => by
      obtain ⟨l, hl⟩ := hreg z hz
      exact hl.not_isLayerAt s hs
    have hlay : S'.IsLayerAt 0 S.width z s :=
      (isLevelMap_id_of_not_band hjet hvert hfix hz).isLayerAt
        (fun x top s' ht => IsTurn.of_not_band hjet hvert hfix hz ht) hs
    rw [hw]
    exact Or.inl ⟨fun m hm => by rw [hht]; exact hno m hm, s, hlay, rfl⟩
  · refine Or.inr ⟨m, hm, ?_, fun m' hm' e => huniq m' hm' (by rw [← hht]; exact e)⟩
    by_cases hb : |z - ζ| < δ
    · exact hmark.of_band hjet hvert hord hb
    · exact hmark.of_not_band hw hjet hvert hfix hb

end BandMove

end TangleB

namespace FramedTangleB

variable {a c : ℕ}

/-! ### The numbers of the components of a straightened tangle -/

section Numbers

variable (T : FramedTangleB a c) {ζ δ : ℝ} {ξ : ℝ → ℝ}

/-- The straightening over a band keeps the framing numbers of the arcs. -/
theorem framingNumber_levelStraighten (hB : T.toTangleB.IsLevelBand ζ δ ξ) (i : Fin a) :
    (T.levelStraighten hB 1 ⟨zero_le_one, le_refl 1⟩).framingNumber i = T.framingNumber i := by
  refine framingNumber_eq_of_arc_family
    (γ := fun u t => T.arc i t + u • TangleB.levelShift ζ δ ξ (T.arc i t))
    (ν := fun u t => T.arcFrame i t + u • TangleB.levelFrameShift ζ δ ξ
      (TangleB.arcCutoff (hB.endRadius i) t) (T.arc i t) (deriv (T.arc i) t) (T.arcFrame i t))
    ?_ ?_ (fun u hu => (T.levelStraighten hB u hu).isFramedArc i) ?_ ?_ (fun t _ => rfl)
    fun t _ => rfl
  · exact (((T.arc_contDiff i).comp contDiff_snd).add (contDiff_fst.smul
      (TangleB.contDiff_levelShift ζ δ hB.contDiff ((T.arc_contDiff i).comp contDiff_snd)))).of_le
        (by exact_mod_cast le_top)
  · exact (((T.arcFrame_contDiff i).comp contDiff_snd).add (contDiff_fst.smul
      ((hB.contDiff_levelFrameShift (T.arc_contDiff i) (T.arcFrame_contDiff i)
        (TangleB.contDiff_arcCutoff _) (hB.mem_jets_or_eventually i)).comp contDiff_snd))).of_le
        (by exact_mod_cast le_top)
  · intro t _
    simp
  · intro t _
    simp

/-- The straightening over a band keeps the self-linking numbers of the closed components. -/
theorem selfLinking_levelStraighten (hB : T.toTangleB.IsLevelBand ζ δ ξ) (j : Fin c) :
    (T.levelStraighten hB 1 ⟨zero_le_one, le_refl 1⟩).selfLinking j = T.selfLinking j := by
  have hd : ∀ t, deriv (T.circle j) (t + 1) = deriv (T.circle j) t := fun t => by
    have := TangleB.deriv_add_intCast_of_periodic (T.circle_periodic j) t 1
    simpa using this
  obtain ⟨ε₀, hε₀, h⟩ := exists_forall_gaussLinking_pushOff_eq
    (γ := fun u t => T.circle j t + u • TangleB.levelShift ζ δ ξ (T.circle j t))
    (ν := fun u t => T.circleFrame j t + u • TangleB.levelFrameShift ζ δ ξ 1 (T.circle j t)
      (deriv (T.circle j) t) (T.circleFrame j t)) (a := 0) (b := 1)
    (contDiff_infty.1 (((T.circle_contDiff j).comp contDiff_snd).add (contDiff_fst.smul
      (TangleB.contDiff_levelShift ζ δ hB.contDiff
        ((T.circle_contDiff j).comp contDiff_snd)))) 2)
    (contDiff_infty.1 (((T.circleFrame_contDiff j).comp contDiff_snd).add (contDiff_fst.smul
      ((hB.contDiff_levelFrameShift (T.circle_contDiff j) (T.circleFrame_contDiff j)
        contDiff_const fun t => Or.inl (Or.inr ⟨j, t, rfl⟩)).comp contDiff_snd))) 2)
    (fun u t => by
      show T.circle j (t + 1) + u • TangleB.levelShift ζ δ ξ (T.circle j (t + 1)) = _
      rw [T.circle_periodic j t])
    (fun u t => by
      show T.circleFrame j (t + 1) + u • TangleB.levelFrameShift ζ δ ξ 1 (T.circle j (t + 1))
        (deriv (T.circle j) (t + 1)) (T.circleFrame j (t + 1)) = _
      rw [T.circleFrame_periodic j t, T.circle_periodic j t, hd])
    (fun u hu => (T.levelStraighten hB u hu).circle_deriv_ne_zero j)
    (fun u hu t t' e => by
      obtain ⟨n, hn⟩ := ((T.levelStraighten hB u hu).toTangleB.circle_eq_imp e).2
      exact ⟨-n, by push_cast; linarith⟩)
    (fun u hu t r => (T.levelStraighten hB u hu).circleFrame_not_tangent j t r)
  refine selfLinking_eq_of_eventually_eq ?_
  filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε
  have h10 := h ε hε 1 ⟨zero_le_one, le_rfl⟩ 0 ⟨le_rfl, zero_le_one⟩
  have e0 : (fun t => T.circle j t + (0 : ℝ) • TangleB.levelShift ζ δ ξ (T.circle j t)) =
      T.circle j := funext fun t => by rw [zero_smul, add_zero]
  have e0' : (fun t => T.circle j t + (0 : ℝ) • TangleB.levelShift ζ δ ξ (T.circle j t) +
      ε • (T.circleFrame j t + (0 : ℝ) • TangleB.levelFrameShift ζ δ ξ 1 (T.circle j t)
        (deriv (T.circle j) t) (T.circleFrame j t))) =
      fun t => T.circle j t + ε • T.circleFrame j t :=
    funext fun t => by rw [zero_smul, zero_smul, add_zero, add_zero]
  rw [e0, e0'] at h10
  unfold pushOffLinking
  exact congrArg (· / (4 * Real.pi)) h10

end Numbers

end FramedTangleB

namespace TangleB

variable {a c : ℕ}

/-- The straightening over a band keeps the blackboard numbers of the components. -/
theorem boardNumber_levelStraighten {S : TangleB a c} {ζ δ : ℝ} {ξ : ℝ → ℝ}
    (hB : S.IsLevelBand ζ δ ξ) (κ : Fin a ⊕ Fin c) :
    boardNumber (S.levelStraighten hB 1 ⟨zero_le_one, le_refl 1⟩) κ = boardNumber S κ := by
  by_cases him : S.IsProjImmersed
  · have h12 := (isProjImmersed_iff S).1 him
    have hBb : (FramedTangleB.blackboard S h12.1 h12.2).IsBlackboard :=
      ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩
    have hB' : (FramedTangleB.blackboard S h12.1 h12.2).toTangleB.IsLevelBand ζ δ ξ := hB
    have hBb' := hBb.levelStraighten hB' (s := 1) ⟨zero_le_one, le_refl 1⟩
    have h1 := boardNumber_of_isBlackboard hBb
    have h2 := boardNumber_of_isBlackboard hBb'
    cases κ with
    | inl i =>
      exact (h2.1 i).trans (((FramedTangleB.blackboard S h12.1 h12.2).framingNumber_levelStraighten
        hB' i).trans (h1.1 i).symm)
    | inr j =>
      exact (h2.2 j).trans (((FramedTangleB.blackboard S h12.1 h12.2).selfLinking_levelStraighten
        hB' j).trans (h1.2 j).symm)
  · rw [boardNumber_of_not_isProjImmersed him, boardNumber_of_not_isProjImmersed]
    intro him'
    refine him fun j hj hp => ?_
    have hz : j.2.2.2 = 0 := congrArg Prod.snd hp
    have hnb : ¬ |j.1.2.2 - ζ| < δ := fun hlt => hB.vert_ne_zero j hj hlt hz
    exact him' j ((mem_jets_levelStraighten hB _).2 ⟨j, hj, levelJet_of_not_lt hB.pos 1 hnb⟩) hp

end TangleB

namespace FramedTangleB

variable {a c : ℕ}

/-! ### Straightening at one level -/

/-- **Straightening at a regular level, within a thin band.** Let `ζ` be a regular level inside
the box of the framed tangle `T` and let `η > 0`.  Then `T` is fixed-end isotopic to a framed
tangle `T'` in the same box that is vertical near `ζ`, and is still vertical near every level
at distance at least `η` from `ζ` near which `T` is vertical.  Vertical ends stay vertical;
every level reads in `T'` the sign word and, with any marks, the item it reads in `T`; the
marks keep their heights; and the framing numbers, the self-linking numbers and the blackboard
numbers are kept, component by component. -/
theorem exists_fixedEndIsotopic_isVerticalAt_of_pos {T : FramedTangleB a c} {ζ : ℝ}
    (hζ : 0 < ζ ∧ ζ < T.height) {l : List Bool} (hl : T.toTangleB.IsLevelWord 0 T.width ζ l)
    {η : ℝ} (hη : 0 < η) :
    ∃ T' : FramedTangleB a c, T.FixedEndIsotopic T' ∧ T'.width = T.width ∧
      T'.height = T.height ∧ T'.toTangleB.IsVerticalAt ζ ∧
      (∀ ζ', η ≤ |ζ' - ζ| → T.toTangleB.IsVerticalAt ζ' → T'.toTangleB.IsVerticalAt ζ') ∧
      (T.toTangleB.HasVerticalEnds → T'.toTangleB.HasVerticalEnds) ∧
      (∀ z l', T.toTangleB.IsLevelWord 0 T.width z l' →
        T'.toTangleB.IsLevelWord 0 T.width z l') ∧
      (∀ (M : List (TangleB.Mark a c)) z ws, T.toTangleB.IsItemAt 0 T.width M z ws →
        T'.toTangleB.IsItemAt 0 T.width M z ws) ∧
      (∀ m : TangleB.Mark a c, m.height T'.toTangleB = m.height T.toTangleB) ∧
      (∀ i, T'.framingNumber i = T.framingNumber i) ∧
      (∀ j, T'.selfLinking j = T.selfLinking j) ∧
      ∀ κ, TangleB.boardNumber T'.toTangleB κ = TangleB.boardNumber T.toTangleB κ := by
  obtain ⟨δ₀, ξ, hB₀, hreg₀⟩ := hl.exists_isLevelBand hζ
  obtain ⟨δ, hδη, hB, hreg⟩ : ∃ δ, δ ≤ η / 2 ∧ T.toTangleB.IsLevelBand ζ δ ξ ∧
      ∀ z, |z - ζ| < δ → ∃ l, T.toTangleB.IsLevelWord 0 T.width z l :=
    ⟨min δ₀ (η / 2), min_le_right _ _,
      hB₀.mono (lt_min hB₀.pos (half_pos hη)) (min_le_left _ _),
      fun z hz => ⟨l, hreg₀ z (lt_of_lt_of_le hz (min_le_left _ _))⟩⟩
  have hI : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl 1⟩
  -- the straightening as a move inside the band
  have hjet : ∀ κ t, ((T.toTangleB.levelStraighten hB 1 hI).comp κ t,
      deriv ((T.toTangleB.levelStraighten hB 1 hI).comp κ) t) =
      TangleB.levelJet ζ δ ξ 1 (T.toTangleB.comp κ t, deriv (T.toTangleB.comp κ) t) :=
    fun κ t => TangleB.levelStraighten_jet hB hI κ t
  have hvert := TangleB.levelJet_snd_snd ζ δ ξ 1
  have hfix : ∀ j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), ¬ |j.1.2.2 - ζ| < δ →
      TangleB.levelJet ζ δ ξ 1 j = j := fun j h => TangleB.levelJet_of_not_lt hB.pos 1 h
  have hord : ∀ j ∈ T.toTangleB.jets, ∀ j' ∈ T.toTangleB.jets, |j.1.2.2 - ζ| < δ →
      j'.1.2.2 = j.1.2.2 → j.1.1 < j'.1.1 →
      (TangleB.levelJet ζ δ ξ 1 j).1.1 < (TangleB.levelJet ζ δ ξ 1 j').1.1 :=
    fun j hj j' hj' hz hzz hlt => hB.levelJet_fst_lt hI hj hj' hz hzz hlt
  refine ⟨T.levelStraighten hB 1 hI, T.fixedEndIsotopic_levelStraighten hB, rfl, rfl,
    TangleB.isVerticalAt_levelStraighten hB, ?_, fun h => h.levelStraighten hB hI,
    fun z l' hl' => ?_, fun M z ws h => ?_,
    TangleB.Mark.height_eq_of_bandMove hjet hvert, T.framingNumber_levelStraighten hB,
    T.selfLinking_levelStraighten hB, TangleB.boardNumber_levelStraighten hB⟩
  · rintro ζ' hζ' ⟨δv, hδv, hvv⟩
    refine ⟨min δv (η / 2), lt_min hδv (half_pos hη), fun j' hj' hz' => ?_⟩
    obtain ⟨j, hj, rfl⟩ := (TangleB.mem_jets_levelStraighten hB hI).1 hj'
    rw [(hvert j).1] at hz'
    have hnb : ¬ |j.1.2.2 - ζ| < δ := by
      intro hlt
      have h3 := abs_sub_le ζ' j.1.2.2 ζ
      rw [abs_sub_comm ζ' j.1.2.2] at h3
      have h4 := lt_of_lt_of_le hz' (min_le_right _ _)
      linarith
    rw [hfix j hnb]
    exact hvv j hj (lt_of_lt_of_le hz' (min_le_left _ _))
  · by_cases hb : |z - ζ| < δ
    · exact TangleB.IsLevelWord.of_band hjet hvert hord hb hl'
    · exact (TangleB.isLevelMap_id_of_not_band hjet hvert hfix hb).isLevelWord hl'
  · exact TangleB.IsItemAt.of_bandMove (S := T.toTangleB)
      (S' := T.toTangleB.levelStraighten hB 1 hI) rfl hjet hvert hfix hord hreg h

end FramedTangleB

namespace TangleB

variable {a c : ℕ}

/-! ### Straightening near finitely many levels -/

/-- A framed tangle with vertical ends is fixed-end isotopic to one that is vertical near
every level of a finite set of regular levels inside the box, with the same parametrisation up
to the straightening: it reads the same items at the same levels with the same marks, has the
same regular levels with the same sign words, the same heights of the marks, and the same
framing numbers, self-linking numbers and blackboard numbers, component by component. -/
theorem _root_.FramedTangleB.exists_fixedEndIsotopic_isVerticalAt_of_marks
    {T : FramedTangleB a c} (hv : T.toTangleB.HasVerticalEnds) (M : List (Mark a c))
    (Z : Finset ℝ)
    (hZ : ∀ ζ ∈ Z, (0 < ζ ∧ ζ < T.height) ∧ ∃ l, T.toTangleB.IsLevelWord 0 T.width ζ l) :
    ∃ T' : FramedTangleB a c, T.FixedEndIsotopic T' ∧ T'.width = T.width ∧
      T'.height = T.height ∧ (∀ ζ ∈ Z, T'.toTangleB.IsVerticalAt ζ) ∧
      T'.toTangleB.HasVerticalEnds ∧
      (∀ z l, T.toTangleB.IsLevelWord 0 T.width z l → T'.toTangleB.IsLevelWord 0 T.width z l) ∧
      (∀ z ws, T.toTangleB.IsItemAt 0 T.width M z ws → T'.toTangleB.IsItemAt 0 T.width M z ws) ∧
      (∀ m ∈ M, m.height T'.toTangleB = m.height T.toTangleB) ∧
      (∀ i, T'.framingNumber i = T.framingNumber i) ∧
      (∀ j, T'.selfLinking j = T.selfLinking j) ∧
      ∀ κ, boardNumber T'.toTangleB κ = boardNumber T.toTangleB κ := by
  induction Z using Finset.induction_on with
  | empty =>
    exact ⟨T, FramedTangleB.FixedEndIsotopic.refl T, rfl, rfl,
      fun ζ h => absurd h (Finset.notMem_empty ζ), hv, fun _ _ h => h, fun _ _ h => h,
      fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | insert ζ Z' hζZ ih =>
    obtain ⟨T₁, hiso₁, hw₁, hh₁, hvert₁, hv₁, hlev₁, hitem₁, hht₁, hfn₁, hsl₁, hbn₁⟩ :=
      ih fun ζ' h => hZ ζ' (Finset.mem_insert_of_mem h)
    obtain ⟨hζ, l, hl⟩ := hZ ζ (Finset.mem_insert_self ζ Z')
    -- a band around `ζ` away from the levels already treated
    obtain ⟨η, hη, hηZ⟩ : ∃ η > 0, ∀ ζ' ∈ Z', η ≤ |ζ' - ζ| := by
      have hopen : IsOpen ((Z' : Set ℝ)ᶜ) := Z'.finite_toSet.isClosed.isOpen_compl
      obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hopen ζ (by simpa using hζZ)
      refine ⟨η, hη, fun ζ' hζ' => not_lt.1 fun hlt => ?_⟩
      exact hball (Metric.mem_ball.2 (by rwa [Real.dist_eq])) (by simpa using hζ')
    have hl₁ : T₁.toTangleB.IsLevelWord 0 T₁.width ζ l := by
      rw [hw₁]
      exact hlev₁ ζ l hl
    obtain ⟨T₂, hiso₂, hw₂, hh₂, hvert₂, hkeep₂, hv₂, hlev₂, hitem₂, hht₂, hfn₂, hsl₂, hbn₂⟩ :=
      FramedTangleB.exists_fixedEndIsotopic_isVerticalAt_of_pos (T := T₁) (by rwa [hh₁]) hl₁ hη
    rw [hw₁] at hlev₂ hitem₂
    refine ⟨T₂, hiso₁.trans hiso₂, hw₂.trans hw₁, hh₂.trans hh₁, fun ζ' hζ' => ?_, hv₂ hv₁,
      fun z l' h => hlev₂ z l' (hlev₁ z l' h), fun z ws h => hitem₂ M z ws (hitem₁ z ws h),
      fun m hm => (hht₂ m).trans (hht₁ m hm), fun i => (hfn₂ i).trans (hfn₁ i),
      fun j => (hsl₂ j).trans (hsl₁ j), fun κ => (hbn₂ κ).trans (hbn₁ κ)⟩
    rcases Finset.mem_insert.1 hζ' with rfl | hζ'
    · exact hvert₂
    · exact hkeep₂ ζ' (hηZ ζ' hζ') (hvert₁ ζ' hζ')

end TangleB
