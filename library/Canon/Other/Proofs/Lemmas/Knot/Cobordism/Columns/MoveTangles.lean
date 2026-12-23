import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.EventColumn
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.SubFamily
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.Elementary
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.DiscEvent
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.SingleArc
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.SliceColumn
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.CrossinglessPair
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.Listing
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ColumnMap

/-!
# Tangles over the discs of moves

About a cusp, tangency or triple point of the moving slices of a fine surface there are small
columns with an isotopy of descending tangles over the disc, whose codes at the two ends are
equivalent by moves; and the first of them comes by strips from a crossingless code.

## Main results

* `LinkCobordism.IsFine.exists_moveTangleColumn`;
* `LinkCobordism.ColumnCut.exists_crossingless_presentation`.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon

namespace LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ} {X Y : DrawnDiagram}

open VirtualTangleDiagram in
/-- Over an isotopy window the code at the first end comes up to moves by strips with a crossing
each from a crossingless planar code. -/
theorem ColumnCut.exists_crossingless_presentation
    (K : T.ColumnCut c r a b X.drawing Y.drawing) (hwin : T.IsIsotopyWindow c r a b)
    (hL : T.IsSliceAt a X.link) :
    ∃ (D₀ D : VirtualTangleDiagram (K.numEnds K.discHole)) (Bs : List _),
      D₀.IsPlanar ∧ D₀.numCrossings = 0 ∧ D₀.numFreeCircles = 0 ∧
      (∀ B ∈ Bs, B.IsBlockStrip) ∧ IsStripChain D₀ Bs D ∧
      (K.tangle K.discHole).MoveEquiv D := by
  have ha : a ∈ Icc a b := left_mem_Icc.2 hwin.lt.le
  obtain ⟨m, ⟨A⟩⟩ := IsSteadilyDescendingOver.exists_descendingArcs
    hwin.descending_start hL hwin.radius_pos
    (fun p hp hpt => hwin.rim_transverse p hp (hpt.symm ▸ ha))
    (fun p hp q hq hpt => hwin.rim_injective p hp q hq (hpt.symm ▸ ha))
  have hfill := K.isFilling K.discHole
  rw [K.region_hole_disc] at hfill
  exact A.exists_crossingless_presentation X.drawing.generic
    ⟨hfill.isPiece, hfill.isPositive_eq, hfill.isInward_eq⟩

end LinkCobordism

namespace LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {t : ℝ}

/-- About a cusp, tangency or triple point of the moving slices of a fine surface there are
elementary columns of degree zero with discs and intervals as small as desired, with isotopies of
descending tangles over their discs and codes there equivalent by moves. -/
theorem IsFine.exists_moveTangleColumn (hT : T.IsFine) (ht : t ∈ Icc (0 : ℝ) 1)
    (hn : ¬ T.IsGenericOver t univ) {a₀ b₀ s : ℝ} {F : CurveFamily}
    (hF : T.IsSliceFamily a₀ b₀ F) (hs : s ∈ Ioo (0 : ℝ) 1) (he : a₀ + s * (b₀ - a₀) = t)
    (hev : (∃ x, F.IsCuspAt s x) ∨ (∃ x y, F.IsTangencyAt s x y) ∨ ∃ x y z, F.IsTripleAt s x y z)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (x : ℝ × ℝ) (r a b : ℝ), r < δ ∧ t - δ < a ∧ a < t ∧ t < b ∧ b < t + δ ∧
      ¬ T.IsGenericOver t {x} ∧ T.IsElementaryColumn x r a b 0 ∧ T.IsIsotopyWindow x r a b ∧
        ∀ {X Y : DrawnDiagram}, T.IsSliceAt a X.link → T.IsSliceAt b Y.link →
          ∀ K : T.ColumnCut x r a b X.drawing Y.drawing,
            (K.tangle K.discHole).MoveEquiv (K.tangle' K.discHole) := by
  obtain ⟨hinner, x, hgen, hover, -⟩ := hT.exists_eventPlace ht hn
  subst he
  set t := a₀ + s * (b₀ - a₀) with htdef
  obtain ⟨r, hrδ, θ, hθ, hwin⟩ := T.exists_isIsotopyWindow_near (t := t) (x := x)
    (fun p _ hp _ => hF.not_isCriticalPoint hs hp) (fun p _ _ _ c hc => hT.cusp hc)
    (fun p q c d hc hd => hT.contact hc hd) hδ
  obtain ⟨η, hη, hnear⟩ := Metric.eventually_nhds_iff.1 (hT.eventually_isGenericOver hinner)
  -- a part of the family about the event that lies in all these intervals
  have hlen : 0 < b₀ - a₀ := sub_pos.2 hF.1
  set κ := min (min s (1 - s)) (min θ (min δ η) / (b₀ - a₀)) / 2
  have hκ : 0 < κ :=
    half_pos (lt_min (lt_min hs.1 (sub_pos.2 hs.2)) (div_pos (lt_min hθ (lt_min hδ hη)) hlen))
  have hκ₁ : 2 * κ ≤ min s (1 - s) := by
    simp only [κ]; linarith [min_le_left (min s (1 - s)) (min θ (min δ η) / (b₀ - a₀))]
  have hκ₂ : 2 * κ * (b₀ - a₀) ≤ min θ (min δ η) := by
    rw [← le_div_iff₀ hlen]
    simp only [κ]; linarith [min_le_right (min s (1 - s)) (min θ (min δ η) / (b₀ - a₀))]
  have hα : s - κ ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [min_le_left s (1 - s)], by linarith [hs.2]⟩
  have hβ : s + κ ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [hs.1], by linarith [min_le_right s (1 - s)]⟩
  set a₁ := a₀ + (s - κ) * (b₀ - a₀)
  set b₁ := a₀ + (s + κ) * (b₀ - a₀)
  have hF₁ : T.IsSliceFamily a₁ b₁ (F.subFamily hα hβ) := hF.subFamily hα hβ (by linarith)
  have hab₁ : a₁ < b₁ := hF₁.1
  have hmid : ∀ y, a₁ + y * (b₁ - a₁) = t + (2 * y - 1) * κ * (b₀ - a₀) := fun y => by
    simp only [a₁, b₁, htdef]; ring
  have hin : ∀ τ ∈ Icc a₁ b₁, |τ - t| < min θ (min δ η) := fun τ hτ => by
    have h : κ * (b₀ - a₀) < min θ (min δ η) := by nlinarith
    rw [abs_lt]
    constructor <;> simp only [a₁, b₁, mem_Icc] at hτ <;> simp only [htdef] <;> nlinarith
  have htime : ∀ τ ∈ Icc a₁ b₁, τ ∈ Ioo (0 : ℝ) 1 ∧ (τ ≠ t → T.IsGenericOver τ univ) :=
    fun τ hτ => hnear (by
      rw [Real.dist_eq]
      exact (hin τ hτ).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hcolumn : ∀ a b, a₁ ≤ a → a < t → t < b → b ≤ b₁ →
      T.IsColumn x r a b ∧ T.IsIsotopyWindow x r a b := fun a b ha hat htb hb => by
    have hsub : Icc a b ⊆ Icc a₁ b₁ := Icc_subset_Icc ha hb
    have hw := hwin a b (hat.trans htb)
      (fun τ hτ => Ioo_subset_Icc_self (htime τ (hsub hτ)).1) fun τ hτ => by
        obtain ⟨h₁, h₂⟩ := abs_lt.1 ((hin τ (hsub hτ)).trans_le (min_le_left _ _))
        exact ⟨by linarith, by linarith⟩
    refine ⟨hw.toIsWindow.isColumn
      ((htime a (hsub (left_mem_Icc.2 (by linarith)))).2 hat.ne)
      ((htime b (hsub (right_mem_Icc.2 (by linarith)))).2 htb.ne') fun τ hτ => ?_, hw⟩
    rcases eq_or_ne τ t with rfl | hne
    exacts [hgen, ((htime τ (hsub hτ)).2 hne).mono (subset_univ _)]
  have hta : a₁ < t ∧ t < b₁ := by
    constructor <;> simp only [a₁, b₁, htdef] <;> nlinarith [mul_pos hκ hlen]
  obtain ⟨hcol₁, -⟩ := hcolumn a₁ b₁ le_rfl hta.1 hta.2 le_rfl
  -- the part is in general position
  have hgp : (F.subFamily hα hβ).IsInGeneralPosition := fun y hy => by
    rcases eq_or_ne y (1 / 2) with rfl | hne
    · refine .inr ⟨by constructor <;> norm_num, ?_⟩
      have e : s - κ + (1 / 2) * (s + κ - (s - κ)) = s := by ring
      have hne' : s - κ ≠ s + κ := by linarith
      rcases hev with ⟨p, hp⟩ | ⟨p, q, hp⟩ | ⟨p, q, z, hp⟩ <;> rw [← e] at hp
      exacts [.inl ⟨p, hp.subFamily hα hβ hne'⟩, .inr (.inl ⟨p, q, hp.subFamily hα hβ hne'⟩),
        .inr (.inr ⟨p, q, z, hp.subFamily hα hβ hne'⟩)]
    · refine .inl ((hF₁.2 y hy).isGeneric ((htime _ ?_).2 fun h => hne ?_))
      · constructor <;> nlinarith [hy.1, hy.2]
      · rw [hmid, add_eq_left, mul_eq_zero, mul_eq_zero] at h
        rcases h with (h | h) | h <;> linarith
  obtain ⟨ε, hε, hmove⟩ := CurveFamily.exists_moveEquiv_near hgp (hF₁.crossesCleanly hcol₁)
    (hF₁.isCalmOutside hcol₁) hcol₁.radius_pos (σ := 1 / 2) ⟨by norm_num, by norm_num⟩
  set d := min ε 1 / 4
  have hd : 0 < d := div_pos (lt_min hε one_pos) four_pos
  have hd₁ : d ≤ 1 / 4 := by simp only [d]; linarith [min_le_right ε 1]
  have hdε : d < ε := by simp only [d]; linarith [min_le_left ε 1]
  have hα' : 1 / 2 - d ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hβ' : 1 / 2 + d ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  set a := a₁ + (1 / 2 - d) * (b₁ - a₁)
  set b := a₁ + (1 / 2 + d) * (b₁ - a₁)
  have hpos : 0 < d * (b₁ - a₁) := mul_pos hd (sub_pos.2 hab₁)
  have hhalf : t = a₁ + (1 / 2) * (b₁ - a₁) := by rw [hmid]; ring
  have hat : a < t := by simp only [a, hhalf]; nlinarith
  have htb : t < b := by simp only [b, hhalf]; nlinarith
  have ha₁ : a₁ ≤ a := by simp only [a]; nlinarith [hα'.1]
  have hb₁ : b ≤ b₁ := by simp only [b]; nlinarith [hβ'.2]
  obtain ⟨hcol, hw⟩ := hcolumn a b ha₁ hat htb hb₁
  have hsmall : ∀ τ ∈ Icc a₁ b₁, t - δ < τ ∧ τ < t + δ := fun τ hτ => by
    obtain ⟨h₁, h₂⟩ := abs_lt.1
      ((hin τ hτ).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    exact ⟨by linarith, by linarith⟩
  refine ⟨x, r, a, b, hrδ, (hsmall a ⟨ha₁, by linarith⟩).1, hat, htb,
    (hsmall b ⟨by linarith, hb₁⟩).2, hover, ⟨hcol, .inl ⟨rfl, hw⟩⟩, hw,
    fun {X Y} hX hY K => ?_⟩
  have hfill := K.isFilling K.discHole
  rw [K.region_hole_disc] at hfill
  have hfill' := K.isFilling' K.discHole
  rw [K.region_hole_disc, show (PictureHole.disc x r).map K.motion.planeMap = .disc x r by
    simp [PictureHole.map]] at hfill'
  let e : ℝ → Fin (K.numEnds K.discHole) → PictureEnd := fun y =>
    K.holeAt (a₁ + y * (b₁ - a₁)) K.discHole
  have htimes : ∀ y ∈ Icc (1 / 2 - d) (1 / 2 + d), a₁ + y * (b₁ - a₁) ∈ Icc a b := fun y hy => by
    have h := sub_pos.2 hab₁
    constructor <;> simp only [a, b] <;> nlinarith [hy.1, hy.2]
  have hea : e (1 / 2 - d) = K.hole K.discHole := congrFun K.holeAt_start _
  have heb : e (1 / 2 + d) = fun j => Prod.map K.motion.spaceMap id (K.hole K.discHole j) :=
    funext fun j => by
      show Prod.map (K.motion.spaceAt b) id _ = _
      rw [K.motion.spaceAt_end]
  refine hmove (1 / 2 - d) (1 / 2 + d) hα' hβ' (by linarith)
    (by rw [abs_lt]; constructor <;> linarith) (by rw [abs_lt]; constructor <;> linarith)
    ((hF₁.2 _ hα').isGeneric hcol.generic_start) ((hF₁.2 _ hβ').isGeneric hcol.generic_end) e
    (fun y hy hyI => K.isRimList_at hcol hX (htimes y hyI) (hF₁.2 y hy))
    (fun j => (K.motion.continuous_spaceAt _).comp_continuousOn (by fun_prop))
    (fun _ _ _ => rfl) (point := K.point K.discHole) (ends := K.ends K.discHole)
    (circle := K.innerCircle K.discHole) ?_ (point' := K.point' K.discHole)
    (ends' := K.ends' K.discHole) (circle' := K.innerCircle' K.discHole) ?_
  · rw [hea]
    exact ⟨hX.isPiece_congr (hF₁.2 _ hα') hfill.isPiece, hfill.isPositive_eq,
      hfill.isInward_eq⟩
  · rw [heb]
    exact ⟨hY.isPiece_congr (hF₁.2 _ hβ') hfill'.isPiece, hfill'.isPositive_eq,
      hfill'.isInward_eq⟩

end LinkCobordism

end Canon

end
