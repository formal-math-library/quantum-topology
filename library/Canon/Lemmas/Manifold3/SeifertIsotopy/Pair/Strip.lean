/-
Jordan curves in a closed strip and arcs that return to an edge of it.
-/
import Canon.Lemmas.Jordan.CellFilling
import Canon.Lemmas.Jordan.Ladder
import Canon.Lemmas.Jordan.TorusCoordinates

/-!
# Arcs that return to an edge of a strip

An arc of the strip `r ≤ im ≤ r + 1` that runs in the open strip between two points of one edge
bounds with the segment between them a cell, whose inside lies in the open strip and is on the
inner side of the segment. So two such cells are disjoint when the arcs and the segments are, and
an arc that starts in the segment ends in it and stays in the cell.

## Main definitions

* `Manifold3.SeifertIsotopy.levelSegment`, `openStrip`, `closedStrip`
* `Manifold3.SeifertIsotopy.IsStripReturn`: an arc that returns to an edge.

## Main results

* `Manifold3.SeifertIsotopy.inside_subset_openStrip`
* `Manifold3.SeifertIsotopy.IsStripReturn.disjoint_cell`
* `Manifold3.SeifertIsotopy.IsStripReturn.subset_cell_of_mem`
* `Manifold3.SeifertIsotopy.inside_image_of_injOn`: cells and a local homeomorphism.
-/

open Complex Set Filter Topology Metric Jordan

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The closed strip of height one above `r`. -/
def closedStrip (r : ℤ) : Set ℂ := {z | (r : ℝ) ≤ z.im ∧ z.im ≤ r + 1}

/-- The open strip of height one above `r`. -/
def openStrip (r : ℤ) : Set ℂ := {z | (r : ℝ) < z.im ∧ z.im < r + 1}

theorem openStrip_subset_closedStrip (r : ℤ) : openStrip r ⊆ closedStrip r :=
  fun _ h => ⟨h.1.le, h.2.le⟩

theorem interior_closedStrip (r : ℤ) : interior (closedStrip r) = openStrip r := by
  rw [show closedStrip r = im ⁻¹' Icc (r : ℝ) (r + 1) from rfl, Complex.interior_preimage_im,
    interior_Icc]
  rfl

theorem convex_openStrip (r : ℤ) : Convex ℝ (openStrip r) := by
  rw [show openStrip r = {z : ℂ | (r : ℝ) < z.im} ∩ {z | z.im < r + 1} from rfl]
  exact (convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)

/-- A Jordan curve in a closed strip encloses only points of the open strip. -/
theorem inside_subset_openStrip {J : Set ℂ} (hJ : IsJordanCurve J) {r : ℤ}
    (h : J ⊆ closedStrip r) : inside J ⊆ openStrip r := by
  rw [← interior_closedStrip]
  refine interior_maximal (fun z hz => ?_) hJ.isOpen_inside
  obtain ⟨R, hR⟩ := hJ.isCompact.isBounded.subset_closedBall (0 : ℂ)
  by_contra hzs
  -- a half plane off the strip leads far out
  have hout : ∀ S : Set ℂ, Convex ℝ S → z ∈ S → Disjoint S J → (∃ a ∈ S, R < ‖a‖) → False :=
    fun S hS hzS hSJ ⟨a, ha, haR⟩ => (disjoint_inside_outside J).le_bot
      ⟨hz, subset_outside_of_isPreconnected hS.isPreconnected hSJ ha
        (compl_closedBall_subset_outside hR (by simpa using haR)) hzS⟩
  rcases lt_or_ge z.im r with hlt | hge
  · refine hout _ (convex_halfSpace_im_lt (r : ℝ)) hlt
      (disjoint_left.2 fun w hw hwJ => (h hwJ).1.not_gt hw) ⟨⟨|R| + 1, z.im⟩, hlt, ?_⟩
    exact lt_of_lt_of_le (by linarith [le_abs_self R, le_abs_self (|R| + 1)]) (abs_re_le_norm _)
  · have hgt : (r : ℝ) + 1 < z.im := not_le.1 fun hle => hzs ⟨hge, hle⟩
    refine hout _ (convex_halfSpace_im_gt ((r : ℝ) + 1)) hgt
      (disjoint_left.2 fun w hw hwJ => (h hwJ).2.not_gt hw) ⟨⟨|R| + 1, z.im⟩, hgt, ?_⟩
    exact lt_of_lt_of_le (by linarith [le_abs_self R, le_abs_self (|R| + 1)]) (abs_re_le_norm _)

theorem cell_subset_closedStrip {J : Set ℂ} (hJ : IsJordanCurve J) {r : ℤ}
    (h : J ⊆ closedStrip r) : cell J ⊆ closedStrip r :=
  union_subset ((inside_subset_openStrip hJ h).trans (openStrip_subset_closedStrip r)) h

/-- A Jordan curve in the cell of another bounds a part of that cell. -/
theorem cell_subset_cell {J K : Set ℂ} (hJ : IsJordanCurve J) (hK : IsJordanCurve K)
    (h : K ⊆ cell J) : cell K ⊆ cell J := by
  obtain ⟨R, hR⟩ := (hJ.isCompact.union hK.isCompact).isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨a, ha⟩ := nonempty_compl_closedBall (0 : ℂ) R
  have hout : outside J ⊆ outside K := subset_outside_of_isPreconnected
    (isPreconnected_outside hJ.isCompact) ((disjoint_cell_outside J).symm.mono_right h)
    (compl_closedBall_subset_outside (subset_union_left.trans hR) ha)
    (compl_closedBall_subset_outside (subset_union_right.trans hR) ha)
  rintro x (hx | hx)
  · by_cases hxJ : x ∈ J
    · exact Or.inr hxJ
    rcases mem_inside_or_mem_outside hxJ with h' | h'
    · exact Or.inl h'
    · exact absurd (hout h') fun h'' => (disjoint_inside_outside K).le_bot ⟨hx, h''⟩
  · exact h hx

/-- The segment of the line of height `k` between the abscissae `a` and `b`. -/
def levelSegment (k a b : ℝ) : Set ℂ := (fun x : ℝ => (⟨x, k⟩ : ℂ)) '' Icc a b

theorem mem_levelSegment {k a b : ℝ} {z : ℂ} :
    z ∈ levelSegment k a b ↔ z.im = k ∧ a ≤ z.re ∧ z.re ≤ b := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨rfl, hx.1, hx.2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨z.re, ⟨h2, h3⟩, Complex.ext rfl h1.symm⟩

theorem isArc_levelSegment {k a b : ℝ} (hab : a < b) :
    IsArc (levelSegment k a b) ⟨a, k⟩ ⟨b, k⟩ :=
  IsArc.of_Icc hab (Complex.equivRealProdCLM.symm.continuous.comp
    (continuous_id.prodMk continuous_const)).continuousOn fun _ _ _ _ h => congrArg Complex.re h

/-- An arc that runs in the open strip from `(p, k)` to `(q, k)` on an edge `k` of it, `p < q`. -/
structure IsStripReturn (r : ℤ) (k : ℝ) (A : Set ℂ) (p q : ℝ) : Prop where
  /-- The arc joins the two points. -/
  isArc : IsArc A ⟨p, k⟩ ⟨q, k⟩
  /-- They are in order. -/
  lt : p < q
  /-- They lie on an edge. -/
  edge : k = r ∨ k = r + 1
  /-- In between the arc is inside the strip. -/
  subset : A ⊆ openStrip r ∪ {⟨p, k⟩, ⟨q, k⟩}

namespace IsStripReturn

variable {r : ℤ} {k : ℝ} {A : Set ℂ} {p q : ℝ} (h : IsStripReturn r k A p q)
include h

theorem not_mem_openStrip {z : ℂ} (hz : z.im = k) : z ∉ openStrip r := fun hs => by
  rcases h.edge with e | e <;> linarith [hs.1, hs.2]

theorem line_subset {z : ℂ} (hz : z.im = k) : z ∈ closedStrip r := by
  rcases h.edge with e | e <;> refine ⟨?_, ?_⟩ <;> linarith

theorem subset_closedStrip : A ⊆ closedStrip r := fun z hz => by
  rcases h.subset hz with hs | rfl | rfl
  exacts [openStrip_subset_closedStrip r hs, h.line_subset rfl, h.line_subset rfl]

/-- The curve of a returning arc. -/
theorem isJordanCurve : IsJordanCurve (A ∪ levelSegment k p q) := by
  refine h.isArc.isJordanCurve_union (isArc_levelSegment h.lt).symm (Subset.antisymm ?_ ?_)
  · rintro z ⟨hzA, hzS⟩
    exact (h.subset hzA).resolve_left (h.not_mem_openStrip (mem_levelSegment.1 hzS).1)
  · rintro z (rfl | rfl)
    exacts [⟨h.isArc.left_mem, mem_levelSegment.2 ⟨rfl, le_rfl, h.lt.le⟩⟩,
      ⟨h.isArc.right_mem, mem_levelSegment.2 ⟨rfl, h.lt.le, le_rfl⟩⟩]

theorem curve_subset_closedStrip : A ∪ levelSegment k p q ⊆ closedStrip r :=
  union_subset h.subset_closedStrip fun _ hz => h.line_subset (mem_levelSegment.1 hz).1

theorem inside_subset : inside (A ∪ levelSegment k p q) ⊆ openStrip r :=
  inside_subset_openStrip h.isJordanCurve h.curve_subset_closedStrip

/-- Of the boundary of the strip the cell contains the segment only. -/
theorem mem_segment_of_mem_cell {z : ℂ} (hz : z ∈ cell (A ∪ levelSegment k p q))
    (hs : z ∉ openStrip r) : z ∈ levelSegment k p q := by
  rcases hz with hi | hA | hS
  · exact absurd (h.inside_subset hi) hs
  · rcases (h.subset hA).resolve_left hs with rfl | rfl
    exacts [mem_levelSegment.2 ⟨rfl, le_rfl, h.lt.le⟩, mem_levelSegment.2 ⟨rfl, h.lt.le, le_rfl⟩]
  · exact hS

/-- Beside the open segment the strip is inside the cell. -/
theorem eventually_mem_inside {x : ℝ} (hx : x ∈ Ioo p q) :
    ∀ᶠ z in 𝓝 (⟨x, k⟩ : ℂ), z ∈ openStrip r → z ∈ inside (A ∪ levelSegment k p q) := by
  have hxA : (⟨x, k⟩ : ℂ) ∉ A := fun hm => by
    rcases (h.subset hm).resolve_left (h.not_mem_openStrip rfl) with e | e
    · exact hx.1.ne' (congrArg Complex.re e)
    · exact hx.2.ne (congrArg Complex.re e)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 h.isArc.isCompact.isClosed.isOpen_compl _ hxA
  refine Metric.eventually_nhds_iff_ball.2 ⟨ε, hε, fun z hz hzs => ?_⟩
  set J := A ∪ levelSegment k p q
  have hd : Disjoint (ball (⟨x, k⟩ : ℂ) ε ∩ openStrip r) J :=
    disjoint_left.2 fun w hw hwJ => hwJ.elim (hball hw.1)
      fun hwS => h.not_mem_openStrip (mem_levelSegment.1 hwS).1 hw.2
  have hmem : (⟨x, k⟩ : ℂ) ∈ closure (inside J) := by
    rw [h.isJordanCurve.closure_inside]
    exact Or.inr (Or.inr (mem_levelSegment.2 ⟨rfl, hx.1.le, hx.2.le⟩))
  obtain ⟨w, hwb, hwi⟩ := mem_closure_iff.1 hmem _ isOpen_ball (mem_ball_self hε)
  exact subset_inside_of_isPreconnected (((convex_ball _ _).inter (convex_openStrip r)).isPreconnected)
    hd (a := w) ⟨hwb, h.inside_subset hwi⟩ hwi ⟨hz, hzs⟩

/-- **An arc that starts in the segment stays in the cell**, and ends in the segment. -/
theorem subset_cell_of_mem {B : Set ℂ} {b : ℂ} {x : ℝ} (hx : x ∈ Ioo p q)
    (hB : IsArc B ⟨x, k⟩ b) (hBs : B ⊆ openStrip r ∪ {⟨x, k⟩, b}) (hb : b ∉ openStrip r)
    (hd : Disjoint A B) : B ⊆ cell (A ∪ levelSegment k p q) ∧ b ∈ levelSegment k p q := by
  set J := A ∪ levelSegment k p q
  have hends : ∀ z ∈ B, z ∈ ({⟨x, k⟩, b} : Set ℂ) ∨ z ∈ openStrip r := fun z hz => (hBs hz).symm
  have hmid : B \ {⟨x, k⟩, b} ⊆ openStrip r := fun z hz => (hends z hz.1).resolve_left hz.2
  have hdJ : Disjoint (B \ {⟨x, k⟩, b}) J := disjoint_left.2 fun z hz hzJ => hzJ.elim
    (fun hzA => hd.le_bot ⟨hzA, hz.1⟩)
    fun hzS => h.not_mem_openStrip (mem_levelSegment.1 hzS).1 (hmid hz)
  obtain ⟨w, hw, hwB⟩ := mem_closure_iff_nhds.1 hB.left_mem_closure_diff _
    (h.eventually_mem_inside hx)
  have hsub : B \ {⟨x, k⟩, b} ⊆ inside J := subset_inside_of_isPreconnected
    hB.isPreconnected_diff hdJ hwB (hw (hmid hwB))
  have hbJ : b ∈ cell J := by
    rw [h.isJordanCurve.cell_eq_closure]
    exact closure_mono hsub hB.right_mem_closure_diff
  refine ⟨fun z hz => ?_, h.mem_segment_of_mem_cell hbJ hb⟩
  by_cases hz' : z ∈ ({⟨x, k⟩, b} : Set ℂ)
  · rcases hz' with rfl | rfl
    exacts [Or.inr (Or.inr (mem_levelSegment.2 ⟨rfl, hx.1.le, hx.2.le⟩)), hbJ]
  · exact Or.inl (hsub ⟨hz, hz'⟩)

/-- The end points of a return in the segment of another: its cell is a part of the other's. -/
theorem cell_subset {B : Set ℂ} {p' q' : ℝ} (h' : IsStripReturn r k B p' q')
    (hd : Disjoint A B) (hm : p' ∈ Ioo p q ∨ q' ∈ Ioo p q) :
    cell (B ∪ levelSegment k p' q') ⊆ cell (A ∪ levelSegment k p q) ∧ p ≤ p' ∧ q' ≤ q := by
  have main : B ⊆ cell (A ∪ levelSegment k p q) ∧ p ≤ p' ∧ q' ≤ q := by
    rcases hm with hp | hq
    · obtain ⟨h1, h2⟩ := h.subset_cell_of_mem hp h'.isArc h'.subset
        (h'.not_mem_openStrip rfl) hd
      exact ⟨h1, hp.1.le, (mem_levelSegment.1 h2).2.2⟩
    · obtain ⟨h1, h2⟩ := h.subset_cell_of_mem hq h'.isArc.symm
        (h'.subset.trans (by rw [pair_comm])) (h'.not_mem_openStrip rfl) hd
      exact ⟨h1, (mem_levelSegment.1 h2).2.1, hq.2.le⟩
  refine ⟨cell_subset_cell h.isJordanCurve h'.isJordanCurve
    (union_subset main.1 fun z hz => ?_), main.2⟩
  obtain ⟨h1, h2, h3⟩ := mem_levelSegment.1 hz
  exact Or.inr (Or.inr (mem_levelSegment.2 ⟨h1, main.2.1.trans h2, h3.trans main.2.2⟩))

/-- **Disjoint returns have disjoint cells.** -/
theorem disjoint_cell {B : Set ℂ} {k' p' q' : ℝ} (h' : IsStripReturn r k' B p' q')
    (hd : Disjoint A B) (hs : Disjoint (levelSegment k p q) (levelSegment k' p' q')) :
    Disjoint (cell (A ∪ levelSegment k p q)) (cell (B ∪ levelSegment k' p' q')) := by
  have aux : ∀ {A B : Set ℂ} {k k' p q p' q' : ℝ}, IsStripReturn r k A p q →
      IsStripReturn r k' B p' q' → Disjoint A B →
      Disjoint (levelSegment k p q) (levelSegment k' p' q') →
      Disjoint (A ∪ levelSegment k p q) (cell (B ∪ levelSegment k' p' q')) := by
    intro A B k k' p q p' q' hA hB hd hs
    set K := B ∪ levelSegment k' p' q'
    have hseg : Disjoint (levelSegment k p q) (cell K) := disjoint_left.2 fun z hz hzK =>
      hs.le_bot ⟨hz, hB.mem_segment_of_mem_cell hzK (hA.not_mem_openStrip (mem_levelSegment.1 hz).1)⟩
    refine disjoint_union_left.2 ⟨disjoint_left.2 fun z hzA hzK => ?_, hseg⟩
    by_cases hz' : z ∈ ({⟨p, k⟩, ⟨q, k⟩} : Set ℂ)
    · refine hseg.le_bot ⟨?_, hzK⟩
      rcases hz' with rfl | rfl
      exacts [mem_levelSegment.2 ⟨rfl, le_rfl, hA.lt.le⟩, mem_levelSegment.2 ⟨rfl, hA.lt.le, le_rfl⟩]
    have hdK : Disjoint (A \ {⟨p, k⟩, ⟨q, k⟩}) K := disjoint_left.2 fun w hw hwK => hwK.elim
      (fun hwB => hd.le_bot ⟨hw.1, hwB⟩)
      fun hwS => hB.not_mem_openStrip (mem_levelSegment.1 hwS).1 ((hA.subset hw.1).resolve_right hw.2)
    have hzi : z ∈ inside K := hzK.resolve_right fun hw => hdK.le_bot ⟨⟨hzA, hz'⟩, hw⟩
    have hsub := subset_inside_of_isPreconnected hA.isArc.isPreconnected_diff hdK ⟨hzA, hz'⟩ hzi
    refine disjoint_left.1 hseg (mem_levelSegment.2
      ⟨rfl, le_rfl, hA.lt.le⟩ : (⟨p, k⟩ : ℂ) ∈ levelSegment k p q) ?_
    rw [hB.isJordanCurve.cell_eq_closure]
    exact closure_mono hsub hA.isArc.left_mem_closure_diff
  exact h.isJordanCurve.disjoint_cell h'.isJordanCurve (aux h h' hd hs) (aux h' h hd.symm hs.symm)

/-- The return moved along the strip or to another strip. -/
theorem translate (a : ℝ) (m : ℤ) :
    IsStripReturn (r + m) (k + m) ((fun z => z + (⟨a, m⟩ : ℂ)) '' A) (p + a) (q + a) := by
  have e : ∀ x : ℝ, (⟨x, k⟩ : ℂ) + ⟨a, m⟩ = ⟨x + a, k + m⟩ := fun x => Complex.ext rfl rfl
  obtain ⟨γ, hc, hi, hA, h0, h1⟩ := h.isArc
  let c : ℂ := ⟨a, m⟩
  refine ⟨⟨fun t => γ t + c, ContinuousOn.add (g := fun _ => c) hc continuousOn_const,
    fun s hs t ht hst => hi hs ht (add_right_cancel hst), by rw [← hA, image_image],
    by simp only [c, h0, e], by simp only [c, h1, e]⟩,
    by linarith [h.lt], ?_, ?_⟩
  · rcases h.edge with e' | e'
    · exact Or.inl (by push_cast; linarith)
    · exact Or.inr (by push_cast; linarith)
  · rintro _ ⟨z, hz, rfl⟩
    rcases h.subset hz with hs | rfl | rfl
    · exact Or.inl ⟨by simp; linarith [hs.1], by simp; linarith [hs.2]⟩
    · exact Or.inr (Or.inl (e p))
    · exact Or.inr (Or.inr (e q))

end IsStripReturn

/-- **Cells and a map injective on one.** An open continuous map that is injective on the cell of
a Jordan curve maps the inside onto the inside of the image curve. -/
theorem inside_image_of_injOn {f : ℂ → ℂ} (hf : Continuous f) (hfo : IsOpenMap f) {J : Set ℂ}
    (hJ : IsJordanCurve J) (hi : InjOn f (cell J)) :
    IsJordanCurve (f '' J) ∧ inside (f '' J) = f '' inside J := by
  have hJ' : IsJordanCurve (f '' J) := by
    obtain ⟨γ, hγ, hγi, rfl⟩ := hJ
    exact ⟨f ∘ γ, hf.comp hγ, fun a b hab => hγi (hi (subset_cell _ (mem_range_self a))
      (subset_cell _ (mem_range_self b)) hab), range_comp f γ⟩
  refine ⟨hJ', ?_⟩
  have hdisj : Disjoint (f '' inside J) (f '' J) := by
    rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    obtain rfl := hi (subset_cell J hy) (inside_subset_cell J hx) hyx
    exact (disjoint_inside J).le_bot ⟨hx, hy⟩
  have hconn : IsPreconnected (f '' inside J) :=
    hJ.isConnected_inside.isPreconnected.image f hf.continuousOn
  have hbdd : Bornology.IsBounded (f '' inside J) :=
    (hJ.isCompact_cell.image hf).isBounded.subset (image_mono (inside_subset_cell J))
  have hcl : closure (f '' inside J) ⊆ f '' inside J ∪ f '' J := by
    rw [← image_union]
    exact closure_minimal (image_mono (inside_subset_cell J)) (hJ.isCompact_cell.image hf).isClosed
  -- the image is a component of the complement
  obtain ⟨a, ha⟩ := hJ.isConnected_inside.nonempty
  have hcomp : ∀ {S : Set ℂ}, IsPreconnected S → f a ∈ S → Disjoint S (f '' J) →
      S ⊆ f '' inside J := fun {S} hS haS hSJ => by
    refine hS.subset_of_closure_inter_subset (hfo _ hJ.isOpen_inside)
      ⟨f a, haS, mem_image_of_mem f ha⟩ ?_
    rintro y ⟨hy, hyS⟩
    exact (hcl hy).resolve_right fun h' => hSJ.le_bot ⟨hyS, h'⟩
  have hafJ : f a ∉ f '' J := fun h' => hdisj.le_bot ⟨mem_image_of_mem f ha, h'⟩
  have hai : f a ∈ inside (f '' J) := ⟨hafJ, hbdd.subset (hcomp isPreconnected_connectedComponentIn
    (mem_connectedComponentIn hafJ) (disjoint_left.2 fun _ h1 h2 =>
      connectedComponentIn_subset _ _ h1 h2))⟩
  exact Subset.antisymm
    (hcomp hJ'.isConnected_inside.isPreconnected hai (disjoint_inside _))
    (subset_inside_of_isPreconnected hconn hdisj (mem_image_of_mem f ha) hai)

end Manifold3.SeifertIsotopy

end
