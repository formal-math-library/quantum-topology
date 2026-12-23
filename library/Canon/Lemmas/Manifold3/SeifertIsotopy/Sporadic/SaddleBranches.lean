/-
The four branches at a saddle through which a returning arc splits into spanning ones.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Transition.Pairing
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.StripTransport

/-!
# The branches at a saddle

Let an arc of the level pushed up through a saddle box return to its edge, while the arcs of the
level pushed down all span.  Then four branches of the critical level leave one box for the edges:
the two arcs pushed down through the box go from the two ends of the returning arc to the other
edge, where another returning arc joins their ends.

## Main definitions

* `Manifold3.SeifertIsotopy.IsBranch`
* `Manifold3.SeifertIsotopy.IsSplit`

## Main results

* `Manifold3.SeifertIsotopy.exists_isSplit`
* `Manifold3.SeifertIsotopy.IsSplit.not_touches`
-/

open Set Function Filter Topology
open scoped ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

variable {g : ℝ × ℝ → ℝ} {t₀ t₁ d ε c α β α' β' i j : ℝ} {z₀ : ℝ × ℝ} {m : ℤ}
  {e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)} {w w' u u' : ℝ → ℝ × ℝ}

/-- The branch from the point `p` of an edge to the exit of signs `i`, `j` of the `m`-th box, on
the arcs `w` and `u`. -/
def IsBranch (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (d : ℝ) (p : ℝ × ℝ) (i j : ℝ) (m : ℤ)
    (w u : ℝ → ℝ × ℝ) : Prop :=
  ∃ P : Set (ℝ × ℝ), IsSimplyConnected P ∧ p ∈ P ∧ boxCorner e d i j m ∈ P ∧
    P ⊆ w '' Icc (-1) 1 ∧ P ⊆ u '' Icc (-1) 1

/-- The returning arcs `w`, `w'` of the level pushed up, from `α` to `β` on the edge `c` and from
`α'` to `β'` on the other, split at the `m`-th box into the spanning arcs `u`, `u'` of the level
pushed down. -/
structure IsSplit (g : ℝ × ℝ → ℝ) (z₀ : ℝ × ℝ) (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    (d ε c α β α' β' i j : ℝ) (m : ℤ) (w w' u u' : ℝ → ℝ × ℝ) : Prop where
  fst : |i| = 1
  snd : |j| = 1
  up : IsBandArc (boxPush g z₀ e d ε (g z₀)) 0 w
  up' : IsBandArc (boxPush g z₀ e d ε (g z₀)) 0 w'
  down : IsBandArc (boxPush g z₀ e d (-ε) (g z₀)) 0 u
  down' : IsBandArc (boxPush g z₀ e d (-ε) (g z₀)) 0 u'
  up_ends : w (-1) = (c, α) ∧ w 1 = (c, β)
  up_ends' : w' (-1) = (-c, α') ∧ w' 1 = (-c, β')
  down_ends : u (-1) = (c, α) ∧ u 1 = (-c, α')
  down_ends' : u' (-1) = (c, β) ∧ u' 1 = (-c, β')
  left : IsBranch e d (c, α) i j m w u
  left' : IsBranch e d (c, β) (-i) j m w u'
  right : IsBranch e d (-c, α') i (-j) m w' u
  right' : IsBranch e d (-c, β') (-i) (-j) m w' u'

/-- The branch up to the first exit of an arc is on every arc of a pushed level through it. -/
theorem isBranch_of_isExit (hS : IsPushedSaddle g t₀ t₁ z₀ e d ε) {δ : ℝ}
    (hw : IsBandArc (boxPush g z₀ e d δ (g z₀)) 0 w) {s : ℝ} (hx : IsExit z₀ e d w s i j m)
    {η η' : ℝ} {W U : ℝ → ℝ × ℝ} (hreg : IsRegularLevel (boxPush g z₀ e d η (g z₀)) 0)
    (hreg' : IsRegularLevel (boxPush g z₀ e d η' (g z₀)) 0)
    (hW : IsBandArc (boxPush g z₀ e d η (g z₀)) 0 W)
    (hU : IsBandArc (boxPush g z₀ e d η' (g z₀)) 0 U)
    (hWm : w (-1) ∈ W '' Icc (-1) 1) (hUm : w (-1) ∈ U '' Icc (-1) 1) :
    IsBranch e d (w (-1)) i j m W U := by
  have hrim : sqRadius (e (nearest z₀ (w s))) = 2 * d ^ 2 := by
    rw [hx.eq]
    exact (hS.box.corner_spec hx.fst hx.snd m).2.2.2
  have hle : (-1 : ℝ) ≤ s := hx.time.1.le
  have hmem : w (-1) ∈ w '' Icc (-1) s := mem_image_of_mem w (left_mem_Icc.2 hle)
  refine ⟨w '' Icc (-1) s, isSimplyConnected_image_Icc hle hw.smooth.continuous.continuousOn
    fun y hy r hr he => (hw.injOn y ⟨hy.1, hy.2.trans hx.time.2.le⟩ r
      ⟨hr.1, hr.2.trans hx.time.2.le⟩ 0 (by simp [he, Prod.mk_zero_zero])).1, hmem,
    hx.eq ▸ mem_image_of_mem w (right_mem_Icc.2 hle), ?_, ?_⟩
  · obtain ⟨hP, hsub⟩ := hS.box.piece_level hw hx.time hrim hx.before η
    exact hW.subset_image hreg hP hsub ⟨_, hmem, hWm⟩
  · obtain ⟨hP, hsub⟩ := hS.box.piece_level hw hx.time hrim hx.before η'
    exact hU.subset_image hreg' hP hsub ⟨_, hmem, hUm⟩

/-- A corner in an arc lies in the box. -/
theorem touches_of_corner_mem (hS : IsPushedSaddle g t₀ t₁ z₀ e d ε) (hi : |i| = 1) (hj : |j| = 1)
    (h : boxCorner e d i j m ∈ u '' Icc (-1) 1) : Touches z₀ e d u := by
  obtain ⟨y, hy, he⟩ := h
  obtain ⟨hs, hn, -, hr⟩ := hS.box.corner_spec hi hj m
  exact ⟨y, hy, by rw [he]; exact ⟨hn.symm ▸ hs, hr.le⟩⟩

/-- The split seen from the other edge. -/
theorem IsSplit.swap (h : IsSplit g z₀ e d ε c α β α' β' i j m w w' u u') :
    IsSplit g z₀ e d ε (-c) α' β' α β i (-j) m w' w (fun y => u (-y)) fun y => u' (-y) := by
  have himage : ∀ v : ℝ → ℝ × ℝ, (fun y => v (-y)) '' Icc (-1) 1 = v '' Icc (-1) 1 := fun v => by
    rw [show (fun y => v (-y)) = v ∘ Neg.neg from rfl, image_comp, image_neg_Icc, neg_neg]
  have hbr : ∀ p i j w v, IsBranch e d p i j m w v →
      IsBranch e d p i j m w fun y => v (-y) := fun p i j w v ⟨P, h1, h2, h3, h4, h5⟩ =>
    ⟨P, h1, h2, h3, h4, by rwa [himage v]⟩
  exact
    { fst := h.fst
      snd := (abs_neg j).trans h.snd
      up := h.up'
      up' := h.up
      down := h.down.reverse
      down' := h.down'.reverse
      up_ends := h.up_ends'
      up_ends' := by simpa using h.up_ends
      down_ends := by simpa using h.down_ends.symm
      down_ends' := by simpa using h.down_ends'.symm
      left := hbr _ _ _ _ _ h.right
      left' := hbr _ _ _ _ _ h.right'
      right := by simpa using hbr _ _ _ _ _ h.left
      right' := by simpa using hbr _ _ _ _ _ h.left' }

/-- **A returning arc through the box splits into two spanning arcs** when all arcs of the level
pushed down span. -/
theorem exists_isSplit (hS : IsPushedSaddle g t₀ t₁ z₀ e d ε)
    (hspan : ∀ v, IsBandArc (boxPush g z₀ e d (-ε) (g z₀)) 0 v → (v (-1)).1 ≠ (v 1).1)
    (hw : IsBandArc (boxPush g z₀ e d ε (g z₀)) 0 w) (hwa : w (-1) = (c, α)) (hwb : w 1 = (c, β))
    (hne : ∀ n : ℤ, β ≠ α + n) :
    ∃ α' β' i j m w' u u', IsSplit g z₀ e d ε c α β α' β' i j m w w' u u' := by
  have hc : |c| = 1 := by simpa [hwa] using hw.start
  have hc0 : c ≠ 0 := fun h => by simp [h] at hc
  have hcc : c ≠ -c := fun h => hc0 (by linarith)
  have htw : Touches z₀ e d w := by
    by_contra hnt
    exact hspan w (hS.box.isBandArc_of_not_touches hw hnt (-ε)) (by rw [hwa, hwb])
  obtain ⟨s, i, j, m, hx⟩ := hS.exists_exit hw htw
  obtain ⟨q, iB, jB, kB, hy⟩ := hS.exists_exit hw.reverse (touches_reverse htw)
  have hI1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
  have hI2 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
  have hzero : ∀ z : ℝ × ℝ, z ∈ w '' Icc (-1) 1 → |z.1| = 1 →
      boxPush g z₀ e d (-ε) (g z₀) z = 0 := by
    rintro _ ⟨y, hy, rfl⟩ he
    have := hw.level y hy
    simpa [boxPush, hS.box.boxBump_edge he] using this
  obtain ⟨u, hu, hua⟩ := exists_isBandArc hS.regular_neg hw.start
    (hzero _ (mem_image_of_mem w hI1) hw.start)
  obtain ⟨u', hu', hu'a⟩ := exists_isBandArc hS.regular_neg hw.finish
    (hzero _ (mem_image_of_mem w hI2) hw.finish)
  have hfar : ∀ v : ℝ → ℝ × ℝ, IsBandArc (boxPush g z₀ e d (-ε) (g z₀)) 0 v → (v (-1)).1 = c →
      (v 1).1 = -c := fun v hv h => by
    rcases (abs_eq zero_le_one).1 hv.finish with h1 | h1 <;>
      rcases (abs_eq zero_le_one).1 hc with h2 | h2 <;> rw [h1, h2]
    · exact absurd (h.trans (h2.trans h1.symm)) (hspan v hv)
    · norm_num
    · exact absurd (h.trans (h2.trans h1.symm)) (hspan v hv)
  obtain ⟨α', hα'⟩ : ∃ α', u 1 = (-c, α') :=
    ⟨(u 1).2, Prod.ext (hfar u hu (by rw [hua, hwa])) rfl⟩
  obtain ⟨β', hβ'⟩ : ∃ β', u' 1 = (-c, β') :=
    ⟨(u' 1).2, Prod.ext (hfar u' hu' (by rw [hu'a, hwb])) rfl⟩
  rw [hwa] at hua
  rw [hwb] at hu'a
  have hcw : boxCorner e d i j m ∈ w '' Icc (-1) 1 := ⟨s, Ioo_subset_Icc_self hx.time, hx.eq⟩
  have hbw : boxCorner e d iB jB kB ∈ w '' Icc (-1) 1 :=
    ⟨-q, ⟨by linarith [hy.time.2], by linarith [hy.time.1]⟩, hy.eq⟩
  have hcu : boxCorner e d i j m ∈ u '' Icc (-1) 1 :=
    (hS.exit_mem_iff hw hx hS.regular_neg hu).2 (Or.inl (hwa.trans hua.symm))
  have hbu : boxCorner e d iB jB kB ∈ u' '' Icc (-1) 1 :=
    (hS.exit_mem_iff hw.reverse hy hS.regular_neg hu').2
      (Or.inl (by simp only [neg_neg]; exact hwb.trans hu'a.symm))
  obtain ⟨q₁, i₁, j₁, k₁, hz⟩ := hS.exists_exit_neg hu.reverse
    (touches_reverse (touches_of_corner_mem hS hx.fst hx.snd hcu))
  obtain ⟨q₂, i₂, j₂, k₂, hz'⟩ := hS.exists_exit_neg hu'.reverse
    (touches_reverse (touches_of_corner_mem hS hy.fst hy.snd hbu))
  have hzu : boxCorner e d i₁ j₁ k₁ ∈ u '' Icc (-1) 1 :=
    ⟨-q₁, ⟨by linarith [hz.time.2], by linarith [hz.time.1]⟩, hz.eq⟩
  have hzu' : boxCorner e d i₂ j₂ k₂ ∈ u' '' Icc (-1) 1 :=
    ⟨-q₂, ⟨by linarith [hz'.time.2], by linarith [hz'.time.1]⟩, hz'.eq⟩
  have hedges : ∀ (x y : ℝ) (n : ℤ), ((c, x) : ℝ × ℝ) ≠ (-c, y) + (0, (n : ℝ)) ∧
      ((-c, x) : ℝ × ℝ) ≠ (c, y) + (0, (n : ℝ)) := fun x y n => by
    constructor <;> intro h <;> have h1 := congrArg Prod.fst h <;>
      simp only [Prod.fst_add, add_zero] at h1
    exacts [hcc h1, hcc h1.symm]
  have hαβ : ∀ n : ℤ, ((c, β) : ℝ × ℝ) ≠ (c, α) + (0, (n : ℝ)) ∧
      ((c, α) : ℝ × ℝ) ≠ (c, β) + (0, (n : ℝ)) := fun n => by
    constructor <;> intro h <;> have h1 := congrArg Prod.snd h <;>
      simp only [Prod.snd_add] at h1
    exacts [hne n h1, hne (-n) (by push_cast; linarith)]
  -- the signs
  have e₁ : j₁ = -j := hS.snd_eq_neg hw hx.fst hx.snd hcw hu.reverse hz fun n => by
    simp only [neg_neg, hwa, hwb, hα']
    exact ⟨(hedges α α' n).1, (hedges β α' n).1⟩
  have e₂ : j₁ = -jB := hS.snd_eq_neg hw hy.fst hy.snd hbw hu.reverse hz fun n => by
    simp only [neg_neg, hwa, hwb, hα']
    exact ⟨(hedges α α' n).1, (hedges β α' n).1⟩
  have e₃ : iB = -i := hS.fst_eq_neg hu hx.fst hx.snd hcu hw.reverse hy fun n => by
    simp only [neg_neg, hua, hwb, hα']
    exact ⟨(hαβ n).2, (hedges α' β n).2⟩
  have e₄ : iB = -i₁ := hS.fst_eq_neg hu hz.fst hz.snd hzu hw.reverse hy fun n => by
    simp only [neg_neg, hua, hwb, hα']
    exact ⟨(hαβ n).2, (hedges α' β n).2⟩
  have e₅ : i = -i₂ := hS.fst_eq_neg hu' hz'.fst hz'.snd hzu' hw hx fun n => by
    simp only [hu'a, hwa, hβ']
    exact ⟨(hαβ n).1, (hedges β' α n).2⟩
  have e₆ : j₂ = -j := hS.snd_eq_neg hw hx.fst hx.snd hcw hu'.reverse hz' fun n => by
    simp only [neg_neg, hwa, hwb, hβ']
    exact ⟨(hedges α β' n).1, (hedges β β' n).1⟩
  obtain rfl : jB = j := neg_inj.1 (e₂.symm.trans e₁)
  obtain rfl : i₁ = i := neg_inj.1 (e₄.symm.trans e₃)
  obtain rfl : kB = m := eq_of_corner_mem hw hbw
    (hS.partner_mem hw hx.fst hy.fst hy.snd hcw)
  obtain rfl : k₁ = kB := eq_of_corner_mem hu hzu
    (hS.partner_mem_neg hu hx.fst hx.snd hz.snd hcu)
  obtain rfl : i₂ = iB := by linarith
  obtain rfl : k₂ = k₁ := eq_of_corner_mem hu' hzu'
    (hS.partner_mem_neg hu' hy.fst hy.snd hz'.snd hbu)
  subst e₁ e₆
  obtain rfl : i₂ = -i₁ := e₃
  -- the returning arc of the other edge
  have hmem : ∀ {z : ℝ × ℝ}, z ∈ u '' Icc (-1) 1 ∨ z ∈ u' '' Icc (-1) 1 → |z.1| = 1 →
      boxPush g z₀ e d ε (g z₀) z = 0 := by
    rintro z (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) he
    · simpa [boxPush, hS.box.boxBump_edge he] using hu.level y hy
    · simpa [boxPush, hS.box.boxBump_edge he] using hu'.level y hy
  obtain ⟨w', hw', hw'a⟩ := exists_isBandArc hS.regular hu.finish
    (hmem (Or.inl (mem_image_of_mem u hI2)) hu.finish)
  have hBr : IsBranch e d (u 1) i₁ (-jB) k₂ w' u := by
    have := isBranch_of_isExit hS hu.reverse hz hS.regular hS.regular_neg hw' hu
      (by simp only [neg_neg]; rw [← hw'a]; exact mem_image_of_mem w' hI1)
      (by simp only [neg_neg]; exact mem_image_of_mem u hI2)
    simpa using this
  have hcw' : boxCorner e d i₁ (-jB) k₂ ∈ w' '' Icc (-1) 1 := by
    obtain ⟨P, -, -, h3, h4, -⟩ := hBr
    exact h4 h3
  have hend : w' 1 = (-c, β') := by
    have hmem' : boxCorner e d (-i₁) (-jB) k₂ ∈ w' '' Icc (-1) 1 :=
      hS.partner_mem hw' hx.fst hy.fst hz.snd hcw'
    rcases (hS.exit_mem_iff hu'.reverse hz' hS.regular hw').1 hmem' with h | h
    · exfalso
      simp only [neg_neg, hw'a] at h
      obtain ⟨x, hx', hxe⟩ := (image_eq_of_meet hS.regular_neg hu' hu hI2 hI2 h).le
        (mem_image_of_mem u' hI1)
      rcases eq_end hu hx' (by rw [hxe, hu'a]; exact hc) with rfl | rfl
      · rw [hua, hu'a] at hxe
        exact hne 0 (by simpa using (congrArg Prod.snd hxe).symm)
      · rw [hα', hu'a] at hxe
        exact hcc (congrArg Prod.fst hxe).symm
    · simp only [neg_neg] at h
      rw [← h, hβ']
  refine ⟨α', β', i₁, jB, k₂, w', u, u',
    ⟨hx.fst, hx.snd, hw, hw', hu, hu', ⟨hwa, hwb⟩, ⟨hw'a.trans hα', hend⟩, ⟨hua, hα'⟩,
      ⟨hu'a, hβ'⟩, ?_, ?_, hα' ▸ hBr, ?_⟩⟩
  · exact hwa ▸ isBranch_of_isExit hS hw hx hS.regular hS.regular_neg hw hu
      (mem_image_of_mem w hI1) (by rw [hwa, ← hua]; exact mem_image_of_mem u hI1)
  · have := isBranch_of_isExit hS hw.reverse hy hS.regular hS.regular_neg hw hu'
      (by simpa using mem_image_of_mem w hI2)
      (by simp only [neg_neg]; rw [hwb, ← hu'a]; exact mem_image_of_mem u' hI1)
    simpa [hwb] using this
  · have := isBranch_of_isExit hS hu'.reverse hz' hS.regular hS.regular_neg hw' hu'
      (by simp only [neg_neg]; rw [hβ', ← hend]; exact mem_image_of_mem w' hI2)
      (by simp only [neg_neg]; exact mem_image_of_mem u' hI2)
    simpa [hβ'] using this

/-- **Only the arcs through the four branches meet the box.** -/
theorem IsSplit.not_touches (h : IsSplit g z₀ e d ε c α β α' β' i j m w w' u u')
    (hS : IsPushedSaddle g t₀ t₁ z₀ e d ε) {v : ℝ → ℝ × ℝ}
    (hv : IsBandArc (boxPush g z₀ e d (-ε) (g z₀)) 0 v)
    (hne : ∀ n : ℤ, ∀ p ∈ [u (-1), u 1, u' (-1), u' 1], v (-1) + (0, (n : ℝ)) ≠ p) :
    ¬Touches z₀ e d v := fun ht => by
  obtain ⟨s, i', j', k', hx⟩ := hS.exists_exit_neg hv ht
  have hper : ∀ z, boxPush g z₀ e d (-ε) (g z₀) (z + (0, 1)) = boxPush g z₀ e d (-ε) (g z₀) z :=
    fun z => by
      have := boxBump_add_int z₀ e d z 1
      simp only [Int.cast_one] at this
      simp only [boxPush, hS.period, this]
  have hx' := hx.add_int (m - k')
  rw [add_sub_cancel] at hx'
  have hv' := hv.add_int hper (m - k')
  have hcorner : ∀ {p : ℝ × ℝ} {i j w} {u : ℝ → ℝ × ℝ}, IsBranch e d p i j m w u →
      boxCorner e d i j m ∈ u '' Icc (-1) 1 := fun {p i j w u} ⟨P, _, _, h3, _, h5⟩ => h5 h3
  have key : boxCorner e d i' j' m ∈ u '' Icc (-1) 1 ∨
      boxCorner e d i' j' m ∈ u' '' Icc (-1) 1 := by
    rcases abs_eq_abs.1 (hx.fst.trans h.fst.symm) with rfl | rfl
    · exact Or.inl (hS.partner_mem_neg h.down h.fst h.snd hx.snd (hcorner h.left))
    · exact Or.inr (hS.partner_mem_neg h.down' hx.fst h.snd hx.snd (hcorner h.left'))
  rcases key with hk | hk
  · rcases (hS.exit_mem_iff hv' hx' hS.regular_neg h.down).1 hk with he | he
    exacts [hne _ _ (by simp) he, hne _ _ (by simp) he]
  · rcases (hS.exit_mem_iff hv' hx' hS.regular_neg h.down').1 hk with he | he
    exacts [hne _ _ (by simp) he, hne _ _ (by simp) he]

end Manifold3.SeifertIsotopy

end
