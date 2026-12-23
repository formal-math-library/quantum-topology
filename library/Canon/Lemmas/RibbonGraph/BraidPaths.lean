/-
Homotopies between the paths of block configurations that carry the two sides of the hexagon
identities and the inverses of the braiding and of the twist of ribbon diagrams over the square
(Cooke, Excision of skein categories and factorisation homology, Remark 1.7).
-/
import Canon.Lemmas.RibbonGraph.Paths
import Canon.Lemmas.RibbonGraph.StructureDiagrams

/-!
# Homotopies of paths of blocks for the braiding and the twist

The structure morphisms of ribbon diagrams over the square are traced out by paths of block
configurations, and homotopic paths give isotopic diagrams. This file provides the homotopies
behind the laws of the braiding and of the twist.

* `RibbonGraphB.Block.IsPath.concat_rev_homotopic`, `RibbonGraphB.Block.IsPath.rev_concat_homotopic`:
  a path followed by the same path run backwards is homotopic to a resting path. The inverses
  of the crossing (`RibbonGraphB.Block.braid_concat_rev_homotopic`,
  `RibbonGraphB.Block.rev_concat_braid_homotopic`) and of the full turn
  (`RibbonGraphB.Block.fullTurn_concat_rev_homotopic`,
  `RibbonGraphB.Block.rev_concat_fullTurn_homotopic`) are instances.
* `RibbonGraphB.Block.homotopic_of_isFrontBack`: two paths with the same ends of rectangles in
  two layers (`RibbonGraphB.Block.IsFrontBack`), where a rectangle of the back layer never
  passes in front of one of the front layer, are homotopic.
* `RibbonGraphB.Block.hexagon_forward_homotopic`, `RibbonGraphB.Block.hexagon_reverse_homotopic`:
  the two sides of each hexagon identity are homotopic paths of three blocks.
-/

open Set
open scoped ContDiff

namespace RibbonGraphB

/-! ### A path followed by the same path run backwards -/

/-- A smooth change of time that rests near the times `0` and `1`: for `0 < δ ≤ 1 / 2` there is
a smooth function that is `0` up to `δ / 2` and `1` from `1 - δ / 2` on, that is the identity
between `δ` and `1 - δ`, and that keeps the times up to `δ` below `δ` and the times from
`1 - δ` on above `1 - δ`. -/
theorem exists_resting_reparam {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t ≤ δ / 2, g t = 0) ∧ (∀ t, 1 - δ / 2 ≤ t → g t = 1) ∧
      ∀ t, g t = t ∨ (t ≤ δ ∧ g t ≤ δ) ∨ (1 - δ ≤ t ∧ 1 - δ ≤ g t) := by
  have hA : δ / 2 < δ := by linarith
  have hB : 1 - δ < 1 - δ / 2 := by linarith
  refine ⟨fun t => smoothStep (δ / 2) δ t * (1 - smoothStep (1 - δ) (1 - δ / 2) t) * t +
    smoothStep (1 - δ) (1 - δ / 2) t, ?_, fun t ht => ?_, fun t ht => ?_, fun t => ?_⟩
  · exact (((contDiff_smoothStep _ _).mul (contDiff_const.sub (contDiff_smoothStep _ _))).mul
      contDiff_id).add (contDiff_smoothStep _ _)
  · simp only [smoothStep_of_le hA ht, smoothStep_of_le hB (by linarith : t ≤ 1 - δ)]
    ring
  · simp only [smoothStep_of_ge hB ht]
    ring
  · have a1 := smoothStep_nonneg (δ / 2) δ t
    have a2 := smoothStep_le_one (δ / 2) δ t
    have b1 := smoothStep_nonneg (1 - δ) (1 - δ / 2) t
    have b2 := smoothStep_le_one (1 - δ) (1 - δ / 2) t
    rcases le_or_gt t δ with h1 | h1
    · refine Or.inr (Or.inl ⟨h1, ?_⟩)
      simp only [smoothStep_of_le hB (by linarith : t ≤ 1 - δ)]
      rcases le_or_gt t 0 with h0 | h0
      · nlinarith [mul_nonneg a1 (neg_nonneg.2 h0)]
      · nlinarith [mul_nonneg (sub_nonneg.2 a2) h0.le]
    · rcases le_or_gt t (1 - δ) with h2 | h2
      · left
        simp only [smoothStep_of_ge hA h1.le, smoothStep_of_le hB h2]
        ring
      · refine Or.inr (Or.inr ⟨h2.le, ?_⟩)
        simp only [smoothStep_of_ge hA h1.le]
        nlinarith [mul_nonneg (sub_nonneg.2 b2) (sub_nonneg.2 h2.le), mul_nonneg b1 hδ.le]

namespace Block

/-- A path of block configurations followed by the same path run backwards is homotopic to the
path that rests at its start. -/
theorem IsPath.concat_rev_homotopic {ι : Type*} [Fintype ι] {P : ℝ → ι → Block}
    (hP : IsPath P) :
    Homotopic (Block.concat P (Block.rev P)) (fun _ => P 0) := by
  obtain ⟨δ₀, hδ₀, h0, h1⟩ := hP.const_near
  obtain ⟨δ, hδ, hδ', hle⟩ : ∃ δ > 0, δ ≤ 1 / 2 ∧ δ ≤ δ₀ :=
    ⟨min δ₀ (1 / 2), lt_min hδ₀ (by norm_num), min_le_right _ _, min_le_left _ _⟩
  obtain ⟨g, hg, hg0, hg1, hgt⟩ := exists_resting_reparam hδ hδ'
  have hPg : ∀ t, P (g t) = P t := by
    intro t
    rcases hgt t with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h]
    · rw [h0 (g t) (h'.trans hle), h0 t (h.trans hle)]
    · rw [h1 (g t) (by linarith), h1 t (by linarith)]
  have hμ : ContDiff ℝ ∞ fun t : ℝ => g (2 * t) + g (2 - 2 * t) - 1 :=
    ((hg.comp (contDiff_const.mul contDiff_id)).add
      (hg.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))).sub contDiff_const
  have hstep := homotopyStep_reparam hP.contDiff hP.isConfig hμ
    (contDiff_const (c := (0 : ℝ))) (δ := δ / 4) (by linarith) (fun t ht => by
      rcases ht with ht | ht
      · rw [hg0 _ (by linarith), hg1 _ (by linarith)]
        ring
      · rw [hg1 _ (by linarith), hg0 _ (by linarith)]
        ring)
  have e : Block.concat P (Block.rev P) = fun t => P (g (2 * t) + g (2 - 2 * t) - 1) := by
    funext t
    rcases le_total t (1 / 2) with ht | ht
    · rw [concat_of_le P hP.rev ht, hg1 (2 - 2 * t) (by linarith)]
      have : g (2 * t) + 1 - 1 = g (2 * t) := by ring
      rw [this, hPg]
    · rw [concat_of_ge hP (rev_zero P).symm ht, hg1 (2 * t) (by linarith)]
      have : 1 + g (2 - 2 * t) - 1 = g (2 - 2 * t) := by ring
      rw [this, hPg, Block.rev]
      congr 1
      ring
  rw [e]
  exact Relation.EqvGen.rel _ _ hstep

/-- A path of block configurations run backwards and followed by the path itself is homotopic
to the path that rests at its end. -/
theorem IsPath.rev_concat_homotopic {ι : Type*} [Fintype ι] {P : ℝ → ι → Block}
    (hP : IsPath P) :
    Homotopic (Block.concat (Block.rev P) P) (fun _ => P 1) := by
  have h := hP.rev.concat_rev_homotopic
  have e : Block.rev (Block.rev P) = P := by
    funext t
    simp [Block.rev]
  rwa [e, rev_zero] at h

/-! ### Rectangles inside rectangles -/

/-- The composite of two smooth families of blocks is a smooth family of blocks. -/
theorem contDiff_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m n : E → Block}
    (hm : ContDiff ℝ ∞ m) (hn : ContDiff ℝ ∞ n) : ContDiff ℝ ∞ (fun x => (m x).comp (n x)) := by
  unfold comp app lin
  exact ((hm.fst.add (hn.fst.fst.smul hm.snd.fst)).add (hn.fst.snd.smul hm.snd.snd)).prodMk
    (((hn.snd.fst.fst.smul hm.snd.fst).add (hn.snd.fst.snd.smul hm.snd.snd)).prodMk
      ((hn.snd.snd.fst.smul hm.snd.fst).add (hn.snd.snd.snd.smul hm.snd.snd)))

/-- The composite of two rectangles is a rectangle. -/
theorem IsRect.comp {m n : Block} (hm : IsRect m) (hn : IsRect n) : IsRect (m.comp n) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hm
  obtain ⟨h1', h2', h3', h4', h5', h6', h7', h8'⟩ := hn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Block.comp, lin, h1, h1']
  · simp [Block.comp, lin, h2, h2']
  · simp only [Block.comp, lin_fst, h2]
    nlinarith [mul_pos h3' h3]
  · simp only [Block.comp, lin_snd, h1]
    nlinarith [mul_pos h4' h4]
  · simp only [Block.comp, app_fst, h2]
    nlinarith [mul_nonneg h5' h3.le]
  · simp only [Block.comp, app_fst, lin_fst, h2]
    nlinarith [mul_nonneg (sub_nonneg.2 h6') h3.le]
  · simp only [Block.comp, app_snd, h1]
    nlinarith [mul_nonneg h7' h4.le]
  · simp only [Block.comp, app_snd, lin_snd, h1]
    nlinarith [mul_nonneg (sub_nonneg.2 h8') h4.le]

/-- A rectangle inside a rectangle that lies below another one lies below it too. -/
theorem YBelow.comp_fst {m n a : Block} (h : YBelow m n) (hm : IsRect m) (ha : IsRect a) :
    YBelow (m.comp a) n := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hm
  obtain ⟨h1', h2', h3', h4', h5', h6', h7', h8'⟩ := ha
  unfold YBelow at *
  simp only [Block.comp, app_snd, lin_snd, h1]
  nlinarith [mul_nonneg (sub_nonneg.2 h8') h4.le]

/-- A rectangle lies below every rectangle inside a rectangle that it lies below. -/
theorem YBelow.comp_snd {m n b : Block} (h : YBelow m n) (hn : IsRect n) (hb : IsRect b) :
    YBelow m (n.comp b) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hn
  obtain ⟨h1', h2', h3', h4', h5', h6', h7', h8'⟩ := hb
  unfold YBelow at *
  simp only [Block.comp, app_snd, h1]
  nlinarith [mul_nonneg h7' h4.le]

/-- Two rectangles, one below the other, stay so when both are moved by a rectangle. -/
theorem YBelow.comp_left {k m n : Block} (h : YBelow m n) (hk : IsRect k) :
    YBelow (k.comp m) (k.comp n) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hk
  unfold YBelow at *
  simp only [Block.comp, app_snd, lin_snd, h1]
  nlinarith [mul_nonneg (sub_nonneg.2 h) h4.le]

/-- A rectangle inside a rectangle that lies behind another one lies behind it too. -/
theorem XBelow.comp_fst {m n a : Block} (h : XBelow m n) (hm : IsRect m) (ha : IsRect a) :
    XBelow (m.comp a) n := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hm
  obtain ⟨h1', h2', h3', h4', h5', h6', h7', h8'⟩ := ha
  unfold XBelow at *
  simp only [Block.comp, app_fst, lin_fst, h2]
  nlinarith [mul_nonneg (sub_nonneg.2 h6') h3.le]

/-- A rectangle lies behind every rectangle inside a rectangle that it lies behind. -/
theorem XBelow.comp_snd {m n b : Block} (h : XBelow m n) (hn : IsRect n) (hb : IsRect b) :
    XBelow m (n.comp b) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hn
  obtain ⟨h1', h2', h3', h4', h5', h6', h7', h8'⟩ := hb
  unfold XBelow at *
  simp only [Block.comp, app_fst, h2]
  nlinarith [mul_nonneg h5' h3.le]

/-- Two rectangles, one behind the other, stay so when both are moved by a rectangle. -/
theorem XBelow.comp_left {k m n : Block} (h : XBelow m n) (hk : IsRect k) :
    XBelow (k.comp m) (k.comp n) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hk
  unfold XBelow at *
  simp only [Block.comp, app_fst, lin_fst, h2]
  nlinarith [mul_nonneg (sub_nonneg.2 h) h3.le]

/-- The rectangle `m` is never in front of the rectangle `n`: one of them lies below the other
in the second coordinate, or `m` lies below `n` in the first coordinate. -/
def Behind (m n : Block) : Prop :=
  YBelow m n ∨ YBelow n m ∨ XBelow m n

/-- A rectangle inside a rectangle that is never in front of another one is never in front of
it either. -/
theorem Behind.comp_fst {m n a : Block} (h : Behind m n) (hm : IsRect m) (ha : IsRect a) :
    Behind (m.comp a) n := by
  rcases h with h | h | h
  · exact Or.inl (h.comp_fst hm ha)
  · exact Or.inr (Or.inl (h.comp_snd hm ha))
  · exact Or.inr (Or.inr (h.comp_fst hm ha))

/-- A rectangle is never in front of a rectangle inside a rectangle that it is never in front
of. -/
theorem Behind.comp_snd {m n b : Block} (h : Behind m n) (hn : IsRect n) (hb : IsRect b) :
    Behind m (n.comp b) := by
  rcases h with h | h | h
  · exact Or.inl (h.comp_snd hn hb)
  · exact Or.inr (Or.inl (h.comp_fst hn hb))
  · exact Or.inr (Or.inr (h.comp_snd hn hb))

/-- Two rectangles, the first never in front of the second, stay so when both are moved by a
rectangle. -/
theorem Behind.comp_left {k m n : Block} (h : Behind m n) (hk : IsRect k) :
    Behind (k.comp m) (k.comp n) := by
  rcases h with h | h | h
  · exact Or.inl (h.comp_left hk)
  · exact Or.inr (Or.inl (h.comp_left hk))
  · exact Or.inr (Or.inr (h.comp_left hk))

/-- Squeezing two rectangles in the first coordinate keeps one below the other in the second
coordinate. -/
theorem YBelow.squeeze {m n : Block} (h : YBelow m n) (a w a' w' : ℝ) :
    YBelow ((rect a w 0 1).comp m) ((rect a' w' 0 1).comp n) := by
  unfold YBelow at *
  simpa [Block.comp, app_rect, lin_rect] using h

/-- Squeezing two rectangles in the first coordinate by the same factor, the second one not
less to the front than the first, keeps the first below the second in the first coordinate. -/
theorem XBelow.squeeze {m n : Block} (h : XBelow m n) {a a' w : ℝ} (ha : a ≤ a') (hw : 0 ≤ w) :
    XBelow ((rect a w 0 1).comp m) ((rect a' w 0 1).comp n) := by
  unfold XBelow at *
  simp only [Block.comp, app_rect, lin_rect]
  nlinarith [mul_nonneg hw (sub_nonneg.2 h)]

/-- A rectangle squeezed into the back half of the square lies, in the first coordinate, below
a rectangle squeezed into the front half. -/
theorem xBelow_squeeze_half {m n : Block} (hm : IsRect m) (hn : IsRect n) :
    XBelow ((rect 0 (1 / 2) 0 1).comp m) ((rect (1 / 2) (1 / 2) 0 1).comp n) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hm
  obtain ⟨h1', h2', h3', h4', h5', h6', h7', h8'⟩ := hn
  unfold XBelow
  simp only [Block.comp, app_rect, lin_rect]
  linarith

/-! ### Rectangles in two layers -/

/-- A family of rectangles in two layers, a front layer (`f j = true`) and a back layer
(`f j = false`): the rectangles related by `r` lie one below the other in the second
coordinate, and a rectangle of the back layer is never in front of a rectangle of the front
layer. -/
def IsFrontBack {ι : Type*} (f : ι → Bool) (r : ι → ι → Prop) (c : ι → Block) : Prop :=
  (∀ j, IsRect (c j)) ∧ (∀ i j, r i j → YBelow (c i) (c j)) ∧
    ∀ i j, f i = false → f j = true → Behind (c i) (c j)

/-- A family of rectangles in two layers, in which any two rectangles of the same layer are
related, is a block configuration. -/
theorem IsFrontBack.isConfig {ι : Type*} {f : ι → Bool} {r : ι → ι → Prop} {c : ι → Block}
    (h : IsFrontBack f r c) (hr : ∀ i j, i ≠ j → f i = f j → r i j ∨ r j i) : IsConfig c := by
  refine isConfig_of_isRect h.1 fun i j hij => ?_
  by_cases hf : f i = f j
  · rcases hr i j hij hf with h' | h'
    · exact ⟨0, h.2.1 i j h'⟩
    · exact ⟨1, h.2.1 j i h'⟩
  · cases hi : f i <;> cases hj : f j <;> simp [hi, hj] at hf
    · rcases h.2.2 i j hi hj with h' | h' | h'
      · exact ⟨0, h'⟩
      · exact ⟨1, h'⟩
      · exact ⟨2, h'⟩
    · rcases h.2.2 j i hj hi with h' | h' | h'
      · exact ⟨1, h'⟩
      · exact ⟨0, h'⟩
      · exact ⟨3, h'⟩

/-- Two paths of block configurations with the same ends agree near both ends of the time
interval. -/
theorem IsPath.exists_eq_near {ι : Type*} [Fintype ι] {P P' : ℝ → ι → Block} (hP : IsPath P)
    (hP' : IsPath P') (h0 : P 0 = P' 0) (h1 : P 1 = P' 1) :
    ∃ δ > 0, ∀ t, (t ≤ δ ∨ 1 - δ ≤ t) → P t = P' t := by
  obtain ⟨δ, hδ, a0, a1⟩ := hP.const_near
  obtain ⟨δ', hδ', b0, b1⟩ := hP'.const_near
  refine ⟨min δ δ', lt_min hδ hδ', fun t ht => ?_⟩
  rcases ht with ht | ht
  · rw [a0 t (ht.trans (min_le_left _ _)), b0 t (ht.trans (min_le_right _ _)), h0]
  · rw [a1 t (by linarith [min_le_left δ δ']), b1 t (by linarith [min_le_right δ δ']), h1]

/-- Two paths with the same ends, of families of rectangles in two layers in which any two
rectangles of the same layer are related, are homotopic: squeezing the front layer into the
front half of the square and the back layer into the back half retracts the class of such
families onto a class closed under convex combinations. -/
theorem homotopic_of_isFrontBack {ι : Type*} [Fintype ι] {f : ι → Bool} {r : ι → ι → Prop}
    (hr : ∀ i j, i ≠ j → f i = f j → r i j ∨ r j i) {P P' : ℝ → ι → Block} (hP : IsPath P)
    (hP' : IsPath P') (hK : ∀ t, IsFrontBack f r (P t)) (hK' : ∀ t, IsFrontBack f r (P' t))
    (h0 : P 0 = P' 0) (h1 : P 1 = P' 1) : Homotopic P P' := by
  obtain ⟨δ, hδ, hδe⟩ := hP.exists_eq_near hP' h0 h1
  refine homotopic_of_retraction (K := {c | IsFrontBack f r c})
    (K₁ := {c | (∀ j, IsRect (c j)) ∧ (∀ i j, r i j → YBelow (c i) (c j)) ∧
      ∀ i j, f i = false → f j = true → XBelow (c i) (c j)})
    (fun c hc => IsFrontBack.isConfig hc hr)
    (fun s c j => (rect (if f j = true then s / 2 else 0) (1 - s / 2) 0 1).comp (c j))
    ?_ ?_ ?_ ?_ ?_ ?_ hP.contDiff hP'.contDiff hK hK' hδ hδe
  · refine contDiff_pi.2 fun j => contDiff_comp ?_ ((contDiff_apply ℝ Block j).comp contDiff_snd)
    unfold rect
    by_cases hj : f j = true
    · simp only [hj, if_true]
      exact ((contDiff_fst.div_const 2).prodMk contDiff_const).prodMk
        (((contDiff_const.sub (contDiff_fst.div_const 2)).prodMk contDiff_const).prodMk
          contDiff_const)
    · simp only [hj]
      exact (contDiff_const.prodMk contDiff_const).prodMk
        (((contDiff_const.sub (contDiff_fst.div_const 2)).prodMk contDiff_const).prodMk
          contDiff_const)
  · intro c
    funext j
    simp [← one_eq_rect]
  · intro s hs c hc
    have hw : 0 < 1 - s / 2 := by linarith [hs.2]
    refine ⟨fun j => ?_, fun i j hij => (hc.2.1 i j hij).squeeze _ _ _ _, fun i j hi hj => ?_⟩
    · refine (isRect_rect hw one_pos ?_ ?_ le_rfl (by norm_num)).comp (hc.1 j)
      · split_ifs <;> linarith [hs.1]
      · split_ifs <;> linarith [hs.1]
    · simp only [hi, hj, if_true, Bool.false_eq_true, if_false]
      rcases hc.2.2 i j hi hj with h | h | h
      · exact Or.inl (h.squeeze _ _ _ _)
      · exact Or.inr (Or.inl (h.squeeze _ _ _ _))
      · exact Or.inr (Or.inr (h.squeeze (by linarith [hs.1]) hw.le))
  · intro c hc
    have e : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    refine ⟨fun j => ?_, fun i j hij => (hc.2.1 i j hij).squeeze _ _ _ _, fun i j hi hj => ?_⟩
    · refine (isRect_rect (by norm_num) one_pos ?_ ?_ le_rfl (by norm_num)).comp (hc.1 j)
      · split_ifs <;> norm_num
      · split_ifs <;> norm_num
    · simp only [hi, hj, if_true, Bool.false_eq_true, if_false, e]
      exact xBelow_squeeze_half (hc.1 i) (hc.1 j)
  · intro c hc c' hc' u hu
    exact ⟨fun j => (hc.1 j).combo (hc'.1 j) hu,
      fun i j hij => (hc.2.1 i j hij).combo (hc'.2.1 i j hij) hu,
      fun i j hi hj => (hc.2.2 i j hi hj).combo (hc'.2.2 i j hi hj) hu⟩
  · intro c hc
    exact ⟨hc.1, hc.2.1, fun i j hi hj => Or.inr (Or.inr (hc.2.2 i j hi hj))⟩

/-- A family of rectangles that follow each other in the second coordinate, in the order of
their ranks under an injective map `σ`, is in two layers, whatever the layers, as soon as the
related rectangles have increasing ranks. -/
theorem isFrontBack_of_yBelow {ι κ : Type*} [LinearOrder κ] {f : ι → Bool} {r : ι → ι → Prop}
    {c : ι → Block} {σ : ι → κ} (hσ : Function.Injective σ) (hr : ∀ j, IsRect (c j))
    (hy : ∀ i j, σ i < σ j → YBelow (c i) (c j)) (hrσ : ∀ i j, r i j → σ i < σ j) :
    IsFrontBack f r c := by
  refine ⟨hr, fun i j h => hy i j (hrσ i j h), fun i j hi hj => ?_⟩
  have hne : σ i ≠ σ j := fun h => by
    rw [hσ h, hj] at hi
    exact Bool.noConfusion hi
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inl (hy i j h)
  · exact Or.inr (Or.inl (hy j i h))

/-- Three rectangles, the first in the front layer and the two others, one below the other, in
the back layer. -/
theorem isFrontBack_front_back_back {c : Fin 3 → Block} (hr : ∀ j, IsRect (c j))
    (h12 : YBelow (c 1) (c 2)) (h10 : Behind (c 1) (c 0)) (h20 : Behind (c 2) (c 0)) :
    IsFrontBack ![true, false, false] (fun i j => i = 1 ∧ j = 2) c := by
  refine ⟨hr, ?_, ?_⟩
  · rintro i j ⟨rfl, rfl⟩
    exact h12
  · intro i j hi hj
    fin_cases i <;> fin_cases j <;> simp at hi hj
    · exact h10
    · exact h20

/-- Three rectangles, the first two, one below the other, in the front layer and the third in
the back layer. -/
theorem isFrontBack_front_front_back {c : Fin 3 → Block} (hr : ∀ j, IsRect (c j))
    (h01 : YBelow (c 0) (c 1)) (h20 : Behind (c 2) (c 0)) (h21 : Behind (c 2) (c 1)) :
    IsFrontBack ![true, true, false] (fun i j => i = 0 ∧ j = 1) c := by
  refine ⟨hr, ?_, ?_⟩
  · rintro i j ⟨rfl, rfl⟩
    exact h01
  · intro i j hi hj
    fin_cases i <;> fin_cases j <;> simp at hi hj
    · exact h20
    · exact h21

/-- Two composites of three paths of families of rectangles in two layers, in which any two
rectangles of the same layer are related, are homotopic when they have the same ends. -/
theorem homotopic_concat_concat_of_isFrontBack {ι : Type*} [Fintype ι] {f : ι → Bool}
    {r : ι → ι → Prop} (hr : ∀ i j, i ≠ j → f i = f j → r i j ∨ r j i)
    {P₁ P₂ P₃ Q₁ Q₂ Q₃ : ℝ → ι → Block} (hP₁ : IsPath P₁) (hP₂ : IsPath P₂) (hP₃ : IsPath P₃)
    (hQ₁ : IsPath Q₁) (hQ₂ : IsPath Q₂) (hQ₃ : IsPath Q₃)
    (kP₁ : ∀ t, IsFrontBack f r (P₁ t)) (kP₂ : ∀ t, IsFrontBack f r (P₂ t))
    (kP₃ : ∀ t, IsFrontBack f r (P₃ t)) (kQ₁ : ∀ t, IsFrontBack f r (Q₁ t))
    (kQ₂ : ∀ t, IsFrontBack f r (Q₂ t)) (kQ₃ : ∀ t, IsFrontBack f r (Q₃ t))
    (eP₁ : P₁ 1 = P₂ 0) (eP₂ : P₂ 1 = P₃ 0) (eQ₁ : Q₁ 1 = Q₂ 0) (eQ₂ : Q₂ 1 = Q₃ 0)
    (h0 : P₁ 0 = Q₁ 0) (h1 : P₃ 1 = Q₃ 1) :
    Homotopic (concat P₁ (concat P₂ P₃)) (concat Q₁ (concat Q₂ Q₃)) := by
  have key : ∀ {A B : ℝ → ι → Block}, IsPath A → IsPath B → A 1 = B 0 →
      (∀ t, IsFrontBack f r (A t)) → (∀ t, IsFrontBack f r (B t)) →
      ∀ t, IsFrontBack f r (concat A B t) := by
    intro A B hA hB h kA kB t
    rcases le_total t (1 / 2) with ht | ht
    · rw [concat_of_le A hB ht]
      exact kA _
    · rw [concat_of_ge hA h ht]
      exact kB _
  have hP₂₃ := hP₂.concat hP₃ eP₂
  have hQ₂₃ := hQ₂.concat hQ₃ eQ₂
  have eP : P₁ 1 = concat P₂ P₃ 0 := by rw [concat_zero P₂ hP₃, eP₁]
  have eQ : Q₁ 1 = concat Q₂ Q₃ 0 := by rw [concat_zero Q₂ hQ₃, eQ₁]
  refine homotopic_of_isFrontBack hr (hP₁.concat hP₂₃ eP) (hQ₁.concat hQ₂₃ eQ)
    (key hP₁ hP₂₃ eP kP₁ (key hP₂ hP₃ eP₂ kP₂ kP₃))
    (key hQ₁ hQ₂₃ eQ kQ₁ (key hQ₂ hQ₃ eQ₂ kQ₂ kQ₃)) ?_ ?_
  · rw [concat_zero P₁ hP₂₃, concat_zero Q₁ hQ₂₃, h0]
  · rw [concat_one hP₁ eP, concat_one hQ₁ eQ, concat_one hP₂ eP₂, concat_one hQ₂ eQ₂, h1]

/-! ### The straight paths and the paths of a crossing -/

/-- A path of one block that is smooth and rests up to the time `1 / 9` and from the time
`8 / 9` on, as the straight paths and the paths of a crossing do. -/
def IsResting (x : ℝ → Block) : Prop :=
  ContDiff ℝ ∞ x ∧ (∀ t ≤ 1 / 9, x t = x 0) ∧ ∀ t, 8 / 9 ≤ t → x t = x 1

/-- A family of resting paths of blocks that form a block configuration at each time is a path
of block configurations. -/
theorem isPath_of_isResting {ι : Type*} [Fintype ι] {P : ℝ → ι → Block}
    (h : ∀ j, IsResting fun t => P t j) (hc : ∀ t, IsConfig (P t)) : IsPath P :=
  ⟨contDiff_pi.2 fun j => (h j).1, hc, ⟨1 / 9, by norm_num,
    fun t ht => funext fun j => (h j).2.1 t ht,
    fun t ht => funext fun j => (h j).2.2 t (by linarith)⟩⟩

/-- A constant path of one block is resting. -/
theorem isResting_const (m : Block) : IsResting fun _ => m :=
  ⟨contDiff_const, fun _ _ => rfl, fun _ _ => rfl⟩

/-- A straight path of blocks is resting. -/
theorem isResting_slide (m m' : Block) : IsResting (slide m m') :=
  ⟨contDiff_slide m m',
    fun t ht => by rw [slide_of_le (by linarith), slide_of_le (by norm_num)],
    fun t ht => by rw [slide_of_ge (by linarith), slide_of_ge (by norm_num)]⟩

/-- The path of blocks of a crossing rests at its first block up to the time `1 / 9`. -/
theorem cross_of_le (h m m' : Block) {t : ℝ} (ht : t ≤ 1 / 9) : cross h m m' t = m := by
  rw [cross, slide3_of_le (by linarith), smoothStep_of_le (by norm_num) ht]
  simp

/-- The path of blocks of a crossing rests at its last block from the time `8 / 9` on. -/
theorem cross_of_ge (h m m' : Block) {t : ℝ} (ht : 8 / 9 ≤ t) : cross h m m' t = m' := by
  rw [cross, slide3_of_ge (by linarith), smoothStep_of_ge (by norm_num) ht]
  simp

/-- The path of blocks of a crossing is resting. -/
theorem isResting_cross (h m m' : Block) : IsResting (cross h m m') :=
  ⟨contDiff_slide3 _ _ _ _,
    fun t ht => by rw [cross_of_le h m m' ht, cross_of_le h m m' (by norm_num)],
    fun t ht => by rw [cross_of_ge h m m' ht, cross_of_ge h m m' (by norm_num)]⟩

/-- A resting path of blocks followed by a block is resting. -/
theorem IsResting.comp_left {x : ℝ → Block} (hx : IsResting x) (k : Block) :
    IsResting fun t => k.comp (x t) :=
  ⟨contDiff_comp contDiff_const hx.1, fun t ht => congrArg k.comp (hx.2.1 t ht),
    fun t ht => congrArg k.comp (hx.2.2 t ht)⟩

/-- A block followed by a resting path of blocks is resting. -/
theorem IsResting.comp_right {x : ℝ → Block} (hx : IsResting x) (k : Block) :
    IsResting fun t => (x t).comp k :=
  ⟨contDiff_comp hx.1 contDiff_const, fun t ht => congrArg (fun m => m.comp k) (hx.2.1 t ht),
    fun t ht => congrArg (fun m => m.comp k) (hx.2.2 t ht)⟩

/-- A straight path between two rectangles runs through rectangles. -/
theorem isRect_slide {m m' : Block} (h : IsRect m) (h' : IsRect m') (t : ℝ) :
    IsRect (slide m m' t) :=
  h.combo h' ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩

/-- Two straight paths of rectangles, one below the other at the start and at the end, are one
below the other at all times. -/
theorem yBelow_slide {m m' n n' : Block} (h : YBelow m n) (h' : YBelow m' n') (t : ℝ) :
    YBelow (slide m m' t) (slide n n' t) :=
  h.combo h' ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩

/-- The front half of the square is a rectangle. -/
theorem isRect_front : IsRect front := by
  norm_num [IsRect, front, rect]

/-- The back half of the square is a rectangle. -/
theorem isRect_back : IsRect back := by
  norm_num [IsRect, back, rect]

/-- The half `y < 1 / 2` of the square lies below the half `y > 1 / 2`. -/
theorem yBelow_lHalf_rHalf : YBelow lHalf rHalf := by
  norm_num [YBelow, lHalf, rHalf, rect]

/-- A path along three segments between rectangles runs through rectangles. -/
theorem isRect_slide3 {m₀ m₁ m₂ m₃ : Block} (h₀ : IsRect m₀) (h₁ : IsRect m₁) (h₂ : IsRect m₂)
    (h₃ : IsRect m₃) (t : ℝ) : IsRect (slide3 m₀ m₁ m₂ m₃ t) := by
  rcases le_or_gt t (4 / 9) with ht | ht
  · rw [slide3_of_le ht]
    exact h₀.combo h₁ ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩
  · rcases le_or_gt t (7 / 9) with ht' | ht'
    · rw [slide3_of_mem (by linarith) ht']
      exact h₁.combo h₂ ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩
    · rw [slide3_of_ge (by linarith)]
      exact h₂.combo h₃ ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩

/-- The block that crosses through the front half of the square is a rectangle at all times. -/
theorem isRect_cross_front (t : ℝ) : IsRect (cross front lHalf rHalf t) :=
  isRect_slide3 isRect_lHalf (isRect_front.comp isRect_lHalf) (isRect_front.comp isRect_rHalf)
    isRect_rHalf t

/-- The block that crosses through the back half of the square is a rectangle at all times. -/
theorem isRect_cross_back (t : ℝ) : IsRect (cross back rHalf lHalf t) :=
  isRect_slide3 isRect_rHalf (isRect_back.comp isRect_rHalf) (isRect_back.comp isRect_lHalf)
    isRect_lHalf t

/-- The block that crosses through the back half of the square is never in front of the block
that crosses the other way through the front half. -/
theorem behind_cross (t : ℝ) : Behind (cross back rHalf lHalf t) (cross front lHalf rHalf t) := by
  have hu : ∀ a b : ℝ, smoothStep a b t ∈ Icc (0 : ℝ) 1 := fun a b =>
    ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩
  rcases le_or_gt t (4 / 9) with ht | ht
  · refine Or.inr (Or.inl ?_)
    rw [cross, cross, slide3_of_le ht, slide3_of_le ht]
    refine YBelow.combo yBelow_lHalf_rHalf ?_ (hu _ _)
    simp only [lHalf, rHalf, front, back, comp_rect]
    norm_num [YBelow, rect]
  · rcases le_or_gt t (7 / 9) with ht' | ht'
    · refine Or.inr (Or.inr ?_)
      rw [cross, cross, slide3_of_mem (by linarith) ht', slide3_of_mem (by linarith) ht']
      refine XBelow.combo ?_ ?_ (hu _ _) <;>
        simp only [lHalf, rHalf, front, back, comp_rect] <;> norm_num [XBelow, rect]
    · refine Or.inl ?_
      rw [cross, cross, slide3_of_ge (by linarith), slide3_of_ge (by linarith)]
      refine YBelow.combo ?_ yBelow_lHalf_rHalf (hu _ _)
      simp only [lHalf, rHalf, front, back, comp_rect]
      norm_num [YBelow, rect]

/-- A straight path of blocks starts at its first block. -/
theorem slide_zero (m m' : Block) : slide m m' 0 = m :=
  slide_of_le (by norm_num)

/-- A straight path of blocks ends at its second block. -/
theorem slide_one (m m' : Block) : slide m m' 1 = m' :=
  slide_of_ge (by norm_num)

/-- The three tensor factors on their way from their places in `(X ⊗ Y) ⊗ Z` to their places
in `X ⊗ (Y ⊗ Z)`, taken in the order given by an injective map `σ`, are rectangles in two
layers, whatever the layers, as soon as the related rectangles have increasing ranks. -/
theorem isFrontBack_assoc {f : Fin 3 → Bool} {r : Fin 3 → Fin 3 → Prop} {σ : Fin 3 → Fin 3}
    (hσ : Function.Injective σ) (hrσ : ∀ i j, r i j → σ i < σ j) (t : ℝ) :
    IsFrontBack f r fun j => slide (![lHalf.comp lHalf, lHalf.comp rHalf, rHalf] (σ j))
      (![lHalf, rHalf.comp lHalf, rHalf.comp rHalf] (σ j)) t :=
  isFrontBack_of_yBelow hσ
    (fun _ => isRect_slide (isRect_assoc_source _) (isRect_assoc_target _) t)
    (fun _ _ h => yBelow_slide (yBelow_assoc_source h) (yBelow_assoc_target h) t) hrσ

/-- The three tensor factors on their way back from their places in `X ⊗ (Y ⊗ Z)` to their
places in `(X ⊗ Y) ⊗ Z`, taken in the order given by an injective map `σ`, are rectangles in
two layers, whatever the layers, as soon as the related rectangles have increasing ranks. -/
theorem isFrontBack_assoc_inv {f : Fin 3 → Bool} {r : Fin 3 → Fin 3 → Prop} {σ : Fin 3 → Fin 3}
    (hσ : Function.Injective σ) (hrσ : ∀ i j, r i j → σ i < σ j) (t : ℝ) :
    IsFrontBack f r fun j => slide (![lHalf, rHalf.comp lHalf, rHalf.comp rHalf] (σ j))
      (![lHalf.comp lHalf, lHalf.comp rHalf, rHalf] (σ j)) t :=
  isFrontBack_of_yBelow hσ
    (fun _ => isRect_slide (isRect_assoc_target _) (isRect_assoc_source _) t)
    (fun _ _ h => yBelow_slide (yBelow_assoc_target h) (yBelow_assoc_source h) t) hrσ

/-! ### The forward hexagon -/

/-- The three factors along the associator `(X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z)` are rectangles in two
layers, `X` in front and `Y` below `Z` in the back. -/
theorem isFrontBack_hexagon_forward₁ (t : ℝ) :
    IsFrontBack ![true, false, false] (fun i j => i = 1 ∧ j = 2)
      fun j => slide (![lHalf.comp lHalf, lHalf.comp rHalf, rHalf] j)
        (![lHalf, rHalf.comp lHalf, rHalf.comp rHalf] j) t :=
  isFrontBack_assoc (σ := id) Function.injective_id (by decide) t

/-- The three factors along the braiding `X ⊗ (Y ⊗ Z) ⟶ (Y ⊗ Z) ⊗ X` are rectangles in two
layers, `X` in front and `Y` below `Z` in the back. -/
theorem isFrontBack_hexagon_forward₂ (t : ℝ) :
    IsFrontBack ![true, false, false] (fun i j => i = 1 ∧ j = 2)
      ![cross front lHalf rHalf t, (cross back rHalf lHalf t).comp lHalf,
        (cross back rHalf lHalf t).comp rHalf] :=
  isFrontBack_front_back_back
    (fun j => by
      fin_cases j
      exacts [isRect_cross_front t, (isRect_cross_back t).comp isRect_lHalf,
        (isRect_cross_back t).comp isRect_rHalf])
    (yBelow_lHalf_rHalf.comp_left (isRect_cross_back t))
    ((behind_cross t).comp_fst (isRect_cross_back t) isRect_lHalf)
    ((behind_cross t).comp_fst (isRect_cross_back t) isRect_rHalf)

/-- The three factors along the associator `(Y ⊗ Z) ⊗ X ⟶ Y ⊗ (Z ⊗ X)` are rectangles in two
layers, `X` in front and `Y` below `Z` in the back. -/
theorem isFrontBack_hexagon_forward₃ (t : ℝ) :
    IsFrontBack ![true, false, false] (fun i j => i = 1 ∧ j = 2)
      ![slide rHalf (rHalf.comp rHalf) t, slide (lHalf.comp lHalf) lHalf t,
        slide (lHalf.comp rHalf) (rHalf.comp lHalf) t] := by
  convert isFrontBack_assoc (f := ![true, false, false]) (r := fun i j => i = 1 ∧ j = 2)
    (σ := ![2, 0, 1]) (by decide) (by decide) t using 1
  funext j
  fin_cases j <;> rfl

/-- The three factors along the braiding of `X` and `Y` beside `Z`,
`(X ⊗ Y) ⊗ Z ⟶ (Y ⊗ X) ⊗ Z`, are rectangles in two layers, `X` in front and `Y` below `Z` in
the back. -/
theorem isFrontBack_hexagon_forward₄ (t : ℝ) :
    IsFrontBack ![true, false, false] (fun i j => i = 1 ∧ j = 2)
      ![lHalf.comp (cross front lHalf rHalf t), lHalf.comp (cross back rHalf lHalf t), rHalf] :=
  isFrontBack_front_back_back
    (fun j => by
      fin_cases j
      exacts [isRect_lHalf.comp (isRect_cross_front t), isRect_lHalf.comp (isRect_cross_back t),
        isRect_rHalf])
    (yBelow_lHalf_rHalf.comp_fst isRect_lHalf (isRect_cross_back t))
    ((behind_cross t).comp_left isRect_lHalf)
    (Or.inr (Or.inl (yBelow_lHalf_rHalf.comp_fst isRect_lHalf (isRect_cross_front t))))

/-- The three factors along the associator `(Y ⊗ X) ⊗ Z ⟶ Y ⊗ (X ⊗ Z)` are rectangles in two
layers, `X` in front and `Y` below `Z` in the back. -/
theorem isFrontBack_hexagon_forward₅ (t : ℝ) :
    IsFrontBack ![true, false, false] (fun i j => i = 1 ∧ j = 2)
      ![slide (lHalf.comp rHalf) (rHalf.comp lHalf) t, slide (lHalf.comp lHalf) lHalf t,
        slide rHalf (rHalf.comp rHalf) t] := by
  convert isFrontBack_assoc (f := ![true, false, false]) (r := fun i j => i = 1 ∧ j = 2)
    (σ := ![1, 0, 2]) (by decide) (by decide) t using 1
  funext j
  fin_cases j <;> rfl

/-- The three factors along the braiding of `X` and `Z` beside `Y`,
`Y ⊗ (X ⊗ Z) ⟶ Y ⊗ (Z ⊗ X)`, are rectangles in two layers, `X` in front and `Y` below `Z` in
the back. -/
theorem isFrontBack_hexagon_forward₆ (t : ℝ) :
    IsFrontBack ![true, false, false] (fun i j => i = 1 ∧ j = 2)
      ![rHalf.comp (cross front lHalf rHalf t), lHalf, rHalf.comp (cross back rHalf lHalf t)] :=
  isFrontBack_front_back_back
    (fun j => by
      fin_cases j
      exacts [isRect_rHalf.comp (isRect_cross_front t), isRect_lHalf,
        isRect_rHalf.comp (isRect_cross_back t)])
    (yBelow_lHalf_rHalf.comp_snd isRect_rHalf (isRect_cross_back t))
    (Or.inl (yBelow_lHalf_rHalf.comp_snd isRect_rHalf (isRect_cross_front t)))
    ((behind_cross t).comp_left isRect_rHalf)

/-- The three factors along the braiding `X ⊗ (Y ⊗ Z) ⟶ (Y ⊗ Z) ⊗ X`, the first through the
front half of the square and the two others together through the back half, form a path of
block configurations. -/
theorem isPath_hexagon_forward₂ :
    IsPath fun t => ![cross front lHalf rHalf t, (cross back rHalf lHalf t).comp lHalf,
      (cross back rHalf lHalf t).comp rHalf] :=
  isPath_of_isResting
    (fun j => by
      fin_cases j
      exacts [isResting_cross _ _ _, (isResting_cross _ _ _).comp_right _,
        (isResting_cross _ _ _).comp_right _])
    fun t => (isFrontBack_hexagon_forward₂ t).isConfig (by decide)

/-- The three factors along the associator `(Y ⊗ Z) ⊗ X ⟶ Y ⊗ (Z ⊗ X)` form a path of block
configurations. -/
theorem isPath_hexagon_forward₃ :
    IsPath fun t => ![slide rHalf (rHalf.comp rHalf) t, slide (lHalf.comp lHalf) lHalf t,
      slide (lHalf.comp rHalf) (rHalf.comp lHalf) t] :=
  isPath_of_isResting
    (fun j => by
      fin_cases j
      exacts [isResting_slide _ _, isResting_slide _ _, isResting_slide _ _])
    fun t => (isFrontBack_hexagon_forward₃ t).isConfig (by decide)

/-- The three factors along the braiding of `X` and `Y` beside `Z`,
`(X ⊗ Y) ⊗ Z ⟶ (Y ⊗ X) ⊗ Z`, form a path of block configurations. -/
theorem isPath_hexagon_forward₄ :
    IsPath fun t => ![lHalf.comp (cross front lHalf rHalf t),
      lHalf.comp (cross back rHalf lHalf t), rHalf] :=
  isPath_of_isResting
    (fun j => by
      fin_cases j
      exacts [(isResting_cross _ _ _).comp_left _, (isResting_cross _ _ _).comp_left _,
        isResting_const _])
    fun t => (isFrontBack_hexagon_forward₄ t).isConfig (by decide)

/-- The three factors along the associator `(Y ⊗ X) ⊗ Z ⟶ Y ⊗ (X ⊗ Z)` form a path of block
configurations. -/
theorem isPath_hexagon_forward₅ :
    IsPath fun t => ![slide (lHalf.comp rHalf) (rHalf.comp lHalf) t,
      slide (lHalf.comp lHalf) lHalf t, slide rHalf (rHalf.comp rHalf) t] :=
  isPath_of_isResting
    (fun j => by
      fin_cases j
      exacts [isResting_slide _ _, isResting_slide _ _, isResting_slide _ _])
    fun t => (isFrontBack_hexagon_forward₅ t).isConfig (by decide)

/-- The three factors along the braiding of `X` and `Z` beside `Y`,
`Y ⊗ (X ⊗ Z) ⟶ Y ⊗ (Z ⊗ X)`, form a path of block configurations. -/
theorem isPath_hexagon_forward₆ :
    IsPath fun t => ![rHalf.comp (cross front lHalf rHalf t), lHalf,
      rHalf.comp (cross back rHalf lHalf t)] :=
  isPath_of_isResting
    (fun j => by
      fin_cases j
      exacts [(isResting_cross _ _ _).comp_left _, isResting_const _,
        (isResting_cross _ _ _).comp_left _])
    fun t => (isFrontBack_hexagon_forward₆ t).isConfig (by decide)

/-- The first hexagon: the path of the three factors `X`, `Y`, `Z` along the associator, the
braiding of `X` with `Y ⊗ Z` and the associator is homotopic to their path along the braiding
of `X` with `Y`, the associator and the braiding of `X` with `Z`. In both, `X` never passes
behind `Y` or `Z`. -/
theorem hexagon_forward_homotopic :
    Homotopic
      (concat (fun t (j : Fin 3) => slide (![lHalf.comp lHalf, lHalf.comp rHalf, rHalf] j)
          (![lHalf, rHalf.comp lHalf, rHalf.comp rHalf] j) t)
        (concat (fun t => ![cross front lHalf rHalf t, (cross back rHalf lHalf t).comp lHalf,
            (cross back rHalf lHalf t).comp rHalf])
          (fun t => ![slide rHalf (rHalf.comp rHalf) t, slide (lHalf.comp lHalf) lHalf t,
            slide (lHalf.comp rHalf) (rHalf.comp lHalf) t])))
      (concat (fun t => ![lHalf.comp (cross front lHalf rHalf t),
          lHalf.comp (cross back rHalf lHalf t), rHalf])
        (concat (fun t => ![slide (lHalf.comp rHalf) (rHalf.comp lHalf) t,
            slide (lHalf.comp lHalf) lHalf t, slide rHalf (rHalf.comp rHalf) t])
          (fun t => ![rHalf.comp (cross front lHalf rHalf t), lHalf,
            rHalf.comp (cross back rHalf lHalf t)]))) := by
  refine homotopic_concat_concat_of_isFrontBack (f := ![true, false, false])
    (r := fun i j => i = 1 ∧ j = 2) (by decide) isPath_assoc isPath_hexagon_forward₂
    isPath_hexagon_forward₃ isPath_hexagon_forward₄ isPath_hexagon_forward₅
    isPath_hexagon_forward₆ isFrontBack_hexagon_forward₁ isFrontBack_hexagon_forward₂
    isFrontBack_hexagon_forward₃ isFrontBack_hexagon_forward₄ isFrontBack_hexagon_forward₅
    isFrontBack_hexagon_forward₆ ?_ ?_ ?_ ?_ ?_ ?_ <;>
  · funext j
    fin_cases j <;> simp [slide_zero, slide_one, cross, slide3_zero, slide3_one]

/-! ### The reverse hexagon -/

/-- The three factors along the inverse associator `X ⊗ (Y ⊗ Z) ⟶ (X ⊗ Y) ⊗ Z` are rectangles
in two layers, `X` below `Y` in front and `Z` in the back. -/
theorem isFrontBack_hexagon_reverse₁ (t : ℝ) :
    IsFrontBack ![true, true, false] (fun i j => i = 0 ∧ j = 1)
      fun j => slide (![lHalf, rHalf.comp lHalf, rHalf.comp rHalf] j)
        (![lHalf.comp lHalf, lHalf.comp rHalf, rHalf] j) t :=
  isFrontBack_assoc_inv (σ := id) Function.injective_id (by decide) t

/-- The three factors along the braiding `(X ⊗ Y) ⊗ Z ⟶ Z ⊗ (X ⊗ Y)` are rectangles in two
layers, `X` below `Y` in front and `Z` in the back. -/
theorem isFrontBack_hexagon_reverse₂ (t : ℝ) :
    IsFrontBack ![true, true, false] (fun i j => i = 0 ∧ j = 1)
      ![(cross front lHalf rHalf t).comp lHalf, (cross front lHalf rHalf t).comp rHalf,
        cross back rHalf lHalf t] :=
  isFrontBack_front_front_back
    (fun j => by
      fin_cases j
      exacts [(isRect_cross_front t).comp isRect_lHalf, (isRect_cross_front t).comp isRect_rHalf,
        isRect_cross_back t])
    (yBelow_lHalf_rHalf.comp_left (isRect_cross_front t))
    ((behind_cross t).comp_snd (isRect_cross_front t) isRect_lHalf)
    ((behind_cross t).comp_snd (isRect_cross_front t) isRect_rHalf)

/-- The three factors along the inverse associator `Z ⊗ (X ⊗ Y) ⟶ (Z ⊗ X) ⊗ Y` are rectangles
in two layers, `X` below `Y` in front and `Z` in the back. -/
theorem isFrontBack_hexagon_reverse₃ (t : ℝ) :
    IsFrontBack ![true, true, false] (fun i j => i = 0 ∧ j = 1)
      ![slide (rHalf.comp lHalf) (lHalf.comp rHalf) t, slide (rHalf.comp rHalf) rHalf t,
        slide lHalf (lHalf.comp lHalf) t] := by
  convert isFrontBack_assoc_inv (f := ![true, true, false]) (r := fun i j => i = 0 ∧ j = 1)
    (σ := ![1, 2, 0]) (by decide) (by decide) t using 1
  funext j
  fin_cases j <;> rfl

/-- The three factors along the braiding of `Y` and `Z` beside `X`,
`X ⊗ (Y ⊗ Z) ⟶ X ⊗ (Z ⊗ Y)`, are rectangles in two layers, `X` below `Y` in front and `Z` in
the back. -/
theorem isFrontBack_hexagon_reverse₄ (t : ℝ) :
    IsFrontBack ![true, true, false] (fun i j => i = 0 ∧ j = 1)
      ![lHalf, rHalf.comp (cross front lHalf rHalf t), rHalf.comp (cross back rHalf lHalf t)] :=
  isFrontBack_front_front_back
    (fun j => by
      fin_cases j
      exacts [isRect_lHalf, isRect_rHalf.comp (isRect_cross_front t),
        isRect_rHalf.comp (isRect_cross_back t)])
    (yBelow_lHalf_rHalf.comp_snd isRect_rHalf (isRect_cross_front t))
    (Or.inr (Or.inl (yBelow_lHalf_rHalf.comp_snd isRect_rHalf (isRect_cross_back t))))
    ((behind_cross t).comp_left isRect_rHalf)

/-- The three factors along the inverse associator `X ⊗ (Z ⊗ Y) ⟶ (X ⊗ Z) ⊗ Y` are rectangles
in two layers, `X` below `Y` in front and `Z` in the back. -/
theorem isFrontBack_hexagon_reverse₅ (t : ℝ) :
    IsFrontBack ![true, true, false] (fun i j => i = 0 ∧ j = 1)
      ![slide lHalf (lHalf.comp lHalf) t, slide (rHalf.comp rHalf) rHalf t,
        slide (rHalf.comp lHalf) (lHalf.comp rHalf) t] := by
  convert isFrontBack_assoc_inv (f := ![true, true, false]) (r := fun i j => i = 0 ∧ j = 1)
    (σ := ![0, 2, 1]) (by decide) (by decide) t using 1
  funext j
  fin_cases j <;> rfl

/-- The three factors along the braiding of `X` and `Z` beside `Y`,
`(X ⊗ Z) ⊗ Y ⟶ (Z ⊗ X) ⊗ Y`, are rectangles in two layers, `X` below `Y` in front and `Z` in
the back. -/
theorem isFrontBack_hexagon_reverse₆ (t : ℝ) :
    IsFrontBack ![true, true, false] (fun i j => i = 0 ∧ j = 1)
      ![lHalf.comp (cross front lHalf rHalf t), rHalf, lHalf.comp (cross back rHalf lHalf t)] :=
  isFrontBack_front_front_back
    (fun j => by
      fin_cases j
      exacts [isRect_lHalf.comp (isRect_cross_front t), isRect_rHalf,
        isRect_lHalf.comp (isRect_cross_back t)])
    (yBelow_lHalf_rHalf.comp_fst isRect_lHalf (isRect_cross_front t))
    ((behind_cross t).comp_left isRect_lHalf)
    (Or.inl (yBelow_lHalf_rHalf.comp_fst isRect_lHalf (isRect_cross_back t)))

/-- The three factors along the inverse associator `X ⊗ (Y ⊗ Z) ⟶ (X ⊗ Y) ⊗ Z` form a path of
block configurations. -/
theorem isPath_hexagon_reverse₁ :
    IsPath fun t (j : Fin 3) => slide (![lHalf, rHalf.comp lHalf, rHalf.comp rHalf] j)
      (![lHalf.comp lHalf, lHalf.comp rHalf, rHalf] j) t :=
  isPath_of_isResting (fun _ => isResting_slide _ _)
    fun t => (isFrontBack_hexagon_reverse₁ t).isConfig (by decide)

/-- The three factors along the braiding `(X ⊗ Y) ⊗ Z ⟶ Z ⊗ (X ⊗ Y)`, the first two together
through the front half of the square and the third through the back half, form a path of block
configurations. -/
theorem isPath_hexagon_reverse₂ :
    IsPath fun t => ![(cross front lHalf rHalf t).comp lHalf,
      (cross front lHalf rHalf t).comp rHalf, cross back rHalf lHalf t] :=
  isPath_of_isResting
    (fun j => by
      fin_cases j
      exacts [(isResting_cross _ _ _).comp_right _, (isResting_cross _ _ _).comp_right _,
        isResting_cross _ _ _])
    fun t => (isFrontBack_hexagon_reverse₂ t).isConfig (by decide)

/-- The three factors along the inverse associator `Z ⊗ (X ⊗ Y) ⟶ (Z ⊗ X) ⊗ Y` form a path of
block configurations. -/
theorem isPath_hexagon_reverse₃ :
    IsPath fun t => ![slide (rHalf.comp lHalf) (lHalf.comp rHalf) t,
      slide (rHalf.comp rHalf) rHalf t, slide lHalf (lHalf.comp lHalf) t] :=
  isPath_of_isResting
    (fun j => by
      fin_cases j
      exacts [isResting_slide _ _, isResting_slide _ _, isResting_slide _ _])
    fun t => (isFrontBack_hexagon_reverse₃ t).isConfig (by decide)

/-- The three factors along the braiding of `Y` and `Z` beside `X`,
`X ⊗ (Y ⊗ Z) ⟶ X ⊗ (Z ⊗ Y)`, form a path of block configurations. -/
theorem isPath_hexagon_reverse₄ :
    IsPath fun t => ![lHalf, rHalf.comp (cross front lHalf rHalf t),
      rHalf.comp (cross back rHalf lHalf t)] :=
  isPath_of_isResting
    (fun j => by
      fin_cases j
      exacts [isResting_const _, (isResting_cross _ _ _).comp_left _,
        (isResting_cross _ _ _).comp_left _])
    fun t => (isFrontBack_hexagon_reverse₄ t).isConfig (by decide)

/-- The three factors along the inverse associator `X ⊗ (Z ⊗ Y) ⟶ (X ⊗ Z) ⊗ Y` form a path of
block configurations. -/
theorem isPath_hexagon_reverse₅ :
    IsPath fun t => ![slide lHalf (lHalf.comp lHalf) t, slide (rHalf.comp rHalf) rHalf t,
      slide (rHalf.comp lHalf) (lHalf.comp rHalf) t] :=
  isPath_of_isResting
    (fun j => by
      fin_cases j
      exacts [isResting_slide _ _, isResting_slide _ _, isResting_slide _ _])
    fun t => (isFrontBack_hexagon_reverse₅ t).isConfig (by decide)

/-- The three factors along the braiding of `X` and `Z` beside `Y`,
`(X ⊗ Z) ⊗ Y ⟶ (Z ⊗ X) ⊗ Y`, form a path of block configurations. -/
theorem isPath_hexagon_reverse₆ :
    IsPath fun t => ![lHalf.comp (cross front lHalf rHalf t), rHalf,
      lHalf.comp (cross back rHalf lHalf t)] :=
  isPath_of_isResting
    (fun j => by
      fin_cases j
      exacts [(isResting_cross _ _ _).comp_left _, isResting_const _,
        (isResting_cross _ _ _).comp_left _])
    fun t => (isFrontBack_hexagon_reverse₆ t).isConfig (by decide)

/-- The second hexagon: the path of the three factors `X`, `Y`, `Z` along the inverse
associator, the braiding of `X ⊗ Y` with `Z` and the inverse associator is homotopic to their
path along the braiding of `Y` with `Z`, the inverse associator and the braiding of `X` with
`Z`. In both, `Z` never passes in front of `X` or `Y`. -/
theorem hexagon_reverse_homotopic :
    Homotopic
      (concat (fun t (j : Fin 3) => slide (![lHalf, rHalf.comp lHalf, rHalf.comp rHalf] j)
          (![lHalf.comp lHalf, lHalf.comp rHalf, rHalf] j) t)
        (concat (fun t => ![(cross front lHalf rHalf t).comp lHalf,
            (cross front lHalf rHalf t).comp rHalf, cross back rHalf lHalf t])
          (fun t => ![slide (rHalf.comp lHalf) (lHalf.comp rHalf) t,
            slide (rHalf.comp rHalf) rHalf t, slide lHalf (lHalf.comp lHalf) t])))
      (concat (fun t => ![lHalf, rHalf.comp (cross front lHalf rHalf t),
          rHalf.comp (cross back rHalf lHalf t)])
        (concat (fun t => ![slide lHalf (lHalf.comp lHalf) t, slide (rHalf.comp rHalf) rHalf t,
            slide (rHalf.comp lHalf) (lHalf.comp rHalf) t])
          (fun t => ![lHalf.comp (cross front lHalf rHalf t), rHalf,
            lHalf.comp (cross back rHalf lHalf t)]))) := by
  refine homotopic_concat_concat_of_isFrontBack (f := ![true, true, false])
    (r := fun i j => i = 0 ∧ j = 1) (by decide) isPath_hexagon_reverse₁ isPath_hexagon_reverse₂
    isPath_hexagon_reverse₃ isPath_hexagon_reverse₄ isPath_hexagon_reverse₅
    isPath_hexagon_reverse₆ isFrontBack_hexagon_reverse₁ isFrontBack_hexagon_reverse₂
    isFrontBack_hexagon_reverse₃ isFrontBack_hexagon_reverse₄ isFrontBack_hexagon_reverse₅
    isFrontBack_hexagon_reverse₆ ?_ ?_ ?_ ?_ ?_ ?_ <;>
  · funext j
    fin_cases j <;> simp [slide_zero, slide_one, cross, slide3_zero, slide3_one]

/-! ### Inverses of the crossing and of the full turn -/

/-- The two tensor factors crossing, written with the paths of a crossing, form a path of block
configurations. -/
theorem isPath_cross :
    IsPath fun t => ![cross front lHalf rHalf t, cross back rHalf lHalf t] := by
  convert isPath_braid using 1
  funext t j
  fin_cases j <;> rfl

/-- The crossing of two blocks followed by the same crossing run backwards is homotopic to the
path that rests at the two halves of the square. -/
theorem braid_concat_rev_homotopic :
    Homotopic
      (concat (fun t => ![cross front lHalf rHalf t, cross back rHalf lHalf t])
        (rev fun t => ![cross front lHalf rHalf t, cross back rHalf lHalf t]))
      (fun _ => ![lHalf, rHalf]) := by
  have e : (fun _ : ℝ => (fun t => ![cross front lHalf rHalf t, cross back rHalf lHalf t]) 0) =
      fun _ => ![lHalf, rHalf] := by
    simp [cross, slide3_zero]
  rw [← e]
  exact isPath_cross.concat_rev_homotopic

/-- The crossing of two blocks run backwards and followed by the crossing itself is homotopic
to the path that rests at the two halves of the square, exchanged. -/
theorem rev_concat_braid_homotopic :
    Homotopic
      (concat (rev fun t => ![cross front lHalf rHalf t, cross back rHalf lHalf t])
        (fun t => ![cross front lHalf rHalf t, cross back rHalf lHalf t]))
      (fun _ => ![rHalf, lHalf]) := by
  have e : (fun _ : ℝ => (fun t => ![cross front lHalf rHalf t, cross back rHalf lHalf t]) 1) =
      fun _ => ![rHalf, lHalf] := by
    simp [cross, slide3_one]
  rw [← e]
  exact isPath_cross.rev_concat_homotopic

/-- The full turn of a block followed by the same turn run backwards is homotopic to the path
that rests at the whole square. -/
theorem fullTurn_concat_rev_homotopic :
    Homotopic
      (concat (fun t (_ : Fin 1) => fullTurn t) (rev fun t (_ : Fin 1) => fullTurn t))
      (fun _ _ => one) := by
  have e : (fun _ : ℝ => (fun t (_ : Fin 1) => fullTurn t) 0) = fun _ _ => one := by
    simp [fullTurn_zero]
  rw [← e]
  exact isPath_fullTurn.concat_rev_homotopic

/-- The full turn of a block run backwards and followed by the turn itself is homotopic to the
path that rests at the whole square. -/
theorem rev_concat_fullTurn_homotopic :
    Homotopic
      (concat (rev fun t (_ : Fin 1) => fullTurn t) (fun t (_ : Fin 1) => fullTurn t))
      (fun _ _ => one) := by
  have e : (fun _ : ℝ => (fun t (_ : Fin 1) => fullTurn t) 1) = fun _ _ => one := by
    simp [fullTurn_one]
  rw [← e]
  exact isPath_fullTurn.rev_concat_homotopic

end Block

end RibbonGraphB
