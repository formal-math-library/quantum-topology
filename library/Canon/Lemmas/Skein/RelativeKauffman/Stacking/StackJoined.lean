/-
The relative Kauffman skein module of the cylinder: the pieces of a stack are joined.
-/
import Canon.Lemmas.Skein.RelativeKauffman.Stacking.StackMaps
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.ClosureIsotopy
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Outer
import Canon.Lemmas.Skein.EndGluing.Basic

/-!
# The pieces of a stack of two straight links are joined

The rectangles of two families of straight relative links of the cylinder, the first family
carried to the upper half-size copy of the cylinder and the second to the lower one, are
rectangles joined at their ends in the sense of `Skein.EndGluing.IsJoined`: an end of a rectangle
of the upper copy at a framed point of the lower line lies on the axis, where it meets the end
of the rectangle of the lower copy at the mirror framed point, and near this common end the two
rectangles are the two halves of one straight strip.  The ends without a mate are those on the
outer lines.

## Main results

* `Skein.RelKauffmanCylinder.exists_endChart_eq`,
  `Skein.RelKauffmanCylinder.endChart_eq_chordPoint`:
  the ends of the rectangles of a relative link, read inwards.
* `Skein.RelKauffmanCylinder.exists_isJoined_stackPiece`: the pieces of a stack are joined.
-/

open scoped Manifold ContDiff Topology

open Set Function

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

open EndGluing (endChart rect)

variable {k : ℕ} {ξ : Fin k → ℝ → E3}

/-! ## The ends of the rectangles of a relative link -/

section Ends

variable {n m : ℕ} {b : Fin n → ℝ × ℝ → E3} {a : Fin m → ℝ × ℝ → E3}

/-- Every end of a rectangle of a relative link, read inwards, is a framed point run through
against its direction. -/
theorem exists_endChart_eq (h : IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b a) (δ : Fin m × Bool) :
    ∃ i, ∀ t ∈ Icc (-1 : ℝ) 1, endChart a δ (0, t) = ξ i (-t) := by
  obtain ⟨j, e⟩ := δ
  obtain ⟨i, i', hi⟩ := h.2.2.2.2.2.2.2.1 j
  cases e
  · exact ⟨i, fun t ht => by simpa [endChart] using (hi t ht).1⟩
  · refine ⟨i', fun t ht => ?_⟩
    have ht' : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa [endChart] using (hi (-t) ht').2

/-- Every framed point is the end of a rectangle of a relative link. -/
theorem exists_endChart_eq_centre (h : IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b a) (i : Fin k) :
    ∃ δ : Fin m × Bool, endChart a δ (0, 0) = ξ i 0 := by
  obtain ⟨j, hj | hj⟩ := h.2.2.2.2.2.2.2.2 i
  · exact ⟨(j, false), by simpa [endChart] using hj⟩
  · exact ⟨(j, true), by simpa [endChart] using hj⟩

/-- Two ends of rectangles of a relative link with the same centre are the same end. -/
theorem end_eq_of_endChart_eq (h : IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b a) {δ δ' : Fin m × Bool}
    (e : endChart a δ (0, 0) = endChart a δ' (0, 0)) : δ = δ' := by
  obtain ⟨j, c⟩ := δ
  obtain ⟨j', c'⟩ := δ'
  have hemb := h.2.2.2.2.1
  have m0 : ((0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨⟨le_rfl, zero_le_one⟩, by norm_num, by norm_num⟩
  have m1 : ((1 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨⟨zero_le_one, le_rfl⟩, by norm_num, by norm_num⟩
  cases c <;> cases c' <;> simp only [endChart, Bool.false_eq_true, if_false, if_true, sub_zero,
    neg_zero] at e
  · obtain ⟨rfl, -⟩ := hemb j j' _ m0 _ m0 e
    rfl
  · obtain ⟨-, h2⟩ := hemb j j' _ m0 _ m1 e
    simp at h2
  · obtain ⟨-, h2⟩ := hemb j j' _ m1 _ m0 e
    simp at h2
  · obtain ⟨rfl, -⟩ := hemb j j' _ m1 _ m1 e
    rfl

/-- The ends of the rectangles of a straight link, read inwards, run along the chords. -/
theorem endChart_eq_chordPoint {d : ℝ} (hs : IsStraight d a) (δ : Fin m × Bool) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) d) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    endChart a δ (x, t) = chordPoint x (endChart a δ (0, t)) := by
  obtain ⟨j, e⟩ := δ
  cases e
  · simpa [endChart] using (hs j x hx t ht).1
  · have ht' : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa [endChart] using (hs j x hx (-t) ht').2

/-- A point of a rectangle of a relative link on the boundary of the cylinder is a point of one
of its two ends. -/
theorem exists_endChart_eq_of_mem_frontier (h : IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b a) (j : Fin m)
    {q : ℝ × ℝ} (hq : q ∈ rect) (hfr : a j q ∈ frontier cyl) :
    ∃ e : Bool, q.1 = (if e then 1 else 0) ∧
      ∃ t ∈ Icc (-1 : ℝ) 1, a j q = endChart a (j, e) (0, t) := by
  have h1 := ((h.2.2.2.2.2.2.1 j q hq).2).1 ((mem_regionBoundary_cyl_iff_frontier _).2 hfr)
  obtain ⟨q1, q2⟩ := q
  rcases h1 with h0 | h0
  · obtain rfl : q1 = 0 := h0
    exact ⟨false, by simp, q2, hq.2, by simp [endChart]⟩
  · obtain rfl : q1 = 1 := h0
    exact ⟨true, by simp, -q2, ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩, by simp [endChart]⟩

/-- In a family of relative links the ends of the rectangles, read inwards, do not move. -/
theorem endChart_eq_of_isRelFamily (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ)
    {b : ℝ → Fin n → ℝ × ℝ → E3} {a : ℝ → Fin m → ℝ × ℝ → E3} (h : IsRelFamily ξ b a) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (δ : Fin m × Bool) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    endChart (a u) δ (0, t) = endChart (a 0) δ (0, t) := by
  obtain ⟨j, e⟩ := δ
  cases e
  · simpa [endChart] using (end_eq_of_isRelFamily hξ h hu j ht).1
  · have ht' : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa [endChart] using (end_eq_of_isRelFamily hξ h hu j ht').2

end Ends

/-! ## Framed points and their mirror images -/

/-- If the upper copy of a point of a framed point is the lower copy of a point of another, the
first framed point lies on the lower line and the second is its mirror image. -/
theorem IsStackPts.mirror_of_stackUp_eq_stackDown (hξ : IsStackPts ξ) {i i' : Fin k} {s s' : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) (hs' : s' ∈ Icc (-1 : ℝ) 1)
    (h : stackUp (ξ i s) = stackDown (ξ i' s')) :
    (∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 1 = -1) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, ξ i' t = chordPoint 2 (ξ i (-t)) := by
  obtain ⟨p0, p1, q0, q1, e2⟩ := eq_of_stackUp_eq_stackDown (hξ.mem_cyl i hs) (hξ.mem_cyl i' hs') h
  constructor
  · rcases hξ.apply_one i with h1 | h1
    · have := h1 s hs
      rw [p1] at this
      norm_num at this
    · exact h1
  · obtain ⟨i'', hi''⟩ := hξ.mirror i
    have hs'' : -s ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have e : ξ i'' (-s) = ξ i' s' := by
      rw [hi'' (-s) hs'', neg_neg]
      exact ext3 (by simp [p0, q0]) (by simp [p1, q1]; norm_num) (by simpa using e2)
    obtain ⟨rfl, -⟩ := hξ.framed.2.2.1 _ _ _ hs'' _ hs' e
    exact hi''

/-- The upper copy of the centre of a framed point on the lower line is the lower copy of the
centre of its mirror image. -/
theorem stackUp_eq_stackDown_of_mirror {i i' : Fin k}
    (h1 : ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 1 = -1)
    (h2 : ∀ t ∈ Icc (-1 : ℝ) 1, ξ i' t = chordPoint 2 (ξ i (-t))) :
    stackUp (ξ i 0) = stackDown (ξ i' 0) := by
  have t0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [h2 0 t0, neg_zero]
  exact ext3 (by simp) (by simp [h1 0 t0]; norm_num) (by simp)

/-! ## The pieces of a stack -/

variable {n₁ m₁ n₂ m₂ : ℕ}

/-- **The pieces of a stack are joined.**  The pieces of the stack of two families of straight
relative links are joined: an end of a piece of the upper copy on the lower line meets the end
of the piece of the lower copy at the mirror framed point, and these are all the meetings.  The
free ends are those on the outer lines. -/
theorem exists_isJoined_stackPiece (hξ : IsStackPts ξ) {d : ℝ} (hd : 0 < d)
    {b₁ : ℝ → Fin n₁ → ℝ × ℝ → E3} {a₁ : ℝ → Fin m₁ → ℝ × ℝ → E3}
    {b₂ : ℝ → Fin n₂ → ℝ × ℝ → E3} {a₂ : ℝ → Fin m₂ → ℝ × ℝ → E3}
    (h₁ : IsRelFamily ξ b₁ a₁) (hs₁ : ∀ u ∈ Icc (0 : ℝ) 1, IsStraight d (a₁ u))
    (h₂ : IsRelFamily ξ b₂ a₂) (hs₂ : ∀ u ∈ Icc (0 : ℝ) 1, IsStraight d (a₂ u)) :
    ∃ (mate : (Fin m₁ ⊕ Fin m₂) × Bool → Option ((Fin m₁ ⊕ Fin m₂) × Bool)) (ρ : ℝ),
      EndGluing.IsJoined (stackPiece a₁ a₂) mate ρ ∧
      (∀ j e, mate (Sum.inl j, e) = none ↔ endChart (a₁ 0) (j, e) (0, 0) 1 = 1) ∧
      ∀ j e, mate (Sum.inr j, e) = none ↔ endChart (a₂ 0) (j, e) (0, 0) 1 = -1 := by
  classical
  have hfr := hξ.framed
  have hinjξ := hfr.2.2.1
  have hσ : ∀ u : ℝ, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have t0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hneg : ∀ {t : ℝ}, t ∈ Icc (-1 : ℝ) 1 → -t ∈ Icc (-1 : ℝ) 1 := fun {t} ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  -- the framed points at the ends
  choose i₁ hi₁ using fun δ => exists_endChart_eq (h₁.2.2 0 h00) δ
  choose i₂ hi₂ using fun δ => exists_endChart_eq (h₂.2.2 0 h00) δ
  have hi₁' : ∀ (u : ℝ) δ, ∀ t ∈ Icc (-1 : ℝ) 1,
      endChart (a₁ (Real.smoothTransition u)) δ (0, t) = ξ (i₁ δ) (-t) := fun u δ t ht =>
    (endChart_eq_of_isRelFamily hfr h₁ (hσ u) δ ht).trans (hi₁ δ t ht)
  have hi₂' : ∀ (u : ℝ) δ, ∀ t ∈ Icc (-1 : ℝ) 1,
      endChart (a₂ (Real.smoothTransition u)) δ (0, t) = ξ (i₂ δ) (-t) := fun u δ t ht =>
    (endChart_eq_of_isRelFamily hfr h₂ (hσ u) δ ht).trans (hi₂ δ t ht)
  -- distinct ends lie at distinct framed points, and every framed point is an end
  have inj₁ : ∀ δ δ', i₁ δ = i₁ δ' → δ = δ' := fun δ δ' e =>
    end_eq_of_endChart_eq (h₁.2.2 0 h00) (by rw [hi₁ δ 0 t0, hi₁ δ' 0 t0, e])
  have inj₂ : ∀ δ δ', i₂ δ = i₂ δ' → δ = δ' := fun δ δ' e =>
    end_eq_of_endChart_eq (h₂.2.2 0 h00) (by rw [hi₂ δ 0 t0, hi₂ δ' 0 t0, e])
  have surj₁ : ∀ i, ∃ δ, i₁ δ = i := fun i => by
    obtain ⟨δ, hδ⟩ := exists_endChart_eq_centre (h₁.2.2 0 h00) i
    rw [hi₁ δ 0 t0, neg_zero] at hδ
    exact ⟨δ, (hinjξ _ _ _ t0 _ t0 hδ).1⟩
  have surj₂ : ∀ i, ∃ δ, i₂ δ = i := fun i => by
    obtain ⟨δ, hδ⟩ := exists_endChart_eq_centre (h₂.2.2 0 h00) i
    rw [hi₂ δ 0 t0, neg_zero] at hδ
    exact ⟨δ, (hinjξ _ _ _ t0 _ t0 hδ).1⟩
  -- the rectangles near their ends
  have col₁ : ∀ (u : ℝ) δ, ∀ x ∈ Icc (0 : ℝ) d, ∀ t ∈ Icc (-1 : ℝ) 1,
      endChart (a₁ (Real.smoothTransition u)) δ (x, t) = chordPoint x (ξ (i₁ δ) (-t)) :=
    fun u δ x hx t ht => by
      rw [endChart_eq_chordPoint (hs₁ _ (hσ u)) δ hx ht, hi₁' u δ t ht]
  have col₂ : ∀ (u : ℝ) δ, ∀ x ∈ Icc (0 : ℝ) d, ∀ t ∈ Icc (-1 : ℝ) 1,
      endChart (a₂ (Real.smoothTransition u)) δ (x, t) = chordPoint x (ξ (i₂ δ) (-t)) :=
    fun u δ x hx t ht => by
      rw [endChart_eq_chordPoint (hs₂ _ (hσ u)) δ hx ht, hi₂' u δ t ht]
  -- the centres of the ends of the pieces
  have cen₁ : ∀ j e, endChart (stackPiece a₁ a₂ 0) (Sum.inl j, e) (0, 0) =
      stackUp (ξ (i₁ (j, e)) 0) := fun j e => by
    rw [endChart_stackPiece_inl, hi₁' 0 (j, e) 0 t0, neg_zero]
  have cen₂ : ∀ j e, endChart (stackPiece a₁ a₂ 0) (Sum.inr j, e) (0, 0) =
      stackDown (ξ (i₂ (j, e)) 0) := fun j e => by
    rw [endChart_stackPiece_inr, hi₂' 0 (j, e) 0 t0, neg_zero]
  -- two ends are mated: they belong to pieces of different copies and have the same centre
  set Mated : (Fin m₁ ⊕ Fin m₂) × Bool → (Fin m₁ ⊕ Fin m₂) × Bool → Prop := fun δ δ' =>
    δ.1.isLeft ≠ δ'.1.isLeft ∧
      endChart (stackPiece a₁ a₂ 0) δ (0, 0) = endChart (stackPiece a₁ a₂ 0) δ' (0, 0)
    with hMated
  have mated_lr : ∀ j e j' e', Mated (Sum.inl j, e) (Sum.inr j', e') ↔
      (∀ t ∈ Icc (-1 : ℝ) 1, ξ (i₁ (j, e)) t 1 = -1) ∧
        ∀ t ∈ Icc (-1 : ℝ) 1, ξ (i₂ (j', e')) t = chordPoint 2 (ξ (i₁ (j, e)) (-t)) := by
    intro j e j' e'
    constructor
    · rintro ⟨-, hc⟩
      rw [cen₁, cen₂] at hc
      exact hξ.mirror_of_stackUp_eq_stackDown t0 t0 hc
    · rintro ⟨h1, h2⟩
      refine ⟨by simp, ?_⟩
      rw [cen₁, cen₂]
      exact stackUp_eq_stackDown_of_mirror h1 h2
  have mated_symm : ∀ δ δ', Mated δ δ' → Mated δ' δ := fun δ δ' h => ⟨h.1.symm, h.2.symm⟩
  have mated_unique : ∀ δ δ' δ'', Mated δ δ' → Mated δ δ'' → δ' = δ'' := by
    rintro δ ⟨p', e'⟩ ⟨p'', e''⟩ ⟨hl', hc'⟩ ⟨hl'', hc''⟩
    have hc : endChart (stackPiece a₁ a₂ 0) (p', e') (0, 0) =
        endChart (stackPiece a₁ a₂ 0) (p'', e'') (0, 0) := hc'.symm.trans hc''
    rcases p' with j' | j' <;> rcases p'' with j'' | j''
    · rw [cen₁, cen₁] at hc
      have := inj₁ _ _ (hinjξ _ _ _ t0 _ t0 (stackUp_injective hc)).1
      simp only [Prod.mk.injEq] at this
      rw [this.1, this.2]
    · exfalso
      cases hδ : δ.1.isLeft <;> simp [hδ] at hl' hl''
    · exfalso
      cases hδ : δ.1.isLeft <;> simp [hδ] at hl' hl''
    · rw [cen₂, cen₂] at hc
      have := inj₂ _ _ (hinjξ _ _ _ t0 _ t0 (stackDown_injective hc)).1
      simp only [Prod.mk.injEq] at this
      rw [this.1, this.2]
  -- the mate of an end
  set mate : (Fin m₁ ⊕ Fin m₂) × Bool → Option ((Fin m₁ ⊕ Fin m₂) × Bool) := fun δ =>
    if hex : ∃ δ', Mated δ δ' then some hex.choose else none
  have mate_pos : ∀ δ (hex : ∃ δ', Mated δ δ'), mate δ = some hex.choose := fun δ hex =>
    dif_pos hex
  have mate_neg : ∀ δ, (¬ ∃ δ', Mated δ δ') → mate δ = none := fun δ hex => dif_neg hex
  have mate_some : ∀ δ δ', mate δ = some δ' ↔ Mated δ δ' := by
    intro δ δ'
    constructor
    · intro h
      by_cases hex : ∃ δ', Mated δ δ'
      · rw [mate_pos δ hex] at h
        rw [← Option.some.inj h]
        exact hex.choose_spec
      · rw [mate_neg δ hex] at h
        exact absurd h.symm (Option.some_ne_none _)
    · intro h
      have hex : ∃ δ', Mated δ δ' := ⟨δ', h⟩
      rw [mate_pos δ hex]
      exact congrArg some (mated_unique δ _ _ hex.choose_spec h)
  have mate_none : ∀ δ, mate δ = none ↔ ¬ ∃ δ', Mated δ δ' := by
    intro δ
    constructor
    · intro h hex
      rw [mate_pos δ hex] at h
      exact Option.some_ne_none _ h
    · exact mate_neg δ
  -- the strip through a pair of mated ends
  have germ_lr : ∀ j e j' e', Mated (Sum.inl j, e) (Sum.inr j', e') →
      ∃ g : ℝ × ℝ → E3, ContDiff ℝ ∞ g ∧
        ∀ u : ℝ, ∀ x ∈ Icc (0 : ℝ) (min d 1), ∀ t ∈ Icc (-1 : ℝ) 1,
          endChart (stackPiece a₁ a₂ u) (Sum.inl j, e) (x, t) = g (x, t) ∧
            endChart (stackPiece a₁ a₂ u) (Sum.inr j', e') (x, t) = g (-x, -t) := by
    intro j e j' e' hM
    obtain ⟨hlow, hmir⟩ := (mated_lr j e j' e').1 hM
    -- a smooth map of the line which is the framed point on `[-1, 1]`
    obtain ⟨G, hG, hGξ⟩ := SeeleyExtension.exists_contDiff_extension_strip (P := ℝ)
      (fun q : ℝ × ℝ => ξ (i₁ (j, e)) q.2)
      ((contMDiffOn_iff_contDiffOn.1 (hfr.1 (i₁ (j, e)))).comp contDiff_snd.contDiffOn
        fun q hq => hq.2)
    refine ⟨fun q => !₂[0, q.1 / 2, G (0, -q.2) 2], ?_, fun u x hx t ht => ⟨?_, ?_⟩⟩
    · have hG2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => G (0, -q.2) 2 :=
        (contDiff_coord 2).comp (hG.comp (contDiff_const.prodMk contDiff_snd.neg))
      refine contDiff_euclidean.2 fun l => ?_
      fin_cases l
      · simpa using (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ × ℝ => (0 : ℝ))
      · simpa using (contDiff_fst : ContDiff ℝ ∞ fun q : ℝ × ℝ => q.1).div_const 2
      · simpa using hG2
    · rw [endChart_stackPiece_inl, col₁ u (j, e) x ⟨hx.1, hx.2.trans (min_le_left _ _)⟩ t ht]
      have e1 := hGξ 0 (-t) (abs_le.2 (hneg ht))
      exact ext3 (by simp [hξ.line _ _ (hneg ht)]) (by simp [hlow _ (hneg ht)])
        (by simp [e1])
    · rw [endChart_stackPiece_inr, col₂ u (j', e') x ⟨hx.1, hx.2.trans (min_le_left _ _)⟩ t ht,
        hmir _ (hneg ht), neg_neg]
      have e1 := hGξ 0 t (abs_le.2 ht)
      exact ext3 (by simp [hξ.line _ _ ht]) (by simp [hlow _ ht]; ring) (by simp [e1])
  refine ⟨mate, min d 1, ⟨lt_min hd one_pos, min_le_right _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact fun δ δ' h => (mate_some _ _).2 (mated_symm _ _ ((mate_some _ _).1 h))
  · exact fun δ h => ((mate_some _ _).1 h).1 rfl
  · -- smooth
    intro p
    have hst : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
        ((Real.smoothTransition q.1, q.2) : ℝ × ℝ × ℝ) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
    have hmaps : ∀ q ∈ (univ : Set ℝ) ×ˢ rect, ((Real.smoothTransition q.1, q.2) : ℝ × ℝ × ℝ) ∈
        (univ : Set ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := fun q hq => ⟨mem_univ _, hq.2⟩
    rcases p with j | j
    · exact contDiff_stackUp.comp_contDiffOn ((h₁.2.1 j).comp hst.contDiffOn hmaps)
    · exact contDiff_stackDown.comp_contDiffOn ((h₂.2.1 j).comp hst.contDiffOn hmaps)
  · -- immersed
    intro u p x hx
    have key : ∀ {f : E3 → E3} {c : ℝ × ℝ → E3}, ContDiff ℝ ∞ f →
        (∀ y, Injective (fderiv ℝ f y)) → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E3) ∞ c rect →
        Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E3) c rect x) →
        Injective (fderivWithin ℝ (fun q => f (c q)) rect x) := by
      intro f c hf hfd hc hcd
      rw [mfderivWithin_eq_fderivWithin] at hcd
      have hu : UniqueDiffWithinAt ℝ rect x :=
        (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num)) x hx
      have hda : DifferentiableWithinAt ℝ c rect x :=
        ((contMDiffOn_iff_contDiffOn.1 hc).differentiableOn (by simp)) x hx
      have h3 : fderivWithin ℝ (fun q => f (c q)) rect x =
          (fderiv ℝ f (c x)).comp (fderivWithin ℝ c rect x) :=
        fderiv_comp_fderivWithin x ((hf.differentiable (by simp)) _) hda hu
      rw [h3]
      exact (hfd _).comp hcd
    rcases p with j | j
    · exact key contDiff_stackUp injective_fderiv_stackUp ((h₁.2.2 _ (hσ u)).2.2.1 j)
        ((h₁.2.2 _ (hσ u)).2.2.2.1 j x hx)
    · exact key contDiff_stackDown injective_fderiv_stackDown ((h₂.2.2 _ (hσ u)).2.2.1 j)
        ((h₂.2.2 _ (hσ u)).2.2.2.1 j x hx)
  · -- the two halves of one strip
    intro δ δ' hm
    have hM := (mate_some _ _).1 hm
    obtain ⟨p, e⟩ := δ
    obtain ⟨p', e'⟩ := δ'
    rcases p with j | j <;> rcases p' with j' | j'
    · exact absurd rfl hM.1
    · exact germ_lr j e j' e' hM
    · obtain ⟨g, hg, hgr⟩ := germ_lr j' e' j e (mated_symm _ _ hM)
      refine ⟨fun q => g (-q.1, -q.2), hg.comp (by fun_prop), fun u x hx t ht => ?_⟩
      have := hgr u x hx t ht
      exact ⟨this.2, by simpa using this.1⟩
    · exact absurd rfl hM.1
  · -- two pieces meet only along mated ends
    intro u p p' x hx x' hx' hxx
    have P₁ := h₁.2.2 _ (hσ u)
    have P₂ := h₂.2.2 _ (hσ u)
    have cross : ∀ (j : Fin m₁) (j' : Fin m₂) (x x' : ℝ × ℝ), x ∈ rect → x' ∈ rect →
        stackUp (a₁ (Real.smoothTransition u) j x) =
          stackDown (a₂ (Real.smoothTransition u) j' x') →
        ∃ e e', Mated (Sum.inl j, e) (Sum.inr j', e') ∧ x.1 = (if e then 1 else 0) ∧
          x'.1 = (if e' then 1 else 0) := by
      intro j j' x x' hx hx' hxx
      have hc1 := (P₁.2.2.2.2.2.2.1 j x hx).1
      have hc2 := (P₂.2.2.2.2.2.2.1 j' x' hx').1
      obtain ⟨p0, p1, q0, q1, -⟩ := eq_of_stackUp_eq_stackDown hc1 hc2 hxx
      have hf1 : a₁ (Real.smoothTransition u) j x ∈ frontier cyl :=
        mem_frontier_cyl hc1 (Or.inl (by rw [p0, p1]; norm_num))
      have hf2 : a₂ (Real.smoothTransition u) j' x' ∈ frontier cyl :=
        mem_frontier_cyl hc2 (Or.inl (by rw [q0, q1]; norm_num))
      obtain ⟨e, he, t, ht, hpt⟩ := exists_endChart_eq_of_mem_frontier P₁ j hx hf1
      obtain ⟨e', he', t', ht', hpt'⟩ := exists_endChart_eq_of_mem_frontier P₂ j' hx' hf2
      rw [hpt, hpt', hi₁' u (j, e) t ht, hi₂' u (j', e') t' ht'] at hxx
      exact ⟨e, e', (mated_lr j e j' e').2
        (hξ.mirror_of_stackUp_eq_stackDown (hneg ht) (hneg ht') hxx), he, he'⟩
    rcases p with j | j <;> rcases p' with j' | j'
    · obtain ⟨rfl, rfl⟩ := P₁.2.2.2.2.1 j j' x hx x' hx' (stackUp_injective hxx)
      exact Or.inl ⟨rfl, rfl⟩
    · obtain ⟨e, e', hM, he, he'⟩ := cross j j' x x' hx hx' hxx
      exact Or.inr ⟨e, e', (mate_some _ _).2 hM, he, he'⟩
    · obtain ⟨e', e, hM, he', he⟩ := cross j' j x' x hx' hx hxx.symm
      exact Or.inr ⟨e, e', (mate_some _ _).2 (mated_symm _ _ hM), he, he'⟩
    · obtain ⟨rfl, rfl⟩ := P₂.2.2.2.2.1 j j' x hx x' hx' (stackDown_injective hxx)
      exact Or.inl ⟨rfl, rfl⟩
  · -- the free ends of the upper pieces
    intro j e
    rw [mate_none, hi₁ (j, e) 0 t0, neg_zero]
    constructor
    · intro hno
      by_contra hne
      have hlow : ∀ t ∈ Icc (-1 : ℝ) 1, ξ (i₁ (j, e)) t 1 = -1 :=
        (hξ.apply_one _).resolve_left fun h => hne (h 0 t0)
      obtain ⟨i', hi'⟩ := hξ.mirror (i₁ (j, e))
      obtain ⟨⟨j', e'⟩, hδ⟩ := surj₂ i'
      exact hno ⟨(Sum.inr j', e'), (mated_lr j e j' e').2 ⟨hlow, by rw [hδ]; exact hi'⟩⟩
    · rintro hup ⟨⟨p', e'⟩, hM⟩
      rcases p' with j' | j'
      · exact hM.1 rfl
      · have := ((mated_lr j e j' e').1 hM).1 0 t0
        rw [hup] at this
        norm_num at this
  · -- the free ends of the lower pieces
    intro j e
    rw [mate_none, hi₂ (j, e) 0 t0, neg_zero]
    constructor
    · intro hno
      by_contra hne
      have hupp : ∀ t ∈ Icc (-1 : ℝ) 1, ξ (i₂ (j, e)) t 1 = 1 :=
        (hξ.apply_one _).resolve_right fun h => hne (h 0 t0)
      obtain ⟨i, hi⟩ := hξ.mirror (i₂ (j, e))
      obtain ⟨⟨j', e'⟩, hδ⟩ := surj₁ i
      refine hno ⟨(Sum.inl j', e'), mated_symm _ _ ((mated_lr j' e' j e).2
        ⟨fun t ht => ?_, fun t ht => ?_⟩)⟩
      · rw [hδ, hi t ht]
        simp [hupp _ (hneg ht)]
        norm_num
      · rw [hδ, hi (-t) (hneg ht), neg_neg]
        exact ext3 (by simp) (by simp; ring) (by simp)
    · rintro hlow ⟨⟨p', e'⟩, hM⟩
      rcases p' with j' | j'
      · obtain ⟨h1, h2⟩ := (mated_lr j' e' j e).1 (mated_symm _ _ hM)
        have h3 : ξ (i₂ (j, e)) 0 1 = 1 := by
          rw [h2 0 t0, neg_zero]
          simp [h1 0 t0]
          norm_num
        rw [hlow] at h3
        norm_num at h3
      · exact hM.1 rfl

end RelKauffmanCylinder

end Skein
