import Canon.Other.Proofs.Lemmas.Braid.Braiding.Origin

/-!
# An origin far to the left of rising arcs

Seen from a point far to the left, arcs along which the ordinate increases run anticlockwise, and
arcs at different ordinates lie in different directions.

## Main results

* `Canon.Braiding.exists_farOrigin`
-/

noncomputable section

open Set Filter

namespace Canon.Braiding

open Link (planeCross)

/-- A positive multiple of a large number outweighs anything bounded. -/
private theorem eventually_pos_atTop {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {f g : X → ℝ} (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (h : ∀ x ∈ K, 0 < f x) : ∀ᶠ R in atTop, ∀ x ∈ K, 0 < f x * R + g x := by
  obtain ⟨B, hB⟩ := (hK.image_of_continuousOn (hg.neg.div hf fun x hx => (h x hx).ne')).bddAbove
  filter_upwards [eventually_gt_atTop B] with R hR x hx
  have := (div_le_iff₀ (h x hx)).1 (hB ⟨x, hx, rfl⟩)
  simp only [Pi.neg_apply] at this
  nlinarith [mul_lt_mul_of_pos_right hR (h x hx)]

variable {L : Link}

/-- From far to the left a rising arc turns anticlockwise. -/
private theorem eventually_turn (c : Fin L.numComponents) {s : Set ℝ} (hs : IsCompact s)
    (h : ∀ t ∈ s, 0 < (deriv (L.shadow c) t).2) :
    ∀ᶠ R in atTop, ∀ t ∈ s, ∀ y ∈ Icc (-1 : ℝ) 1,
      0 < planeCross (L.shadow c t - (-R, y)) (deriv (L.shadow c) t) := by
  have h₁ := (L.contDiff_shadow_infty c).continuous
  have h₂ := (L.contDiff_deriv_shadow c).continuous
  filter_upwards [eventually_pos_atTop (hs.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1)))
    (f := fun x => (deriv (L.shadow c) x.1).2)
    (g := fun x => (L.shadow c x.1).1 * (deriv (L.shadow c) x.1).2 -
      ((L.shadow c x.1).2 - x.2) * (deriv (L.shadow c) x.1).1)
    (h₂.comp continuous_fst).snd.continuousOn
    (((h₁.comp continuous_fst).fst.mul (h₂.comp continuous_fst).snd).sub
      (((h₁.comp continuous_fst).snd.sub continuous_snd).mul
        (h₂.comp continuous_fst).fst)).continuousOn fun x hx => h _ hx.1] with R hR t ht y hy
  have := hR (t, y) ⟨ht, hy⟩
  simp only [planeCross, Prod.fst_sub, Prod.snd_sub] at this ⊢
  linarith

/-- For rising arcs some origin far to the left centres the link so that they turn anticlockwise
and lie to the right of it, and arcs at different ordinates are seen along different lines. -/
theorem exists_farOrigin (hL : L.IsGeneric) {ι : Type*} [Finite ι] (c : ι → Fin L.numComponents)
    (a b : ι → ℝ) (hrise : ∀ x, ∀ t ∈ Icc (a x) (b x), 0 < (deriv (L.shadow (c x)) t).2) :
    ∃ o : ℝ × ℝ, (L.move (.translation !₂[-o.1, -o.2, 0])).IsGeneric ∧
      (L.move (.translation !₂[-o.1, -o.2, 0])).IsCentred ∧
      (∀ x, ∀ t ∈ Icc (a x) (b x), o.1 < (L.shadow (c x) t).1 ∧
        0 < planeCross (L.shadow (c x) t - o) (deriv (L.shadow (c x)) t)) ∧
      ∀ x y, (∀ t ∈ Icc (a x) (b x), ∀ t' ∈ Icc (a y) (b y),
          (L.shadow (c x) t).2 ≠ (L.shadow (c y) t').2) →
        ∀ t ∈ Icc (a x) (b x), ∀ t' ∈ Icc (a y) (b y),
          planeCross (L.shadow (c x) t - o) (L.shadow (c y) t' - o) ≠ 0 := by
  have hX := fun e => (L.contDiff_shadow_infty e).continuous
  have r₁ := eventually_all.2 fun x =>
    eventually_turn (c x) (isCompact_Icc (a := a x) (b := b x)) (hrise x)
  have r₂ := eventually_all.2 fun x => eventually_pos_atTop (f := fun _ => (1 : ℝ))
    (g := fun t => (L.shadow (c x) t).1) (isCompact_Icc (a := a x) (b := b x)) continuousOn_const
    (hX _).fst.continuousOn fun _ _ => one_pos
  have r₃ : ∀ᶠ R in atTop, ∀ x y, (∀ t ∈ Icc (a x) (b x), ∀ t' ∈ Icc (a y) (b y),
      (L.shadow (c x) t).2 ≠ (L.shadow (c y) t').2) →
      ∀ t ∈ Icc (a x) (b x), ∀ t' ∈ Icc (a y) (b y), ∀ u ∈ Icc (-1 : ℝ) 1,
        planeCross (L.shadow (c x) t - (-R, u)) (L.shadow (c y) t' - (-R, u)) ≠ 0 := by
    refine eventually_all.2 fun x => eventually_all.2 fun y =>
      eventually_imp_distrib_left.2 fun hxy => ?_
    have h₁ := hX (c x)
    have h₂ := hX (c y)
    let p : ℝ × ℝ × ℝ → ℝ × ℝ := fun z => L.shadow (c x) z.1
    let q : ℝ × ℝ × ℝ → ℝ × ℝ := fun z => L.shadow (c y) z.2.1
    have hp : Continuous p := h₁.comp continuous_fst
    have hq : Continuous q := h₂.comp (continuous_fst.comp continuous_snd)
    have hu : Continuous fun z : ℝ × ℝ × ℝ => z.2.2 := continuous_snd.comp continuous_snd
    filter_upwards [eventually_pos_atTop
      ((isCompact_Icc (a := a x) (b := b x)).prod
        ((isCompact_Icc (a := a y) (b := b y)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))))
      (f := fun z => ((q z).2 - (p z).2) ^ 2)
      (g := fun z => ((q z).2 - (p z).2) *
        ((p z).1 * ((q z).2 - z.2.2) - ((p z).2 - z.2.2) * (q z).1))
      ((hq.snd.sub hp.snd).pow 2).continuousOn
      ((hq.snd.sub hp.snd).mul ((hp.fst.mul (hq.snd.sub hu)).sub
        ((hp.snd.sub hu).mul hq.fst))).continuousOn fun z hz => sq_pos_of_ne_zero
        (sub_ne_zero.2 (hxy _ hz.1 _ hz.2.1).symm)] with R hR t ht t' ht' u hu e
    have := hR (t, t', u) ⟨ht, ht', hu⟩
    simp only [planeCross, Prod.fst_sub, Prod.snd_sub, p, q] at this e
    refine this.ne' ?_
    linear_combination ((L.shadow (c y) t').2 - (L.shadow (c x) t).2) * e
  choose tc htc using exists_pos_snd hL
  have r₄ := eventually_all.2 fun e : Fin L.numComponents =>
    eventually_turn e (isCompact_singleton (x := tc e)) fun t ht => by
      rw [mem_singleton_iff.1 ht]; exact htc e
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (r₁.and (r₂.and (r₃.and r₄)))
  obtain ⟨o, ⟨hox, hoy⟩, ho⟩ := exists_origin_mem (L := L) (isOpen_Iio.prod isOpen_Ioo)
    (U := Iio (-R₀) ×ˢ Ioo (-1 : ℝ) 1) ⟨(-R₀ - 1, 0), by simp⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hR₀ (-o.1) (by linarith [mem_Iio.1 hox])
  have hoy' : o.2 ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hoy
  have hoo : ((- -o.1, o.2) : ℝ × ℝ) = o := by simp
  obtain ⟨hg, hc⟩ := isCentred_move_translation (L := L) hL (o := o) fun e =>
    ⟨ho e, tc e, hoo ▸ h₄ e _ rfl _ hoy'⟩
  exact ⟨o, hg, hc, fun x t ht => ⟨by have := h₂ x t ht; linarith, hoo ▸ h₁ x t ht _ hoy'⟩,
    fun x y h t ht t' ht' => hoo ▸ h₃ x y h t ht t' ht' _ hoy'⟩

end Canon.Braiding

end
