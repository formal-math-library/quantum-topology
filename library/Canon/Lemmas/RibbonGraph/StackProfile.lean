/-
A ribbon diagram with vertical ribbons above it is the diagram at other heights.
-/
import Canon.Lemmas.RibbonGraph.StackLaws

/-!
# Vertical ribbons above a diagram

Near its bottom and its top a ribbon diagram consists of vertical ribbons.  So vertical ribbons
above it only change its heights, and near the bottom and the top the heights need not change.

## Main results

* `RibbonGraphB.exists_increasing_eqOn`: an increasing function that is given in the middle.
* `RibbonGraphB.Diagram.IsStack.exists_map_heightMap`: vertical ribbons above a diagram.
-/

open CategoryTheory MonoidalCategory Set Filter Function
open scoped Topology ContDiff

universe v u

namespace RibbonGraphB

/-- A smooth increasing function that maps `[p, q]` into the interior of the unit interval can be
changed near the ends of this interval so that it is the identity there. -/
theorem exists_increasing_eqOn {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hd : ∀ t, 0 < deriv f t)
    {p q : ℝ} (hp : 0 < p) (hq : q < 1) (hpq : p ≤ q) (h0 : 0 < f p) (h1 : f q < 1) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, 0 < deriv g t) ∧ Surjective g ∧ (∀ᶠ t in 𝓝 0, g t = t) ∧
      (∀ᶠ t in 𝓝 1, g t = t) ∧ ∀ t ∈ Icc p q, g =ᶠ[𝓝 t] f := by
  have hid (t : ℝ) : 0 < deriv id t := by simp
  obtain ⟨p', hp', h0', hp0⟩ := (((hf.continuous.tendsto p).eventually (lt_mem_nhds h0)).and
    (lt_mem_nhds hp)).exists_lt
  obtain ⟨q', hq', h1', hq1⟩ := (((hf.continuous.tendsto q).eventually (gt_mem_nhds h1)).and
    (gt_mem_nhds hq)).exists_gt
  obtain ⟨a, ha, ha'⟩ := exists_between (lt_min hp0 h0')
  obtain ⟨b, hb, hb'⟩ := exists_between (max_lt hq1 h1')
  obtain ⟨h, hh, hh', e, e'⟩ := exists_smooth_increasing_glue contDiff_id hf hid hd
    (ha'.trans_le (min_le_left _ _)) (ha'.trans_le (min_le_right _ _))
  obtain ⟨g, hg, hg', i, i'⟩ := exists_smooth_increasing_glue hh contDiff_id hh' hid
    ((le_max_left _ _).trans_lt hb)
    ((e' q' (by linarith)).trans_lt ((le_max_right _ _).trans_lt hb))
  have hl (t : ℝ) (ht : t ≤ a) : g t = t := (i t (by
    have := ha'.trans_le (min_le_left _ _)
    linarith)).trans (e t ht)
  refine ⟨g, hg, hg', (strictMono_surjective_of_eq_id hg hg' hl i').2, ?_, ?_, fun t ht => ?_⟩
  · filter_upwards [Iic_mem_nhds ha] with t ht using hl t ht
  · filter_upwards [Ici_mem_nhds hb'] with t ht using i' t ht
  · filter_upwards [Icc_mem_nhds (hp'.trans_le ht.1) (ht.2.trans_lt hq')] with s hs
    exact (i s hs.2).trans (e' s hs.1)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of a figure at new heights. -/
theorem Figure.mem_map_heightMap_iff (T : Figure C) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hd : ∀ t, 0 < deriv f t) (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) {s : ℝ}
    (hs : f s = z.1.2.2) :
    z ∈ (T.map (heightMap f)).1 ↔ relevel s (1 / deriv f s) z ∈ T.1 := by
  rw [Figure.map_heightMap_fst _ (hf.differentiable (by simp))]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain rfl := (strictMono_of_deriv_pos hd).injective hs
    beta_reduce
    rwa [relevel_relevel, relevel_eq_self w rfl (one_div_mul_cancel (hd _).ne')]
  · intro h
    refine ⟨_, h, ?_⟩
    beta_reduce
    rw [relevel_relevel, relevel_height]
    exact relevel_eq_self z hs (mul_one_div_cancel (hd s).ne')

/-- **Vertical ribbons above a diagram**, at new heights, only change the heights of the diagram,
and not near the bottom and the top. -/
theorem Diagram.IsStack.exists_map_heightMap {F : Diagram A B} {E : Diagram B B} {S : Diagram A B}
    (h : F.IsStack E S) (hE : E.IsVertical) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hd : ∀ t, 0 < deriv f t) (hs : Surjective f) (h0 : f 0 = 0) (h1 : f 1 = 1) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, 0 < deriv g t) ∧ (∀ᶠ t in 𝓝 0, g t = t) ∧
      (∀ᶠ t in 𝓝 1, g t = t) ∧ S.figure.map (heightMap f) = F.figure.map (heightMap g) := by
  have hE : E.figure = B.cylinder := hE
  obtain ⟨δ, hδ⟩ := F.exists_isCollar
  have hδp := hδ.pos
  have hδl := hδ.lt
  have hm := strictMono_of_deriv_pos hd
  have hhalf (t : ℝ) : HasDerivAt (fun t => f (t / 2)) (deriv f (t / 2) * (1 / 2)) t :=
    (hf.differentiable (by simp) (t / 2)).hasDerivAt.comp t ((hasDerivAt_id t).div_const 2)
  obtain ⟨g, hg, hg', hgs, g0, g1, hfg⟩ := exists_increasing_eqOn (p := δ) (q := 1 - δ)
    (hf.comp (contDiff_id.div_const 2)) (fun t => by
      rw [show (f ∘ fun t => id t / 2) = fun t => f (t / 2) from rfl, (hhalf t).deriv]
      exact mul_pos (hd _) one_half_pos) hδp (by linarith) (by linarith)
    (h0.symm.trans_lt (hm (by simpa using half_pos hδp)))
    ((hm (show (1 - δ) / 2 < 1 by linarith)).trans_eq h1)
  have hm' := strictMono_of_deriv_pos hg'
  refine ⟨g, hg, hg', g0, g1, Prod.ext (Set.ext fun z => ?_) ?_⟩
  · obtain ⟨a, ha⟩ := hs z.1.2.2
    obtain ⟨b, hb⟩ := hgs z.1.2.2
    have hab : f a = g b := ha.trans hb.symm
    have hda := one_div_pos.2 (hd a)
    have hdb := one_div_pos.2 (hg' b)
    have h₀ : 0 ≤ a ↔ 0 ≤ b := by
      rw [← hm.le_iff_le, ← hm'.le_iff_le (a := 0), h0, g0.self_of_nhds, hab]
    have h₁ : a ≤ 1 ↔ b ≤ 1 := by
      rw [← hm.le_iff_le, ← hm'.le_iff_le (b := 1), h1, g1.self_of_nhds, hab]
    rw [Figure.mem_map_heightMap_iff _ hf hd z ha, Figure.mem_map_heightMap_iff _ hg hg' z hb,
      h.relevel_mem_iff, hE, B.relevel_mem_cylinder_iff (mul_pos two_pos hda)]
    obtain hb₁ | hb₁ := le_total b δ
    · have ha₁ : a ≤ δ / 2 := hm.le_iff_le.1 (hab.trans_le ((hm'.monotone hb₁).trans_eq
        (hfg δ ⟨le_rfl, by linarith⟩).self_of_nhds))
      rw [hδ.bot z (by linarith) (mul_pos two_pos hda), hδ.bot z hb₁ hdb, ← h₀]
      exact ⟨fun h => h.elim (fun h => ⟨by linarith [h.1], h.2⟩) fun h => by linarith [h.1.1],
        fun h => Or.inl ⟨by linarith [h.1], h.2⟩⟩
    obtain hb₂ | hb₂ := le_total b (1 - δ)
    · have h₂ := hfg b ⟨hb₁, hb₂⟩
      obtain rfl : a = b / 2 := hm.injective (hab.trans h₂.self_of_nhds)
      have h₃ : deriv g b = deriv f (b / 2) * (1 / 2) := h₂.deriv_eq.trans (hhalf b).deriv
      rw [show 2 * (b / 2) = b by ring, show 2 * (1 / deriv f (b / 2)) = 1 / deriv g b by
        rw [h₃]; ring]
      exact or_iff_left fun h => by linarith [h.1.1]
    · have ha₂ : (1 - δ) / 2 ≤ a := hm.le_iff_le.1 (((hfg (1 - δ) ⟨by linarith, le_rfl⟩
        ).self_of_nhds.symm.trans_le (hm'.monotone hb₂)).trans_eq hab.symm)
      rw [hδ.top z (by linarith) (mul_pos two_pos hda), hδ.top z hb₂ hdb, ← h₁]
      exact ⟨fun h => h.elim (fun h => ⟨by linarith [h.1], h.2⟩)
          fun h => ⟨by linarith [h.1.2], h.2⟩,
        fun h => (le_total (2 * a) 1).imp (fun h' => ⟨h', h.2⟩) fun h' =>
          ⟨⟨by linarith, by linarith [h.1]⟩, h.2⟩⟩
  · change (fun w => (heightMap f ∘ w.1, w.2)) '' S.figure.2 =
      (fun w => (heightMap g ∘ w.1, w.2)) '' F.figure.2
    rw [h.coupons, hE, show B.cylinder.2 = ∅ from rfl, image_empty, union_empty, image_image]
    refine image_congr fun w hw => Prod.ext (funext fun q => Prod.ext rfl (Prod.ext rfl ?_)) rfl
    have := hδ.coupon w hw q
    exact (congrArg f (by simp [squeeze, level])).trans
      (hfg _ ⟨this.1.le, this.2.le⟩).self_of_nhds.symm

end RibbonGraphB
