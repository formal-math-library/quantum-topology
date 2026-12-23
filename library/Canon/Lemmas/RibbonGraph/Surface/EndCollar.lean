/-
A ribbon diagram over a surface near its bottom and near its top.
-/
import Canon.Lemmas.RibbonGraph.Surface.LevelMap
import Canon.Lemmas.RibbonGraph.Surface.Slicing.Level

/-!
# A diagram near its bottom and near its top

The free bases of a diagram are vertical, so at all heights near `0` and near `1` the diagram
consists of the vertical ribbons over the points of its bottom and of its top, and no coupon
reaches these heights.

## Main statements

* `RibbonGraphB.SurfaceDiagram.exists_end_collar`: the collar.
-/

open CategoryTheory MonoidalCategory Set Function Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

namespace SurfaceDiagram

variable (S : SurfaceDiagram U A B)

/-- At the parameter `s` the ribbon `r` moves vertically over the framed point `a`, with its
framing and colour, upwards in the direction of the ribbon exactly when `a` has direction `+`. -/
def IsVerticalOver (r : Fin S.graph.ribbons) (s : ℝ)
    (a : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × C × Bool) : Prop :=
  S.colouring.ribbon r = a.2.1 ∧ (S.strand r s).1 = a.1.proj ∧
    S.framing r s = ((a.1.snd : ℝ × ℝ).1, (a.1.snd : ℝ × ℝ).2, 0) ∧
    spaceDeriv (S.strand r) s 1 = (0, 0, S.speed r s) ∧
    0 < outward (S.graph.dir r) * outward a.2.2 * S.speed r s

variable {S}

/-- Near a free base a ribbon moves vertically over the point at which it ends. -/
theorem eventually_isVerticalOver {r : Fin S.graph.ribbons} {e top : Bool}
    {a : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × C × Bool} (hcol : S.colouring.ribbon r = a.2.1)
    (hdir : a.2.2 = S.graph.upward (r, e) top)
    (h : IsSurfaceVerticalEnd (S.strand r) (S.framing r) e top a.1) :
    ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] level e, S.IsVerticalOver r s a := by
  obtain ⟨hne, hiff⟩ := S.speed_ne_of_verticalEnd r h
  have hpos : 0 < outward (S.graph.dir r) * outward a.2.2 * S.speed r (level e) := by
    rw [hdir]
    unfold RibbonGraphB.upward
    rcases hne.lt_or_gt with hs | hs
    · have he : ¬e = top := fun he => absurd (hiff.2 he) hs.le.not_gt
      cases e <;> cases top <;> cases S.graph.dir r <;> simp [outward] at he ⊢ <;> linarith
    · have he : e = top := hiff.1 hs
      cases e <;> cases top <;> cases S.graph.dir r <;> simp [outward] at he ⊢ <;> linarith
  have hsign : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] level e,
      0 < outward (S.graph.dir r) * outward a.2.2 * S.speed r s :=
    (((S.continuous_speed r).const_mul _).continuousAt.eventually
      (lt_mem_nhds hpos)).filter_mono nhdsWithin_le_nhds
  filter_upwards [eventually_eventually_nhdsWithin.2 h.2.2, h.2.2, hsign, self_mem_nhdsWithin]
    with s hs hs' hsp hsI
  obtain ⟨h1, h2⟩ := spaceDeriv_horizontal_eq_zero hsI
    ((S.strand_contMDiff r).1.mdifferentiableAt (by simp))
    (hs.mono fun y hy => hy.1.trans hs'.1.symm)
  exact ⟨hcol, hs'.1, hs'.2.trans h.2.1, Prod.ext h1 (Prod.ext h2 (S.spaceDeriv_snd_snd r s)),
    hsp⟩

/-- The part of the figure at a parameter at which a ribbon is vertical over a point is the part
of the vertical ribbon over the point at that height. -/
theorem IsVerticalOver.fibre_iff {r : Fin S.graph.ribbons} {s : ℝ}
    {a : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × C × Bool} (h : S.IsVerticalOver r s a)
    (z : (M × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    (∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ w : ℝ,
      z = (S.strand r s, (x * outward (S.graph.dir r)) • spaceDeriv (S.strand r) s 1,
        y • S.framing r s + w • spaceDeriv (S.strand r) s 1, S.colouring.ribbon r)) ↔
    ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ w : ℝ,
      z = ((a.1.proj, (S.strand r s).2), (0, 0, x * outward a.2.2),
        (y * (a.1.snd : ℝ × ℝ).1, y * (a.1.snd : ℝ × ℝ).2, w), a.2.1) := by
  obtain ⟨hcol, hp, hfr, hvel, hpos⟩ := h
  have hne : S.speed r s ≠ 0 := fun h0 => by rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
  have hsq : outward a.2.2 * outward a.2.2 = 1 := by cases a.2.2 <;> simp [outward]
  constructor
  · rintro ⟨x, hx, y, hy, w, rfl⟩
    refine ⟨x * (outward (S.graph.dir r) * outward a.2.2 * S.speed r s), mul_pos hx hpos, y, hy,
      w * S.speed r s, ?_⟩
    rw [hvel, hfr]
    refine Prod.ext (Prod.ext hp rfl) (Prod.ext ?_ (Prod.ext ?_ hcol))
    · refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
      simp only [Prod.smul_snd, smul_eq_mul]
      linear_combination (-(x * outward (S.graph.dir r) * S.speed r s)) * hsq
    · exact Prod.ext (by simp) (Prod.ext (by simp) (by simp))
  · rintro ⟨x, hx, y, hy, w, rfl⟩
    have hk : outward (S.graph.dir r) * S.speed r s =
        outward (S.graph.dir r) * outward a.2.2 * S.speed r s * outward a.2.2 := by
      linear_combination (-(outward (S.graph.dir r) * S.speed r s)) * hsq
    refine ⟨x / (outward (S.graph.dir r) * outward a.2.2 * S.speed r s), div_pos hx hpos, y, hy,
      w / S.speed r s, ?_⟩
    rw [hvel, hfr]
    refine Prod.ext (Prod.ext hp.symm rfl) (Prod.ext ?_ (Prod.ext ?_ hcol.symm))
    · refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
      simp only [Prod.smul_snd, smul_eq_mul]
      rw [mul_assoc, hk, ← mul_assoc, div_mul_cancel₀ _ hpos.ne']
    · refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
      simp [div_mul_cancel₀ _ hne]

variable (S)

/-- A ribbon that comes close to the height of the bottom or of the top is vertical there, over
a point of that boundary. -/
theorem eventually_forall_isVerticalOver (top : Bool) (r : Fin S.graph.ribbons) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, |(S.strand r s).2 - level top| ≤ δ →
      ∃ a ∈ (if top then B else A).pts, S.IsVerticalOver r s a := by
  set O : Set ℝ := {s | ∀ᶠ y in 𝓝 s,
    y ∈ Icc (0 : ℝ) 1 → ∃ a ∈ (if top then B else A).pts, S.IsVerticalOver r y a} with hO
  have hcont : Continuous fun s => |(S.strand r s).2 - level top| :=
    ((S.strand_contMDiff r).2.continuous.sub continuous_const).abs
  have hpos : ∀ s ∈ Icc (0 : ℝ) 1 \ O, 0 < |(S.strand r s).2 - level top| := by
    rintro s ⟨hs, hsO⟩
    refine abs_pos.2 (sub_ne_zero.2 fun h => hsO ?_)
    obtain ⟨e, rfl, a, ha, h1, h2, h3⟩ := S.exists_free_of_height_eq_level r hs h
    exact (eventually_nhdsWithin_iff.1 (eventually_isVerticalOver h1 h2 h3)).mono
      fun y hy hyI => ⟨a, ha, hy hyI⟩
  obtain ⟨δ₀, hδ₀, hle⟩ := (isCompact_Icc.diff isOpen_setOfPred_eventually_nhds).exists_forall_le'
    hcont.continuousOn hpos
  filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hδ₀)] with δ hδ s hs hsδ
  by_contra hcon
  exact absurd (hle s ⟨hs, fun hsO => hcon (hsO.self_of_nhds hs)⟩) (by linarith)

/-- Over every point of the bottom or of the top all heights close to that boundary are reached
by a ribbon that is vertical there over the point. -/
theorem eventually_exists_isVerticalOver (top : Bool)
    {a : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × C × Bool} (ha : a ∈ (if top then B else A).pts) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, |t - level top| ≤ δ →
      ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, (S.strand r s).2 = t ∧ S.IsVerticalOver r s a := by
  obtain ⟨⟨r, e⟩, -, hpos⟩ := S.boundary_covered top a ha
  obtain ⟨e', he', a', ha', h1, h2, h3⟩ :=
    S.exists_free_of_height_eq_level r (level_mem_Icc e) (top := top) (congrArg Prod.snd hpos)
  obtain rfl := level_injective he'
  obtain rfl : a = a' := (if top then B else A).position_injective a ha a' ha'
    ((congrArg Prod.fst hpos).symm.trans (congrArg Prod.fst h3.1))
  obtain ⟨ε, hε, hzone⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 (eventually_isVerticalOver h1 h2 h3))
  -- a parameter inside the zone, and its height
  set η : ℝ := min (ε / 2) (1 / 2) with hη
  have hη0 : 0 < η := lt_min (half_pos hε) (by norm_num)
  have hη1 : η ≤ 1 / 2 := min_le_right _ _
  have hηε : η < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  set s₁ : ℝ := if e then 1 - η else η with hs₁
  have hs₁I : s₁ ∈ Ioo (0 : ℝ) 1 := by
    cases e <;> simp [hs₁] <;> constructor <;> linarith
  have hh₁ : (S.strand r s₁).2 ∈ Ioo (0 : ℝ) 1 := by
    refine (S.strand_mem r s₁ (Ioo_subset_Icc_self hs₁I) fun e' _ h' => ?_).2
    cases e' <;> simp [level] at h' <;> linarith [hs₁I.1, hs₁I.2]
  have hd : 0 < |(S.strand r s₁).2 - level top| :=
    abs_pos.2 (sub_ne_zero.2 fun h => level_notMem_openUnit top (h ▸ hh₁))
  filter_upwards [nhdsWithin_le_nhds (eventually_le_nhds hd)] with δ hδ t ht htδ
  have hmem : t ∈ uIcc ((S.strand r (level e)).2) ((S.strand r s₁).2) := by
    rw [show (S.strand r (level e)).2 = level top from congrArg Prod.snd hpos]
    have htd := htδ.trans hδ
    cases top <;> simp only [level, Bool.false_eq_true, if_false, if_true, sub_zero] at htd ⊢
    · rw [abs_of_nonneg ht.1, abs_of_pos hh₁.1] at htd
      rw [uIcc_of_le hh₁.1.le]
      exact ⟨ht.1, htd⟩
    · rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.2]), abs_sub_comm,
        abs_of_pos (by linarith [hh₁.2])] at htd
      rw [uIcc_of_ge hh₁.2.le]
      exact ⟨by linarith, ht.2⟩
  obtain ⟨s, hs, hst⟩ := intermediate_value_uIcc (a := level e) (b := s₁)
    (f := fun y => (S.strand r y).2) (S.strand_contMDiff r).2.continuous.continuousOn hmem
  have hsI : s ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc (level_mem_Icc e) (Ioo_subset_Icc_self hs₁I) hs
  refine ⟨r, s, hsI, hst, hzone ?_ hsI⟩
  rw [Real.dist_eq]
  refine (abs_sub_left_of_mem_uIcc hs).trans_lt ?_
  cases e <;> simp [hs₁, level, abs_of_pos hη0] <;> linarith

/-- **The collar of a diagram.** For some `δ < 1 / 2`, at heights within `δ` of the bottom or of
the top the diagram consists of the vertical ribbons over the points of that boundary, and the
coupons lie at heights strictly between `δ` and `1 - δ`. -/
theorem exists_end_collar :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧
      (∀ top z, |z.1.2 - level top| ≤ δ →
        (z ∈ S.figure.1 ↔ z ∈ (if top then B else A).cylinder.1)) ∧
      ∀ w ∈ S.figure.2, ∀ q, (w.1 q).2 ∈ Ioo δ (1 - δ) := by
  have hplaque : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ c, ∀ q ∈ unitSquare,
      (S.plaque c q).2 ∈ Ioo δ (1 - δ) := by
    refine Filter.eventually_all.2 fun c => ?_
    have hcont : Continuous fun q => min (S.plaque c q).2 (1 - (S.plaque c q).2) :=
      (S.plaque_contMDiff c).2.continuous.min
        (continuous_const.sub (S.plaque_contMDiff c).2.continuous)
    obtain ⟨δ₀, hδ₀, hle⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare)
      |>.exists_forall_le' hcont.continuousOn (a := 0) fun q hq =>
        lt_min (S.plaque_mem c q hq).2.1 (by linarith [(S.plaque_mem c q hq).2.2])
    filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hδ₀)] with δ hδ q hq
    have h := le_min_iff.1 (hle q hq)
    exact ⟨by linarith, by linarith⟩
  have hall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ top : Bool,
      (∀ r, ∀ s ∈ Icc (0 : ℝ) 1, |(S.strand r s).2 - level top| ≤ δ →
        ∃ a ∈ (if top then B else A).pts, S.IsVerticalOver r s a) ∧
      ∀ a ∈ (if top then B else A).pts, ∀ t ∈ Icc (0 : ℝ) 1, |t - level top| ≤ δ →
        ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, (S.strand r s).2 = t ∧ S.IsVerticalOver r s a :=
    Filter.eventually_all.2 fun top =>
      (Filter.eventually_all.2 fun r => S.eventually_forall_isVerticalOver top r).and
        ((if top then B else A).finite.eventually_all.2 fun a ha =>
          S.eventually_exists_isVerticalOver top ha)
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < 1 / 2 :=
    nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num))
  obtain ⟨δ, ⟨⟨hδp, hδall⟩, hδ2⟩, hδ⟩ :=
    (((hplaque.and hall).and hsmall).and self_mem_nhdsWithin).exists
  refine ⟨δ, hδ, hδ2, fun top z hz => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨r, s, hs, x, hx, y, hy, w, rfl⟩
    obtain ⟨a, ha, hv⟩ := (hδall top).1 r s hs hz
    obtain ⟨x', hx', y', hy', w', h⟩ := (hv.fibre_iff _).1 ⟨x, hx, y, hy, w, rfl⟩
    exact ⟨a, ha, _, S.snd_mem_Icc_of_mem_support (Or.inl (mem_iUnion.2 ⟨r, s, hs, rfl⟩)),
      x', hx', y', hy', w', h⟩
  · rintro ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩
    obtain ⟨r, s, hs, hst, hv⟩ := (hδall top).2 a ha t ht hz
    obtain ⟨x', hx', y', hy', w', h⟩ := (hv.fibre_iff ((a.1.proj, t), (0, 0, x * outward a.2.2),
      (y * (a.1.snd : ℝ × ℝ).1, y * (a.1.snd : ℝ × ℝ).2, w), a.2.1)).2
        ⟨x, hx, y, hy, w, by rw [hst]⟩
    exact ⟨r, s, hs, x', hx', y', hy', w', h⟩
  · rintro w ⟨c, rfl⟩ q
    exact hδp c q q.2

end SurfaceDiagram

end RibbonGraphB

end
