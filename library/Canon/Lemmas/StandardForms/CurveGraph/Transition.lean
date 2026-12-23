/-
The images of crossings under powers of a stretch map.
-/
import Canon.Lemmas.StandardForms.CurveGraph.Cuts
import Canon.Lemmas.Surface.FlatCover.Stretched

/-!
# The transition between crossings

A crossing occurs in the image of another when a segment of the image is linked to it.  This
depends only on the linking classes and composes like the stretch maps.  As there are boundedly
many classes and, by minimality, each occurs in high images of each, a power of the stretch map
which is bounded by the number of classes alone carries every crossing over all of them.

* `StandardForms.CurveGraph.stretched`, `Occurs`.
* `StandardForms.CurveGraph.exists_sub_crossing`, `occurs_of_linked`, `occurs_comp`,
  `occurs_split`, `occurs_of_le`, `exists_four_marks`.
-/

open Complex Filter Topology Set
open Surface Surface.FlatCover

namespace StandardForms.CurveGraph

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] {D : FlatCover G X}
  {g g' g'' g₁ g₂ : ℝ → X} {a a' a'' b x₀ : ℝ} {Φ Φ₁ Φ₂ : X ≃ₜ X} {θ θ₁ θ₂ : G ≃* G}
  {c c₁ c₂ : ℝ}

/-- The image of a parametrised segment under a map which stretches by `c`. -/
noncomputable def stretched (Φ : X ≃ₜ X) (c : ℝ) (g : ℝ → X) (x : ℝ) : X := Φ (g (x / c))

/-- A segment of the image of `g` is linked to `g'`. -/
def Occurs (D : FlatCover G X) (Φ : X ≃ₜ X) (c : ℝ) (g : ℝ → X) (a : ℝ) (g' : ℝ → X) (a' : ℝ) :
    Prop :=
  ∃ x₀, 0 ≤ x₀ ∧ x₀ + a' ≤ c * a ∧ Linked D (fun x => stretched Φ c g (x + x₀)) g' a'

/-- The powers of a stretch map stretch backwards by the inverse powers. -/
theorem isStretch_pow_symm (hΦ' : D.IsStretch Φ.symm θ.symm c⁻¹) (k : ℕ) :
    D.IsStretch (Φ ^ k).symm ((θ : MulAut G) ^ k : MulAut G).symm (c ^ k)⁻¹ := by
  have h := hΦ'.pow k
  have e1 : (Φ ^ k).symm = Φ.symm ^ k := (inv_pow Φ k).symm
  have e2 : ((θ : MulAut G) ^ k : MulAut G).symm = ((θ.symm : MulAut G) ^ k : MulAut G) :=
    (inv_pow (θ : MulAut G) k).symm
  rw [e1, e2, ← inv_pow]
  exact h

/-- Stretching twice is stretching by the composed map. -/
theorem stretched_pow_add (i j : ℕ) (g : ℝ → X) :
    stretched (Φ ^ i) (c ^ i) (stretched (Φ ^ j) (c ^ j) g) =
      stretched (Φ ^ (i + j)) (c ^ (i + j)) g := by
  funext x
  simp only [stretched, pow_add, div_div]
  rfl

/-- Images of one line stay one line. -/
theorem sameLine_stretched (hc : 0 < c) (hΦ : D.IsStretch Φ θ c) (hs : SameLine G g g' a)
    (hx : 0 ≤ x₀) (hxa : x₀ + b ≤ c * a) :
    ∃ x₁, 0 ≤ x₁ ∧ x₁ + b ≤ c * a ∧
      SameLine G (fun x => stretched Φ c g (x + x₀)) (fun x => stretched Φ c g' (x + x₁)) b := by
  have hmem : ∀ x ∈ Icc 0 b, (x + x₀) / c ∈ Icc 0 a := fun x hx' =>
    ⟨div_nonneg (by linarith [hx'.1]) hc.le, (div_le_iff₀ hc).2 (by linarith [hx'.2])⟩
  obtain ⟨γ, h | h⟩ := hs
  · exact ⟨x₀, hx, hxa, θ γ, Or.inl fun x hx' => by
      simp only [stretched, h _ (hmem x hx'), hΦ.1]⟩
  · refine ⟨c * a - b - x₀, by linarith, by linarith, θ γ, Or.inr fun x hx' => ?_⟩
    simp only [stretched, h _ (hmem x hx'), hΦ.1]
    congr 3
    field_simp
    ring

variable [T2Space X]

/-- Between two points off the short set a horizontal segment is off it. -/
theorem notMem_short_between {u v x : ℝ} (hg : D.IsHSeg g (Icc u v)) (hu : g u ∉ shortSet D)
    (hv : g v ∉ shortSet D) (hx : x ∈ Icc u v) : g x ∉ shortSet D := by
  rintro ⟨h, hh, τ, hτ, e⟩
  obtain ⟨σ, hσ⟩ := hprong_reparam hh hg isPreconnected_Icc hx hτ.1 e.symm
  rcases Int.units_eq_one_or σ with rfl | rfl
  · obtain ⟨h1, h2⟩ := hσ u (left_mem_Icc.2 (hx.1.trans hx.2))
    exact hu ⟨h, hh, _, ⟨h1, by simp; linarith [hx.1, hτ.2]⟩, h2.symm⟩
  · obtain ⟨h1, h2⟩ := hσ v (right_mem_Icc.2 (hx.1.trans hx.2))
    exact hv ⟨h, hh, _, ⟨h1, by simp; linarith [hx.2, hτ.2]⟩, h2.symm⟩

/-- The image of a crossing is a segment with marked ends and without short points. -/
theorem stretched_spec (hns : D.rotate.NoSaddle) (hc : 1 ≤ c) (hΦ : D.IsStretch Φ θ c)
    (hΦ' : D.IsStretch Φ.symm θ.symm c⁻¹) (hg : Linked D g g' a) :
    D.IsHSeg (stretched Φ c g) (Icc 0 (c * a)) ∧ stretched Φ c g 0 ∈ marked D ∧
      stretched Φ c g (c * a) ∈ marked D ∧
      ∀ x ∈ Icc 0 (c * a), stretched Φ c g x ∉ shortSet D := by
  have hc0 : 0 < c := one_pos.trans_le hc
  obtain ⟨ha, hgs, h0, hga, h0', hga', -⟩ := linked_spec hns hg
  have hseg : D.IsHSeg (stretched Φ c g) (Icc 0 (c * a)) := by
    have := hgs.stretch hΦ
    rwa [Set.image_mul_left_Icc' hc0, mul_zero] at this
  have hback : ∀ x, Φ x ∈ shortSet D → x ∈ shortSet D := by
    rintro x ⟨h, hh, t, ht, e⟩
    refine ⟨_, isHProng_stretch (inv_pos.2 hc0) hΦ' (by simpa using hΦ) hh, t / c,
      ⟨div_pos ht.1 hc0, (div_le_one hc0).2 (ht.2.trans hc)⟩, ?_⟩
    simp [hc0.ne', e]
  have e0 : stretched Φ c g 0 = Φ (g 0) := by simp [stretched]
  have ea : stretched Φ c g (c * a) = Φ (g a) := by
    simp [stretched, mul_div_cancel_left₀ a hc0.ne']
  refine ⟨hseg, e0 ▸ stretch_mem_marked hc hΦ hΦ' h0, ea ▸ stretch_mem_marked hc hΦ hΦ' hga,
    fun x hx => notMem_short_between hseg ?_ ?_ hx⟩
  · rw [e0]; exact fun h => h0' (hback _ h)
  · rw [ea]; exact fun h => hga' (hback _ h)

variable [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [Nonempty D.Special]
  {κ κ' : Type*} [Finite κ] [Finite κ'] {rp : κ → ℝ → X} {w : κ' → ℝ → X}

/-- **The crossing around an interval without marked points.** -/
theorem exists_sub_crossing (P : D.IsIrreducible) (hr : IsProngBasis D rp)
    (hw : IsProngBasis D.rotate w) {u v x x' : ℝ} (hg : D.IsHSeg g (Icc u v))
    (hu : g u ∈ marked D) (hv : g v ∈ marked D) (hns : ∀ y ∈ Icc u v, g y ∉ shortSet D)
    (hux : u ≤ x) (hxx : x < x') (hxv : x' ≤ v) (hi : ∀ y ∈ Ioo x x', g y ∉ marked D) :
    ∃ p q, u ≤ p ∧ p ≤ x ∧ x' ≤ q ∧ q ≤ v ∧
      Linked D (fun y => g (y + p)) (fun y => g (y + p)) (q - p) := by
  set M := {y ∈ Icc u v | g y ∈ marked D}
  have hM : M.Finite := finite_marked_inter P hw hg
  obtain ⟨p, ⟨hpM, hpx⟩, hpmax⟩ := exists_max_image (M ∩ Iic x) id (hM.subset inter_subset_left)
    ⟨u, ⟨⟨le_rfl, by linarith⟩, hu⟩, hux⟩
  obtain ⟨q, ⟨hqM, hxq⟩, hqmin⟩ := exists_min_image (M ∩ Ici x') id (hM.subset inter_subset_left)
    ⟨v, ⟨⟨by linarith, le_rfl⟩, hv⟩, hxv⟩
  have hpq : p < q := (hpx.trans_lt hxx).trans_le hxq
  have hsub : MapsTo (· + p) (Icc 0 (q - p)) (Icc u v) := fun y hy =>
    ⟨by linarith [hy.1, hpM.1.1], by linarith [hy.2, hqM.1.2]⟩
  refine ⟨p, q, hpM.1.1, hpx, hxq, hqM.1.2, linked_of_segment P hr hw (sub_pos.2 hpq)
    (hg.comp_add_const p hsub) (by simpa using hpM.2) (by simpa using hqM.2)
    (by simpa using hns p hpM.1) (by simpa using hns q hqM.1) fun y hy hm => ?_⟩
  have hy' : y + p ∈ Icc u v := hsub (Ioo_subset_Icc_self hy)
  rcases le_or_gt (y + p) x with h | h
  · have : y + p ≤ p := hpmax (y + p) ⟨⟨hy', hm⟩, h⟩
    linarith [hy.1]
  rcases le_or_gt x' (y + p) with h' | h'
  · have : q ≤ y + p := hqmin (y + p) ⟨⟨hy', hm⟩, h'⟩
    linarith [hy.2]
  · exact hi _ ⟨h, h'⟩ hm

/-- **Occurrence depends only on the linking class.** -/
theorem occurs_of_linked (P : D.IsIrreducible) (hr : IsProngBasis D rp)
    (hw : IsProngBasis D.rotate w) (hc : 1 < c) (hΦ : D.IsStretch Φ θ c)
    (hΦ' : D.IsStretch Φ.symm θ.symm c⁻¹) (hl : Linked D g₁ g₂ a)
    (ho : Occurs D Φ c g₁ a g' a') : Occurs D Φ c g₂ a g' a' := by
  have hc0 : 0 < c := one_pos.trans hc
  obtain ⟨x₀, hx₀, hxa, hlink⟩ := ho
  obtain ⟨f, J, hf, ⟨y₁, hy₁, hl₁⟩, y₂, hy₂, hl₂⟩ := hl
  obtain ⟨x₁, hx₁, hxa₁, hs₁⟩ := sameLine_stretched hc0 hΦ (sameLine_symm hl₁) hx₀ hxa
  have hlink' : Linked D (fun x => stretched Φ c (fun u => f ⟨u, y₁⟩) (x + x₁)) g' a' :=
    linked_symm (linked_sameLine (linked_symm hlink) hs₁)
  obtain ⟨ha', -, h0, hea, -, -, hi⟩ := linked_spec P.noSaddle_rotate hlink'
  simp only [stretched, zero_add] at h0 hea hi
  have hy : ∀ y, y / c * c = y := fun y => div_mul_cancel₀ y hc0.ne'
  have hband := band_image_sub P hr hw hc hΦ hΦ' hf (u₁ := x₁) (u₂ := x₁ + a') (y := y₁ / c)
    hx₁ (by linarith) hxa₁ (by rw [hy]; exact hy₁) (by rw [hy]; exact h0)
    (by rw [hy, add_comm]; exact hea) fun x hx => by
      rw [hy]
      simpa using hi (x - x₁) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hlines := linked_band hband (y := y₁ / c) (y' := y₂ / c)
    (show y₁ / c * c ∈ J by rw [hy]; exact hy₁) (show y₂ / c * c ∈ J by rw [hy]; exact hy₂)
  simp only [hy, add_sub_cancel_left] at hlines
  obtain ⟨x₂, hx₂, hxa₂, hs₂⟩ := sameLine_stretched hc0 hΦ hl₂ hx₁ hxa₁
  exact ⟨x₂, hx₂, hxa₂, linked_trans (linked_symm (linked_sameLine hlines hs₂)) hlink'⟩

/-- Occurrences compose. -/
theorem occurs_comp (P : D.IsIrreducible) (hr : IsProngBasis D rp)
    (hw : IsProngBasis D.rotate w) (hc₁ : 1 < c₁) (hΦ₁ : D.IsStretch Φ₁ θ₁ c₁)
    (hΦ₁' : D.IsStretch Φ₁.symm θ₁.symm c₁⁻¹) (hΦ : ∀ x, Φ x = Φ₁ (Φ₂ x)) (hcc : c = c₁ * c₂)
    (h₂ : Occurs D Φ₂ c₂ g a g' a') (h₁ : Occurs D Φ₁ c₁ g' a' g'' a'') :
    Occurs D Φ c g a g'' a'' := by
  have hc0 : 0 < c₁ := one_pos.trans hc₁
  obtain ⟨x₀, hx₀, hxa, hlink⟩ := h₂
  obtain ⟨x₁, hx₁, hxa₁, hlink₁⟩ :=
    occurs_of_linked P hr hw hc₁ hΦ₁ hΦ₁' (linked_symm hlink) h₁
  refine ⟨x₁ + c₁ * x₀, by positivity, ?_, ?_⟩
  · rw [hcc, mul_assoc]
    linarith [mul_le_mul_of_nonneg_left hxa hc0.le]
  · convert hlink₁ using 2 with x
    simp only [stretched, hΦ, hcc]
    congr 3
    rw [← div_div, show x + (x₁ + c₁ * x₀) = (x + x₁) + c₁ * x₀ by ring, add_div,
      mul_div_cancel_left₀ _ hc0.ne']

/-- An occurrence under a composed map passes through a crossing in the middle. -/
theorem occurs_split (P : D.IsIrreducible) (hr : IsProngBasis D rp)
    (hw : IsProngBasis D.rotate w) (hc₂ : 1 ≤ c₂) (hΦ₂ : D.IsStretch Φ₂ θ₂ c₂)
    (hΦ₂' : D.IsStretch Φ₂.symm θ₂.symm c₂⁻¹) (hc₁ : 1 ≤ c₁) (hΦ₁ : D.IsStretch Φ₁ θ₁ c₁)
    (hΦ₁' : D.IsStretch Φ₁.symm θ₁.symm c₁⁻¹) (hΦ : ∀ x, Φ x = Φ₁ (Φ₂ x)) (hcc : c = c₁ * c₂)
    (hg : Linked D g g a) (ho : Occurs D Φ c g a g'' a'') :
    ∃ g' a', Linked D g' g' a' ∧ Occurs D Φ₂ c₂ g a g' a' ∧ Occurs D Φ₁ c₁ g' a' g'' a'' := by
  have hc0 : 0 < c₁ := one_pos.trans_le hc₁
  obtain ⟨x₀, hx₀, hxa, hlink⟩ := ho
  obtain ⟨ha'', -, -, -, -, -, hi⟩ := linked_spec P.noSaddle_rotate hlink
  obtain ⟨hseg, h0, hea, hns⟩ := stretched_spec P.noSaddle_rotate hc₂ hΦ₂ hΦ₂' hg
  have hsplit : ∀ y, stretched Φ c g y = Φ₁ (stretched Φ₂ c₂ g (y / c₁)) := fun y => by
    simp only [stretched, hΦ, hcc, div_div]
  rw [hcc, mul_assoc] at hxa
  obtain ⟨p, q, hp, hpx, hqx, hq, hcross⟩ := exists_sub_crossing P hr hw hseg h0 hea hns
    (x := x₀ / c₁) (x' := (x₀ + a'') / c₁) (div_nonneg hx₀ hc0.le)
    (by gcongr; linarith) ((div_le_iff₀ hc0).2 (by linarith)) fun y hy hm => by
      refine hi (y * c₁ - x₀) ⟨by linarith [(div_lt_iff₀ hc0).1 hy.1],
        by linarith [(lt_div_iff₀ hc0).1 hy.2]⟩ ?_
      simp only [sub_add_cancel, hsplit, mul_div_cancel_right₀ _ hc0.ne']
      exact stretch_mem_marked hc₁ hΦ₁ hΦ₁' hm
  rw [div_le_iff₀ hc0] at hqx
  rw [le_div_iff₀ hc0] at hpx
  refine ⟨_, q - p, hcross, ⟨p, hp, by linarith, hcross⟩, x₀ - p * c₁, by linarith, by linarith, ?_⟩
  convert hlink using 2 with x
  rw [hsplit]
  simp only [stretched]
  congr 4
  field_simp
  ring

omit [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [Nonempty D.Special] in
/-- **Every crossing occurs in all high images of every crossing.** -/
theorem occurs_eventually (P : D.IsIrreducible) (hc : 1 < c) (hΦ : D.IsStretch Φ θ c)
    (hΦ' : D.IsStretch Φ.symm θ.symm c⁻¹) (hg : Linked D g g a) (hg' : Linked D g' g' a') :
    ∃ k₀, ∀ k ≥ k₀, Occurs D (Φ ^ k) (c ^ k) g a g' a' := by
  obtain ⟨f, J, hf, ⟨y, hy, hl⟩, -⟩ := hg'
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hf.2.1 y hy
  set ε := δ / 2
  have ha' := hf.1
  have hmid : D.IsVSeg (fun t => f ⟨a' / 2, t + y⟩) (Icc 0 ε) :=
    (band_vline hf.2.2.2.1 ⟨by linarith, by linarith⟩).comp_add_const y fun t ht => hball (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_right, abs_of_nonneg ht.1]
      linarith [ht.2, show ε < δ from half_lt_self hδ])
  obtain ⟨H, hH, hmin⟩ := P.isMinimal ε (half_pos hδ)
  obtain ⟨ha, -⟩ := linked_spec P.noSaddle_rotate hg
  obtain ⟨k₀, hk₀⟩ := pow_unbounded_of_one_lt ((H + 2 * a') / a) hc
  refine ⟨k₀, fun k hk => ?_⟩
  have hck : 1 ≤ c ^ k := one_le_pow₀ hc.le
  obtain ⟨hseg, -, -, -⟩ := stretched_spec P.noSaddle_rotate hck (hΦ.pow k)
    (isStretch_pow_symm hΦ' k) hg
  set Gk := stretched (Φ ^ k) (c ^ k) g
  have hlong : H + 2 * a' ≤ c ^ k * a := by
    rw [div_lt_iff₀ ha] at hk₀
    exact hk₀.le.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc.le hk) ha.le)
  obtain ⟨γ, s, hs, t, ht, e⟩ := hmin (fun x => Gk (x + a')) _
    (hseg.comp_add_const a' fun x hx =>
      ⟨by linarith [hx.1], by linarith [hx.2]⟩) hmid
  set u := s + a'
  have hty : t + y ∈ J := hball (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_right, abs_of_nonneg ht.1]
    linarith [ht.2, show ε < δ from half_lt_self hδ])
  set ℓ := fun x => γ • f ⟨x, t + y⟩
  have hℓ : D.IsHSeg ℓ (Icc 0 a') := (band_line hf.2.2.2.1 hty).smul γ
  have hx₀ : 0 ≤ u - a' / 2 := by linarith [hs.1]
  have hxa : u - a' / 2 + a' ≤ c ^ k * a := by linarith [hs.2]
  have hpiece : D.IsHSeg (fun x => Gk (x + (u - a' / 2))) (Icc 0 a') :=
    hseg.comp_add_const _ fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine ⟨u - a' / 2, hx₀, hxa, ?_⟩
  have hrev : D.IsHSeg (fun x => ℓ (a' - x)) (Icc 0 a') :=
    hℓ.comp_const_sub a' fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hline : Linked D ℓ g' a' := linked_symm (linked_sameLine (linked_symm
    ⟨f, J, hf, ⟨t + y, hty, γ⁻¹, Or.inl fun x _ => by simp [ℓ]⟩, y, hy, hl⟩) (sameLine_refl _ _))
  refine linked_symm (linked_sameLine (linked_symm hline) ?_)
  have hat : Gk (a' / 2 + (u - a' / 2)) = ℓ (a' / 2) := by
    rw [add_sub_cancel]; exact e
  rcases hℓ.eventuallyEq_or_reverse hpiece (Icc_mem_nhds (half_pos ha') (half_lt_self ha'))
    (Icc_mem_nhds (half_pos ha') (half_lt_self ha')) hat.symm with h1 | h1
  · refine ⟨1, Or.inl fun x hx => ?_⟩
    rw [one_smul]
    refine hℓ.eqOn hpiece isPreconnected_Icc (t := a' / 2)
      ⟨by linarith, by linarith⟩ ?_ hx
    filter_upwards [h1.filter_mono nhdsWithin_le_nhds] with z hz
    rw [← hz]
    congr 1
    ring
  · refine ⟨1, Or.inr fun x hx => ?_⟩
    rw [one_smul]
    refine hℓ.eqOn (hpiece.comp_const_sub a' fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩)
      isPreconnected_Icc (t := a' / 2) ⟨by linarith, by linarith⟩ ?_ hx
    filter_upwards [h1.filter_mono nhdsWithin_le_nhds] with z hz
    rw [← hz]
    congr 1
    ring

omit [T2Space X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- A sequence of sets in a finite type given by iteration, which is eventually everything, is so
from the number of all sets on. -/
theorem eq_univ_of_iterate {α : Type*} [Finite α] (A : ℕ → Set α) (next : Set α → Set α)
    (hstep : ∀ k ≥ 1, A (k + 1) = next (A k)) (hev : ∃ k₀, ∀ k ≥ k₀, A k = univ) {k : ℕ}
    (hk : 2 ^ Nat.card α ≤ k) : A k = univ := by
  classical
  have := Fintype.ofFinite α
  obtain ⟨K, hK⟩ := hev
  have hex : ∃ k, 1 ≤ k ∧ A k = univ := ⟨K + 1, by omega, hK _ (by omega)⟩
  set k₁ := Nat.find hex
  obtain ⟨hk₁, hA₁⟩ := Nat.find_spec hex
  have hiter : ∀ a b, 1 ≤ a → 1 ≤ b → A a = A b → ∀ d, A (a + d) = A (b + d) := by
    intro a b ha hb e d
    induction d with
    | zero => exact e
    | succ d ih => rw [← add_assoc, ← add_assoc, hstep _ (by omega), hstep _ (by omega), ih]
  have huniv : ∀ d, A (k₁ + d) = univ := fun d => by
    have hstab : next univ = univ := by
      rw [← hK (K + 1) (by omega), ← hstep _ (by omega), hK _ (by omega), hK _ (by omega)]
    induction d with
    | zero => exact hA₁
    | succ d ih => rw [← add_assoc, hstep _ (by omega), ih, hstab]
  have hinj : InjOn A (Finset.Icc 1 k₁ : Finset ℕ) := by
    intro a ha b hb e
    by_contra hne
    rw [Finset.coe_Icc, mem_Icc] at ha hb
    wlog hlt : a < b generalizing a b
    · exact this hb ha e.symm (Ne.symm hne) (by omega)
    have := hiter a b ha.1 hb.1 e (k₁ - b)
    rw [Nat.add_sub_cancel' hb.2, hA₁] at this
    exact Nat.find_min hex (show a + (k₁ - b) < k₁ by omega) ⟨by omega, this⟩
  have hle : k₁ ≤ 2 ^ Nat.card α := by
    have := Finset.card_le_card_of_injOn A (s := Finset.Icc 1 k₁) (t := Finset.univ)
      (fun x _ => Finset.mem_univ _) hinj
    simpa [Fintype.card_set, Nat.card_eq_fintype_card] using this
  have := huniv (k - k₁)
  rwa [Nat.add_sub_cancel' (hle.trans hk)] at this

/-- **A bounded power carries every crossing over every crossing.** -/
theorem occurs_of_le (P : D.IsIrreducible) (hr : IsProngBasis D rp)
    (hw : IsProngBasis D.rotate w) (hc : 1 < c) (hΦ : D.IsStretch Φ θ c)
    (hΦ' : D.IsStretch Φ.symm θ.symm c⁻¹) (hg : Linked D g g a) (hg' : Linked D g' g' a') {k : ℕ}
    (hk : 2 ^ (Nat.card κ + 4 * Nat.card κ') ≤ k) : Occurs D (Φ ^ k) (c ^ k) g a g' a' := by
  obtain ⟨S, hS, hcard, hScross, hSrep⟩ := exists_crossing_reps P hr hw
  have : Finite S := hS.to_subtype
  have hc1 : ∀ k : ℕ, 1 ≤ k → 1 < c ^ k := fun k hk => one_lt_pow₀ hc (by omega)
  have hmul : ∀ (i j : ℕ) x, (Φ ^ (i + j)) x = (Φ ^ i) ((Φ ^ j) x) := fun i j x => by
    rw [pow_add]; rfl
  let A : ℕ → Set S := fun k => {j | Occurs D (Φ ^ k) (c ^ k) g a j.1.1 j.1.2}
  have hstep : ∀ k ≥ 1, A (k + 1) =
      {j | ∃ m ∈ A k, Occurs D (Φ ^ 1) (c ^ 1) m.1.1 m.1.2 j.1.1 j.1.2} := fun k hk => by
    ext j
    refine ⟨fun h => ?_, fun ⟨m, h₂, h₁⟩ => ?_⟩
    · obtain ⟨g₁, a₁, hg₁, h₂, h₁⟩ := occurs_split P hr hw (one_le_pow₀ hc.le) (hΦ.pow k)
        (isStretch_pow_symm hΦ' k) (one_le_pow₀ hc.le) (hΦ.pow 1) (isStretch_pow_symm hΦ' 1)
        (hmul 1 k) (pow_add c 1 k) hg (by rw [add_comm 1 k]; exact h)
      obtain ⟨m, hm, rfl, hlink⟩ := hSrep g₁ a₁ hg₁
      obtain ⟨x₀, hx₀, hxa, hl⟩ := h₂
      exact ⟨⟨m, hm⟩, ⟨x₀, hx₀, hxa, linked_trans hl hlink⟩,
        occurs_of_linked P hr hw (hc1 1 le_rfl) (hΦ.pow 1) (isStretch_pow_symm hΦ' 1) hlink h₁⟩
    · have := occurs_comp P hr hw (hc1 1 le_rfl) (hΦ.pow 1) (isStretch_pow_symm hΦ' 1)
        (hmul 1 k) (pow_add c 1 k) h₂ h₁
      rwa [add_comm 1 k] at this
  have hev : ∃ k₀, ∀ k ≥ k₀, A k = univ := by
    choose k₀ hk₀ using fun j : S =>
      occurs_eventually P hc hΦ hΦ' hg (hScross j.1 j.2)
    obtain ⟨K, hK⟩ := (Set.finite_range k₀).bddAbove
    exact ⟨K, fun k hk => eq_univ_of_forall fun j => hk₀ j k ((hK (mem_range_self j)).trans hk)⟩
  obtain ⟨m, hm, rfl, hlink⟩ := hSrep g' a' hg'
  have hmem : (⟨m, hm⟩ : S) ∈ A k := by
    rw [eq_univ_of_iterate A
      (fun B => {j | ∃ m ∈ B, Occurs D (Φ ^ 1) (c ^ 1) m.1.1 m.1.2 j.1.1 j.1.2})
      hstep hev ((Nat.pow_le_pow_right (by norm_num)
      ((Nat.card_coe_set_eq S).trans_le hcard)).trans hk)]
    trivial
  obtain ⟨x₀, hx₀, hxa, hl⟩ := hmem
  exact ⟨x₀, hx₀, hxa, linked_trans hl (linked_symm hlink)⟩

/-- The image of a crossing under a bounded power has a marked interior point. -/
theorem exists_mark_image (P : D.IsIrreducible) (hr : IsProngBasis D rp)
    (hw : IsProngBasis D.rotate w) (hc : 1 < c) (hΦ : D.IsStretch Φ θ c)
    (hΦ' : D.IsStretch Φ.symm θ.symm c⁻¹) (hg : Linked D g g a) :
    ∃ x ∈ Ioo 0 (c ^ 2 ^ (Nat.card κ + 4 * Nat.card κ') * a),
      stretched (Φ ^ 2 ^ (Nat.card κ + 4 * Nat.card κ'))
        (c ^ 2 ^ (Nat.card κ + 4 * Nat.card κ')) g x ∈ marked D := by
  set T := 2 ^ (Nat.card κ + 4 * Nat.card κ')
  obtain ⟨x₀, hx₀, hxa, hl⟩ := occurs_of_le P hr hw hc hΦ hΦ' hg hg le_rfl
  obtain ⟨ha, -, h0, hea, -⟩ := linked_spec P.noSaddle_rotate hl
  simp only [zero_add] at h0
  have hca : a < c ^ T * a := lt_mul_of_one_lt_left ha (one_lt_pow₀ hc (by positivity))
  rcases hx₀.eq_or_lt with h | h
  · exact ⟨a + x₀, ⟨by linarith, by linarith⟩, hea⟩
  · exact ⟨x₀, ⟨h, by linarith⟩, h0⟩

/-- **Two marked points become four** under a bounded power. -/
theorem exists_four_marks (P : D.IsIrreducible) (hr : IsProngBasis D rp)
    (hw : IsProngBasis D.rotate w) (hc : 1 < c) (hΦ : D.IsStretch Φ θ c)
    (hΦ' : D.IsStretch Φ.symm θ.symm c⁻¹) (hg : Linked D g g a) :
    let k := 2 * 2 ^ (Nat.card κ + 4 * Nat.card κ')
    ∃ x y, 0 < x ∧ x < y ∧ y < c ^ k * a ∧ stretched (Φ ^ k) (c ^ k) g x ∈ marked D ∧
      stretched (Φ ^ k) (c ^ k) g y ∈ marked D := by
  intro k
  set T := 2 ^ (Nat.card κ + 4 * Nat.card κ') with hT
  have hcT : 1 < c ^ T := one_lt_pow₀ hc (by positivity)
  obtain ⟨x, hx, hxm⟩ := exists_mark_image P hr hw hc hΦ hΦ' hg
  obtain ⟨hseg, h0, -, hns⟩ := stretched_spec P.noSaddle_rotate hcT.le (hΦ.pow T)
    (isStretch_pow_symm hΦ' T) hg
  obtain ⟨q, ⟨⟨hqI, hqm⟩, hq0⟩, hqmin⟩ := exists_min_image
    ({u ∈ Icc 0 (c ^ T * a) | stretched (Φ ^ T) (c ^ T) g u ∈ marked D} ∩ Ioi 0) id
    ((finite_marked_inter P hw hseg).subset inter_subset_left)
    ⟨x, ⟨Ioo_subset_Icc_self hx, hxm⟩, hx.1⟩
  have hqx : q ≤ x := hqmin x ⟨⟨Ioo_subset_Icc_self hx, hxm⟩, hx.1⟩
  have hfirst : Linked D (stretched (Φ ^ T) (c ^ T) g) (stretched (Φ ^ T) (c ^ T) g) q := by
    refine linked_of_segment P hr hw hq0 (hseg.mono (Icc_subset_Icc_right hqI.2)) h0 hqm
      (hns 0 (left_mem_Icc.2 (hqI.1.trans hqI.2))) (hns q hqI) fun u hu hum => ?_
    exact (hqmin u ⟨⟨⟨hu.1.le, hu.2.le.trans hqI.2⟩, hum⟩, hu.1⟩).not_gt hu.2
  obtain ⟨y, hy, hym⟩ := exists_mark_image P hr hw hc hΦ hΦ' hfirst
  rw [← hT, stretched_pow_add, show T + T = k by omega] at hym
  have hk : c ^ k = c ^ T * c ^ T := by rw [← pow_add]; congr 1; omega
  refine ⟨y, c ^ T * q, hy.1, hy.2, ?_, hym, ?_⟩
  · rw [hk, mul_assoc]
    exact mul_lt_mul_of_pos_left (hqx.trans_lt hx.2) (one_pos.trans hcT)
  · rw [show k = T + T by omega, ← stretched_pow_add]
    simp only [stretched] at hqm ⊢
    rw [mul_div_cancel_left₀ _ (one_pos.trans hcT).ne']
    exact stretch_mem_marked hcT.le (hΦ.pow T) (isStretch_pow_symm hΦ' T) hqm

end StandardForms.CurveGraph
