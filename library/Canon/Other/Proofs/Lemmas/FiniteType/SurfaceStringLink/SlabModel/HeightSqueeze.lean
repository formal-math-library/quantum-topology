import Canon.Other.Proofs.Lemmas.Analysis.IncreasingFixedOutside
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.Shadow

/-!
# Squeezing a string link into half of the height

A string link that is straight near its ends moves through such links, by changes of height, to
the one that runs at half speed from a height `k` in `[0, 1/2]` to `k + 1/2` and is straight
outside. For `k = 0` and `k = 1/2` this is the stack with the straight arcs.

## Main results

* `Canon.SurfaceStringLink.exists_heightSqueeze`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open Real (smoothTransition)

namespace Canon.SurfaceStringLink

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S] {n : ℕ}
  {x : Fin n → S}

/-- A string link straight near its ends is moved by changes of height, through links that stay
straight there, to the one squeezed to the heights from `k` to `k + 1 / 2`. -/
theorem exists_heightSqueeze (hx : ∀ i, I.IsInteriorPoint (x i)) (g : SurfaceStringLink I x)
    (hg : g.IsStraightNearEnds) {k : ℝ} (hk : k ∈ Icc (0 : ℝ) (1 / 2)) :
    ∃ (Φ : Fin n → ℝ × ℝ → S × unitInterval) (η : ℝ), IsLinkFamily I x Φ ∧ 0 < η ∧ η ≤ 1 / 2 ∧
      (∀ u, StraightBottom x (fun i t => Φ i (u, t)) η ∧
        StraightTop x (fun i t => Φ i (u, t)) η) ∧
      (∀ i u, ∀ t ∈ Icc (0 : ℝ) 1, (Φ i (u, t)).1 = (g.arcs i t).1) ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Φ i (0, t) = g.arcs i t) ∧
      ∀ i, (fun t => Φ i (1, t)) '' Icc 0 1 =
        (fun q : S × unitInterval => cylinderPoint q.1 (k + (q.2 : ℝ) / 2)) ''
            (g.arcs i '' Icc 0 1) ∪
          cylinderPoint (x i) '' (Icc 0 k ∪ Icc (k + 1 / 2) 1) := by
  obtain ⟨η, hη, hη2, hb, ht⟩ := exists_straight_of_isStraightNearEnds (γ := g.arcs) hg
  have P := isProfile_of_isProperLinkFamily hx g.toProperLink.isProperLinkFamily g.arc_zero
    g.arc_one
  set h : Fin n → ℝ → ℝ := fun i t => ((g.arcs i t).2 : ℝ)
  -- away from the straight pieces the heights keep off the ends
  obtain ⟨m, hm, hmη, hmid⟩ : ∃ m > (0 : ℝ), m ≤ η / 2 ∧
      ∀ i, ∀ t ∈ Icc η (1 - η), h i t ∈ Icc m (1 - m) := by
    have h1 : ∀ i, ∀ᶠ m in 𝓝 (0 : ℝ), ∀ t ∈ Icc η (1 - η), h i t ∈ Ioo m (1 - m) := fun i => by
      rcases eq_empty_or_nonempty (Icc η (1 - η)) with he | hne
      · simp [he]
      have hc : ContinuousOn (h i) (Icc η (1 - η)) :=
        (P.height_smooth i).continuousOn.mono (Icc_subset_Icc hη.le (by linarith))
      obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn hne hc
      obtain ⟨b, hb', hmax⟩ := isCompact_Icc.exists_isMaxOn hne hc
      have hA : 0 < h i a := (P.height_mem i a ⟨by linarith [ha.1], by linarith [ha.2]⟩).1
      have hB : h i b < 1 := (P.height_mem i b ⟨by linarith [hb'.1], by linarith [hb'.2]⟩).2
      filter_upwards [eventually_lt_nhds hA,
        eventually_lt_nhds (show (0 : ℝ) < 1 - h i b by linarith)] with m h₁ h₂ t ht'
      exact ⟨h₁.trans_le (hmin ht'),
        (show h i t ≤ h i b from hmax ht').trans_lt (by linarith)⟩
    obtain ⟨m, ⟨hm1, hm2⟩, hm3⟩ := (((eventually_all.2 h1).and
      (eventually_le_nhds (half_pos hη))).filter_mono nhdsWithin_le_nhds |>.and
        (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact ⟨m, hm3, hm2, fun i t ht' => Ioo_subset_Icc_self (hm1 i t ht')⟩
  -- the change of height
  set G : ℝ → ℝ := fun a => k + a / 2
  have hG : ContDiff ℝ ∞ G := contDiff_const.add (contDiff_id.div_const 2)
  have hG' : ∀ a, 0 < deriv G a := fun a => by simp [G]
  have hid : ∀ a : ℝ, 0 < deriv id a := fun a => by simp
  obtain ⟨f₁, hf₁, hf₁', hf₁l, hf₁r⟩ := exists_increasing_join (show m / 4 < m by linarith)
    contDiff_id hG hid hG' (by simp only [id, G]; linarith [hk.1])
  obtain ⟨f, hf, hf', hfl, hfr⟩ := exists_increasing_join (show 1 - m < 1 - m / 4 by linarith)
    hf₁ contDiff_id hf₁' hid (by
      rw [hf₁r _ (by linarith)]; simp only [id, G]; linarith [hk.2])
  have hflo : ∀ a ≤ m / 4, f a = a := fun a ha => by rw [hfl a (by linarith), hf₁l a ha]; rfl
  have hfhi : ∀ a, 1 - m / 4 ≤ a → f a = a := fun a ha => hfr a ha
  have hfmid : ∀ a ∈ Icc m (1 - m), f a = k + a / 2 := fun a ha => by
    rw [hfl a ha.2, hf₁r a ha.1]
  set φ : ℝ → ℝ → ℝ := fun c a => (1 - c) * a + c * f a with hφ
  have hpos : ∀ c ∈ Icc (0 : ℝ) 1, ∀ a ∈ Icc (0 : ℝ) 1, 0 < deriv (φ c) a := fun c hc a _ => by
    have hd : HasDerivAt (φ c) ((1 - c) * 1 + c * deriv f a) a :=
      ((hasDerivAt_id' a).const_mul (1 - c)).add
        ((hf.differentiable (by simp) a).hasDerivAt.const_mul c)
    rw [hd.deriv]
    rcases hc.2.eq_or_lt with h1 | h1
    · rw [h1]; linarith [hf' a]
    · nlinarith [hf' a, hc.1]
  have hΦ := isLinkFamily_heightChange hx g (φ := φ)
    (((contDiff_const.sub contDiff_fst).mul contDiff_snd).add
      (contDiff_fst.mul (hf.comp contDiff_snd)))
    (fun c => by simp [hφ, hflo 0 (by linarith)]) (fun c => by simp [hφ, hfhi 1 (by linarith)])
    hpos
  have hfix : ∀ (c a : ℝ), a ≤ m / 4 ∨ 1 - m / 4 ≤ a → φ c a = a := fun c a ha => by
    rcases ha with ha | ha
    · simp only [hφ, hflo a ha]; ring
    · simp only [hφ, hfhi a ha]; ring
  have hlow : ∀ i, ∀ t ∈ Icc (0 : ℝ) η, (g.arcs i t).1 = x i ∧ h i t = t := fun i t h' => by
    simp only [h, hb i t h']
    exact ⟨rfl, cylinderPoint_height _ ⟨h'.1, by linarith [h'.2]⟩⟩
  have hhigh : ∀ i, ∀ t ∈ Icc (1 - η) 1, (g.arcs i t).1 = x i ∧ h i t = t := fun i t h' => by
    simp only [h, ht i t h']
    exact ⟨rfl, cylinderPoint_height _ ⟨by linarith [h'.1], h'.2⟩⟩
  refine ⟨_, m / 4, hΦ, by linarith, by linarith, fun u => ⟨fun i t h' => ?_, fun i t h' => ?_⟩,
    fun i u t _ => rfl, fun i t _ => ?_, fun i => ?_⟩
  · obtain ⟨e₁, e₂⟩ := hlow i t ⟨h'.1, by linarith [h'.2]⟩
    show cylinderPoint (g.arcs i t).1 (φ _ (h i t)) = _
    rw [e₁, e₂, hfix _ t (.inl h'.2)]
  · obtain ⟨e₁, e₂⟩ := hhigh i t ⟨by linarith [h'.1], h'.2⟩
    show cylinderPoint (g.arcs i t).1 (φ _ (h i t)) = _
    rw [e₁, e₂, hfix _ t (.inr h'.1)]
  · simp [hφ, smoothTransition.zero, cylinderPoint_coe]
  -- the link at the end
  have hend : ∀ t, cylinderPoint (g.arcs i t).1 (φ (smoothTransition 1) (h i t)) =
      cylinderPoint (g.arcs i t).1 (f (h i t)) := fun t => by
    simp [hφ, smoothTransition.one]
  show (fun t => cylinderPoint (g.arcs i t).1 (φ (smoothTransition 1) (h i t))) '' Icc 0 1 = _
  simp only [hend]
  have hmono : StrictMono f := strictMono_of_deriv_pos hf'
  have hfη : f η = k + η / 2 := hfmid η ⟨by linarith, by linarith⟩
  have hfη' : f (1 - η) = k + (1 - η) / 2 := hfmid _ ⟨by linarith, by linarith⟩
  have hf0 : f 0 = 0 := hflo 0 (by linarith)
  have hf1 : f 1 = 1 := hfhi 1 (by linarith)
  ext q
  constructor
  · rintro ⟨t, ht', rfl⟩
    rcases le_total t η with hl | hl
    · obtain ⟨e₁, e₂⟩ := hlow i t ⟨ht'.1, hl⟩
      simp only [e₁, e₂]
      have h1 : 0 ≤ f t := hf0 ▸ hmono.monotone ht'.1
      have h2 : f t ≤ k + η / 2 := hfη ▸ hmono.monotone hl
      rcases le_total (f t) k with h3 | h3
      · exact .inr ⟨f t, .inl ⟨h1, h3⟩, rfl⟩
      · have hs : 2 * (f t - k) ∈ Icc (0 : ℝ) η := ⟨by linarith, by linarith⟩
        obtain ⟨d₁, d₂⟩ := hlow i _ hs
        refine .inl ⟨_, ⟨2 * (f t - k), ⟨hs.1, by linarith [hs.2]⟩, rfl⟩, ?_⟩
        show cylinderPoint _ (k + h i _ / 2) = _
        rw [d₁, d₂]; congr 1; ring
    rcases le_total t (1 - η) with hr | hr
    · refine .inl ⟨_, ⟨t, ht', rfl⟩, ?_⟩
      show cylinderPoint _ (k + h i t / 2) = cylinderPoint _ (f (h i t))
      rw [hfmid _ (hmid i t ⟨hl, hr⟩)]
    · obtain ⟨e₁, e₂⟩ := hhigh i t ⟨hr, ht'.2⟩
      simp only [e₁, e₂]
      have h1 : f t ≤ 1 := hf1 ▸ hmono.monotone ht'.2
      have h2 : k + (1 - η) / 2 ≤ f t := hfη' ▸ hmono.monotone hr
      rcases le_total (f t) (k + 1 / 2) with h3 | h3
      · have hs : 2 * (f t - k) ∈ Icc (1 - η) (1 : ℝ) := ⟨by linarith, by linarith⟩
        obtain ⟨d₁, d₂⟩ := hhigh i _ hs
        refine .inl ⟨_, ⟨2 * (f t - k), ⟨by linarith [hs.1], hs.2⟩, rfl⟩, ?_⟩
        show cylinderPoint _ (k + h i _ / 2) = _
        rw [d₁, d₂]; congr 1; ring
      · exact .inr ⟨f t, .inr ⟨h3, h1⟩, rfl⟩
  · have hlo' : ∀ a ∈ Icc (0 : ℝ) (k + η / 2), ∃ t ∈ Icc (0 : ℝ) 1,
        cylinderPoint (g.arcs i t).1 (f (h i t)) = cylinderPoint (x i) a := fun a ha => by
      obtain ⟨t, ht', e⟩ := intermediate_value_Icc hη.le hf.continuous.continuousOn
        (show a ∈ Icc (f 0) (f η) by rwa [hf0, hfη])
      obtain ⟨e₁, e₂⟩ := hlow i t ht'
      exact ⟨t, ⟨ht'.1, by linarith [ht'.2]⟩, by rw [e₁, e₂, e]⟩
    have hhi' : ∀ a ∈ Icc (k + (1 - η) / 2) (1 : ℝ), ∃ t ∈ Icc (0 : ℝ) 1,
        cylinderPoint (g.arcs i t).1 (f (h i t)) = cylinderPoint (x i) a := fun a ha => by
      obtain ⟨t, ht', e⟩ := intermediate_value_Icc (show 1 - η ≤ 1 by linarith)
        hf.continuous.continuousOn (show a ∈ Icc (f (1 - η)) (f 1) by rwa [hf1, hfη'])
      obtain ⟨e₁, e₂⟩ := hhigh i t ht'
      exact ⟨t, ⟨by linarith [ht'.1], ht'.2⟩, by rw [e₁, e₂, e]⟩
    rintro (⟨_, ⟨s, hs, rfl⟩, rfl⟩ | ⟨a, ha, rfl⟩)
    · show ∃ t ∈ Icc (0 : ℝ) 1, _ = cylinderPoint _ (k + h i s / 2)
      rcases le_total s η with hl | hl
      · obtain ⟨e₁, e₂⟩ := hlow i s ⟨hs.1, hl⟩
        rw [e₁, e₂]
        exact hlo' _ ⟨by linarith [hs.1, hk.1], by linarith⟩
      rcases le_total s (1 - η) with hr | hr
      · exact ⟨s, hs, by rw [hfmid _ (hmid i s ⟨hl, hr⟩)]⟩
      · obtain ⟨e₁, e₂⟩ := hhigh i s ⟨hr, hs.2⟩
        rw [e₁, e₂]
        exact hhi' _ ⟨by linarith, by linarith [hs.2, hk.2]⟩
    · rcases ha with ha | ha
      · exact hlo' a ⟨ha.1, by linarith [ha.2]⟩
      · exact hhi' a ⟨by linarith [ha.1], ha.2⟩

/-- Squeezed into the lower half is stacked under the straight arcs. -/
theorem image_heightSqueeze_lower (g : SurfaceStringLink I x) (i : Fin n) :
    (fun q : S × unitInterval => cylinderPoint q.1 (0 + (q.2 : ℝ) / 2)) '' (g.arcs i '' Icc 0 1) ∪
        cylinderPoint (x i) '' (Icc 0 0 ∪ Icc (0 + 1 / 2) 1) =
      stackArc g.arcs (fun i t => cylinderPoint (x i) t) i '' Icc 0 1 := by
  have h1 : g.arcs i 1 = (x i, 1) := g.arc_one i
  have h0 : g.arcs i 0 = (x i, 0) := g.arc_zero i
  rw [image_stackArc _ _ _ (by simp [h1, lowerHalf_eq, upperHalf_eq, cylinderPoint])]
  simp only [zero_add, Icc_self]
  ext q
  constructor
  · rintro (h | ⟨a, rfl | ha, rfl⟩)
    · exact .inl h
    · refine .inl ⟨_, ⟨0, by simp, rfl⟩, ?_⟩
      simp [h0, lowerHalf_eq]
    · refine .inr ⟨_, ⟨2 * a - 1, ⟨by linarith [ha.1], by linarith [ha.2]⟩, rfl⟩, ?_⟩
      rw [upperHalf_eq, cylinderPoint_fst,
        cylinderPoint_height _ ⟨by linarith [ha.1], by linarith [ha.2]⟩]
      congr 1; ring
  · rintro (h | ⟨_, ⟨t, ht, rfl⟩, rfl⟩)
    · exact .inl h
    · refine .inr ⟨(1 + t) / 2, .inr ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      rw [upperHalf_eq, cylinderPoint_fst, cylinderPoint_height _ ht]

/-- Squeezed into the upper half is stacked over the straight arcs. -/
theorem image_heightSqueeze_upper (g : SurfaceStringLink I x) (i : Fin n) :
    (fun q : S × unitInterval => cylinderPoint q.1 (1 / 2 + (q.2 : ℝ) / 2)) ''
        (g.arcs i '' Icc 0 1) ∪
      cylinderPoint (x i) '' (Icc 0 (1 / 2) ∪ Icc (1 / 2 + 1 / 2) 1) =
      stackArc (fun i t => cylinderPoint (x i) t) g.arcs i '' Icc 0 1 := by
  have h1 : g.arcs i 1 = (x i, 1) := g.arc_one i
  have h0 : g.arcs i 0 = (x i, 0) := g.arc_zero i
  rw [image_stackArc _ _ _ (by simp [h0, lowerHalf_eq, upperHalf_eq, cylinderPoint])]
  have hfun : (fun q : S × unitInterval => cylinderPoint q.1 (1 / 2 + (q.2 : ℝ) / 2)) =
      upperHalf := funext fun q => by rw [upperHalf_eq]; congr 1; ring
  rw [hfun]
  norm_num only [Icc_self]
  ext q
  constructor
  · rintro (h | ⟨a, ha | rfl, rfl⟩)
    · exact .inr h
    · refine .inl ⟨_, ⟨2 * a, ⟨by linarith [ha.1], by linarith [ha.2]⟩, rfl⟩, ?_⟩
      rw [lowerHalf_eq, cylinderPoint_fst,
        cylinderPoint_height _ ⟨by linarith [ha.1], by linarith [ha.2]⟩]
      congr 1; ring
    · refine .inr ⟨_, ⟨1, by simp, rfl⟩, ?_⟩
      simp [h1, upperHalf_eq]
  · rintro (⟨_, ⟨t, ht, rfl⟩, rfl⟩ | h)
    · refine .inr ⟨t / 2, .inl ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      rw [lowerHalf_eq, cylinderPoint_fst, cylinderPoint_height _ ht]
    · exact .inl h

end Canon.SurfaceStringLink
