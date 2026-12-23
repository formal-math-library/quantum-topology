/-
A third circle in a bigon of two others: rungs to push across, or a smaller bigon.
-/
import Canon.Lemmas.Jordan.PlaneSchoenflies
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.CircleCuts
import Canon.Lemmas.MarkedSurface.Moves.Swap
import Canon.Lemmas.Port.Manifold.Surface.PlanarRegion
import Canon.Lemmas.Surface.MinimalCrossings

/-!
# A third curve in a bigon

A periodic simple path that crosses the rim of a disc of a surface enters it at each such point,
so inside the disc it is a family of disjoint arcs between rim points. An arc from one side of a
bigon back to the same side cuts off a disc, and an innermost one bounds a bigon of the path with
that side. Without such arcs the path crosses in rungs, and the bigon can be pushed across them.

## Main results

* `Surface.hasBigon_of_arc`: an arc with both ends on one side gives a bigon in the disc.
* `Surface.exists_push_or_hasBigon`: the alternative.
-/

open Set Function Filter Metric Topology Port
open scoped unitInterval ComplexConjugate

noncomputable section

namespace Surface

open MarkedSurface Manifold3.SeifertIsotopy

variable {S : Type*} [TopologicalSpace S]

omit [TopologicalSpace S] in
/-- Two times with the same point differ by a whole number. -/
theorem exists_eq_add_intCast_of_eq {y : ℝ → S} (hper : Periodic y 1) (hinj : InjOn y (Ico 0 1))
    {a b : ℝ} (h : y a = y b) : ∃ n : ℤ, b = a + n := by
  have hfr : ∀ t, y (Int.fract t) = y t := fun t => by
    have := hper.sub_int_mul_eq ⌊t⌋ (x := t)
    rwa [mul_one, Int.self_sub_floor] at this
  obtain ⟨n, hn⟩ := Int.fract_eq_fract.1 (hinj ⟨Int.fract_nonneg b, Int.fract_lt_one b⟩
    ⟨Int.fract_nonneg a, Int.fract_lt_one a⟩ ((hfr b).trans (h.symm.trans (hfr a).symm)))
  exact ⟨n, by linarith⟩

omit [TopologicalSpace S] in
/-- Less than a period is run through once. -/
theorem eq_of_abs_sub_lt_one {y : ℝ → S} (hper : Periodic y 1) (hinj : InjOn y (Ico 0 1))
    {a b : ℝ} (h : y a = y b) (hlt : |b - a| < 1) : a = b := by
  obtain ⟨n, rfl⟩ := exists_eq_add_intCast_of_eq hper hinj h
  rw [add_sub_cancel_left] at hlt
  simp [Int.abs_lt_one_iff.1 (by exact_mod_cast hlt : |n| < 1)]

omit [TopologicalSpace S] in
/-- A segment shorter than a period is run through once. -/
theorem injOn_Icc_of_periodic {y : ℝ → S} (hper : Periodic y 1) (hinj : InjOn y (Ico 0 1))
    {a b : ℝ} (hlt : b < a + 1) : InjOn y (Icc a b) := fun s hs t ht h =>
  eq_of_abs_sub_lt_one hper hinj h
    (abs_lt.2 ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩)

/-- Every time is, up to whole numbers, in one of the intervals of the cuts. -/
theorem exists_interval_of_cuts {n : ℕ} {ν : ℕ → ℝ} (hn : 0 < n)
    (hνn : ∀ i, ν (i + n) = ν i + 1) (u : ℝ) :
    ∃ k : ℤ, ∃ i < n, u - k ∈ Ico (ν i) (ν (i + 1)) := by
  refine ⟨⌊u - ν 0⌋, ?_⟩
  set v := u - ⌊u - ν 0⌋
  have hv : ν 0 ≤ v ∧ v < ν n := by
    have h1 := Int.floor_le (u - ν 0)
    have h2 := Int.lt_floor_add_one (u - ν 0)
    have h3 := hνn 0
    rw [zero_add] at h3
    constructor <;> simp only [v] <;> linarith
  classical
  have hex : ∃ i, v < ν (i + 1) := ⟨n - 1, by rw [Nat.sub_add_cancel hn]; exact hv.2⟩
  have hlt : Nat.find hex < n := by
    have := Nat.find_min' hex (m := n - 1) (by rw [Nat.sub_add_cancel hn]; exact hv.2)
    omega
  refine ⟨Nat.find hex, hlt, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · rw [h]; exact hv.1
  · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    rw [not_lt, Nat.sub_add_cancel h] at this
    exact this

/-- **A curve that crosses the frontier of an open set** passes from it to the outside. -/
theorem eventually_mem_or_of_crossing {X W O : Set S} {p : S} (hW : IsOpen W) (hp : p ∈ closure W)
    (hp' : p ∉ interior (closure W)) (hO : IsOpen O) (hpO : p ∈ O) (hfr : frontier W ∩ O ⊆ X)
    {y : ℝ → S} (hy : Continuous y) (hper : Periodic y 1) (hinj : InjOn y (Ico 0 1)) {t₀ : ℝ}
    (ht₀ : y t₀ = p) (hc : CrossesAt X (range y) p) :
    ((∀ᶠ t in 𝓝[<] t₀, y t ∈ W) ∧ ∀ᶠ t in 𝓝[>] t₀, y t ∉ closure W) ∨
      ((∀ᶠ t in 𝓝[>] t₀, y t ∈ W) ∧ ∀ᶠ t in 𝓝[<] t₀, y t ∉ closure W) := by
  obtain ⟨c, hpc, hc0, hcX, hcY⟩ := hc
  rw [image_inter_source_eq_iff] at hcX hcY
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1
    (c.isOpen_image_of_subset_source (c.open_source.inter hO) inter_subset_left) 0
    ⟨p, ⟨hpc, hpO⟩, hc0⟩
  have hball : ∀ z ∈ ball (0 : ℂ) r, z ∈ c.target ∧ c.symm z ∈ O := fun z hz => by
    obtain ⟨x, ⟨hx, hxO⟩, rfl⟩ := hrV hz
    exact ⟨c.map_source hx, by rwa [c.left_inv hx]⟩
  let H : ℝ → Set ℂ := fun s => ball (0 : ℂ) r ∩ {z | 0 < s * z.im}
  have hside : ∀ s : ℝ, s = 1 ∨ s = -1 →
      c.symm '' H s ⊆ W ∨ c.symm '' H s ⊆ (closure W)ᶜ := fun s hs => by
    refine IsPreconnected.subset_or_subset hW isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) ?_ ?_
    swap
    · have hconv : Convex ℝ (H s) := by
        refine (convex_ball _ _).inter ?_
        rcases hs with rfl | rfl
        · simpa using convex_halfSpace_im_gt (0 : ℝ)
        · simpa using convex_halfSpace_im_lt (0 : ℝ)
      exact hconv.isPreconnected.image _ (c.symm.continuousOn.mono fun z hz => (hball z hz.1).1)
    · rintro _ ⟨z, hz, rfl⟩
      by_contra h
      rw [mem_union, mem_compl_iff, not_or, not_not] at h
      have hX := hfr ⟨by rw [hW.frontier_eq]; exact ⟨h.2, h.1⟩, (hball z hz.1).2⟩
      rw [hcX _ (c.map_target (hball z hz.1).1), c.right_inv (hball z hz.1).1] at hX
      have := hz.2
      simp [show z.im = 0 from hX] at this
  -- each open set near the point has a point off the axis
  have hmeet : ∀ G : Set S, IsOpen G → p ∈ closure G →
      (c.symm '' H 1 ∩ G).Nonempty ∨ (c.symm '' H (-1) ∩ G).Nonempty := by
    intro G hG hpG
    obtain ⟨x, ⟨hxc, hxr⟩, hxG⟩ := mem_closure_iff.1 hpG (c.source ∩ c ⁻¹' ball 0 r)
      (c.continuousOn.isOpen_inter_preimage c.open_source isOpen_ball)
      ⟨hpc, by simp [hc0, hr]⟩
    obtain ⟨δ, hδ, hδG⟩ := Metric.isOpen_iff.1 ((c.isOpen_image_of_subset_source
      (c.open_source.inter hG) inter_subset_left).inter isOpen_ball) (c x)
      ⟨⟨x, ⟨hxc, hxG⟩, rfl⟩, hxr⟩
    have hm : ∀ z ∈ ball (c x) δ, z ∈ ball (0 : ℂ) r ∧ c.symm z ∈ G := fun z hz => by
      obtain ⟨⟨x', ⟨hx', hxG'⟩, rfl⟩, hzr⟩ := hδG hz
      exact ⟨hzr, by rwa [c.left_inv hx']⟩
    obtain ⟨e, he, hne⟩ : ∃ e : ℝ, |e| < δ ∧ (c x).im + e ≠ 0 := by
      by_cases h : (c x).im = 0
      · exact ⟨δ / 2, by rw [abs_of_pos (half_pos hδ)]; linarith, by simp [h, hδ.ne']⟩
      · exact ⟨0, by simpa using hδ, by simpa using h⟩
    obtain ⟨hzr, hzG⟩ := hm (c x + (e : ℂ) * Complex.I)
      (by simpa [Complex.dist_eq] using he)
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inr ⟨_, ⟨_, ⟨hzr, show 0 < (-1 : ℝ) * _ by simp; linarith⟩, rfl⟩, hzG⟩
    · exact Or.inl ⟨_, ⟨_, ⟨hzr, show 0 < (1 : ℝ) * _ by simp; linarith⟩, rfl⟩, hzG⟩
  obtain ⟨s, hs, hin, hout⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ c.symm '' H s ⊆ W ∧
      c.symm '' H (-s) ⊆ (closure W)ᶜ := by
    have hWo := hmeet W hW hp
    have hWc := hmeet _ isClosed_closure.isOpen_compl (by rw [closure_compl]; exact hp')
    have hd : ∀ {A : Set S}, A ⊆ W → ¬(A ∩ (closure W)ᶜ).Nonempty := fun hA ⟨x, hx, hx'⟩ =>
      hx' (subset_closure (hA hx))
    have hd' : ∀ {A : Set S}, A ⊆ (closure W)ᶜ → ¬(A ∩ W).Nonempty := fun hA ⟨x, hx, hx'⟩ =>
      hA hx (subset_closure hx')
    rcases hside 1 (Or.inl rfl) with h1 | h1 <;> rcases hside (-1) (Or.inr rfl) with h2 | h2
    · exact absurd hWc (by rintro (h | h); exacts [hd h1 h, hd h2 h])
    · exact ⟨1, Or.inl rfl, h1, h2⟩
    · exact ⟨-1, Or.inr rfl, h2, by rwa [neg_neg]⟩
    · exact absurd hWo (by rintro (h | h); exacts [hd' h1 h, hd' h2 h])
  -- the curve near the time
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1
    ((c.continuousOn.isOpen_inter_preimage c.open_source (isOpen_ball (x := (0 : ℂ))
      (ε := r))).preimage hy) t₀ (show y t₀ ∈ c.source ∩ c ⁻¹' ball 0 r by
        rw [ht₀]; exact ⟨hpc, by simp [hc0, hr]⟩)
  obtain ⟨η, hη, hηδ, hη1⟩ : ∃ η : ℝ, 0 < η ∧ η < δ ∧ η < 1 / 2 :=
    ⟨min (δ / 2) (1 / 4), lt_min (half_pos hδ) (by norm_num),
      (min_le_left _ _).trans_lt (half_lt_self hδ), (min_le_right _ _).trans_lt (by norm_num)⟩
  have hmem : ∀ t ∈ Icc (t₀ - η) (t₀ + η), y t ∈ c.source ∧ c (y t) ∈ ball (0 : ℂ) r := fun t ht =>
    hδU (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
  have hre : ∀ t ∈ Icc (t₀ - η) (t₀ + η), (c (y t)).re = 0 := fun t ht =>
    (hcY _ (hmem t ht).1).1 (mem_range_self t)
  set g := fun t => (c (y t)).im
  have hgc : ContinuousOn g (Icc (t₀ - η) (t₀ + η)) :=
    Complex.continuous_im.comp_continuousOn
      (c.continuousOn.comp hy.continuousOn fun t ht => (hmem t ht).1)
  have hgi : InjOn g (Icc (t₀ - η) (t₀ + η)) := fun a ha b hb h =>
    injOn_Icc_of_periodic hper hinj (by linarith) ha hb
      (c.injOn (hmem a ha).1 (hmem b hb).1 (Complex.ext ((hre a ha).trans (hre b hb).symm) h))
  have hg0 : g t₀ = 0 := by simp [g, ht₀, hc0]
  have ht₀m : t₀ ∈ Icc (t₀ - η) (t₀ + η) := ⟨by linarith, by linarith⟩
  have hput : ∀ {sg : ℝ} {A : Set S}, c.symm '' H sg ⊆ A → ∀ {t}, t ∈ Icc (t₀ - η) (t₀ + η) →
      0 < sg * g t → y t ∈ A := fun {sg A} hA {t} ht hpos =>
    hA ⟨c (y t), ⟨(hmem t ht).2, hpos⟩, c.left_inv (hmem t ht).1⟩
  have hleft : ∀ᶠ t in 𝓝[<] t₀, t ∈ Icc (t₀ - η) (t₀ + η) ∧ t < t₀ :=
    eventually_of_mem (Ioo_mem_nhdsLT (show t₀ - η < t₀ by linarith))
      fun t ht => ⟨⟨ht.1.le, by linarith [ht.2]⟩, ht.2⟩
  have hright : ∀ᶠ t in 𝓝[>] t₀, t ∈ Icc (t₀ - η) (t₀ + η) ∧ t₀ < t :=
    eventually_of_mem (Ioo_mem_nhdsGT (show t₀ < t₀ + η by linarith))
      fun t ht => ⟨⟨by linarith [ht.1], ht.2.le⟩, ht.1⟩
  rcases hgc.strictMonoOn_of_injOn_Icc' (by linarith) hgi with hm | hm
  · have hl : ∀ t, t ∈ Icc (t₀ - η) (t₀ + η) ∧ t < t₀ → g t < 0 := fun t ht =>
      hg0 ▸ hm ht.1 ht₀m ht.2
    have hh : ∀ t, t ∈ Icc (t₀ - η) (t₀ + η) ∧ t₀ < t → 0 < g t := fun t ht =>
      hg0 ▸ hm ht₀m ht.1 ht.2
    rcases hs with rfl | rfl
    · exact Or.inr ⟨hright.mono fun t ht => hput hin ht.1 (by linarith [hh t ht]),
        hleft.mono fun t ht => hput hout ht.1 (by linarith [hl t ht])⟩
    · exact Or.inl ⟨hleft.mono fun t ht => hput hin ht.1 (by linarith [hl t ht]),
        hright.mono fun t ht => hput hout ht.1 (by linarith [hh t ht])⟩
  · have hl : ∀ t, t ∈ Icc (t₀ - η) (t₀ + η) ∧ t < t₀ → 0 < g t := fun t ht =>
      hg0 ▸ hm ht.1 ht₀m ht.2
    have hh : ∀ t, t ∈ Icc (t₀ - η) (t₀ + η) ∧ t₀ < t → g t < 0 := fun t ht =>
      hg0 ▸ hm ht₀m ht.1 ht.2
    rcases hs with rfl | rfl
    · exact Or.inl ⟨hleft.mono fun t ht => hput hin ht.1 (by linarith [hl t ht]),
        hright.mono fun t ht => hput hout ht.1 (by linarith [hh t ht])⟩
    · exact Or.inr ⟨hright.mono fun t ht => hput hin ht.1 (by linarith [hh t ht]),
        hleft.mono fun t ht => hput hout ht.1 (by linarith [hl t ht])⟩

/-- **A disc with two given arcs as sides.** Two arcs with common ends bound the image of the
closed unit disc, one the upper side and the other the lower. -/
theorem exists_map_halves {A B : Set ℂ} {p q : ℂ} (hA : Jordan.IsArc A p q)
    (hB : Jordan.IsArc B p q) (hAB : A ∩ B = {p, q}) :
    ∃ h : ℂ ≃ₜ ℂ, h 1 = p ∧ h (-1) = q ∧ h '' sphere 0 1 = A ∪ B ∧
      h '' ball 0 1 = Jordan.inside (A ∪ B) ∧ h '' closedBall 0 1 = Jordan.cell (A ∪ B) ∧
      (∀ z, ‖z‖ = 1 → 0 ≤ z.im → h z ∈ A) ∧ ∀ z, ‖z‖ = 1 → z.im ≤ 0 → h z ∈ B := by
  obtain ⟨α, hα, hαi, hαA, hα0, hα1⟩ := id hA
  obtain ⟨β, hβ, hβi, hβB, hβ0, hβ1⟩ := id hB
  classical
  set s := fun z : ℂ => (1 - z.re) / 2
  set h₀ : ℂ → ℂ := fun z => if 0 ≤ z.im then α (s z) else β (s z)
  have hsI : ∀ z ∈ sphere (0 : ℂ) 1, s z ∈ Icc (0 : ℝ) 1 := fun z hz => by
    have := Complex.abs_re_le_norm z
    rw [mem_sphere_zero_iff_norm.1 hz] at this
    obtain ⟨h1, h2⟩ := abs_le.1 this
    exact ⟨by simp only [s]; linarith, by simp only [s]; linarith⟩
  have hre : ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → z.re = w.re → (0 ≤ z.im ↔ 0 ≤ w.im) → z = w := by
    intro z w hz hw h hiff
    refine Complex.ext h ?_
    have h2 : z.im * z.im = w.im * w.im := by
      have e1 := Complex.sq_norm z
      have e2 := Complex.sq_norm w
      rw [hz, Complex.normSq_apply] at e1
      rw [hw, Complex.normSq_apply] at e2
      rw [h] at e1
      linarith
    rcases mul_self_eq_mul_self_iff.1 h2 with h3 | h3
    · exact h3
    · by_cases h4 : 0 ≤ z.im
      · have := hiff.1 h4
        linarith
      · have := fun h5 => h4 (hiff.2 h5)
        push Not at h4
        linarith [not_le.1 this]
  have hflip : ∀ z ∈ sphere (0 : ℂ) 1, z.im = 0 → α (s z) = β (s z) := fun z hz h0 => by
    have : |z.re| = 1 := by
      rw [Complex.abs_re_eq_norm.2 h0]; exact mem_sphere_zero_iff_norm.1 hz
    rcases (abs_eq zero_le_one).1 this with h | h <;> simp [s, h, hα0, hβ0, hα1, hβ1]
  have hup : ∀ z ∈ sphere (0 : ℂ) 1, 0 ≤ z.im → h₀ z = α (s z) := fun z _ h => if_pos h
  have hlo : ∀ z ∈ sphere (0 : ℂ) 1, z.im ≤ 0 → h₀ z = β (s z) := fun z hz h => by
    rcases h.lt_or_eq with h | h
    · exact if_neg (not_le.2 h)
    · rw [hup z hz h.ge]; exact hflip z hz h
  have hcont : ContinuousOn h₀ (sphere 0 1) := by
    have hcov : sphere (0 : ℂ) 1 =
        (sphere 0 1 ∩ {z | 0 ≤ z.im}) ∪ (sphere 0 1 ∩ {z | z.im ≤ 0}) := by
      rw [← inter_union_distrib_left]
      exact (inter_eq_left.2 fun z _ => le_total 0 z.im).symm
    rw [hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_sphere.inter
      (isClosed_le continuous_const Complex.continuous_im))
      (isClosed_sphere.inter (isClosed_le Complex.continuous_im continuous_const))
    · exact ((hα.comp (by fun_prop) hsI).mono inter_subset_left).congr fun z hz => hup z hz.1 hz.2
    · exact ((hβ.comp (by fun_prop) hsI).mono inter_subset_left).congr fun z hz => hlo z hz.1 hz.2
  have hmix : ∀ z ∈ sphere (0 : ℂ) 1, ∀ w ∈ sphere (0 : ℂ) 1, 0 ≤ z.im → w.im < 0 →
      h₀ z ≠ h₀ w := by
    intro z hz w hw hz0 hw0 h
    rw [hup z hz hz0, hlo w hw hw0.le] at h
    have hin : β (s w) ∈ A ∩ B :=
      ⟨h ▸ hαA ▸ mem_image_of_mem α (hsI z hz), hβB ▸ mem_image_of_mem β (hsI w hw)⟩
    have hnorm := mem_sphere_zero_iff_norm.1 hw
    have hend : s w = 0 ∨ s w = 1 := by
      rw [hAB] at hin
      rcases hin with h' | h'
      · exact Or.inl (hβi (hsI w hw) (left_mem_Icc.2 zero_le_one) (h'.trans hβ0.symm))
      · exact Or.inr (hβi (hsI w hw) (right_mem_Icc.2 zero_le_one)
          ((mem_singleton_iff.1 h').trans hβ1.symm))
    have h1 : |w.re| = 1 := by
      rcases hend with h' | h' <;> simp only [s] at h'
      · rw [show w.re = 1 by linarith]; simp
      · rw [show w.re = -1 by linarith]; simp
    have h2 := Complex.abs_re_eq_norm.1 (h1.trans hnorm.symm)
    linarith
  have hinj : InjOn h₀ (sphere 0 1) := by
    intro z hz w hw h
    have hzn := mem_sphere_zero_iff_norm.1 hz
    have hwn := mem_sphere_zero_iff_norm.1 hw
    rcases le_or_gt 0 z.im with h1 | h1 <;> rcases le_or_gt 0 w.im with h2 | h2
    · rw [hup z hz h1, hup w hw h2] at h
      have hs := hαi (hsI z hz) (hsI w hw) h
      exact hre z w hzn hwn (by simp only [s] at hs; linarith) (iff_of_true h1 h2)
    · exact absurd h (hmix z hz w hw h1 h2)
    · exact absurd h.symm (hmix w hw z hz h2 h1)
    · rw [hlo z hz h1.le, hlo w hw h2.le] at h
      have hs := hβi (hsI z hz) (hsI w hw) h
      exact hre z w hzn hwn (by simp only [s] at hs; linarith)
        (iff_of_false (not_le.2 h1) (not_le.2 h2))
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ sg : ℝ, sg = 1 ∨ sg = -1 →
      ((1 - 2 * t : ℝ) : ℂ) + (sg * Real.sqrt (1 - (1 - 2 * t) ^ 2) : ℝ) * Complex.I ∈
        sphere (0 : ℂ) 1 := by
    intro t ht sg hsg
    rw [mem_sphere_zero_iff_norm, Complex.norm_add_mul_I,
      Real.sqrt_eq_one, mul_pow, Real.sq_sqrt (by nlinarith [ht.1, ht.2])]
    rcases hsg with rfl | rfl <;> ring
  have himg : h₀ '' sphere 0 1 = A ∪ B := by
    refine Subset.antisymm (image_subset_iff.2 fun z hz => ?_) ?_
    · rcases le_total 0 z.im with h | h
      · exact Or.inl (hαA ▸ hup z hz h ▸ mem_image_of_mem α (hsI z hz))
      · exact Or.inr (hβB ▸ hlo z hz h ▸ mem_image_of_mem β (hsI z hz))
    · rw [← hαA, ← hβB]
      rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · refine ⟨_, hpt t ht 1 (Or.inl rfl), ?_⟩
        rw [hup _ (hpt t ht 1 (Or.inl rfl)) (by simp [Real.sqrt_nonneg])]
        simp only [s, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
          neg_zero, add_zero]
        congr 1; ring
      · refine ⟨_, hpt t ht (-1) (Or.inr rfl), ?_⟩
        rw [hlo _ (hpt t ht (-1) (Or.inr rfl)) (by simp [Real.sqrt_nonneg])]
        simp only [s, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
          neg_zero, add_zero]
        congr 1; ring
  have hSJ : Jordan.IsJordanCurve (sphere (0 : ℂ) 1) :=
    ⟨Subtype.val, continuous_subtype_val, Subtype.val_injective, Subtype.range_coe⟩
  obtain ⟨G, hG⟩ := Jordan.exists_homeomorph_plane hSJ
    (hA.isJordanCurve_union hB.symm hAB) hcont hinj himg
  have hsph : G '' sphere 0 1 = A ∪ B := hG.image_eq.trans himg
  refine ⟨G, ?_, ?_, hsph, ?_, ?_, fun z hz h => ?_, fun z hz h => ?_⟩
  · rw [hG (by simp), hup 1 (by simp) (by simp)]; simp [s, hα0]
  · rw [hG (by simp), hup (-1) (by simp) (by simp)]; simp [s, hα1]
  · rw [← Jordan.inside_sphere (r := (1 : ℝ)) one_pos, ← Jordan.inside_image, hsph]
  · rw [← cell_sphere, ← Jordan.cell_image, hsph]
  · rw [hG (mem_sphere_zero_iff_norm.2 hz), hup z (mem_sphere_zero_iff_norm.2 hz) h, ← hαA]
    exact mem_image_of_mem α (hsI z (mem_sphere_zero_iff_norm.2 hz))
  · rw [hG (mem_sphere_zero_iff_norm.2 hz), hlo z (mem_sphere_zero_iff_norm.2 hz) h, ← hβB]
    exact mem_image_of_mem β (hsI z (mem_sphere_zero_iff_norm.2 hz))

/-- The upper half circle between two abscissas. -/
private def upperArc (a b : ℝ) : Set ℂ :=
  {z | ‖z‖ = 1 ∧ 0 ≤ z.im ∧ z.re ∈ uIcc a b}

private theorem isArc_upperArc {z w : ℂ} (hz : ‖z‖ = 1) (hz' : 0 ≤ z.im) (hw : ‖w‖ = 1)
    (hw' : 0 ≤ w.im) (hne : z ≠ w) : Jordan.IsArc (upperArc z.re w.re) z w := by
  set U : ℝ → ℂ := fun x => (x : ℂ) + (Real.sqrt (1 - x ^ 2) : ℝ) * Complex.I
  have hU : ∀ v : ℂ, ‖v‖ = 1 → 0 ≤ v.im → U v.re = v := by
    intro v hv hv'
    have h1 : v.re * v.re + v.im * v.im = 1 := by
      rw [← Complex.normSq_apply, ← Complex.sq_norm, hv, one_pow]
    exact Complex.ext (by simp [U]) (by
      simp [U, show 1 - v.re ^ 2 = v.im ^ 2 by nlinarith, Real.sqrt_sq hv'])
  have hUm : ∀ x ∈ Icc (-1 : ℝ) 1, ‖U x‖ = 1 ∧ 0 ≤ (U x).im ∧ (U x).re = x := fun x hx => by
    refine ⟨?_, by simp [U, Real.sqrt_nonneg], by simp [U]⟩
    simp only [U]
    rw [Complex.norm_add_mul_I, Real.sqrt_eq_one, Real.sq_sqrt (by nlinarith [hx.1, hx.2])]
    ring
  have hreI : ∀ v : ℂ, ‖v‖ = 1 → v.re ∈ Icc (-1 : ℝ) 1 := fun v hv =>
    abs_le.1 ((Complex.abs_re_le_norm v).trans hv.le)
  have hlt : ∀ {z w : ℂ}, ‖z‖ = 1 → 0 ≤ z.im → ‖w‖ = 1 → 0 ≤ w.im → z.re < w.re →
      Jordan.IsArc (upperArc z.re w.re) z w := by
    intro z w hz hz' hw hw' h
    have harc := Jordan.IsArc.of_Icc h (γ := U) (by fun_prop)
      fun a _ b _ hab => by simpa [U] using congrArg Complex.re hab
    rw [hU z hz hz', hU w hw hw'] at harc
    convert harc using 1
    ext v
    simp only [upperArc, uIcc_of_le h.le, mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨_, h3, hU v h1 h2⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨h1, h2, h3⟩ := hUm x ⟨(hreI z hz).1.trans hx.1, hx.2.trans (hreI w hw).2⟩
      exact ⟨h1, h2, by rwa [h3]⟩
  rcases lt_trichotomy z.re w.re with h | h | h
  · exact hlt hz hz' hw hw' h
  · exact absurd (by rw [← hU z hz hz', ← hU w hw hw', h]) hne
  · rw [upperArc, uIcc_comm]
    exact (hlt hw hw' hz hz' h).symm

/-- The cell of a Jordan curve in a cell lies in it. -/
theorem cell_subset_cell {J K : Set ℂ} (hJ : Jordan.IsJordanCurve J)
    (hK : Jordan.IsJordanCurve K) (hKJ : K ⊆ Jordan.cell J) : Jordan.cell K ⊆ Jordan.cell J := by
  have hsub : Jordan.outside J ⊆ Jordan.outside K := by
    have hd : Disjoint (Jordan.outside J) K := (Jordan.disjoint_cell_outside J).symm.mono_right hKJ
    obtain ⟨R, hR⟩ := (hJ.isCompact.union hK.isCompact).isBounded.subset_closedBall 0
    obtain ⟨a, ha⟩ := Jordan.nonempty_compl_closedBall 0 R
    exact Jordan.subset_outside_of_isPreconnected (Jordan.isPreconnected_outside hJ.isCompact) hd
      (Jordan.compl_closedBall_subset_outside (subset_union_left.trans hR) ha)
      (Jordan.compl_closedBall_subset_outside (subset_union_right.trans hR) ha)
  intro z hz
  by_contra hzJ
  rw [Jordan.cell, mem_union, not_or] at hzJ
  exact disjoint_left.1 (Jordan.disjoint_cell_outside K) hz
    (hsub ((Jordan.mem_inside_or_mem_outside hzJ.2).resolve_left hzJ.1))

variable [T2Space S]

/-- The disc of a disc map as the closure of its open part. -/
theorem closure_image_ball_of_isDiscMap {d : ℂ → S} (hd : IsDiscMap d) :
    closure (d '' ball 0 1) = d '' closedBall 0 1 := by
  refine Subset.antisymm (closure_minimal (image_mono ball_subset_closedBall)
    hd.isCompact_image.isClosed) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact hd.mem_closure_image_ball (mem_closedBall_zero_iff.1 hz)

/-- The frontier of the open part of a disc lies on the rim. -/
theorem frontier_image_ball_subset (hS : HasPlaneCharts S) {d : ℂ → S} (hd : IsDiscMap d) :
    frontier (d '' ball 0 1) ⊆ d '' sphere 0 1 := by
  rw [(hd.isOpen_image_ball hS).frontier_eq, closure_image_ball_of_isDiscMap hd]
  rintro _ ⟨⟨z, hz, rfl⟩, hn⟩
  refine ⟨z, mem_sphere_zero_iff_norm.2 ((mem_closedBall_zero_iff.1 hz).lt_or_eq.resolve_left
    fun h => hn (mem_image_of_mem d (mem_ball_zero_iff.2 h))), rfl⟩

omit [T2Space S] in
/-- A bigon is one of the other order. -/
theorem HasBigon.symm {F c c₂ : Set S} (h : HasBigon F c c₂) : HasBigon F c₂ c := by
  obtain ⟨d, hc, hi, hF, hup, hlo, hin, hrim⟩ := h
  have hn : ∀ z : ℂ, ‖conj z‖ = ‖z‖ := fun z => RCLike.norm_conj z
  have hm : MapsTo (conj : ℂ → ℂ) (closedBall 0 1) (closedBall 0 1) := fun z hz => by
    simpa using hz
  refine ⟨d ∘ conj, hc.comp Complex.continuous_conj.continuousOn hm,
    hi.comp (starRingEnd ℂ).injective.injOn hm, hF.comp hm,
    fun z hz h => hlo _ (by rw [hn, hz]) (by simp [h]),
    fun z hz h => hup _ (by rw [hn, hz]) (by simp [h]), fun z hz h => ?_, fun z hz hne h => ?_⟩
  · exact hin _ (by simpa using hz) h.symm
  · exact hrim _ (by rw [hn, hz]) (by simpa using hne) h.symm

omit [T2Space S] in
/-- A bigon in a set is one in a larger set. -/
theorem HasBigon.mono {F F' c c₂ : Set S} (h : HasBigon F c c₂) (hFF' : F ⊆ F') :
    HasBigon F' c c₂ := by
  obtain ⟨d, h1, h2, h3, h4⟩ := h
  exact ⟨d, h1, h2, h3.mono_right hFF', h4⟩

/-- **An arc back to the same side cuts off a bigon.** A periodic simple path that crosses `X`
and has, in a disc whose upper side lies on `X` and whose open part is off `X`, an arc off `X`
between two points of the upper side has a bigon with `X` in the disc. -/
theorem hasBigon_of_arc (hS : HasPlaneCharts S) {d : ℂ → S} (hd : IsDiscMap d) {X : Set S}
    {y : ℝ → S} (hy : Continuous y) (hper : Periodic y 1) (hinj : InjOn y (Ico 0 1))
    (ht : Transverse ∅ X (range y)) (hfin : (range y ∩ X).Finite)
    (hup : ∀ z, ‖z‖ = 1 → 0 ≤ z.im → d z ∈ X) (hin : ∀ z ∈ ball 0 1, d z ∉ X) {s t : ℝ}
    (hst : s < t) (hsub : MapsTo y (Icc s t) (d '' closedBall 0 1))
    (hoff : ∀ u ∈ Ioo s t, y u ∉ X) (hs : ∃ z, ‖z‖ = 1 ∧ 0 ≤ z.im ∧ d z = y s)
    (hte : ∃ z, ‖z‖ = 1 ∧ 0 ≤ z.im ∧ d z = y t) (hne : y s ≠ y t) :
    HasBigon (d '' closedBall 0 1) X (range y) := by
  classical
  set inv := invFunOn d (closedBall 0 1)
  have hinvc : ContinuousOn inv (d '' closedBall 0 1) :=
    Jordan.continuousOn_invFunOn (isCompact_closedBall _ _) hd.continuousOn hd.injOn
  have hinv : ∀ z ∈ closedBall (0 : ℂ) 1, inv (d z) = z := fun z hz =>
    hd.injOn.leftInvOn_invFunOn hz
  have hinv' : ∀ x ∈ d '' closedBall 0 1, inv x ∈ closedBall (0 : ℂ) 1 ∧ d (inv x) = x :=
    fun x ⟨z, hz, hzx⟩ => ⟨invFunOn_mem ⟨z, hz, hzx⟩, invFunOn_eq ⟨z, hz, hzx⟩⟩
  -- the cut times at `X`
  have hSX : {u ∈ Ico (0 : ℝ) 1 | y u ∈ X}.Finite :=
    Finite.of_finite_image (hfin.subset (by rintro _ ⟨u, hu, rfl⟩; exact ⟨mem_range_self u, hu.2⟩))
      (hinj.mono fun u hu => hu.1)
  obtain ⟨n, ν, hn, hνm, hνn, hν0, hνI, -, hνX, hνoff⟩ := exists_cut_times hper hSX
    ⟨s, by obtain ⟨z, h1, h2, h3⟩ := hs; exact h3 ▸ hup z h1 h2⟩
  let Up : S → Prop := fun x => ∃ z, ‖z‖ = 1 ∧ 0 ≤ z.im ∧ d z = x
  set cand : Set ℕ := {i | i < n ∧ MapsTo y (Icc (ν i) (ν (i + 1))) (d '' closedBall 0 1) ∧
    Up (y (ν i)) ∧ Up (y (ν (i + 1))) ∧ y (ν i) ≠ y (ν (i + 1))}
  have hcover := exists_interval_of_cuts hn hνn
  have hshift : ∀ (k : ℤ) u, y (u + k) = y u := fun k u => by
    have := hper.int_mul k u
    rwa [mul_one] at this
  have hcand : cand.Nonempty := by
    obtain ⟨k, i, hi, hsi⟩ := hcover s
    have hsX : y (s - k) ∈ X := by
      rw [← hshift k (s - k), sub_add_cancel]
      obtain ⟨z, h1, h2, h3⟩ := hs
      exact h3 ▸ hup z h1 h2
    have he : s - k = ν i := by
      by_contra h
      exact hνoff i _ ⟨lt_of_le_of_ne hsi.1 (Ne.symm h), hsi.2⟩ hsX
    have he' : t - k = ν (i + 1) := by
      refine le_antisymm ?_ ?_
      · by_contra! h
        refine hoff (ν (i + 1) + k) ⟨by linarith [hsi.2], by linarith⟩ ?_
        rw [hshift]; exact hνX _
      · by_contra! h
        refine hνoff i (t - k) ⟨by linarith, h⟩ ?_
        rw [← hshift k (t - k), sub_add_cancel]
        obtain ⟨z, h1, h2, h3⟩ := hte
        exact h3 ▸ hup z h1 h2
    have hmap : ∀ u, y u = y (u + k) := fun u => (hshift k u).symm
    refine ⟨i, hi, fun u hu => ?_, ?_, ?_, ?_⟩
    · rw [hmap]
      exact hsub ⟨by linarith [hu.1], by linarith [hu.2]⟩
    · rw [hmap, ← he, sub_add_cancel]; exact hs
    · rw [hmap, ← he', sub_add_cancel]; exact hte
    · rw [hmap, hmap (ν (i + 1)), ← he, ← he', sub_add_cancel, sub_add_cancel]; exact hne
  -- the curve cut off by a candidate
  set arcY : ℕ → Set ℂ := fun i => inv '' (y '' Icc (ν i) (ν (i + 1)))
  set arcX : ℕ → Set ℂ := fun i =>
    upperArc (inv (y (ν i))).re (inv (y (ν (i + 1)))).re
  set J : ℕ → Set ℂ := fun i => arcX i ∪ arcY i
  have hJ : ∀ i ∈ cand, Jordan.IsArc (arcX i) (inv (y (ν i))) (inv (y (ν (i + 1)))) ∧
      Jordan.IsArc (arcY i) (inv (y (ν i))) (inv (y (ν (i + 1)))) ∧
      arcX i ∩ arcY i = {inv (y (ν i)), inv (y (ν (i + 1)))} ∧
      Jordan.cell (J i) ⊆ closedBall 0 1 := by
    intro i ⟨hi, hmap, ⟨z, hz, hz', hzy⟩, ⟨w, hw, hw', hwy⟩, hne'⟩
    have hzi : inv (y (ν i)) = z := hzy ▸ hinv z (mem_closedBall_zero_iff.2 hz.le)
    have hwi : inv (y (ν (i + 1))) = w := hwy ▸ hinv w (mem_closedBall_zero_iff.2 hw.le)
    have hzw : z ≠ w := fun h => hne' (by rw [← hzy, ← hwy, h])
    have hlen : ν (i + 1) < ν i + 1 := by
      refine lt_of_le_of_ne (by rw [← hνn i]; exact hνm.monotone (by omega)) fun h => hne' ?_
      rw [h]; exact (hper _).symm
    have hlt := hνm (Nat.lt_succ_self i)
    have harcY : Jordan.IsArc (arcY i) (inv (y (ν i))) (inv (y (ν (i + 1)))) :=
      (Jordan.IsArc.of_Icc hlt hy.continuousOn (injOn_Icc_of_periodic hper hinj hlen)).image
        (hinvc.mono hmap.image_subset) (fun a ha b hb h => by
          rw [← (hinv' a (hmap.image_subset ha)).2, ← (hinv' b (hmap.image_subset hb)).2, h])
    have harcX : Jordan.IsArc (arcX i) (inv (y (ν i))) (inv (y (ν (i + 1)))) := by
      simp only [arcX, hzi, hwi]
      exact isArc_upperArc hz hz' hw hw' hzw
    refine ⟨harcX, harcY, Subset.antisymm ?_ (insert_subset ⟨harcX.left_mem, harcY.left_mem⟩
      (singleton_subset_iff.2 ⟨harcX.right_mem, harcY.right_mem⟩)), ?_⟩
    · rintro v ⟨⟨hv1, hv2, -⟩, _, ⟨u, hu, rfl⟩, rfl⟩
      have hX : y u ∈ X := (hinv' _ (hmap hu)).2 ▸ hup _ hv1 hv2
      rcases eq_or_lt_of_le hu.1 with h1 | h1
      · rw [← h1]; exact Or.inl rfl
      rcases eq_or_lt_of_le hu.2 with h2 | h2
      · rw [h2]; exact Or.inr rfl
      · exact absurd hX (hνoff i u ⟨h1, h2⟩)
    · refine fun v hv => ?_
      by_contra hvb
      refine disjoint_left.1 (Jordan.disjoint_cell_outside _) hv
        (Jordan.compl_closedBall_subset_outside ?_ hvb)
      rintro x (⟨hx, -⟩ | ⟨_, ⟨u, hu, rfl⟩, rfl⟩)
      exacts [mem_closedBall_zero_iff.2 hx.le, (hinv' _ (hmap hu)).1]
  have hJc : ∀ i ∈ cand, Jordan.IsJordanCurve (J i) := fun i hi => by
    obtain ⟨h1, h2, h3, -⟩ := hJ i hi
    exact h1.isJordanCurve_union h2.symm h3
  obtain ⟨i, hic, himin⟩ := ((finite_lt_nat n).subset fun i hi => hi.1).exists_minimalFor
    (fun i => Jordan.cell (J i)) cand hcand
  obtain ⟨hA, hB, hAB, hcell⟩ := hJ i hic
  have hi := hic.1
  have hmap := hic.2.1
  obtain ⟨h, hh1, hh2, hhs, hhb, hhc, hhA, hhB⟩ := exists_map_halves hA hB hAB
  have hhm : MapsTo h (closedBall 0 1) (closedBall 0 1) := fun z hz =>
    hcell (hhc.le (mem_image_of_mem h hz))
  have hd' : IsDiscMap (d ∘ h) :=
    hd.comp ⟨h.continuous.continuousOn, h.injective.injOn⟩ hhm
  have hinball : Jordan.inside (J i) ⊆ ball 0 1 := by
    rw [← interior_closedBall (0 : ℂ) one_ne_zero]
    exact interior_maximal (subset_union_left.trans hcell) (hJc i hic).isOpen_inside
  -- no point of the path inside
  have hfree : ∀ z ∈ Jordan.inside (J i), d z ∉ range y := by
    rintro z hz ⟨u₀, hu₀⟩
    obtain ⟨k, j, hj, huj⟩ := hcover u₀
    set u := u₀ - k
    have hu : y u = d z := by rw [← hu₀, ← hshift k u, sub_add_cancel]
    have hzX : d z ∉ X := hin z (hinball hz)
    have huIoo : u ∈ Ioo (ν j) (ν (j + 1)) :=
      ⟨lt_of_le_of_ne huj.1 fun h => hzX (hu ▸ h ▸ hνX j), huj.2⟩
    have hzb := hinball hz
    set W := d '' Jordan.inside (J i)
    have hW : IsOpen W := isOpen_image_of_planeCharts hasPlaneCharts_plane hS
      (hJc i hic).isOpen_inside (hd.continuousOn.mono (subset_union_left.trans hcell))
      (hd.injOn.mono (subset_union_left.trans hcell))
    have hWc : IsClosed (d '' Jordan.cell (J i)) :=
      ((hJc i hic).isCompact_cell.image_of_continuousOn (hd.continuousOn.mono hcell)).isClosed
    -- the interval stays off the curve cut off
    have hoffJ : ∀ v ∈ Ioo (ν j) (ν (j + 1)), j ≠ i → y v ∉ d '' J i := by
      rintro v hv hji ⟨w, hw, hwv⟩
      rcases hw with ⟨hw1, hw2, -⟩ | ⟨_, ⟨v', hv', rfl⟩, rfl⟩
      · exact hνoff j v hv (hwv ▸ hup w hw1 hw2)
      · rw [(hinv' _ (hmap hv')).2] at hwv
        have hv'' : v' ∈ Ioo (ν i) (ν (i + 1)) := by
          refine ⟨lt_of_le_of_ne hv'.1 ?_, lt_of_le_of_ne hv'.2 ?_⟩ <;> intro h
          · exact hνoff j v hv (hwv ▸ h ▸ hνX i)
          · exact hνoff j v hv (hwv ▸ h.symm ▸ hνX (i + 1))
        have hwin : ∀ m < n, ν 0 ≤ ν m ∧ ν (m + 1) ≤ ν 0 + 1 := fun m hm =>
          ⟨hνm.monotone (Nat.zero_le m), hνn 0 ▸ hνm.monotone (by omega)⟩
        have heq : v' = v := eq_of_abs_sub_lt_one hper hinj hwv (abs_lt.2
          ⟨by linarith [(hwin i hi).2, (hwin j hj).1, hv''.2, hv.1],
            by linarith [(hwin i hi).1, (hwin j hj).2, hv''.1, hv.2]⟩)
        rw [heq] at hv''
        rcases lt_or_gt_of_ne hji with h | h
        · linarith [hνm.monotone (show j + 1 ≤ i from h), hv.2, hv''.1]
        · linarith [hνm.monotone (show i + 1 ≤ j from h), hv''.2, hv.1]
    have hji : j ≠ i := by
      rintro rfl
      refine (Jordan.disjoint_inside (J j)).le_bot ⟨hz, Or.inr ⟨y u, mem_image_of_mem y
        (Ioo_subset_Icc_self huIoo), ?_⟩⟩
      rw [hu, hinv z (ball_subset_closedBall hzb)]
    have hIW : y '' Ioo (ν j) (ν (j + 1)) ⊆ W := by
      refine (isPreconnected_Ioo.image y hy.continuousOn).subset_left_of_subset_union hW
        hWc.isOpen_compl (disjoint_compl_right.mono_left (image_mono subset_union_left)) ?_
        ⟨y u, mem_image_of_mem y huIoo, hu ▸ mem_image_of_mem d hz⟩
      rintro _ ⟨v, hv, rfl⟩
      by_cases hvc : y v ∈ d '' Jordan.cell (J i)
      · obtain ⟨w, hw | hw, hwv⟩ := hvc
        exacts [Or.inl ⟨w, hw, hwv⟩, absurd ⟨w, hw, hwv⟩ (hoffJ v hv hji)]
      · exact Or.inr hvc
    have hltj := hνm (Nat.lt_succ_self j)
    have hjmap : MapsTo y (Icc (ν j) (ν (j + 1))) (d '' Jordan.cell (J i)) := fun v hv => by
      refine hWc.closure_subset_iff.2 (hIW.trans (image_mono subset_union_left))
        (hy.continuousOn.image_closure ?_)
      rw [closure_Ioo hltj.ne]
      exact mem_image_of_mem y hv
    have hends : ∀ v ∈ Icc (ν j) (ν (j + 1)), y v ∈ X →
        inv (y v) ∈ arcX i := fun v hv hvX => by
      obtain ⟨w, hw, hwv⟩ := hjmap hv
      rw [← hwv, hinv w (hcell hw)]
      rcases hw with hw | hw | ⟨_, ⟨v', hv', rfl⟩, rfl⟩
      · exact absurd (hwv ▸ hvX) (hin w (hinball hw))
      · exact hw
      · rw [(hinv' _ (hmap hv')).2] at hwv
        rcases eq_or_lt_of_le hv'.1 with h1 | h1
        · rw [← h1]; exact hA.left_mem
        rcases eq_or_lt_of_le hv'.2 with h2 | h2
        · rw [h2]; exact hA.right_mem
        · exact absurd (hwv ▸ hvX) (hνoff i v' ⟨h1, h2⟩)
    have hl := hends _ (left_mem_Icc.2 hltj.le) (hνX j)
    have hr := hends _ (right_mem_Icc.2 hltj.le) (hνX (j + 1))
    have hjd : MapsTo y (Icc (ν j) (ν (j + 1))) (d '' closedBall 0 1) :=
      hjmap.mono_right (image_mono hcell)
    have hjc : j ∈ cand := by
      refine ⟨hj, hjd, ⟨_, hl.1, hl.2.1, (hinv' _ (hjd (left_mem_Icc.2 hltj.le))).2⟩,
        ⟨_, hr.1, hr.2.1, (hinv' _ (hjd (right_mem_Icc.2 hltj.le))).2⟩, fun h => ?_⟩
      obtain ⟨m, hm⟩ := exists_eq_add_intCast_of_eq hper hinj h
      have hle : ν (j + 1) ≤ ν j + 1 := hνn j ▸ hνm.monotone (by omega)
      have : m = 1 := by
        have h1 : (0 : ℝ) < m := by linarith
        have h2 : (m : ℝ) ≤ 1 := by linarith
        have h1' : (0 : ℤ) < m := by exact_mod_cast h1
        have h2' : m ≤ 1 := by exact_mod_cast h2
        omega
      have hn1 : j + 1 = j + n := hνm.injective (by rw [hνn, hm, this]; norm_num)
      exact hji (by omega)
    have hsubJ : J j ⊆ Jordan.cell (J i) := by
      rintro w (⟨hw1, hw2, hw3⟩ | ⟨_, ⟨v, hv, rfl⟩, rfl⟩)
      · exact Or.inr (Or.inl ⟨hw1, hw2, uIcc_subset_uIcc hl.2.2 hr.2.2 hw3⟩)
      · obtain ⟨w, hw, hwv⟩ := hjmap hv
        rwa [← hwv, hinv w (hcell hw)]
    have hle := himin hjc (cell_subset_cell (hJc i hic) (hJc j hjc) hsubJ)
    -- the point lies on the smaller curve
    have hzJ : z ∈ J j := Or.inr ⟨y u, mem_image_of_mem y (Ioo_subset_Icc_self huIoo),
      by rw [hu, hinv z (ball_subset_closedBall hzb)]⟩
    obtain ⟨v, hvi, hvo⟩ := mem_closure_iff.1
      (frontier_subset_closure ((hJc j hjc).frontier_outside.symm ▸ hzJ)) _
      (hJc i hic).isOpen_inside hz
    exact disjoint_left.1 (Jordan.disjoint_cell_outside _) (hle (Or.inl hvi)) hvo
  refine ⟨d ∘ h, hd'.continuousOn, hd'.injOn, fun z hz => mem_image_of_mem d (hhm hz),
    fun z hz him => ?_, fun z hz him => ?_, ?_, fun z hz him => ?_⟩
  · obtain ⟨h1, h2, -⟩ := hhA z hz him
    exact hup _ h1 h2
  · obtain ⟨_, ⟨v, hv, rfl⟩, hvz⟩ := hhB z hz him
    exact ⟨v, by rw [comp_apply, ← hvz, (hinv' _ (hmap hv)).2]⟩
  · intro z hz hXY
    have hzi : h z ∈ Jordan.inside (J i) := hhb.le (mem_image_of_mem h hz)
    rcases hXY with h' | h'
    exacts [hin _ (hinball hzi) h', hfree _ hzi h']
  · -- off the corners the sides are off the other curve
    rintro ⟨hzX, v₀, hv₀⟩
    have hzne : h z ∉ ({inv (y (ν i)), inv (y (ν (i + 1)))} : Set ℂ) := by
      rintro (h' | h')
      · exact him (h.injective (h'.trans hh1.symm) ▸ Complex.one_im)
      · exact him (h.injective ((mem_singleton_iff.1 h').trans hh2.symm) ▸ by simp)
    have hnB : h z ∉ arcY i := by
      rintro ⟨_, ⟨v, hv, rfl⟩, hvz⟩
      refine hνoff i v ⟨lt_of_le_of_ne hv.1 ?_, lt_of_le_of_ne hv.2 ?_⟩ ?_
      · rintro rfl; exact hzne (Or.inl hvz.symm)
      · rintro rfl; exact hzne (Or.inr hvz.symm)
      · rw [← (hinv' _ (hmap hv)).2, hvz]; exact hzX
    obtain ⟨hz1, hz2, -⟩ : h z ∈ arcX i := by
      rcases le_total 0 z.im with h' | h'
      exacts [hhA z hz h', absurd (hhB z hz h') hnB]
    set p := d (h z)
    have hclW : closure ((d ∘ h) '' ball 0 1) = (d ∘ h) '' closedBall 0 1 :=
      closure_image_ball_of_isDiscMap hd'
    have hcl : IsClosed (d '' arcY i) :=
      (hB.isCompact.image_of_continuousOn (hd.continuousOn.mono fun w hw =>
        hcell (Or.inr (Or.inr hw)))).isClosed
    rcases eventually_mem_or_of_crossing (X := X) (W := (d ∘ h) '' ball 0 1)
        (hd'.isOpen_image_ball hS) (p := p)
        (hd'.mem_closure_image_ball hz.le)
        (by rw [hclW]; exact hd'.notMem_interior hS hz)
        hcl.isOpen_compl (fun ⟨w, hw, hwp⟩ => hnB (hd.injOn (hcell (Or.inr (Or.inr hw)))
          (hhm (mem_closedBall_zero_iff.2 hz.le)) hwp ▸ hw))
        (by
          rintro x ⟨hx, hx'⟩
          obtain ⟨w, hw, rfl⟩ := frontier_image_ball_subset hS hd' hx
          rw [mem_sphere_zero_iff_norm] at hw
          rcases le_total 0 w.im with h' | h'
          · obtain ⟨h1, h2, -⟩ := hhA w hw h'
            exact hup _ h1 h2
          · exact absurd (mem_image_of_mem d (hhB w hw h')) hx')
        hy hper hinj hv₀ (ht.1 p ⟨hzX, v₀, hv₀⟩ (notMem_empty _)) with
      ⟨h', -⟩ | ⟨h', -⟩ <;>
    · obtain ⟨v, ⟨w, hw, hwv⟩⟩ := h'.exists
      exact hfree (h w) (hhb.le (mem_image_of_mem h hw)) ⟨v, hwv.symm⟩

/-- **Rungs or a smaller bigon.** A periodic simple path that crosses the two circles of a bigon
is kept in its place by an isotopy that frees the corners, or it has a bigon with one of them in
the same set. -/
theorem exists_push_or_hasBigon [SecondCountableTopology S] (hS : HasPlaneCharts S)
    {x k : Circle → S} (hx : Continuous x) (hxi : Injective x) (hk : Continuous k)
    (hki : Injective k) (hkx : Transverse ∅ (range k) (range x)) {y : ℝ → S} (hy : Continuous y)
    (hper : Periodic y 1) (hinj : InjOn y (Ico 0 1)) (hxy : Transverse ∅ (range x) (range y))
    (hky : Transverse ∅ (range k) (range y)) (hxf : (range y ∩ range x).Finite)
    (hkf : (range y ∩ range k).Finite) (htri : ∀ z ∈ range x, z ∈ range k → z ∉ range y)
    (hne : (range y ∩ (range x ∪ range k)).Nonempty) {F : Set S}
    (hb : HasBigon F (range x) (range k)) :
    (∃ H : I → S ≃ₜ S, Continuous (fun p : I × S => H p.1 p.2) ∧ H 0 = Homeomorph.refl S ∧
        H 1 '' range y = range y ∧
        ∃ z ∈ range x ∩ range k, H 1 '' range x ∩ range k ⊆ (range x ∩ range k) \ {z}) ∨
      HasBigon F (range x) (range y) ∨ HasBigon F (range k) (range y) := by
  classical
  obtain ⟨d, hdc, hdi, hdF, hup, hlo, hin, hrim⟩ := hb
  have hd : IsDiscMap d := ⟨hdc, hdi⟩
  have hYc : IsClosed (range y) := by
    rw [← hper.image_Icc zero_lt_one 0]
    exact (isCompact_Icc.image hy).isClosed
  set inv := invFunOn d (closedBall 0 1)
  have hinvc : ContinuousOn inv (d '' closedBall 0 1) :=
    Jordan.continuousOn_invFunOn (isCompact_closedBall _ _) hdc hdi
  have hinv : ∀ z ∈ closedBall (0 : ℂ) 1, inv (d z) = z := fun z hz =>
    hdi.leftInvOn_invFunOn hz
  have hinv' : ∀ p ∈ d '' closedBall 0 1, inv p ∈ closedBall (0 : ℂ) 1 ∧ d (inv p) = p :=
    fun p ⟨z, hz, hzp⟩ => ⟨invFunOn_mem ⟨z, hz, hzp⟩, invFunOn_eq ⟨z, hz, hzp⟩⟩
  have hsph : ∀ z ∈ sphere (0 : ℂ) 1, d z ∈ range x ∪ range k := fun z hz => by
    rcases le_total 0 z.im with h | h
    exacts [Or.inl (hup z (mem_sphere_zero_iff_norm.1 hz) h),
      Or.inr (hlo z (mem_sphere_zero_iff_norm.1 hz) h)]
  have hsW : ∀ p ∈ d '' sphere 0 1, p ∉ d '' ball 0 1 := by
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
    rw [hdi (ball_subset_closedBall hw) (sphere_subset_closedBall hz) hwz] at hw
    exact (mem_ball_zero_iff.1 hw).ne (mem_sphere_zero_iff_norm.1 hz)
  have hclW := closure_image_ball_of_isDiscMap hd
  have hWoff : ∀ v, y v ∈ d '' ball 0 1 → y v ∉ range x ∪ range k := fun v ⟨w, hw, hwv⟩ =>
    hwv ▸ hin w hw
  have hcases : ∀ v, y v ∈ d '' closedBall 0 1 → y v ∈ d '' ball 0 1 ∨ y v ∈ d '' sphere 0 1 :=
    fun v h => by rwa [← ball_union_sphere, image_union] at h
  by_cases hT : ∃ v, y v ∈ d '' sphere 0 1
  swap
  · -- the path is off the disc
    left
    push Not at hT
    have hsub : range y ⊆ d '' ball 0 1 ∪ (d '' closedBall 0 1)ᶜ := by
      rintro _ ⟨v, rfl⟩
      by_cases hv : y v ∈ d '' closedBall 0 1
      exacts [Or.inl ((hcases v hv).resolve_right (hT v)), Or.inr hv]
    have hout : range y ⊆ (d '' closedBall 0 1)ᶜ := by
      refine (IsPreconnected.subset_or_subset (hd.isOpen_image_ball hS)
        hd.isCompact_image.isClosed.isOpen_compl
        (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)) hsub
        (isPreconnected_range hy)).resolve_left fun h => ?_
      obtain ⟨_, ⟨v, rfl⟩, hv⟩ := hne
      exact hWoff v (h (mem_range_self v)) hv
    exact exists_fewer_of_bigon_rungs hS hx hxi hk hki hkx hdc hdi hup hlo hin hrim hYc
      (fun i : Fin 0 => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
      (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
      (fun z hz => by simpa using fun h => hout h (mem_image_of_mem d hz))
      (fun i => i.elim0) fun i => i.elim0
  obtain ⟨n, ν, hn, hνm, hνn, -, -, -, hνX, hνoff⟩ := exists_cut_times hper
    (S := d '' sphere 0 1) (Finite.of_finite_image ((hxf.union hkf).subset (by
      rintro _ ⟨v, ⟨-, z, hz, hzv⟩, rfl⟩
      exact (hsph z hz).imp (fun h => ⟨mem_range_self v, hzv ▸ h⟩)
        fun h => ⟨mem_range_self v, hzv ▸ h⟩)) (hinj.mono fun v hv => hv.1)) hT
  set In : ℕ → Prop := fun i => ∀ v ∈ Ioo (ν i) (ν (i + 1)), y v ∈ d '' ball 0 1
  have hlt : ∀ i, ν i < ν (i + 1) := fun i => hνm (Nat.lt_succ_self i)
  -- each interval is inside or off the disc
  have hdich : ∀ i, In i ∨ ∀ v ∈ Ioo (ν i) (ν (i + 1)), y v ∉ d '' closedBall 0 1 := fun i => by
    refine (IsPreconnected.subset_or_subset (hd.isOpen_image_ball hS)
      hd.isCompact_image.isClosed.isOpen_compl
      (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)) ?_
      (isPreconnected_Ioo.image y hy.continuousOn)).imp
        (fun h v hv => h (mem_image_of_mem y hv)) fun h v hv => h (mem_image_of_mem y hv)
    rintro _ ⟨v, hv, rfl⟩
    by_cases hvd : y v ∈ d '' closedBall 0 1
    exacts [Or.inl ((hcases v hvd).resolve_right (hνoff i v hv)), Or.inr hvd]
  have hInn : ∀ i, In (i + n) ↔ In i := fun i => by
    have h1 := hνn i
    have h2 : ν (i + n + 1) = ν (i + 1) + 1 := by rw [show i + n + 1 = i + 1 + n by omega, hνn]
    constructor <;> intro h v hv
    · rw [← hper v]
      exact h (v + 1) ⟨by linarith [hv.1], by linarith [hv.2]⟩
    · rw [show v = v - 1 + 1 by ring, hper]
      exact h (v - 1) ⟨by linarith [hv.1], by linarith [hv.2]⟩
  -- at each point of the rim one interval is inside
  have hxor : ∀ m, (In m ∧ ¬In (m + 1)) ∨ (¬In m ∧ In (m + 1)) := by
    intro m
    obtain ⟨z, hz, hzv⟩ := hνX (m + 1)
    have hzn := mem_sphere_zero_iff_norm.1 hz
    have hnXK : ¬(y (ν (m + 1)) ∈ range x ∧ y (ν (m + 1)) ∈ range k) := fun h =>
      htri _ h.1 h.2 (mem_range_self _)
    have key : ∀ A B : Set S, IsClosed B → Transverse ∅ A (range y) →
        y (ν (m + 1)) ∈ A → y (ν (m + 1)) ∉ B → frontier (d '' ball 0 1) ∩ Bᶜ ⊆ A →
        ((∀ᶠ t in 𝓝[<] ν (m + 1), y t ∈ d '' ball 0 1) ∧
            ∀ᶠ t in 𝓝[>] ν (m + 1), y t ∉ closure (d '' ball 0 1)) ∨
          ((∀ᶠ t in 𝓝[>] ν (m + 1), y t ∈ d '' ball 0 1) ∧
            ∀ᶠ t in 𝓝[<] ν (m + 1), y t ∉ closure (d '' ball 0 1)) :=
      fun A B hB hA hpA hpB hfr => eventually_mem_or_of_crossing (hd.isOpen_image_ball hS)
        (hzv ▸ hd.mem_closure_image_ball hzn.le)
        (by rw [hclW, ← hzv]; exact hd.notMem_interior hS hzn) hB.isOpen_compl hpB hfr hy hper
        hinj rfl (hA.1 _ ⟨hpA, mem_range_self _⟩ (notMem_empty _))
    have hfrS : frontier (d '' ball 0 1) ⊆ range x ∪ range k := fun p hp => by
      obtain ⟨w, hw, rfl⟩ := frontier_image_ball_subset hS hd hp
      exact hsph w hw
    have hev : ((∀ᶠ t in 𝓝[<] ν (m + 1), y t ∈ d '' ball 0 1) ∧
          ∀ᶠ t in 𝓝[>] ν (m + 1), y t ∉ closure (d '' ball 0 1)) ∨
        ((∀ᶠ t in 𝓝[>] ν (m + 1), y t ∈ d '' ball 0 1) ∧
          ∀ᶠ t in 𝓝[<] ν (m + 1), y t ∉ closure (d '' ball 0 1)) := by
      rcases hsph z hz with h | h <;> rw [hzv] at h
      · exact key _ _ (isCompact_range hk).isClosed hxy h (fun h' => hnXK ⟨h, h'⟩)
          fun p hp => (hfrS hp.1).resolve_right hp.2
      · exact key _ _ (isCompact_range hx).isClosed hky h (fun h' => hnXK ⟨h', h⟩)
          fun p hp => (hfrS hp.1).resolve_left hp.2
    have hl : ∀ {P : ℝ → Prop}, (∀ᶠ t in 𝓝[<] ν (m + 1), P t) →
        ∃ t ∈ Ioo (ν m) (ν (m + 1)), P t := fun hP => by
      obtain ⟨t, ht1, ht2⟩ := (hP.and (Ioo_mem_nhdsLT (hlt m))).exists
      exact ⟨t, ht2, ht1⟩
    have hr : ∀ {P : ℝ → Prop}, (∀ᶠ t in 𝓝[>] ν (m + 1), P t) →
        ∃ t ∈ Ioo (ν (m + 1)) (ν (m + 1 + 1)), P t := fun hP => by
      obtain ⟨t, ht1, ht2⟩ := (hP.and (Ioo_mem_nhdsGT (hlt (m + 1)))).exists
      exact ⟨t, ht2, ht1⟩
    rcases hev with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨t, ht, htW⟩ := hl h1
      obtain ⟨t', ht', htW'⟩ := hr h2
      exact Or.inl ⟨(hdich m).resolve_right fun h => h t ht (image_mono ball_subset_closedBall htW),
        fun h => htW' (subset_closure (h t' ht'))⟩
    · obtain ⟨t, ht, htW⟩ := hr h1
      obtain ⟨t', ht', htW'⟩ := hl h2
      exact Or.inr ⟨fun h => htW' (subset_closure (h t' ht')), (hdich (m + 1)).resolve_right
        fun h => h t ht (image_mono ball_subset_closedBall htW)⟩
  have hnadj : ∀ m, In m → ¬In (m + 1) := fun m h => by
    rcases hxor m with ⟨-, h'⟩ | ⟨h', -⟩
    exacts [h', absurd h h']
  have hn2 : 2 ≤ n := by
    by_contra! h
    have h1 : n = 1 := by omega
    rcases hxor 0 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact h3 (h1 ▸ (hInn 0).2 h2)
    · exact h2 ((hInn 0).1 (h1.symm ▸ h3))
  have hlen : ∀ i, ν (i + 1) < ν i + 1 := fun i => hνn i ▸ hνm (by omega)
  -- an inside interval with its ends
  have hmap : ∀ i, In i → MapsTo y (Icc (ν i) (ν (i + 1))) (d '' closedBall 0 1) :=
      fun i hi v hv => by
    rw [← hclW]
    refine closure_mono (show MapsTo y (Ioo (ν i) (ν (i + 1))) _ from hi).image_subset
      (hy.continuousOn.image_closure ?_)
    rw [closure_Ioo (hlt i).ne]
    exact mem_image_of_mem y hv
  have hend : ∀ i, (y (ν i) ∈ range x ∧ y (ν i) ∉ range k ∧
        ∃ z, ‖z‖ = 1 ∧ 0 < z.im ∧ d z = y (ν i)) ∨
      (y (ν i) ∈ range k ∧ y (ν i) ∉ range x ∧ ∃ z, ‖z‖ = 1 ∧ z.im < 0 ∧ d z = y (ν i)) := by
    intro i
    obtain ⟨z, hz, hzv⟩ := hνX i
    have hzn := mem_sphere_zero_iff_norm.1 hz
    rcases lt_trichotomy z.im 0 with h | h | h
    · exact Or.inr ⟨hzv ▸ hlo z hzn h.le,
        fun h' => htri _ h' (hzv ▸ hlo z hzn h.le) (mem_range_self _), z, hzn, h, hzv⟩
    · exact absurd (mem_range_self (ν i)) (htri _ (hzv ▸ hup z hzn h.ge) (hzv ▸ hlo z hzn h.le))
    · exact Or.inl ⟨hzv ▸ hup z hzn h.le,
        fun h' => htri _ (hzv ▸ hup z hzn h.le) h' (mem_range_self _), z, hzn, h, hzv⟩
  have hoff : ∀ i, In i → ∀ v ∈ Ioo (ν i) (ν (i + 1)), y v ∉ range x ∪ range k := fun i hi v hv =>
    hWoff v (hi v hv)
  have hneq : ∀ i, y (ν i) ≠ y (ν (i + 1)) := fun i h => (hlt i).ne
    (injOn_Icc_of_periodic hper hinj (hlen i) (left_mem_Icc.2 (hlt i).le)
      (right_mem_Icc.2 (hlt i).le) h)
  by_cases hXX : ∃ i, In i ∧ y (ν i) ∈ range x ∧ y (ν (i + 1)) ∈ range x
  · right; left
    obtain ⟨i, hi, h1, h2⟩ := hXX
    have hU : ∀ j, y (ν j) ∈ range x → ∃ z, ‖z‖ = 1 ∧ 0 ≤ z.im ∧ d z = y (ν j) := fun j hj => by
      rcases hend j with ⟨-, -, z, a, b, c⟩ | ⟨-, h, -⟩
      exacts [⟨z, a, b.le, c⟩, absurd hj h]
    exact (hasBigon_of_arc hS hd hy hper hinj hxy hxf hup (fun z hz h => hin z hz (Or.inl h))
      (hlt i) (hmap i hi) (fun v hv h => hoff i hi v hv (Or.inl h)) (hU i h1) (hU _ h2)
      (hneq i)).mono hdF.image_subset
  by_cases hKK : ∃ i, In i ∧ y (ν i) ∈ range k ∧ y (ν (i + 1)) ∈ range k
  · right; right
    obtain ⟨i, hi, h1, h2⟩ := hKK
    have hm : MapsTo (conj : ℂ → ℂ) (closedBall 0 1) (closedBall 0 1) := fun z hz => by
      simpa using hz
    have hd' : IsDiscMap (d ∘ conj) :=
      hd.comp ⟨Complex.continuous_conj.continuousOn, (starRingEnd ℂ).injective.injOn⟩ hm
    have himg : (d ∘ conj) '' closedBall 0 1 = d '' closedBall 0 1 := by
      rw [image_comp]
      congr 1
      exact Subset.antisymm hm.image_subset fun z hz => ⟨conj z, hm hz, by simp⟩
    have hU : ∀ j, y (ν j) ∈ range k → ∃ z, ‖z‖ = 1 ∧ 0 ≤ z.im ∧ (d ∘ conj) z = y (ν j) :=
        fun j hj => by
      rcases hend j with ⟨-, h, -⟩ | ⟨-, -, z, a, b, c⟩
      exacts [absurd hj h,
        ⟨conj z, by rw [RCLike.norm_conj, a], by simpa using b.le, by simpa using c⟩]
    refine (hasBigon_of_arc hS hd' hy hper hinj hky hkf
      (fun z hz hz' => hlo _ (by rw [RCLike.norm_conj, hz]) (by simpa using hz'))
      (fun z hz h => hin _ (by simpa using hz) (Or.inr h))
      (hlt i) (himg ▸ hmap i hi) (fun v hv h => hoff i hi v hv (Or.inr h)) (hU i h1) (hU _ h2)
      (hneq i)).mono ?_
    rw [himg]
    exact hdF.image_subset
  -- all arcs are rungs
  left
  push Not at hXX hKK
  set Is : Finset ℕ := (Finset.range n).filter In
  let e := Is.equivFin.symm
  have hIs : ∀ a, (e a : ℕ) < n ∧ In (e a) := fun a =>
    (Finset.mem_filter.1 (e a).2).imp_left Finset.mem_range.1
  let P : ℕ → ℂ := fun i => if y (ν i) ∈ range x then inv (y (ν i)) else inv (y (ν (i + 1)))
  let Q : ℕ → ℂ := fun i => if y (ν i) ∈ range x then inv (y (ν (i + 1))) else inv (y (ν i))
  have hinvend : ∀ {j} {z : ℂ}, ‖z‖ = 1 → d z = y (ν j) → inv (y (ν j)) = z := fun {j z} hz h =>
    h ▸ hinv z (mem_closedBall_zero_iff.2 hz.le)
  have hPQ : ∀ i, In i → (‖P i‖ = 1 ∧ 0 < (P i).im ∧ d (P i) ∈ range y ∧ d (P i) ∈ range x) ∧
      (‖Q i‖ = 1 ∧ (Q i).im < 0 ∧ d (Q i) ∈ range y ∧ d (Q i) ∈ range k) := by
    intro i hi
    rcases hend i with ⟨hx1, -, z, a, b, c⟩ | ⟨hk1, hx1, z, a, b, c⟩
    · rcases hend (i + 1) with ⟨h2, -⟩ | ⟨h2, -, w, a', b', c'⟩
      · exact absurd h2 (hXX i hi hx1)
      · simp only [P, Q, if_pos hx1, hinvend a c, hinvend a' c', c, c']
        exact ⟨⟨a, b, mem_range_self _, hx1⟩, a', b', mem_range_self _, h2⟩
    · rcases hend (i + 1) with ⟨h2, -, w, a', b', c'⟩ | ⟨h2, -⟩
      · simp only [P, Q, if_neg hx1, hinvend a c, hinvend a' c', c, c']
        exact ⟨⟨a', b', mem_range_self _, h2⟩, a, b, mem_range_self _, hk1⟩
      · exact absurd h2 (hKK i hi hk1)
  set r : ℕ → Set ℂ := fun i => inv '' (y '' Icc (ν i) (ν (i + 1)))
  have hrarc : ∀ i, In i → Jordan.IsArc (r i) (P i) (Q i) := fun i hi => by
    have h0 : Jordan.IsArc (r i) (inv (y (ν i))) (inv (y (ν (i + 1)))) :=
      (Jordan.IsArc.of_Icc (hlt i) hy.continuousOn
        (injOn_Icc_of_periodic hper hinj (hlen i))).image (hinvc.mono (hmap i hi).image_subset)
        fun a ha b hb h => by
          rw [← (hinv' a ((hmap i hi).image_subset ha)).2,
            ← (hinv' b ((hmap i hi).image_subset hb)).2, h]
    simp only [P, Q]
    split_ifs
    exacts [h0, h0.symm]
  have hrmem : ∀ {i} {z}, In i → z ∈ r i →
      (z ∈ ball (0 : ℂ) 1 ∨ z ∈ ({P i, Q i} : Set ℂ)) ∧ d z ∈ range y := by
    rintro i _ hi ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨?_, v, ((hinv' _ (hmap i hi hv)).2).symm⟩
    rcases eq_or_lt_of_le hv.1 with h1 | h1
    · right; rw [← h1]; simp only [P, Q]; split_ifs <;> simp
    rcases eq_or_lt_of_le hv.2 with h2 | h2
    · right; rw [h2]; simp only [P, Q]; split_ifs <;> simp
    · obtain ⟨w, hw, hwv⟩ := hi v ⟨h1, h2⟩
      left
      rwa [← hwv, hinv w (ball_subset_closedBall hw)]
  refine exists_fewer_of_bigon_rungs hS hx hxi hk hki hkx hdc hdi hup hlo hin hrim hYc
    (fun a => r (e a)) (fun a => P (e a)) (fun a => Q (e a))
    (fun a => hrarc _ (hIs a).2) (fun a z hz => (hrmem (hIs a).2 hz).1)
    (fun a => ⟨(hPQ _ (hIs a).2).1.1, (hPQ _ (hIs a).2).1.2.1⟩)
    (fun a => ⟨(hPQ _ (hIs a).2).2.1, (hPQ _ (hIs a).2).2.2.1⟩) ?_ ?_
    (fun a => CrossesAt.symm (hxy.1 _ ⟨(hPQ _ (hIs a).2).1.2.2.2, (hPQ _ (hIs a).2).1.2.2.1⟩
      (notMem_empty _)))
    (fun a => CrossesAt.symm (hky.1 _ ⟨(hPQ _ (hIs a).2).2.2.2.2, (hPQ _ (hIs a).2).2.2.2.1⟩
      (notMem_empty _)))
  · intro a b hab
    obtain ⟨hil, hi⟩ := hIs a
    obtain ⟨hjl, hj⟩ := hIs b
    have hij : (e a : ℕ) ≠ e b := fun h => hab (e.injective (Subtype.ext h))
    generalize (e a : ℕ) = i at *
    generalize (e b : ℕ) = j at *
    refine disjoint_left.2 ?_
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩ ⟨_, ⟨w, hw, rfl⟩, hwv⟩
    have heq : y w = y v := by
      rw [← (hinv' _ (hmap j hj hw)).2, hwv, (hinv' _ (hmap i hi hv)).2]
    have hord : ∀ p < n, ν 0 ≤ ν p ∧ ν (p + 1) ≤ ν 0 + 1 := fun p hp =>
      ⟨hνm.monotone (Nat.zero_le p), hνn 0 ▸ hνm.monotone (by omega)⟩
    have hsame : ∀ {p} {u : ℝ}, In p → u ∈ Icc (ν p) (ν (p + 1)) →
        y u ∈ d '' sphere 0 1 → u = ν p ∨ u = ν (p + 1) := fun {p u} hp hu hs => by
      by_contra! h
      exact hsW _ hs (hp u ⟨lt_of_le_of_ne hu.1 (Ne.symm h.1), lt_of_le_of_ne hu.2 h.2⟩)
    by_cases hs : y v ∈ d '' sphere 0 1
    · obtain ⟨m, hm, hmv⟩ : ∃ m, (m = i ∨ m = i + 1) ∧ v = ν m :=
        (hsame hi hv hs).elim (fun h => ⟨i, Or.inl rfl, h⟩) fun h => ⟨i + 1, Or.inr rfl, h⟩
      obtain ⟨l, hl, hlw⟩ : ∃ l, (l = j ∨ l = j + 1) ∧ w = ν l :=
        (hsame hj hw (heq ▸ hs)).elim (fun h => ⟨j, Or.inl rfl, h⟩) fun h => ⟨j + 1, Or.inr rfl, h⟩
      obtain ⟨q, hq⟩ := exists_eq_add_intCast_of_eq hper hinj heq
      rw [hmv, hlw] at hq
      have hrange : ∀ p ≤ n, ν 0 ≤ ν p ∧ ν p ≤ ν 0 + 1 := fun p hp =>
        ⟨hνm.monotone (Nat.zero_le p), hνn 0 ▸ hνm.monotone (by omega)⟩
      have hm' := hrange m (by omega)
      have hl' := hrange l (by omega)
      have hq1 : |q| ≤ 1 := by
        exact_mod_cast (show |(q : ℝ)| ≤ 1 from abs_le.2 ⟨by linarith, by linarith⟩)
      obtain rfl | rfl | rfl : q = -1 ∨ q = 0 ∨ q = 1 := by
        rw [abs_le] at hq1; omega
      · have h' : l = m + n := hνm.injective (by rw [hνn]; push_cast at hq; linarith)
        have h0 : i = 0 ∧ j + 1 = n := by omega
        exact hnadj j hj (by rw [h0.2]; simpa [h0.1] using (hInn 0).2 (h0.1 ▸ hi))
      · have h' : m = l := hνm.injective (by push_cast at hq; linarith)
        rcases hm with rfl | rfl <;> rcases hl with hl | hl
        · exact hij (h'.trans hl)
        · exact hnadj j hj ((h'.trans hl) ▸ hi)
        · exact hnadj i hi (show In (i + 1) by rw [h'.trans hl]; exact hj)
        · exact hij (by omega)
      · have h' : m = l + n := hνm.injective (by rw [hνn]; push_cast at hq; linarith)
        have h0 : j = 0 ∧ i + 1 = n := by omega
        exact hnadj i hi (by rw [h0.2]; simpa [h0.1] using (hInn 0).2 (h0.1 ▸ hj))
    · have hv' : v ∈ Ioo (ν i) (ν (i + 1)) := ⟨lt_of_le_of_ne hv.1 (fun h => hs (h ▸ hνX i)),
        lt_of_le_of_ne hv.2 fun h => hs (h ▸ hνX (i + 1))⟩
      have hw' : w ∈ Ioo (ν j) (ν (j + 1)) :=
        ⟨lt_of_le_of_ne hw.1 (fun h => hs (heq ▸ h ▸ hνX j)),
          lt_of_le_of_ne hw.2 fun h => hs (heq ▸ h ▸ hνX (j + 1))⟩
      have hvw : w = v := eq_of_abs_sub_lt_one hper hinj heq (abs_lt.2
        ⟨by linarith [(hord i hil).1, (hord j hjl).2, hv'.1, hw'.2],
          by linarith [(hord i hil).2, (hord j hjl).1, hv'.2, hw'.1]⟩)
      rw [hvw] at hw'
      rcases lt_or_gt_of_ne hij with h | h
      · linarith [hνm.monotone (show i + 1 ≤ j from h), hw'.1, hv'.2]
      · linarith [hνm.monotone (show j + 1 ≤ i from h), hw'.2, hv'.1]
  · intro z hz
    refine ⟨fun hY => ?_, fun hU => ?_⟩
    · obtain ⟨u₀, hu₀⟩ := hY
      obtain ⟨m, i, hi, hui⟩ := exists_interval_of_cuts hn hνn u₀
      have hu : y (u₀ - m) = d z := by
        rw [← hu₀]
        simpa using hper.sub_int_mul_eq m (x := u₀)
      have hin' : ∀ p, p < n → In p → ∀ v ∈ Icc (ν p) (ν (p + 1)), y v = d z →
          z ∈ ⋃ a, r (e a) := fun p hp hIn v hv hvz =>
        mem_iUnion.2 ⟨e.symm ⟨p, by simp [Is, hp, hIn]⟩, by
          rw [e.apply_symm_apply]
          exact ⟨y v, mem_image_of_mem y hv, by rw [hvz, hinv z hz]⟩⟩
      rcases eq_or_lt_of_le hui.1 with h | h
      · have hyz : y (ν i) = d z := h ▸ hu
        by_cases hIn : In i
        · exact hin' i hi hIn _ (left_mem_Icc.2 (hlt i).le) hyz
        · rcases Nat.eq_zero_or_pos i with rfl | hpos
          · have hIn' : In (n - 1) := by
              rcases hxor (n - 1) with ⟨h1, -⟩ | ⟨-, h1⟩
              · exact h1
              · rw [Nat.sub_add_cancel hn] at h1
                exact absurd ((hInn 0).1 (by rwa [zero_add])) hIn
            refine hin' (n - 1) (by omega) hIn' (ν n) ?_ ?_
            · rw [Nat.sub_add_cancel hn]; exact ⟨hνm.monotone (by omega), le_rfl⟩
            · rw [← zero_add n, hνn, hper]; exact hyz
          · have hIn' : In (i - 1) := by
              rcases hxor (i - 1) with ⟨h1, -⟩ | ⟨-, h1⟩
              · exact h1
              · rw [Nat.sub_add_cancel hpos] at h1
                exact absurd h1 hIn
            refine hin' (i - 1) (by omega) hIn' (ν i) ?_ hyz
            rw [Nat.sub_add_cancel hpos]
            exact ⟨hνm.monotone (by omega), le_rfl⟩
      · have hIn : In i := (hdich i).resolve_right fun h' =>
          h' _ ⟨h, hui.2⟩ (hu ▸ mem_image_of_mem d hz)
        exact hin' i hi hIn _ ⟨h.le, hui.2.le⟩ hu
    · obtain ⟨a, ha⟩ := mem_iUnion.1 hU
      exact (hrmem (hIs a).2 ha).2

end Surface

end
