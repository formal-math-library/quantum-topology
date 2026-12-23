/-
An arc of one circle and an interval of another, pushed off their first common point.
-/
import Canon.Lemmas.Port.Manifold.Surface.PlanarRegion
import Canon.Lemmas.MarkedSurface.SphereCharts
import Canon.Lemmas.Surface.ArcPlane
import Canon.Lemmas.Surface.CrossingSides
import Canon.Lemmas.Surface.NormalCurve

/-!
# The pushed circle

Let the circles `E` and `D` of a surface cross transversally in finitely many points and let an
arc of `E` run off `D` between two of them. The arc closed up along `D` is homotopic to a simple
circle that runs beside the arc, on the side into which `D` leaves its first end, and along `D`
between. This circle meets `E` only at common points of `E` and `D`, and misses the first end.

## Main results

* `Manifold3.SeifertIsotopy.exists_pushed_circle`
-/

open Set Function Filter Topology Metric

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {L : Type*} [TopologicalSpace L]

omit [TopologicalSpace L] in
/-- A periodic curve that is simple on a period takes equal values only at equal times mod 1. -/
private theorem exists_int_of_periodic {γ : ℝ → L} (hp : Periodic γ 1) (hi : InjOn γ (Ico 0 1))
    {s t : ℝ} (h : γ s = γ t) : ∃ m : ℤ, t = s + m := by
  have hfr : ∀ x : ℝ, γ (Int.fract x) = γ x := fun x => by
    have := hp.sub_int_mul_eq ⌊x⌋ (x := x)
    rwa [mul_one, Int.self_sub_floor] at this
  obtain ⟨m, hm⟩ := Int.fract_eq_fract.1 (hi ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
    ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩ (by rw [hfr, hfr, h]))
  exact ⟨m, by linarith⟩

omit [TopologicalSpace L] in
private theorem eq_of_periodic {γ : ℝ → L} (hp : Periodic γ 1) (hi : InjOn γ (Ico 0 1))
    {s t : ℝ} (h : γ s = γ t) (h1 : s - t < 1) (h2 : t - s < 1) : s = t := by
  obtain ⟨m, rfl⟩ := exists_int_of_periodic hp hi h
  have hm : |(m : ℝ)| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
  simp [Int.abs_lt_one_iff.1 (show |m| < 1 by exact_mod_cast hm)]

/-- **The sides at a crossing in a straightening of `E`**: the crossing circle runs from one side
of the axis to the other. -/
private theorem exists_opposite_sides {E D : Set L} {θ : ℝ → L} (hθ : Continuous θ)
    (hθp : Periodic θ 1) (hθi : InjOn θ (Ico 0 1)) (hθD : ∀ t, θ t ∈ D)
    (G : OpenPartialHomeomorph ℂ L) (hG : G.source = univ) {w x : ℝ} (hx : G (x : ℂ) = θ w)
    (hEG : ∀ᶠ z in 𝓝 (x : ℂ), G z ∈ E ↔ z.im = 0)
    (hc : ∃ c : OpenPartialHomeomorph L ℂ, θ w ∈ c.source ∧ c (θ w) = 0 ∧
      c '' (E ∩ c.source) = {z | z.im = 0} ∩ c.target ∧
      c '' (D ∩ c.source) = {z | z.re = 0} ∩ c.target) :
    ∃ (σ κ : ℝ), (σ = 1 ∨ σ = -1) ∧ 0 < κ ∧
      (∀ t ∈ Ioc w (w + κ), 0 < σ * (G.symm (θ t)).im) ∧
      ∀ t ∈ Ico (w - κ) w, σ * (G.symm (θ t)).im < 0 := by
  have hxt : θ w ∈ G.target := hx ▸ G.map_source (hG ▸ mem_univ _)
  have hGx : G.symm (θ w) = (x : ℂ) := by rw [← hx, G.left_inv (hG ▸ mem_univ _)]
  refine Surface.exists_sides_of_crossing (h := fun y => (G.symm y).im) hθ hθD
    (by norm_num : (0 : ℝ) < 1 / 4) (fun s hs t ht h => eq_of_periodic hθp hθi h
      (by linarith [hs.2, ht.1]) (by linarith [hs.1, ht.2])) ?_ ?_ ?_ hc
  · filter_upwards [G.open_target.mem_nhds hxt,
      (G.continuousAt_symm hxt).eventually (hGx.symm ▸ hEG)] with y hy hyE
    exact ⟨Complex.continuous_im.continuousAt.comp (G.continuousAt_symm hy),
      by rwa [G.right_inv hy] at hyE⟩
  all_goals
    rw [← hx]
  · refine ((G.continuousAt (hG ▸ mem_univ _)).tendsto.comp
      (((by fun_prop : Continuous fun d : ℝ => (x : ℂ) + (d : ℂ) * Complex.I).tendsto' 0 _
        (by simp)).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))).frequently
      (Eventually.frequently (eventually_nhdsWithin_of_forall fun d hd => ?_))
    simpa [G.left_inv (hG ▸ mem_univ _)] using hd
  · refine ((G.continuousAt (hG ▸ mem_univ _)).tendsto.comp
      (((by fun_prop : Continuous fun d : ℝ => (x : ℂ) + (d : ℂ) * Complex.I).tendsto' 0 _
        (by simp)).mono_left (nhdsWithin_le_nhds (s := Iio 0)))).frequently
      (Eventually.frequently (eventually_nhdsWithin_of_forall fun d hd => ?_))
    simpa [G.left_inv (hG ▸ mem_univ _)] using hd

variable [T2Space L]

/-- **The straightened arc**: near an arc of `E` that runs off `D`, the circle `E` is the axis of
a plane and the axis meets `D` only at the ends. -/
private theorem exists_straightened_arc (hS : Port.HasPlaneCharts L) {E D : Set L} {e : ℝ → L}
    (he : Continuous e) (hep : Periodic e 1) (hei : InjOn e (Ico 0 1)) (heE : range e = E)
    (hfin : (E ∩ D).Finite) {a b : ℝ} (hab : a < b) (hba : b - a < 1)
    (hoff : ∀ t ∈ Ioo a b, e t ∉ D) :
    ∃ (f : ℂ → L) (ξ : ℝ → ℝ) (p q δ : ℝ), IsOpenEmbedding f ∧ ContinuousOn ξ (Icc a b) ∧
      p < ξ a ∧ ξ a < ξ b ∧ ξ b < q ∧ (∀ t ∈ Icc a b, f (ξ t : ℂ) = e t) ∧ 0 < δ ∧
      (∀ z : ℂ, z.re ∈ Icc p q → |z.im| < δ → (f z ∈ E ↔ z.im = 0)) ∧
      ∀ x ∈ Icc p q, f (x : ℂ) ∈ D → f (x : ℂ) = e a ∨ f (x : ℂ) = e b := by
  have heD : ∀ t, e t ∈ D → e t ∈ E ∩ D := fun t h => ⟨heE ▸ mem_range_self t, h⟩
  -- no further crossing near the arc
  have hT : {t | t ∈ Icc (b - 1) (a + 1) ∧ t ≠ a ∧ t ≠ b ∧ e t ∈ D}.Finite := by
    refine (hfin.biUnion (t := fun x => {t | t ∈ Icc (b - 1) (a + 1) ∧ e t = x})
      fun x _ => ?_).subset fun t ht => mem_biUnion (heD t ht.2.2.2) ⟨ht.1, rfl⟩
    by_cases hne : ∃ t₀, e t₀ = x
    · obtain ⟨t₀, rfl⟩ := hne
      refine ((finite_Icc ⌊b - 1 - t₀⌋ ⌈a + 1 - t₀⌉).image fun m : ℤ => t₀ + m).subset ?_
      rintro t ⟨ht, he'⟩
      obtain ⟨m, rfl⟩ := exists_int_of_periodic hep hei he'.symm
      refine ⟨m, ⟨?_, ?_⟩, rfl⟩
      · exact_mod_cast (Int.floor_le (b - 1 - t₀)).trans (show b - 1 - t₀ ≤ m by linarith [ht.1])
      · exact_mod_cast (show (m : ℝ) ≤ a + 1 - t₀ by linarith [ht.2]).trans (Int.le_ceil _)
    · exact finite_empty.subset fun t ht => (hne ⟨t, ht.2⟩).elim
  obtain ⟨η₀, hη₀, hTd⟩ : ∃ η₀ > 0, ∀ t ∈ {t | t ∈ Icc (b - 1) (a + 1) ∧ t ≠ a ∧ t ≠ b ∧ e t ∈ D},
      η₀ ≤ |t - a| ∧ η₀ ≤ |t - b| := by
    rcases eq_empty_or_nonempty {t | t ∈ Icc (b - 1) (a + 1) ∧ t ≠ a ∧ t ≠ b ∧ e t ∈ D} with h | h
    · exact ⟨1, one_pos, fun t ht => (h.le ht).elim⟩
    obtain ⟨t₀, ht₀, hmin⟩ := exists_min_image _ (fun t => min |t - a| |t - b|) hT h
    exact ⟨min |t₀ - a| |t₀ - b|, lt_min (abs_pos.2 (sub_ne_zero.2 ht₀.2.1))
      (abs_pos.2 (sub_ne_zero.2 ht₀.2.2.1)),
      fun t ht => ⟨(hmin t ht).trans (min_le_left _ _), (hmin t ht).trans (min_le_right _ _)⟩⟩
  set η := min (η₀ / 2) ((1 - (b - a)) / 4)
  have hη : 0 < η := lt_min (half_pos hη₀) (by linarith)
  have hηle := min_le_right (η₀ / 2) ((1 - (b - a)) / 4)
  have honly : ∀ t ∈ Icc (a - η) (b + η), e t ∈ D → t = a ∨ t = b := by
    intro t ht htD
    by_contra! hne
    have hout : t < a ∨ b < t := by
      by_contra! h
      exact hoff t ⟨lt_of_le_of_ne h.1 hne.1.symm, lt_of_le_of_ne h.2 hne.2⟩ htD
    obtain ⟨h1, h2⟩ := hTd t ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hne.1, hne.2, htD⟩
    have hlt := min_le_left (η₀ / 2) ((1 - (b - a)) / 4)
    rcases hout with h | h
    · rw [abs_of_neg (sub_neg.2 h)] at h1
      linarith [ht.1]
    · rw [abs_of_pos (sub_pos.2 h)] at h2
      linarith [ht.2]
  -- the arc is a segment of a plane
  set ℓ := b - a + 2 * η
  have hℓdef : ℓ = b - a + 2 * η := rfl
  have hℓ : 0 < ℓ := by linarith
  obtain ⟨f, hf, -, hf0, hf1, hseg⟩ := Surface.exists_segmentChart hS
    (γ := fun r => e (a - η + r * ℓ)) (he.comp (by fun_prop)).continuousOn
    (fun r hr r' hr' h => by
      have h1 : r * ℓ ≤ ℓ := mul_le_of_le_one_left hℓ.le hr.2
      have h2 : r' * ℓ ≤ ℓ := mul_le_of_le_one_left hℓ.le hr'.2
      have := eq_of_periodic hep hei h (by linarith [mul_nonneg hr'.1 hℓ.le])
        (by linarith [mul_nonneg hr.1 hℓ.le])
      exact mul_right_cancel₀ hℓ.ne' (add_left_cancel this))
    isOpen_univ (mapsTo_univ _ _)
  set G := hf.toOpenPartialHomeomorph f
  have hGs : G.source = univ := rfl
  have hGf : ∀ z, G z = f z := fun z => rfl
  have hfG : ∀ z, G.symm (f z) = z := fun z => G.left_inv (hGs ▸ mem_univ z)
  set ξ : ℝ → ℝ := fun t => (G.symm (e t)).re
  have hξ : ∀ t ∈ Icc (a - η) (b + η), ξ t ∈ Icc (0 : ℝ) 1 ∧ f (ξ t : ℂ) = e t := by
    intro t ht
    obtain ⟨_, ⟨x, hx, rfl⟩, hxt⟩ : e t ∈ f '' (Complex.ofReal '' Icc 0 1) := by
      rw [hseg]
      exact ⟨(t - (a - η)) / ℓ, ⟨div_nonneg (by linarith [ht.1]) hℓ.le,
        (div_le_one hℓ).2 (by linarith [ht.2])⟩, by simp [div_mul_cancel₀ _ hℓ.ne']⟩
    simp only [ξ, ← hxt, hfG, Complex.ofReal_re]
    exact ⟨hx, trivial⟩
  have hξc : ContinuousOn ξ (Icc (a - η) (b + η)) :=
    Complex.continuous_re.comp_continuousOn (G.symm.continuousOn.comp he.continuousOn fun t ht => by
      rw [← (hξ t ht).2]
      exact G.map_source (hGs ▸ mem_univ _))
  have hξi : InjOn ξ (Icc (a - η) (b + η)) := fun s hs t ht h =>
    eq_of_periodic hep hei (by rw [← (hξ s hs).2, ← (hξ t ht).2, h]) (by linarith [hs.2, ht.1])
      (by linarith [hs.1, ht.2])
  have hξ0 : ξ (a - η) = 0 := by
    simp [ξ, show e (a - η) = f 0 by simpa using hf0.symm, hfG]
  have hξ1 : ξ (b + η) = 1 := by
    simp [ξ, show e (b + η) = f 1 by rw [hf1]; simp [ℓ]; ring_nf, hfG]
  have hξm : StrictMonoOn ξ (Icc (a - η) (b + η)) := by
    rcases hξc.strictMonoOn_of_injOn_Icc' (by linarith) hξi with h | h
    · exact h
    · have := h (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
        (show a - η < b + η by linarith)
      rw [hξ0, hξ1] at this
      linarith
  have haI : a ∈ Icc (a - η) (b + η) := ⟨by linarith, by linarith⟩
  have hbI : b ∈ Icc (a - η) (b + η) := ⟨by linarith, by linarith⟩
  set u₀ := ξ a
  set u₁ := ξ b
  have hu₀ : 0 < u₀ := hξ0 ▸ hξm (left_mem_Icc.2 (by linarith)) haI (by linarith)
  have hu01 : u₀ < u₁ := hξm haI hbI hab
  have hu₁ : u₁ < 1 := hξ1 ▸ hξm hbI (right_mem_Icc.2 (by linarith)) (by linarith)
  set p := u₀ / 2
  set q := (u₁ + 1) / 2
  have hpdef : p = u₀ / 2 := rfl
  have hqdef : q = (u₁ + 1) / 2 := rfl
  -- near the segment `E` is the axis
  set K₁ := e '' Icc (b + η) (a - η + 1)
  obtain ⟨δ₁, hδ₁, hE⟩ : ∃ δ₁ > 0, ∀ z : ℂ, z.re ∈ Icc p q → |z.im| < δ₁ →
      (f z ∈ E ↔ z.im = 0) := by
    have hcl : IsClosed (f ⁻¹' K₁) :=
      (isCompact_Icc.image he).isClosed.preimage hf.continuous
    have hdisj : Disjoint (Complex.ofReal '' Icc p q) (f ⁻¹' K₁) := by
      rw [disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨t, ht, htx⟩
      obtain ⟨s, hs, hsx⟩ : f (x : ℂ) ∈ (fun r => e (a - η + r * ℓ)) '' Icc 0 1 := hseg ▸
        mem_image_of_mem f (mem_image_of_mem _ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      have hsℓ : a - η + s * ℓ ∈ Icc (a - η) (b + η) :=
        ⟨by linarith [mul_nonneg hs.1 hℓ.le], by linarith [mul_le_of_le_one_left hℓ.le hs.2]⟩
      have hxs : ξ (a - η + s * ℓ) = x := by simp [ξ, hsx, hfG]
      obtain ⟨m, hm⟩ := exists_int_of_periodic hep hei (hsx.trans htx.symm)
      have h0 : 0 ≤ (m : ℝ) ∧ (m : ℝ) ≤ 1 :=
        ⟨by linarith [hsℓ.2, ht.1], by linarith [hsℓ.1, ht.2]⟩
      have h0' : 0 ≤ m ∧ m ≤ 1 := ⟨by exact_mod_cast h0.1, by exact_mod_cast h0.2⟩
      rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
      · push_cast at hm
        rw [show a - η + s * ℓ = b + η by linarith [hsℓ.2, ht.1], hξ1] at hxs
        linarith [hx.2]
      · push_cast at hm
        rw [show a - η + s * ℓ = a - η by linarith [hsℓ.1, ht.2], hξ0] at hxs
        linarith [hx.1]
    obtain ⟨δ, hδ, hd⟩ := hdisj.exists_thickenings
      (isCompact_Icc.image Complex.continuous_ofReal) hcl
    refine ⟨δ, hδ, fun z hz hzi => ⟨fun hzE => ?_, fun h0 => ?_⟩⟩
    · obtain ⟨s, hs⟩ := heE.ge hzE
      obtain ⟨y, hy, hys⟩ := hep.exists_mem_Ico one_pos s (a - η)
      rw [hys] at hs
      rcases le_or_gt y (b + η) with h | h
      · have := (hξ y ⟨hy.1, h⟩).2
        rw [hs] at this
        rw [← hf.injective this, Complex.ofReal_im]
      · refine absurd (mem_thickening_iff.2 ⟨(z.re : ℂ), mem_image_of_mem _ hz, ?_⟩)
          (fun h' => disjoint_left.1 hd h'
            (self_subset_thickening hδ _ ⟨y, ⟨h.le, hy.2.le⟩, hs⟩))
        rwa [Complex.dist_eq, show z - (z.re : ℂ) = (z.im : ℂ) * Complex.I by
          apply Complex.ext <;> simp, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs]
    · obtain ⟨_, ⟨x, hx, rfl⟩, hxz⟩ : ∃ y ∈ Complex.ofReal '' Icc 0 1, y = z :=
        ⟨z, ⟨z.re, ⟨by linarith [hz.1], by linarith [hz.2]⟩, Complex.ext (by simp) (by simp [h0])⟩,
          rfl⟩
      obtain ⟨t, -, ht⟩ := hseg.le (mem_image_of_mem f (mem_image_of_mem _ hx))
      exact heE ▸ ⟨_, hxz ▸ ht⟩
  have hsub : Icc a b ⊆ Icc (a - η) (b + η) := Icc_subset_Icc (by linarith) (by linarith)
  refine ⟨f, ξ, p, q, δ₁, hf, hξc.mono hsub, by linarith, hu01, by linarith,
    fun t ht => (hξ t (hsub ht)).2, hδ₁, hE, fun x hx hxD => ?_⟩
  obtain ⟨s, hs, hsx⟩ : f (x : ℂ) ∈ (fun r => e (a - η + r * ℓ)) '' Icc 0 1 := hseg ▸
    mem_image_of_mem f (mem_image_of_mem _ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  rcases honly (a - η + s * ℓ)
      ⟨by linarith [mul_nonneg hs.1 hℓ.le], by linarith [mul_le_of_le_one_left hℓ.le hs.2]⟩
      (by rwa [show e (a - η + s * ℓ) = f (x : ℂ) from hsx]) with h | h
  · exact Or.inl (hsx.symm.trans (congrArg e h))
  · exact Or.inr (hsx.symm.trans (congrArg e h))

/-- Near a segment of the axis that meets the circle `D` only at `θ u` and `θ w`, the circle is
within the windows about these two times. -/
private theorem exists_windows_delta {D : Set L} {θ : ℝ → L} (hθ : Continuous θ)
    (hθp : Periodic θ 1) (hθi : InjOn θ (Ico 0 1)) (hθD : range θ = D) {f : ℂ → L}
    (hf : Continuous f) {u w p q κ : ℝ} (hκ : 0 < κ) (hκuw : 4 * κ ≤ w - u)
    (hκwu : 4 * κ ≤ u + 1 - w)
    (honly : ∀ x ∈ Icc p q, f (x : ℂ) ∈ D → f (x : ℂ) = θ u ∨ f (x : ℂ) = θ w) :
    ∃ δ > 0, ∀ z : ℂ, z.re ∈ Icc p q → |z.im| < δ → f z ∈ D →
      ∃ d ∈ Icc (-κ) κ, f z = θ (u + d) ∨ f z = θ (w + d) := by
  set K₂ := θ '' (Icc (u + κ) (w - κ) ∪ Icc (w + κ) (u + 1 - κ))
  have hcl : IsClosed (f ⁻¹' K₂) :=
    ((isCompact_Icc.union isCompact_Icc).image hθ).isClosed.preimage hf
  have hdisj : Disjoint (Complex.ofReal '' Icc p q) (f ⁻¹' K₂) := by
    rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨t, ht, htx⟩
    rcases honly x hx (htx ▸ hθD ▸ mem_range_self t) with h | h <;> rw [h] at htx
    · obtain ⟨m, rfl⟩ := exists_int_of_periodic hθp hθi htx.symm
      have h0 : 0 < (m : ℝ) ∧ (m : ℝ) < 1 := by
        rcases ht with ht | ht <;> constructor <;> linarith [ht.1, ht.2]
      have : 0 < m ∧ m < 1 := ⟨by exact_mod_cast h0.1, by exact_mod_cast h0.2⟩
      omega
    · obtain ⟨m, rfl⟩ := exists_int_of_periodic hθp hθi htx.symm
      have h0 : -1 < (m : ℝ) ∧ (m : ℝ) < 1 ∧ (m : ℝ) ≠ 0 := by
        rcases ht with ht | ht <;> refine ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2],
          fun h => ?_⟩ <;> rw [h] at ht <;> linarith [ht.1, ht.2]
      have : -1 < m ∧ m < 1 ∧ m ≠ 0 :=
        ⟨by exact_mod_cast h0.1, by exact_mod_cast h0.2.1, by exact_mod_cast h0.2.2⟩
      omega
  obtain ⟨δ, hδ, hd⟩ := hdisj.exists_thickenings
    (isCompact_Icc.image Complex.continuous_ofReal) hcl
  refine ⟨δ, hδ, fun z hz hzi hzD => ?_⟩
  obtain ⟨s, hs⟩ := hθD.ge hzD
  obtain ⟨y, hy, hys⟩ := hθp.exists_mem_Ico one_pos s (u - κ)
  rw [hys] at hs
  by_cases h : y ∈ Icc (u + κ) (w - κ) ∪ Icc (w + κ) (u + 1 - κ)
  · refine absurd (mem_thickening_iff.2 ⟨(z.re : ℂ), mem_image_of_mem _ hz, ?_⟩)
      (fun h' => disjoint_left.1 hd h' (self_subset_thickening hδ _ ⟨y, h, hs⟩))
    rwa [Complex.dist_eq, show z - (z.re : ℂ) = (z.im : ℂ) * Complex.I by
      apply Complex.ext <;> simp, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
  · simp only [mem_union, mem_Icc, not_or, not_and_or, not_le] at h
    rcases h.1 with h1 | h1
    · exact ⟨y - u, ⟨by linarith [hy.1], by linarith⟩, Or.inl (by rw [add_sub_cancel, hs])⟩
    rcases h.2 with h2 | h2
    · exact ⟨y - w, ⟨by linarith, by linarith⟩, Or.inr (by rw [add_sub_cancel, hs])⟩
    · linarith [hy.2]

omit [T2Space L] in
/-- The outermost point at a given height on a curve that leaves the axis. -/
private theorem exists_outermost {F : ℝ → ℂ} {g : ℂ → ℝ} (hg : Continuous g) {κ s h d₁ : ℝ}
    (hF : ContinuousOn F (Icc (-κ) κ)) (hκ : 0 < κ) (h0 : (F 0).im = 0) (hh : 0 ≤ h)
    (hd₁ : d₁ ∈ Icc (-κ) κ) (hle : h ≤ s * (F d₁).im) :
    ∃ d ∈ Icc (-κ) κ, s * (F d).im = h ∧
      ∀ d' ∈ Icc (-κ) κ, s * (F d').im = h → g (F d') ≤ g (F d) := by
  have hc : ContinuousOn (fun d => s * (F d).im) (Icc (-κ) κ) :=
    continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hF)
  obtain ⟨d₀, hd₀, hd₀'⟩ := isPreconnected_Icc.intermediate_value
    (show (0 : ℝ) ∈ Icc (-κ) κ from ⟨by linarith, hκ.le⟩) hd₁ hc
    (show h ∈ Icc (s * (F 0).im) (s * (F d₁).im) from ⟨by rw [h0]; simpa using hh, hle⟩)
  obtain ⟨d, hd, hmax⟩ := (isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
    inter_subset_left).exists_isMaxOn ⟨d₀, hd₀, hd₀'⟩
      ((hg.comp_continuousOn hF).mono inter_subset_left)
  exact ⟨d, hd.1, hd.2, fun d' hd' h' => hmax (show d' ∈ _ ∩ _ from ⟨hd', h'⟩)⟩

/-- **The height over the arc**: a parallel of the arc on the side into which `D` leaves the
first end meets `E` nowhere and `D` only at its ends. -/
private theorem exists_height {E D : Set L} {θ : ℝ → L} (hθ : Continuous θ)
    (hθp : Periodic θ 1) (hθi : InjOn θ (Ico 0 1)) (hθD : range θ = D) {f : ℂ → L}
    (hf : IsOpenEmbedding f) {u w u₀ u₁ p q δ₁ : ℝ} (huw : u < w) (hwu : w < u + 1)
    (hfu₀ : f (u₀ : ℂ) = θ u) (hfu₁ : f (u₁ : ℂ) = θ w) (hpu : p < u₀) (hu01 : u₀ < u₁)
    (huq : u₁ < q) (hδ₁ : 0 < δ₁)
    (hE : ∀ z : ℂ, z.re ∈ Icc p q → |z.im| < δ₁ → (f z ∈ E ↔ z.im = 0))
    (honly : ∀ x ∈ Icc p q, f (x : ℂ) ∈ D → f (x : ℂ) = θ u ∨ f (x : ℂ) = θ w)
    (hcross : ∀ v, v = u ∨ v = w → ∃ c : OpenPartialHomeomorph L ℂ, θ v ∈ c.source ∧ c (θ v) = 0 ∧
      c '' (E ∩ c.source) = {z | z.im = 0} ∩ c.target ∧
      c '' (D ∩ c.source) = {z | z.re = 0} ∩ c.target) :
    ∃ (dl dr xl xr : ℝ) (h : ℂ) (A B : ℝ → ℂ), 0 < dl ∧ u + dl < w + dr ∧ w + dr < u + 1 ∧
      xl < xr ∧ h.re = 0 ∧ ContinuousOn A (Icc 0 1) ∧ ContinuousOn B (Icc 0 1) ∧
      (∀ c ∈ Icc (0 : ℝ) 1, f (A c) = θ (u + c * dl) ∧ f (B c) = θ (w + c * dr)) ∧
      A 0 = u₀ ∧ B 0 = u₁ ∧ A 1 = xl + h ∧ B 1 = xr + h ∧
      (∀ d ∈ Ioc 0 dr, θ (w + d) ∉ E) ∧
      ∀ x ∈ Icc xl xr, f (x + h) ∉ E ∧ (f (x + h) ∈ D → x = xl ∨ x = xr) := by
  set G := hf.toOpenPartialHomeomorph f
  have hGs : G.source = univ := rfl
  have hfG : ∀ z, G.symm (f z) = z := fun z => G.left_inv (hGs ▸ mem_univ z)
  have hDmem : ∀ t, θ t ∈ D := fun t => hθD ▸ mem_range_self t
  have hEloc : ∀ x : ℝ, x ∈ Ioo p q → ∀ᶠ z in 𝓝 (x : ℂ), G z ∈ E ↔ z.im = 0 := fun x hx => by
    filter_upwards [(Complex.continuous_re.tendsto' _ x (Complex.ofReal_re x)).eventually
        (Icc_mem_nhds hx.1 hx.2),
      ((continuous_abs.comp Complex.continuous_im).tendsto' _ (0 : ℝ)
        (by simp : (abs ∘ Complex.im) (x : ℂ) = 0)).eventually (gt_mem_nhds hδ₁)] with z h1 h2
    exact hE z h1 h2
  obtain ⟨σu, κu, hσu, hκu, hupos, huneg⟩ := exists_opposite_sides hθ hθp hθi hDmem G hGs hfu₀
    (hEloc u₀ ⟨hpu, hu01.trans huq⟩) (hcross u (Or.inl rfl))
  obtain ⟨σw, κw, hσw, hκw, hwpos, hwneg⟩ := exists_opposite_sides hθ hθp hθi hDmem G hGs hfu₁
    (hEloc u₁ ⟨hpu.trans hu01, huq⟩) (hcross w (Or.inr rfl))
  -- windows of `D` about the two ends
  obtain ⟨ρ, hρ, hρp, hρq, hρu⟩ : ∃ ρ > 0, ρ < u₀ - p ∧ ρ < q - u₁ ∧ 2 * ρ < u₁ - u₀ := by
    have h1 := min_le_left (u₀ - p) (min (q - u₁) (u₁ - u₀))
    have h2 := min_le_right (u₀ - p) (min (q - u₁) (u₁ - u₀))
    have h3 := min_le_left (q - u₁) (u₁ - u₀)
    have h4 := min_le_right (q - u₁) (u₁ - u₀)
    have h0 : 0 < min (u₀ - p) (min (q - u₁) (u₁ - u₀)) :=
      lt_min (by linarith) (lt_min (by linarith) (by linarith))
    exact ⟨min (u₀ - p) (min (q - u₁) (u₁ - u₀)) / 4, by linarith, by linarith, by linarith,
      by linarith⟩
  set F : ℝ → ℂ := fun t => G.symm (θ t)
  have hFu : F u = (u₀ : ℂ) := by simp [F, ← hfu₀, hfG]
  have hFw : F w = (u₁ : ℂ) := by simp [F, ← hfu₁, hfG]
  have hwin : ∀ᶠ d : ℝ in 𝓝 0, (θ (u + d) ∈ G.target ∧ |(F (u + d)).re - u₀| < ρ) ∧
      θ (w + d) ∈ G.target ∧ |(F (w + d)).re - u₁| < ρ := by
    have : ∀ (v : ℝ) (x : ℝ), f (x : ℂ) = θ v → ∀ᶠ d : ℝ in 𝓝 0,
        θ (v + d) ∈ G.target ∧ |(F (v + d)).re - x| < ρ := by
      intro v x hv
      have hvt : θ v ∈ G.target := hv ▸ G.map_source (hGs ▸ mem_univ _)
      have hl : Tendsto (fun d => θ (v + d)) (𝓝 0) (𝓝 (θ v)) :=
        (hθ.comp (continuous_const.add continuous_id)).tendsto' 0 _ (by simp)
      have hre : Tendsto (fun d => |(F (v + d)).re - x|) (𝓝 0) (𝓝 0) := by
        have hx : G.symm (θ v) = (x : ℂ) := by rw [← hv, hfG]
        have := ((Complex.continuous_re.tendsto _).comp
          ((G.continuousAt_symm hvt).tendsto.comp hl)).sub_const x
        simpa [hx, F] using this.abs
      exact (hl.eventually (G.open_target.mem_nhds hvt)).and (hre.eventually (gt_mem_nhds hρ))
    exact (this u u₀ hfu₀).and (this w u₁ hfu₁)
  have hlow : ∀ᶠ d : ℝ in 𝓝 0, |(F (w + d)).im| < δ₁ := by
    have hwt : θ w ∈ G.target := hfu₁ ▸ G.map_source (hGs ▸ mem_univ _)
    have hl : Tendsto (fun d => θ (w + d)) (𝓝 0) (𝓝 (θ w)) :=
      (hθ.comp (continuous_const.add continuous_id)).tendsto' 0 _ (by simp)
    have him := (((Complex.continuous_im.tendsto _).comp
      ((G.continuousAt_symm hwt).tendsto.comp hl)).abs)
    rw [show G.symm (θ w) = (u₁ : ℂ) from hFw, Complex.ofReal_im, abs_zero] at him
    exact him.eventually (gt_mem_nhds hδ₁)
  obtain ⟨κ₁, hκ₁, hκ₁'⟩ := Metric.eventually_nhds_iff.1 (hwin.and hlow)
  set κ := min (min κu κw) (min (κ₁ / 2) (min ((w - u) / 4) ((u + 1 - w) / 4)))
  have hκ : 0 < κ :=
    lt_min (lt_min hκu hκw) (lt_min (half_pos hκ₁) (lt_min (by linarith) (by linarith)))
  have hκa : κ ≤ κu ∧ κ ≤ κw ∧ κ ≤ κ₁ / 2 ∧ 4 * κ ≤ w - u ∧ 4 * κ ≤ u + 1 - w := by
    have h1 := min_le_left (min κu κw) (min (κ₁ / 2) (min ((w - u) / 4) ((u + 1 - w) / 4)))
    have h2 := min_le_right (min κu κw) (min (κ₁ / 2) (min ((w - u) / 4) ((u + 1 - w) / 4)))
    have h3 := min_le_left (κ₁ / 2) (min ((w - u) / 4) ((u + 1 - w) / 4))
    have h4 := min_le_right (κ₁ / 2) (min ((w - u) / 4) ((u + 1 - w) / 4))
    have h5 := min_le_left ((w - u) / 4) ((u + 1 - w) / 4)
    have h6 := min_le_right ((w - u) / 4) ((u + 1 - w) / 4)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith [min_le_left κu κw, min_le_right κu κw]
  obtain ⟨hκu', hκw', hκ1, hκuw, hκwu⟩ := hκa
  have hnear : ∀ d ∈ Icc (-κ) κ, dist d 0 < κ₁ := fun d hd => by
    rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hd.1, hd.2]
  have hFd : ∀ d ∈ Icc (-κ) κ, (θ (u + d) ∈ G.target ∧ |(F (u + d)).re - u₀| < ρ) ∧
      θ (w + d) ∈ G.target ∧ |(F (w + d)).re - u₁| < ρ := fun d hd => (hκ₁' (hnear d hd)).1
  -- the rest of `D` is away from the segment
  obtain ⟨δ₂, hδ₂, hD⟩ := exists_windows_delta hθ hθp hθi hθD hf.continuous hκ hκuw hκwu honly
  -- the height
  set s := σu
  have hsu : ∀ d ∈ Ioc (0 : ℝ) κ, 0 < s * (F (u + d)).im := fun d hd =>
    hupos _ ⟨by linarith [hd.1], by linarith [hd.2]⟩
  obtain ⟨ε, hε1, hε⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ d ∈ Icc (-κ) κ,
      (0 < ε * d → 0 < s * (F (w + d)).im) ∧ (ε * d < 0 → s * (F (w + d)).im < 0) := by
    have hw' : ∀ d ∈ Icc (-κ) κ,
        (0 < d → 0 < σw * (F (w + d)).im) ∧ (d < 0 → σw * (F (w + d)).im < 0) := fun d hd =>
      ⟨fun h => hwpos _ ⟨by linarith, by linarith [hd.2]⟩,
        fun h => hwneg _ ⟨by linarith [hd.1], by linarith⟩⟩
    rcases eq_or_ne σw s with rfl | hne
    · exact ⟨1, Or.inl rfl, fun d hd => ⟨fun h => (hw' d hd).1 (by linarith),
        fun h => (hw' d hd).2 (by linarith)⟩⟩
    · have hσ : σw = -s := by
        rcases hσu with h1 | h1 <;> rcases hσw with h2 | h2 <;>
          simp only [s, h1, h2] at hne ⊢ <;> first | exact absurd rfl hne | norm_num
      refine ⟨-1, Or.inr rfl, fun d hd => ⟨fun h => ?_, fun h => ?_⟩⟩
      · have := (hw' d hd).2 (by linarith)
        rw [hσ] at this
        linarith
      · have := (hw' d hd).1 (by linarith)
        rw [hσ] at this
        linarith
  have hεκ : ε * κ ∈ Icc (-κ) κ := by
    rcases hε1 with rfl | rfl <;> simp [hκ.le]
  set h₀ := min (min δ₁ δ₂ / 2) (min (s * (F (u + κ)).im) (s * (F (w + ε * κ)).im) / 2)
  have hh₀ : 0 < h₀ := lt_min (half_pos (lt_min hδ₁ hδ₂)) (half_pos (lt_min
    (hsu κ ⟨hκ, le_rfl⟩) ((hε _ hεκ).1 (by rcases hε1 with rfl | rfl <;> simp [hκ]))))
  have hhδ : h₀ < δ₁ ∧ h₀ < δ₂ := by
    have := min_le_left (min δ₁ δ₂ / 2) (min (s * (F (u + κ)).im) (s * (F (w + ε * κ)).im) / 2)
    constructor <;> linarith [min_le_left δ₁ δ₂, min_le_right δ₁ δ₂]
  have hhu : h₀ ≤ s * (F (u + κ)).im ∧ h₀ ≤ s * (F (w + ε * κ)).im := by
    have := min_le_right (min δ₁ δ₂ / 2) (min (s * (F (u + κ)).im) (s * (F (w + ε * κ)).im) / 2)
    constructor <;> linarith [min_le_left (s * (F (u + κ)).im) (s * (F (w + ε * κ)).im),
      min_le_right (s * (F (u + κ)).im) (s * (F (w + ε * κ)).im)]
  have hFc : ∀ v, v = u ∨ v = w → ContinuousOn (fun d => F (v + d)) (Icc (-κ) κ) := by
    intro v hv
    refine G.symm.continuousOn.comp (hθ.comp (continuous_const.add continuous_id)).continuousOn
      fun d hd => ?_
    rcases hv with rfl | rfl
    exacts [(hFd d hd).1.1, (hFd d hd).2.1]
  -- the hits of the height, the innermost on each side
  obtain ⟨dl, hdl, hdl', hlmax⟩ := exists_outermost Complex.continuous_re (hFc u (Or.inl rfl)) hκ
    (by simp [hFu]) hh₀.le (show κ ∈ Icc (-κ) κ from ⟨by linarith, le_rfl⟩) hhu.1
  obtain ⟨dr, hdr, hdr', hrmin⟩ := exists_outermost Complex.continuous_re.neg
    (hFc w (Or.inr rfl)) hκ (by simp [hFw]) hh₀.le hεκ hhu.2
  have hdl0 : 0 < dl := by
    by_contra hcon
    rcases (not_lt.1 hcon).eq_or_lt with h | h
    · simp [h, hFu] at hdl'
      linarith
    · have := huneg (u + dl) ⟨by linarith [hdl.1], by linarith⟩
      linarith
  set τl := u + dl
  set τr := w + dr
  have hτ : τl < τr ∧ τr < u + 1 - κ := ⟨by linarith [hdl.2, hdr.1], by linarith [hdr.2]⟩
  set xl := (F τl).re
  set xr := (F τr).re
  have hxl := abs_lt.1 (hFd dl hdl).1.2
  have hxr := abs_lt.1 (hFd dr hdr).2.2
  have hxlr : xl < xr := by linarith
  have hxpq : p < xl ∧ xr < q := ⟨by linarith, by linarith⟩
  have hs1 : s * s = 1 := by rcases hσu with h | h <;> simp [s, h]
  set P : ℝ → ℂ := fun x => (x : ℂ) + ((s * h₀ : ℝ) : ℂ) * Complex.I
  have hFl : F τl = P xl := Complex.ext (by simp [P, xl]) (by
    simp [P]
    linear_combination s * hdl' - (F τl).im * hs1)
  have hFr : F τr = P xr := Complex.ext (by simp [P, xr]) (by
    simp [P]
    linear_combination s * hdr' - (F τr).im * hs1)
  have hθF : ∀ v, θ v ∈ G.target → f (F v) = θ v := fun v hv => G.right_inv hv
  have hsc : ∀ {d}, d ∈ Icc (-κ) κ → ∀ c ∈ Icc (0 : ℝ) 1, c * d ∈ Icc (-κ) κ :=
    fun {d} hd c hc => abs_le.1 <| by
      rw [abs_mul, abs_of_nonneg hc.1]
      exact (mul_le_of_le_one_left (abs_nonneg d) hc.2).trans (abs_le.2 hd)
  refine ⟨dl, dr, xl, xr, ((s * h₀ : ℝ) : ℂ) * Complex.I, fun c => F (u + c * dl),
    fun c => F (w + c * dr), hdl0, hτ.1, by linarith [hτ.2], hxlr, by simp,
    (hFc u (Or.inl rfl)).comp (by fun_prop) fun c hc => hsc hdl c hc,
    (hFc w (Or.inr rfl)).comp (by fun_prop) fun c hc => hsc hdr c hc,
    fun c hc => ⟨hθF _ (hFd _ (hsc hdl c hc)).1.1, hθF _ (hFd _ (hsc hdr c hc)).2.1⟩,
    by simp [hFu], by simp [hFw], by simpa only [one_mul] using hFl,
    by simpa only [one_mul] using hFr, fun d hd hdE => ?_, fun x hx => ?_⟩
  · -- just past the second end there is no crossing
    have hd' : d ∈ Icc (-κ) κ := ⟨by linarith [hd.1], hd.2.trans hdr.2⟩
    obtain ⟨ht, hr⟩ := (hFd d hd').2
    obtain ⟨h1, h2⟩ := abs_lt.1 hr
    have h0 := (hE (F (w + d)) ⟨by linarith, by linarith⟩ (hκ₁' (hnear d hd')).2).1
      (by rwa [hθF _ ht])
    have := hwpos (w + d) ⟨by linarith [hd.1], by linarith [hd.2, hdr.2]⟩
    rw [show (G.symm (θ (w + d))).im = 0 from h0, mul_zero] at this
    exact lt_irrefl _ this
  have hre : (P x).re = x := by simp [P]
  have him : |(P x).im| = h₀ := by
    have : |s| = 1 := by rcases hσu with h | h <;> simp [s, h]
    simp [P, abs_mul, this, abs_of_pos hh₀]
  have hpq : (P x).re ∈ Icc p q := by rw [hre]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  show f (P x) ∉ E ∧ (f (P x) ∈ D → x = xl ∨ x = xr)
  refine ⟨fun hxE => ?_, fun hxD => ?_⟩
  · rw [hE _ hpq (him ▸ hhδ.1)] at hxE
    rw [hxE, abs_zero] at him
    linarith
  · obtain ⟨d, hd, hd' | hd'⟩ := hD _ hpq (him ▸ hhδ.2) hxD
    · have hF : F (u + d) = P x := by simp only [F, ← hd', hfG]
      have := hlmax d hd (by rw [hF]; simp [P]; linear_combination h₀ * hs1)
      rw [hF, hre] at this
      exact Or.inl (le_antisymm this hx.1)
    · have hF : F (w + d) = P x := by simp only [F, ← hd', hfG]
      have := hrmin d hd (by rw [hF]; simp [P]; linear_combination h₀ * hs1)
      simp only [Pi.neg_apply, neg_le_neg_iff, hF, hre] at this
      exact Or.inr (le_antisymm hx.2 this)

omit [T2Space L] in
/-- **The homotopy**: sliding both ends along `D` carries the parallel to the arc. -/
private theorem loopHomotopic_push {f : ℂ → L} (hf : Continuous f) {θ : ℝ → L} (hθ : Continuous θ)
    {A B g : ℝ → ℂ} {u w dl dr : ℝ} (hA : ContinuousOn A (Icc 0 1))
    (hB : ContinuousOn B (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) (hgA : g 0 = A 0)
    (hgB : g 1 = B 0)
    (hAB : ∀ c ∈ Icc (0 : ℝ) 1, f (A c) = θ (u + c * dl) ∧ f (B c) = θ (w + c * dr)) :
    let γ := fun t => if Int.fract t ≤ 1 / 2
      then f (((1 - 2 * Int.fract t : ℝ) : ℂ) * A 1 + ((2 * Int.fract t : ℝ) : ℂ) * B 1)
      else θ (w + dr + (2 * Int.fract t - 1) * (u + dl - (w + dr)))
    Continuous γ ∧ Surface.LoopHomotopic γ (fun t => if Int.fract t ≤ 1 / 2
      then f (g (2 * Int.fract t)) else θ (w + (2 * Int.fract t - 1) * (u - w))) := by
  intro γ
  let cl : ℝ → ℝ := fun x => max 0 (min 1 x)
  have hclc : Continuous cl := by fun_prop
  have hcl : ∀ x, cl x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hcle : ∀ x ∈ Icc (0 : ℝ) 1, cl x = x := fun x hx => by simp [cl, hx.1, hx.2]
  let Z : ℝ × ℝ → ℂ := fun x =>
    ((1 - cl (2 * x.2) : ℝ) : ℂ) * A (cl (1 - x.1)) + (cl (2 * x.2) : ℂ) * B (cl (1 - x.1)) +
      (cl x.1 : ℂ) * (g (cl (2 * x.2)) -
        (((1 - cl (2 * x.2) : ℝ) : ℂ) * A 0 + (cl (2 * x.2) : ℂ) * B 0))
  let M : ℝ × ℝ → ℝ := fun x => w + cl (1 - x.1) * dr +
    cl (2 * x.2 - 1) * (u + cl (1 - x.1) * dl - (w + cl (1 - x.1) * dr))
  let Q : ℝ × ℝ → ℝ → L := fun x r =>
    if r ≤ 1 / 2 then f (Z (x.1, r)) else θ (M (x.1, r))
  have hZc : Continuous Z := by
    have h1 : Continuous fun x : ℝ × ℝ => A (cl (1 - x.1)) :=
      hA.comp_continuous (by fun_prop) fun x => hcl _
    have h2 : Continuous fun x : ℝ × ℝ => B (cl (1 - x.1)) :=
      hB.comp_continuous (by fun_prop) fun x => hcl _
    have h3 : Continuous fun x : ℝ × ℝ => g (cl (2 * x.2)) :=
      hg.comp_continuous (by fun_prop) fun x => hcl _
    have h4 : Continuous fun x : ℝ × ℝ => ((1 - cl (2 * x.2) : ℝ) : ℂ) := by fun_prop
    have h5 : Continuous fun x : ℝ × ℝ => (cl (2 * x.2) : ℂ) := by fun_prop
    have h6 : Continuous fun x : ℝ × ℝ => (cl x.1 : ℂ) := by fun_prop
    exact ((h4.mul h1).add (h5.mul h2)).add
      (h6.mul (h3.sub ((h4.mul continuous_const).add (h5.mul continuous_const))))
  have hMc : Continuous M := by fun_prop
  have hcl0 : cl 0 = 0 := hcle 0 (by simp)
  have hcl1 : cl 1 = 1 := hcle 1 (by simp)
  have hseam : ∀ x : ℝ, f (Z (x, 1 / 2)) = θ (M (x, 1 / 2)) := by
    intro x
    simp only [Z, M]
    norm_num [hcl0, hcl1, hgB, (hAB _ (hcl (1 - x))).2]
  have hQc : Continuous fun x : (ℝ × ℝ) × ℝ => Q x.1 x.2 :=
    Continuous.if_le (hf.comp (hZc.comp (by fun_prop)))
      (hθ.comp (hMc.comp (by fun_prop))) continuous_snd continuous_const fun x hx => by
        simpa only [hx, one_div] using hseam x.1.1
  have hQ01 : ∀ x, Q x 0 = Q x 1 := fun x => by
    simp only [Q]
    rw [if_pos (by norm_num), if_neg (by norm_num)]
    norm_num [Z, M, hcl0, hcl1, hgA, (hAB _ (hcl (1 - x.1))).1]
  set H : ℝ × ℝ → L := fun x => Q x (Int.fract x.2)
  have hHc : Continuous H := hQc.continuousOn.comp_fract continuous_snd hQ01
  have h0 : ∀ t, H (0, t) = γ t := fun t => by
    have := Int.fract_nonneg t
    have := Int.fract_lt_one t
    simp only [H, Q, γ]
    split_ifs with h
    · simp [Z, hcl0, hcl1, hcle (2 * Int.fract t) ⟨by linarith, by linarith⟩]
    · simp [M, hcl1, hcle (2 * Int.fract t - 1) ⟨by linarith, by linarith⟩]
  refine ⟨(hHc.comp (by fun_prop : Continuous fun t : ℝ => ((0 : ℝ), t))).congr h0,
    H, hHc, h0, fun t => ?_, fun x t => by simp [H, Q, Int.fract_add_one]⟩
  have := Int.fract_nonneg t
  have := Int.fract_lt_one t
  simp only [H, Q]
  split_ifs with h
  · simp [Z, hcl0, hcl1, hcle (2 * Int.fract t) ⟨by linarith, by linarith⟩]
  · simp [M, hcl0, hcle (2 * Int.fract t - 1) ⟨by linarith, by linarith⟩]

/-- **The pushed circle.** An arc of `E` between two crossings with `D`, closed up along `D`, is
homotopic to a simple circle with fewer crossings with `E`, all on the arc of `D` past the first
end up to the second. -/
theorem exists_pushed_circle (hS : Port.HasPlaneCharts L) {E D : Set L} {e θ : ℝ → L}
    (he : Continuous e) (hep : Periodic e 1) (hei : InjOn e (Ico 0 1)) (heE : range e = E)
    (hθ : Continuous θ) (hθp : Periodic θ 1) (hθi : InjOn θ (Ico 0 1)) (hθD : range θ = D)
    (hfin : (E ∩ D).Finite)
    (hcross : ∀ x ∈ E ∩ D, ∃ c : OpenPartialHomeomorph L ℂ, x ∈ c.source ∧ c x = 0 ∧
      c '' (E ∩ c.source) = {z | z.im = 0} ∩ c.target ∧
      c '' (D ∩ c.source) = {z | z.re = 0} ∩ c.target)
    {a b u w : ℝ} (hab : a < b) (hab1 : b ≤ a + 1) (hoff : ∀ t ∈ Ioo a b, e t ∉ D)
    (huw : u < w) (hwu : w < u + 1) (hu : θ u = e a) (hw : θ w = e b) :
    ∃ γ : ℝ → L, Continuous γ ∧ Periodic γ 1 ∧ (∀ s t, γ s = γ t → ∃ m : ℤ, t = s + m) ∧
      (range γ ∩ E).encard < (E ∩ D).encard ∧ range γ ∩ E ⊆ θ '' Ioc u w ∧
      Surface.LoopHomotopic γ (fun t => if Int.fract t ≤ 1 / 2
        then e (a + 2 * Int.fract t * (b - a))
        else θ (w + (2 * Int.fract t - 1) * (u - w))) := by
  have hba : b - a < 1 := by
    by_contra hcon
    obtain rfl : b = a + 1 := by linarith
    rw [hep a, ← hu] at hw
    linarith [eq_of_periodic hθp hθi hw (by linarith) (by linarith)]
  have hDmem : ∀ t, θ t ∈ D := fun t => hθD ▸ mem_range_self t
  have hmem : ∀ t v, θ v = e t → e t ∈ E ∩ D := fun t v h =>
    ⟨heE ▸ mem_range_self t, h ▸ hDmem v⟩
  obtain ⟨f, ξ, p, q, δ, hf, hξc, hpa, hξab, hbq, hξ, hδ, hE, honly⟩ :=
    exists_straightened_arc hS he hep hei heE hfin hab hba hoff
  have hfa : f (ξ a : ℂ) = θ u := by rw [hξ a (left_mem_Icc.2 hab.le), hu]
  have hfb : f (ξ b : ℂ) = θ w := by rw [hξ b (right_mem_Icc.2 hab.le), hw]
  obtain ⟨dl, dr, xl, xr, h, A, B, hdl, hlr, hru, hxlr, hh, hA, hB, hAB, hA0, hB0, hA1, hB1,
      hpast, hmiss⟩ :=
    exists_height hθ hθp hθi hθD hf huw hwu hfa hfb hpa hξab hbq hδ hE (hu ▸ hw ▸ honly) <| by
      rintro v (rfl | rfl)
      · exact hcross _ (hu ▸ hmem a v hu)
      · exact hcross _ (hw ▸ hmem b v hw)
  have hconv : ∀ c ∈ Icc (0 : ℝ) 1, a + c * (b - a) ∈ Icc a b := fun c hc =>
    ⟨le_add_of_nonneg_right (mul_nonneg hc.1 (sub_nonneg.2 hab.le)),
      by linarith [mul_le_of_le_one_left (sub_nonneg.2 hab.le) hc.2]⟩
  have hpush := loopHomotopic_push hf.continuous hθ (g := fun c => (ξ (a + c * (b - a)) : ℂ))
    (u := u) (w := w) (dl := dl) (dr := dr) hA hB
    (Complex.continuous_ofReal.comp_continuousOn (hξc.comp (by fun_prop) hconv))
    (by simp [hA0]) (by simp [hB0]) hAB
  obtain ⟨hγc, hγh⟩ := hpush
  set γ : ℝ → L := fun t => if Int.fract t ≤ 1 / 2
    then f (((1 - 2 * Int.fract t : ℝ) : ℂ) * A 1 + ((2 * Int.fract t : ℝ) : ℂ) * B 1)
    else θ (w + dr + (2 * Int.fract t - 1) * (u + dl - (w + dr))) with hγdef
  -- the two halves of the circle
  have hγcases : ∀ t : ℝ,
      (∃ x ∈ Icc xl xr, x = xl + 2 * Int.fract t * (xr - xl) ∧ γ t = f (x + h)) ∨
      ∃ m ∈ Ioo (u + dl) (w + dr),
        m = w + dr + (2 * Int.fract t - 1) * (u + dl - (w + dr)) ∧ γ t = θ m := by
    intro t
    have h0 := Int.fract_nonneg t
    have h1 := Int.fract_lt_one t
    rcases le_or_gt (Int.fract t) (1 / 2) with hle | hgt
    · have hm := mul_nonneg (show 0 ≤ 2 * Int.fract t by linarith) (sub_nonneg.2 hxlr.le)
      have hm' := mul_le_of_le_one_left (sub_nonneg.2 hxlr.le)
        (show 2 * Int.fract t ≤ 1 by linarith)
      refine Or.inl ⟨_, ⟨by linarith, by linarith⟩, rfl, ?_⟩
      rw [hγdef]
      simp only [if_pos hle, hA1, hB1]
      congr 1
      push_cast
      ring
    · have hm := mul_pos (show 0 < 2 * Int.fract t - 1 by linarith) (sub_pos.2 hlr)
      have hm' := mul_lt_of_lt_one_left (sub_pos.2 hlr) (show 2 * Int.fract t - 1 < 1 by linarith)
      exact Or.inr ⟨_, ⟨by linarith, by linarith⟩, rfl, by simp only [hγdef, if_neg hgt.not_ge]⟩
  refine ⟨γ, hγc, fun t => by simp only [hγdef, Int.fract_add_one], fun t₁ t₂ heq => ?_, ?_, ?_,
    ?_⟩
  · suffices hfr : Int.fract t₁ = Int.fract t₂ by
      obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 hfr.symm
      exact ⟨z, by linarith⟩
    have hmix : ∀ x ∈ Icc xl xr, ∀ m ∈ Ioo (u + dl) (w + dr), f (x + h) ≠ θ m := by
      intro x hx m hm e'
      rcases (hmiss x hx).2 (e' ▸ hDmem m) with rfl | rfl
      · have hv := (hAB 1 (right_mem_Icc.2 zero_le_one)).1
        rw [hA1, e', one_mul] at hv
        exact hm.1.ne' (eq_of_periodic hθp hθi hv (by linarith [hm.2]) (by linarith [hm.1]))
      · have hv := (hAB 1 (right_mem_Icc.2 zero_le_one)).2
        rw [hB1, e', one_mul] at hv
        exact hm.2.ne (eq_of_periodic hθp hθi hv (by linarith [hm.2]) (by linarith [hm.1]))
    rcases hγcases t₁ with ⟨x, hx, hx', h1⟩ | ⟨m, hm, hm', h1⟩ <;>
      rcases hγcases t₂ with ⟨y, hy, hy', h2⟩ | ⟨n, hn, hn', h2⟩ <;> rw [h1, h2] at heq
    · have hxy : x = y := by simpa using congrArg Complex.re (hf.injective heq)
      have : Int.fract t₁ * (xr - xl) = Int.fract t₂ * (xr - xl) := by linarith
      exact mul_right_cancel₀ (sub_ne_zero.2 hxlr.ne') this
    · exact absurd heq (hmix x hx n hn)
    · exact absurd heq.symm (hmix y hy m hm)
    · have hmn : m = n := eq_of_periodic hθp hθi heq (by linarith [hm.2, hn.1])
        (by linarith [hn.2, hm.1])
      have : Int.fract t₁ * (u + dl - (w + dr)) = Int.fract t₂ * (u + dl - (w + dr)) := by
        linarith
      exact mul_right_cancel₀ (sub_ne_zero.2 hlr.ne) this
  · have hsub : range γ ∩ E ⊆ E ∩ D := by
      rintro _ ⟨⟨t, rfl⟩, hyE⟩
      rcases hγcases t with ⟨x, hx, -, h1⟩ | ⟨m, -, -, h1⟩ <;> rw [h1] at hyE ⊢
      · exact absurd hyE (hmiss x hx).1
      · exact ⟨hyE, hDmem m⟩
    refine (hfin.subset hsub).encard_lt_encard ⟨hsub, fun hsup => ?_⟩
    obtain ⟨⟨t, ht⟩, hea⟩ := hsup (hmem a u hu)
    rcases hγcases t with ⟨x, hx, -, h1⟩ | ⟨m, hm, -, h1⟩ <;> rw [h1] at ht
    · exact (hmiss x hx).1 (ht ▸ hea)
    · have := eq_of_periodic hθp hθi (hu.trans ht.symm) (by linarith [hm.1, hm.2])
        (by linarith [hm.1, hm.2])
      linarith [hm.1]
  · rintro _ ⟨⟨t, rfl⟩, hyE⟩
    rcases hγcases t with ⟨x, hx, -, h1⟩ | ⟨m, hm, -, h1⟩ <;> rw [h1] at hyE ⊢
    · exact absurd hyE (hmiss x hx).1
    refine ⟨m, ⟨by linarith [hm.1], not_lt.1 fun hwm => ?_⟩, rfl⟩
    exact hpast (m - w) ⟨sub_pos.2 hwm, by linarith [hm.2]⟩ (by rwa [add_sub_cancel])
  · convert hγh using 1
    funext t
    split_ifs with hle
    · rw [hξ _ (hconv _ ⟨by linarith [Int.fract_nonneg t], by linarith⟩)]
    · rfl

end Manifold3.SeifertIsotopy
