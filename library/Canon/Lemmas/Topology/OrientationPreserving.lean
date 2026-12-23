/-
First properties of orientation-preserving continuous maps.
-/
import Canon.Topology.OrientationPreserving
import Canon.Lemmas.Topology.NonvanishingHomotopy

/-!
# First properties of `IsOrientationPreservingAt`

* `isOrientationPreservingAt_of_homotopy`, `isOrientationPreservingAt_of_segment`: criteria with
  an explicit deformation.
* `IsOrientationPreservingAt.exists_homotopic_of_le`: the deformation of the definition exists on
  all smaller punctured balls.
* `IsOrientationPreservingAt.eventually_ne`: the value at the point is not taken nearby.
* `IsOrientationPreservingAt.congr`: the notion depends only on the germ of the map at the point.
* `isOrientationPreservingAt_id`, `isOrientationPreservingAt_add_right`: the identity and the
  translations preserve orientation at every point.
* `IsOrientationPreservingAt.comp`: composites preserve orientation.
* `IsOrientationPreservingAt.of_leftInverse`: a local inverse of an orientation-preserving map
  preserves orientation.
* `isOrientationPreservingAt_iff_zero`: the notion is invariant under translations.
* `IsOrientationPreservingAt.exists_sphere_homotopy`: the deformation read on small spheres.
* `isOrientationPreservingAt_real_iff`: on the real line, the maps that preserve orientation at
  a point are those that increase through it.
* `isOrientationPreservingAt_conj_iff`: the notion is invariant under conjugation by a linear
  homeomorphism onto another normed space; in particular it does not depend on the norm.
-/

open Metric Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E]

/-- A map between punctured balls, as a bundled continuous map of the subtypes. -/
def puncturedBallMap {x x' : E} {ε ε' : ℝ} (f : E → E)
    (hcont : ContinuousOn f (ball x ε \ {x}))
    (hmaps : MapsTo f (ball x ε \ {x}) (ball x' ε' \ {x'})) :
    C({y : E // y ∈ ball x ε \ {x}}, {y : E // y ∈ ball x' ε' \ {x'}}) :=
  ⟨hmaps.restrict f _ _, hcont.mapsToRestrict hmaps⟩

theorem puncturedBallMap_apply {x x' : E} {ε ε' : ℝ} (f : E → E)
    (hcont : ContinuousOn f (ball x ε \ {x}))
    (hmaps : MapsTo f (ball x ε \ {x}) (ball x' ε' \ {x'})) (y : {y : E // y ∈ ball x ε \ {x}}) :
    (puncturedBallMap f hcont hmaps y : E) = f y :=
  rfl

/-- The deformation of the definition restricts to every smaller punctured ball. -/
theorem IsOrientationPreservingAt.exists_homotopic_of_le {g : E → E} {x : E} {ε : ℝ}
    {φ ψ : C({y : E // y ∈ ball x ε \ {x}}, {z : E // z ≠ 0})}
    (hφ : ∀ y, (φ y : E) = g y - g x) (hψ : ∀ y, (ψ y : E) = y - x) (h : φ.Homotopic ψ)
    {ε' : ℝ} (hε' : ε' ≤ ε) :
    ∃ φ' ψ' : C({y : E // y ∈ ball x ε' \ {x}}, {z : E // z ≠ 0}),
      (∀ y, (φ' y : E) = g y - g x) ∧ (∀ y, (ψ' y : E) = y - x) ∧ φ'.Homotopic ψ' := by
  have hmaps : MapsTo (id : E → E) (ball x ε' \ {x}) (ball x ε \ {x}) :=
    fun y hy => ⟨ball_subset_ball hε' hy.1, hy.2⟩
  let ι := puncturedBallMap (id : E → E) continuousOn_id hmaps
  exact ⟨φ.comp ι, ψ.comp ι, fun y => hφ (ι y), fun y => hψ (ι y),
    h.comp (ContinuousMap.Homotopic.refl ι)⟩

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A map that is continuous at `x` preserves orientation at `x` as soon as `y ↦ g y - g x` can be
joined to `y ↦ y - x` by a family `H t`, `0 ≤ t ≤ 1`, of maps without zeros on a punctured ball
around `x`, jointly continuous in `t` and the point. -/
theorem isOrientationPreservingAt_of_homotopy {g : E → E} {x : E} (hg : ContinuousAt g x)
    {ε : ℝ} (hε : 0 < ε) (H : ℝ → E → E)
    (hH : ContinuousOn (fun p : ℝ × E => H p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ (ball x ε \ {x})))
    (h0 : ∀ y ∈ ball x ε \ {x}, H 0 y = g y - g x)
    (h1 : ∀ y ∈ ball x ε \ {x}, H 1 y = y - x)
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ ball x ε \ {x}, H t y ≠ 0) :
    IsOrientationPreservingAt g x :=
  ⟨hg, ε, hε, NonvanishingHomotopy.exists_homotopic H hH h0 h1 hne⟩

/-- A map that is continuous on a ball around `x` preserves orientation at `x` as soon as, on the
punctured ball, no segment from `g y - g x` to `y - x` passes through the origin. -/
theorem isOrientationPreservingAt_of_segment {g : E → E} {x : E} {ε : ℝ} (hε : 0 < ε)
    (hg : ContinuousOn g (ball x ε))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ ball x ε \ {x}, (1 - t) • (g y - g x) + t • (y - x) ≠ 0) :
    IsOrientationPreservingAt g x := by
  refine ⟨hg.continuousAt (ball_mem_nhds x hε), ε, hε,
    NonvanishingHomotopy.exists_homotopic_of_segment ?_ ?_ hne⟩
  · exact (hg.mono sdiff_subset).sub continuousOn_const
  · exact continuousOn_id.sub continuousOn_const

/-- A map that preserves orientation at `x` takes the value `g x` only at `x`, near `x`. -/
theorem IsOrientationPreservingAt.eventually_ne {g : E → E} {x : E}
    (h : IsOrientationPreservingAt g x) : ∀ᶠ y in 𝓝[≠] x, g y ≠ g x := by
  obtain ⟨-, ε, hε, φ, ψ, hφ, -, -⟩ := h
  have : ball x ε \ {x} ∈ 𝓝[≠] x := sdiff_mem_nhdsWithin_compl (ball_mem_nhds x hε) _
  filter_upwards [this] with y hy
  have h1 := (φ ⟨y, hy⟩).2
  rw [hφ ⟨y, hy⟩] at h1
  exact fun h' => h1 (sub_eq_zero.2 h')

/-- A map that preserves orientation at `x` is continuous on a neighbourhood of `x`. -/
theorem IsOrientationPreservingAt.eventually_continuousAt {g : E → E} {x : E}
    (h : IsOrientationPreservingAt g x) : ∀ᶠ y in 𝓝 x, ContinuousAt g y := by
  obtain ⟨hg, ε, hε, φ, ψ, hφ, -, -⟩ := h
  filter_upwards [ball_mem_nhds x hε] with y hy
  by_cases hyx : y = x
  · exact hyx ▸ hg
  · have hopen : IsOpen (ball x ε \ {x}) := isOpen_ball.sdiff isClosed_singleton
    have h1 : ContinuousOn (fun z => g z - g x) (ball x ε \ {x}) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtype_val.comp φ.continuous).congr fun z => hφ z
    have h2 : ContinuousAt (fun z => g z - g x) y := h1.continuousAt (hopen.mem_nhds ⟨hy, hyx⟩)
    exact (h2.add (continuousAt_const (y := g x))).congr
      (Filter.Eventually.of_forall fun z => by simp)

/-- Two maps that agree near `x` preserve orientation at `x` together. -/
theorem IsOrientationPreservingAt.congr {g g' : E → E} {x : E}
    (h : IsOrientationPreservingAt g x) (hgg' : g =ᶠ[𝓝 x] g') :
    IsOrientationPreservingAt g' x := by
  obtain ⟨hg, ε, hε, φ, ψ, hφ, hψ, hhom⟩ := h
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hgg'
  obtain ⟨φ', ψ', hφ', hψ', hhom'⟩ :=
    IsOrientationPreservingAt.exists_homotopic_of_le hφ hψ hhom (min_le_left ε δ)
  refine ⟨hg.congr hgg', min ε δ, lt_min hε hδ, φ', ψ', fun y => ?_, hψ', hhom'⟩
  rw [hφ' y, hgg'.eq_of_nhds]
  congr 1
  exact hball (lt_of_lt_of_le (mem_ball.1 y.2.1) (min_le_right _ _))

/-- The identity map preserves orientation at every point. -/
theorem isOrientationPreservingAt_id (x : E) : IsOrientationPreservingAt (id : E → E) x := by
  refine isOrientationPreservingAt_of_homotopy continuousAt_id one_pos (fun _ y => y - x)
    (by fun_prop) (fun y _ => rfl) (fun y _ => rfl) (fun t _ y hy => ?_)
  exact sub_ne_zero.2 hy.2

/-- The composite of two maps that preserve orientation, at `x` and at the image of `x`,
preserves orientation at `x`. -/
theorem IsOrientationPreservingAt.comp {g k : E → E} {x : E}
    (hk : IsOrientationPreservingAt k (g x)) (hg : IsOrientationPreservingAt g x) :
    IsOrientationPreservingAt (k ∘ g) x := by
  have hgcont := hg.eventually_continuousAt
  have hgne := hg.eventually_ne
  obtain ⟨hg0, ε₁, hε₁, φ₁, ψ₁, hφ₁, hψ₁, hhom₁⟩ := hg
  obtain ⟨hk0, ε₂, hε₂, φ₂, ψ₂, hφ₂, hψ₂, hhom₂⟩ := hk
  -- a radius on which `g` is continuous, avoids `g x` and maps into the ball of the second map
  obtain ⟨δ₁, hδ₁, hδ₁ball⟩ := Metric.eventually_nhds_iff.1 hgcont
  obtain ⟨δ₂, hδ₂, hδ₂ball⟩ := Metric.eventually_nhds_iff.1 (hg0 (ball_mem_nhds (g x) hε₂))
  obtain ⟨δ₃, hδ₃, hδ₃ball⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 hgne)
  set ε := min (min ε₁ δ₁) (min δ₂ δ₃) with hεdef
  have hε : 0 < ε := lt_min (lt_min hε₁ hδ₁) (lt_min hδ₂ hδ₃)
  have hle₁ : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hgmaps : MapsTo g (ball x ε \ {x}) (ball (g x) ε₂ \ {g x}) := by
    intro y hy
    have hy' := mem_ball.1 hy.1
    refine ⟨hδ₂ball (lt_of_lt_of_le hy' ((min_le_right _ _).trans (min_le_left _ _))), ?_⟩
    exact hδ₃ball (lt_of_lt_of_le hy' ((min_le_right _ _).trans (min_le_right _ _))) hy.2
  have hgcontOn : ContinuousOn g (ball x ε \ {x}) := fun y hy =>
    (hδ₁ball (lt_of_lt_of_le (mem_ball.1 hy.1)
      ((min_le_left _ _).trans (min_le_right _ _)))).continuousWithinAt
  let γ := puncturedBallMap g hgcontOn hgmaps
  obtain ⟨φ₁', ψ₁', hφ₁', hψ₁', hhom₁'⟩ :=
    IsOrientationPreservingAt.exists_homotopic_of_le hφ₁ hψ₁ hhom₁ hle₁
  have hmid : ψ₂.comp γ = φ₁' := by
    ext y
    rw [ContinuousMap.comp_apply, hψ₂, hφ₁']
    rfl
  refine ⟨hk0.comp hg0, ε, hε, φ₂.comp γ, ψ₁', fun y => ?_, hψ₁', ?_⟩
  · rw [ContinuousMap.comp_apply, hφ₂]
    rfl
  · exact ((hhom₂.comp (ContinuousMap.Homotopic.refl γ)).trans (hmid ▸ .refl _)).trans hhom₁'

/-- A continuous local inverse of a map that preserves orientation at `x` preserves orientation
at the image of `x`. -/
theorem IsOrientationPreservingAt.of_leftInverse {g k : E → E} {x : E}
    (hg : IsOrientationPreservingAt g x) (hkx : k (g x) = x)
    (hkcont : ∀ᶠ z in 𝓝 (g x), ContinuousAt k z) (hgk : ∀ᶠ z in 𝓝 (g x), g (k z) = z) :
    IsOrientationPreservingAt k (g x) := by
  obtain ⟨hg0, ε₁, hε₁, φ₁, ψ₁, hφ₁, hψ₁, hhom₁⟩ := hg
  have hk0 : ContinuousAt k (g x) := hkcont.self_of_nhds
  have hkball : ∀ᶠ z in 𝓝 (g x), k z ∈ ball x ε₁ := by
    have := hk0 (ball_mem_nhds (k (g x)) hε₁)
    rwa [hkx] at this
  obtain ⟨ε, hε, hεball⟩ := Metric.eventually_nhds_iff.1 (hkcont.and (hgk.and hkball))
  have hkmaps : MapsTo k (ball (g x) ε \ {g x}) (ball x ε₁ \ {x}) := by
    intro z hz
    obtain ⟨-, hz2, hz3⟩ := hεball (mem_ball.1 hz.1)
    refine ⟨hz3, fun h' => hz.2 ?_⟩
    have : k z = x := h'
    rw [mem_singleton_iff, ← hz2, this]
  have hkcontOn : ContinuousOn k (ball (g x) ε \ {g x}) := fun z hz =>
    (hεball (mem_ball.1 hz.1)).1.continuousWithinAt
  let κ := puncturedBallMap k hkcontOn hkmaps
  refine ⟨hk0, ε, hε, ψ₁.comp κ, φ₁.comp κ, fun z => ?_, fun z => ?_, ?_⟩
  · rw [ContinuousMap.comp_apply, hψ₁, hkx]
    rfl
  · rw [ContinuousMap.comp_apply, hφ₁]
    change g (k z) - g x = z - g x
    rw [(hεball (mem_ball.1 z.2.1)).2.1]
  · exact (hhom₁.symm).comp (ContinuousMap.Homotopic.refl κ)

/-- Translations preserve orientation at every point. -/
theorem isOrientationPreservingAt_add_right (c x : E) :
    IsOrientationPreservingAt (fun y : E => y + c) x := by
  refine isOrientationPreservingAt_of_homotopy (by fun_prop) one_pos (fun _ y => y - x)
    (by fun_prop) (fun y _ => by simp) (fun y _ => rfl) (fun t _ y hy => ?_)
  exact sub_ne_zero.2 hy.2

/-- Translations preserve orientation at every point. -/
theorem isOrientationPreservingAt_add_left (c x : E) :
    IsOrientationPreservingAt (fun y : E => c + y) x := by
  simpa only [add_comm] using isOrientationPreservingAt_add_right c x

/-- Orientation preservation at `x` can be read at the origin, after translating `x` and `g x` to
the origin. -/
theorem isOrientationPreservingAt_iff_zero {g : E → E} {x : E} :
    IsOrientationPreservingAt g x ↔ IsOrientationPreservingAt (fun v => g (x + v) - g x) 0 := by
  constructor
  · intro h
    have h1 : IsOrientationPreservingAt (fun v : E => x + v) 0 :=
      isOrientationPreservingAt_add_left x 0
    have h2 : IsOrientationPreservingAt g ((fun v : E => x + v) 0) := by simpa using h
    have h12 := IsOrientationPreservingAt.comp (g := fun v : E => x + v) (x := 0) h2 h1
    have h3 : IsOrientationPreservingAt (fun y : E => y + -g x)
        ((g ∘ fun v : E => x + v) 0) := isOrientationPreservingAt_add_right _ _
    have := IsOrientationPreservingAt.comp (g := g ∘ fun v : E => x + v) (x := 0) h3 h12
    refine this.congr (Filter.Eventually.of_forall fun v => ?_)
    simp [sub_eq_add_neg]
  · intro h
    have h1 : IsOrientationPreservingAt (fun y : E => y + -x) x :=
      isOrientationPreservingAt_add_right _ _
    have h2 : IsOrientationPreservingAt (fun v => g (x + v) - g x) ((fun y : E => y + -x) x) := by
      simpa using h
    have h12 := IsOrientationPreservingAt.comp (g := fun y : E => y + -x) (x := x) h2 h1
    have h3 : IsOrientationPreservingAt (fun z : E => z + g x)
        (((fun v => g (x + v) - g x) ∘ fun y : E => y + -x) x) :=
      isOrientationPreservingAt_add_right _ _
    have := IsOrientationPreservingAt.comp
      (g := (fun v => g (x + v) - g x) ∘ fun y : E => y + -x) (x := x) h3 h12
    refine this.congr (Filter.Eventually.of_forall fun y => ?_)
    simp

/-- If `g` preserves orientation at `x`, then on every small sphere around `x` the map
`y ↦ g y - g x` can be deformed to `y ↦ y - x` without zeros: read on the unit sphere, there is a
jointly continuous family `F t`, `0 ≤ t ≤ 1`, of maps of the unit sphere into `E` without zeros
from `u ↦ g (x + r • u) - g x` to `u ↦ r • u`. -/
theorem IsOrientationPreservingAt.exists_sphere_homotopy {g : E → E} {x : E}
    (h : IsOrientationPreservingAt g x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → r < ε →
      ∃ F : unitInterval × sphere (0 : E) 1 → E, Continuous F ∧ (∀ p, F p ≠ 0) ∧
        (∀ u, F (0, u) = g (x + r • (u : E)) - g x) ∧ ∀ u, F (1, u) = r • (u : E) := by
  obtain ⟨-, ε, hε, φ, ψ, hφ, hψ, hhom⟩ := h
  refine ⟨ε, hε, fun r hr hrε => ?_⟩
  obtain ⟨F, hF, hne, h0, h1⟩ := NonvanishingHomotopy.exists_sphere_homotopy hr hrε
    (f₀ := fun y => g y - g x) (f₁ := fun y => y - x) hφ hψ hhom
  exact ⟨F, hF, hne, h0, fun u => by rw [h1, add_sub_cancel_left]⟩

/-- On the real line, a map preserves orientation at `x` exactly when it is continuous near `x`
and `g y - g x` has the sign of `y - x` for `y ≠ x` near `x`: the map is increasing through
`x`. -/
theorem isOrientationPreservingAt_real_iff {g : ℝ → ℝ} {x : ℝ} :
    IsOrientationPreservingAt g x ↔ ∃ ε : ℝ, 0 < ε ∧ ContinuousOn g (ball x ε) ∧
      ∀ y ∈ ball x ε \ {x}, 0 < (g y - g x) * (y - x) := by
  constructor
  · intro h
    obtain ⟨δ, hδ, hδball⟩ := Metric.eventually_nhds_iff.1 h.eventually_continuousAt
    obtain ⟨-, ε, hε, φ, ψ, hφ, hψ, hhom⟩ := h
    obtain ⟨φ', ψ', hφ', hψ', hhom'⟩ :=
      IsOrientationPreservingAt.exists_homotopic_of_le hφ hψ hhom (min_le_left ε δ)
    refine ⟨min ε δ, lt_min hε hδ, fun y hy => ?_, fun y hy => ?_⟩
    · exact (hδball (lt_of_lt_of_le (mem_ball.1 hy) (min_le_right _ _))).continuousWithinAt
    · have := NonvanishingHomotopy.mul_pos_of_homotopic hhom' ⟨y, hy⟩
      rwa [hφ', hψ'] at this
  · rintro ⟨ε, hε, hg, hpos⟩
    refine isOrientationPreservingAt_of_segment hε hg fun t ht y hy => ?_
    have h1 := hpos y hy
    simp only [smul_eq_mul]
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rcases eq_or_lt_of_le ht.1 with h0 | h0
      · rw [← h0]
        simpa using ha.ne'
      · have : 0 < (1 - t) * (g y - g x) + t * (y - x) :=
          add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2) ha.le) (mul_pos h0 hb)
        exact this.ne'
    · rcases eq_or_lt_of_le ht.1 with h0 | h0
      · rw [← h0]
        simpa using ha.ne
      · have : (1 - t) * (g y - g x) + t * (y - x) < 0 :=
          add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ht.2) ha.le)
            (mul_neg_of_pos_of_neg h0 hb)
        exact this.ne

/-- Preserving orientation at a point is invariant under conjugation by a linear homeomorphism
onto another normed space. In particular the notion does not depend on the norm. -/
theorem IsOrientationPreservingAt.conj {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] (L : E ≃L[ℝ] E') {g : E → E} {x : E}
    (h : IsOrientationPreservingAt g x) : IsOrientationPreservingAt (L ∘ g ∘ L.symm) (L x) := by
  obtain ⟨hc, ε, hε, φ, ψ, hφ, hψ, hom⟩ := h
  have hsymm : L.symm (L x) = x := L.symm_apply_apply x
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 (L.symm.continuous.continuousAt (x := L x))
    ε hε
  have hmem : ∀ y' : {y' : E' // y' ∈ ball (L x) δ \ {L x}},
      L.symm (y' : E') ∈ ball x ε \ {x} := by
    intro y'
    refine ⟨?_, ?_⟩
    · have := hball (mem_ball.1 y'.2.1)
      rwa [hsymm] at this
    · intro hy
      apply y'.2.2
      rw [mem_singleton_iff] at hy ⊢
      exact L.symm_apply_eq.1 hy
  let ι : C({y' : E' // y' ∈ ball (L x) δ \ {L x}}, {y : E // y ∈ ball x ε \ {x}}) :=
    ⟨fun y' => ⟨L.symm (y' : E'), hmem y'⟩,
      (L.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let Λ : C({z : E // z ≠ 0}, {z' : E' // z' ≠ 0}) :=
    ⟨fun z => ⟨L (z : E), (L.map_ne_zero_iff).2 z.2⟩,
      (L.continuous.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨?_, δ, hδ, Λ.comp (φ.comp ι), Λ.comp (ψ.comp ι), fun y' => ?_, fun y' => ?_,
    (ContinuousMap.Homotopic.refl Λ).comp (hom.comp (ContinuousMap.Homotopic.refl ι))⟩
  · refine L.continuous.continuousAt.comp (ContinuousAt.comp ?_ L.symm.continuous.continuousAt)
    rwa [hsymm]
  · change L ((φ (ι y') : E)) = L (g (L.symm (y' : E'))) - L (g (L.symm (L x)))
    rw [hφ, hsymm, map_sub]
    rfl
  · change L ((ψ (ι y') : E)) = (y' : E') - L x
    rw [hψ, map_sub]
    change L (L.symm (y' : E')) - L x = _
    rw [L.apply_symm_apply]

/-- Preserving orientation at a point is invariant under conjugation by a linear homeomorphism
onto another normed space. -/
theorem isOrientationPreservingAt_conj_iff {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] (L : E ≃L[ℝ] E') {g : E → E} {x : E} :
    IsOrientationPreservingAt (L ∘ g ∘ L.symm) (L x) ↔ IsOrientationPreservingAt g x := by
  refine ⟨fun h => ?_, fun h => h.conj L⟩
  have h1 := h.conj L.symm
  have e : (L.symm ∘ (L ∘ g ∘ L.symm) ∘ L.symm.symm) = g := by
    funext y
    simp
  rwa [e, L.symm_apply_apply] at h1
