/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.AmbientFinite
import Canon.Lemmas.Skein.Wall.WallBox
import Canon.Lemmas.Skein.Wall.WallChart
import Canon.Lemmas.Skein.Wall.WallHeights
import Canon.Lemmas.Skein.Wall.WallParams
import Canon.Lemmas.Skein.Wall.WallTrace

/-!
# Straightened boxes at all wall points of finitely many tangles

Finitely many parametrisations of boundary tangles whose cores cross the wall transversally, and
which run along each other at their wall points, are straightened at the wall together: one
interior diffeotopy of the thickened surface, which fixes a given closed set off the wall and
keeps the set of the points over the wall, has an end for which every band of every member has a
straightened box (`Skein.KRel.IsWallBox`) at each of its wall parameters.

The wall points of the members form a finite set.  At each of them one member and one parameter
are chosen and straightened (`Skein.KRel.IsWallChart.exists_straightening`) inside a small
neighbourhood of the point; these neighbourhoods being pairwise disjoint, the diffeotopies
compose.  The box of the chosen member is carried to the other members, and to the other
parameters of the point, along the lengthwise pieces.

## Main results

* `Skein.KRel.IsWallBox.mono_height`, `Skein.KRel.IsWallBox.congr_map`,
  `Skein.KRel.IsWallBox.exists_subset`, `Skein.KRel.IsWallBox.of_isLengthwisePieceAt`: a
  straightened box may be made lower, is a straightened box for every map which agrees with the
  given one on its image, may be made so small that the band maps it into a given neighbourhood
  of the core point, and is carried along lengthwise pieces.
* `Skein.KRel.IsWallChart.exists_isWallBox`: the straightening of a wall crossing of a band, as
  a straightened box whose image lies in a given neighbourhood of the crossing point.
* `Skein.KRel.exists_isWallBox_of_runsAlong`: one diffeotopy straightens all members at all
  wall points.
-/

open scoped Manifold ContDiff Topology
open Set Function

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- Transversality of a curve to a subset of the surface at a time depends only on the curve
near that time. -/
theorem IsTransverseAtB.congr_of_eventuallyEq {W : Set S} {γ γ' : ℝ → S} {t : ℝ}
    (h : IsTransverseAtB I W γ t) (hγ : γ' =ᶠ[𝓝 t] γ) : IsTransverseAtB I W γ' t := by
  obtain ⟨U, hU, φ, hφ, hWU, d, hd, hderiv⟩ := h
  refine ⟨U, hγ.self_of_nhds ▸ hU, φ, hφ, hWU, d, hd, hderiv.congr_of_eventuallyEq ?_⟩
  filter_upwards [hγ] with s hs
  exact congrArg φ hs

/-- A curve which crosses a subset of the surface transversally still does after an affine
change of the time which is not constant. -/
theorem IsTransverseAtB.comp_affine {W : Set S} {γ : ℝ → S} {t₀ w t : ℝ}
    (h : IsTransverseAtB I W γ (t₀ + w * t)) (hw : w ≠ 0) :
    IsTransverseAtB I W (fun s => γ (t₀ + w * s)) t := by
  obtain ⟨U, hU, φ, hφ, hWU, d, hd, hderiv⟩ := h
  refine ⟨U, hU, φ, hφ, hWU, d * w, mul_ne_zero hd hw, ?_⟩
  have hα : HasDerivAt (fun s : ℝ => t₀ + w * s) w t := by
    simpa using ((hasDerivAt_id t).const_mul w).const_add t₀
  exact hderiv.comp t hα

namespace KRel

/-! ### Straightened boxes -/

section Box

variable {W : Set S} {Θ Θ' : S × ℝ → S × ℝ} {b b₀ : ℝ × ℝ → S × ℝ} {s s₀ : ℝ} {τ : ℝ → ℝ}
  {δ t₀ : ℝ}

/-- A straightened box may be made lower. -/
theorem IsWallBox.mono_height (h : IsWallBox I W Θ b s τ δ t₀) {t₁ : ℝ} (ht₁ : 0 < t₁)
    (hle : t₁ ≤ t₀) : IsWallBox I W Θ b s τ δ t₁ := by
  have hsub : Icc (-t₁) t₁ ⊆ Icc (-t₀) t₀ := Icc_subset_Icc (neg_le_neg hle) hle
  exact ⟨h.pos_width, ht₁, hle.trans h.height_le_one, h.contDiff, h.apply_zero,
    fun t ht => h.mem_Ioo t (hsub ht), fun s₁ hs₁ t ht => h.mem_wall_iff s₁ hs₁ t (hsub ht),
    h.apply_core, fun t ht => h.fst_trace t (hsub ht), fun t ht => h.transverse t (hsub ht),
    h.strictMonoOn.mono hsub⟩

/-- A box straightened by a map is straightened by every map which agrees with it on the image
of the box. -/
theorem IsWallBox.congr_map (h : IsWallBox I W Θ b s τ δ t₀)
    (hΘ : ∀ s₁ ∈ Icc (s - δ) (s + δ), ∀ t ∈ Icc (-t₀) t₀, Θ' (b (s₁, t)) = Θ (b (s₁, t))) :
    IsWallBox I W Θ' b s τ δ t₀ := by
  have hs : s ∈ Icc (s - δ) (s + δ) := ⟨by linarith [h.pos_width], by linarith [h.pos_width]⟩
  have h0 : (0 : ℝ) ∈ Icc (-t₀) t₀ := ⟨by linarith [h.pos_height], h.pos_height.le⟩
  have hτ : ∀ t ∈ Icc (-t₀) t₀, Θ' (b (τ t, t)) = Θ (b (τ t, t)) := fun t ht =>
    hΘ _ (Ioo_subset_Icc_self (h.mem_Ioo t ht)) t ht
  refine ⟨h.pos_width, h.pos_height, h.height_le_one, h.contDiff, h.apply_zero, h.mem_Ioo,
    h.mem_wall_iff, ?_, fun t ht => ?_, fun t ht => ?_, ?_⟩
  · rw [hΘ s hs 0 h0]
    exact h.apply_core
  · rw [hτ t ht]
    exact h.fst_trace t ht
  · refine (h.transverse t ht).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds (h.mem_Ioo t ht)] with s₁ hs₁
    rw [hΘ s₁ (Ioo_subset_Icc_self hs₁) t ht]
  · exact h.strictMonoOn.congr fun t ht => by rw [hτ t ht]

/-- A straightened box may be made so small that the band maps it into a given neighbourhood of
the core point. -/
theorem IsWallBox.exists_subset (h : IsWallBox I W Θ b s τ δ t₀)
    (hb : ContinuousAt b (s, 0)) {N : Set (S × ℝ)} (hN : N ∈ 𝓝 (b (s, 0))) :
    ∃ δ' t', δ' ≤ δ ∧ t' ≤ t₀ ∧ IsWallBox I W Θ b s τ δ' t' ∧
      ∀ s₁ ∈ Icc (s - δ') (s + δ'), ∀ t ∈ Icc (-t') t', b (s₁, t) ∈ N := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hb.preimage_mem_nhds hN)
  obtain ⟨t₁, ht₁, ht₁le, h₁⟩ := h.shrink (δ' := min δ (ε / 2)) (lt_min h.pos_width (by positivity))
    (min_le_left _ _)
  refine ⟨min δ (ε / 2), min t₁ (ε / 2), min_le_left _ _, (min_le_left _ _).trans ht₁le,
    h₁.mono_height (lt_min ht₁ (by positivity)) (min_le_left _ _), fun s₁ hs₁ t ht => ?_⟩
  refine hball ?_
  rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
  have h1 : min δ (ε / 2) ≤ ε / 2 := min_le_right _ _
  have h2 : min t₁ (ε / 2) ≤ ε / 2 := min_le_right _ _
  refine max_lt ?_ ?_
  · exact lt_of_le_of_lt (abs_le.2 ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩)
      (by linarith : ε / 2 < ε)
  · exact lt_of_le_of_lt (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (by linarith : ε / 2 < ε)

/-- **A straightened box is carried along a lengthwise piece.**  If the band `b` is, near the
parameter `s`, a lengthwise piece of the band `b₀` near `s₀`, and `b₀` has a straightened box at
`s₀`, then `b` has a straightened box at `s`, for the same map. -/
theorem IsWallBox.of_isLengthwisePieceAt (h : IsWallBox I W Θ b₀ s₀ τ δ t₀)
    (hpiece : IsLengthwisePieceAt b b₀ s s₀) :
    ∃ (τ' : ℝ → ℝ) (δ' t' : ℝ), IsWallBox I W Θ b s τ' δ' t' := by
  obtain ⟨w, hw, hev⟩ := hpiece
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hw' : 0 < |w| := abs_pos.2 hw
  -- the half-width of the new box
  set δ' : ℝ := min (ε / 2) (δ / |w|) with hδ'
  have hδ'pos : 0 < δ' := lt_min (by positivity) (div_pos h.pos_width hw')
  have hδ'ε : δ' < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ'δ : |w| * δ' ≤ δ := by
    have h1 : δ' ≤ δ / |w| := min_le_right _ _
    calc |w| * δ' ≤ |w| * (δ / |w|) := mul_le_mul_of_nonneg_left h1 hw'.le
      _ = δ := mul_div_cancel₀ δ hw'.ne'
  obtain ⟨t₁, ht₁, -, h₁⟩ := h.shrink (δ' := |w| * δ') (mul_pos hw' hδ'pos) hδ'δ
  have hIcc : Icc (-t₁) t₁ ⊆ Icc (-1 : ℝ) 1 :=
    Icc_subset_Icc (neg_le_neg h₁.height_le_one) h₁.height_le_one
  -- the band `b` in the new box is the band `b₀` in the old one
  have hb : ∀ s₁ : ℝ, |s₁ - s| < ε → ∀ t ∈ Icc (-t₁) t₁, b (s₁, t) = b₀ (s₀ + w * (s₁ - s), t) :=
    fun s₁ hs₁ t ht => (hball s₁ (by rwa [Metric.mem_ball, Real.dist_eq]) t (hIcc ht)).symm
  have hmem : ∀ s₁ ∈ Icc (s - δ') (s + δ'),
      |s₁ - s| < ε ∧ s₀ + w * (s₁ - s) ∈ Icc (s₀ - |w| * δ') (s₀ + |w| * δ') := by
    intro s₁ hs₁
    have h1 : |s₁ - s| ≤ δ' := abs_le.2 ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
    have h2 : |w * (s₁ - s)| ≤ |w| * δ' := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left h1 hw'.le
    have h3 := abs_le.1 h2
    exact ⟨lt_of_le_of_lt h1 hδ'ε, by linarith [h3.1], by linarith [h3.2]⟩
  -- the new trace
  set τ' : ℝ → ℝ := fun t => s + (τ t - s₀) / w with hτ'
  have hτ'w : ∀ t, s₀ + w * (τ' t - s) = τ t := fun t => by
    rw [hτ']
    field_simp
    ring
  have hτ'mem : ∀ t ∈ Icc (-t₁) t₁, τ' t ∈ Ioo (s - δ') (s + δ') := by
    intro t ht
    have h1 := h₁.mem_Ioo t ht
    have h2 : |τ t - s₀| < |w| * δ' := abs_lt.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
    have h3 : |(τ t - s₀) / w| < δ' := by
      rw [abs_div, div_lt_iff₀ hw', mul_comm]
      exact h2
    have h4 := abs_lt.1 h3
    exact ⟨by rw [hτ']; linarith [h4.1], by rw [hτ']; linarith [h4.2]⟩
  have hbτ : ∀ t ∈ Icc (-t₁) t₁, b (τ' t, t) = b₀ (τ t, t) := fun t ht => by
    rw [hb _ (hmem _ (Ioo_subset_Icc_self (hτ'mem t ht))).1 t ht, hτ'w]
  have hs : s ∈ Icc (s - δ') (s + δ') := ⟨by linarith, by linarith⟩
  have h0 : (0 : ℝ) ∈ Icc (-t₁) t₁ := ⟨by linarith, ht₁.le⟩
  have hbs : b (s, 0) = b₀ (s₀, 0) := by
    rw [hb s (hmem s hs).1 0 h0, sub_self, mul_zero, add_zero]
  refine ⟨τ', δ', t₁, hδ'pos, ht₁, h₁.height_le_one,
    contDiff_const.add ((h.contDiff.sub contDiff_const).div_const w), ?_, hτ'mem,
    fun s₁ hs₁ t ht => ?_, ?_, fun t ht => ?_, fun t ht => ?_, ?_⟩
  · change s + (τ 0 - s₀) / w = s
    rw [h.apply_zero, sub_self, zero_div, add_zero]
  · rw [hb s₁ (hmem s₁ hs₁).1 t ht, h₁.mem_wall_iff _ (hmem s₁ hs₁).2 t ht, ← hτ'w t]
    constructor
    · intro heq
      have h1 : w * (s₁ - s) = w * (τ' t - s) := by linarith
      linarith [mul_left_cancel₀ hw h1]
    · intro heq
      rw [heq]
  · rw [hbs]
    exact h.apply_core
  · rw [hbτ t ht, hbs]
    exact h₁.fst_trace t ht
  · have h1 := h₁.transverse t ht
    rw [← hτ'w t] at h1
    have h2 : IsTransverseAtB I W (fun s₁ => (Θ (b₀ (s₀ + w * (s₁ - s), t))).1) (τ' t) := by
      have h3 : IsTransverseAtB I W (fun σ => (Θ (b₀ (σ, t))).1)
          (s₀ - w * s + w * τ' t) := by
        have : s₀ - w * s + w * τ' t = s₀ + w * (τ' t - s) := by ring
        rw [this]
        exact h1
      have h4 := h3.comp_affine hw
      have h5 : (fun s₁ => (Θ (b₀ (s₀ - w * s + w * s₁, t))).1) =
          fun s₁ => (Θ (b₀ (s₀ + w * (s₁ - s), t))).1 := by
        funext s₁
        congr 4
        ring
      rwa [h5] at h4
    refine h2.congr_of_eventuallyEq ?_
    have hopen : IsOpen {s₁ : ℝ | |s₁ - s| < ε} :=
      isOpen_lt (by fun_prop) continuous_const
    filter_upwards [hopen.mem_nhds (hmem _ (Ioo_subset_Icc_self (hτ'mem t ht))).1] with s₁ hs₁
    rw [hb s₁ hs₁ t ht]
  · exact h₁.strictMonoOn.congr fun t ht => by rw [hbτ t ht]

end Box

/-! ### The straightening of one wall crossing -/

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S] {o : Manifold.Orientation I S} {W X : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}

omit [TopologicalSpace S] in
/-- The cores of a system of bands do not change when the transversal variable of the bands with
ends is clamped. -/
theorem core_clampArc {n m : ℕ} (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) :
    core c (clampArc a) = core c a := by
  funext k s
  rcases k with i | j
  · rfl
  · rw [core_inr, core_inr, clampArc_zero]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- A lengthwise piece of a band of a parametrisation of a boundary tangle near a parameter is a
lengthwise piece of it near every parameter which is the same point of the tangle. -/
theorem IsLengthwisePieceAt.of_sameParam {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (hp : IsTangleParam I X c a) {b : ℝ × ℝ → S × ℝ}
    {k k' : Fin n ⊕ Fin m} {s s' s₀ : ℝ} (h : IsLengthwisePieceAt b (Sum.elim c a k') s s')
    (hsame : SameParam k' k s' s₀) : IsLengthwisePieceAt b (Sum.elim c a k) s s₀ := by
  obtain ⟨rfl, rfl | ⟨hleft, z, rfl⟩⟩ := hsame
  · exact h
  · obtain ⟨i, rfl⟩ := Sum.isLeft_iff.1 hleft
    obtain ⟨w, hw, hev⟩ := h
    refine ⟨w, hw, ?_⟩
    filter_upwards [hev] with s₁ hs₁ t ht
    rw [← hs₁ t ht]
    change c i (s' + z + w * (s₁ - s), t) = c i (s' + w * (s₁ - s), t)
    have h1 := apply_add_int_of_periodic (hp.isTangleGerm_clampArc.closed.2.1 i) z
      (s' + w * (s₁ - s)) t
    rw [← h1]
    congr 2
    ring

/-- **The straightened box of a wall crossing of a band.**  Let the core of the component `k` of
a parametrisation of a boundary tangle cross the wall transversally at the interior parameter
`s₀`, over a wall chart, and let `N` be a neighbourhood of the crossing point.  Then there is an
interior diffeotopy of the thickened surface, supported in `N`, fixing the crossing point and
keeping the set of the points over the wall, whose end straightens a box of the band about
`(s₀, 0)` which the band maps into `N`. -/
theorem IsWallChart.exists_isWallBox [T2Space S] {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (hψ : IsWallChart o W e ψ) (hp : IsTangleParam I X c a)
    {k : Fin n ⊕ Fin m} {s₀ : ℝ} (hs₀ : s₀ ∈ interior (coreDom (n := n) (m := m) k))
    (hsrc : (core c a k s₀).1 ∈ e.source) (hwall : e (core c a k s₀).1 0 = 0)
    (htr : deriv (fun s => e (core c a k s).1 0) s₀ ≠ 0) {N : Set (S × ℝ)}
    (hN : N ∈ 𝓝 (core c a k s₀)) :
    ∃ (Θ : ℝ → S × ℝ → S × ℝ) (τ : ℝ → ℝ) (δ t₀ : ℝ),
      IsInteriorDiffeotopy (I.prod 𝓘(ℝ, ℝ)) Θ ∧ (∀ u y, y ∉ N → Θ u y = y) ∧
      (∀ u y, (Θ u y).1 ∈ W ↔ y.1 ∈ W) ∧ (∀ u, Θ u (core c a k s₀) = core c a k s₀) ∧
      IsWallBox I W (Θ 1) (Sum.elim c a k) s₀ τ δ t₀ ∧
      ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), ∀ t ∈ Icc (-t₀) t₀, Sum.elim c a k (s, t) ∈ N := by
  obtain ⟨Θ, τ, δ₀, t₀, hδ₀, ht₀, ht₀1, hΘ, hsupp, hΘW, hfix, hτ, hτ0, -, hτmem, htrace, hvert,
    hmono⟩ := hψ.exists_straightening hp hs₀ hsrc hwall htr hN
  have hcore : core c a k s₀ = Sum.elim c a k (s₀, 0) := by cases k <;> rfl
  have hbox : IsWallBox I W (Θ 1) (Sum.elim c a k) s₀ τ δ₀ t₀ :=
    ⟨hδ₀, ht₀, ht₀1, hτ, hτ0, hτmem, htrace, by rw [← hcore]; exact hfix 1,
      fun t ht => by rw [← hcore]; exact (hvert t ht).1, fun t ht => (hvert t ht).2, hmono⟩
  have hcont : ContinuousAt (Sum.elim c a k) (s₀, 0) :=
    (hp.contMDiffOn_elim k).continuousOn.continuousAt
      ((isOpen_interior.prod isOpen_Ioo).mem_nhds ⟨hs₀, by norm_num⟩)
  obtain ⟨δ, t₁, -, -, hbox', hsub⟩ := hbox.exists_subset hcont (hcore ▸ hN)
  exact ⟨Θ, τ, δ, t₁, hΘ, hsupp, hΘW, hfix, hbox', hsub⟩

/-! ### All members at all wall points -/

/-- **One diffeotopy straightens all members at all wall points.**  Let finitely many
parametrisations of boundary tangles have cores which cross the wall curve `W` transversally,
and run along each other at their wall points, and let `A` be a closed set of the thickened
surface with no point over the wall.  Then there is an interior diffeotopy which fixes the
points of `A`, keeps the set of the points over the wall, and whose end straightens a box of
every band of every member at each of its wall parameters; the boxes consist of interior
parameters and their core points are not in `A`. -/
theorem exists_isWallBox_of_runsAlong [T2Space S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) {W : Set S} (hW : IsWallCurve I W) {ι : Type*} [Finite ι]
    {n m : ι → ℕ} {c : ∀ k, Fin (n k) → ℝ × ℝ → S × ℝ} {a : ∀ k, Fin (m k) → ℝ × ℝ → S × ℝ}
    (hp : ∀ k, IsTangleParam I (I.boundary S) (c k) (a k))
    (htr : ∀ k, IsCoreTransverse o W (c k) (a k))
    (hrun : ∀ k l x, ∀ s ∈ coreDom (n := n k) (m := m k) x, (core (c k) (a k) x s).1 ∈ W →
      RunsAlongAt (c k) (a k) (c l) (a l) x s)
    {A : Set (S × ℝ)} (hA : IsClosed A) (hAW : Disjoint A (Prod.fst ⁻¹' W)) :
    ∃ Θ : ℝ → S × ℝ → S × ℝ, IsInteriorDiffeotopy (I.prod 𝓘(ℝ, ℝ)) Θ ∧
      (∀ u, ∀ y ∈ A, Θ u y = y) ∧ (∀ u y, (Θ u y).1 ∈ W ↔ y.1 ∈ W) ∧
      ∀ k x, ∀ s ∈ coreDom (n := n k) (m := m k) x, (core (c k) (a k) x s).1 ∈ W →
        ∃ (τ : ℝ → ℝ) (δ t₀ : ℝ), IsWallBox I W (Θ 1) (Sum.elim (c k) (a k) x) s τ δ t₀ ∧
          Icc (s - δ) (s + δ) ⊆ interior (coreDom (n := n k) (m := m k) x) ∧
          ∀ s₁ ∈ Icc (s - δ) (s + δ), core (c k) (a k) x s₁ ∉ A := by
  classical
  have hchart := hW.exists_isWallChart hE o
  -- the members are germs of tangles with the same cores
  have hg : ∀ k, IsTangleGerm I (I.boundary S) (c k) (clampArc (a k)) := fun k =>
    (hp k).isTangleGerm_clampArc
  have htr' : ∀ k, IsCoreTransverse o W (c k) (clampArc (a k)) := by
    intro k
    unfold IsCoreTransverse
    simp only [core_clampArc]
    exact htr k
  have hsum : ∀ k (x : Fin (n k) ⊕ Fin (m k)) (s : ℝ),
      core (c k) (a k) x s = Sum.elim (c k) (a k) x (s, 0) := fun k x s => by cases x <;> rfl
  -- a wall parameter is an interior parameter, near which the core stays off `A`
  have hint : ∀ k x, ∀ s ∈ coreDom (n := n k) (m := m k) x, (core (c k) (a k) x s).1 ∈ W →
      s ∈ interior (coreDom (n := n k) (m := m k) x) := by
    intro k x s hs hw
    obtain ⟨e, ψ, hψ, hsrc⟩ := hchart _ hw
    exact hψ.mem_interior_coreDom (hg k) hs (by rw [core_clampArc]; exact hsrc)
  -- the wall points of the members form a finite set
  set P : Set (S × ℝ) := {p | ∃ k x, ∃ s ∈ coreDom (n := n k) (m := m k) x,
    core (c k) (a k) x s = p ∧ p.1 ∈ W} with hP
  have hPfin : P.Finite := by
    have hfin : ∀ k, (wallParams W (c k) (clampArc (a k))).Finite := fun k =>
      (htr' k).finite_wallParams hW.isClosed hchart (hg k)
    refine (finite_iUnion fun k => (hfin k).image fun q => core (c k) (a k) q.1 q.2).subset ?_
    rintro p ⟨k, x, s, hs, rfl, hw⟩
    obtain ⟨q, hq⟩ := (hg k).exists_wallParams_sameParam (W := W) hs
      (by rw [core_clampArc]; exact hw)
    refine mem_iUnion.2 ⟨k, q.1, q.2, ?_⟩
    have h1 := hq.core_eq (hg k)
    rw [core_clampArc] at h1
    exact h1.symm
  have : Finite P := hPfin.to_subtype
  -- one member and one parameter through each wall point
  have hchoose : ∀ p : P, ∃ k x, ∃ s ∈ coreDom (n := n k) (m := m k) x,
      core (c k) (a k) x s = p.1 ∧ p.1.1 ∈ W := fun p => p.2
  choose K Xc Sc hSc hcoreP hPW using hchoose
  -- pairwise disjoint neighbourhoods of the wall points, off `A`
  obtain ⟨U, hU, hUdisj⟩ := hPfin.t2_separation
  set N : P → Set (S × ℝ) := fun p => U p.1 ∩ Aᶜ with hN
  have hNopen : ∀ p, IsOpen (N p) := fun p => (hU p.1).2.inter hA.isOpen_compl
  have hpA : ∀ p : P, p.1 ∉ A := fun p hpA => hAW.le_bot ⟨hpA, hPW p⟩
  have hNmem : ∀ p : P, N p ∈ 𝓝 (core (c (K p)) (a (K p)) (Xc p) (Sc p)) := fun p => by
    rw [hcoreP p]
    exact (hNopen p).mem_nhds ⟨(hU p.1).1, hpA p⟩
  have hNdisj : Pairwise (Disjoint on N) := fun p q hpq =>
    (hUdisj p.2 q.2 fun h => hpq (Subtype.ext h)).mono inter_subset_left inter_subset_left
  -- the straightening of the chosen member at each wall point
  have hstr : ∀ p : P, ∃ (Θ : ℝ → S × ℝ → S × ℝ) (τ : ℝ → ℝ) (δ t₀ : ℝ),
      IsInteriorDiffeotopy (I.prod 𝓘(ℝ, ℝ)) Θ ∧ (∀ u y, y ∉ N p → Θ u y = y) ∧
      (∀ u y, (Θ u y).1 ∈ W ↔ y.1 ∈ W) ∧
      IsWallBox I W (Θ 1) (Sum.elim (c (K p)) (a (K p)) (Xc p)) (Sc p) τ δ t₀ ∧
      ∀ s ∈ Icc (Sc p - δ) (Sc p + δ), ∀ t ∈ Icc (-t₀) t₀,
        Sum.elim (c (K p)) (a (K p)) (Xc p) (s, t) ∈ N p := by
    intro p
    have hw : (core (c (K p)) (a (K p)) (Xc p) (Sc p)).1 ∈ W := by
      rw [hcoreP p]
      exact hPW p
    obtain ⟨e, ψ, hψ, hsrc⟩ := hchart _ hw
    have h0 := (hψ.mem_wall_iff _ hsrc).1 hw
    obtain ⟨Θ, τ, δ, t₀, h1, h2, h3, -, h5, h6⟩ := hψ.exists_isWallBox (hp (K p))
      (hint _ _ _ (hSc p) hw) hsrc h0 (htr (K p) e ψ hψ (Xc p) (Sc p) (hSc p) hsrc h0) (hNmem p)
    exact ⟨Θ, τ, δ, t₀, h1, h2, h3, h5, h6⟩
  choose Θp τp δp tp hΘp hsupp hΘpW hbox himg using hstr
  -- the composite
  obtain ⟨Θ, hΘ, hΘid, hΘeq, hΘP, -⟩ :=
    exists_isInteriorDiffeotopy_of_pairwise_disjoint hΘp hsupp hNdisj
  refine ⟨Θ, hΘ, fun u y hy => hΘid u y fun p hyN => hyN.2 hy,
    hΘP (fun y => y.1 ∈ W) fun p u y => hΘpW p u y, fun k x s hs hw => ?_⟩
  -- the wall point and its chosen member
  set p : P := ⟨core (c k) (a k) x s, k, x, s, hs, rfl, hw⟩ with hp_def
  have hbox₀ : IsWallBox I W (Θ 1) (Sum.elim (c (K p)) (a (K p)) (Xc p)) (Sc p) (τp p) (δp p)
      (tp p) :=
    (hbox p).congr_map fun s₁ hs₁ t ht =>
      hΘeq p 1 ⟨zero_le_one, le_rfl⟩ _ (himg p s₁ hs₁ t ht)
  -- the given band is a lengthwise piece of the chosen one
  obtain ⟨x', s', hs', w, hw0, hev⟩ := hrun k (K p) x s hs hw
  have hcore' : core (c (K p)) (a (K p)) x' s' = core (c (K p)) (a (K p)) (Xc p) (Sc p) := by
    have h1 := hev.self_of_nhds 0 ⟨by norm_num, by norm_num⟩
    rw [sub_self, mul_zero, add_zero, ← hsum, ← hsum] at h1
    rw [h1, hcoreP p]
  have hsame : SameParam x' (Xc p) s' (Sc p) :=
    (hg (K p)).sameParam_of_core_eq (interior_subset hs') (hSc p)
      (by rw [core_clampArc]; exact hcore')
  have hpiece : IsLengthwisePieceAt (Sum.elim (c k) (a k) x)
      (Sum.elim (c (K p)) (a (K p)) (Xc p)) s (Sc p) :=
    IsLengthwisePieceAt.of_sameParam (hp (K p)) ⟨w, hw0, hev⟩ hsame
  obtain ⟨τ', δ', t', hbox'⟩ := hbox₀.of_isLengthwisePieceAt hpiece
  -- a smaller box of interior parameters whose core points are not in `A`
  have hsint := hint k x s hs hw
  have hcont : ContinuousAt (core (c k) (clampArc (a k)) x) s :=
    ((hg k).continuousOn_core x).continuousAt (mem_interior_iff_mem_nhds.1 hsint)
  rw [core_clampArc] at hcont
  have hnhds : interior (coreDom (n := n k) (m := m k) x) ∩ core (c k) (a k) x ⁻¹' Aᶜ ∈ 𝓝 s :=
    Filter.inter_mem (isOpen_interior.mem_nhds hsint)
      (hcont.preimage_mem_nhds (hA.isOpen_compl.mem_nhds (hpA p)))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  obtain ⟨t₁, -, -, hbox''⟩ := hbox'.shrink (δ' := min δ' (ε / 2))
    (lt_min hbox'.pos_width (by positivity)) (min_le_left _ _)
  have hsub : Icc (s - min δ' (ε / 2)) (s + min δ' (ε / 2)) ⊆ Metric.ball s ε := by
    intro s₁ hs₁
    have h1 : min δ' (ε / 2) ≤ ε / 2 := min_le_right _ _
    rw [Metric.mem_ball, Real.dist_eq]
    exact lt_of_le_of_lt (abs_le.2 ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩)
      (by linarith : ε / 2 < ε)
  exact ⟨τ', min δ' (ε / 2), t₁, hbox'', fun s₁ hs₁ => (hball (hsub hs₁)).1,
    fun s₁ hs₁ => (hball (hsub hs₁)).2⟩

end KRel

end Skein
