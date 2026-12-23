/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.ThinWidth
import Canon.Lemmas.Skein.Wall.WallChartChange

/-!
# Windows of a core over a wall chart and germs affine along them

Along a window `|s - s₀| ≤ δ` of a core over a wall chart `ψ`, a germ of a tangle is *affine*
with the field `α` if it is `(s, t) ↦ ψ (γ s + t • α s)` for small `t`, where `γ` is the core
read in the chart.  This file collects the elementary facts about such windows.

## Main results

* `Skein.KRel.linearIndependent_pair_of_apply_zero`: a vector with nonzero first coordinate and a
  nonzero vector with vanishing first coordinate are linearly independent; so a nowhere
  vanishing field with vanishing first coordinate is transverse to a core whose shadow has a
  first coordinate with nonzero derivative.
* `Skein.KRel.IsWallChart.hasDerivAt_fibreInv_of_affine`: the transversal derivative of an
  affine germ is its field.
* `Skein.KRel.IsWallChart.hasDerivAt_chart_core`: the first coordinate of the velocity of a
  core read in the wall chart is the derivative of the first coordinate of its shadow.
* `Skein.KRel.eq_of_chart_core_eq`: a window along which this coordinate has nonzero derivative
  has at most one wall parameter.
* `Skein.KRel.SameCores.deriv_chart_core_eq`: this derivative depends only on the cores.
* `Skein.KRel.isExactAtWall_of_eqOffArc`, `Skein.KRel.isExactAtWall_of_affine`: a germ which is
  equal, off a window with one wall parameter, to a germ exactly vertical at the wall, and whose
  transversal at this parameter is vertical and upward, is exactly vertical at the wall.
* `Skein.KRel.exists_nat_forall_convex_ne_zero`: consecutive members of a fine subdivision of a
  homotopy of nowhere vanishing fields are never opposite.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n m : ℕ}

/-! ### Linear algebra in the chart -/

/-- A vector with nonzero first coordinate and a nonzero vector with vanishing first coordinate
are linearly independent. -/
theorem linearIndependent_pair_of_apply_zero {v b : EuclideanSpace ℝ (Fin 3)} (hv : v 0 ≠ 0)
    (hb0 : b 0 = 0) (hb : b ≠ 0) : LinearIndependent ℝ ![v, b] := by
  refine LinearIndependent.pair_iff.2 fun x y h => ?_
  have h0 : (x • v + y • b) 0 = 0 := by rw [h]; rfl
  have hx : x = 0 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb0, mul_zero, add_zero] at h0
    exact (mul_eq_zero.1 h0).resolve_right hv
  rw [hx, zero_smul, zero_add] at h
  exact ⟨hx, (smul_eq_zero.1 h).resolve_right hb⟩

/-- Adding a multiple of the first vector to the second one keeps a pair independent. -/
theorem linearIndependent_pair_add_smul {v J : EuclideanSpace ℝ (Fin 3)}
    (h : LinearIndependent ℝ ![v, J]) (r : ℝ) : LinearIndependent ℝ ![v, J + r • v] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro x y hxy
  have h' : (x + y * r) • v + y • J = 0 := by
    rw [← hxy, smul_add, add_smul, mul_smul]
    abel
  obtain ⟨h1, h2⟩ := h _ _ h'
  rw [h2, zero_mul, add_zero] at h1
  exact ⟨h1, h2⟩

/-- A window `|s - s₀| ≤ δ` is the interval `[s₀ - δ, s₀ + δ]`. -/
theorem abs_sub_le_iff_mem_Icc {s s₀ δ : ℝ} : |s - s₀| ≤ δ ↔ s ∈ Icc (s₀ - δ) (s₀ + δ) := by
  rw [abs_le, mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S] {o : Manifold.Orientation I S} {W X : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
  {c c' c₀ : Fin n → ℝ × ℝ → S × ℝ} {a a' a₀ : Fin m → ℝ × ℝ → S × ℝ} {k₀ : Fin n ⊕ Fin m}

/-! ### Affine germs read in the chart -/

/-- The transversal derivative, read in the chart, of a germ which is affine along a
transversal. -/
theorem IsWallChart.hasDerivAt_fibreInv_of_affine (hψ : IsWallChart o W e ψ)
    {b : ℝ × ℝ → S × ℝ} {s τ : ℝ} (hτ : 0 < τ) {γ α : EuclideanSpace ℝ (Fin 3)}
    (h : ∀ t, |t| ≤ τ → b (s, t) = ψ (γ + t • α)) :
    HasDerivAt (fun t => Fibred.fibreInv ψ (b (s, t))) α 0 := by
  have h1 : HasDerivAt (fun t : ℝ => γ + t • α) α 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const α).const_add γ
  refine h1.congr_of_eventuallyEq ?_
  have hnhds : Ioo (-τ) τ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hτ
  filter_upwards [hnhds] with t ht
  rw [h t (abs_le.2 ⟨ht.1.le, ht.2.le⟩), hψ.isFibreChart.fibreInv_apply]

/-- The first coordinate of the shadow of a core, read in the base chart of a wall chart, has
the first coordinate of the velocity of the core read in the wall chart as its derivative. -/
theorem IsWallChart.hasDerivAt_chart_core (hψ : IsWallChart o W e ψ)
    (hg : IsTangleGerm I X c a) {k : Fin n ⊕ Fin m} {s : ℝ}
    (hs : s ∈ coreDom (n := n) (m := m) k) (hsrc : (core c a k s).1 ∈ e.source)
    {v : EuclideanSpace ℝ (Fin 3)}
    (hv : HasDerivAt (fun s' => Fibred.fibreInv ψ (core c a k s')) v s) :
    HasDerivAt (fun s' => e (core c a k s').1 0) (v 0) s := by
  have h1 : HasDerivAt (fun s' => Fibred.fibreInv ψ (core c a k s') 0) (v 0) s := by
    have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt s hv
    exact h2
  refine h1.congr_of_eventuallyEq ?_
  have hc : ContinuousAt (fun s' => (core c a k s').1) s :=
    continuous_fst.continuousAt.comp (hψ.continuousAt_core hg hs hsrc)
  filter_upwards [hc.preimage_mem_nhds (e.open_source.mem_nhds hsrc)] with s' hs'
  exact hψ.chart_fst_apply_zero hs'

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [ChartedSpace H S] in
/-- Along an interval on which the first coordinate of the shadow of a core has nonzero
derivative, this coordinate is injective: the interval has at most one wall parameter. -/
theorem eq_of_chart_core_eq {k : Fin n ⊕ Fin m} {s₁ s₂ : ℝ}
    (htr : ∀ s ∈ Icc s₁ s₂, deriv (fun s' => e (core c a k s').1 0) s ≠ 0) {s s' : ℝ}
    (hs : s ∈ Icc s₁ s₂) (hs' : s' ∈ Icc s₁ s₂)
    (h : e (core c a k s).1 0 = e (core c a k s').1 0) : s = s' := by
  by_contra hne
  wlog hlt : s < s' generalizing s s'
  · exact this hs' hs h.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  have hsub : Icc s s' ⊆ Icc s₁ s₂ := Icc_subset_Icc hs.1 hs'.2
  have hcont : ContinuousOn (fun s' => e (core c a k s').1 0) (Icc s s') := fun x hx =>
    (differentiableAt_of_deriv_ne_zero (htr x (hsub hx))).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hd⟩ := exists_deriv_eq_zero hlt hcont h
  exact htr ξ (hsub (Ioo_subset_Icc_self hξ)) hd

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [ChartedSpace H S] in
/-- Germs with the same cores have the same derivative of the first coordinate of the shadow of
a core at an interior parameter. -/
theorem SameCores.deriv_chart_core_eq (h : SameCores c c' a a') {k : Fin n ⊕ Fin m} {s : ℝ}
    (hs : s ∈ interior (coreDom (n := n) (m := m) k)) :
    deriv (fun s' => e (core c a k s').1 0) s = deriv (fun s' => e (core c' a' k s').1 0) s := by
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [h.eventuallyEq hs] with s' hs'
  rw [hs']

/-! ### Exact verticality of a modified germ -/

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- A germ of a tangle which coincides, off an arc with a single wall parameter `s₀`, with a
germ with the same cores which is exactly vertical at the wall, and whose transversal at `s₀`
is a vertical segment run through upwards, is exactly vertical at the wall. -/
theorem isExactAtWall_of_eqOffArc (hg' : IsTangleGerm I X c' a') {τ : ℝ}
    (hex : IsExactAtWall W c a τ) (hcore : SameCores c' c a' a) {s₁ s₂ s₀ : ℝ}
    (hoff : EqOffArc c' c a' a k₀ s₁ s₂)
    (h12 : Icc s₁ s₂ ⊆ coreDom (n := n) (m := m) k₀)
    (huniq : ∀ s ∈ Icc s₁ s₂, (core c a k₀ s).1 ∈ W → s = s₀)
    (h0 : (∀ t, |t| ≤ τ → (Sum.elim c' a' k₀ (s₀, t)).1 = (core c' a' k₀ s₀).1) ∧
      StrictMonoOn (fun t => (Sum.elim c' a' k₀ (s₀, t)).2) (Icc (-τ) τ)) :
    IsExactAtWall W c' a' τ := by
  intro k s hs hW
  by_cases hin : ∃ s' ∈ Icc s₁ s₂, SameParam k k₀ s s'
  · obtain ⟨s', hs', hp⟩ := hin
    have hcs : core c' a' k s = core c' a' k₀ s' := hp.core_eq hg'
    have hW' : (core c a k₀ s').1 ∈ W := by
      rw [← hcore k₀ s' (h12 hs'), ← hcs]
      exact hW
    have hs0 : s' = s₀ := huniq s' hs' hW'
    subst hs0
    obtain ⟨rfl, rfl | ⟨hk, z, rfl⟩⟩ := hp
    · exact h0
    · obtain ⟨i, rfl⟩ := Sum.isLeft_iff.1 hk
      have hper : ∀ t, c' i (s + z, t) = c' i (s, t) := fun t =>
        apply_add_int_of_periodic (hg'.closed.2.1 i) z s t
      simp only [Sum.elim_inl, core_inl, hper] at h0
      simpa only [Sum.elim_inl, core_inl] using h0
  · have heq : ∀ t, Sum.elim c' a' k (s, t) = Sum.elim c a k (s, t) := hoff k s hs hin
    have hcs : core c' a' k s = core c a k s := hcore k s hs
    rw [hcs] at hW ⊢
    obtain ⟨h1, h2⟩ := hex k s hs hW
    refine ⟨fun t ht => by rw [heq]; exact h1 t ht, ?_⟩
    have : (fun t => (Sum.elim c' a' k (s, t)).2) = fun t => (Sum.elim c a k (s, t)).2 :=
      funext fun t => by rw [heq]
    rw [this]
    exact h2

/-- **Exact verticality of a germ affine at the wall parameter.**  Let the germ `(c₀, a₀)` be
exactly vertical at the wall, and let `s₀` be a wall parameter in a window over a wall chart
along which the first coordinate of the shadow of the core has nonzero derivative.  A germ of a
tangle with the same cores which coincides with `(c₀, a₀)` off the window and whose transversal
at `s₀` is `t ↦ ψ (γ s₀ + t • κ • (0, 0, 1))` with `κ > 0`, `γ` the core read in the chart, is
exactly vertical at the wall. -/
theorem isExactAtWall_of_affine (hψ : IsWallChart o W e ψ) (hg' : IsTangleGerm I X c' a')
    {τ τ' : ℝ} (hex : IsExactAtWall W c₀ a₀ τ) (hcore : SameCores c' c₀ a' a₀) {s₀ δ : ℝ}
    (hδ : 0 ≤ δ) (hoff : EqOffArc c' c₀ a' a₀ k₀ (s₀ - δ) (s₀ + δ))
    (hwin : Icc (s₀ - δ) (s₀ + δ) ⊆ coreDom (n := n) (m := m) k₀)
    (hsrc : ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), (core c₀ a₀ k₀ s).1 ∈ e.source)
    (htr : ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), deriv (fun s' => e (core c₀ a₀ k₀ s').1 0) s ≠ 0)
    (h0 : e (core c₀ a₀ k₀ s₀).1 0 = 0) {κ : ℝ} (hκ : 0 < κ)
    (haff : ∀ t, |t| ≤ τ' → Sum.elim c' a' k₀ (s₀, t) =
      ψ (Fibred.fibreInv ψ (core c₀ a₀ k₀ s₀) + t • κ • EuclideanSpace.single 2 1)) :
    IsExactAtWall W c' a' (min τ τ') := by
  have hs₀ : s₀ ∈ Icc (s₀ - δ) (s₀ + δ) := ⟨by linarith, by linarith⟩
  refine isExactAtWall_of_eqOffArc (s₀ := s₀) hg' (hex.mono (min_le_left _ _)) hcore hoff hwin
    (fun s hs hW => ?_) ⟨fun t ht => ?_, fun t ht t' ht' htt => ?_⟩
  · refine eq_of_chart_core_eq htr hs hs₀ ?_
    rw [h0]
    exact (hψ.mem_wall_iff _ (hsrc s hs)).1 hW
  · have hr : core c₀ a₀ k₀ s₀ ∈ range ψ := hψ.mem_range_iff.2 (hsrc s₀ hs₀)
    rw [hcore k₀ s₀ (hwin hs₀), haff t (ht.trans (min_le_right _ _))]
    conv_rhs => rw [← hψ.isFibreChart.apply_fibreInv hr]
    rw [hψ.apply_eq, hψ.apply_eq]
    simp
  · have key : ∀ t, |t| ≤ min τ τ' → (Sum.elim c' a' k₀ (s₀, t)).2 =
        Fibred.fibreInv ψ (core c₀ a₀ k₀ s₀) 2 + t * κ := by
      intro t ht
      rw [haff t (ht.trans (min_le_right _ _)), hψ.height]
      simp
    show (Sum.elim c' a' k₀ (s₀, t)).2 < (Sum.elim c' a' k₀ (s₀, t')).2
    rw [key t (abs_le.2 ht), key t' (abs_le.2 ht')]
    nlinarith

/-! ### Subdivision of a homotopy of fields -/

/-- **Consecutive members of a fine subdivision of a homotopy are never opposite.**  Let `F r s`
be continuous on `[0, 1] × K`, `K` compact, and nowhere zero there.  For a fine subdivision of
`[0, 1]` no convex combination of `F (i / N) s` and `F ((i + 1) / N) s` vanishes. -/
theorem exists_nat_forall_convex_ne_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : Set ℝ} (hK : IsCompact K) {F : ℝ → ℝ → V}
    (hF : ContinuousOn (fun q : ℝ × ℝ => F q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ K))
    (hne : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ K, F r s ≠ 0) :
    ∃ N : ℕ, 0 < N ∧ ∀ i : ℕ, i < N → ∀ s ∈ K, ∀ r ∈ Icc (0 : ℝ) 1,
      (1 - r) • F (i / N) s + r • F ((i + 1) / N) s ≠ 0 := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, one_pos, fun i _ s hs => absurd hs (notMem_empty s)⟩
  have hQ : IsCompact (Icc (0 : ℝ) 1 ×ˢ K) := isCompact_Icc.prod hK
  have hQne : (Icc (0 : ℝ) 1 ×ˢ K).Nonempty := (nonempty_Icc.2 zero_le_one).prod hKne
  obtain ⟨p₀, hp₀, hmin⟩ := hQ.exists_isMinOn hQne hF.norm
  have hε : 0 < ‖F p₀.1 p₀.2‖ := norm_pos_iff.2 (hne _ hp₀.1 _ hp₀.2)
  have huc := hQ.uniformContinuousOn_of_continuous hF
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ'⟩ := huc _ hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N + 1, N.succ_pos, fun i hi s hs r hr => ?_⟩
  have hN0 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast N.succ_pos
  have hi' : ((i : ℝ) + 1) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast hi
  have hp : ((i : ℝ) / ((N + 1 : ℕ) : ℝ), s) ∈ Icc (0 : ℝ) 1 ×ˢ K :=
    ⟨⟨by positivity, by rw [div_le_one hN0]; linarith⟩, hs⟩
  have hq : (((i : ℝ) + 1) / ((N + 1 : ℕ) : ℝ), s) ∈ Icc (0 : ℝ) 1 ×ˢ K :=
    ⟨⟨by positivity, by rw [div_le_one hN0]; exact hi'⟩, hs⟩
  have hd : dist ((i : ℝ) / ((N + 1 : ℕ) : ℝ), s) (((i : ℝ) + 1) / ((N + 1 : ℕ) : ℝ), s) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
    have : (i : ℝ) / ((N + 1 : ℕ) : ℝ) - ((i : ℝ) + 1) / ((N + 1 : ℕ) : ℝ) =
        -(1 / ((N : ℝ) + 1)) := by
      push_cast
      field_simp
      ring
    rw [this, abs_neg, abs_of_pos (by positivity)]
    exact hN
  have h1 := hδ' _ hp _ hq hd
  have h2 : ‖F p₀.1 p₀.2‖ ≤ ‖F ((i : ℝ) / ((N + 1 : ℕ) : ℝ)) s‖ := hmin hp
  rw [dist_eq_norm] at h1
  intro h0
  set A := F ((i : ℝ) / ((N + 1 : ℕ) : ℝ)) s with hA
  set B := F (((i : ℝ) + 1) / ((N + 1 : ℕ) : ℝ)) s with hB
  have h3 : A = r • (A - B) := by
    have : (1 - r) • A + r • B = A - r • (A - B) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [this] at h0
    exact sub_eq_zero.1 h0
  have h4 : ‖A‖ ≤ ‖A - B‖ := by
    calc ‖A‖ = ‖r • (A - B)‖ := by rw [← h3]
      _ = |r| * ‖A - B‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * ‖A - B‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [abs_of_nonneg hr.1]
          exact hr.2
      _ = ‖A - B‖ := one_mul _
  linarith

end Skein.KRel
