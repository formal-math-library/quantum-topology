/-
The lines of a generator and a page outside the plug are a rigid surface.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlaneAxis
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlaneZeros
import Canon.Lemmas.SeibergWitten.VortexEnd.GivenEnds
import Canon.Lemmas.SeibergWitten.VortexEnd.RigidSurface
import Canon.Lemmas.SeibergWitten.VortexPosition.ShortTube

/-!
# Lines and a page are a rigid surface

The map `U` counts solutions whose spinors vanish along the lines of a generator and along a page
outside the plug. This surface is rigid, if two clocks near a point of the page fix its time. At
early times the page is not there, and at late times it is one more sheet at the short orbit.

## Main results

* `SeibergWitten.VortexEnd.StillSet.HasSurface.limit_plane`: the ends of the surface.
* `SeibergWitten.HeegaardPlug.PlugField.HasPlaneChart.isRigidSurface`: it is rigid.
-/

open Complex EmbeddedContact Filter Manifold Metric Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexEnd SeibergWitten.VortexLine
open SeibergWitten.VortexPosition SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S J : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  (F : PlugField o ι a b c thin T L) {σ₀ : ℂ}

private theorem norm_expSheet (μ : ℝ) (κ b : ℂ) :
    ‖expSheet μ (fun _ => κ) b‖ = ‖κ‖ * Real.exp (-(μ * b.re)) := by
  rw [expSheet, norm_mul, norm_exp, mul_comm]
  simp

private theorem exists_norm_expSheet_lt {μ : ℝ} (hμ : 0 < μ) (κ : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ S, ∀ b : ℂ, S ≤ b.re → ‖expSheet μ (fun _ => κ) b‖ < r := by
  have h1 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop hμ)).const_mul ‖κ‖
  rw [mul_zero] at h1
  obtain ⟨S, hS⟩ := eventually_atTop.1 (h1.eventually_lt_const hr)
  exact ⟨S, fun b hb => (norm_expSheet μ κ b).trans_lt (hS _ hb)⟩

omit [T2Space M] [CompactSpace M] in
/-- **The sheet of a page** at the short orbit is stable. -/
private theorem exists_isStableTube_plane (hT : 6 < T) (hTi : Irrational T) (σ₀ : ℂ) {r : ℝ}
    (hr : 0 < r) (hrF : r ≤ F.short.radius) {k : ℕ} (hk : k + 1 ≤ T) :
    ∃ (S : ℝ) (a : Fin 1 → ℂ → ℂ),
      IsStableTube 1 (F.short.rotation 0) S k a (Fin.elim0 : Fin 0 → ℂ → ℂ) ∧
      (∀ c : ℂ, S < c.re → ∀ j, ‖a j c‖ ≤ r / 2 / 4) ∧ ∀ c x : ℂ, S < c.re → ‖x‖ < r / 2 →
        (F.short.flatBox (F.short.rotation 0) (c, x) ∈ F.plane σ₀ ↔ ∃ j, x = a j c) ∧
          F.short.flatBox (F.short.rotation 0) (-c, x) ∉ F.plane σ₀ := by
  have hμ : 0 < 2 * π / T := by positivity
  obtain ⟨m, hm⟩ := F.short_rotation
  obtain ⟨κ, hκ, hw⟩ := F.exists_mem_plane_iff hT hTi σ₀
  obtain ⟨S₁, hS₁, -, -⟩ := exists_isSheets_expSheet (n := 1) (h := fun _ _ => κ) hμ
    (fun _ => analyticAt_const) (fun _ => hκ) fun i j _ => Subsingleton.elim i j
  obtain ⟨S₂, hS₂⟩ := exists_norm_expSheet_lt hμ κ (half_pos (half_pos (half_pos hr)))
  have h1 := (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hμ)).const_mul_atTop
    (norm_pos_iff.2 hκ)
  obtain ⟨S₃, hS₃⟩ := eventually_atTop.1 (h1.eventually_ge_atTop (r / 2))
  refine ⟨max S₁ (max S₂ S₃), fun _ => expSheet (2 * π / T) fun _ => κ,
    isStableTube_of_le (by linarith) hTi (hm 0) (by simpa using hk)
      ⟨fun i => (hS₁.differentiableOn i).mono fun b (hb : _ < b.re) => (max_lt_iff.1 hb).1,
        ⟨1, fun i b hb => ?_⟩, hS₁.tendsto, 1, one_pos,
        fun i j h => absurd (Subsingleton.elim i j) h⟩
      (norm_pos_iff.2 hκ) (fun i b _ => (norm_expSheet _ κ b).ge) _, fun c hc j => ?_,
    fun c x hc hx => ⟨?_, fun h => ?_⟩⟩
  · rw [ofReal_one, one_mul, expSheet_add_I]
    congr 1
    refine exp_eq_exp_iff_exists_int.2 ⟨m, ?_⟩
    rw [hm]
    push_cast
    ring
  · linarith [hS₂ c (max_lt_iff.1 (max_lt_iff.1 hc).2).1.le]
  · exact (hw c x (hx.trans_le (by linarith))).trans ⟨fun h => ⟨0, h⟩, fun ⟨_, h⟩ => h⟩
  · rw [(hw (-c) x (hx.trans_le (by linarith))).1 h, norm_expSheet, neg_re, mul_neg, neg_neg] at hx
    exact hx.not_ge (hS₃ c.re (max_lt_iff.1 (max_lt_iff.1 hc).2).2.le)

omit [T2Space M] in
/-- **A page is connected**, and at late times it is near the short orbit. -/
private theorem exists_isPreconnected_plane (hT : 6 < T) (hTi : Irrational T)
    (hσ₀ : σ₀.im ∈ Ioo (5 / 2) (T + 1 / 2)) {ε : ℝ} (hε : 0 < ε) : ∃ S : ℝ, ∀ s ≥ S, ∀ A : Set M,
      IsCompact A → (∀ y ∈ A, F.winding y ≠ 0) → ∃ C ⊆ F.plane σ₀, IsCompact C ∧ IsPreconnected C ∧
        (∀ p ∈ F.plane σ₀, p.2 ∈ A → p ∈ C) ∧ ∃ y ∈ F.short.image ε, (s, y) ∈ C := by
  obtain ⟨κ, -, hw⟩ := F.exists_mem_plane_iff hT hTi σ₀
  obtain ⟨S, hS⟩ := exists_norm_expSheet_lt (by positivity : 0 < 2 * π / T) κ
    (lt_min hε F.short.radius_pos)
  have hpl := PlugField.plane_eq_range (F := F) hT hσ₀
  have hc : Continuous fun w : ℂ => F.backMap (2 + I * σ₀, w) := by
    have h1 := (F.isBox_planeMap (σ₀ := σ₀)).contMDiffOn.continuousOn.comp_continuous
      (continuous_id.prodMk (continuous_const (y := (0 : ℂ)))) fun w => by
        simpa using F.mem_back_source_of_mem hσ₀ hT w
    exact h1.congr fun w => F.planeMap_zero w
  refine ⟨S, fun s hs A hA hA0 => ?_⟩
  -- the point at the time `s`
  have h1 := hS s hs
  set w₁ := expSheet (2 * π / T) (fun _ => κ) s
  have h2 := (hw s w₁ (h1.trans_le (min_le_right _ _))).2 rfl
  rw [ofReal_im, ofReal_zero, mul_zero, zero_mul, exp_zero, one_mul, ofReal_re] at h2
  obtain ⟨w₂, hw₂⟩ := hpl ▸ h2
  -- the points over `A`
  obtain ⟨S₁, hS₁⟩ := F.exists_abs_le_of_mem_plane (by linarith) σ₀ hA hA0
  have hK : IsCompact (F.plane σ₀ ∩ Icc (-S₁) S₁ ×ˢ A) :=
    (isCompact_Icc.prod hA).inter_left PlugField.isClosed_plane
  have hb : ContinuousOn (fun p : ℝ × M => F.back.symm p.2) (F.plane σ₀ ∩ Icc (-S₁) S₁ ×ˢ A) :=
    F.back.continuousOn_symm.comp continuousOn_snd fun p hp => F.mem_back p.2
      ((σ₀.re - p.1 : ℝ) + σ₀.im * I) (by simpa using hσ₀) (PlugField.mem_plane_iff.1 hp.1)
  obtain ⟨R, hR⟩ := (hK.image_of_continuousOn hb.fst).isBounded.exists_norm_le
  refine ⟨(fun w : ℂ => F.backMap (2 + I * σ₀, w)) '' closedBall 0 (max R ‖w₂‖),
    hpl ▸ image_subset_range _ _, (isCompact_closedBall _ _).image hc,
    (convex_closedBall _ _).isPreconnected.image _ hc.continuousOn, fun p hp hpA => ?_,
    F.short (0, w₁), ⟨(0, w₁), h1.trans_le (min_le_left _ _), rfl⟩, w₂, by simp, hw₂⟩
  obtain ⟨w, rfl⟩ := hpl ▸ hp
  refine ⟨w, mem_closedBall_zero_iff.2 ((le_max_left _ _).trans' (hR _
    ⟨_, ⟨hp, abs_le.1 (hS₁ _ hp hpA), hpA⟩, ?_⟩)), rfl⟩
  simp only [F.backMap_eq]
  rw [F.back.left_inv (F.mem_back_source_of_mem hσ₀ hT w).1]

variable {F}

/-- **At its ends** a surface of lines and a page is that of the lines. -/
theorem _root_.SeibergWitten.VortexEnd.StillSet.HasSurface.limit_plane (hT : 0 < T)
    {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : M) → TangentSpace (𝓡 3) y} {N : StillSet he u J} {v : M → Fin 3 → ℝ}
    {l : M → ℝ} {V Z : Set M} {ρ : ℝ} {hρ : 0 < ρ} {hρF : ρ ≤ F.short.radius} {k m : Unit → ℕ}
    {ν : Unit → ℝ} {a : (i : Unit) → Fin (k i) → ℂ → ℂ} {a' : (i : Unit) → Fin (m i) → ℂ → ℂ}
    {σ : ℝ → M → ℍ[ℝ]} {hFe : ∀ y ∈ F.short.image F.short.radius, ∀ k, e k y = F.frame k y}
    (h : N.HasSurface (fun _ => v) (fun _ => l)
      (fun _ : Unit => (F.short.congr hFe).shrink hρ hρF) k k m ν V (univ ×ˢ Z ∪ F.plane σ₀) a a' σ)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hZ : IsClosed Z)
    (hZρ : Disjoint Z (F.short.image ρ)) (ς : ℤˣ) {s : M → ℍ[ℝ]}
    (hs : ∀ y, Tendsto (fun t => σ ((ς : ℤ) * t) y) atTop (𝓝 (s y))) :
    let k' := if ς = 1 then m else k
    N.HasSurface (fun _ => v) (fun _ => l) (fun _ : Unit => (F.short.congr hFe).shrink hρ hρF)
      k' k' k' ν V (univ ×ˢ Z) (fun _ _ _ => 0) (fun _ _ _ => 0) fun _ => s := by
  obtain ⟨S₀, hS₀⟩ := F.exists_abs_le_of_mem_plane hT σ₀
    (F.short.isOpen_image F.isFrame (d := ρ / 2) (by linarith)).isClosed_compl.isCompact
    fun y hy h0 => by
      obtain ⟨t, ht⟩ := (F.winding_eq_zero_iff y).1 h0
      exact hy ⟨(t, 0), by simpa using hρ, ht.symm⟩
  refine h.limit_of_slices hn hn1 ς hZ (fun _ => hZρ) (fun O hO => ?_)
    (fun _ => tendsto_const_nhds) (fun _ => tendsto_const_nhds) hs
  have hO' (y : M) : (y, y) ∈ O := subset_of_mem_nhdsSet hO rfl
  filter_upwards [eventually_gt_atTop S₀, eventually_ge_atTop 0] with t ht ht0
  refine ⟨fun y _ hy h => ⟨y, (h.resolve_right fun h => ht.not_ge ?_).2, hO' y⟩,
    fun y hy => ⟨y, .inl ⟨trivial, hy.1⟩, hO' y⟩⟩
  have h1 := hS₀ _ h (hy ())
  rwa [abs_mul, ← Int.cast_abs, Int.isUnit_iff_abs_eq.1 ς.isUnit, Int.cast_one, one_mul,
    abs_of_nonneg ht0] at h1

/-- **The lines of a generator and a page outside the plug** are a rigid surface, if the clocks are
in coordinates along the page, and if the lines are invertible and connected. -/
theorem PlugField.HasPlaneChart.isRigidSurface [MeasurableSpace M] [BorelSpace M]
    {O : Set (ℝ × M)} (hO : F.HasPlaneChart σ₀ O) (hT : 6 < T) (hTi : Irrational T)
    (hσ₀ : σ₀.im ∈ Ioo (5 / 2) (T + 1 / 2)) {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : M) → TangentSpace (𝓡 3) y} {N : StillSet he u J} {χ : J → M → ℝ} {v : M → Fin 3 → ℝ}
    {l : M → ℝ} {V Z : Set M} {ρ : ℝ} {hρ : 0 < ρ} {hρF : ρ ≤ F.short.radius} {k : ℕ}
    {a' : Fin (k + 1) → ℂ → ℂ} {σ : ℝ → M → ℍ[ℝ]} {n : ℕ} {b₀ : Fin n → ℝ → ℝ}
    {η : Fin n → M → Fin 3 → ℝ} (hFe : ∀ y ∈ F.short.image F.short.radius, ∀ k, e k y = F.frame k y)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hZ : IsClosed Z)
    (hZρ : Disjoint Z (F.short.image ρ))
    (hs : ∀ t ∈ Ioo (5 / 2) (T + 1 / 2), Disjoint (Z ∪ V ∪ N.domain) (F.slice t) ∧
      ∀ᶠ y in 𝓝ˢ (F.slice t), v y = F.field y ∧ ∀ k, e k y = F.frame k y)
    (hχ : ∀ j, (N.chart j).IsCubic) (hk : k + 1 ≤ T)
    (hb : ∀ i, (tsupport (b₀ i)).Nonempty ∧ tsupport (b₀ i) ×ˢ tsupport (η i) ⊆ O) :
    let T' (_ : Unit) : LinearTube e := (F.short.congr hFe).shrink hρ hρF
    let ν (_ : Unit) : ℝ := F.short.rotation 0
    N.HasSurface (fun _ => v) (fun _ => l) T' (fun _ => k) (fun _ => k) (fun _ => k + 1) ν V
      (univ ×ˢ Z ∪ F.plane σ₀) (fun _ _ _ => 0) (fun _ => a') σ →
    N.IsInvertible χ (fun _ => v) T' (fun _ => k) (fun _ => k) (fun _ => k + 1) σ b₀ η →
    (∀ m s, N.HasSurface (fun _ => v) (fun _ => l) T' (fun _ => m) (fun _ => m) (fun _ => m) ν V
      (univ ×ˢ Z) (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ => s) →
      N.IsInvertible χ (fun _ => v) T' (fun _ => m) (fun _ => m) (fun _ => m) (fun _ => s)
        ![] ![]) →
    (∀ x : J → ℝ, (∀ j, ∀ t ∈ Ioc 0 1, (t * x j, 0) ∈ (N.chart j).region ∧
      0 < (N.chart j).length (t * x j)) → ∀ A, IsCompact A → A ⊆ N.offZeros T' →
      ∃ A' ⊆ N.offZeros T', IsCompact A' ∧ ∀ p ∈ N.surface V (univ ×ˢ Z), p.2 ∈ A →
        ∃ C ⊆ N.surface V (univ ×ˢ Z) ∩ univ ×ˢ A', IsPreconnected C ∧ p ∈ C ∧
          ∃ j t, (t, (N.chart j).toFun (x j, 0)) ∈ C) →
    N.IsRigidSurface χ (fun _ => v) T' (fun _ => k) (fun _ => k) (fun _ => k + 1) ν V
      (univ ×ˢ Z ∪ F.plane σ₀) σ b₀ η := by
  intro T' ν hσ hinv hend hline
  obtain ⟨K, Ψ, A, hA, hAs, hΨA, hOΨ, hK⟩ := hO
  have hpl {p : ℝ × M} (hp : p ∈ F.plane σ₀) := PlugField.mem_slice_of_mem_plane hp
  have hoff {y : M} {t : ℝ} (ht : t ∈ Ioo (5 / 2) (T + 1 / 2)) (hy : y ∈ F.slice t) :
      y ∉ Z ∧ y ∉ V ∧ y ∉ N.domain := by
    have h1 := disjoint_right.1 (hs t ht).1 hy
    simp only [mem_union, not_or] at h1
    exact ⟨h1.1.1, h1.1.2, h1.2⟩
  have hmem {y : M} {t : ℝ} (ht : t ∈ Ioo (5 / 2) (T + 1 / 2)) (hy : y ∈ F.slice t)
      (h0 : F.winding y ≠ 0) : y ∈ N.offZeros T' :=
    ⟨fun h => absurd h (hoff ht hy).2.2, fun _ t h => h0 ((F.winding_eq_zero_iff y).2 ⟨t, h.symm⟩)⟩
  refine
    { isInvertible := hinv
      exists_end := fun ς => ?_
      exists_isAxisChart := fun i => ?_
      exists_length_eq := hχ
      exists_isPreconnected := fun ε hε => ?_
      ne_core := fun p hp _ t h => ?_
      exists_isStableTube := fun _ => ?_ }
  · obtain ⟨s, -, hs'⟩ := hσ.isSteady.exists_tendsto (he := he) ς
    have h1 := hσ.limit_plane (by linarith) hn hn1 hZ hZρ ς hs'
    refine ⟨v, l, s, _, Z, fun y => ⟨tendsto_const_nhds, hs' y⟩, fun y hy _ t h => ?_, h1, ?_⟩
    · exact disjoint_left.1 hZρ hy ⟨(t, 0), by simpa using hρ, h⟩
    · obtain rfl | rfl := Int.units_eq_one_or ς
      exacts [hend _ _ h1, hend _ _ h1]
  · have hη (y : M) (hy : y ∈ tsupport (η i)) : y ∈ A := by
      obtain ⟨t, ht⟩ := (hb i).1
      obtain ⟨p, hp, hpy⟩ := hOΨ ((hb i).2 (show (t, y) ∈ _ from ⟨ht, hy⟩))
      have h1 := (hΨA (ball_subset_ball one_le_two hp)).2
      rwa [hpy] at h1
    refine ⟨K, Ψ, _, A, hK (fun y hy => ?_) fun p hp => ?_, hA, fun y hy => ?_, hΨA,
      fun p _ x => ?_, (hb i).2.trans hOΨ, disjoint_left.2 fun y hy => ?_⟩
    · obtain ⟨-, t, ht, hyt⟩ := hAs y hy
      have h1 := eventually_nhdsSet_iff_forall.1 (hs t ht).2 y hyt
      exact ⟨fun _ => (if_neg (hoff ht hyt).2.2).trans h1.self_of_nhds.1, h1.mono fun z hz => hz.2⟩
    · obtain ⟨-, t, ht, hyt⟩ := hAs _ hp
      obtain ⟨h1, h2, h3⟩ := hoff ht hyt
      refine ⟨fun h => ?_, fun h => .inl ⟨.inr h, h2⟩⟩
      obtain h | ⟨j, t, h, -, h4⟩ := h
      · exact h.1.resolve_left fun h => h1 h.2
      · exact absurd (.inr (mem_iUnion.2 ⟨j, _, subset_closure h, h4⟩)) h3
    · obtain ⟨h0, t, ht, hyt⟩ := hAs y hy
      exact hmem ht hyt h0
    · change ‖I • x - I • x‖ ≤ _
      rw [sub_self, norm_zero]
      positivity
    · obtain ⟨-, t, ht, hyt⟩ := hAs y (hη y hy)
      exact (hoff ht hyt).2.2
  · obtain ⟨S, hS⟩ := exists_isPreconnected_plane F hT hTi hσ₀ hε
    refine ⟨S, fun s x hs' hx A hA hAN => ?_⟩
    obtain ⟨A', hA'N, hA', h1⟩ := hline x hx A hA hAN
    obtain ⟨C, hCp, hCc, hC, hCA, y, hy, hyC⟩ := hS s hs' A hA fun y hy h0 => by
      obtain ⟨t, ht⟩ := (F.winding_eq_zero_iff y).1 h0
      exact (hAN hy).2 () t ht.symm
    have h2 (p : ℝ × M) (hp : p ∈ F.plane σ₀) : p.2 ∈ N.offZeros T' ∧ p.2 ∉ V :=
      ⟨hmem hσ₀ (hpl hp) fun h0 => by
        obtain ⟨t, ht⟩ := (F.winding_eq_zero_iff _).1 h0
        exact PlugField.ne_short_of_mem_plane hp t ht, (hoff hσ₀ (hpl hp)).2.1⟩
    refine ⟨A' ∪ Prod.snd '' C, union_subset hA'N ?_, hA'.union (hCc.image continuous_snd),
      fun p hp hpA => ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact (h2 p (hCp hp)).1
    · by_cases hpp : p ∈ F.plane σ₀
      · exact ⟨C, fun q hq => ⟨.inl ⟨.inr (hCp hq), (h2 q (hCp hq)).2⟩, trivial,
          .inr ⟨q, hq, rfl⟩⟩, hC, hCA p hpp hpA, .inr ⟨(), 1, by simp, y, hy, by simpa using hyC⟩⟩
      · obtain ⟨C', hC', hC'c, hpC', h3⟩ := h1 p
          (hp.imp (fun h => ⟨h.1.resolve_right hpp, h.2⟩) id) hpA
        exact ⟨C', fun q hq => ⟨(hC' hq).1.imp (fun h => ⟨.inl h.1, h.2⟩) id, trivial,
          .inl (hC' hq).2.2⟩, hC'c, hpC', .inl h3⟩
  · obtain hp | hp := hp
    · exact disjoint_left.1 hZρ hp.2 ⟨(t, 0), by simpa using hρ, h⟩
    · exact PlugField.ne_short_of_mem_plane hp t h.symm
  · obtain ⟨S, a₁, h1, h2, h3⟩ := exists_isStableTube_plane F hT hTi σ₀ hρ hρF hk
    have h4 : (T' ()).period = 1 := F.short_period
    obtain ⟨m, hm⟩ := F.short_rotation
    refine ⟨S, ρ / 2, 1, 0, a₁, Fin.elim0, ⟨rfl, rfl⟩, fun t => ⟨(hm t).trans (hm 0).symm,
      F.short_shear t⟩, by rwa [h4, mul_one], ⟨half_pos hρ, half_lt_self hρ⟩,
      fun c hc => ⟨h2 c hc, fun j => j.elim0⟩, fun c x hc hx => ?_⟩
    have h5 (c : ℂ) : (T' ()).flatBox (ν ()) (c, x) ∉ (univ ×ˢ Z : Set (ℝ × M)) := fun h =>
      disjoint_left.1 hZρ h.2 ⟨(c.im, exp (F.short.rotation 0 * c.im * I) * x), by
        rw [mem_ofPred_eq, norm_mul, ← ofReal_mul, norm_exp_ofReal_mul_I, one_mul]
        exact hx.trans (half_lt_self hρ), rfl⟩
    exact ⟨(or_iff_right (h5 c)).trans (h3 c x hc hx).1, ((or_iff_right (h5 (-c))).trans
      (iff_false_intro (h3 c x hc hx).2)).trans ⟨False.elim, fun ⟨j, _⟩ => j.elim0⟩⟩

end SeibergWitten.HeegaardPlug
