/-
One more arc at the centre of a star chart.
-/
import Canon.Lemmas.MarkedSurface.Parallel.FanCone

/-!
# One more arc at the centre of a star chart

Let the set `X` be a star at the point `p` in a chart, and let `Y` be an arc from `p`, or a
single ray at `p` in a second chart, with `p` the only common point of `X` and `Y` near `p`.
Then in a third chart `X` is the same star and `Y` is one more ray: seen in the first chart, `Y`
is an arc from the origin that meets the rays of `X` in the origin only; it is cut at its first
exit from a round disc and straightened by a homeomorphism of the plane that preserves the star
of `X` (`MarkedSurface.exists_homeomorph_straighten`).

The argument is written once for charts with values in a metric space `T` that embeds
isometrically in the plane, the plane itself or the closed upper half-plane, with the
straightening homeomorphism as a hypothesis.

* `MarkedSurface.exists_chart_add_arc`: one more arc, for charts with values in `T`.
* `MarkedSurface.exists_chart_union_ray`: the arc is a ray in a second chart.
* `MarkedSurface.exists_chart_union_star`: finitely many more rays, one after the other.
-/

open Set Metric Topology

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- **One more arc in a star chart.**  Let `e` be a chart of `S` at `p` with values in a metric
space `T` that embeds isometrically in the plane by `c`, sending `p` to the origin, in which `X`
is the star of `D`.  Let `γ` be an arc from `p` in the source of `e` that meets `X` in `p` only,
and let `Y` be a set that contains the arc and is the arc in a neighbourhood `N₀` of `p`.  Let
`P` be a property of points of the plane that holds, in the chart, on the arc without `p`.  If
every arc from the origin to the circle of radius `R` which meets the star of `D` in the origin
only, and has `P` off the origin, can be straightened by a homeomorphism of `T` (`hstr`), then in
some chart at `p` the set `X` is the star of `D` and `Y` is the ray of a unit direction `u`
outside `D`, a positive multiple of which has `P`. -/
theorem exists_chart_add_arc {T : Type*} [MetricSpace T] {c : T → ℂ} (hc : Isometry c)
    {X Y : Set S} {p : S} {D : Finset ℂ} (e : OpenPartialHomeomorph S T) (hpe : p ∈ e.source)
    (he0 : c (e p) = 0) (hX : ∀ x ∈ e.source, (x ∈ X ↔ c (e x) ∈ star D))
    {γ : ℝ → S} (hγ : ContinuousOn γ (Icc 0 1)) (hγinj : InjOn γ (Icc 0 1)) (hγ0 : γ 0 = p)
    (hγe : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ e.source) (hγX : ∀ t ∈ Ioc (0 : ℝ) 1, γ t ∉ X)
    (hγY : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Y) {N₀ : Set S} (hN₀ : IsOpen N₀) (hpN₀ : p ∈ N₀)
    (hYγ : Y ∩ N₀ ⊆ γ '' Icc 0 1) {P : ℂ → Prop} (hP : ∀ t ∈ Ioc (0 : ℝ) 1, P (c (e (γ t))))
    (hstr : ∀ (R : ℝ) (Γ : Set ℂ) (a : ℂ), 0 < R → Jordan.IsArc Γ 0 a → ‖a‖ = R →
      Γ ⊆ ball 0 R ∪ {a} → Γ ∩ star D ⊆ {0} → (∀ z ∈ Γ, z ≠ 0 → P z) →
      ∃ (G : ℂ ≃ₜ ℂ) (Gt : T ≃ₜ T), (∀ t, c (Gt t) = G (c t)) ∧ G 0 = 0 ∧
        (∀ z, R ≤ ‖z‖ → G z = z) ∧ (∀ z, ‖z‖ < R → (G z ∈ star D ↔ z ∈ star D)) ∧
        ∀ z, G z ∈ segment ℝ 0 a ↔ z ∈ Γ) :
    ∃ (u : ℂ) (e' : OpenPartialHomeomorph S T), ‖u‖ = 1 ∧ u ∉ D ∧ (∃ s : ℝ, 0 < s ∧ P (s * u)) ∧
      p ∈ e'.source ∧ c (e' p) = 0 ∧
      ∀ x ∈ e'.source, (x ∈ X ↔ c (e' x) ∈ star D) ∧ (x ∈ Y ↔ c (e' x) ∈ star {u}) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the arc seen in the chart `e`
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ → ℂ, g = fun t => c (e (γ t)) := ⟨_, rfl⟩
  have hgapp : ∀ t, g t = c (e (γ t)) := fun t => by rw [hgdef]
  have hgc : ContinuousOn g (Icc 0 1) := by
    rw [hgdef]
    exact hc.continuous.comp_continuousOn (e.continuousOn.comp hγ hγe)
  have hginj : InjOn g (Icc 0 1) := by
    intro s hs s' hs' h
    rw [hgapp, hgapp] at h
    exact hγinj hs hs' (e.injOn (hγe s hs) (hγe s' hs') (hc.injective h))
  have hg0 : g 0 = 0 := by rw [hgapp, hγ0, he0]
  have hΓ₀ : Jordan.IsArc (g '' Icc 0 1) 0 (g 1) := by
    have h := Jordan.IsArc.of_Icc zero_lt_one hgc hginj
    rwa [hg0] at h
  have hg1 : g 1 ≠ 0 := fun h => one_ne_zero (hginj h1 h0 (h.trans hg0.symm))
  have hgD : ∀ s ∈ Icc (0 : ℝ) 1, g s ∈ star D → g s = 0 := by
    intro s hs hsD
    rcases hs.1.eq_or_lt with h | h
    · rw [← h, hg0]
    · rw [hgapp] at hsD
      exact absurd ((hX _ (hγe s hs)).2 hsD) (hγX s ⟨h, hs.2⟩)
  -- the arc up to its first exit from a round disc, straightened
  obtain ⟨Γ, a, hΓsub, hΓ, ha, hΓR, W, hW, h0W, hWΓ⟩ :=
    hΓ₀.exists_first_exit (norm_pos_iff.2 hg1) le_rfl
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = ‖g 1‖ := ⟨_, rfl⟩
  rw [← hRdef] at ha hΓR
  have hR : 0 < R := hRdef ▸ norm_pos_iff.2 hg1
  have hRi : 0 < R⁻¹ := inv_pos.2 hR
  have ha0 : a ≠ 0 := fun h => by
    rw [h, norm_zero] at ha
    exact hR.ne ha
  have hΓD : Γ ∩ star D ⊆ {0} := by
    rintro z ⟨hz, hzD⟩
    obtain ⟨s, hs, rfl⟩ := hΓsub hz
    exact hgD s hs hzD
  have hΓP : ∀ z ∈ Γ, z ≠ 0 → P z := by
    intro z hz hz0
    obtain ⟨s, hs, rfl⟩ := hΓsub hz
    rw [hgapp]
    exact hP s ⟨lt_of_le_of_ne hs.1 fun h => hz0 (h ▸ hg0), hs.2⟩
  obtain ⟨G, Gt, hGt, hG0, hG1, hGD, hGΓ⟩ := hstr R Γ a hR hΓ ha hΓR hΓD hΓP
  have hRa : (R : ℂ) * R⁻¹ • a = a := by
    rw [← Complex.real_smul, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  -- the new chart: the chart `e` near `p`, followed by the straightening
  have hN : IsOpen (e.source ∩ e ⁻¹' (c ⁻¹' (W ∩ ball 0 R)) ∩ N₀) :=
    (e.isOpen_inter_preimage ((hW.inter isOpen_ball).preimage hc.continuous)).inter hN₀
  have hpN : p ∈ e.source ∩ e ⁻¹' (c ⁻¹' (W ∩ ball 0 R)) ∩ N₀ := by
    refine ⟨⟨hpe, ?_⟩, hpN₀⟩
    show c (e p) ∈ W ∩ ball 0 R
    rw [he0]
    exact ⟨h0W, mem_ball_self hR⟩
  refine ⟨R⁻¹ • a, (e.restrOpen _ hN).transHomeomorph Gt, ?_, fun hu => ?_, ⟨R, hR, ?_⟩,
    ⟨hpe, hpN⟩, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hRi.le, ha, inv_mul_cancel₀ hR.ne']
  · exact ha0 (hΓD ⟨hΓ.right_mem, R⁻¹ • a, hu, R, hR.le, hRa.symm⟩)
  · rw [hRa]
    exact hΓP a hΓ.right_mem ha0
  · show c (Gt (e p)) = 0
    rw [hGt, he0, hG0]
  · intro x hx
    have hxe : x ∈ e.source := hx.1
    obtain ⟨⟨-, hxW, hxR⟩, hxN₀⟩ := hx.2
    have hzR : ‖c (e x)‖ < R := mem_ball_zero_iff.1 hxR
    have hnG : ‖G (c (e x))‖ < R := by
      by_contra hge
      have h2 : G (c (e x)) = c (e x) := G.injective (hG1 _ (not_lt.1 hge))
      rw [h2] at hge
      exact hge hzR
    have hYΓ : x ∈ Y ↔ c (e x) ∈ Γ := by
      constructor
      · intro hxY
        obtain ⟨t, ht, rfl⟩ := hYγ ⟨hxY, hxN₀⟩
        exact hWΓ ⟨⟨t, ht, hgapp t⟩, hxW⟩
      · intro hxΓ
        obtain ⟨s, hs, hsx⟩ := hΓsub hxΓ
        rw [hgapp] at hsx
        rw [← e.injOn (hγe s hs) hxe (hc.injective hsx)]
        exact hγY s hs
    refine ⟨?_, ?_⟩
    · show x ∈ X ↔ c (Gt (e x)) ∈ star D
      rw [hGt, hGD _ hzR, ← hX x hxe]
    · show x ∈ Y ↔ c (Gt (e x)) ∈ star {R⁻¹ • a}
      rw [hGt, mem_star_singleton_iff_mem_segment hR ha hnG, hGΓ, ← hYΓ]

/-- **One more ray in a star chart.**  Let `e` and `f` be charts of `S` at `p` with values in a
metric space `T` that embeds isometrically in the plane by `c`, both sending `p` to the origin.
Let `X` be the star of `D` in the chart `e` and `Y` the ray of direction `v` in the chart `f`,
with `p` the only common point of `X` and `Y` near `p`.  Let `P` be a property of points of the
plane that holds on the open ray of `v` and passes from `f` to `e`.  Under the hypothesis `hstr`
of `exists_chart_add_arc`, in some chart at `p` the union `X ∪ Y` is the star of `D` together
with the ray of a unit direction `u`, a positive multiple of which has `P`. -/
theorem exists_chart_union_ray {T : Type*} [MetricSpace T] {c : T → ℂ} (hc : Isometry c)
    {ℓ : ℂ → T} (hℓ : Continuous ℓ) {X Y : Set S} {p : S} {D : Finset ℂ} {v : ℂ} (hv : ‖v‖ = 1)
    (hcℓ : ∀ s : ℝ, 0 ≤ s → c (ℓ (s * v)) = s * v)
    (e f : OpenPartialHomeomorph S T) (hpe : p ∈ e.source) (hpf : p ∈ f.source)
    (he0 : c (e p) = 0) (hf0 : c (f p) = 0)
    (hX : ∀ x ∈ e.source, (x ∈ X ↔ c (e x) ∈ star D))
    (hY : ∀ x ∈ f.source, (x ∈ Y ↔ c (f x) ∈ star {v}))
    {U : Set S} (hU : U ∈ 𝓝 p) (hXY : X ∩ Y ∩ U ⊆ {p})
    {P : ℂ → Prop} (hPv : ∀ s : ℝ, 0 < s → P (s * v))
    (hP : ∀ x ∈ e.source ∩ f.source, P (c (f x)) → P (c (e x)))
    (hstr : ∀ (R : ℝ) (Γ : Set ℂ) (a : ℂ), 0 < R → Jordan.IsArc Γ 0 a → ‖a‖ = R →
      Γ ⊆ ball 0 R ∪ {a} → Γ ∩ star D ⊆ {0} → (∀ z ∈ Γ, z ≠ 0 → P z) →
      ∃ (G : ℂ ≃ₜ ℂ) (Gt : T ≃ₜ T), (∀ t, c (Gt t) = G (c t)) ∧ G 0 = 0 ∧
        (∀ z, R ≤ ‖z‖ → G z = z) ∧ (∀ z, ‖z‖ < R → (G z ∈ star D ↔ z ∈ star D)) ∧
        ∀ z, G z ∈ segment ℝ 0 a ↔ z ∈ Γ) :
    ∃ (u : ℂ) (e' : OpenPartialHomeomorph S T), ‖u‖ = 1 ∧ (∃ s : ℝ, 0 < s ∧ P (s * u)) ∧
      p ∈ e'.source ∧ c (e' p) = 0 ∧
      ∀ x ∈ e'.source, (x ∈ X ∪ Y ↔ c (e' x) ∈ star D ∨ c (e' x) ∈ star {u}) := by
  have hv0 : v ≠ 0 := fun h => by
    rw [h, norm_zero] at hv
    exact zero_ne_one hv
  -- a piece of the ray of `Y` inside the source of `e` and inside `U`
  obtain ⟨ρ₀, hρ₀, hsymm⟩ := exists_pos_forall_dist_lt f hpf
    (Filter.inter_mem (e.open_source.mem_nhds hpe) hU)
  obtain ⟨ρ, hρ, hρρ₀⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < ρ₀ := ⟨ρ₀ / 2, half_pos hρ₀, half_lt_self hρ₀⟩
  have hdist : ∀ z : T, dist z (f p) = ‖c z‖ := fun z => by
    rw [← hc.dist_eq, hf0, dist_zero_right]
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℝ → T, τ = fun s => ℓ (((s * ρ : ℝ) : ℂ) * v) := ⟨_, rfl⟩
  have hτc : Continuous τ := by
    rw [hτdef]
    exact hℓ.comp (by fun_prop)
  have hcτ : ∀ s : ℝ, 0 ≤ s → c (τ s) = ((s * ρ : ℝ) : ℂ) * v := fun s hs => by
    rw [hτdef]
    exact hcℓ (s * ρ) (mul_nonneg hs hρ.le)
  have hnτ : ∀ s : ℝ, 0 ≤ s → ‖c (τ s)‖ = s * ρ := fun s hs => by
    rw [hcτ s hs, norm_mul, hv, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg hs hρ.le)]
  have hτ : ∀ s ∈ Icc (0 : ℝ) 1, τ s ∈ f.target ∧ f.symm (τ s) ∈ e.source ∩ U ∧
      f.symm (τ s) ∈ f.source ∧ f (f.symm (τ s)) = τ s := fun s hs =>
    hsymm _ (by rw [hdist, hnτ s hs.1]; nlinarith [hs.2])
  have hτinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      f.symm (τ s) = f.symm (τ s') → s = s' := by
    intro s hs s' hs' h
    have h3 : τ s = τ s' := by rw [← (hτ s hs).2.2.2, ← (hτ s' hs').2.2.2, h]
    have h4 := congrArg c h3
    rw [hcτ s hs.1, hcτ s' hs'.1] at h4
    have h5 : s * ρ = s' * ρ := by exact_mod_cast mul_right_cancel₀ hv0 h4
    exact mul_right_cancel₀ hρ.ne' h5
  have hτ0 : τ 0 = f p := by
    apply hc.injective
    rw [hcτ 0 le_rfl, hf0]
    simp
  have hγ0 : f.symm (τ 0) = p := by rw [hτ0, f.left_inv hpf]
  have hγY : ∀ s ∈ Icc (0 : ℝ) 1, f.symm (τ s) ∈ Y := fun s hs => by
    rw [hY _ (hτ s hs).2.2.1, (hτ s hs).2.2.2, hcτ s hs.1]
    exact ⟨v, Finset.mem_singleton_self v, s * ρ, mul_nonneg hs.1 hρ.le, rfl⟩
  obtain ⟨u, e', hu, -, huP, hpe', he'0, hiff⟩ := exists_chart_add_arc hc (Y := Y) e hpe he0 hX
    (γ := fun s => f.symm (τ s))
    (f.continuousOn_symm.comp hτc.continuousOn fun s hs => (hτ s hs).1) hτinj hγ0
    (fun s hs => (hτ s hs).2.1.1)
    (fun s hs hsX => by
      have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
      have hsp : f.symm (τ s) = p := hXY ⟨⟨hsX, hγY s hs'⟩, (hτ s hs').2.1.2⟩
      exact hs.1.ne' (hτinj s hs' 0 (left_mem_Icc.2 zero_le_one) (hsp.trans hγ0.symm)))
    hγY (f.isOpen_inter_preimage (isOpen_ball.preimage hc.continuous))
    (N₀ := f.source ∩ f ⁻¹' (c ⁻¹' ball 0 ρ))
    ⟨hpf, by
      show c (f p) ∈ ball 0 ρ
      rw [hf0]
      exact mem_ball_self hρ⟩
    (by
      rintro x ⟨hxY, hxf, hxρ⟩
      obtain ⟨w, hw, t, ht, hft⟩ := (hY x hxf).1 hxY
      rw [Finset.mem_singleton] at hw
      subst hw
      have htρ : t < ρ := by
        have h1 : ‖c (f x)‖ < ρ := mem_ball_zero_iff.1 hxρ
        rwa [hft, norm_mul, hv, mul_one, Complex.norm_real, Real.norm_of_nonneg ht] at h1
      have hs : t / ρ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht hρ.le, (div_le_one hρ).2 htρ.le⟩
      have hτx : τ (t / ρ) = f x := by
        apply hc.injective
        rw [hcτ _ hs.1, hft, div_mul_cancel₀ t hρ.ne']
      refine ⟨t / ρ, hs, ?_⟩
      show f.symm (τ (t / ρ)) = x
      rw [hτx, f.left_inv hxf])
    (fun s hs => by
      have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
      refine hP _ ⟨(hτ s hs').2.1.1, (hτ s hs').2.2.1⟩ ?_
      rw [(hτ s hs').2.2.2, hcτ s hs.1.le]
      exact hPv _ (mul_pos hs.1 hρ))
    hstr
  exact ⟨u, e', hu, huP, hpe', he'0, fun x hx => or_congr (hiff x hx).1 (hiff x hx).2⟩

/-! ### Finitely many rays -/

/-- The star on a set of directions with one more direction. -/
theorem mem_star_insert [DecidableEq ℂ] {u : ℂ} {D : Finset ℂ} {z : ℂ} :
    z ∈ star (insert u D) ↔ z ∈ star {u} ∨ z ∈ star D := by
  rw [Finset.insert_eq, star_union]
  rfl

/-- The ray of a direction of a star lies on the star. -/
theorem mem_star_of_mem_star_singleton {D : Finset ℂ} {v : ℂ} (hv : v ∈ D) {z : ℂ}
    (hz : z ∈ star {v}) : z ∈ star D := by
  obtain ⟨w, hw, t, ht, rfl⟩ := hz
  rw [Finset.mem_singleton] at hw
  subst hw
  exact ⟨w, hv, t, ht, rfl⟩

/-- A star with unit directions meets the ray of another unit direction in the origin only. -/
theorem eq_zero_of_mem_star_of_mem_star_singleton {D : Finset ℂ} (hD : ∀ u ∈ D, ‖u‖ = 1) {v : ℂ}
    (hv : ‖v‖ = 1) (hvD : v ∉ D) {z : ℂ} (h₁ : z ∈ star D) (h₂ : z ∈ star {v}) : z = 0 := by
  obtain ⟨u, hu, t, ht, rfl⟩ := h₁
  obtain ⟨w, hw, s, hs, h⟩ := h₂
  rw [Finset.mem_singleton] at hw
  subst hw
  have hts : t = s := by
    have h' := congrArg norm h
    rwa [norm_mul, norm_mul, hD u hu, hv, mul_one, mul_one, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg ht, Real.norm_of_nonneg hs] at h'
  by_cases ht0 : t = 0
  · rw [ht0]
    simp
  · exfalso
    rw [← hts] at h
    exact hvD (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ht0) h ▸ hu)

/-- **Finitely many more rays in a star chart.**  Let `e` and `f` be charts of `S` at `p` with
values in a metric space `T` that embeds isometrically in the plane by `c`, both sending `p` to
the origin.  Let `X` be the star of `D` in the chart `e` and `L` the star of `E` in the chart
`f`, with `p` the only common point of `X` and `L` near `p`.  Under the hypotheses of
`exists_chart_union_ray` for the rays of `E`, one after the other, the union `X ∪ L` is a star
at `p` in some chart, on the source of `f`, with directions that contain those of `D`. -/
theorem exists_chart_union_star {T : Type*} [MetricSpace T] {c : T → ℂ} (hc : Isometry c)
    {ℓ : ℂ → T} (hℓ : Continuous ℓ) {P : ℂ → Prop} {X L : Set S} {p : S} {D E : Finset ℂ}
    (hD : ∀ u ∈ D, ‖u‖ = 1 ∧ ∃ s : ℝ, 0 < s ∧ P (s * u)) (hE : ∀ v ∈ E, ‖v‖ = 1)
    (hEℓ : ∀ v ∈ E, ∀ s : ℝ, 0 ≤ s → c (ℓ (s * v)) = s * v)
    (hEP : ∀ v ∈ E, ∀ s : ℝ, 0 < s → P (s * v))
    (e f : OpenPartialHomeomorph S T) (hpe : p ∈ e.source) (hpf : p ∈ f.source)
    (he0 : c (e p) = 0) (hf0 : c (f p) = 0)
    (hX : ∀ x ∈ e.source, (x ∈ X ↔ c (e x) ∈ star D))
    (hL : ∀ x ∈ f.source, (x ∈ L ↔ c (f x) ∈ star E))
    {U : Set S} (hU : U ∈ 𝓝 p) (hXL : X ∩ L ∩ U ⊆ {p})
    (hP : ∀ e' : OpenPartialHomeomorph S T, ∀ x ∈ e'.source ∩ f.source,
      P (c (f x)) → P (c (e' x)))
    (hstr : ∀ D' : Finset ℂ, (∀ u ∈ D', ‖u‖ = 1 ∧ ∃ s : ℝ, 0 < s ∧ P (s * u)) →
      ∀ (R : ℝ) (Γ : Set ℂ) (a : ℂ), 0 < R → Jordan.IsArc Γ 0 a → ‖a‖ = R →
      Γ ⊆ ball 0 R ∪ {a} → Γ ∩ star D' ⊆ {0} → (∀ z ∈ Γ, z ≠ 0 → P z) →
      ∃ (G : ℂ ≃ₜ ℂ) (Gt : T ≃ₜ T), (∀ t, c (Gt t) = G (c t)) ∧ G 0 = 0 ∧
        (∀ z, R ≤ ‖z‖ → G z = z) ∧ (∀ z, ‖z‖ < R → (G z ∈ star D' ↔ z ∈ star D')) ∧
        ∀ z, G z ∈ segment ℝ 0 a ↔ z ∈ Γ) :
    ∃ (D' : Finset ℂ) (e' : OpenPartialHomeomorph S T), D ⊆ D' ∧
      (∀ u ∈ D', ‖u‖ = 1 ∧ ∃ s : ℝ, 0 < s ∧ P (s * u)) ∧ p ∈ e'.source ∧ c (e' p) = 0 ∧
      ∀ x ∈ e'.source ∩ f.source, (x ∈ X ∪ L ↔ c (e' x) ∈ star D') := by
  classical
  -- the rays of `E` are added one at a time
  have key : ∀ E' : Finset ℂ, E' ⊆ E → ∃ (D' : Finset ℂ) (e' : OpenPartialHomeomorph S T),
      D ⊆ D' ∧ (∀ u ∈ D', ‖u‖ = 1 ∧ ∃ s : ℝ, 0 < s ∧ P (s * u)) ∧ p ∈ e'.source ∧
      c (e' p) = 0 ∧ ∀ x ∈ e'.source,
        (x ∈ X ∪ (f.source ∩ f ⁻¹' (c ⁻¹' star E')) ↔ c (e' x) ∈ star D') := by
    intro E'
    induction E' using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨D, e, Finset.Subset.refl D, hD, hpe, he0, fun x hx => ?_⟩
      rw [← hX x hx]
      constructor
      · rintro (h | ⟨-, u, hu, -⟩)
        · exact h
        · exact absurd hu (Finset.notMem_empty u)
      · exact Or.inl
    | insert v E' hvE' ih =>
      intro hsub
      obtain ⟨D', e', hDD', hD', hpe', he'0, hiff⟩ :=
        ih ((Finset.subset_insert v E').trans hsub)
      have hvE : v ∈ E := hsub (Finset.mem_insert_self v E')
      have hE'E : E' ⊆ E := (Finset.subset_insert v E').trans hsub
      have hmeet : (X ∪ (f.source ∩ f ⁻¹' (c ⁻¹' star E'))) ∩
          (f.source ∩ f ⁻¹' (c ⁻¹' star {v})) ∩ U ⊆ {p} := by
        rintro x ⟨⟨hx | hx, hxf, hxv⟩, hxU⟩
        · exact hXL ⟨⟨hx, (hL x hxf).2 (mem_star_of_mem_star_singleton hvE hxv)⟩, hxU⟩
        · have h0 : c (f x) = 0 := eq_zero_of_mem_star_of_mem_star_singleton
            (fun u hu => hE u (hE'E hu)) (hE v hvE) hvE' hx.2 hxv
          exact f.injOn hxf hpf (hc.injective (h0.trans hf0.symm))
      obtain ⟨u, e'', hu, huP, hpe'', he''0, hiff'⟩ := exists_chart_union_ray hc hℓ
        (Y := f.source ∩ f ⁻¹' (c ⁻¹' star {v})) (hE v hvE) (hEℓ v hvE) e' f hpe' hpf he'0 hf0
        hiff (fun x hx => ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩) hU hmeet (hEP v hvE) (hP e')
        (hstr D' hD')
      refine ⟨insert u D', e'', hDD'.trans (Finset.subset_insert u D'), fun w hw => ?_, hpe'',
        he''0, fun x hx => ?_⟩
      · rcases Finset.mem_insert.1 hw with rfl | hw
        · exact ⟨hu, huP⟩
        · exact hD' w hw
      · rw [mem_star_insert, or_comm, ← hiff' x hx]
        constructor
        · rintro (h | ⟨hxf, hxv⟩)
          · exact Or.inl (Or.inl h)
          · rcases mem_star_insert.1 hxv with h | h
            · exact Or.inr ⟨hxf, h⟩
            · exact Or.inl (Or.inr ⟨hxf, h⟩)
        · rintro ((h | ⟨hxf, hxv⟩) | ⟨hxf, hxv⟩)
          · exact Or.inl h
          · exact Or.inr ⟨hxf, mem_star_insert.2 (Or.inr hxv)⟩
          · exact Or.inr ⟨hxf, mem_star_insert.2 (Or.inl hxv)⟩
  obtain ⟨D', e', hDD', hD', hpe', he'0, hiff⟩ := key E (Finset.Subset.refl E)
  refine ⟨D', e', hDD', hD', hpe', he'0, fun x hx => ?_⟩
  rw [← hiff x hx.1]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨hx.2, (hL x hx.2).1 h⟩
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ((hL x hx.2).2 h.2)

end MarkedSurface
