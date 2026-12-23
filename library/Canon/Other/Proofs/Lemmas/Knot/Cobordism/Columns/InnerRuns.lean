import Canon.Other.Proofs.Knot.Cobordism.Elementary
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.Runs

/-!
# Runs over a disc outside which the slices rest

If the slices of a sweep rest outside an open disc and cross its rim transversally, then the
points over the rim stay on their components and the same pairs of them are joined by runs
through the disc at all times, whatever happens over the disc.

## Main results

* `LinkCobordism.Sweep.mem_range_final`: a point of all slices stays on its component;
* `LinkCobordism.Sweep.runsThrough_iff`: runs through the disc join the same points at both ends.
-/

noncomputable section

open Set Filter Function
open scoped Topology

namespace Canon

/-- A change of numbering and of parameters that keeps the directions keeps the runs. -/
theorem Link.RunsThrough.reparam {L L' : Link} {U : Set (ℝ × ℝ)}
    {x y : EuclideanSpace ℝ (Fin 3)} (h : L.RunsThrough U x y)
    (e : Fin L.numComponents → Fin L'.numComponents) (θ : Fin L.numComponents → ℝ ≃o ℝ)
    (he : ∀ i s, L'.curve (e i) (θ i s) = L.curve i s) : L'.RunsThrough U x y := by
  obtain ⟨i, s, δ, hδ, rfl, rfl, h₁, h₂, h₃⟩ := h
  have hsh : ∀ u, L'.shadow (e i) (θ i u) = L.shadow i u := fun u =>
    congrArg (fun z : EuclideanSpace ℝ (Fin 3) => ((z 0, z 1) : ℝ × ℝ)) (he i u)
  refine ⟨e i, θ i s, θ i (s + δ) - θ i s,
    sub_pos.2 ((θ i).strictMono (lt_add_of_pos_right s hδ)), he i s, ?_, hsh s ▸ h₁, ?_,
    fun u hu => ?_⟩
  · rw [add_sub_cancel]
    exact he i _
  · rw [add_sub_cancel, hsh]
    exact h₂
  · rw [add_sub_cancel] at hu
    obtain ⟨v, rfl⟩ := (θ i).surjective u
    rw [hsh]
    exact h₃ v ⟨(θ i).lt_iff_lt.1 hu.1, (θ i).lt_iff_lt.1 hu.2⟩

namespace LinkCobordism.Sweep

variable {L₀ L₁ L L' : Link} {T : LinkCobordism L₀ L₁} {a b τ₀ : ℝ} (γ : T.Sweep a b L L')
  {x y : EuclideanSpace ℝ (Fin 3)} {c : ℝ × ℝ} {r : ℝ}

/-- A point of all slices has parameters that depend continuously on the time. -/
theorem exists_param (hτ₀ : τ₀ ∈ Icc a b) (hmem : ∀ τ ∈ Icc a b, x ∈ (γ.link τ).image)
    {i : Fin L.numComponents} {s : ℝ}
    (hs : (γ.link τ₀).curve (γ.component τ₀ i) s = x) :
    ∃ σ : ℝ → ℝ, Tendsto σ (𝓝[Icc a b] τ₀) (𝓝 s) ∧
      ∀ᶠ τ in 𝓝[Icc a b] τ₀, (γ.link τ).curve (γ.component τ i) (σ τ) = x := by
  classical
  have havoid : ∀ (j : Fin L.numComponents) (K : Set ℝ), IsCompact K →
      (∀ u ∈ K, (γ.link τ₀).curve (γ.component τ₀ j) u ≠ x) →
      ∀ᶠ τ in 𝓝[Icc a b] τ₀, ∀ u ∈ K, (γ.link τ).curve (γ.component τ j) u ≠ x := by
    intro j K hK h
    have key := hK.eventually_forall_of_forall_eventually
      (P := fun τ u => τ ∈ Icc a b → (γ.link τ).curve (γ.component τ j) u ≠ x) (x₀ := τ₀)
      fun u hu => (eventually_nhdsWithin_iff.1 ((γ.continuousOn j (τ₀, u) ⟨hτ₀, mem_univ u⟩)
        (isOpen_ne.mem_nhds (h u hu)))).mono fun p hp hpτ => hp ⟨hpτ, mem_univ _⟩
    exact eventually_nhdsWithin_iff.2 (key.mono fun τ h hτ u hu => h u hu hτ)
  have hothers : ∀ᶠ τ in 𝓝[Icc a b] τ₀, ∀ j, j ≠ i → ∀ u ∈ Icc (0 : ℝ) 1,
      (γ.link τ).curve (γ.component τ j) u ≠ x := by
    refine eventually_all.2 fun j => ?_
    by_cases hj : j = i
    · exact Eventually.of_forall fun τ h => absurd hj h
    refine (havoid j _ isCompact_Icc fun u _ e => hj ?_).mono fun τ h _ => h
    exact (γ.component τ₀).injective ((γ.link τ₀).eq_imp _ _ _ _ (e.trans hs.symm)).1
  have hex : ∀ᶠ τ in 𝓝[Icc a b] τ₀, ∃ v ∈ Icc (s - 1 / 2) (s + 1 / 2),
      (γ.link τ).curve (γ.component τ i) v = x := by
    filter_upwards [hothers, self_mem_nhdsWithin] with τ hne hτ
    obtain ⟨j', u, hu⟩ := mem_iUnion.1 (hmem τ hτ)
    obtain ⟨j, rfl⟩ := (γ.component τ).surjective j'
    obtain rfl : j = i := by
      by_contra hji
      refine hne j hji (Int.fract u) ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩ ?_
      rw [Int.fract, sub_eq_add_neg, ← Int.cast_neg, (γ.link τ).curve_add_int]
      exact hu
    refine ⟨u + ((-⌊u - s + 1 / 2⌋ : ℤ) : ℝ), ⟨?_, ?_⟩, by rw [(γ.link τ).curve_add_int]; exact hu⟩
    all_goals
      push_cast
      linarith [Int.floor_le (u - s + 1 / 2), Int.lt_floor_add_one (u - s + 1 / 2)]
  refine ⟨fun τ => if h : ∃ v ∈ Icc (s - 1 / 2) (s + 1 / 2),
    (γ.link τ).curve (γ.component τ i) v = x then h.choose else s, ?_, ?_⟩
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hK : ∀ u ∈ Icc (s - 1 / 2) (s + 1 / 2) \ Metric.ball s ε,
        (γ.link τ₀).curve (γ.component τ₀ i) u ≠ x := fun u hu e => hu.2 <| by
      obtain ⟨-, n, hn⟩ := (γ.link τ₀).eq_imp _ _ _ _ (e.trans hs.symm)
      have h₁ : ((-1 : ℤ) : ℝ) < n := by push_cast; linarith [hu.1.1, hu.1.2]
      have h₂ : (n : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hu.1.1, hu.1.2]
      rw [Int.cast_lt] at h₁ h₂
      obtain rfl : n = 0 := by omega
      obtain rfl : u = s := by push_cast at hn; linarith
      exact Metric.mem_ball_self hε
    filter_upwards [hex, havoid i _ (isCompact_Icc.diff Metric.isOpen_ball) hK] with τ h hno
    rw [dif_pos h]
    by_contra hfar
    exact hno _ ⟨h.choose_spec.1, hfar⟩ h.choose_spec.2
  · filter_upwards [hex] with τ h
    rw [dif_pos h]
    exact h.choose_spec.2

/-- A point of all slices stays on its component. -/
theorem mem_range_iff (hmem : ∀ τ ∈ Icc a b, x ∈ (γ.link τ).image) {τ : ℝ} (hτ : τ ∈ Icc a b)
    (i : Fin L.numComponents) :
    x ∈ range ((γ.link τ).curve (γ.component τ i)) ↔ x ∈ range (L.curve i) := by
  have key := isPreconnected_Icc.induction₂
    (fun p q => ∀ i, x ∈ range ((γ.link p).curve (γ.component p i)) ↔
      x ∈ range ((γ.link q).curve (γ.component q i)))
    (fun p hp => ?_) (fun _ _ _ _ _ _ h h' i => (h i).trans (h' i))
    (fun _ _ _ _ h i => (h i).symm) hτ (left_mem_Icc.2 γ.le) i
  · rwa [show (γ.link a).curve (γ.component a i) = L.curve i from funext (γ.start_eq i)] at key
  obtain ⟨j', s, hs⟩ := mem_iUnion.1 (hmem p hp)
  obtain ⟨j, rfl⟩ := (γ.component p).surjective j'
  obtain ⟨σ, -, hσ⟩ := γ.exists_param hp hmem hs
  filter_upwards [hσ] with q hq k
  have honly : ∀ {p : ℝ} {v : ℝ}, (γ.link p).curve (γ.component p j) v = x →
      (x ∈ range ((γ.link p).curve (γ.component p k)) ↔ k = j) := fun {p v} hv =>
    ⟨fun ⟨u, hu⟩ => (γ.component p).injective ((γ.link p).eq_imp _ _ _ _ (hu.trans hv.symm)).1,
      fun e => e ▸ ⟨v, hv⟩⟩
  exact (honly hs).trans (honly hq).symm

/-- A point of all slices stays on its component to the end. -/
theorem mem_range_final (hmem : ∀ τ ∈ Icc a b, x ∈ (γ.link τ).image)
    (i : Fin L.numComponents) :
    x ∈ range (L'.curve (γ.final i)) ↔ x ∈ range (L.curve i) := by
  obtain ⟨θ, hθ⟩ := γ.final_eq i
  refine Iff.trans ?_ (γ.mem_range_iff hmem (right_mem_Icc.2 γ.le) i)
  rw [← funext (f := fun s => L'.curve (γ.final i) (θ.toFun s)) hθ]
  exact (Set.ext_iff.1 (θ.surjective.range_comp (L'.curve (γ.final i))) x).symm

variable (hrest : ∀ τ ∈ Icc a b, ∀ z, ((z 0, z 1) : ℝ × ℝ) ∉ openRoundDisc c r →
    (z ∈ (γ.link τ).image ↔ z ∈ L.image))

/-- The square of the distance of a slice from the axis of a disc. -/
private def sqDist (c : ℝ × ℝ) (i : Fin L.numComponents) (p : ℝ × ℝ) : ℝ :=
  ((γ.link p.1).curve (γ.component p.1 i) p.2 0 - c.1) ^ 2 +
    ((γ.link p.1).curve (γ.component p.1 i) p.2 1 - c.2) ^ 2

private theorem continuousOn_sqDist (i : Fin L.numComponents) :
    ContinuousOn (γ.sqDist c i) (Icc a b ×ˢ univ) :=
  (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn
      (γ.continuousOn i)).sub continuousOn_const).pow 2 |>.add
    ((((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp_continuousOn
      (γ.continuousOn i)).sub continuousOn_const).pow 2)

private theorem hasDerivAt_sqDist (τ s : ℝ) (i : Fin L.numComponents) :
    HasDerivAt (fun u => γ.sqDist c i (τ, u))
      (2 * ((γ.link τ).curve (γ.component τ i) s 0 - c.1) *
          deriv ((γ.link τ).curve (γ.component τ i)) s 0 +
        2 * ((γ.link τ).curve (γ.component τ i) s 1 - c.2) *
          deriv ((γ.link τ).curve (γ.component τ i)) s 1) s := by
  have hd := (((γ.link τ).smooth (γ.component τ i)).differentiable (by simp) s).hasDerivAt
  have h₀ := (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt s hd
    ).sub_const c.1).pow 2
  have h₁ := (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt s hd
    ).sub_const c.2).pow 2
  simpa [sqDist] using h₀.fun_add h₁

private theorem shadow_mem_iff (τ s : ℝ) (i : Fin L.numComponents) :
    (γ.link τ).shadow (γ.component τ i) s ∈ openRoundDisc c r ↔
      γ.sqDist c i (τ, s) < r ^ 2 :=
  Iff.rfl

include hrest in
/-- A run through the disc is there at times close by, the rim being crossed transversally. -/
private theorem eventually_runsThrough
    (htrans : ∀ i s, (((γ.link τ₀).shadow i s).1 - c.1) ^ 2 +
      (((γ.link τ₀).shadow i s).2 - c.2) ^ 2 = r ^ 2 →
        (γ.link τ₀).radialSpeed c i s ≠ 0)
    (hτ₀ : τ₀ ∈ Icc a b) (h : (γ.link τ₀).RunsThrough (openRoundDisc c r) x y) :
    ∀ᶠ τ in 𝓝[Icc a b] τ₀, (γ.link τ).RunsThrough (openRoundDisc c r) x y := by
  obtain ⟨i', s, δ, hδ, hx, hy, hsU, heU, hin⟩ := h
  obtain ⟨i, rfl⟩ := (γ.component τ₀).surjective i'
  set g := γ.sqDist c i with hg
  have hmem : ∀ u, (γ.link τ₀).shadow (γ.component τ₀ i) u ∉ openRoundDisc c r → ∀ τ ∈ Icc a b,
      (γ.link τ₀).curve (γ.component τ₀ i) u ∈ (γ.link τ).image := fun u hu τ hτ =>
    (hrest τ hτ _ hu).2 ((hrest τ₀ hτ₀ _ hu).1 (mem_iUnion.2 ⟨_, u, rfl⟩))
  obtain ⟨σ, hσ, hσx⟩ := γ.exists_param hτ₀ (fun τ hτ => hx ▸ hmem s hsU τ hτ) hx
  obtain ⟨ρ, hρ, hρy⟩ := γ.exists_param hτ₀ (fun τ hτ => hy ▸ hmem _ heU τ hτ) hy
  -- the two ends are on the rim
  have hgc : ∀ τ ∈ Icc a b, Continuous fun u => g (τ, u) := fun τ hτ =>
    continuous_iff_continuousAt.2 fun u => (γ.hasDerivAt_sqDist τ u i).continuousAt
  have hle : ∀ u ∈ Icc s (s + δ), g (τ₀, u) ≤ r ^ 2 := fun u hu => by
    refine le_on_closure (f := fun u => g (τ₀, u)) (g := fun _ => r ^ 2)
      (fun v hv => le_of_lt (hin v hv)) (hgc τ₀ hτ₀).continuousOn continuousOn_const ?_
    rwa [closure_Ioo (lt_add_of_pos_right s hδ).ne]
  have hgs : g (τ₀, s) = r ^ 2 :=
    le_antisymm (hle s (left_mem_Icc.2 (by linarith))) (not_lt.1 hsU)
  have hge : g (τ₀, s + δ) = r ^ 2 :=
    le_antisymm (hle _ (right_mem_Icc.2 (by linarith))) (not_lt.1 heU)
  set dg : ℝ × ℝ → ℝ := fun p => 2 * ((γ.link p.1).curve (γ.component p.1 i) p.2 0 - c.1) *
      deriv ((γ.link p.1).curve (γ.component p.1 i)) p.2 0 +
    2 * ((γ.link p.1).curve (γ.component p.1 i) p.2 1 - c.2) *
      deriv ((γ.link p.1).curve (γ.component p.1 i)) p.2 1 with hdgdef
  have hdgc : ContinuousOn dg (Icc a b ×ˢ univ) := by
    have hp := fun k : Fin 3 => (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
    exact ((((hp 0).comp_continuousOn (γ.continuousOn i)).sub continuousOn_const).const_smul
      (2 : ℝ) |>.mul ((hp 0).comp_continuousOn (γ.continuousOn_deriv i))).add
      ((((hp 1).comp_continuousOn (γ.continuousOn i)).sub continuousOn_const).const_smul
      (2 : ℝ) |>.mul ((hp 1).comp_continuousOn (γ.continuousOn_deriv i)))
  have hne : ∀ u, g (τ₀, u) = r ^ 2 → dg (τ₀, u) ≠ 0 := fun u hu h0 => by
    refine htrans (γ.component τ₀ i) u hu ?_
    have hd := (((γ.link τ₀).smooth (γ.component τ₀ i)).differentiable (by simp) u).hasDerivAt
    have e : deriv ((γ.link τ₀).shadow (γ.component τ₀ i)) u =
        (deriv ((γ.link τ₀).curve (γ.component τ₀ i)) u 0,
          deriv ((γ.link τ₀).curve (γ.component τ₀ i)) u 1) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt u hd).prodMk
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt u hd)).deriv
    simp only [Link.radialSpeed, e, Link.shadow]
    simp only [hdgdef] at h0
    linarith
  have hsneg : dg (τ₀, s) < 0 := (hne s hgs).lt_or_gt.resolve_right fun hpos => by
    obtain ⟨u, hu₁, hu₂⟩ := ((((hasDerivAt_iff_tendsto_slope.1
      (γ.hasDerivAt_sqDist τ₀ s i)).mono_left (nhdsGT_le_nhdsNE s)).eventually
        (eventually_gt_nhds hpos)).and (Ioo_mem_nhdsGT (lt_add_of_pos_right s hδ))).exists
    rw [slope_def_field] at hu₁
    have hlt : g (τ₀, u) < r ^ 2 := hin u hu₂
    exact absurd hu₁ (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hlt.le.trans hgs.ge))
      (sub_nonneg.2 hu₂.1.le)))
  have hepos : 0 < dg (τ₀, s + δ) := (hne _ hge).lt_or_gt.resolve_left fun hneg => by
    obtain ⟨u, hu₁, hu₂⟩ := ((((hasDerivAt_iff_tendsto_slope.1
      (γ.hasDerivAt_sqDist τ₀ (s + δ) i)).mono_left (nhdsLT_le_nhdsNE _)).eventually
        (eventually_lt_nhds hneg)).and (Ioo_mem_nhdsLT (lt_add_of_pos_right s hδ))).exists
    rw [slope_def_field] at hu₁
    have hlt : g (τ₀, u) < r ^ 2 := hin u hu₂
    exact absurd hu₁ (not_lt.2 (div_nonneg_of_nonpos (sub_nonpos.2 (hlt.le.trans hge.ge))
      (sub_nonpos.2 hu₂.2.le)))
  -- monotone near the ends, inside in between
  have hnear : ∀ u, ∀ S ∈ 𝓝 (dg (τ₀, u)), ∃ ε > 0, ∀ᶠ τ in 𝓝[Icc a b] τ₀,
      ∀ v ∈ Metric.ball u ε, dg (τ, v) ∈ S := fun u S hS => by
    have h := (hdgc (τ₀, u) ⟨hτ₀, mem_univ u⟩).eventually hS
    rw [nhdsWithin_prod_eq, nhdsWithin_univ] at h
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 h
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hQ
    exact ⟨ε, hε, hP.mono fun τ hτ v hv => hPQ hτ (hball v hv)⟩
  obtain ⟨ε₁, hε₁, h₁⟩ := hnear s _ (Iio_mem_nhds hsneg)
  obtain ⟨ε₂, hε₂, h₂⟩ := hnear (s + δ) _ (Ioi_mem_nhds hepos)
  obtain ⟨η, hη, hη₁, hη₂, hηδ⟩ : ∃ η > 0, η < ε₁ ∧ η < ε₂ ∧ η < δ / 2 :=
    ⟨min (min ε₁ ε₂) (δ / 2) / 2, by positivity,
      by linarith [min_le_left (min ε₁ ε₂) (δ / 2), min_le_left ε₁ ε₂],
      by linarith [min_le_left (min ε₁ ε₂) (δ / 2), min_le_right ε₁ ε₂],
      by linarith [min_le_right (min ε₁ ε₂) (δ / 2)]⟩
  have hmid : ∀ᶠ τ in 𝓝[Icc a b] τ₀, ∀ u ∈ Icc (s + η) (s + δ - η), g (τ, u) < r ^ 2 := by
    have key := (isCompact_Icc (a := s + η) (b := s + δ - η)).eventually_forall_of_forall_eventually
      (P := fun τ u => τ ∈ Icc a b → g (τ, u) < r ^ 2) (x₀ := τ₀)
      fun u hu => (eventually_nhdsWithin_iff.1 ((γ.continuousOn_sqDist i (τ₀, u)
        ⟨hτ₀, mem_univ u⟩).eventually (Iio_mem_nhds (hin u ⟨by linarith [hu.1],
          by linarith [hu.2]⟩)))).mono fun p hp hpτ => hp ⟨hpτ, mem_univ _⟩
    exact eventually_nhdsWithin_iff.2 (key.mono fun τ h hτ u hu => h u hu hτ)
  filter_upwards [hσx, hρy, hσ.eventually (Ioo_mem_nhds (by linarith : s - η < s)
      (by linarith : s < s + η)), hρ.eventually (Ioo_mem_nhds (by linarith : s + δ - η < s + δ)
      (by linarith : s + δ < s + δ + η)), h₁, h₂, hmid, self_mem_nhdsWithin]
    with τ hσx hρy hσ hρ h₁ h₂ hmid hτ
  have hgx : g (τ, σ τ) = r ^ 2 := by
    rw [← hgs]
    simp only [hg, sqDist, hσx, hx]
  have hgy : g (τ, ρ τ) = r ^ 2 := by
    rw [← hge]
    simp only [hg, sqDist, hρy, hy]
  refine ⟨γ.component τ i, σ τ, ρ τ - σ τ, by linarith [hσ.2, hρ.1], hσx,
    by rw [add_sub_cancel]; exact hρy, fun hlt => hlt.ne hgx, fun hlt => ?_, fun u hu => ?_⟩
  · rw [add_sub_cancel] at hlt
    exact hlt.ne hgy
  rw [add_sub_cancel] at hu
  rw [shadow_mem_iff]
  by_cases hu₁ : u < s + η
  · rw [← hgx]
    refine strictAntiOn_of_deriv_neg (convex_Icc (s - η) (s + η)) (hgc τ hτ).continuousOn
      (fun v hv => ?_) ⟨hσ.1.le, hσ.2.le⟩ ⟨by linarith [hσ.1, hu.1], hu₁.le⟩ hu.1
    rw [interior_Icc] at hv
    rw [(γ.hasDerivAt_sqDist τ v i).deriv]
    exact h₁ v (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hv.1, hv.2])
  by_cases hu₂ : s + δ - η < u
  · rw [← hgy]
    refine strictMonoOn_of_deriv_pos (convex_Icc (s + δ - η) (s + δ + η)) (hgc τ hτ).continuousOn
      (fun v hv => ?_) ⟨hu₂.le, by linarith [hρ.2, hu.2]⟩ ⟨hρ.1.le, hρ.2.le⟩ hu.2
    rw [interior_Icc] at hv
    rw [(γ.hasDerivAt_sqDist τ v i).deriv]
    exact h₂ v (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hv.1, hv.2])
  exact hmid u ⟨not_lt.1 hu₁, not_lt.1 hu₂⟩

include hrest in
/-- Runs through the disc at times converging to one give a run at that time. -/
private theorem runsThrough_of_frequently (hτ₀ : τ₀ ∈ Icc a b) (hxy : x ≠ y)
    (h : ∃ᶠ τ in 𝓝[Icc a b] τ₀, (γ.link τ).RunsThrough (openRoundDisc c r) x y) :
    (γ.link τ₀).RunsThrough (openRoundDisc c r) x y := by
  obtain ⟨τ₁, ⟨i₁, s₁, δ₁, -, hx₁, hy₁, hsU, heU, -⟩, hτ₁⟩ :=
    (h.and_eventually self_mem_nhdsWithin).exists
  have hxU : ((x 0, x 1) : ℝ × ℝ) ∉ openRoundDisc c r := hx₁ ▸ hsU
  have hyU : ((y 0, y 1) : ℝ × ℝ) ∉ openRoundDisc c r := hy₁ ▸ heU
  have hall : ∀ z, ((z 0, z 1) : ℝ × ℝ) ∉ openRoundDisc c r → ∀ τ' ∈ Icc a b,
      z ∈ (γ.link τ').image → ∀ τ ∈ Icc a b, z ∈ (γ.link τ).image := fun z hz τ' hτ' hzτ' τ hτ =>
    (hrest τ hτ z hz).2 ((hrest τ' hτ' z hz).1 hzτ')
  have hxm := hall x hxU τ₁ hτ₁ (mem_iUnion.2 ⟨i₁, s₁, hx₁⟩)
  have hym := hall y hyU τ₁ hτ₁ (mem_iUnion.2 ⟨i₁, s₁ + δ₁, hy₁⟩)
  obtain ⟨i', s, hs⟩ := mem_iUnion.1 (hxm τ₀ hτ₀)
  obtain ⟨i, rfl⟩ := (γ.component τ₀).surjective i'
  obtain ⟨j', t', ht'⟩ := mem_iUnion.1 (hym τ₀ hτ₀)
  obtain ⟨j, rfl⟩ := (γ.component τ₀).surjective j'
  obtain ⟨σ, hσ, hσx⟩ := γ.exists_param hτ₀ hxm hs
  -- the second point is on the same component
  obtain rfl : i = j := by
    obtain ⟨ρ, -, hρy⟩ := γ.exists_param hτ₀ hym ht'
    obtain ⟨τ, ⟨k, u, d, -, hxk, hyk, -⟩, hτx, hτy⟩ :=
      (h.and_eventually (hσx.and hρy)).exists
    exact (γ.component τ).injective
      ((((γ.link τ).eq_imp _ _ _ _ (hτx.trans hxk.symm)).1).trans
        ((γ.link τ).eq_imp _ _ _ _ (hτy.trans hyk.symm)).1.symm)
  set t : ℝ := t' + ((-⌊t' - s⌋ : ℤ) : ℝ) with ht
  have hty : (γ.link τ₀).curve (γ.component τ₀ i) t = y := by
    rw [ht, (γ.link τ₀).curve_add_int]
    exact ht'
  have hts : s < t ∧ t < s + 1 := by
    have h₁ := Int.floor_le (t' - s)
    have h₂ := Int.lt_floor_add_one (t' - s)
    have h₃ : t ≠ s := fun e => hxy (by rw [← hs, ← e, hty])
    simp only [ht, Int.cast_neg] at h₃ ⊢
    exact ⟨lt_of_le_of_ne (by linarith) h₃.symm, by linarith⟩
  obtain ⟨ρ, hρ, hρy⟩ := γ.exists_param hτ₀ hym hty
  -- nearby runs are those between these parameters
  have hrun : ∃ᶠ τ in 𝓝[Icc a b] τ₀, ∀ u ∈ Ioo (σ τ) (ρ τ),
      (γ.link τ).shadow (γ.component τ i) u ∈ openRoundDisc c r := by
    refine (h.and_eventually ((hσx.and hρy).and
      ((hρ.sub hσ).eventually (Ioo_mem_nhds (sub_pos.2 hts.1)
        (show t - s < 1 by linarith [hts.2]))))).mono ?_
    rintro τ ⟨⟨k, v, d, hd, hxk, hyk, hvU, -, hin⟩, ⟨hτx, hτy⟩, hgap⟩
    obtain ⟨hk, n, hn⟩ := (γ.link τ).eq_imp _ _ _ _ (hxk.trans hτx.symm)
    subst hk
    obtain ⟨-, m, hm⟩ := (γ.link τ).eq_imp _ _ _ _ (hyk.trans hτy.symm)
    have hd₁ : d ≤ 1 := by
      by_contra hlt
      refine hvU ?_
      rw [← (γ.link τ).shadow_add_int _ v 1]
      exact hin _ ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hdiff : ((m - n : ℤ) : ℝ) = (ρ τ - σ τ) - d := by push_cast; linarith
    obtain ⟨hg₁, hg₂⟩ := hgap
    have h₁ : ((-1 : ℤ) : ℝ) < ((m - n : ℤ) : ℝ) := by push_cast at hdiff ⊢; linarith
    have h₂ : ((m - n : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast at hdiff ⊢; linarith
    rw [Int.cast_lt] at h₁ h₂
    obtain rfl : m = n := by omega
    intro u hu
    rw [show u = (u - (m : ℝ)) + (m : ℤ) by ring, (γ.link τ).shadow_add_int]
    refine hin _ ⟨?_, ?_⟩ <;> linarith [hu.1, hu.2]
  refine ⟨γ.component τ₀ i, s, t - s, sub_pos.2 hts.1, hs, by rw [add_sub_cancel]; exact hty,
    by rw [Link.shadow, hs]; exact hxU, by rw [add_sub_cancel, Link.shadow, hty]; exact hyU,
    fun u hu => ?_⟩
  rw [add_sub_cancel] at hu
  by_contra huU
  obtain ⟨ξ, hξ, hξu⟩ := γ.exists_param hτ₀ (hall _ huU τ₀ hτ₀ (mem_iUnion.2 ⟨_, u, rfl⟩))
    (rfl : (γ.link τ₀).curve (γ.component τ₀ i) u = _)
  obtain ⟨τ, hin, hξu, hlo, hhi⟩ := (hrun.and_eventually (hξu.and
    (((hξ.sub hσ).eventually (eventually_gt_nhds (sub_pos.2 hu.1))).and
      ((hρ.sub hξ).eventually (eventually_gt_nhds (sub_pos.2 hu.2)))))).exists
  have := hin (ξ τ) ⟨sub_pos.1 hlo, sub_pos.1 hhi⟩
  rw [Link.shadow, hξu] at this
  exact huU this

include hrest in
/-- Runs through a disc outside which the slices rest, with a transversal rim, join the same
points at all times of a sweep. -/
theorem runsThrough_link_iff
    (htrans : ∀ τ ∈ Icc a b, ∀ i s, (((γ.link τ).shadow i s).1 - c.1) ^ 2 +
      (((γ.link τ).shadow i s).2 - c.2) ^ 2 = r ^ 2 → (γ.link τ).radialSpeed c i s ≠ 0)
    (hxy : x ≠ y) {τ : ℝ} (hτ : τ ∈ Icc a b) :
    (γ.link τ).RunsThrough (openRoundDisc c r) x y ↔ L.RunsThrough (openRoundDisc c r) x y := by
  refine Iff.trans (isPreconnected_Icc.induction₂
    (fun p q => (γ.link p).RunsThrough (openRoundDisc c r) x y ↔
      (γ.link q).RunsThrough (openRoundDisc c r) x y)
    (fun p hp => ?_) (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm)
    hτ (left_mem_Icc.2 γ.le)) ⟨fun h => h.reparam (γ.component a).symm
      (fun _ => OrderIso.refl ℝ) fun i s => ?_, fun h => h.reparam (γ.component a)
      (fun _ => OrderIso.refl ℝ) fun i s => γ.start_eq i s⟩
  · by_cases h : (γ.link p).RunsThrough (openRoundDisc c r) x y
    · exact (γ.eventually_runsThrough hrest (htrans p hp) hp h).mono
        fun q hq => iff_of_true h hq
    · exact (not_frequently.1 fun hf => h (γ.runsThrough_of_frequently hrest hp hxy hf)).mono
        fun q hq => iff_of_false h hq
  · obtain ⟨i', rfl⟩ := (γ.component a).surjective i
    simp only [Equiv.symm_apply_apply, OrderIso.refl_apply]
    exact (γ.start_eq i' s).symm

include hrest in
/-- Runs through a disc outside which the slices rest, with a transversal rim, join the same
points at both ends of a sweep. -/
theorem runsThrough_iff
    (htrans : ∀ τ ∈ Icc a b, ∀ i s, (((γ.link τ).shadow i s).1 - c.1) ^ 2 +
      (((γ.link τ).shadow i s).2 - c.2) ^ 2 = r ^ 2 → (γ.link τ).radialSpeed c i s ≠ 0)
    (hxy : x ≠ y) :
    L'.RunsThrough (openRoundDisc c r) x y ↔ L.RunsThrough (openRoundDisc c r) x y := by
  choose θ hθ using γ.final_eq
  refine Iff.trans ⟨fun h => h.reparam (fun k => γ.component b (γ.final.symm k))
      (fun k => (θ (γ.final.symm k)).toOrderIso.symm) fun k s => ?_, fun h => h.reparam
      (fun k => γ.final ((γ.component b).symm k))
      (fun k => (θ ((γ.component b).symm k)).toOrderIso) fun k s => ?_⟩
    (γ.runsThrough_link_iff hrest htrans hxy (right_mem_Icc.2 γ.le))
  · obtain ⟨i, rfl⟩ := γ.final.surjective k
    simp only [Equiv.symm_apply_apply]
    rw [← hθ, CircleReparam.toFun_symm]
  · obtain ⟨i, rfl⟩ := (γ.component b).surjective k
    simp only [Equiv.symm_apply_apply]
    exact hθ i s

end LinkCobordism.Sweep

end Canon
