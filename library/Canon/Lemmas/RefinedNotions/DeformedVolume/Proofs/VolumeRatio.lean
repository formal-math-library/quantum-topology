/-
The volume of a cone metric depends on its holonomy alone.
-/
import Canon.Lemmas.Hyperbolic.Branched.Volume
import Canon.Lemmas.RefinedNotions.DeformedVolume.Proofs.AxisPoints
import Canon.Lemmas.RefinedNotions.DeformedVolume.Proofs.CoverChart
import Canon.Lemmas.RefinedNotions.DeformedVolume.Proofs.LocalDegree
import Canon.Lemmas.RefinedNotions.DeformedVolume.Proofs.ShellVolume
import Canon.Lemmas.RefinedNotions.DeformedVolume.Proofs.SmallVolume
import Canon.Lemmas.RefinedNotions.DeformedVolume.Proofs.SmearedBound
import Canon.Lemmas.RefinedNotions.DeformedVolume.Proofs.SmearedDegree
import Canon.Lemmas.RefinedNotions.DeformedVolume.Proofs.SmearedVolume

/-!
# The volume of a cone metric and its holonomy

Small simplices smeared over a cone metric make a cycle modulo the ends of the smooth part.  Its
degree and the volume that its holonomy gives it are both known up to small errors, and the values
of relative cycles are proportional.  So the volume of the metric depends on the holonomy alone.

Route: Thurston's smearing, with small simplices.

## Main definitions

* `RefinedNotions.localDegree`: a degree of chains at a point.

## Main results

* `RefinedNotions.exists_forall_mem_above`: small balls near the singular set lie in horoballs.
* `RefinedNotions.exists_chartDegree`: charts with a degree of chains at each point.
* `RefinedNotions.abs_eq_mul_measure`: the volume of a cone metric from values of relative cycles.
* `RefinedNotions.IsConeDevelopment.metricVolume_eq`: **two cone metrics with one holonomy have one
  volume**.
-/

noncomputable section

open Set Metric MeasureTheory Measure Topology Finsupp
open Hyperbolic Hyperbolic.Branched Hyperbolic.Branched.LiftedSpace Hyperbolic.CompleteStructure
  Hyperbolic.CompleteStructure.IsCuspCoordinates FiniteTypeFoundations SingularSubdivision
  CuspChains KashaevVolumeConjecture KashaevVolumeConjecture.VolumeRigidity Manifold3.GromovThurston
open Manifold3.Straighten (straightSimplex orientSign AvoidsFaces)
open Canon.IdealTetrahedron (idealForm isConeForm_idealForm)
open Canon.UpperHalfSpace3 (lorentzPoint straightVolume hyperbolicMeasure)
open Hyperbolic.UpperHalfSpace (toOther)
open scoped MatrixGroups OnePoint ENNReal

namespace RefinedNotions

/-- Near points are joined by a connected set of near points. -/
theorem exists_isPreconnected_liftEDist_lt {E Y : Type*} [TopologicalSpace E] [MetricSpace Y]
    {π : E → Y} {p q : E} {r : ℝ≥0∞} (hpq : liftEDist π p q < r) :
    ∃ t : Set E, (∀ x ∈ t, liftEDist π p x < r) ∧ p ∈ t ∧ q ∈ t ∧ IsPreconnected t := by
  obtain ⟨c, hc⟩ := iInf_lt_iff.1 hpq
  refine ⟨range c, ?_, ⟨0, c.source⟩, ⟨1, c.target⟩, isPreconnected_range c.continuous⟩
  rintro _ ⟨t, rfl⟩
  refine lt_of_le_of_lt (iInf_le_of_le ((c.subpath 0 t).cast c.source.symm rfl) ?_) hc
  refine eVariationOn.comp_le_of_monotoneOn (fun t => π (c t)) (Icc.convexComb 0 t)
    (fun s _ s' _ hs => ?_) (mapsTo_univ _ _)
  have h1 : (s : ℝ) * t ≤ s' * t := mul_le_mul_of_nonneg_right hs t.2.1
  simpa [Icc.convexComb, ← Subtype.coe_le_coe] using h1

/-- The balls of a covering space with the lifted metric are connected. -/
theorem isPreconnected_ball_lifted {E Y : Type*} [TopologicalSpace E] [MetricSpace Y] {π : E → Y}
    {h : IsLiftCover π} (p : LiftedSpace h) (r : ℝ) : IsPreconnected (ball p r) := by
  refine isPreconnected_of_forall p fun q hq => ?_
  rw [mem_ball', ← edist_lt_ofReal, edist_eq] at hq
  obtain ⟨t, ht, hpq⟩ := exists_isPreconnected_liftEDist_lt hq
  refine ⟨t, fun x hx => ?_, hpq⟩
  rw [mem_ball', ← edist_lt_ofReal, edist_eq]
  exact ht x hx

/-- Near the copies of a simplex all simplices have almost its volume. -/
theorem exists_forall_near_straightVolume (x : Fin 4 → Canon.UpperHalfSpace3) {ε : ℝ}
    (hε : 0 < ε) : ∃ η > 0, ∀ (g : SL(2, ℂ)) (y : Fin 4 → Canon.UpperHalfSpace3),
      ((∀ i, dist (g • x i) (y i) ≤ η) → |straightVolume (fun i => lorentzPoint (y i)) -
        straightVolume fun i => lorentzPoint (x i)| ≤ ε) ∧
      ((∀ i, dist (g • mirror x i) (y i) ≤ η) → |straightVolume (fun i => lorentzPoint (y i)) +
        straightVolume fun i => lorentzPoint (x i)| ≤ ε) := by
  have h1 : Continuous fun (y : Fin 4 → Canon.UpperHalfSpace3) (i : Fin 4) => lorentzPoint (y i) :=
    continuous_pi fun i => Canon.UpperHalfSpace3.continuous_lorentzPoint.comp (continuous_apply i)
  have h2 : Filter.Tendsto straightVolume (𝓝 fun i => lorentzPoint (x i))
      (𝓝 (straightVolume fun i => lorentzPoint (x i))) :=
    Canon.UpperHalfSpace3.continuousAt_straightVolume fun k =>
      Canon.UpperHalfSpace3.lorentzPoint_timelike (x k)
  obtain ⟨η, hη, hx⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((h2.comp (h1.tendsto x)) (closedBall_mem_nhds _ hε))
  refine ⟨η, hη, fun g y => ?_⟩
  have h3 := forall_near_copy (P := fun t => |t - straightVolume fun i => lorentzPoint (x i)| ≤ ε)
    (fun w hw => hx ((dist_pi_le_iff hη.le).2 hw)) g y
  refine h3.imp_right fun h4 h => ?_
  rw [← abs_neg, neg_add']
  exact h4 h

section Cusps

variable {N : Type*} [MetricSpace N] [CompactSpace N] {K : Set N} {S : CompleteStructure ↥Kᶜ}
  {k : ℕ} {m l : Fin k → S.Γ} {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- **Small balls near the singular set lie in horoballs.** -/
theorem exists_forall_mem_above (h : IsLiftCover (coverMap S)) (hΓ : S.IsOriented)
    (hc : S.IsCuspCoordinates m l g a b) (hK : IsCompact K) (hne : K.Nonempty)
    (hS : ∀ y ∈ K, ∃ C : AxisChart N K y, MeridianFree C (coverMap S)) :
    ∃ s > 0, ∀ p : LiftedSpace h, depth h p < s →
      ∃ c, ∀ q : LiftedSpace h, dist q p < s → q ∈ hc.above hΓ 2 c := by
  let _ := cuspAction hΓ
  have hrange := range_coverMap S
  have hne' := nonempty_singularSet (h := h) hrange hS hne
  have hcpt : IsCompact (Subtype.val '' ((hc.ballSystem hΓ).ends (projMap S))ᶜ) :=
    (hc.isCompact_compl_ends hΓ).image continuous_subtype_val
  obtain ⟨δ, hδ, hdisj⟩ := (disjoint_left.2 fun y hy hy' => by
    obtain ⟨z, -, rfl⟩ := hy'
    exact z.2 hy : Disjoint K _).exists_thickenings hK hcpt.isClosed
  have hsub : ∀ q : LiftedSpace h, depth h q < δ → ∃ c, q ∈ hc.above hΓ 2 c := fun q hq => by
    obtain ⟨x, hx, hqx⟩ := (infDist_lt_iff hne').1 hq
    have h1 : dist (base q) (proj x) < δ :=
      (congrArg (dist · (proj x)) (proj_coe (h := h) q)).symm.trans_lt
        ((dist_proj_le (coverPoint h q) x).trans_lt hqx)
    have h2 : S.proj q ∈ (hc.ballSystem hΓ).ends (projMap S) := by_contra fun hne =>
      disjoint_left.1 hdisj (mem_thickening_iff.2 ⟨_, (mem_singularSet_iff hrange).1 hx, h1⟩)
        (self_subset_thickening hδ _ ⟨_, hne, rfl⟩)
    obtain ⟨q', hq', e⟩ := h2
    obtain ⟨c, hq'⟩ := mem_iUnion.1 hq'
    obtain ⟨γ, hγ, rfl⟩ := S.proj_eq_iff_exists_mem.1 e
    exact ⟨(⟨γ, hγ⟩ : S.Γ) • c, (hc.smul_mem_above hΓ 2 ⟨γ, hγ⟩ c q').2 hq'⟩
  refine ⟨δ / 2, half_pos hδ, fun p hp => ?_⟩
  obtain ⟨c₀, hc₀⟩ := hsub p (hp.trans (half_lt_self hδ))
  refine ⟨c₀, (isPreconnected_ball_lifted p (δ / 2)).subset_left_of_subset_union
    (hc.isOpen_above hΓ 2 c₀) (isOpen_iUnion fun c : {c : S.Cusp // c ≠ c₀} =>
      hc.isOpen_above hΓ 2 c.1) ?_ (fun q hq => ?_) ⟨p, mem_ball_self (half_pos hδ), hc₀⟩⟩
  · refine disjoint_left.2 fun p hp hp' => ?_
    obtain ⟨c, hp'⟩ := mem_iUnion.1 hp'
    exact c.2 (hc.eq_of_mem_above hΓ one_le_two one_le_two hp' hp)
  · have h1 : depth h q < δ := by
      have h2 := infDist_le_infDist_add_dist (s := singularSet h) (x := coverPoint h q)
        (y := coverPoint h p)
      have h3 : dist (coverPoint h q) (coverPoint h p) = dist q p :=
        UniformSpace.Completion.dist_eq _ _
      rw [h3] at h2
      have h4 : depth h q ≤ depth h p + dist q p := h2
      linarith [mem_ball.1 hq]
    obtain ⟨c, hqc⟩ := hsub q h1
    by_cases h1 : c = c₀
    · exact Or.inl (h1 ▸ hqc)
    · exact Or.inr (mem_iUnion.2 ⟨⟨c, h1⟩, hqc⟩)

end Cusps

section Degree

variable {N : Type*} [MetricSpace N] {K : Set N} {S : CompleteStructure ↥Kᶜ}
  {h : IsLiftCover (coverMap S)}
  {dev : Hyperbolic.UpperHalfSpace → Hyperbolic.UpperHalfSpace}

/-- A degree of the chains of dimension three at a point. -/
def localDegree {X : Type*} [TopologicalSpace X] [T2Space X] (y : X) : SChain X 3 →ₗ[ℤ] ℝ :=
  (exists_localDegree y).choose

/-- **Charts with degrees.** About each point of the cover there is a chart by a hyperbolic ball and
a degree at each of its points that counts the straight tetrahedra of the chart. -/
theorem exists_chartDegree
    (hD : IsDevelopedSpace S.Γ (fun p : LiftedSpace h => toOther (dev p)) (depth h))
    (p₀ : LiftedSpace h) : ∃ ρ > 0, ρ < depth h p₀ ∧
      ∃ (J : C(ball (dev p₀) ρ, ↥Kᶜ)) (L : ball (dev p₀) ρ → SChain ↥Kᶜ 3 →ₗ[ℤ] ℝ),
        Function.Injective J ∧
        (∀ (p : LiftedSpace h) (hp : dev p ∈ ball (dev p₀) ρ), dist p p₀ < ρ →
          J ⟨dev p, hp⟩ = S.proj p) ∧
        (∀ q (e : SChain ↥Kᶜ 3), (∀ τ ∈ e.support, J q ∉ range τ) → L q e = 0) ∧
        (∀ (q : ball (dev p₀) ρ) v (σ : C(Splx 3, ball (dev p₀) ρ)),
          (∀ t, (σ t : Hyperbolic.UpperHalfSpace) = straightSimplex v t) → AvoidsFaces v q →
            L q (single (J.comp σ) 1) = orientSign v q) ∧
        (∀ z, (∀ τ ∈ (sbdry ↥Kᶜ 2 z).support, Disjoint (range J) (range τ)) →
          ∀ q q', L q z = L q' z) ∧
        ∀ q, ∃ s : ℝ, |s| = 1 ∧ L q = s • localDegree (J q) := by
  obtain ⟨ρ, hρ, hρ', J, hJ, hconn, hJp⟩ := exists_coverChart hD p₀
  have hsign : ∀ q, ∃ s : ℝ, _ := fun q =>
    (exists_localDegree (J q)).choose_spec.2.2 _ J q isOpen_ball hJ rfl
  choose s hs hsL using hsign
  have hL₀ : ∀ q (e : SChain ↥Kᶜ 3), (∀ τ ∈ e.support, J q ∉ range τ) →
      (s q • localDegree (J q)) e = 0 := fun q e he => by
    rw [LinearMap.smul_apply, localDegree, (exists_localDegree (J q)).choose_spec.2.1 e he,
      smul_zero]
  have hL₁ : ∀ (q : ball (dev p₀) ρ) v (σ : C(Splx 3, ball (dev p₀) ρ)),
      (∀ t, (σ t : Hyperbolic.UpperHalfSpace) = straightSimplex v t) → AvoidsFaces v q →
        (s q • localDegree (J q)) (single (J.comp σ) 1) = orientSign v q := fun q v σ hσ hv => by
    rw [LinearMap.smul_apply, localDegree, hsL q v σ hσ hv, smul_eq_mul, ← mul_assoc]
    rcases hs q with e | e <;> simp [e]
  refine ⟨ρ, hρ, hρ', J, fun q => s q • localDegree (J q), hJ.injective, hJp, hL₀, hL₁,
    fun z hz q q' => localDegree_eq isOpen_ball hconn hJ (fun q c => ?_) hL₀ hL₁ hz q q',
    fun q => ⟨s q, ?_, rfl⟩⟩
  · rw [LinearMap.smul_apply, localDegree, (exists_localDegree (J q)).choose_spec.1, smul_zero]
  · rcases hs q with e | e <;> simp [e]

end Degree

attribute [local instance] Canon.UpperHalfSpace3.borelSpecialLinear

section Ratio

variable {N : Type*} [MetricSpace N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N]
  {K : Set N} {S : CompleteStructure ↥Kᶜ}
  {k : ℕ} {m l : Fin k → S.Γ} {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}
  {dev : Hyperbolic.UpperHalfSpace → Hyperbolic.UpperHalfSpace} {φ : OnePoint ℂ → OnePoint ℂ}
  {θ : Hyperbolic.UpperHalfSpace → OnePoint ℂ} {A : N → ℝ}

/-- **The volume of a cone metric** is the volume that its holonomy gives the relative cycles of
degree one. -/
theorem abs_eq_mul_measure (h : IsLiftCover (coverMap S)) (hΓ : S.IsOriented)
    (hc : S.IsCuspCoordinates m l g a b) (hK : IsCompact K) (hne : K.Nonempty)
    (hN : IsConeManifold N K A)
    (hS : ∀ y ∈ K, ∃ C : AxisChart N K y, MeridianFree C (coverMap S))
    (hdev : ∀ p, ∃ U ∈ 𝓝 p, ∀ q ∈ U, ∀ q' ∈ U,
      dist (dev q) (dev q') = dist (coverMap S q) (coverMap S q'))
    {W : SChain ↥Kᶜ 3 →ₗ[ℤ] ℝ} (hW : ∀ σ : C(Splx 3, Hyperbolic.UpperHalfSpace),
      W (single ((projMap S).comp σ) 1) =
        straightVolume fun i => idealForm (coordVec (φ (θ (σ (stdSimplex.vertex i))))))
    {y₀ : ↥Kᶜ} {α β : ℝ} :
    letI := infinityAction hΓ
    letI := cuspAction hΓ
    (∀ (γ : S.Γ) y, θ (γ • y) = γ • θ y) → (∀ c, ∀ y ∈ hc.above hΓ 2 c, θ y = c.1) →
    (∀ γ : S.Γ, ∃ A : SL(2, ℂ), (∀ p, dev (γ.1 p) = moebius A (dev p)) ∧
      ∀ z : OnePoint ℂ, φ (γ • z) = moebiusAtInfinity A (φ z)) →
    (∀ z, (∀ τ ∈ (sbdry ↥Kᶜ 2 z).support, range τ ⊆ (hc.ballSystem hΓ).ends (projMap S)) →
      α * localDegree y₀ z = β * W z) →
    |α| = |β| * (μHE[3] : Measure N).real Kᶜ := by
  let _ := infinityAction hΓ
  let _ := cuspAction hΓ
  intro hθ hθ₀ hhol hαβ
  have hD := isDevelopedSpace_lifted (h := h) hS hne hdev fun γ => (hhol γ).imp fun A hA => hA.1
  have htop : (μHE[3] : Measure N) univ ≠ ⊤ := by
    have := metricVolume_lt_top hN
    rw [deformedVolume.metricVolume] at this
    borelize N
    exact this.ne
  have := isFiniteMeasureOnCompacts_hyperbolicMeasure
  set v := (μHE[3] : Measure N).real Kᶜ
  have hv : 0 ≤ v := measureReal_nonneg
  -- what does not depend on the simplex
  obtain ⟨r₀, hr₀, haxis⟩ := exists_axisPoint (h := h) hK hne hS hdev
  obtain ⟨r₁, hr₁, hcusp⟩ := exists_forall_mem_above h hΓ hc hK hne hS
  obtain ⟨p₀, rfl⟩ : ∃ p₀ : LiftedSpace h, S.proj p₀ = y₀ := S.proj_surj y₀
  obtain ⟨ρ₁, hρ₁, hρ₁', J, L, hJ, hJp, hL₀, hL₁, hL, hLJ⟩ := exists_chartDegree hD p₀
  obtain ⟨ρ, ⟨hρ, hρρ₁⟩, hthin⟩ := exists_measure_ball_le (toOther (dev p₀)) hρ₁
  set B : ℝ → ℝ := fun s => hyperbolicMeasure.real (ball (toOther (dev p₀)) s)
  have hB : ∀ {s s' : ℝ}, s ≤ s' → B s ≤ B s' := fun {s s'} hs =>
    measureReal_mono (ball_subset_ball hs) measure_ball_lt_top.ne
  have hBρ : 0 < B ρ := ENNReal.toReal_pos
    (Canon.UpperHalfSpace3.hyperbolicMeasure_pos_of_isOpen isOpen_ball (nonempty_ball.2 hρ)).ne'
      measure_ball_lt_top.ne
  obtain ⟨C, ε₀, hε₀, hsmall⟩ := exists_small_simplex
  have hC₀ : 1 ≤ C := by
    obtain ⟨x, hx, hV, hC⟩ := hsmall (ε₀ / 2) ⟨half_pos hε₀, half_lt_self hε₀⟩
    have h1 := (le_abs_self _).trans (hC x fun i j => (hx i j).trans (by linarith))
    exact le_of_mul_le_mul_right ((one_mul _).trans_le h1) hV
  have hC₁ : 0 < C + 1 := by linarith
  refine eq_of_forall_dist_le fun e he => ?_
  -- a small simplex
  set t := e / (2 * |α| + |β| * (v + 1) + 1)
  have ht : 0 < t := by positivity
  obtain ⟨s, ⟨hs, hsρ⟩, hthin⟩ := hthin (t * B ρ / (C + 1)) (by positivity)
  obtain ⟨s', hs', hshell⟩ := exists_measure_shell_lt hN hD.pos
    (ε := ENNReal.ofReal (t / (C + 1))) (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hev : ∀ {t : ℝ}, 0 < t → ∀ᶠ d in 𝓝[>] (0 : ℝ), 10 * d < t := fun {t} ht => by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show 0 < t / 10 by positivity))]
      with d hd
    linarith
  obtain ⟨d, hdε, hdr₀, hdr₁, hdρ₁, hdρ, hds, hds', hd⟩ := ((hev hε₀).and ((hev hr₀).and
    ((hev hr₁).and ((hev (sub_pos.2 hρ₁')).and ((hev (sub_pos.2 hρρ₁)).and ((hev hs).and
      ((hev hs').and self_mem_nhdsWithin))))))).exists
  replace hd : 0 < d := hd
  obtain ⟨x, hx, hV, hC⟩ := hsmall d ⟨hd, by linarith⟩
  set V := straightVolume fun i => lorentzPoint (x i)
  obtain ⟨η₀, hη₀, hnear₀⟩ := exists_forall_near_straightVolume x (mul_pos ht hV)
  obtain ⟨η, hη, hηd, hηη⟩ : ∃ η > 0, 8 * η ≤ d ∧ η ≤ η₀ :=
    ⟨min η₀ (d / 8), by positivity, by linarith [min_le_right η₀ (d / 8)], min_le_left _ _⟩
  have hnear : ∀ (g : SL(2, ℂ)) (y : Fin 4 → Canon.UpperHalfSpace3),
      ((∀ i, dist (g • x i) (y i) ≤ η) →
        |straightVolume (fun i => lorentzPoint (y i)) - V| ≤ t * V) ∧
      ((∀ i, dist (g • mirror x i) (y i) ≤ η) →
        |straightVolume (fun i => lorentzPoint (y i)) + V| ≤ t * V) := fun g y =>
    ⟨fun h => (hnear₀ g y).1 fun i => (h i).trans hηη,
      fun h => (hnear₀ g y).2 fun i => (h i).trans hηη⟩
  -- its copies
  obtain ⟨cell, hcell⟩ := hD.exists_isCellCover (r := 3 * d) (by positivity) hη
  obtain ⟨F, hF⟩ := exists_existsUnique_smul_mem hD.eq_one_of_smul_eq
  have hfin := hcell.finite_tuples hD hF (show d + 2 * η < 3 * d by linarith) 3
  set T := hfin.toFinset
  have hT : ∀ κ, κ ∈ T ↔ κ 0 ∈ F ∧ IsNearTuple cell (d + 2 * η) κ := fun κ => hfin.mem_toFinset
  obtain ⟨c, hc0, hhaar⟩ := exists_haar_eq
  obtain ⟨a, haγ, ha, ha', ha₀⟩ := haxis (7 * d) ⟨by positivity, by linarith⟩
  have e1 := sum_mul_value_eq_zero (r₁ := 5 * d) hcell hD hη.le hd (by linarith) (by linarith)
    hF hx hT (A := (hc.ballSystem hΓ).ends (projMap S)) (W := α • localDegree (S.proj p₀) - β • W)
    (fun z hz => sub_eq_zero.2 (hαβ z hz)) fun p hp => by
      obtain ⟨c, hc'⟩ := hcusp p (by linarith)
      exact ⟨p, mem_iUnion.2 ⟨c, hc' p (by rwa [dist_self])⟩, rfl⟩
  have e2 := hcell.sum_straightVolume_eq hD (r₁ := 5 * d) (by positivity) (by linarith)
    (by linarith) hF hx hT (P := fun p => idealForm (coordVec (φ (θ p))))
    (Q := fun p => lorentzPoint (toOther (a p)))
    (fun p => isConeForm_idealForm (coordVec_ne_zero _))
    (fun p => (Canon.UpperHalfSpace3.lorentzPoint_mem _).1)
    (fun γ => by
      obtain ⟨A, hA, hA'⟩ := hhol γ
      refine ⟨A, fun p => ⟨?_, 1, one_pos, ?_⟩⟩
      · obtain ⟨c, hc, e⟩ := exists_congrMatrix_idealForm A (φ (θ p))
        exact ⟨c, hc, e.trans (by rw [← hA', show γ • θ p = θ (γ • p) from (hθ γ p).symm])⟩
      · rw [one_smul, haγ γ A hA, toOther_moebius, Canon.UpperHalfSpace3.lorentzPoint_smul])
    fun u hu hud => by
      refine ⟨fun i => ?_, ha₀ u (fun i => by linarith [hu i]) fun i j =>
        (hud i j).trans (by linarith)⟩
      obtain ⟨c, hc'⟩ := hcusp (u 0) (by linarith [hu 0])
      have h1 : ∀ i, θ (u i) = c.1 := fun i => hθ₀ c _ (hc' _ (by linarith [hud i 0]))
      simp only [h1]
  have e3 := abs_sum_straightVolume_sub_le (r₁ := 5 * d) (r₂ := 7 * d) hcell hD htop hη hd
    (by linarith) (by linarith) (by linarith) hF hx hT hc0 hhaar hV.le (by positivity)
    (by positivity) hnear (fun v hv => hC v fun i j => (hv i j).trans (by linarith)) ha ha' ha₀
  have e4 := abs_sum_localDegree_sub_le (r₁ := 5 * d) hcell hD hη hd (by linarith)
    (by linarith) hF hx hT hc0 hhaar hV.le (by positivity) (by positivity) hnear
    (fun v hv => hC v fun i j => (hv i j).trans (by linarith)) (p₀ := p₀) (ρ := ρ)
    (by linarith) hJp hJ hL₀ hL₁ hL (by linarith) ⟨dev p₀, mem_ball_self hρ₁⟩
  set w : (Fin 4 → LiftedSpace h) → ℝ := fun κ =>
    cellWeight (fun e => (fun p : LiftedSpace h => toOther (dev p)) '' cell e) x κ -
      cellWeight (fun e => (fun p : LiftedSpace h => toOther (dev p)) '' cell e) (mirror x) κ
  set X := ∑ κ ∈ T, w κ * localDegree (S.proj p₀) (single (coverSimplex dev κ) 1)
  set Y := ∑ κ ∈ T, w κ * straightVolume fun i => lorentzPoint (toOther (a (κ i)))
  -- their degree and their volume
  have hXY : |α| * |X| = |β| * |Y| := by
    have h1 : ∑ κ ∈ T, w κ * W (single (coverSimplex dev κ) 1) = Y := by
      refine Eq.trans (Finset.sum_congr rfl fun κ hκ => congrArg (w κ * ·) ?_) e2
      have hκ' := ((hT κ).1 hκ).2
      refine (hW _).trans (congrArg straightVolume (funext fun i =>
        congrArg (fun p => idealForm (coordVec (φ (θ p)))) ?_))
      exact hD.developedSimplex_vertex hκ'.2 (fun i =>
        (by linarith : 2 * (d + 2 * η) < 3 * d).trans_le (hcell.le_of_nonempty _ (hκ'.1 i))) i
    have h2 : α * X - β * ∑ κ ∈ T, w κ * W (single (coverSimplex dev κ) 1) = 0 := by
      refine Eq.trans ?_ e1
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun κ _ => ?_
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      ring
    rw [← abs_mul, ← abs_mul, sub_eq_zero.1 h2, h1]
  have hCV : (C * V + V) * (t / (C + 1)) = V * t := by
    field_simp
  have hX : |(|X| - 2 * c * V)| ≤ 2 * c * V * (2 * t) := by
    obtain ⟨s₀, hs₀, hLs⟩ := hLJ ⟨dev p₀, mem_ball_self hρ₁⟩
    have h1 : |∑ κ ∈ T, w κ * L ⟨dev p₀, mem_ball_self hρ₁⟩ (single (coverSimplex dev κ) 1)| =
        |X| := by
      rw [hLs, hJp p₀ _ (by rwa [dist_self]), ← one_mul |X|, ← hs₀, ← abs_mul, Finset.mul_sum]
      refine congrArg abs (Finset.sum_congr rfl fun κ _ => ?_)
      rw [LinearMap.smul_apply, smul_eq_mul]
      ring
    have h2 : B (ρ + 2 * (d + 2 * η)) - B (ρ - 2 * (d + 2 * η)) ≤ t / (C + 1) * B ρ := by
      have h3 : B (ρ + s) ≤ B (ρ - s) + t * B ρ / (C + 1) := hthin
      rw [div_mul_eq_mul_div]
      linarith [hB (show ρ + 2 * (d + 2 * η) ≤ ρ + s by linarith),
        hB (show ρ - s ≤ ρ - 2 * (d + 2 * η) by linarith)]
    refine le_of_mul_le_mul_right ?_ hBρ
    calc _ ≤ 2 * c * (t * V * B ρ + (C * V + V) * (t / (C + 1) * B ρ)) :=
          (congrArg (fun r => |r - 2 * c * V| * B ρ) h1).symm.trans_le (e4.trans (by gcongr))
      _ = _ := by
          rw [← mul_assoc (C * V + V), hCV]
          ring
  have hY : |(|Y| - 2 * c * V * v)| ≤ 2 * c * V * (t * (v + 1)) := by
    have h1 := abs_abs_sub_abs_le_abs_sub Y (2 * c * V * v)
    rw [abs_of_nonneg (by positivity : 0 ≤ 2 * c * V * v)] at h1
    have h2 : (μHE[3] : Measure N).real (shell h (Iio (7 * d + 2 * (d + 2 * η)))) ≤ t / (C + 1) :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono
        (image_mono (preimage_mono (Iio_subset_Iio (by linarith))))).trans hshell.le)
    calc _ ≤ 2 * c * (t * V * v + (C * V + V) * (t / (C + 1))) :=
          h1.trans (e3.trans (by gcongr))
      _ = _ := by
          rw [hCV]
          ring
  have hcV : 0 < 2 * c * V := by positivity
  have h1 : 2 * c * V * dist |α| (|β| * v) =
      |(|β| * (|Y| - 2 * c * V * v) - |α| * (|X| - 2 * c * V))| := by
    rw [Real.dist_eq, ← abs_of_pos hcV, ← abs_mul, abs_of_pos hcV]
    congr 1
    linear_combination hXY
  refine le_of_mul_le_mul_left (h1.trans_le ?_) hcV
  calc _ ≤ |β| * |(|Y| - 2 * c * V * v)| + |α| * |(|X| - 2 * c * V)| := by
        refine (abs_sub _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_abs, abs_abs]
    _ ≤ |β| * (2 * c * V * (t * (v + 1))) + |α| * (2 * c * V * (2 * t)) := by gcongr
    _ = 2 * c * V * (t * (2 * |α| + |β| * (v + 1))) := by ring
    _ ≤ 2 * c * V * e := by
        gcongr
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left (by linarith) he.le

end Ratio

section Developments

variable {N : Type*} [t : TopologicalSpace N] [CompactSpace N] {K : Set N}
  {S : CompleteStructure ↥Kᶜ} {k : ℕ} {m l : Fin k → S.Γ} {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}
  {D D' : MetricSpace N} {dev dev' : Hyperbolic.UpperHalfSpace → Hyperbolic.UpperHalfSpace}
  {φ : OnePoint ℂ → OnePoint ℂ}

/-- The volume of a cone metric is a value of its holonomy, up to a factor. -/
theorem IsConeDevelopment.exists_mul_metricVolume_eq (hK : IsCompact K) (hne : K.Nonempty)
    (hΓ : S.IsOriented) (hc : S.IsCuspCoordinates m l g a b)
    (hφ : letI := infinityAction hΓ
      ∀ γ : S.Γ, ∃ A : SL(2, ℂ), ∀ z : OnePoint ℂ, φ (γ • z) = moebiusAtInfinity A (φ z)) :
    ∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧ ∀ (θ : ℝ) (D : MetricSpace N) dev, θ < 2 * Real.pi →
      IsConeDevelopment hΓ θ D dev φ → |α| = |β| * (@deformedVolume.metricVolume N D).toReal := by
  let _ := infinityAction hΓ
  let _ := cuspAction hΓ
  have : T2Space ↥Kᶜ := S.t2Space_quotient
  obtain ⟨θ, hθ, hθ₀⟩ := hc.exists_centreMap hΓ
  obtain ⟨U, -, ⟨y₀, hy₀⟩, hUd⟩ := hc.exists_isOpen_disjoint_ends hΓ
  obtain ⟨hLb, hL₀, -⟩ := (exists_localDegree y₀).choose_spec
  have hform : ∀ z, Canon.UpperHalfSpace3.IsConeForm (idealForm (coordVec (φ z))) := fun z =>
    isConeForm_idealForm (coordVec_ne_zero _)
  obtain ⟨W, hWσ, hWe, hWb, -⟩ := hc.exists_tupleValue_of_centreMap hΓ
    (fun x => straightVolume fun i => idealForm (coordVec (φ (x i)))) hθ hθ₀
    (fun γ x => by
      obtain ⟨A, hA⟩ := hφ γ
      choose c hc e using fun i => exists_congrMatrix_idealForm A (φ (x i))
      simp only [hA]
      rw [← Canon.UpperHalfSpace3.straightVolume_smul hc]
      simp only [← e]
      exact Canon.UpperHalfSpace3.straightVolume_congr A _)
    (fun x => straightVolume_eq_zero fun hli =>
      absurd (hli.injective (a₁ := 0) (a₂ := 1) rfl) (by decide))
    (fun x => by
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
        (Canon.UpperHalfSpace3.sum_straightVolume_succAbove
          (w := fun i => idealForm (coordVec (φ (x i)))) fun i => hform (x i))
      rw [zsmul_eq_mul]
      push_cast
      rfl)
  have hPe : ∀ e : SChain ↥Kᶜ 3, (∀ τ ∈ e.support, range τ ⊆
      (hc.ballSystem hΓ).ends (projMap S)) → (localDegree y₀).prod W e = 0 := fun e he =>
    Prod.ext (hL₀ e fun τ hτ h => disjoint_left.1 hUd hy₀ (he τ hτ h)) (hWe e he)
  have hPb : ∀ c : SChain ↥Kᶜ 4, (localDegree y₀).prod W (sbdry ↥Kᶜ 3 c) = 0 := fun c =>
    Prod.ext (hLb c) (hWb c)
  obtain ⟨α, β, h0, hαβ⟩ : ∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧ ∀ z, (∀ τ ∈ (sbdry ↥Kᶜ 2 z).support,
      range τ ⊆ (hc.ballSystem hΓ).ends (projMap S)) → α * localDegree y₀ z = β * W z := by
    by_cases h : ∃ z₀, (∀ τ ∈ (sbdry ↥Kᶜ 2 z₀).support,
      range τ ⊆ (hc.ballSystem hΓ).ends (projMap S)) ∧ (W z₀ ≠ 0 ∨ localDegree y₀ z₀ ≠ 0)
    · obtain ⟨z₀, hz₀, h⟩ := h
      exact ⟨W z₀, localDegree y₀ z₀, h, fun z hz => mul_value_eq hΓ hc hPe hPb hz₀ hz⟩
    · push Not at h
      exact ⟨1, 1, Or.inl one_ne_zero, fun z hz => by rw [(h z hz).1, (h z hz).2]⟩
  refine ⟨α, β, h0, fun θ' D dev hθ' hD => ?_⟩
  obtain ⟨rfl, -, hcone, hdev, hhol⟩ := hD
  let _ : MeasurableSpace N := borel N
  have : BorelSpace N := ⟨rfl⟩
  have h1 := abs_eq_mul_measure (isLiftCover_coverMap S hK.isClosed hcone) hΓ hc hK hne hcone
    (fun y hy => (exists_meridianFree S hK.isClosed hcone hθ' hy).imp fun C hC => hC.2) hdev hWσ hθ
    hθ₀ hhol hαβ
  rw [h1, measureReal_def]
  congr 2
  have h2 : (μHE[3] : Measure N) K = 0 := measure_sing_eq_zero fun y hy => (hcone.2 y hy).2
  exact (compl_eq_univ_sdiff K).symm ▸ measure_sdiff_null h2

/-- **The volume of a cone metric depends on its holonomy alone.** -/
theorem IsConeDevelopment.metricVolume_eq (hK : IsCompact K) (hne : K.Nonempty)
    {hΓ : S.IsOriented} (hc : S.IsCuspCoordinates m l g a b) {θ : ℝ} (hθ : θ < 2 * Real.pi)
    (h : IsConeDevelopment hΓ θ D dev φ) (h' : IsConeDevelopment hΓ θ D' dev' φ) :
    @deformedVolume.metricVolume N D = @deformedVolume.metricVolume N D' := by
  obtain ⟨α, β, h0, key⟩ := IsConeDevelopment.exists_mul_metricVolume_eq hK hne hΓ hc
    fun γ => (h.exists_holonomy γ).imp fun A hA => hA.2
  have h1 := key θ D dev hθ h
  have h2 := key θ D' dev' hθ h'
  have hβ : |β| ≠ 0 := fun hβ => by
    rw [hβ, zero_mul, abs_eq_zero] at h1
    exact h0.elim (· h1) (· (abs_eq_zero.1 hβ))
  have h3 : ∀ {θ : ℝ} {D : MetricSpace N} {dev}, IsConeDevelopment hΓ θ D dev φ →
      @deformedVolume.metricVolume N D ≠ ⊤ := fun {θ D dev} h => by
    obtain ⟨rfl, -, hcone, -, -⟩ := h
    exact (metricVolume_lt_top hcone).ne
  exact (ENNReal.toReal_eq_toReal_iff' (h3 h) (h3 h')).1 (mul_left_cancel₀ hβ (h1.symm.trans h2))

end Developments

end RefinedNotions
