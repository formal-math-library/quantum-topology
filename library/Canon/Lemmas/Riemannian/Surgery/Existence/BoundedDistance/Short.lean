/-
Short geodesics near the centre of a neck are minimal.
-/
import Canon.Lemmas.Riemannian.Elliptisation.Necks.Transition
import Canon.Lemmas.Riemannian.Geodesic.ShortUnique
import Canon.Lemmas.Riemannian.Surgery.DistanceDistortion
import Canon.Lemmas.Riemannian.Surgery.Existence.BoundedDistance.NeckMetric

/-!
# Short geodesics in a neck

Near the middle of a neck of scale `Q` the rescaled metric is close to the cylinder with two
derivatives, so two geodesics of length at most a small multiple of `1/√Q` with the same ends are
equal, and one of them is minimal.

* `Riemannian.IsUnitGeodesicAt.riemannianEDist_le`: a unit geodesic bounds the distance.
* `Riemannian.Surgery.IsNeck.isGeodesicOn_invFunOn`: geodesics in a neck solve the geodesic
  equation of its rescaled metric.
* `Riemannian.Surgery.exists_short_geodesic_minimal`: short geodesics near a neck centre are
  minimal.
* `Riemannian.Surgery.exists_pullback_geodesic_minimal`: so a geodesic of coordinates immersed in
  a small ball about the centre maps to a minimal segment.
-/

open scoped Manifold ContDiff Topology ENNReal
open Bundle Set Filter Function MeasureTheory

noncomputable section

set_option maxSynthPendingDepth 6

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open Coord (Space)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x)}

/-- The ends of a unit geodesic are at most as far apart as it is long. -/
theorem IsUnitGeodesicAt.riemannianEDist_le {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : ∀ t ∈ Icc a b, IsUnitGeodesicAt g γ t) :
    (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
    Manifold.riemannianEDist (𝓡 n) (γ a) (γ b)) ≤ ENNReal.ofReal (b - a) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  have hv : ∀ u ∈ Icc a b, ContMDiffAt 𝓘(ℝ) (𝓡 n) 1 γ u ∧
      g.inner (γ u) (mfderiv 𝓘(ℝ) (𝓡 n) γ u 1) (mfderiv 𝓘(ℝ) (𝓡 n) γ u 1) = 1 := fun u hu => by
    obtain ⟨e, he, J, huJ, hm, hJ⟩ := (hγ u hu).1
    exact ⟨(inner_velocity_eq g he hm hJ huJ).1,
      (inner_velocity_eq g he hm hJ huJ).2.trans ((hγ u hu).2 e he (hm huJ))⟩
  refine (Manifold.riemannianEDist_le_pathELength
    (fun u hu => (hv u hu).1.contMDiffWithinAt) rfl rfl hab).trans ?_
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  refine (setLIntegral_mono' measurableSet_Icc (g := fun _ => (1 : ℝ≥0∞)) fun u hu => ?_).trans
    (by simp)
  exact (enorm_tangentSpace_eq g _).trans_le
    (le_of_eq (by rw [(hv u hu).2, Real.sqrt_one, ENNReal.ofReal_one]))

namespace Surgery

/-- **Geodesics in a neck.** Read in a neck, a geodesic is one of the rescaled metric, and a unit
geodesic has squared speed the scale. -/
theorem IsNeck.isGeodesicOn_invFunOn {ε Q : ℝ} {φ : Space n → M} (h : IsNeck g ε Q φ) (hε : ε < 2)
    {γ : ℝ → M} {J : Set ℝ} (hJ : IsOpen J) (hγ : ∀ t ∈ J, IsGeodesicAt g γ t)
    (hm : MapsTo γ J (φ '' shell n ε⁻¹)) :
    IsGeodesicOn (fun z => Q • pullback g φ z) (shell n ε⁻¹) (invFunOn φ (shell n ε⁻¹) ∘ γ) J ∧
      ∀ t ∈ J, IsUnitGeodesicAt g γ t →
        Q * pullback g φ (invFunOn φ (shell n ε⁻¹) (γ t))
          (deriv (invFunOn φ (shell n ε⁻¹) ∘ γ) t) (deriv (invFunOn φ (shell n ε⁻¹) ∘ γ) t) = Q := by
  set U := shell n ε⁻¹
  set Λ := invFunOn φ U
  have hQ := h.scale_pos
  have hP : IsMetricOn (pullback g φ) U := by
    have := (h.isMetricOn hε).smul (inv_pos.2 hQ)
    simpa only [inv_smul_smul₀ hQ.ne'] using this
  have hu : ∀ t ∈ J, Λ (γ t) ∈ U ∧ φ (Λ (γ t)) = γ t := fun t ht =>
    ⟨invFunOn_mem (hm ht), invFunOn_eq (hm ht)⟩
  -- the equation near each time
  have key : ∀ t ∈ J, ∃ O, t ∈ O ∧ IsGeodesicOn (pullback g φ) U (Λ ∘ γ) O ∧
      (IsUnitGeodesicAt g γ t →
        pullback g φ (Λ (γ t)) (deriv (Λ ∘ γ) t) (deriv (Λ ∘ γ) t) = 1) := by
    intro t ht
    set e := chartAt (Space n) (γ t)
    have he : e ∈ atlas (Space n) M := chart_mem_atlas _ _
    set O := J ∩ γ ⁻¹' e.source
    have hO : IsOpen O := ContinuousOn.isOpen_inter_preimage
      (fun s hs => (hγ s hs).continuousAt.continuousWithinAt) hJ e.open_source
    have htO : t ∈ O := ⟨ht, mem_chart_source _ _⟩
    have hgc := IsGeodesicAt.isGeodesicOn_chart hO (fun s hs => hγ s hs.1) he fun s hs => hs.2
    have hpb : ∀ s ∈ O, ContDiffAt ℝ ∞ (e ∘ φ) (Λ (γ s)) ∧
        PullsBackNear (pullback g φ) (chartMetric g.inner e) (e ∘ φ) (Λ (γ s)) := fun s hs =>
      h.pullsBackNear_chart (hu s hs.1).1 he (by rw [(hu s hs.1).2]; exact hs.2)
    have heq : EqOn (e ∘ γ) ((e ∘ φ) ∘ (Λ ∘ γ)) O := fun s hs => by
      simp [(hu s hs.1).2]
    have hc : ContDiffOn ℝ 2 (Λ ∘ γ) O := by
      intro s hs
      have h1 : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (Λ ∘ e.symm) (e (γ s)) := by
        refine ContMDiffAt.comp (e (γ s)) ?_
          ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)).contMDiffAt
            (e.open_target.mem_nhds (e.map_source hs.2)))
        rw [e.left_inv hs.2, ← (hu s hs.1).2]
        exact h.contMDiffAt_invFunOn hε (hu s hs.1).1
      have h2 := ((contMDiffAt_iff_contDiffAt.1 h1).comp s
        ((hgc.contDiffOn (isMetricOn_chartMetric g he)).1.contDiffAt (hO.mem_nhds hs))).of_le
          (m := 2) (WithTop.coe_le_coe.2 le_top)
      refine (h2.congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [hO.mem_nhds hs] with r hr
      simp [e.left_inv hr.2]
    obtain ⟨hgeo, hd⟩ := IsGeodesicOn.of_comp hP (isMetricOn_chartMetric g he) hO hc
      (fun s hs => (hu s hs.1).1) (fun s hs => (hpb s hs).1.of_le (WithTop.coe_le_coe.2 le_top))
      (fun s hs => (hpb s hs).2) (hgc.congr fun s hs => (heq hs).symm)
    refine ⟨O, htO, hgeo, fun hunit => ?_⟩
    have h1 := hunit.2 e he htO.2
    rw [(heq.eventuallyEq_of_mem (hO.mem_nhds htO)).deriv_eq, hd t htO] at h1
    rw [(hpb t htO).2.self_of_nhds]
    refine Eq.trans ?_ h1
    simp [(hu t ht).2]
  refine ⟨IsGeodesicOn.of_locally hJ fun t ht => ?_, fun t ht hunit => ?_⟩
  · obtain ⟨O, htO, hgeo, -⟩ := key t ht
    refine ⟨_, O, htO, ⟨hgeo.isOpen, hgeo.mem, hgeo.hasDerivAt, fun s hs => ?_⟩, EventuallyEq.rfl⟩
    rw [hP.christoffel_smul hQ (hgeo.mem s hs)]
    exact hgeo.hasDerivAt_deriv s hs
  · obtain ⟨-, -, -, hone⟩ := key t ht
    rw [hone hunit, mul_one]

/-- Near a smooth map on a compact set the first two derivatives are bounded.  Stated for a
general target, as instance paths on the jets of forms are slow to check. -/
private theorem exists_bound_jets_near {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Space 3 → F} {C : Set (Space 3)} (hC : IsCompact C)
    (hf : ∀ x ∈ C, ContDiffAt ℝ ∞ f x) :
    ∃ B₁ B₂ : ℝ, ∀ (g : Space 3 → F), ∀ x ∈ C, ∀ a₁ a₂ : ℝ, Neck.derivDist g f x ≤ a₁ →
      Neck.secondDerivDist g f x ≤ a₂ →
      ‖fderiv ℝ g x‖ ≤ B₁ + a₁ ∧ ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ B₂ + a₂ := by
  obtain ⟨B₁, hB₁⟩ := hC.exists_bound_of_continuousOn (f := fderiv ℝ f) fun x hx =>
    ((hf x hx).fderiv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨B₂, hB₂⟩ := hC.exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ f)) fun x hx =>
    (((hf x hx).fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞)
      (by simp)).continuousAt.continuousWithinAt
  exact ⟨B₁, B₂, fun g x hx a₁ a₂ h1 h2 =>
    ⟨(norm_le_norm_add_norm_sub' _ _).trans (add_le_add (hB₁ x hx) h1),
      (norm_le_norm_add_norm_sub' _ _).trans (add_le_add (hB₂ x hx) h2)⟩⟩

/-- The rescaled metric of a good neck has two bounded derivatives near the middle and is bounded
below. -/
theorem exists_neck_metric_bounds :
    ∃ B : ℝ, ∀ (G : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ) (U : Set (Space 3)) (ε : ℝ), ε ≤ 1 →
      Neck.IsNearCylinder G U ε → ∀ x ∈ U, Real.exp (-3) ≤ ‖x‖ → ‖x‖ ≤ Real.exp 3 →
        (∀ v, Real.exp (-6) * ‖v‖ ^ 2 ≤ G x v v) ∧ ‖fderiv ℝ G x‖ ≤ B ∧
          ‖fderiv ℝ (fderiv ℝ G) x‖ ≤ B := by
  set C : Set (Space 3) := {x | Real.exp (-3) ≤ ‖x‖ ∧ ‖x‖ ≤ Real.exp 3}
  have hC : IsCompact C := (isCompact_closedBall (0 : Space 3) (Real.exp 3)).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)) fun w hw => by simpa using hw.2
  have hC0 : ∀ x ∈ C, x ≠ 0 := fun x hx => norm_pos_iff.1 ((Real.exp_pos _).trans_le hx.1)
  obtain ⟨B₁, B₂, hB⟩ := exists_bound_jets_near hC fun x hx =>
    Neck.isMetricOn_cylinder.contDiffAt (hC0 x hx)
  refine ⟨max (B₁ + Real.exp 9) (B₂ + Real.exp 12), fun G U ε hε hG x hx hx1 hx2 => ?_⟩
  have hx0 : 0 < ‖x‖ := (Real.exp_pos _).trans_le hx1
  have hpow : ∀ {k : ℕ} {A : ℝ}, ‖x‖ ^ k * A ≤ ε → 0 ≤ A → A ≤ Real.exp (3 * k) := by
    intro k A hA hA0
    have h1 : Real.exp (-3) ^ k * A ≤ 1 :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le hx1 k) hA0).trans
        (hA.trans hε)
    rw [← Real.exp_nat_mul, show (k : ℝ) * -3 = -(3 * k) by ring, Real.exp_neg,
      inv_mul_le_iff₀ (Real.exp_pos _), mul_one] at h1
    exact h1
  refine ⟨fun v => ?_, ?_⟩
  · have h1 := (abs_le.1 (hG.abs_sub_le hx v)).1
    have h2 : cylinder x v v = 2 / ‖x‖ ^ 2 * ‖v‖ ^ 2 := by
      rw [cylinder_apply, real_inner_self_eq_norm_sq]
    have h3 : Real.exp (-6) ≤ 1 / ‖x‖ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      calc Real.exp (-6) * ‖x‖ ^ 2 ≤ Real.exp (-6) * Real.exp 3 ^ 2 := by gcongr
        _ = 1 := by rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
    have h4 : ε / 2 * cylinder x v v ≤ 1 / 2 * cylinder x v v := by
      refine mul_le_mul_of_nonneg_right (by linarith) ?_
      rw [h2]; positivity
    have h5 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖v‖)
    rw [h2] at h1 h4
    have h6 : 2 / ‖x‖ ^ 2 = 2 * (1 / ‖x‖ ^ 2) := by ring
    rw [h6] at h1 h4
    nlinarith
  · have h1 : Neck.derivDist G cylinder x ≤ Real.exp (3 * ((3 : ℕ) : ℝ)) :=
      hpow (hG.close₁ x hx) (Neck.derivDist_nonneg _ _ _)
    have h2 := hpow (k := 4) (hG.close₂ x hx) (Neck.secondDerivDist_nonneg _ _ _)
    obtain ⟨e₁, e₂⟩ := hB G x ⟨hx1, hx2⟩ _ _ h1 h2
    norm_num at e₁ e₂
    exact ⟨le_max_of_le_left e₁, le_max_of_le_right e₂⟩

universe u

/-- **Short geodesics near the centre of a neck are minimal.** -/
theorem exists_short_geodesic_minimal :
    ∃ ε₀ > (0 : ℝ), ∃ c₀ > (0 : ℝ), ∀ (M : Type u) [MetricSpace M] [ChartedSpace (Space 3) M]
      [IsManifold (𝓡 3) ∞ M]
      (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)),
      (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
        ∀ x y : M, Manifold.riemannianEDist (𝓡 3) x y = ENNReal.ofReal (dist x y)) →
      ∀ (ε Q : ℝ) (φ : Space 3 → M), ε ≤ ε₀ → IsNeck g ε Q φ → ∀ (a : Space 3), ‖a‖ = 1 →
      ∀ (γ : ℝ → M) (L : ℝ), L ≤ c₀ / √Q → dist (φ a) (γ 0) ≤ 1 / √Q →
        (∀ t ∈ Icc 0 L, IsUnitGeodesicAt g γ t) →
        ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, dist (γ s) (γ t) = |s - t| := by
  obtain ⟨B, hB⟩ := exists_neck_metric_bounds
  obtain ⟨v₀, hv₀, huniq⟩ :=
    exists_geodesic_eq_of_slow (E := Space 3) (Real.exp_pos (-6)) B
  set r₀ : ℝ := Real.exp (-2) / 2 with hr₀
  have hr₀0 : 0 < r₀ := by positivity
  set c₀ : ℝ := min 1 (Real.exp (-3) * min v₀ r₀) with hc₀
  have hc₀1 : c₀ ≤ 1 := min_le_left _ _
  have hc₀v : Real.exp 3 * c₀ ≤ min v₀ r₀ := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.exp_pos _).le).trans_eq ?_
    rw [← mul_assoc, ← Real.exp_add]; norm_num
  refine ⟨1 / 10, by norm_num, c₀, lt_min one_pos (mul_pos (Real.exp_pos _) (lt_min hv₀ hr₀0)),
    fun M _ _ _ g hd ε Q φ hε h a ha γ L hL hx hγ => ?_⟩
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
  have hQ := h.scale_pos
  have hr : 0 < √Q := Real.sqrt_pos.2 hQ
  have hεi : 10 ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) h.quality_pos]
    linarith
  have ha0 : a ≠ 0 := norm_pos_iff.1 (ha ▸ one_pos)
  set U := shell 3 ε⁻¹
  set Λ := invFunOn φ U
  -- length bounds the distance
  have hlen : ∀ (σ : ℝ → M) (p q : ℝ), p ≤ q → (∀ t ∈ Icc p q, IsUnitGeodesicAt g σ t) →
      dist (σ p) (σ q) ≤ q - p := fun σ p q hpq hσ => by
    have := IsUnitGeodesicAt.riemannianEDist_le hpq hσ
    rwa [hd, ENNReal.ofReal_le_ofReal_iff (by linarith)] at this
  -- points within `L` of the start are in the middle of the neck
  have hmid : ∀ z, dist (γ 0) z ≤ L → ∃ b ∈ U, φ b = z ∧ |Real.log ‖b‖| ≤ 2 := by
    intro z hz
    have h1 : √Q * dist (φ a) z ≤ 2 := by
      have h2 : dist (φ a) z ≤ 1 / √Q + L := (dist_triangle _ (γ 0) _).trans (add_le_add hx hz)
      have h3 : L ≤ 1 / √Q := hL.trans (by gcongr)
      calc √Q * dist (φ a) z ≤ √Q * (1 / √Q + 1 / √Q) :=
            mul_le_mul_of_nonneg_left (h2.trans (by linarith)) hr.le
        _ = 2 := by field_simp; norm_num
    obtain ⟨b, hb, hbz, hle⟩ := h.exists_eq_of_dist_lt hd (by linarith) ha0 (z := z) (by
      rw [ha, Real.log_one, abs_zero, zero_add]; linarith)
    rw [ha, Real.log_one, sub_zero] at hle
    exact ⟨b, hb, hbz, hle.trans h1⟩
  set b₀ := Λ (γ 0)
  set K := Metric.closedBall b₀ r₀
  -- a short unit geodesic from the start, in the coordinates of the neck
  have hlift : ∀ (σ : ℝ → M) (ℓ : ℝ), 0 ≤ ℓ → ℓ ≤ L → σ 0 = γ 0 →
      (∀ t ∈ Icc 0 ℓ, IsUnitGeodesicAt g σ t) → ∃ (c : ℝ → Space 3) (J : Set ℝ),
        IsGeodesicOn (fun z => Q • pullback g φ z) U c J ∧ Icc 0 1 ⊆ J ∧
        MapsTo c (Icc 0 1) K ∧ (∀ t ∈ Icc (0 : ℝ) 1, ‖deriv c t‖ ≤ v₀) ∧
        c 0 = b₀ ∧ c 1 = Λ (σ ℓ) ∧
        Q * pullback g φ (c 0) (deriv c 0) (deriv c 0) = Q * ℓ ^ 2 := by
    intro σ ℓ hℓ0 hℓL h0 hσ
    have hin : ∀ t ∈ Icc 0 ℓ, ∃ b ∈ U, φ b = σ t ∧ |Real.log ‖b‖| ≤ 2 := fun t ht => by
      refine hmid _ ?_
      rw [← h0]
      exact (hlen σ 0 t ht.1 fun r hr' => hσ r ⟨hr'.1, hr'.2.trans ht.2⟩).trans
        (by linarith [ht.2])
    set J := {t | IsGeodesicAt g σ t ∧ σ t ∈ φ '' U}
    have hJ : IsOpen J := by
      refine isOpen_iff_mem_nhds.2 fun s ⟨hs, w, hw, hws⟩ => ?_
      obtain ⟨e, he, O, hsO, hmO, hO⟩ := id hs
      have hn : φ '' U ∈ 𝓝 (σ s) := by
        rw [← hws, ← h.map_nhds (by linarith) hw]
        exact image_mem_map ((isOpen_shell 3 _).mem_nhds hw)
      filter_upwards [hO.isOpen.mem_nhds hsO, hs.continuousAt.preimage_mem_nhds hn] with t ht ht'
      exact ⟨⟨e, he, O, ht, hmO, hO⟩, ht'⟩
    have hIJ : Icc 0 ℓ ⊆ J := fun t ht => by
      obtain ⟨b, hb, hbt, -⟩ := hin t ht
      exact ⟨(hσ t ht).1, b, hb, hbt⟩
    obtain ⟨hgeo, hspeed⟩ := h.isGeodesicOn_invFunOn (by linarith) hJ (fun t ht => ht.1)
      (fun t ht => ht.2)
    obtain ⟨hc, hcd⟩ := hgeo.comp_mul ℓ
    set c : ℝ → Space 3 := fun t => (Λ ∘ σ) (ℓ * t)
    have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ℓ * t ∈ Icc 0 ℓ := fun t ht =>
      ⟨mul_nonneg hℓ0 ht.1, mul_le_of_le_one_right hℓ0 ht.2⟩
    have hG := fun t (ht : t ∈ Icc (0 : ℝ) 1) =>
      show Q * pullback g φ (c t) (deriv c t) (deriv c t) = Q * ℓ ^ 2 by
        rw [hcd t (hIJ (hmem t ht))]
        simp only [map_smul, smul_apply, smul_eq_mul, c, Function.comp_apply]
        linear_combination ℓ ^ 2 * hspeed _ (hIJ (hmem t ht)) (hσ _ (hmem t ht))
    have hcU : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ U ∧ |Real.log ‖c t‖| ≤ 2 := fun t ht => by
      obtain ⟨b, hb, hbt, hle⟩ := hin _ (hmem t ht)
      have : c t = b := by
        show invFunOn φ U (σ (ℓ * t)) = b
        rw [← hbt]
        exact h.injOn.leftInvOn_invFunOn hb
      rw [this]; exact ⟨hb, hle⟩
    have hsmall : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv c t‖ ≤ Real.exp 3 * c₀ := fun t ht => by
      obtain ⟨hcu, hlog⟩ := hcU t ht
      have hp : 0 < ‖c t‖ := norm_pos_iff.2 (ne_zero_of_mem_shell hcu)
      obtain ⟨h1, h2⟩ := abs_le.1 hlog
      have h3 := (hB _ _ ε (by linarith) (h.isNearCylinder (by linarith)) _ hcu
        ((Real.le_log_iff_exp_le hp).1 (by linarith))
        ((Real.log_le_iff_le_exp hp).1 (by linarith))).1 (deriv c t)
      rw [smul_apply, smul_apply, smul_eq_mul, hG t ht] at h3
      have h4 : √Q * ℓ ≤ c₀ := (le_div_iff₀' hr).1 (hℓL.trans hL)
      have h5 : Q * ℓ ^ 2 ≤ c₀ ^ 2 := by
        rw [show Q * ℓ ^ 2 = (√Q * ℓ) ^ 2 by rw [mul_pow, Real.sq_sqrt hQ.le]]
        exact pow_le_pow_left₀ (by positivity) h4 2
      refine (sq_le_sq₀ (norm_nonneg _) (by have := h4; positivity)).1 ?_
      rw [mul_pow, ← Real.exp_nat_mul]
      have h6 : Real.exp (-6) * Real.exp ((2 : ℕ) * 3) = 1 := by
        rw [← Real.exp_add]; norm_num
      calc ‖deriv c t‖ ^ 2 = Real.exp ((2 : ℕ) * 3) * (Real.exp (-6) * ‖deriv c t‖ ^ 2) := by
            linear_combination (-‖deriv c t‖ ^ 2) * h6
        _ ≤ Real.exp ((2 : ℕ) * 3) * c₀ ^ 2 := by gcongr; exact h3.trans h5
    have hc0 : c 0 = b₀ := by simp [c, b₀, h0]
    refine ⟨c, _, hc, fun t ht => hIJ (hmem t ht), fun t ht => ?_,
      fun t ht => (hsmall t ht).trans (hc₀v.trans (min_le_left _ _)), hc0,
      by simp [c], hG 0 (left_mem_Icc.2 zero_le_one)⟩
    have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr' => (hc.hasDerivAt r (hIJ (hmem r hr'))).hasDerivWithinAt) hsmall
      (left_mem_Icc.2 zero_le_one) ht
    rw [sub_zero, Real.norm_of_nonneg ht.1, hc0] at this
    rw [Metric.mem_closedBall, dist_eq_norm]
    refine this.trans ((mul_le_of_le_one_right ?_ ht.2).trans (hc₀v.trans (min_le_right _ _)))
    exact (norm_nonneg _).trans (hsmall t ht)
  rcases lt_or_ge L 0 with hL0 | hL0
  · exact fun s hs => absurd (hs.1.trans hs.2) (not_le.2 hL0)
  set x := γ 0
  set y := γ L
  have hxy : dist x y ≤ L := by simpa using hlen γ 0 L hL0 hγ
  obtain ⟨σ, ℓ, hℓ0, hℓ, hσ0, hσℓ, hσ⟩ : ∃ (σ : ℝ → M) (ℓ : ℝ), 0 ≤ ℓ ∧ ℓ = dist x y ∧
      σ 0 = x ∧ σ ℓ = y ∧ ∀ t ∈ Icc 0 ℓ, IsUnitGeodesicAt g σ t := by
    rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with h0 | h0
    · refine ⟨γ, 0, le_rfl, h0, rfl, dist_eq_zero.1 h0.symm, fun t ht => hγ t ?_⟩
      exact ⟨ht.1, ht.2.trans hL0⟩
    have hball : {z | Manifold.riemannianEDist (𝓡 3) x z ≤ ENNReal.ofReal (dist x y)} =
        Metric.closedBall x (dist x y) := by
      ext z
      rw [mem_ofPred, hd, ENNReal.ofReal_le_ofReal_iff dist_nonneg, Metric.mem_closedBall,
        dist_comm z]
    set C : Set (Space 3) := {w | Real.exp (-2) ≤ ‖w‖ ∧ ‖w‖ ≤ Real.exp 2}
    have hCU : C ⊆ U := fun w hw => by
      have hp : 0 < ‖w‖ := (Real.exp_pos _).trans_le hw.1
      refine mem_shell_of_abs_log_lt (norm_pos_iff.1 hp) (abs_lt.2 ⟨?_, ?_⟩)
      · linarith [(Real.le_log_iff_exp_le hp).2 hw.1]
      · linarith [(Real.log_le_iff_le_exp hp).2 hw.2]
    have hCc : IsCompact C := (isCompact_closedBall (0 : Space 3) (Real.exp 2)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) fun w hw => by simpa using hw.2
    have hcomp : IsCompact (Metric.closedBall x (dist x y)) := by
      refine (hCc.image_of_continuousOn
        (h.contMDiffOn.continuousOn.mono hCU)).of_isClosed_subset Metric.isClosed_closedBall
        fun z hz => ?_
      obtain ⟨b, hb, hbz, hle⟩ := hmid z ((dist_comm x z).trans_le (hz.trans hxy))
      have hp : 0 < ‖b‖ := norm_pos_iff.2 (ne_zero_of_mem_shell hb)
      obtain ⟨h1, h2⟩ := abs_le.1 hle
      exact ⟨b, ⟨(Real.le_log_iff_exp_le hp).1 h1, (Real.log_le_iff_le_exp hp).1 h2⟩, hbz⟩
    obtain ⟨σ, δ, hδ, hσ0, hσℓ, hσ, -⟩ :=
      exists_minimal_geodesic g h0 (hd x y) (hball ▸ hcomp)
    exact ⟨σ, _, h0.le, rfl, hσ0, hσℓ, fun t ht => hσ t ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  -- the geodesic and a minimal one coincide
  obtain ⟨c, J, hc, hJ, hcK, hcv, hc0, hc1, hcs⟩ := hlift γ L hL0 le_rfl rfl hγ
  obtain ⟨d, J', hd', hJ', hdK, hdv, hd0, hd1, hds⟩ := hlift σ ℓ hℓ0 (hℓ.trans_le hxy) hσ0 hσ
  obtain ⟨b, hb, hbx, hbl⟩ := hmid x (by simpa using hL0)
  have hb₀ : b₀ = b := by
    show invFunOn φ U x = b
    rw [← hbx]
    exact h.injOn.leftInvOn_invFunOn hb
  have hbp : 0 < ‖b‖ := norm_pos_iff.2 (ne_zero_of_mem_shell hb)
  obtain ⟨hbl1, hbl2⟩ := abs_le.1 hbl
  have hb1 : Real.exp (-2) ≤ ‖b‖ := (Real.le_log_iff_exp_le hbp).1 hbl1
  have hb2 : ‖b‖ ≤ Real.exp 2 := (Real.log_le_iff_le_exp hbp).1 hbl2
  have he1 : Real.exp (-3) ≤ Real.exp (-2) / 2 := by
    have := Real.add_one_le_exp (1 : ℝ)
    rw [le_div_iff₀ two_pos, show (-2 : ℝ) = -3 + 1 by norm_num, Real.exp_add]
    gcongr
    linarith
  have he2 : Real.exp 2 + Real.exp (-2) / 2 ≤ Real.exp 3 := by
    have h1 := Real.add_one_le_exp (1 : ℝ)
    have h2 : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    have h3 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.exp_add]
    nlinarith
  have hK : ∀ z ∈ K, Real.exp (-3) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp 3 ∧ z ∈ U := fun z hz => by
    rw [Metric.mem_closedBall, hb₀, dist_eq_norm] at hz
    have h1 := norm_sub_norm_le b z
    have h2 := norm_sub_norm_le z b
    rw [norm_sub_rev b z] at h1
    have h3 : Real.exp (-3) ≤ ‖z‖ := by linarith
    have h4 : ‖z‖ ≤ Real.exp 3 := by linarith
    have hzp : 0 < ‖z‖ := (Real.exp_pos _).trans_le h3
    exact ⟨h3, h4, mem_shell_of_abs_log_lt (norm_pos_iff.1 hzp) (abs_lt.2
      ⟨by linarith [(Real.le_log_iff_exp_le hzp).2 h3],
        by linarith [(Real.log_le_iff_le_exp hzp).2 h4]⟩)⟩
  have hbd := fun z (hz : z ∈ K) => hB _ _ ε (by linarith) (h.isNearCylinder (by linarith)) z
    (hK z hz).2.2 (hK z hz).1 (hK z hz).2.1
  obtain ⟨heq, hdeq⟩ := huniq _ U K (h.isMetricOn (by linarith)) (convex_closedBall _ _)
    (fun z hz => (hK z hz).2.2) (fun z hz => (hbd z hz).1) (fun z hz => (hbd z hz).2.1)
    (fun z hz => (hbd z hz).2.2) c d J J' hc hd' hJ hJ' hcK hdK hcv hdv (hc0.trans hd0.symm)
    (by rw [hc1, hd1, hσℓ])
  rw [heq (left_mem_Icc.2 zero_le_one), hdeq (left_mem_Icc.2 zero_le_one), hds] at hcs
  have hLℓ : dist x y = L := by
    rw [← hℓ]
    exact ((pow_left_inj₀ hL0 hℓ0 two_ne_zero).1 (mul_left_cancel₀ hQ.ne' hcs.symm)).symm
  have hle : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, s ≤ t → dist (γ s) (γ t) = t - s := by
    intro s hs t ht hst
    have h1 := hlen γ s t hst fun r hr' => hγ r ⟨hs.1.trans hr'.1, hr'.2.trans ht.2⟩
    have h2 := hlen γ 0 s hs.1 fun r hr' => hγ r ⟨hr'.1, hr'.2.trans hs.2⟩
    have h3 := hlen γ t L ht.2 fun r hr' => hγ r ⟨ht.1.trans hr'.1, hr'.2⟩
    linarith [dist_triangle4 x (γ s) (γ t) y]
  intro s hs t ht
  rcases le_total s t with hst | hst
  · rw [hle s hs t ht hst, abs_of_nonpos (by linarith : s - t ≤ 0)]; ring
  · rw [dist_comm, hle t ht s hs hst, abs_of_nonneg (by linarith : 0 ≤ s - t)]

/-- **Geodesics of small immersed coordinates are minimal.** If coordinates `χ` map an open set
into the ball of radius `r/√Q` about the centre of a neck of scale `Q`, their geodesics go to
minimal segments. -/
theorem exists_pullback_geodesic_minimal :
    ∃ ε₀ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ (M : Type u) [MetricSpace M] [ChartedSpace (Space 3) M]
      [IsManifold (𝓡 3) ∞ M]
      (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)),
      (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
        ∀ x y : M, Manifold.riemannianEDist (𝓡 3) x y = ENNReal.ofReal (dist x y)) →
      ∀ (ε Q : ℝ) (φ : Space 3 → M), ε ≤ ε₀ → IsNeck g ε Q φ → ∀ (a : Space 3), ‖a‖ = 1 →
      ∀ (χ : Space 3 → M) (U : Set (Space 3)), ContMDiffOn (𝓡 3) (𝓡 3) ∞ χ U →
        MapsTo χ U (Metric.ball (φ a) (r / √Q)) → IsMetricOn (pullback g χ) U →
      ∀ (c : ℝ → Space 3) (J : Set ℝ), IsGeodesicOn (pullback g χ) U c J → IsPreconnected J →
        Icc 0 1 ⊆ J → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (χ (c s)) (χ (c t)) =
          |s - t| * √(pullback g χ (c 0) (deriv c 0) (deriv c 0)) := by
  obtain ⟨ε₀, hε₀, c₀, hc₀, hshort⟩ := exists_short_geodesic_minimal.{u}
  refine ⟨ε₀, hε₀, min 1 (c₀ / 2), lt_min one_pos (by positivity),
    fun M _ _ _ g hd ε Q φ hε h a ha χ U hχ hball hmet c J hc hJc hJ => ?_⟩
  have hr : 0 < √Q := Real.sqrt_pos.2 h.scale_pos
  have h0J : (0 : ℝ) ∈ J := hJ (left_mem_Icc.2 zero_le_one)
  set G := pullback g χ
  set b := √(G (c 0) (deriv c 0) (deriv c 0)) with hb
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hpos : ∀ t ∈ J, ∀ v, 0 ≤ G (c t) v v := fun t ht v => by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (hmet.pos _ (hc.mem t ht) v hv).le
  have hspeed : ∀ t ∈ J, G (c t) (deriv c t) (deriv c t) = b ^ 2 := fun t ht => by
    rw [hb, Real.sq_sqrt (hpos 0 h0J _)]
    exact hc.speed_eq hmet hJc ht h0J
  rcases hb0.eq_or_lt with hb' | hb'
  · have hv : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv c t‖ ≤ 0 := fun t ht => by
      refine (norm_eq_zero.2 (by_contra fun hne => ?_)).le
      have := hmet.pos _ (hc.mem t (hJ ht)) _ hne
      rw [hspeed t (hJ ht), ← hb'] at this
      simp at this
    intro s hs t ht
    have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr' => (hc.hasDerivAt r (hJ hr')).hasDerivWithinAt) hv hs ht
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
    rw [this, dist_self, ← hb', mul_zero]
  set γ : ℝ → M := fun s => χ (c (b⁻¹ * s)) with hγdef
  have hmem : ∀ s ∈ Icc 0 b, b⁻¹ * s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨mul_nonneg (inv_nonneg.2 hb0) hs.1, (inv_mul_le_iff₀ hb').2 (by linarith [hs.2])⟩
  have hγball : ∀ s ∈ Icc 0 b, γ s ∈ Metric.ball (φ a) (min 1 (c₀ / 2) / √Q) := fun s hs =>
    hball (hc.mem _ (hJ (hmem s hs)))
  have hunit : ∀ s ∈ Icc 0 b, IsUnitGeodesicAt g γ s := by
    intro s hs
    set u := b⁻¹ * s
    have hu : u ∈ J := hJ (hmem s hs)
    set e := chartAt (Space 3) (χ (c u))
    have he : e ∈ atlas (Space 3) M := chart_mem_atlas _ _
    set O := J ∩ (fun r => χ (c r)) ⁻¹' e.source
    have hO : IsOpen O := ContinuousOn.isOpen_inter_preimage
      (hχ.continuousOn.comp (fun r hr' => (hc.hasDerivAt r hr').continuousAt.continuousWithinAt)
        hc.mem) hc.isOpen e.open_source
    have huO : u ∈ O := ⟨hu, mem_chart_source _ _⟩
    have hpb : ∀ r ∈ O, ContDiffAt ℝ ∞ (e ∘ χ) (c r) ∧
        PullsBackNear G (chartMetric g.inner e) (e ∘ χ) (c r) := fun r hr' => by
      have hrf : OpenPartialHomeomorph.refl (Space 3) ∈ atlas (Space 3) (Space 3) := by simp
      obtain ⟨h1, h2⟩ := pullsBackNear_chartMetric_comap (N := Space 3) (M := M)
        (fun z => pullback g χ z) g.inner hrf he (y := c r) (mem_univ _) hr'.2
        hmet.isOpen (hc.mem r hr'.1) hχ (fun z _ v w => rfl)
      rw [chartMetric_refl] at h2
      exact ⟨h1, h2⟩
    obtain ⟨hgeo, hd'⟩ := (hc.mono hO inter_subset_left).comp (τ := e ∘ χ) hmet
      (isMetricOn_chartMetric g he) (fun r hr' => (hpb r hr').1.of_le (WithTop.coe_le_coe.2 le_top))
      (fun r hr' => e.map_source hr'.2) (fun r hr' => (hpb r hr').2)
    obtain ⟨hgeo', hd''⟩ := hgeo.comp_mul b⁻¹
    refine IsUnitGeodesicAt.of_chart he (J := (fun r => b⁻¹ * r) ⁻¹' O) huO
      (fun r hr' => hr'.2) hgeo' ?_
    show chartMetric g.inner e (e (γ s)) (deriv (fun r => ((e ∘ χ) ∘ c) (b⁻¹ * r)) s)
      (deriv (fun r => ((e ∘ χ) ∘ c) (b⁻¹ * r)) s) = 1
    rw [hd'' s huO, hd' u huO]
    simp only [map_smul, smul_apply, smul_eq_mul]
    have := (hpb u huO).2.self_of_nhds (deriv c u) (deriv c u)
    rw [hspeed u hu] at this
    simp only [Function.comp_apply, γ] at this ⊢
    rw [← this]
    field_simp
  set L := min b (c₀ / √Q) with hL
  have hL0 : 0 ≤ L := le_min hb0 (by positivity)
  have hLb : L ≤ b := min_le_left _ _
  have hx : dist (φ a) (γ 0) ≤ 1 / √Q := by
    rw [dist_comm]
    exact (hγball 0 (left_mem_Icc.2 hb0)).le.trans (by gcongr; exact min_le_left _ _)
  have hmin := hshort M g hd ε Q φ hε h a ha γ L (min_le_right _ _) hx
    fun r hr' => hunit r ⟨hr'.1, hr'.2.trans hLb⟩
  have hLeq : L = b := by
    refine le_antisymm hLb (le_of_not_gt fun hlt => ?_)
    have hLc : L = c₀ / √Q := by
      rcases min_choice b (c₀ / √Q) with h1 | h1
      · rw [← hL] at h1; linarith
      · exact h1
    have h1 := hmin 0 (left_mem_Icc.2 hL0) L (right_mem_Icc.2 hL0)
    have h2 := hγball 0 (left_mem_Icc.2 hb0)
    have h3 := hγball L ⟨hL0, hLb⟩
    rw [Metric.mem_ball] at h2 h3
    have h4 := dist_triangle_right (γ 0) (γ L) (φ a)
    rw [zero_sub, abs_neg, abs_of_nonneg hL0] at h1
    have h5 : min 1 (c₀ / 2) / √Q + min 1 (c₀ / 2) / √Q ≤ c₀ / √Q := by
      rw [← add_div]
      gcongr
      linarith [min_le_right 1 (c₀ / 2)]
    linarith
  intro s hs t ht
  have hst : ∀ r ∈ Icc (0 : ℝ) 1, b * r ∈ Icc 0 L ∧ γ (b * r) = χ (c r) := fun r hr' => by
    rw [hLeq]
    exact ⟨⟨mul_nonneg hb0 hr'.1, mul_le_of_le_one_right hb0 hr'.2⟩,
      by simp [γ, inv_mul_cancel_left₀ hb'.ne']⟩
  obtain ⟨hs', hsv⟩ := hst s hs
  obtain ⟨ht', htv⟩ := hst t ht
  rw [← hsv, ← htv, hmin _ hs' _ ht', ← mul_sub, abs_mul, abs_of_nonneg hb0, mul_comm]

end Surgery

end Riemannian
