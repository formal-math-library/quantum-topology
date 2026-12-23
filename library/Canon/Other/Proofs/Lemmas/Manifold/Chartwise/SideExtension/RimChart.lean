import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.DiscChart
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.Schoenflies
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LoopBridge.LevelDisc
import Canon.Other.Proofs.Lemmas.Topology.SphereDegree

/-!
# A disc chart with rim in a band

A circle in the compact regular zero set of a function that bounds a singular disc where the
function is nonnegative bounds one that
meets the edge in the circle only. The loop theorem, applied in the open set made of a band about
the circle and the inside of the side, then gives an embedded disc, and a chart round it in which
its rim at a small height is a loop winding once round the band.

## Main results

* `Canon.Chartwise.exists_pushed_disc`: the singular disc pushed into the side;
* `Canon.Chartwise.exists_rimChart`: the chart.
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff unitInterval Real

namespace Canon.Chartwise

variable {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- A disc where a function with compact regular zero set is nonnegative can be pushed to meet
the zero set in its rim only. -/
theorem exists_pushed_disc {h : N → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (hS : IsCompact {x | h x = 0}) {F : ℂ → N}
    (hF : ContinuousOn F (closedBall 0 1)) (hF0 : ∀ z ∈ closedBall 0 1, 0 ≤ h (F z)) :
    ∃ F' : ℂ → N, ContinuousOn F' (closedBall 0 1) ∧ (∀ z, ‖z‖ < 1 → 0 < h (F' z)) ∧
      ∀ z, ‖z‖ = 1 → F' z = F z := by
  set K := F '' closedBall 0 1
  have hK : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn hF
  have hK0 : ∀ y ∈ K, 0 ≤ h y := fun y ⟨z, hz, hzy⟩ => hzy ▸ hF0 z hz
  obtain ⟨Φ, X, δ, Ω, hc, hSΩ, -, hδ⟩ := exists_isFlowCollar isOpen_univ hh.contMDiffOn
    hS (subset_univ _) hreg fun _ hx => hx
  set far := K \ (Ω ∩ h ⁻¹' Iio (δ / 2))
  have hfar : IsCompact far := hK.diff (hc.isOpen.inter (isOpen_Iio.preimage hh.continuous))
  have hfarpos : ∀ y ∈ far, 0 < h y := fun y hy =>
    (hK0 y hy.1).lt_of_ne fun h0 => hy.2 ⟨hSΩ h0.symm, by simp [← h0, hδ]⟩
  obtain ⟨η₀, hη₀, hη⟩ := Metric.eventually_nhds_iff.1
    (hfar.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun s y => 0 < h (Φ s y)) fun y hy =>
      ((hh.continuous.comp hc.continuous_flow).tendsto (0, y)).eventually_const_lt
        (by rw [comp_apply, hc.zero]; exact hfarpos y hy))
  set η := min (η₀ / 2) (δ / 4)
  have hη0 : 0 < η := lt_min (half_pos hη₀) (by linarith)
  have hpos : ∀ s ∈ Ioc 0 η, ∀ y ∈ K, 0 < h (Φ s y) := fun s hs y hy => by
    by_cases hyf : y ∈ far
    · refine hη ?_ y hyf
      rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
      linarith [hs.2, min_le_left (η₀ / 2) (δ / 4)]
    · obtain ⟨hyΩ, hyδ⟩ := not_not.1 fun h' => hyf ⟨hy, h'⟩
      have hy0 : 0 ≤ h y := hK0 y hy
      rw [(hc.move y hyΩ s (abs_lt.2 ⟨by linarith [hs.1], by
        linarith [hs.2, min_le_right (η₀ / 2) (δ / 4), show h y < δ / 2 from hyδ]⟩)).2]
      linarith [hs.1]
  refine ⟨fun z => Φ (η * (1 - ‖z‖)) (F z), ?_, fun z hz => ?_, fun z hz => ?_⟩
  · exact hc.continuous_flow.comp_continuousOn
      ((continuous_const.mul (continuous_const.sub continuous_norm)).continuousOn.prodMk hF)
  · refine hpos _ ⟨mul_pos hη0 (by linarith), ?_⟩ _
      (mem_image_of_mem F (mem_closedBall_zero_iff.2 hz.le))
    exact mul_le_of_le_one_right hη0.le (by linarith [norm_nonneg z])
  · simp [hz, hc.zero]

/-- A map of the circle into the unit circle that extends over the disc is null-homotopic. -/
private lemma nullhomotopic_of_extension {Y : Type*} [TopologicalSpace Y]
    {g : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Y)}
    (G : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, Y))
    (hG : ∀ z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      G ⟨z, sphere_subset_closedBall z.2⟩ = g z) : g.Nullhomotopic := by
  have hmem : ∀ (s : I) (z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
      (1 - (s : ℝ)) • (z : EuclideanSpace ℝ (Fin 2)) ∈ closedBall 0 1 := fun s z => by
    rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 z.2, mul_one,
      Real.norm_eq_abs, abs_of_nonneg (by linarith [s.2.2])]
    linarith [s.2.1]
  refine ⟨G ⟨0, mem_closedBall_self zero_le_one⟩, ⟨{
    toFun := fun q => G ⟨_, hmem q.1 q.2⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun z => ?_
    map_one_left := fun z => ?_ }⟩⟩
  · rw [← hG z]
    exact congrArg G (Subtype.ext (by simp))
  · exact congrArg G (Subtype.ext (by simp))

/-- The value of a nowhere vanishing complex function on the unit circle. -/
private def phase {X : Type*} [TopologicalSpace X] (v : X → ℂ) (hv : Continuous v)
    (hv0 : ∀ x, v x ≠ 0) : C(X, sphere (0 : ℂ) 1) :=
  ⟨fun x => ⟨‖v x‖⁻¹ • v x, by simp [hv0 x]⟩,
    ((hv.norm.inv₀ fun x => norm_ne_zero_iff.2 (hv0 x)).smul hv).subtype_mk _⟩

/-- A circle of a band on the edge of a side which bounds a singular disc meeting the edge in the
circle only gives, at every small height, a chart round a disc of points higher than that height
whose rim is a loop of the band at that height winding round it. -/
theorem exists_rimChart {h : N → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) {r R δ : ℝ} (hr : 0 < r)
    {β : OpenPartialHomeomorph (ℂ × ℝ) N}
    (hβsrc : β.source = {p | ‖p.1‖ ∈ Ioo r R ∧ |p.2| < δ})
    (hβh : ∀ p ∈ β.source, h (β p) = p.2)
    (hβ : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ β β.source)
    (hβ' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ β.symm β.target) {F : ℂ → N}
    (hF : ContinuousOn F (closedBall 0 1)) (hF0 : ∀ z, ‖z‖ < 1 → 0 < h (F z))
    (hF1 : ∀ z, ‖z‖ = 1 → (z, 0) ∈ β.source ∧ F z = β (z, 0)) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε < ε₀ → ∃ (e : OpenPartialHomeomorph (ℂ × ℝ) N) (c : ℝ → ℂ),
      ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e e.source ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e.symm e.target ∧
      closedBall 0 1 ×ˢ {0} ⊆ e.source ∧ PlaneCurves.IsLoop c ∧ (∀ t, ‖c t‖ ∈ Ioo r R) ∧
      (¬ ∃ v : ℂ → ℂ, ContinuousOn v (closedBall 0 1) ∧ (∀ z ∈ closedBall 0 1, v z ≠ 0) ∧
        ∀ t, v (circleMap 0 1 (2 * π * t)) = c t) ∧
      (∀ z, ‖z‖ < 1 → ε < h (e (z, 0))) ∧
      (∀ t, (c t, ε) ∈ β.source ∧ e (circleMap 0 1 (2 * π * t), 0) = β (c t, ε)) ∧
      ∀ z, ‖z‖ = 1 → fderiv ℝ (fun w => h (e (w, 0))) z ≠ 0 := by
  set W : Set N := β.target ∪ {x | 0 < h x}
  have hW : IsOpen W := β.open_target.union (isOpen_lt continuous_const hh.continuous)
  have hlev : ∀ {y}, y ∈ W → h y = 0 → y ∈ β.target := fun {y} hy h0 =>
    hy.resolve_right fun hp => (h0 ▸ hp : (0 : ℝ) < 0).false
  have hne : ∀ {p}, p ∈ β.source → p.1 ≠ 0 := fun {p} hp h0 => by
    rw [hβsrc] at hp
    have := hp.1.1
    rw [h0, norm_zero] at this
    linarith
  let u : C({x // x ∈ W ∧ h x = 0}, sphere (0 : ℂ) 1) := phase (fun x => (β.symm x.1).1)
    (continuous_fst.comp (β.continuousOn_symm.comp_continuous continuous_subtype_val
      fun x => hlev x.2.1 x.2.2)) fun x => hne (β.map_target (hlev x.2.1 x.2.2))
  let i₂ : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  have hi : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ‖i₂.symm p‖ = 1 := fun p => by
    rw [i₂.symm.norm_map, mem_sphere_zero_iff_norm.1 p.2]
  have hcir : ∀ z, ‖z‖ = 1 → F z ∈ W ∧ h (F z) = 0 := fun z hz => by
    obtain ⟨h1, h2⟩ := hF1 z hz
    exact ⟨Or.inl (h2 ▸ β.map_source h1), by rw [h2, hβh _ h1]⟩
  let γ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {x // x ∈ W ∧ h x = 0}) :=
    ⟨fun p => ⟨F (i₂.symm p), hcir _ (hi p)⟩,
      (hF.comp_continuous (i₂.symm.continuous.comp continuous_subtype_val)
        fun p => mem_closedBall_zero_iff.2 (hi p).le).subtype_mk _⟩
  have hnull : ¬ (u.comp γ).Nullhomotopic := fun hn => by
    let s : C(sphere (0 : ℂ) 1, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      ⟨fun z => ⟨i₂ z, by simp [mem_sphere_zero_iff_norm.1 z.2]⟩, by fun_prop⟩
    have hid : (u.comp γ).comp s = ContinuousMap.id _ := by
      ext z : 1
      refine Subtype.ext ?_
      have h1 := mem_sphere_zero_iff_norm.1 z.2
      change ‖(β.symm (F (i₂.symm (i₂ (z : ℂ))))).1‖⁻¹ • (β.symm (F (i₂.symm (i₂ (z : ℂ))))).1 = z
      rw [i₂.symm_apply_apply, (hF1 _ h1).2, β.left_inv (hF1 _ h1).1]
      simp [h1]
    exact not_nullhomotopic_id_sphere (E := ℂ) (hid ▸ hn.comp_left s)
  obtain ⟨O, G, φ, d, hO, hOW, hG, hφ, hφi, hrange, hrim, hdG, hind, hd, hess⟩ :=
    exists_smooth_levelDisc_of_map hW hh.contMDiffOn (fun x _ => hreg x)
      (F := fun p => F (i₂.symm p))
      (hF.comp i₂.symm.continuous.continuousOn fun p hp => by simpa using hp)
      (fun p hp => by
        have hp' : ‖i₂.symm p‖ ≤ 1 := by simpa using hp
        rcases hp'.lt_or_eq with h1 | h1
        · exact ⟨Or.inr (hF0 _ h1), (hF0 _ h1).le⟩
        · exact ⟨(hcir _ h1).1, (hcir _ h1).2.ge⟩)
      γ (fun p => rfl) u hnull
  obtain ⟨ε₀, hε₀, hdisc⟩ := exists_discChart hO hG hh.contMDiffOn hφ hφi hrange hrim hdG hind
    (fun y hy h0 => by
      by_contra! hall
      exact hreg y h0 (ContinuousLinearMap.ext hall))
    β.open_target fun y hy h0 => hlev (hOW (hrange.subset hy).1) h0
  refine ⟨ε₀, hε₀, fun ε hε hεlt => ?_⟩
  obtain ⟨j, e, -, hjr, hjeq, hjlt, hjΩ, hjd, hej, -, -, hes, hes'⟩ := hdisc ε hε hεlt
  have hsrc : closedBall 0 1 ×ˢ {0} ⊆ e.source := fun ⟨z, t⟩ ⟨hz, (ht : t = 0)⟩ =>
    ht ▸ (hej z (mem_closedBall_zero_iff.1 hz)).1
  let γ₁ : ℝ → ℂ × ℝ := fun t => (circleMap 0 1 (2 * π * t), 0)
  have hcir₁ : ∀ t, ‖circleMap (0 : ℂ) 1 (2 * π * t)‖ = 1 := fun t => by simp
  have hγ₁ : ∀ t, γ₁ t ∈ e.source := fun t => (hej _ (hcir₁ t).le).1
  have heβ : ∀ t, e (γ₁ t) ∈ β.target ∧ h (e (γ₁ t)) = ε := fun t => by
    rw [(hej _ (hcir₁ t).le).2]
    exact ⟨hjΩ _ (hcir₁ t).ge, (hjeq _).2 (hcir₁ t)⟩
  let c : ℝ → ℂ := fun t => (β.symm (e (γ₁ t))).1
  have hq : ∀ t, β.symm (e (γ₁ t)) = (c t, ε) := fun t => by
    have h1 := hβh _ (β.map_target (heβ t).1)
    rw [β.right_inv (heβ t).1, (heβ t).2] at h1
    exact Prod.ext rfl h1.symm
  have hcs : ∀ t, (c t, ε) ∈ β.source := fun t => hq t ▸ β.map_target (heβ t).1
  have hcβ : ∀ t, e (γ₁ t) = β (c t, ε) := fun t => by rw [← hq t, β.right_inv (heβ t).1]
  have hcir₂ : ContDiff ℝ ∞ γ₁ := PlaneCurves.isLoop_circle.contDiff.prodMk contDiff_const
  have hψ : ContDiff ℝ ∞ fun t => β.symm (e (γ₁ t)) := contMDiff_iff_contDiff.1 fun t =>
    (hβ'.contMDiffAt (β.open_target.mem_nhds (heβ t).1)).comp t
      ((hes.contMDiffAt (e.open_source.mem_nhds (hγ₁ t))).comp t hcir₂.contMDiff.contMDiffAt)
  have hloop : PlaneCurves.IsLoop c := by
    refine ⟨contDiff_fst.comp hψ, fun t => ?_, fun s t hst => ?_, fun t hd0 => ?_⟩
    · change (β.symm (e (γ₁ (t + 1)))).1 = _
      rw [show γ₁ (t + 1) = γ₁ t from Prod.ext (PlaneCurves.isLoop_circle.periodic t) rfl]
    · have h1 : γ₁ s = γ₁ t := e.injOn (hγ₁ s) (hγ₁ t) (by rw [hcβ, hcβ, hst])
      exact PlaneCurves.isLoop_circle.inj s t (congrArg Prod.fst h1)
    · have hc1 : HasDerivAt (fun t => ((c t, ε) : ℂ × ℝ)) (0, 0) t :=
        (hd0 ▸ ((contDiff_fst.comp hψ).differentiable (by simp) t).hasDerivAt).prodMk
          (hasDerivAt_const t ε)
      have hback : DifferentiableAt ℝ (fun p => e.symm (β p)) (c t, ε) :=
        (contMDiffAt_iff_contDiffAt.1 ((hes'.contMDiffAt (e.open_target.mem_nhds
          (hcβ t ▸ e.map_source (hγ₁ t)))).comp (c t, ε)
          (hβ.contMDiffAt (β.open_source.mem_nhds (hcs t))))).differentiableAt (by simp)
      have h2 := (hback.hasFDerivAt.comp_hasDerivAt t hc1)
      have h3 : (fun p => e.symm (β p)) ∘ (fun t => ((c t, ε) : ℂ × ℝ)) = γ₁ := funext fun t => by
        rw [comp_apply, ← hcβ t, e.left_inv (hγ₁ t)]
      rw [h3, show ((0 : ℂ), (0 : ℝ)) = 0 from rfl, map_zero] at h2
      have h4 := ((PlaneCurves.isLoop_circle.contDiff.differentiable (by simp) t).hasDerivAt.prodMk
        (hasDerivAt_const t (0 : ℝ))).unique h2
      exact PlaneCurves.isLoop_circle.deriv_ne t (congrArg Prod.fst h4)
  refine ⟨e, c, hes, hes', hsrc, hloop, fun t => (hβsrc.subset (hcs t)).1, ?_,
    fun z hz => ?_, fun t => ⟨hcs t, hcβ t⟩, fun z hz hk => ?_⟩
  · rintro ⟨v, hv, hv0, hvc⟩
    refine hess ?_
    have hmem : ∀ p, φ p ∈ O ∧ G (φ p) = 0 ∧ 0 ≤ h (φ p) := fun p =>
      hrange.subset (mem_range_self p)
    have hhigh : ∀ p, ε ≤ h (φ p) →
        ∃ z, ‖z‖ ≤ 1 ∧ φ p = e (z, 0) ∧ (e.symm (φ p)).1 = z := fun p hp => by
      obtain ⟨z, hz⟩ := hjr.superset ⟨(hmem p).1, (hmem p).2.1, hε.trans_le hp⟩
      have hz1 : ‖z‖ ≤ 1 := by
        rcases hp.lt_or_eq with h1 | h1
        · exact ((hjlt z).1 (hz ▸ h1)).le
        · exact ((hjeq z).1 (hz ▸ h1.symm)).le
      refine ⟨z, hz1, by rw [(hej z hz1).2, hz], ?_⟩
      rw [← hz, ← (hej z hz1).2, e.left_inv (hej z hz1).1]
    have hlow : ∀ p, h (φ p) ≤ ε → φ p ∈ β.target := fun p hp => by
      rcases (hmem p).2.2.lt_or_eq with h1 | h1
      · obtain ⟨z, hz⟩ := hjr.superset ⟨(hmem p).1, (hmem p).2.1, h1⟩
        refine hz ▸ hjΩ z (not_lt.1 fun h2 => ?_)
        exact (hp.trans_lt (hz ▸ (hjlt z).2 h2)).false
      · exact hlev (hOW (hmem p).1) h1.symm
    let w : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℂ := fun p =>
      if h (φ p) ≤ ε then (β.symm (φ p)).1 else v (e.symm (φ p)).1
    have hw : Continuous w := continuous_if_le (hh.continuous.comp hφ) continuous_const
      (continuous_fst.comp_continuousOn (β.continuousOn_symm.comp hφ.continuousOn hlow))
      (hv.comp (continuous_fst.comp_continuousOn (e.continuousOn_symm.comp hφ.continuousOn
          fun p hp => by
            obtain ⟨z, hz, hpz, -⟩ := hhigh p hp
            exact hpz ▸ e.map_source (hej z hz).1))
        fun p hp => by
          obtain ⟨z, hz, -, hzz⟩ := hhigh p hp
          show (e.symm (φ p)).1 ∈ _
          rw [hzz]
          exact mem_closedBall_zero_iff.2 hz)
      fun p hp => by
        obtain ⟨z, hz, hpz, hzz⟩ := hhigh p hp.ge
        have hz1 : ‖z‖ = 1 := (hjeq z).1 (by rw [← (hej z hz).2, ← hpz]; exact hp)
        obtain ⟨t, rfl⟩ : ∃ t, circleMap 0 1 (2 * π * t) = z := by
          obtain ⟨θ, hθ⟩ := (range_circleMap 0 1).superset
            (mem_sphere_zero_iff_norm.2 (hz1.trans abs_one.symm) : z ∈ sphere (0 : ℂ) |(1 : ℝ)|)
          exact ⟨θ / (2 * π), by rw [← hθ]; congr 1; field_simp⟩
        rw [hzz, hvc, hpz, hcβ t, β.left_inv (hcs t)]
    have hw0 : ∀ p, w p ≠ 0 := fun p => by
      by_cases hp : h (φ p) ≤ ε
      · simp only [w, if_pos hp]
        exact hne (β.map_target (hlow p hp))
      · obtain ⟨z, hz, -, hzz⟩ := hhigh p (not_le.1 hp).le
        simp only [w, if_neg hp, hzz]
        exact hv0 z (mem_closedBall_zero_iff.2 hz)
    refine nullhomotopic_of_extension (phase w hw hw0) fun z => Subtype.ext ?_
    have h0 : h (φ ⟨z, sphere_subset_closedBall z.2⟩) = 0 :=
      (hrim _).2 (mem_sphere_zero_iff_norm.1 z.2)
    change ‖w _‖⁻¹ • w _ = ‖(β.symm (d z : N)).1‖⁻¹ • (β.symm (d z : N)).1
    simp only [w, h0, hε.le, if_true, hd z]
  · rw [(hej z hz.le).2]
    exact (hjlt z).2 hz
  · refine hjd z hz ?_
    by_contra h1
    have hdj : DifferentiableAt ℝ (h ∘ j) z :=
      by_contra fun h2 => h1 (fderiv_zero_of_not_differentiableAt h2)
    have hin : (z, (0 : ℝ)) ∈ e.source := (hej z hz.le).1
    have hk' : DifferentiableAt ℝ (fun w => h (e (w, 0))) z :=
      (contMDiffAt_iff_contDiffAt.1 ((hh.contMDiffAt.comp (z, 0)
        (hes.contMDiffAt (e.open_source.mem_nhds hin))).comp z
        (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt)).differentiableAt (by simp)
    refine h1 (((uniqueDiffOn_convex (convex_closedBall 0 1)
      ⟨0, interior_mono ball_subset_closedBall (by simp [isOpen_ball.interior_eq])⟩) z
      (mem_closedBall_zero_iff.2 hz.le)).eq (hdj.hasFDerivAt.hasFDerivWithinAt) ?_)
    exact (hk ▸ hk'.hasFDerivAt).hasFDerivWithinAt.congr
      (fun w hw => congrArg h (hej w (mem_closedBall_zero_iff.1 hw)).2.symm)
      (congrArg h (hej z hz.le).2.symm)

end Canon.Chartwise
