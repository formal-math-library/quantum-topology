import Canon.Other.Proofs.Lemmas.Analysis.CriticalBand
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Position.Turn
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Start.Tube

/-!
# A spanning map turned at the ends of a run

A run of a knot of generic height is an interval between a critical height of minima and one of
maxima without critical heights inside. Turned about the knot, a spanning map has its surface go
down at the upper end and up at the lower one, and near the knot regular for the height.

## Main definitions

* `Canon.Sutured.IsRun`, `Canon.Sutured.SpanningMap.IsTurned`

## Main results

* `Canon.Sutured.exists_isRun`
* `Canon.Sutured.SpanningMap.exists_isTurned`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.Sutured

open ThinPosition

/-- Critical heights `a < b` of a knot, the lower of minima, the upper of maxima, with none
between. -/
structure IsRun (K : Knot) (a b : ℝ) : Prop where
  generic : HasGenericHeight K
  lt : a < b
  neg_one_lt : -1 < a
  lt_one : b < 1
  mem_left : a ∈ ThinPosition.height K '' critical K
  mem_right : b ∈ ThinPosition.height K '' critical K
  notMem : ∀ c ∈ ThinPosition.height K '' critical K, c ∉ Ioo a b
  second_left : ∀ t, deriv (ThinPosition.height K) t = 0 → ThinPosition.height K t = a →
    0 < deriv (deriv (ThinPosition.height K)) t
  second_right : ∀ t, deriv (ThinPosition.height K) t = 0 → ThinPosition.height K t = b →
    deriv (deriv (ThinPosition.height K)) t < 0

/-- A knot of generic height has a run. -/
theorem exists_isRun {K : Knot} (hK : HasGenericHeight K) : ∃ a b, IsRun K a b := by
  set h := ThinPosition.height K
  obtain ⟨tm, tM, hd₁, hdd₁, hd₂, hdd₂, hlt, hgap⟩ :=
    hK.simple.exists_minimum_below_maximum (contDiff_height K) one_pos (periodic_height K)
  have hper : Periodic (fun t => (h t, deriv h t, deriv (deriv h) t)) 1 := fun t => by
    have hd : Periodic (deriv h) 1 := fun x => by
      rw [← deriv_comp_add_const h (1 : ℝ) x, funext (periodic_height K)]
    refine Prod.ext (periodic_height K t) (Prod.ext (hd t) ?_)
    show deriv (deriv h) (t + 1) = deriv (deriv h) t
    rw [← deriv_comp_add_const (deriv h) (1 : ℝ) t, funext hd]
  have hrep : ∀ t, deriv h t = 0 → ∃ t' ∈ critical K,
      h t = h t' ∧ deriv (deriv h) t = deriv (deriv h) t' := fun t ht => by
    obtain ⟨t', ht', e⟩ := hper.exists_mem_Ico₀ one_pos t
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    obtain ⟨e₂, e₃⟩ := Prod.ext_iff.1 e₂
    exact ⟨t', ⟨ht', e₂.symm.trans ht⟩, e₁, e₃⟩
  have hsame : ∀ s t, deriv h s = 0 → deriv h t = 0 → h s = h t →
      deriv (deriv h) s = deriv (deriv h) t := fun s t hs ht he => by
    obtain ⟨s', hs', e₁, e₂⟩ := hrep s hs
    obtain ⟨t', ht', f₁, f₂⟩ := hrep t ht
    rw [e₂, f₂, hK.injOn hs' ht' (e₁.symm.trans (he.trans f₁))]
  have hpole : ∀ t, h t ∈ Ioo (-1 : ℝ) 1 := fun t => by
    have hu : 0 < ‖K.curve t‖ ^ 2 := pow_pos (norm_pos_iff.2 (hK.curve_ne_zero t)) 2
    show ThinPosition.height K t ∈ _
    rw [height_eq, mem_Ioo]
    constructor
    · have : 2 / (‖K.curve t‖ ^ 2 + 1) < 2 := by
        rw [div_lt_iff₀ (by linarith)]; nlinarith
      linarith
    · have : 0 < 2 / (‖K.curve t‖ ^ 2 + 1) := by positivity
      linarith
  obtain ⟨sm, hsm, em, -⟩ := hrep tm hd₁
  obtain ⟨sM, hsM, eM, -⟩ := hrep tM hd₂
  exact ⟨h tm, h tM, hK, hlt, (hpole tm).1, (hpole tM).2, ⟨sm, hsm, em.symm⟩, ⟨sM, hsM, eM.symm⟩,
    fun c ⟨t, ht, e⟩ => e ▸ hgap t ht.2,
    fun t ht he => by rw [hsame t tm ht hd₁ he]; exact hdd₁,
    fun t ht he => by rw [hsame t tM ht hd₂ he]; exact hdd₂⟩

namespace IsRun

variable {K : Knot} {a b : ℝ} (h : IsRun K a b) (T : SpanningMap K)
include h

theorem Icc_subset : Icc a b ⊆ Ioo (-1 : ℝ) 1 := fun _ hc =>
  ⟨h.neg_one_lt.trans_le hc.1, hc.2.trans_lt h.lt_one⟩

/-- The height along the core has no critical value inside the run. -/
theorem notMem_core {s : ℝ} (hs : deriv (fun u => tubeHeight T.tube (u, 0)) s = 0) :
    tubeHeight T.tube (s, 0) ∉ Ioo a b :=
  h.notMem _ (tubeHeight_core_mem_critical T.isOpenEmbedding T.isLocalDiffeomorph
    T.coreCircle_tube hs)

/-- Critical points of the height along the core at the upper end are maxima, at the lower end
minima. -/
theorem second_core {s : ℝ} (hs : deriv (fun u => tubeHeight T.tube (u, 0)) s = 0) :
    (tubeHeight T.tube (s, 0) = a →
      0 < deriv (deriv fun u => tubeHeight T.tube (u, 0)) s) ∧
    (tubeHeight T.tube (s, 0) = b →
      deriv (deriv fun u => tubeHeight T.tube (u, 0)) s < 0) := by
  obtain ⟨p, hp, hts⟩ : T.tube (Circle.exp s, 0) ∈ toSphereThree '' range K.curve := by
    rw [← Knot.image_eq_range]
    exact T.coreCircle_tube.subset (⟨_, rfl⟩ : _ ∈ coreCircle T.tube)
  obtain ⟨t, rfl⟩ := hp
  obtain ⟨c, hc, h1, h2⟩ :=
    exists_deriv_eq_mul T.isOpenEmbedding T.isLocalDiffeomorph T.coreCircle_tube hts
  have ht : deriv (ThinPosition.height K) t = 0 := by rw [h1, hs, zero_mul]
  have he : ThinPosition.height K t = tubeHeight T.tube (s, 0) :=
    congrArg (fun x : SphereThree => x.1 3) hts
  have hc2 : 0 < c ^ 2 := pow_two_pos_of_ne_zero hc
  refine ⟨fun ha => ?_, fun hb => ?_⟩
  · have := h.second_left t ht (he.trans ha)
    rw [h2 hs] at this
    exact (mul_pos_iff_of_pos_right hc2).1 this
  · have := h.second_right t ht (he.trans hb)
    rw [h2 hs] at this
    exact (mul_neg_iff.1 this).elim (fun h => absurd h.2 hc2.le.not_gt) And.left

/-- Both ends are reached at critical points along the core. -/
theorem exists_core_right : ∃ s, deriv (fun u => tubeHeight T.tube (u, 0)) s = 0 ∧
    tubeHeight T.tube (s, 0) = b := by
  obtain ⟨t, ht, e⟩ := h.mem_right
  obtain ⟨s, hs, hd, -⟩ :=
    exists_angle_of_critical T.isOpenEmbedding T.isLocalDiffeomorph T.coreCircle_tube ht.2
  exact ⟨s, hd, (congrArg (fun x : SphereThree => x.1 3) hs).trans e⟩

theorem exists_core_left : ∃ s, deriv (fun u => tubeHeight T.tube (u, 0)) s = 0 ∧
    tubeHeight T.tube (s, 0) = a := by
  obtain ⟨t, ht, e⟩ := h.mem_left
  obtain ⟨s, hs, hd, -⟩ :=
    exists_angle_of_critical T.isOpenEmbedding T.isLocalDiffeomorph T.coreCircle_tube ht.2
  exact ⟨s, hd, (congrArg (fun x : SphereThree => x.1 3) hs).trans e⟩

end IsRun

namespace SpanningMap

variable {K : Knot}

/-- The surface goes down at the upper end of the run and up at the lower one, and is regular for
the height within radius one. -/
structure IsTurned (T : SpanningMap K) (a b : ℝ) : Prop where
  down : ∀ s, deriv (fun u => tubeHeight T.tube (u, 0)) s = 0 → tubeHeight T.tube (s, 0) = b →
    fderiv ℝ (tubeHeight T.tube) (s, 0) (0, 1) < 0
  up : ∀ s, deriv (fun u => tubeHeight T.tube (u, 0)) s = 0 → tubeHeight T.tube (s, 0) = a →
    0 < fderiv ℝ (tubeHeight T.tube) (s, 0) (0, 1)
  regular : ∀ z : Circle, ∀ r ∈ Ioc (0 : ℝ) 1,
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((T.angle y).im, levelHeight y))
      (T.tube (z, (r : ℂ))))

/-- A motion fixing the knot turns a spanning map whose tube leaves an open set free. -/
theorem exists_isTurned (S : SpanningMap K) {U : Set SphereThree} (hU : IsOpen U)
    (hne : U.Nonempty) (hdisj : ∀ x ∈ U, x ∉ range S.tube) {a b : ℝ} (h : IsRun K a b) :
    ∃ (D : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) (hD : IsOrientationPreserving
        (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3) D)
      (hfix : ∀ x ∈ K.1.sphereImage, D x = x),
      (S.transport D hD ((image_congr hfix).trans (image_id' _))).IsTurned a b := by
  classical
  obtain ⟨hpole, hfin⟩ := finite_critical_tubeHeight_core S.isOpenEmbedding
    S.isLocalDiffeomorph S.coreCircle_tube h.generic
  obtain ⟨Φ, hΦ, hΦ0, hΦh, hturn⟩ := exists_turn_transverse S.isOpenEmbedding
    S.isLocalDiffeomorph hpole hfin {1} 1
    (σ := fun z => if (S.tube (z, 0)).1 3 = b then -1 else 1)
    fun z => by split_ifs <;> norm_num
  have hΦK : ∀ p ∈ K.1.sphereImage, Φ p = p := fun p hp => by
    obtain ⟨z, rfl⟩ := S.coreCircle_tube.symm ▸ hp
    exact hΦ0 z
  have hΦo := hΦ.isOrientationPreserving (ManifoldOrientation.sphere 3)
  obtain ⟨D₁, rfl⟩ := hΦ.exists_diffeomorph
  set T₁ := S.transport D₁ hΦo ((image_congr hΦK).trans (image_id' _))
  have hh : ∀ s, tubeHeight T₁.tube (s, 0) = tubeHeight S.tube (s, 0) := hΦh
  have hd : (fun s => tubeHeight T₁.tube (s, 0)) = fun s => tubeHeight S.tube (s, 0) := funext hh
  obtain ⟨δ, hδ, -, hray⟩ := exists_standardEnd (f := T₁.tube) T₁.isLocalDiffeomorph
    (fun z => by show (D₁ (S.tube (z, 0))).1 3 ^ 2 ≠ 1; rw [hΦ0]; exact hpole z)
    (Z := {1}) isCompact_singleton fun s hs u hu => by
      rw [mem_singleton_iff.1 hu, ← Circle.coe_one]
      exact (hturn s (by rwa [← hd])).1 1 (Finset.mem_singleton_self 1)
  set r := min δ 1
  have hr : 0 < r := lt_min hδ one_pos
  obtain ⟨D₂, hD₂, hfix₂, hang, htube, -⟩ :=
    T₁.exists_squeezed (D₁.toHomeomorph.isOpenMap U hU) (hne.image _)
      (fun x ⟨y, hy, e⟩ ⟨p, hp⟩ => hdisj y hy ⟨p, D₁.injective (hp.trans e.symm)⟩)
      hr (min_le_right _ _)
  have hfix : ∀ x ∈ K.1.sphereImage, (D₁.trans D₂) x = x := fun x hx => by
    show D₂ (D₁ x) = x
    rw [hΦK x hx, hfix₂ x hx]
  have hD : IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3)
      (D₁.trans D₂) :=
    hD₂.comp hΦo (D₂.contMDiff.mdifferentiable (by simp)) (D₁.contMDiff.mdifferentiable (by simp))
  refine ⟨D₁.trans D₂, hD, hfix, ?_⟩
  set T := S.transport (D₁.trans D₂) hD ((image_congr hfix).trans (image_id' _))
  have hT : ∀ z, ∀ w : ℂ, ‖w‖ ≤ 1 → T.tube (z, w) = T₁.tube (z, r • w) := fun z w hw => by
    show D₂ (D₁ (S.tube (z, w))) = D₁ (S.tube (z, r • w))
    exact htube z w hw
  have hang' : T.angle = T₁.angle := funext fun x => by
    show S.angle (D₁.symm (D₂.symm x)) = S.angle (D₁.symm x)
    exact congrFun hang x
  have hT0 : ∀ s, tubeHeight T.tube (s, 0) = tubeHeight S.tube (s, 0) := fun s => by
    show (T.tube (Circle.exp s, 0)).1 3 = _
    rw [hT _ _ (by simp), smul_zero]
    exact hh s
  have hTd : (fun u => tubeHeight T.tube (u, 0)) = fun u => tubeHeight S.tube (u, 0) := funext hT0
  have hslope : ∀ s, fderiv ℝ (tubeHeight T.tube) (s, 0) (0, 1) =
      r * fderiv ℝ (tubeHeight T₁.tube) (s, 0) (0, 1) := fun s => by
    rw [fderiv_tubeHeight_scaled T₁.isLocalDiffeomorph.contMDiff hT (by simp), smul_zero,
      ← smul_eq_mul, ← map_smul]
    simp
  refine ⟨fun s hs hb => ?_, fun s hs ha => ?_, fun z t ht => ?_⟩
  · have := (hturn s (by rwa [← hTd])).2
    rw [if_pos (show (S.tube (Circle.exp s, 0)).1 3 = b from (hT0 s).symm.trans hb),
      Circle.coe_one, neg_one_mul, neg_pos] at this
    rw [hslope]
    exact mul_neg_of_pos_of_neg hr this
  · have := (hturn s (by rwa [← hTd])).2
    rw [if_neg (show (S.tube (Circle.exp s, 0)).1 3 ≠ b from fun e =>
        h.lt.ne (ha.symm.trans ((hT0 s).trans e))), Circle.coe_one, one_mul] at this
    rw [hslope]
    exact mul_pos hr this
  · obtain ⟨s, rfl⟩ : ∃ s, Circle.exp s = z := ⟨_, Circle.exp_arg z⟩
    rw [hang', hT _ _ (by rw [Complex.norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2),
      Complex.real_smul, ← Complex.ofReal_mul]
    refine T₁.surjective_of_ray (mul_pos hr ht.1) (hray 1 rfl s _ ?_)
    rw [abs_of_pos (mul_pos hr ht.1)]
    exact (mul_le_of_le_one_right hr.le ht.2).trans (min_le_left _ _)

end SpanningMap

end Canon.Sutured

end
