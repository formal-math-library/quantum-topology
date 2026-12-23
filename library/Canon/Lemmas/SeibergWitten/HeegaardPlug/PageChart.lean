/-
Closed pages of the field of a plug as a chart.
-/
import Canon.Lemmas.Manifold.CutSurgeryModel
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Chart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClosedPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelMass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TrajectoryTime

/-!
# Closed pages as a chart

The field of a plug has length one near the closed pages that do not meet the handles, and moves
them into each other at unit speed. So the open pages between two times form a chart, if they do not
meet a closed set that contains the handles.

## Main definition

* `SeibergWitten.HeegaardPlug.PlugField.IsPageChart`: these charts.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.winding_flow`: the complex time along a trajectory.
* `SeibergWitten.HeegaardPlug.PlugField.exists_isPageChart`: these charts exist.
-/

open Complex Filter Manifold Metric Set Topology
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)}

namespace PlugField

variable (F : PlugField o ι a b c thin T L)

theorem mem_slice_iff {t : ℝ} {x : M} :
    x ∈ F.slice t ↔ F.winding x = ‖F.winding x‖ * exp (2 * π / T * (t * I)) := by
  refine ⟨fun ⟨s, hs, h⟩ => ?_, fun h => ⟨_, norm_nonneg _, h⟩⟩
  have h1 : ‖exp (2 * π / T * (t * I))‖ = 1 := by
    rw [show 2 * π / T * (t * I) = ((2 * π / T * t : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I]
  rw [h, norm_mul, h1, mul_one, norm_real, Real.norm_of_nonneg hs]

/-- The complex time grows along the field at unit speed. -/
theorem mfderiv_winding_vector {x : M} (hx : x ∉ F.handles) :
    (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) F.winding x (F.vector (F.field x) x)) =
      2 * π / T * I * F.winding x := by
  have h1 := F.mfderiv_winding x hx (F.field x)
  rw [cross_self, F.dotProduct_self x hx] at h1
  have h2 : F.vector 0 x = 0 := by simp [ExactField.vector]
  rw [h2, map_zero] at h1
  set D : ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) F.winding x (F.vector (F.field x) x)
  change D = _
  have h3 : (0 : ℂ) = I * D + 2 * π / T * (1 : ℝ) * F.winding x := h1
  rw [ofReal_one] at h3
  linear_combination I * h3 + D * I_mul_I

/-- Near the times of closed pages that do not meet a closed set there are others. -/
theorem exists_disjoint_slice [CompactSpace M] {A : Set M} (hA : IsClosed A) {t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂) (hAt : ∀ t ∈ Icc t₁ t₂, Disjoint A (F.slice t)) :
    ∃ s₁ < t₁, ∃ s₂ > t₂, ∀ t ∈ Ioo s₁ s₂, Disjoint A (F.slice t) := by
  have h1 : IsClosed {t | ∃ x ∈ A, x ∈ F.slice t} := by
    have h2 : IsClosed {p : M × ℝ | p.1 ∈ A ∧ p.1 ∈ F.slice p.2} := by
      have := F.contMDiff_winding.continuous
      simp only [mem_slice_iff]
      exact (hA.preimage continuous_fst).inter (isClosed_eq (by fun_prop) (by fun_prop))
    have h3 := isClosedMap_snd_of_compactSpace (X := M) (Y := ℝ) _ h2
    convert h3 using 1
    ext t
    simp
  have h2 (t : ℝ) (ht : t ∈ Icc t₁ t₂) : {t | ∃ x ∈ A, x ∈ F.slice t}ᶜ ∈ 𝓝 t :=
    h1.isOpen_compl.mem_nhds fun ⟨x, hx, hxt⟩ => (hAt t ht).le_bot ⟨hx, hxt⟩
  obtain ⟨s₁, hs₁, h3⟩ := exists_Ioc_subset_of_mem_nhds (h2 t₁ ⟨le_rfl, ht⟩) (exists_lt t₁)
  obtain ⟨s₂, hs₂, h4⟩ := exists_Ico_subset_of_mem_nhds (h2 t₂ ⟨ht, le_rfl⟩) (exists_gt t₂)
  refine ⟨s₁, hs₁, s₂, hs₂, fun t ht' => ?_⟩
  rcases le_or_gt t t₁ with h5 | h5
  · exact disjoint_left.2 fun x hx hxt => h3 ⟨ht'.1, h5⟩ ⟨x, hx, hxt⟩
  rcases le_or_gt t₂ t with h6 | h6
  · exact disjoint_left.2 fun x hx hxt => h4 ⟨h6, ht'.2⟩ ⟨x, hx, hxt⟩
  · exact hAt t ⟨h5.le, h6.le⟩

/-- The time of a point grows along the field at unit speed, off a closed set that contains the
handles. -/
theorem winding_flow {A : Set M} (hA : IsClosed A) (hAF : F.handles ⊆ A) {s₁ s₂ : ℝ}
    (hAt : ∀ t ∈ Ioo s₁ s₂, Disjoint A (F.slice t)) {γ : ℝ → M} (hγ : F.IsTrajectory γ) {t₀ t : ℝ}
    (h0 : t₀ ∈ Ioo s₁ s₂) (ht : t₀ + t ∈ Ioo s₁ s₂) (hx : γ 0 ∈ F.slice t₀) :
    F.winding (γ t) = exp (2 * π / T * (t * I)) * F.winding (γ 0) := by
  let G (t : ℝ) : ℂ := exp (-(2 * π / T * (t * I))) * F.winding (γ t)
  have hGW (t : ℝ) : F.winding (γ t) = exp (2 * π / T * (t * I)) * G t := by
    rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  have hG0 : G 0 = F.winding (γ 0) := by simp [G]
  have hγc : Continuous γ := hγ.continuous
  have hd (t : ℝ) (ht : γ t ∉ F.handles) : HasDerivAt G 0 t := by
    have h2 : HasDerivAt (fun t => F.winding (γ t)) (2 * π / T * I * F.winding (γ t)) t :=
      (hγ.hasDerivAt (F.contMDiff_winding.mdifferentiableAt (by simp))).congr_deriv
        (F.mfderiv_winding_vector ht)
    have h3 : HasDerivAt (fun t : ℝ => exp (-(2 * π / T * (t * I))))
        (exp (-(2 * π / T * (t * I))) * -(2 * π / T * I)) t := by
      have h4 := ((((hasDerivAt_id (t : ℂ)).mul_const I).const_mul (2 * π / T : ℂ)).neg).cexp
      simpa using h4.comp_ofReal
    refine (h3.mul h2).congr_deriv ?_
    ring
  have hG (t : ℝ) (h : G t = G 0) (ht : t₀ + t ∈ Ioo s₁ s₂) : ∀ᶠ t' in 𝓝 t, G t' = G t := by
    have h1 : γ t ∈ F.slice (t₀ + t) := by
      obtain ⟨s, hs, h2⟩ := hx
      refine ⟨s, hs, ?_⟩
      rw [hGW, h, hG0, h2, mul_left_comm, ← exp_add]
      push_cast
      ring_nf
    have h2 : ∀ᶠ t' in 𝓝 t, γ t' ∈ Aᶜ := hγc.continuousAt.eventually_mem
      (hA.isOpen_compl.mem_nhds fun h3 => (hAt _ ht).le_bot ⟨h3, h1⟩)
    obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
    filter_upwards [ball_mem_nhds t hε] with t' ht'
    exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball t ε).isPreconnected
      (fun s hs => (hd s fun h4 => h3 s hs (hAF h4)).differentiableAt.differentiableWithinAt)
      (fun s hs => (hd s fun h4 => h3 s hs (hAF h4)).deriv) ht' (mem_ball_self hε)
  have h1 : Ioo (s₁ - t₀) (s₂ - t₀) ⊆ {t | G t = G 0} ∩ Ioo (s₁ - t₀) (s₂ - t₀) := by
    refine isPreconnected_Ioo.subset_of_closure_inter_subset (isOpen_iff_mem_nhds.2 ?_)
      ⟨0, ⟨by linarith [h0.1], by linarith [h0.2]⟩, rfl, by linarith [h0.1], by linarith [h0.2]⟩ ?_
    · rintro t ⟨h1 : G t = G 0, h2⟩
      filter_upwards [hG t h1 ⟨by linarith [h2.1], by linarith [h2.2]⟩, isOpen_Ioo.mem_nhds h2]
        with t' h3 h4 using ⟨h3.trans h1, h4⟩
    · rintro t ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      have h3 : Continuous G := by
        have := F.contMDiff_winding.continuous
        fun_prop
      exact closure_minimal inter_subset_left (isClosed_eq h3 continuous_const) h1
  have h2 : G t = G 0 := (h1 ⟨by linarith [ht.1], by linarith [ht.2]⟩).1
  rw [hGW, h2, hG0]

/-- The chart `f` consists of the page at the time `3` and its images under the flow of the field,
for the times between `3 + s` and `3 + t`. They do not meet the set `A`. -/
structure IsPageChart (A : Set M) (s t : ℝ) (f : OpenPartialHomeomorph (ℂ × ℝ) M) : Prop where
  isSmoothChart : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f
  zero_mem : 0 ∈ Ioo s t
  source_eq : f.source = univ ×ˢ Ioo s t
  notMem (p : ℂ × ℝ) (hp : p ∈ f.source) : f p ∉ A
  isTrajectory (w : ℂ) : F.IsTrajectory fun u => f (w, u)
  apply_zero (w : ℂ) : f (w, 0) = F.back (w, 3)
  winding_apply (p : ℂ × ℝ) (hp : p ∈ f.source) :
    F.winding (f p) = exp (2 * π / T * (F.backHeight p.1 + (p.2 + 3 : ℝ) * I))
  exists_eq (x : M) (a u : ℝ) (hu : u ∈ Ioo s t)
    (hx : F.winding x = exp (2 * π / T * (a + (u + 3 : ℝ) * I))) :
    ∃ w, F.backHeight w = a ∧ f (w, u) = x

/-- The closed pages near those that do not meet the closed set `A` form a chart. -/
theorem exists_isPageChart [T2Space M] [CompactSpace M] (hT : 6 < T) {A : Set M} (hA : IsClosed A)
    (hAF : F.handles ⊆ A) {t₁ t₂ : ℝ} (ht₁ : 2 < t₁) (ht₁' : t₁ < 3) (ht₂ : 3 < t₂)
    (ht₂' : t₂ < T + 1) (hAt : ∀ t ∈ Icc t₁ t₂, Disjoint A (F.slice t)) :
    ∃ s < t₁ - 3, ∃ t > t₂ - 3, ∃ f, F.IsPageChart A s t f := by
  obtain ⟨s₁, hs₁, s₂, hs₂, hs⟩ := F.exists_disjoint_slice hA (ht₁'.trans ht₂).le hAt
  obtain ⟨Θ, hΘ, hΘ0, hΘγ, hΘa, -, -, hΘu⟩ := exists_contMDiff_flow F.contMDiff_vector
    (K := univ) isCompact_univ (fun _ _ => BoundarylessManifold.isInteriorPoint)
    fun _ h => absurd (mem_univ _) h
  set s : ℝ := max (s₁ - 3) (-1)
  set t : ℝ := min (s₂ - 3) (T - 2)
  have hs0 : s < t₁ - 3 := max_lt (by linarith) (by linarith)
  have ht0 : t₂ - 3 < t := lt_min (by linarith) (by linarith)
  have hst (u : ℝ) (hu : u ∈ Ioo s t) : u + 3 ∈ Ioo s₁ s₂ :=
    ⟨by linarith [hu.1, le_max_left (s₁ - 3) (-1)],
      by linarith [hu.2, min_le_left (s₂ - 3) (T - 2)]⟩
  have hst' (u : ℝ) (hu : u ∈ Ioo s t) (u' : ℝ) (hu' : u' ∈ Ioo s t) : |u + 3 - (u' + 3)| < T := by
    have h1 := le_max_right (s₁ - 3) (-1)
    have h2 := min_le_right (s₂ - 3) (T - 2)
    rw [abs_lt]
    constructor <;> linarith [hu.1, hu.2, hu'.1, hu'.2]
  have h3 : (3 : ℝ) ∈ Ioo s₁ s₂ := ⟨by linarith, by linarith⟩
  have hb (w : ℂ) : (w, (3 : ℝ)) ∈ F.back.source := by
    rw [F.back_source]
    exact ⟨⟨by norm_num, by linarith⟩, fun h => absurd h (by norm_num)⟩
  have hbw (w : ℂ) := F.winding_back _ (hb w)
  let g (p : ℂ × ℝ) : M := Θ p.2 (F.back (p.1, 3))
  have hgw (p : ℂ × ℝ) (hp : p.2 ∈ Ioo s t) :
      F.winding (g p) = exp (2 * π / T * (F.backHeight p.1 + (p.2 + 3 : ℝ) * I)) := by
    have h1 := F.winding_flow hA hAF hs (hΘγ (F.back (p.1, 3))) h3
      (by rw [add_comm]; exact hst _ hp) (by rw [hΘ0]; exact mem_slice (hbw _))
    refine h1.trans ?_
    rw [hΘ0, hbw, ← exp_add]
    push_cast
    ring_nf
  have hinj : InjOn g (univ ×ˢ Ioo s t) := by
    intro p hp q hq h
    have h1 := hgw p hp.2
    rw [h, hgw q hq.2] at h1
    have h2 : q.2 = p.2 := add_right_cancel (eq_of_exp_eq (by linarith) (hst' _ hq.2 _ hp.2) h1)
    have h4 : F.back (p.1, 3) = F.back (q.1, 3) := by
      have h5 := congrArg (Θ (-p.2)) h
      simp only [g, h2, ← hΘa, neg_add_cancel, hΘ0] at h5
      exact h5
    exact Prod.ext (Prod.mk.inj (F.back.injOn (hb _) (hb _) h4)).1 h2.symm
  have hloc (p : ℂ × ℝ) : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ g p := by
    let Ψ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M :=
      { toFun := Θ p.2
        invFun := Θ (-p.2)
        left_inv := fun x => by rw [← hΘa, neg_add_cancel, hΘ0]
        right_inv := fun x => by rw [← hΘa, add_neg_cancel, hΘ0]
        contMDiff_toFun := hΘ.comp (contMDiff_const.prodMk contMDiff_id)
        contMDiff_invFun := hΘ.comp (contMDiff_const.prodMk contMDiff_id) }
    let R : (ℂ × ℝ) ≃ₘ⟮𝓘(ℝ, ℂ × ℝ), 𝓘(ℝ, ℂ × ℝ)⟯ (ℂ × ℝ) :=
      { toFun := fun q => (q.1, 3 + (q.2 - p.2))
        invFun := fun q => (q.1, q.2 - 3 + p.2)
        left_inv := fun q => Prod.ext rfl (by ring)
        right_inv := fun q => Prod.ext rfl (by ring)
        contMDiff_toFun := ContDiff.contMDiff
          (show ContDiff ℝ ∞ fun q : ℂ × ℝ => (q.1, 3 + (q.2 - p.2)) by fun_prop)
        contMDiff_invFun := ContDiff.contMDiff
          (show ContDiff ℝ ∞ fun q : ℂ × ℝ => (q.1, q.2 - 3 + p.2) by fun_prop) }
    have hRp : R p = (p.1, 3) := by
      change (p.1, 3 + (p.2 - p.2)) = _
      rw [sub_self, add_zero]
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ F.back (R p) := by
      have h := F.isSmoothChart_back.isLocalDiffeomorphAt (hb p.1)
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
      rwa [hRp]
    refine (((R.isLocalDiffeomorph p).comp (𝓡 3) M h1).comp (𝓡 3) M
      (Ψ.isLocalDiffeomorph _)).congr_of_eventuallyEq ?_
    have h2 : ∀ᶠ q : ℂ × ℝ in 𝓝 p, q.2 - p.2 ∈ Ioo (-(1 / 2)) (1 / 2) := by
      have h3 : Continuous fun q : ℂ × ℝ => q.2 - p.2 := by fun_prop
      exact h3.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds (by simp))
    filter_upwards [h2] with q hq
    have h3 := hΘu (fun u => F.back (q.1, 3 + u)) (-(1 / 2)) (1 / 2) (by norm_num) ?_ _ hq
    · change g q = Θ p.2 (F.back (q.1, 3 + (q.2 - p.2)))
      rw [h3, ← hΘa, add_sub_cancel, add_zero]
    · intro u hu
      have h4 : (q.1, 3 + u) ∈ F.back.source := by
        rw [F.back_source]
        exact ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, fun h => absurd h (by linarith [hu.1])⟩
      have h5 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (fun u : ℝ => (q.1, 3 + u)) u
          ((0 : ℝ →L[ℝ] ℂ).prod (1 : ℝ →L[ℝ] ℝ)) :=
        (hasMFDerivAt_const q.1 u).prodMk ((hasFDerivAt_id u).const_add 3).hasMFDerivAt
      have h6 := ((F.isSmoothChart_back.isLocalDiffeomorphAt h4).mdifferentiableAt
        (by simp)).hasMFDerivAt.comp u h5
      refine (h6.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)).hasMFDerivWithinAt
      exact ((F.isProductAt_back _ h4).mfderiv_apply).trans (one_smul ℝ _).symm
  obtain ⟨f, hf, hfs, hfg⟩ := exists_isSmoothChart (isOpen_univ.prod isOpen_Ioo) hinj
    fun p _ => hloc p
  refine ⟨s, hs0, t, ht0, f, hf, ⟨by linarith, by linarith⟩, hfs, fun p hp => ?_, fun w => ?_,
    fun w => ?_, fun p hp => ?_, fun x a u hu hx => ?_⟩
  · rw [hfs] at hp
    rw [hfg]
    exact fun h => (hs _ (hst _ hp.2)).le_bot ⟨h, mem_slice (hgw p hp.2)⟩
  · simp only [hfg]
    exact hΘγ (F.back (w, 3))
  · rw [hfg]
    exact hΘ0 _
  · rw [hfs] at hp
    rw [hfg]
    exact hgw p hp.2
  · have h1 := F.winding_flow hA hAF hs (hΘγ x) (t := -u) (hst u hu) (by simpa using h3)
      (by rw [hΘ0]; exact mem_slice hx)
    rw [hΘ0, hx, ← exp_add] at h1
    have h2 : F.winding (Θ (-u) x) = exp (2 * π / T * (a + (3 : ℝ) * I)) := by
      rw [h1]
      push_cast
      ring_nf
    have h4 := F.mem_back (Θ (-u) x) (a + (3 : ℝ) * I) (by simp; constructor <;> linarith) h2
    have h5 := F.back.map_target h4
    have h6 := F.winding_back _ h5
    rw [F.back.right_inv h4, h2] at h6
    rw [F.back_source] at h5
    have h8 := eq_of_exp_eq (by linarith)
      (abs_lt.2 ⟨by linarith [h5.1.1, h5.1.2], by linarith [h5.1.1, h5.1.2]⟩) h6
    have h7 : a = F.backHeight (F.back.symm (Θ (-u) x)).1 := by
      have h9 (a t : ℝ) : (2 * π / T * (a + t * I) : ℂ).re = 2 * π / T * a := by
        rw [show (2 * π / T : ℂ) = ((2 * π / T : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]
        simp
      have h10 := congrArg norm h6
      rw [norm_exp, norm_exp, Real.exp_eq_exp, h9, h9] at h10
      exact mul_left_cancel₀ (by positivity) h10
    refine ⟨(F.back.symm (Θ (-u) x)).1, h7.symm, ?_⟩
    have h9 : ((F.back.symm (Θ (-u) x)).1, (3 : ℝ)) = F.back.symm (Θ (-u) x) := Prod.ext rfl h8
    rw [hfg]
    change Θ u (F.back _) = x
    rw [h9, F.back.right_inv h4, ← hΘa, add_neg_cancel, hΘ0]

end PlugField

end SeibergWitten.HeegaardPlug
