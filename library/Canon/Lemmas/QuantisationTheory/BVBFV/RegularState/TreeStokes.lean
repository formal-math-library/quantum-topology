/-
Stokes' theorem for forms on compactified configurations supported in a tree chart.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.TreeCutoff
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.TreeIntegral
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Stokes' theorem in a tree chart

A form on configurations is the product of a form smooth on the compactified configurations, with
support in a tree chart, and of forms of single points.  The integral of its differential is minus
the sum over the nodes of the tree of integrals of the same kind: the points of a node have moved to
its leader in the forms of single points, and the other form is again smooth on the compactified
configurations and does not depend on these.

## Main results

* `QuantisationTheory.BVBFV.TreeChart.exists_faceForm`: **Stokes' theorem in a tree chart.**
-/

open MeasureTheory Module Set Function Filter
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

/-- Smooth weights near zero with integral one over the positive numbers. -/
theorem exists_weight {δ : ℝ} (hδ : 0 < δ) : ∃ w : ℝ → ℝ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
    (∀ t, w t ≠ 0 → |t| ≤ δ) ∧ ∫ t in Ioi 0, w t = 1 := by
  let f : ContDiffBump (δ / 2) := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  have hs : ∀ t, f.normed volume t ≠ 0 → 0 < t ∧ t < δ := fun t ht => by
    have h : t ∈ Metric.ball (δ / 2) (δ / 2) := f.support_normed_eq (μ := volume) ▸ ht
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at h
    constructor <;> linarith
  refine ⟨f.normed volume, f.contDiff_normed, f.hasCompactSupport_normed, fun t ht => ?_, ?_⟩
  · rw [abs_of_pos (hs t ht).1]
    exact (hs t ht).2.le
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_, f.integral_normed]
    by_contra h
    exact ht (hs t h).1

section Wedge

open Manifold Manifold.WedgeAlgebra

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A one-form in front of a product multiplies its first factor. -/
theorem oneWedge_wedgeForm (ℓ : V →L[ℝ] ℝ) {d p : ℕ}
    (a : V [⋀^Fin d]→L[ℝ] ℝ) (l : List (HomForm V)) (hp : d + degreeSum l = p)
    (v : Fin (p + 1) → V) :
    oneWedge ℓ (wedgeForm p (⟨d, a⟩ :: l)) v = wedgeValue (⟨d + 1, oneWedge ℓ a⟩ :: l) v := by
  subst hp
  have h : wedgeForm (d + degreeSum l) (⟨d, a⟩ :: l) = wedgeAt a (wedgeForm (degreeSum l) l) := by
    ext u
    rw [wedgeForm_apply]
    exact wedgeValue_cons_wedgeForm (⟨d, a⟩ : HomForm V) l rfl rfl u
  rw [h, oneWedge, alternatizeUncurryFin_wedgeAt_left (D := ℓ.smulRight a) fun w => ?_]
  · exact (wedgeValue_cons_wedgeForm (⟨d + 1, oneWedge ℓ a⟩ : HomForm V) l rfl
      (Nat.add_right_comm d 1 _) v).symm
  · exact (wedgeAt_smul_left _ _ _).symm

/-- **The thickened face of a product** is a product with the thickened face of the first
factor. -/
theorem thickenedFace_wedgeForm (w : ℝ → ℝ) (ℓ : V →L[ℝ] ℝ) (e : V) {d p : ℕ}
    (a : V → V [⋀^Fin d]→L[ℝ] ℝ) (l : V → List (HomForm V)) {x : V}
    (hp : d + degreeSum (l (faceProjection ℓ e x)) = p) (v : Fin (p + 1) → V) :
    thickenedFace w ℓ e (fun x => wedgeForm p (⟨d, a x⟩ :: l x)) x v =
      wedgeValue (⟨d + 1, thickenedFace w ℓ e a x⟩ ::
        (l (faceProjection ℓ e x)).map (·.comp (faceProjection ℓ e))) v := by
  have h : (wedgeForm p (⟨d, a (faceProjection ℓ e x)⟩ ::
      l (faceProjection ℓ e x))).compContinuousLinearMap (faceProjection ℓ e) =
      wedgeForm p (⟨d, (a (faceProjection ℓ e x)).compContinuousLinearMap (faceProjection ℓ e)⟩ ::
        (l (faceProjection ℓ e x)).map (·.comp (faceProjection ℓ e))) := by
    ext u
    rw [wedgeForm_apply]
    refine Eq.trans (wedgeForm_apply _ _) ?_
    exact (wedgeValue_map_comp _ (faceProjection ℓ e) u).symm
  rw [thickenedFace, h, oneWedge_wedgeForm]
  · rfl
  · exact (congrArg (d + ·) (degreeSum_map_compContinuousLinearMap _ _)).trans hp

end Wedge

variable {n m d D : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ε : N → EuclideanSpace ℝ (Fin D)}

variable [T2Space N] [CompactSpace N]

/-- **Stokes' theorem in a tree chart.** -/
theorem TreeChart.exists_faceForm (C : TreeChart (n := n) ε m)
    (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε) (h₂ : Injective ε)
    (h₃ : ∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε y))
    (oN : Manifold.Orientation (𝓡 n) N)
    {Θ : BlowupSpace D m → BlowupSpace D m [⋀^Fin d]→L[ℝ] ℝ} (hΘ : ContDiff ℝ ∞ Θ)
    (hΘc : HasCompactSupport Θ) (hsupp : tsupport Θ ⊆ C.domain) :
    ∃ Ξ : C.tree.Node → BlowupSpace D m → BlowupSpace D m [⋀^Fin (d + 1)]→L[ℝ] ℝ,
      (∀ S, ContDiff ℝ ∞ (Ξ S)) ∧ ∀ {k : ℕ} (p : Fin k → Fin m) {r : Fin k → ℕ}
        {β : ∀ a, (z : N) → TangentSpace (𝓡 n) z [⋀^Fin (r a)]→L[ℝ] ℝ},
        (∀ a, Manifold.IsSmoothForm (𝓡 n) (β a)) →
        ∀ {e : ℕ}, d + ∑ a, r a = e → ∀ he : e + 1 = 0 * (n + 1) + m * n,
        configurationIntegral (emptyOrientation n) oN (fun (_ : Fin 0 → Empty) y w =>
          ((kernelDifferential (placedProduct e (blowupPull ε Θ) p β) y
            fun r => (w (Fin.cast he r)).2 : ℝ) : ℂ)) =
        -∑ S, configurationIntegral (emptyOrientation n) oN (fun (_ : Fin 0 → Empty) y w =>
          ((wedgeValue (⟨d + 1, blowupPull ε (Ξ S) y⟩ :: List.ofFn fun a =>
            (⟨r a, pointForm (C.tree.collapse S (p a)) (β a) y⟩ : HomForm (PowerVector n m)))
              fun r => (w r).2 : ℝ) : ℂ)) := by
  obtain ⟨s, hs, hint⟩ := C.exists_configurationIntegral_eq oN
  obtain ⟨K, hK, hKc, hKr, hKe⟩ := C.exists_reading_blowupPull_eq h₁ h₂ hΘ hΘc hsupp
  obtain ⟨δ, hδ, hδr⟩ := hKc.isCompact.exists_cthickening_subset_open C.isOpen_region hKr
  obtain ⟨w, hw, hwc, hwδ, hw1⟩ := exists_weight hδ
  have hsd : ContDiffOn ℝ ∞ s C.coords := fun q hq =>
    (contDiffAt_const.congr_of_eventuallyEq (hs q hq).2).contDiffWithinAt
  set ℓ := C.tree.scaleFunctional
  set v := C.tree.axisVector
  set sK : PowerVector n m → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ := fun q => s q • K q
  have hsK : ContDiff ℝ ∞ sK := contDiff_of_tsupport_subset C.isOpen_coords
    (hsd.smul hK.contDiffOn) ((tsupport_smul_subset_right _ _).trans fun q hq => (hKr hq).1)
  set Z := Metric.cthickening δ (tsupport K)
  have hZ : IsCompact Z := hKc.isCompact.cthickening
  -- a thickened face is supported near the support of the form
  have hface : ∀ S q, w (ℓ S q) ≠ 0 → K (C.tree.toFace S q) ≠ 0 → q ∈ Z := by
    intro S q h1 h2
    refine Metric.mem_cthickening_of_dist_le q (C.tree.toFace S q) δ _ (subset_tsupport K h2) ?_
    have h3 : q - C.tree.toFace S q = ℓ S q • v S := sub_sub_cancel _ _
    have h4 : ‖v S‖ ≤ 1 := (Pi.norm_single _).trans_le (by simp)
    rw [dist_eq_norm, h3, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) h4).trans (hwδ _ h1)
  set G := fun S q => s q • thickenedFace w (ℓ S) (v S) sK q
  have hG0 : ∀ S q, G S q ≠ 0 → q ∈ Z := fun S q h =>
    hface S q (fun h0 => right_ne_zero_of_smul h (thickenedFace_eq_zero (Or.inl h0))) fun h0 =>
      right_ne_zero_of_smul h (thickenedFace_eq_zero (Or.inr ((congrArg _ h0).trans (smul_zero _))))
  have hGs : ∀ S, ContDiffOn ℝ ∞ (G S) C.coords := fun S =>
    hsd.smul (contDiff_thickenedFace hw (ℓ S) (v S) hsK).contDiffOn
  choose Ξ hΞ hΞs hΞe using fun S =>
    C.exists_blowupPull h₁ h₂ (hGs S) hZ hδr fun q _ h => hG0 S q h
  refine ⟨Ξ, hΞ, fun {k} p {r β} hβ {e} hd he => ?_⟩
  set γ := placedProduct e (blowupPull (n := n) ε Θ) p β
  have hlog : ∀ {d : ℕ} {Θ : BlowupSpace D m → BlowupSpace D m [⋀^Fin d]→L[ℝ] ℝ}, ContDiff ℝ ∞ Θ →
      IsLogForm (n := n) (blowupPull ε Θ) := fun hΘ =>
    isLogForm_of_isSmoothOnCompactification (isSmoothOnCompactification_blowupPull h₁ h₂ h₃ hΘ)
  have hγs : IsLogForm γ := isLogForm_placedProduct e (hlog hΘ) p hβ
  -- the product in coordinates
  set R : Fin k → FormField (PowerVector n m) := fun a => ⟨r a, C.reading (pointForm (p a) (β a))⟩
  set η : PowerVector n m → PowerVector n m [⋀^Fin e]→L[ℝ] ℝ := fun q =>
    wedgeForm e (⟨d, sK q⟩ :: List.ofFn fun a => (R a).at' q)
  have hη0 : ∀ q, K q = 0 → η q = 0 := fun q h => by
    ext u
    rw [wedgeForm_apply]
    refine wedgeValue_eq_zero_of_mem (q := d) ?_ _
    simp [sK, h]
  have hηK : tsupport η ⊆ tsupport K :=
    closure_minimal (fun q hq => subset_tsupport K fun h => hq (hη0 q h)) (isClosed_tsupport K)
  have hη : ContDiff ℝ ∞ η := by
    refine contDiff_of_tsupport_subset C.isOpen_coords (fun q hq => ?_)
      (hηK.trans fun q hq => (hKr hq).1)
    have h := contDiffAt_wedgeForm (r := ∞) (z := q) (⟨d, sK⟩ :: List.ofFn R) (fun a ha => ?_) e
    · simp only [List.map_cons, List.map_ofFn] at h
      exact h.contDiffWithinAt
    · rcases List.mem_cons.1 ha with rfl | ha
      · exact hsK.contDiffAt
      · obtain ⟨a, rfl⟩ := List.mem_ofFn.1 ha
        exact (contDiffOn_reading_pointForm (p a) (hβ a)).contDiffAt (C.isOpen_coords.mem_nhds hq)
  have hγ : ∀ q ∈ C.inner, s q • C.reading γ q = η q := fun q hq => by
    rw [reading_placedProduct, hKe q hq]
    ext u
    rw [ContinuousAlternatingMap.smul_apply, wedgeForm_apply, wedgeForm_apply, smul_eq_mul]
    exact (wedgeValue_smul [] _ _ _ u).symm
  set b : Fin (e + 1) → PowerVector n m := seamBasis n m ∘ Fin.cast he
  have hpos : MeasurableSet C.tree.posCoords := C.tree.isOpen_posCoords.measurableSet
  have hL : configurationIntegral (emptyOrientation n) oN (fun (_ : Fin 0 → Empty) y w =>
      ((kernelDifferential γ y fun r => (w (Fin.cast he r)).2 : ℝ) : ℂ)) =
        ((∫ q in C.tree.posCoords, extDeriv η q b : ℝ) : ℂ) := by
    have hI := (integral_kernelDifferential_placedProduct oN (hlog hΘ) p hβ hd he).1.2 ?_
    · have hcast : (fun (_ : Fin 0 → Empty) y (w : Fin (0 * (n + 1) + m * n) →
          ConfigurationVector n 0 m) => ((kernelDifferential γ y fun r =>
            (w (Fin.cast he r)).2 : ℝ) : ℂ)) = fun _ y w =>
              ((castDegree he (kernelDifferential γ y) fun r => (w r).2 : ℝ) : ℂ) := by
        funext _ y w
        rw [castDegree_apply]
        rfl
      rw [hcast] at hI ⊢
      rw [hint (fun y => castDegree he (kernelDifferential γ y)) hI ?_,
        setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hpos inter_subset_right ?_]
      · refine congrArg _ (setIntegral_congr_fun C.isOpen_inner.measurableSet fun q hq => ?_)
        have hev : η =ᶠ[𝓝 q] fun q' => s q • C.reading γ q' := by
          filter_upwards [C.isOpen_inner.mem_nhds hq, (hs q hq.1).2] with q' h h'
          rw [← h', hγ q' h]
        have h : C.reading (fun y => castDegree he (kernelDifferential γ y)) q (seamBasis n m) =
            C.reading (kernelDifferential γ) q b := castDegree_apply he _ _
        rw [h, reading_kernelDifferential hγs.1 hq, hev.extDeriv_eq,
          show (fun q' => s q • C.reading γ q') = s q • C.reading γ from rfl, extDeriv_smul]
        rfl
      · intro q hq
        have h : q ∉ tsupport η := fun h => hq.2 ⟨(hKr (hηK h)).1, hq.1⟩
        rw [(notMem_tsupport_iff_eventuallyEq.1 h).extDeriv_eq]
        simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
      · intro y hy hyd
        have hu := mem_distinctCoordinates (n := n) hy
        have hy0 : chartBlowup ε y (fun v => extChartAt (𝓡 n) (y v) (y v)) = blowupMap (ε ∘ y) := by
          simp only [chartBlowup, extChartAt_to_inv]
        have hev : kernelReading γ y =ᶠ[𝓝 fun v => extChartAt (𝓡 n) (y v) (y v)] 0 := by
          filter_upwards [(contDiffAt_chartBlowup h₁ h₂ hu).1.continuousAt.eventually (hy0.symm ▸
            notMem_tsupport_iff_eventuallyEq.1 fun h => hyd (hsupp h))] with u hu
          have h : blowupPull (n := n) ε Θ (fun v => (extChartAt (𝓡 n) (y v)).symm (u v)) = 0 :=
            congrArg (fun a : BlowupSpace D m [⋀^Fin d]→L[ℝ] ℝ => a.compContinuousLinearMap _) hu
          exact congrArg (fun a : PowerVector n m [⋀^Fin e]→L[ℝ] ℝ => a.compContinuousLinearMap _)
            (placedProduct_eq_zero p β h)
        ext u
        rw [castDegree_apply, kernelDifferential, hev.extDeriv_eq]
        simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    · refine (configurationIntegral_congr (F' := fun _ y w => ((placedProduct (0 * (n + 1) + m * n)
        (blowupPull (n := n) ε (extDeriv Θ)) p β y fun r => (w r).2 : ℝ) : ℂ))
          fun x y _ hy _ w => ?_).1.2 (isConfigurationIntegrable_of_isLogForm oN
            (isLogForm_placedProduct _ (hlog (contDiff_extDeriv hΘ)) p hβ))
      rw [placedProduct, wedgeForm_apply, kernelDifferential_blowupPull h₁ h₂ hΘ hy]
  have hR : ∀ S, configurationIntegral (emptyOrientation n) oN (fun (_ : Fin 0 → Empty) y w =>
      ((wedgeValue (⟨d + 1, blowupPull ε (Ξ S) y⟩ :: List.ofFn fun a =>
        (⟨r a, pointForm (C.tree.collapse S (p a)) (β a) y⟩ : HomForm (PowerVector n m)))
          fun r => (w r).2 : ℝ) : ℂ)) =
      ((∫ q in C.tree.posCoords, thickenedFace w (ℓ S) (v S) η q b : ℝ) : ℂ) := fun S => by
    set κ := placedProduct (0 * (n + 1) + m * n) (blowupPull (n := n) ε (Ξ S))
      (fun a => C.tree.collapse S (p a)) β
    have hκ : (fun (_ : Fin 0 → Empty) y
          (w : Fin (0 * (n + 1) + m * n) → ConfigurationVector n 0 m) =>
        ((wedgeValue (⟨d + 1, blowupPull ε (Ξ S) y⟩ :: List.ofFn fun a =>
          (⟨r a, pointForm (C.tree.collapse S (p a)) (β a) y⟩ : HomForm (PowerVector n m)))
            fun r => (w r).2 : ℝ) : ℂ)) = fun _ y w => ((κ y fun r => (w r).2 : ℝ) : ℂ) := by
      funext _ y w
      rw [← wedgeForm_apply]
      rfl
    rw [hκ, hint _ (isConfigurationIntegrable_of_isLogForm oN
        (isLogForm_placedProduct _ (hlog (hΞ S)) _ hβ)) fun y hy hyd => ?_,
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hpos inter_subset_right fun q hq => ?_]
    · refine congrArg _ (setIntegral_congr_fun C.isOpen_inner.measurableSet fun q hq => ?_)
      have h := thickenedFace_wedgeForm w (ℓ S) (v S) sK (fun q => List.ofFn fun a => (R a).at' q)
        (x := q) (p := e) ?_ b
      · set l : List (HomForm (PowerVector n m)) := List.ofFn fun a =>
          ⟨r a, C.reading (pointForm (C.tree.collapse S (p a)) (β a)) q⟩
        have hl : (List.ofFn fun a => (R a).at' (C.tree.toFace S q)).map
            (·.comp (C.tree.toFace S)) = l := by
          rw [List.map_ofFn]
          refine congrArg List.ofFn (funext fun a => ?_)
          rw [← reading_pointForm_toFace]
          rfl
        have hs' : s q * wedgeValue (⟨d + 1, s q • thickenedFace w (ℓ S) (v S) sK q⟩ :: l)
            (seamBasis n m) =
              wedgeValue (⟨d + 1, thickenedFace w (ℓ S) (v S) sK q⟩ :: l) (seamBasis n m) := by
          refine (congrArg (s q * ·) (wedgeValue_smul [] l (s q) _ _)).trans ?_
          simp only [List.nil_append]
          rw [← mul_assoc, (hs q hq.1).1, one_mul]
        refine Eq.trans ?_ (hs'.trans ((wedgeValue_congr_cast _ he _).trans ?_))
        · rw [reading_placedProduct, hΞe S q hq, wedgeForm_apply]
        · rw [show thickenedFace w (ℓ S) (v S) η q b = _ from h, ← hl]
          rfl
      · rw [← hd, List.ofFn_eq_map]
        exact congrArg (d + ·) ((degreeSum_map _ _ _).trans (by
          rw [← List.ofFn_eq_map, List.sum_ofFn]))
    · have h : thickenedFace w (ℓ S) (v S) η q = 0 := by
        by_contra h
        exact hq.2 ⟨(hδr (hface S q (fun h0 => h (thickenedFace_eq_zero (Or.inl h0))) fun h0 =>
          h (thickenedFace_eq_zero (Or.inr (hη0 _ h0))))).1, hq.1⟩
      rw [h]
      rfl
    · refine placedProduct_eq_zero _ _ ?_
      have h : Ξ S (blowupMap (ε ∘ y)) = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hyd (hΞs S h)
      exact congrArg (fun a : BlowupSpace D m [⋀^Fin (d + 1)]→L[ℝ] ℝ =>
        a.compContinuousLinearMap _) h
  obtain ⟨J, hJ, hJe, hJb⟩ := C.tree.exists_axisIndex
  have hst := setIntegral_extDeriv_orthant (μ := volume) (ℓ := ℓ) (b := b)
    (J := fun S => Fin.cast he.symm (J S)) (fun S S' h => hJ (Fin.cast_injective _ h))
    (fun S j => (hJb S (Fin.cast he j)).trans (if_congr (by simp [Fin.ext_iff]) rfl rfl))
    (hη.of_le (by simp)) (hKc.mono' (subset_tsupport η |>.trans hηK)) hw.continuous hwc hw1
  have hv : ∀ S, b (Fin.cast he.symm (J S)) = v S := hJe
  simp only [hv] at hst
  rw [hL, Finset.sum_congr rfl fun S _ => hR S, ← Complex.ofReal_sum, ← Complex.ofReal_neg]
  exact congrArg _ hst

end QuantisationTheory.BVBFV

end
