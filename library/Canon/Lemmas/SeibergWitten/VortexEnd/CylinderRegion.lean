/-
Regions with slow directions near cylinders with multiplicity.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.TubeRegion
import Canon.Lemmas.SeibergWitten.VortexSurface.UniformRules

/-!
# Regions with slow directions near cylinders with multiplicity

A cylinder over an elliptic orbit, with multiplicity, is the curve whose sheets are zero. So the
estimates for slow variations near the ends with many sheets also hold there, for all times.

## Main results

* `SeibergWitten.VortexSurface.IsSlowRegion.of_forall_eq`: regions with slow directions on which the
  field does not depend on time.
* `SeibergWitten.VortexEnd.exists_isSlowRegion_of_cylinder`: regions near cylinders with
  multiplicity.
-/

open Complex Manifold Polynomial FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Quaternion

noncomputable section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

namespace SeibergWitten.VortexSurface

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The derivatives of functions that do not depend on time do not depend on time. -/
private theorem pathDeriv_time {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : Y → W)
    (s t : ℝ) : pathDeriv e (fun _ => f) s = pathDeriv e (fun _ => f) t := by
  funext y h
  simp [pathDeriv]

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The repeated derivatives of functions that do not depend on time do not depend on time. -/
private theorem pathDerivs_time {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : Y → W)
    (l : List (Fin 4)) (s t : ℝ) :
    pathDerivs e (fun _ => f) l s = pathDerivs e (fun _ => f) l t := by
  induction l generalizing s t with
  | nil => rfl
  | cons k l ih =>
    have h : pathDerivs e (fun _ => f) l = fun _ => pathDerivs e (fun _ => f) l 0 :=
      funext fun s => ih s 0
    rw [pathDerivs, h]
    exact funext fun y => congrFun (congrFun (pathDeriv_time _ s t) y) (unit k)

variable [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- Regions with slow directions extend to all times if the field does not depend on time. -/
theorem IsSlowRegion.of_forall_eq {v : Y → Fin 3 → ℝ} {U : Set Y} {K ρ S s₀ : ℝ}
    {m : ℝ → Y → Fin 3 → ℝ} {A φ : ℝ → Y → ℍ[ℝ]} {w : ℝ → Y → ℝ}
    (h : IsSlowRegion he u (fun _ => v) m {q | S < q.1 ∧ q.2 ∈ U} K ρ A φ w) (hU : IsOpen U)
    (hs : S < s₀) (hm : ∀ s y, S < s → y ∈ U → m s y = m s₀ y)
    (hA : ∀ s y, S < s → y ∈ U → A s y = A s₀ y) (hφ : ∀ s y, S < s → y ∈ U → φ s y = φ s₀ y)
    (hw : ∀ s y, S < s → y ∈ U → w s y = w s₀ y) :
    IsSlowRegion he u (fun _ => v) (fun _ => m s₀) {q | q.2 ∈ U} K ρ (fun _ => A s₀)
      (fun _ => φ s₀) fun _ => w s₀ := by
  have h0 {y : Y} (hy : y ∈ U) : ∀ᶠ p : ℝ × Y in 𝓝 (s₀, y), S < p.1 ∧ p.2 ∈ U :=
    ((isOpen_lt continuous_const continuous_fst).inter (hU.preimage continuous_snd)).mem_nhds
      ⟨hs, hy⟩
  have h1 {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ → Y → W}
      (hf : ∀ s y, S < s → y ∈ U → f s y = f s₀ y) (t : ℝ) {y : Y} (hy : y ∈ U) :
      pathDeriv e (fun _ => f s₀) t y = pathDeriv e f s₀ y := by
    rw [pathDeriv_time _ t s₀]
    exact pathDeriv_congr ((h0 hy).mono fun p hp => (hf _ _ hp.1 hp.2).symm)
  have h2 (t : ℝ) {y : Y} (hy : y ∈ U) (l : List (Fin 4)) :
      pathDerivs e (fun _ => m s₀) l t y = pathDerivs e m l s₀ y := by
    rw [pathDerivs_time _ _ t s₀]
    exact (pathDerivs_congr (p := (s₀, y)) ((h0 hy).mono fun p hp => (hm _ _ hp.1 hp.2).symm)
      l).self_of_nhds
  have hΩ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {V : ℝ → Y → W}
      (hV : IsTestField {q : ℝ × Y | q.2 ∈ U} V) :
      ∃ c : ℝ, IsTestField {q | S < q.1 ∧ q.2 ∈ U} fun t => V (c + t) := by
    obtain ⟨b, hb⟩ := (hV.2.1.isCompact.image continuous_fst).bddBelow
    refine ⟨b - S - 1, hV.1.comp ((contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd),
      hV.2.1.comp_homeomorph ((Homeomorph.addLeft _).prodCongr (.refl Y)), ?_⟩
    refine (le_of_eq (tsupport_comp_eq_preimage (fun q : ℝ × Y => V q.1 q.2)
      ((Homeomorph.addLeft (b - S - 1)).prodCongr (.refl Y)))).trans fun q hq => ?_
    have h3 : b ≤ b - S - 1 + q.1 := hb ⟨_, hq, rfl⟩
    have h4 : (b - S - 1 + q.1, q.2) ∈ {q : ℝ × Y | q.2 ∈ U} := hV.2.2 hq
    exact ⟨by linarith, h4⟩
  have hmean {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (c : ℝ) {F G : ℝ → Y → W}
      (h3 : ∀ t y, S < t ∧ y ∈ U ∨ F t y = 0 ∧ G (c + t) y = 0)
      (h4 : ∀ t y, S < t → y ∈ U → F t y = G (c + t) y) : pathMean e F = pathMean e G := by
    rw [← pathMean_comp_add he c G]
    refine congrArg (pathMean e) (funext fun t => funext fun y => ?_)
    obtain h5 | h5 := h3 t y
    · exact h4 t y h5.1 h5.2
    · rw [h5.1, h5.2]
  have key {V : ℝ → Y → SpinorPair} (hV : IsTestField {q | q.2 ∈ U} V)
      (h3 : ∀ t y, slowPart (v y) (m s₀ y) (direction he u y) (V t y) = V t y) : ∃ c : ℝ,
      IsTestField {q | S < q.1 ∧ q.2 ∈ U} (fun t => V (c + t)) ∧
      (∀ t y, slowPart (v y) (m t y) (direction he u y) (V (c + t) y) = V (c + t) y) ∧
      (∀ k, pathMean e (planeDeriv e (fun _ => v) m (fun t => V (c + t)) k) =
        pathMean e (planeDeriv e (fun _ => v) (fun _ => m s₀) V k)) ∧
      pathMean e (fun t y => slowValue (v y) (m t y) (direction he u y)
          (pathHessian he u 1 (fun _ _ => 0) (fun _ _ => 0) (fun t => V (c + t)) t y)) =
        pathMean e (fun t y => slowValue (v y) (m s₀ y) (direction he u y)
          (pathHessian he u 1 (fun _ _ => 0) (fun _ _ => 0) V t y)) ∧
      ∀ i, pathMean e (fun t y => w t y • pathDeriv e (fun t => V (c + t)) t y (unit i)) =
        pathMean e (fun t y => w s₀ y • pathDeriv e V t y (unit i)) := by
    obtain ⟨c, hc⟩ := hΩ hV
    have h4 (l : ℍ[ℝ]) (t : ℝ) (y : Y) : S < t ∧ y ∈ U ∨ pathDeriv e V (c + t) y l = 0 := by
      rw [← pathDeriv_comp_add]
      exact or_iff_not_imp_left.2 fun h5 => (hc.pathDeriv he l).apply_eq_zero h5
    have h5 (t : ℝ) (y : Y) :
        pathHessian he u 1 (fun _ _ => 0) (fun _ _ => 0) (fun t => V (c + t)) t y =
          pathHessian he u 1 (fun _ _ => 0) (fun _ _ => 0) V (c + t) y := by
      simp only [pathHessian, pathDeriv_comp_add]
    refine ⟨c, hc, fun t y => ?_, fun k => hmean c (fun t y => ?_) fun t y h6 h7 => ?_,
      hmean c (fun t y => ?_) fun t y h6 h7 => ?_, fun i => hmean c (fun t y => ?_)
      fun t y h6 h7 => ?_⟩
    · by_cases h6 : S < t ∧ y ∈ U
      · rw [hm t y h6.1 h6.2, h3]
      · rw [hc.apply_eq_zero h6]
        simp [slowPart, alphaPart]
    · simp only [planeDeriv, pathDeriv_comp_add]
      exact or_iff_not_imp_left.2 fun h6 =>
        ⟨(h4 _ t y).resolve_left h6, (h4 _ t y).resolve_left h6⟩
    · simp only [planeDeriv, pathDeriv_comp_add, hm t y h6 h7]
    · refine or_iff_not_imp_left.2 fun h6 => ?_
      rw [← h5, (hc.pathHessian hu hu0 contMDiff_const contMDiff_const 1).apply_eq_zero h6]
      simp [slowValue, betaPart]
    · rw [h5, hm t y h6 h7]
    · rw [pathDeriv_comp_add]
      exact or_iff_not_imp_left.2 fun h6 => by simp [(h4 _ t y).resolve_left h6]
    · rw [pathDeriv_comp_add, hw t y h6 h7]
  refine ⟨h.contMDiff_plane.comp (contMDiff_const.prodMk contMDiff_snd),
    h.contMDiff_form.comp (contMDiff_const.prodMk contMDiff_snd),
    h.contMDiff_spinor.comp (contMDiff_const.prodMk contMDiff_snd),
    h.contMDiff_weight.comp (contMDiff_const.prodMk contMDiff_snd), ?_, ?_, ?_, ?_, ?_⟩
  · have h3 := h.isSlowAlong
    refine ⟨fun t y hy => h3.dotProduct_plane s₀ y ⟨hs, hy⟩, fun t y i j hy => ?_,
      fun t y hy => h3.norm_le s₀ y ⟨hs, hy⟩, fun t y l hy hl => ?_, fun t y i hy => ?_,
      fun t y hy => ?_, fun t y hy => ?_⟩
    · rw [h1 hm t hy, h2 t hy]
      exact h3.norm_plane_le s₀ y i j ⟨hs, hy⟩
    · rw [h1 hA t hy, h1 hφ t hy]
      exact h3.along_le s₀ y l ⟨hs, hy⟩ hl
    · rw [h1 (f := fun s z => betaPart (v z) (direction he u z) (φ s z))
        (fun s z h4 h5 => by simp only [hφ s z h4 h5]) t hy]
      exact h3.norm_betaPart_le s₀ y i ⟨hs, hy⟩
    · have h4 : pathDirac he u (fun _ => A s₀) (fun _ => φ s₀) t y = pathDirac he u A φ s₀ y := by
        refine Eq.trans ?_ (pathDirac_congr (P := fun _ => A s₀) (φ := fun _ => φ s₀) rfl
          ((h0 hy).mono fun p hp => (hφ _ _ hp.1 hp.2).symm))
        simp only [pathDirac, deriv_const]
      rw [h4]
      exact h3.norm_pathDirac_le s₀ y ⟨hs, hy⟩
    · have h4 : pathCurvature he u (fun _ => A s₀) t y = pathCurvature he u A s₀ y := by
        refine Eq.trans ?_ (pathCurvature_congr (P := fun _ => A s₀)
          ((h0 hy).mono fun p hp => (hA _ _ hp.1 hp.2).symm))
        simp only [pathCurvature, deriv_const]
      rw [h4]
      exact h3.exists_pathCurvature_le s₀ y ⟨hs, hy⟩
  · intro f hf
    obtain ⟨c, hc⟩ := hΩ hf
    have h3 := h.hasMass _ hc
    have h4 (i : Fin 4) := pathMean_comp_add he c fun t y => pathDeriv e f t y (unit i)
    simp only [pathDeriv_comp_add, pathMean_comp_add he c f, h4] at h3
    rwa [hmean c (F := fun t y => ‖φ t y‖ * f (c + t) y) (G := fun t y => ‖φ s₀ y‖ * f t y)
      (fun t y => or_iff_not_imp_left.2 fun h5 => by simp [hc.apply_eq_zero h5])
      fun t y h5 h6 => by rw [hφ t y h5 h6]] at h3
  · refine ⟨fun t y i hy => ?_, fun t y hy h3 => ?_⟩
    · rw [h1 hw t hy]
      exact h.isMassiveWeight.abs_le s₀ y i ⟨hs, hy⟩
    · simp only [spinorDeriv, h1 hφ t hy]
      exact h.isMassiveWeight.le_norm s₀ y ⟨hs, hy⟩ h3
  · intro V k hV h3
    obtain ⟨c, h4, h5, h6, h7, h8⟩ := key hV h3
    have h9 := h.pathMean_planeDeriv_le _ k h4 h5
    simpa only [h6, h7, h8, pathMean_comp_add he c V] using h9
  · intro V hV h3
    obtain ⟨c, h4, h5, h6, h7, h8⟩ := key hV h3
    have h9 := h.pathFour_sq_le _ h4 h5
    have h10 : pathMeanOne e (fun t => V (c + t)) = pathMeanOne e V := by
      have h10 (i : Fin 4) := pathMean_comp_add he c fun t y => pathDeriv e V t y (unit i)
      simp only [pathMeanOne, pathDeriv_comp_add, pathMean_comp_add he c V, h10]
    simpa only [h7, h8, h10, pathMean_comp_add he c V, pathFour_comp_add he c V] using h9

end SeibergWitten.VortexSurface

namespace SeibergWitten.VortexEnd

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] {v b₀ : Y → Fin 3 → ℝ}
  {T : LinearTube e} {ν κ : ℝ}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1) (hκ : 0 < κ)
  (hT : T.IsAdapted he u v b₀) (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0)

include hu hu0 hv hv1 hκ hT hν

/-- **Regions near cylinders with multiplicity.** -/
theorem exists_isSlowRegion_of_cylinder {m : ℕ} (hm : m ≠ 0) (k₀ : ℝ) : ∃ K ρ₀ : ℝ, ∀ (ρ k d : ℝ),
    ρ₀ ≤ ρ → |k| ≤ k₀ → d < T.radius → exp (k * T.period * I) = exp (m * ν * T.period * I) →
      ∃ (n : ℝ → Y → Fin 3 → ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (w : ℝ → Y → ℝ),
        IsSlowRegion he u (fun _ => v) n {q | q.2 ∈ T.image d} K ρ A φ w ∧
        ∀ s p, ‖p.2‖ < d →
          A s (T p) = tubeForm ν k ρ (fun _ => potential κ (X ^ m)) s p ∧
          φ s (T p) = tubeSpinor κ ν k ρ (fun _ => X ^ m) (fun _ => potential κ (X ^ m)) s p ∧
          n s (T p) = ![-1, 0, 0] ∧ ‖p.2‖ ≤ K * |w s (T p)| := by
  have ha : IsSheets T.period (1 * ν * T.period) 0 fun (_ : Fin m) (_ : ℂ) => (0 : ℂ) :=
    ⟨fun _ => differentiableOn_const 0, ⟨1, by simp⟩, fun _ => tendsto_const_nhds, 1, one_pos,
      by simp⟩
  obtain ⟨ε, S, hε, -, hS⟩ := ha.exists_isSlowRegion hu hu0 hv hv1 hκ hT hν (.inl rfl)
  obtain ⟨K, ρ₀, hK⟩ := hS k₀
  have hP (ρ : ℝ) : sheetPolynomial ρ (fun (_ : Fin m) (_ : ℂ) => (0 : ℂ)) = fun _ => X ^ m := by
    funext b
    simp [sheetPolynomial]
  have hX : (X ^ m : ℂ[X]).Monic := monic_X_pow m
  refine ⟨max K √m, max ρ₀ 0, fun ρ k d hρ hk hd hkν => ?_⟩
  have hform (s t : ℝ) (p : ℝ × ℂ) : tubeForm ν k ρ (fun _ => potential κ (X ^ m)) s p =
      tubeForm ν k ρ (fun _ => potential κ (X ^ m)) t p := by
    simp only [tubeForm, flatPoint, realConnection, StableMappingClass.Moduli.wirtingerBar,
      fderiv_fun_const, Pi.zero_apply]
    rfl
  have h0 := hK ρ k S d (fun _ => potential κ (X ^ m)) ((le_max_left _ _).trans hρ) hk le_rfl hd hkν
    ⟨?_, fun b z _ => ?_, fun n b z _ _ => ?_⟩ fun b w _ => ?_
  · obtain ⟨n, A, φ, w, h1, h2⟩ := h0
    have hρ0 : 0 ≤ ρ := (le_max_right _ _).trans hρ
    have h3 (s : ℝ) (p : ℝ × ℂ) (hs : S + 1 < s) (hp : ‖p.2‖ < d) :
        A s (T p) = tubeForm ν k ρ (fun _ => potential κ (X ^ m)) (S + 2) p ∧
        φ s (T p) = tubeSpinor κ ν k ρ (fun _ => X ^ m) (fun _ => potential κ (X ^ m)) (S + 2) p ∧
        n s (T p) = ![-1, 0, 0] ∧ w s (T p) = (√(m * (‖p.2‖ ^ 2 + (ρ ^ 2)⁻¹)⁻¹))⁻¹ := by
      obtain ⟨h4, h5, h6, h7⟩ := h2 s p (by simpa using hs) hp
      refine ⟨h4.trans (hform _ _ _), ?_, ?_, ?_⟩
      · rw [h5, hP]
        rfl
      · rw [h6]
        simp [tubePlane, slopePlane, sheetSlope]
      · rw [h7]
        simp [sheetDistance, sheetWeight, endPoint, norm_exp]
    have hS : S + 1 < S + 2 := by linarith
    refine ⟨fun _ => n (S + 2), fun _ => A (S + 2), fun _ => φ (S + 2), fun _ => w (S + 2),
      (IsSlowRegion.of_forall_eq hu hu0 (by simpa only [one_mul] using h1) (T.isOpen_image he hd.le)
        hS ?_ ?_ ?_ ?_).mono subset_rfl (le_max_left _ _) hρ0, fun s p hp => ?_⟩
    · rintro s - hs ⟨p, hp, rfl⟩
      rw [(h3 s p hs hp).2.2.1, (h3 _ p hS hp).2.2.1]
    · rintro s - hs ⟨p, hp, rfl⟩
      rw [(h3 s p hs hp).1, (h3 _ p hS hp).1]
    · rintro s - hs ⟨p, hp, rfl⟩
      rw [(h3 s p hs hp).2.1, (h3 _ p hS hp).2.1]
    · rintro s - hs ⟨p, hp, rfl⟩
      rw [(h3 s p hs hp).2.2.2, (h3 _ p hS hp).2.2.2]
    · obtain ⟨h4, h5, h6, h7⟩ := h3 _ p hS hp
      refine ⟨h4.trans (hform _ _ _), h5, h6, ?_⟩
      have hm' : √(m : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
      beta_reduce
      rw [h7, Real.sqrt_mul m.cast_nonneg, Real.sqrt_inv, mul_inv_rev, inv_inv, abs_of_nonneg
        (by positivity)]
      calc ‖p.2‖ = √(‖p.2‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ √(‖p.2‖ ^ 2 + (ρ ^ 2)⁻¹) := Real.sqrt_le_sqrt (by simp [sq_nonneg])
        _ = √m * (√(‖p.2‖ ^ 2 + (ρ ^ 2)⁻¹) * (√m)⁻¹) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · exact ((potential_spec hκ hX).1.comp contDiff_snd).contDiffOn
  · exact (potential_eq_comp_mul hκ hX hX (a := (exp (-(1 * ν * T.period * I)) ^ m)⁻¹)
      (by simp [norm_exp]) (by simp [norm_exp]) (fun z => by
        simp [mul_pow, exp_ne_zero]) z).symm
  · simp [hP, hε.le]
  · rw [hP]
    simp only [InnerProductSpace.laplacian_const, laplacian_potential hκ hX, endSection,
      norm_mul_exp_sq, Pi.zero_apply]
    ring

end SeibergWitten.VortexEnd
