/-
Static curves with the same zeros on a strip.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.PlaceSymbols
import Canon.Lemmas.SeibergWitten.VortexSurface.RestingTurns
import Canon.Lemmas.SeibergWitten.VortexSurface.SameEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.SeenZeros

/-!
# Static curves with the same zeros

Two wide curves that do not move have the same end if they have the same zeros where functions on
the strip are seen, and there the same places and, up to rotations, the same fields of functions.

## Main results

* `SeibergWitten.VortexSurface.WideCurve.IsStatic.isEnd`: limits of functions on the strip of a
  static curve.
* `SeibergWitten.VortexSurface.WideCurve.IsStatic.hasSameEnd`: **static curves with the same end**.
-/

open Complex Filter Manifold SeibergWitten.DiscSurface Set Topology
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {K κ A r ℓ α β h c : ℝ} {p q q' : Fin g → Bool → ℝ}
  {X : WideCurve Y g}

/-- Places near a point of a static curve where functions are seen. -/
theorem WideCurve.IsStatic.eventually_proj_eq (hs : X.IsStatic c)
    (hX : X.IsWide he u K κ A r ℓ α β h p q q') (hr : 0 < r) (hZ : X.Z = ∅) {y : Y}
    (h0 : X.σ 0 y = 0) {i : Fin g} {b₀ : ℂ}
    (hi : (X.π (0, y)).re ∈ Ioo (q' i false - r) (q' i true + r))
    (hb₀ : X.L (0, y) (EuclideanSpace.single i b₀) ≠ 0) :
    ∀ᶠ z in 𝓝 y, X.σ 0 z = 0 → ∀ t, X.π (t, z) = ⟨(X.π (0, z)).re, t / c⟩ := by
  have h1 : X.L (0, y) ≠ 0 := fun h => hb₀ (by rw [h]; rfl)
  have h2 := (hX.continuousWithinAt (x := (0, y)) h0 hZ hi hb₀ hr).2.1.eventually_ne h1
  filter_upwards [(Continuous.prodMk_right (0 : ℝ)).continuousAt.eventually
    (eventually_nhdsWithin_iff.1 h2)] with z hz h0 t using hs.proj_eq t z h0 (.inl (hz h0))

/-- **The values of the linearised equation** at derivatives in the time, for a static curve. -/
theorem WideCurve.IsStatic.value_layer_eq (hs : X.IsStatic c)
    (hX : X.IsWide he u K κ A r ℓ α β h p q q') (hr : 0 < r) (hZ : X.Z = ∅) {y : Y}
    (h0 : X.σ 0 y = 0) {i : Fin g} {b₀ : ℂ}
    (hi : (X.π (0, y)).re ∈ Ioo (q' i false - r) (q' i true + r))
    (hb₀ : X.L (0, y) (EuclideanSpace.single i b₀) ≠ 0) (t : ℝ) {j : Fin g}
    (hj : (X.π (0, y)).re ∈ Ioo (q' j false - r) (q' j true + r)) (b : ℂ) :
    X.L' (0, y) (X.A (X.π (t, y)) (EuclideanSpace.single j b)) =
      c⁻¹ • X.L (0, y) (EuclideanSpace.single j b) := by
  obtain ⟨_, hL⟩ := hX.isWideLift.exists_isStripLift
  have hd := hX.isCurveSetting.isRetraction
  have hπ := hs.eventually_proj_eq hX hr hZ h0 hi hb₀
  have hπt : X.π (t, y) = ⟨(X.π (0, y)).re, t / c⟩ := hπ.self_of_nhds h0 t
  obtain ⟨hLt, hLt'⟩ := hs.lift_eq t y h0
  have h0t : X.σ t y = 0 := by rw [hs.section_eq, h0]
  have h1 : pathDeriv e (fun t' z => imCLM (X.π (X.foot (t', z)) - X.π (t, y))) t y =
      pathDeriv e (fun t' _ => c⁻¹ * (t' - t)) t y := by
    refine pathDeriv_congr ?_
    have h3 : ‖X.σ t y‖ < X.d := by rw [h0t, norm_zero]; exact hd.pos
    have h4 : ∀ᶠ p : ℝ × Y in 𝓝 (t, y), ‖X.σ p.1 p.2‖ < X.d :=
      (hX.isCurveSetting.isNormalSection.contMDiff.continuous.norm.continuousAt).eventually_lt
        continuousAt_const h3
    have h5 : ContinuousAt (fun p => (X.foot p).2) (t, y) :=
      continuous_snd.continuousAt.comp (hd.contMDiffOn.contMDiffAt h4).continuousAt
    have h6 : (X.foot (t, y)).2 = y := by rw [hd.eq_self _ h0t]
    rw [← h6] at hπ
    filter_upwards [h4, h5.eventually hπ] with p h7 h8
    have h9 := hd.eq_zero p h7
    rw [hs.section_eq] at h9 h7
    have h10 : X.foot (p.1, p.2) = (p.1, (X.foot p).2) := by rw [hs.foot_eq _ _ h7]
    rw [h10, h8 h9, hπt, imCLM_apply]
    simp
    ring
  have h2 : pathGradient e (fun t' z => imCLM (X.π (X.foot (t', z)) - X.π (t, y))) t y =
      ((c⁻¹ : ℝ) : ℍ[ℝ]) := by
    have h3 (k : Fin 3) : frameDeriv e k (fun _ : Y => (0 : ℝ)) y = 0 := by
      simp [frameDeriv]
      rfl
    rw [pathGradient, h1, ← pathGradient, pathGradient_eq]
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, h3]
  have h3 := (hL.apply_symbol hX.isCurveSetting (x := (t, y)) h0t
    (stripPart_mem_nhds hZ (by rwa [hπt])) (hLt.symm ▸ hb₀) imCLM).2
    (stripPart_mem_nhds hZ (i := j) (by rwa [hπt])) b
  rw [h2, hLt, hLt', Quaternion.star_coe, Quaternion.coe_mul_eq_smul] at h3
  simpa using h3

/-- **Late zeros of a static curve**: places, fields and values of functions on the strip. -/
theorem WideCurve.IsStatic.tendsto_lateZeros (hs : X.IsStatic c)
    (hX : X.IsWide he u K κ A r ℓ α β h p q q') (hr : 0 < r) (hZ : X.Z = ∅) {y : Y}
    (h0 : X.σ 0 y = 0) {i : Fin g} {b₀ : ℂ}
    (hi : (X.π (0, y)).re ∈ Ioo (q' i false - r) (q' i true + r))
    (hb₀ : X.L (0, y) (EuclideanSpace.single i b₀) ≠ 0) :
    Tendsto (fun p => X.π p - (p.1 / c : ℝ) * I) (lateZeros X.σ 1 y) (𝓝 (X.π (0, y)).re) ∧
      Tendsto X.L (lateZeros X.σ 1 y) (𝓝 (X.L (0, y))) ∧
      Tendsto X.L' (lateZeros X.σ 1 y) (𝓝 (X.L' (0, y))) ∧
      ∀ᶠ p in lateZeros X.σ 1 y, p ∈ X.Ω ∧ ∀ b,
        imQ (X.v p.1 p.2) * X.L p b = X.L p b * imQ (direction he u p.2) ∧ ∀ w w' : ℍ[ℝ],
          imQ (X.v p.1 p.2) * w = w * imQ (direction he u p.2) →
            imQ (X.v p.1 p.2) * w' = w' * imQ (direction he u p.2) →
              ⟪X.L' p b, star (normalVector e X.σ p.1 p.2 w) * w'⟫ = 0 := by
  obtain ⟨hπ, hL, hL'⟩ := hX.continuousWithinAt (x := (0, y)) h0 hZ hi hb₀ hr
  obtain ⟨-, h1, h2⟩ := VortexSurface.tendsto_lateZeros.1 (tendsto_id (x := lateZeros X.σ 1 y))
  have h3 : ∀ᶠ p in lateZeros X.σ 1 y, X.σ 0 p.2 = 0 :=
    h2.mono fun p hp => by rwa [← hs.section_eq p.1]
  have h4 : Tendsto (fun p : ℝ × Y => ((0 : ℝ), p.2)) (lateZeros X.σ 1 y)
      (𝓝[{x | X.σ x.1 x.2 = 0}] (0, y)) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.prodMk_nhds h1, h3⟩
  have h5 : ∀ᶠ p in lateZeros X.σ 1 y, X.L (0, p.2) = X.L p ∧ X.L' (0, p.2) = X.L' p :=
    h3.mono fun p hp => ⟨(hs.lift_eq p.1 p.2 hp).1.symm, (hs.lift_eq p.1 p.2 hp).2.symm⟩
  have h6 : Tendsto X.L (lateZeros X.σ 1 y) (𝓝 (X.L (0, y))) :=
    (Tendsto.comp hL h4).congr' (h5.mono fun p hp => hp.1)
  have h7 : ∀ᶠ p in lateZeros X.σ 1 y, X.L p (EuclideanSpace.single i b₀) ≠ 0 :=
    (((ContinuousLinearMap.apply ℝ ℍ[ℝ] (EuclideanSpace.single i b₀)).continuous.tendsto _).comp
      h6).eventually_ne hb₀
  have h8 : ∀ᶠ p in lateZeros X.σ 1 y, X.π p = ⟨(X.π (0, p.2)).re, p.1 / c⟩ := by
    filter_upwards [h3, h5, h7] with p h3 h5 h7
      using hs.proj_eq p.1 p.2 h3 (.inl fun h => h7 (by rw [← h5.1, h]; rfl))
  have h9 := (continuous_re.tendsto _).comp (Tendsto.comp hπ h4)
  refine ⟨((continuous_ofReal.tendsto _).comp h9).congr' (h8.mono fun p hp => ?_), h6,
    (Tendsto.comp hL' h4).congr' (h5.mono fun p hp => hp.2), ?_⟩
  · change ((X.π (0, p.2)).re : ℂ) = X.π p - _
    rw [hp]
    exact Complex.ext (by simp) (by simp)
  · filter_upwards [h2, h7, h8, h9.eventually (isOpen_Ioo.mem_nhds hi)] with p h2 h7 h8 h9
      using (hX.mem_interior_and_imQ_mul h2 hZ (by rwa [id, h8]) h7 hr).imp_left fun h =>
        interior_subset h

/-- **The limits of functions on the strip** of a static curve, over a closed set of zeros. -/
theorem WideCurve.IsStatic.isEnd [CompactSpace Y] (hs : X.IsStatic c) (hc : 0 < c)
    (hX : X.IsWide he u K κ A r ℓ α β h p q q') (hr : 0 < r) (hZ : X.Z = ∅) {Q : LiftEnd Y g}
    (hQ : IsClosed Q.Z) {W : Fin g → Set ℝ}
    (hW : ∀ y, (0, y) ∈ stripZeros X.σ X.π X.L X.L' W → y ∈ Q.Z)
    (h0 : ∀ y ∈ Q.Z, X.σ 0 y = 0 ∧ ∃ i b, (X.π (0, y)).re ∈ Ioo (q' i false - r) (q' i true + r) ∧
      X.L (0, y) (EuclideanSpace.single i b) ≠ 0)
    (hQE : ∀ y ∈ Q.Z, let D := derivMap e (fun _ => X.σ 0) (0, y)
      Q.s y = (X.π (0, y)).re ∧ Q.E y = D.adjoint ∘L X.L (0, y) ∧
        Q.E' y = D.adjoint ∘L X.L' (0, y) ∧ Q.h y = 1) : Q.IsEnd e c 1 W X.σ X.π X.L X.L' := by
  have hzero {x : ℝ × Y} (hx : x ∈ stripZeros X.σ X.π X.L X.L' W) :
      X.π x = ⟨(X.π (0, x.2)).re, x.1 / c⟩ ∧ (0, x.2) ∈ stripZeros X.σ X.π X.L X.L' W := by
    obtain ⟨h1, j, b, h2, h3⟩ := hx
    rw [hs.section_eq] at h1
    obtain ⟨h4, h5⟩ := hs.lift_eq x.1 x.2 h1
    rw [Prod.mk.eta] at h4 h5
    rw [h4, h5] at h3
    have h6 := hs.proj_eq x.1 x.2 h1
      (h3.imp (fun h h' => h (by simp [h'])) fun h h' => h (by simp [h']))
    rw [Prod.mk.eta] at h6
    exact ⟨h6, h1, j, b, by rwa [h6] at h2, h3⟩
  have hσ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (X.σ 0) :=
    hX.isCurveSetting.isNormalSection.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hend : HasEnd e (X.σ 0) fun t => X.σ (1 * t) := by
    rw [show (fun t => X.σ (1 * t)) = fun _ => X.σ 0 from funext fun t => hs.section_eq _]
    exact hasEnd_of_eq he (σ := fun _ => X.σ 0) (hσ.comp contMDiff_snd) (R := 0)
      fun _ _ _ _ _ => rfl
  choose h1 i b h2 h3 using h0
  have hlim (y : Y) (hy : y ∈ Q.Z) :=
    hs.tendsto_lateZeros hX hr hZ (h1 y hy) (h2 y hy) (h3 y hy)
  obtain ⟨E, E', H, h4⟩ := hX.isCurveSetting.exists_lateMotion hσ abs_one hend (Z := Q.Z)
    (l := fun y => X.L (0, y)) (l' := fun y => X.L' (0, y)) fun y hy => (hlim y hy).2
  refine ⟨⟨0, fun x hx => ?_⟩, fun {y} hy => ?_, E, E', H, fun y hy => ?_⟩
  · rw [(hzero hx).1, mul_div_cancel₀ _ hc.ne', sub_self, abs_zero]
  · have hne := frequently_mem_iff_neBot.1 hy
    refine hQ.mem_of_tendsto (f := Prod.snd)
      (b := lateZeros X.σ 1 y ⊓ 𝓟 (stripZeros X.σ X.π X.L X.L' W)) ?_ ?_
    · exact (VortexSurface.tendsto_lateZeros.1 (tendsto_id'.2 inf_le_left)).2.1
    · exact mem_of_superset (mem_inf_of_right (mem_principal_self _)) fun x hx => hW _ (hzero hx).2
  · obtain ⟨k1, k2, k3, k4⟩ := h4 y hy
    obtain ⟨k5, k6, k7, k8⟩ := hQE y hy
    exact ⟨k5 ▸ (hlim y hy).1, k6 ▸ k1, k7 ▸ k2, k8 ▸ k3, k4⟩

section

variable {Z : StripSize g} {X₁ : WideCurve Y g} (hs : X.IsStatic Z.c) (hs₁ : X₁.IsStatic Z.c)
  (hX : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
  (hX₁ : X₁.IsWide he u Z.K Z.κ A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') (hZ : X.Z = ∅) (hZ₁ : X₁.Z = ∅)
  {y : Y} (h0 : ∀ X' ∈ ({X, X₁} : Set (WideCurve Y g)), X'.σ 0 y = 0 ∧ ∃ j b,
    (X'.π (0, y)).re ∈ Ioo (Z.q' j false - Z.r) (Z.q' j true + Z.r) ∧
      X'.L (0, y) (EuclideanSpace.single j b) ≠ 0)
include hs hs₁ hX hX₁ hZ hZ₁ h0

/-- The sections of static curves with the same zeros differ there by rotations. -/
private theorem exists_derivMap_eq_mul [CompactSpace Y] (hv : X.v 0 y = X₁.v 0 y) :
    ∃ w : ℍ[ℝ], ‖w‖ = 1 ∧ ∀ b,
      pathDeriv e (fun _ => X₁.σ 0) 0 y b = pathDeriv e (fun _ => X.σ 0) 0 y b * w := by
  have hσ {X : WideCurve Y g} {A : ℝ}
      (hX : X.IsWide he u Z.K Z.κ A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (X.σ 0) ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => imQ (X.v 0 y) :=
    ⟨hX.isCurveSetting.isNormalSection.contMDiff.comp (contMDiff_const.prodMk contMDiff_id),
      (contMDiff_imQ hX.isCurveSetting.contMDiff).comp (contMDiff_const.prodMk contMDiff_id)⟩
  have hend {f : ℝ → Y → ℍ[ℝ]} {f₀ : Y → ℍ[ℝ]} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f₀)
      (h : ∀ t, f t = f₀) : HasEnd e f₀ f := by
    rw [show f = fun _ => f₀ from funext h]
    exact hasEnd_of_eq he (σ := fun _ => f₀) (hf.comp contMDiff_snd) (R := 0) fun _ _ _ _ _ => rfl
  have hlate {X' : WideCurve Y g} {A : ℝ}
      (hX : X'.IsWide he u Z.K Z.κ A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') (hs : X'.IsStatic Z.c)
      (hZ : X'.Z = ∅) (h : X' ∈ ({X, X₁} : Set (WideCurve Y g))) :
      map (fun t : ℝ => (t, y)) atTop ≤ lateZeros X'.σ 1 y ∧
        ∀ᶠ p in map (fun t : ℝ => (t, y)) atTop, p ∈ X'.Ω := by
    obtain ⟨h1, j, b, h2, h3⟩ := h0 X' h
    have h4 : map (fun t : ℝ => (t, y)) atTop ≤ lateZeros X'.σ 1 y :=
      VortexSurface.tendsto_lateZeros.2 ⟨tendsto_id.const_mul_atTop one_pos, tendsto_const_nhds,
        .of_forall fun t => by rw [hs.section_eq, h1]⟩
    exact ⟨h4, ((hs.tendsto_lateZeros hX Z.r_pos hZ h1 h2 h3).2.2.2.filter_mono h4).mono
      fun p hp => hp.1⟩
  obtain ⟨h2, h3⟩ := hlate hX hs hZ (by simp)
  obtain ⟨h4, h5⟩ := hlate hX₁ hs₁ hZ₁ (by simp)
  simpa only [derivMap_apply] using
    hX.isCurveSetting.exists_derivMap_eq_mul hX₁.isCurveSetting abs_one (hσ hX).1 (hσ hX₁).1
      (hend (hσ hX).1 fun t => hs.section_eq _) (hend (hσ hX₁).1 fun t => hs₁.section_eq _)
      (hσ hX).2.continuous (hσ hX₁).2.continuous (hend (hσ hX).2 fun t => by rw [hs.field_eq])
      (hend (hσ hX₁).2 fun t => by rw [hs₁.field_eq]) (by rw [hv]) h2 h4 h3 h5

variable {w : ℍ[ℝ]} (hw : ‖w‖ = 1)
  (hD : ∀ b, pathDeriv e (fun _ => X₁.σ 0) 0 y b = pathDeriv e (fun _ => X.σ 0) 0 y b * w)
  (hL : ∀ b, X₁.L (0, y) b = X.L (0, y) b * w)
  (hσ : ∀ᶠ z in 𝓝 y, X.σ 0 z = 0 → X₁.σ 0 z = 0 ∧ (X₁.π (0, z)).re = (X.π (0, z)).re)
include hw hD hL hσ

/-- The values of the linearised equations of static curves with the same zeros and fields. -/
private theorem value_eq_mul (b : EuclideanSpace ℂ (Fin g)) :
    X₁.L' (0, y) b = X.L' (0, y) b * w := by
  obtain ⟨h1, i, b₀, hi, hb₀⟩ := h0 X (by simp)
  obtain ⟨h2, i₁, b₁, hi₁, hb₁⟩ := h0 X₁ (by simp)
  obtain ⟨_, h3⟩ := hX.isWideLift.exists_isStripLift
  obtain ⟨_, h4⟩ := hX₁.isWideLift.exists_isStripLift
  rw [hZ] at h3
  rw [hZ₁] at h4
  have h5 := hs.eventually_proj_eq hX Z.r_pos hZ h1 hi hb₀
  have h6 := hs₁.eventually_proj_eq hX₁ Z.r_pos hZ₁ h2 hi₁ hb₁
  have h7 : ∀ᶠ p : ℝ × Y in 𝓝 (0, y), X.σ p.1 p.2 = 0 → X₁.σ p.1 p.2 = 0 ∧ X₁.π p = X.π p := by
    filter_upwards [continuous_snd.continuousAt.eventually (h5.and (h6.and hσ))]
      with p ⟨k1, k2, k3⟩ k4
    rw [hs.section_eq] at k4
    obtain ⟨k5, k6⟩ := k3 k4
    exact ⟨by rw [hs₁.section_eq, k5], (k2 k5 p.1).trans (k6 ▸ (k1 k4 p.1).symm)⟩
  have h8 (b : ℍ[ℝ]) : pathDeriv e X₁.σ 0 y b = pathDeriv e X.σ 0 y b * w := by
    rw [show X.σ = fun _ => X.σ 0 from funext hs.section_eq,
      show X₁.σ = fun _ => X₁.σ 0 from funext hs₁.section_eq, hD]
  have h9 {j : Fin g} (hj : (X.π (0, y)).re ∈ Ioo (Z.q' j false - Z.r) (Z.q' j true + Z.r))
      (b : ℂ) : X₁.L' (0, y) (EuclideanSpace.single j b) =
        X.L' (0, y) (EuclideanSpace.single j b) * w := by
    have h10 := IsStripLift.apply_symbol_eq_mul (x := (0, y)) hX.isCurveSetting hX₁.isCurveSetting
      h3 h4 h1 h7 hw h8 hL (stripPart_mem_nhds rfl hi) hb₀ reCLM (stripPart_mem_nhds rfl hj) (I * b)
    have h11 : -(I • EuclideanSpace.single j (I * b)) = EuclideanSpace.single j b := by
      ext k
      by_cases hk : k = j
      · subst hk
        simp [← mul_assoc]
      · simp [hk]
    simpa [h11] using h10
  by_cases h10 : (X.π (0, y)).re ∈ Icc 0 1
  · have h11 : ∑ j, EuclideanSpace.single j (b j) = b := by
      ext k
      simp
    rw [← h11, map_sum, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => h9 (hX.mem_Ioo Z.r_pos h10 j) _
  · have h11 := (hσ.self_of_nhds h1).2
    have h12 : X₁.L (0, y) (EuclideanSpace.single i b₀) ≠ 0 := by
      rw [hL]
      exact mul_ne_zero hb₀ (norm_ne_zero_iff.1 (by rw [hw]; exact one_ne_zero))
    rw [← (hX.apply_single (x := (0, y)) h1 hZ hi hb₀ h10 b).2, ← h9 hi,
      (hX₁.apply_single (x := (0, y)) h2 hZ₁ (h11 ▸ hi) h12 (h11 ▸ h10) b).2]

/-- The coefficients of the derivative in the time of static curves with the same zeros. -/
private theorem layer_apply_eq {z : ℂ} (hz : (X.π (0, y)).re = z.re) {j : Fin g}
    (hj : z.re ∈ Icc (Z.p j false) (Z.p j true) \ Icc 0 1)
    (hLj : ∀ b, X.L (0, y) (EuclideanSpace.single j b) = 0 → b = 0)
    (b : EuclideanSpace ℂ (Fin g)) : X.A z b j = X₁.A z b j := by
  obtain ⟨h1, -⟩ := h0 X (by simp)
  obtain ⟨h2, hπ⟩ := hσ.self_of_nhds h1
  have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (by rw [hw]; exact one_ne_zero)
  have hj' : z.re ∈ Ioo (Z.q' j false - Z.r) (Z.q' j true + Z.r) := by
    obtain ⟨-, k1, k2, -⟩ := hX.hasBarriers.left j
    obtain ⟨-, k3, k4, -⟩ := hX.hasBarriers.right j
    exact ⟨by linarith [hj.1.1, Z.r_pos], by linarith [hj.1.2, Z.r_pos]⟩
  -- the component `j` of the coefficient
  have key {X : WideCurve Y g} {A : ℝ}
      (hX : X.IsWide he u Z.K Z.κ A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') (hs : X.IsStatic Z.c)
      (hZ : X.Z = ∅) (h1 : X.σ 0 y = 0) (hz : (X.π (0, y)).re = z.re)
      (hLj : ∀ b, X.L (0, y) (EuclideanSpace.single j b) = 0 → b = 0) :
      (∀ b : EuclideanSpace ℂ (Fin g), X.A z b j = X.A z (EuclideanSpace.single j (b j)) j) ∧
        ∀ b, X.L' (0, y) (EuclideanSpace.single j (X.A z (EuclideanSpace.single j b) j)) =
          Z.c⁻¹ • X.L (0, y) (EuclideanSpace.single j b) := by
    have k1 : X.L (0, y) (EuclideanSpace.single j 1) ≠ 0 := fun h => one_ne_zero (hLj 1 h)
    refine ⟨fun b => ?_, fun b => ?_⟩
    · have k2 := (hX.isWideLift.norm_layer_le hj.2 j (b - EuclideanSpace.single j (b j))).1
      have k3 : (b - EuclideanSpace.single j (b j)) j = 0 := by simp
      rwa [PiLp.sub_apply, k3, norm_zero, zero_div, norm_le_zero_iff, sub_zero, map_sub,
        PiLp.sub_apply, sub_eq_zero] at k2
    · have k2 := hs.value_layer_eq hX Z.r_pos hZ h1 (by rwa [hz]) k1 (Z.c * z.im) (j := j)
        (by rwa [hz]) b
      rw [(hs.eventually_proj_eq hX Z.r_pos hZ h1 (by rwa [hz]) k1).self_of_nhds h1, hz,
        mul_div_cancel_left₀ _ Z.c_pos.ne'] at k2
      rw [← k2]
      exact (hX.apply_single (x := (0, y)) h1 hZ (by rwa [hz]) k1 (by rw [hz]; exact hj.2) _).2
  have hLj₁ (b : ℂ) (hb : X₁.L (0, y) (EuclideanSpace.single j b) = 0) : b = 0 := by
    rw [hL] at hb
    exact hLj b ((mul_eq_zero.1 hb).resolve_right hw0)
  obtain ⟨a1, a2⟩ := key hX hs hZ h1 hz hLj
  obtain ⟨a3, a4⟩ := key hX₁ hs₁ hZ₁ h2 (hπ.trans hz) hLj₁
  rw [a1, a3]
  generalize b j = b
  let S : ℂ →ₗ[ℝ] EuclideanSpace ℂ (Fin g) :=
    (WithLp.linearEquiv 2 ℝ (Fin g → ℂ)).symm.toLinearMap ∘ₗ LinearMap.single ℝ (fun _ => ℂ) j
  let f : ℂ →ₗ[ℝ] ℂ := LinearMap.proj (R := ℝ) (φ := fun _ : Fin g => ℂ) j ∘ₗ
    (WithLp.linearEquiv 2 ℝ (Fin g → ℂ)).toLinearMap ∘ₗ (X₁.A z).toLinearMap ∘ₗ S
  have hf (b : ℂ) : X₁.L' (0, y) (S (f b)) = Z.c⁻¹ • X₁.L (0, y) (S b) := a4 b
  have hf0 (b : ℂ) (hb : X₁.L' (0, y) (S (f b)) = 0) : b = 0 := by
    rw [hf] at hb
    exact hLj₁ b ((smul_eq_zero.1 hb).resolve_left (inv_ne_zero Z.c_pos.ne'))
  have hfi : Function.Injective f :=
    (injective_iff_map_eq_zero f).2 fun b hb => hf0 b (by rw [hb, map_zero, map_zero])
  obtain ⟨b', hb'⟩ := LinearMap.injective_iff_surjective.1 hfi
    (X.A z (EuclideanSpace.single j b) j - f b)
  have k1 : b' = 0 := by
    refine hf0 b' ?_
    have k2 : X.L' (0, y) (S (X.A z (EuclideanSpace.single j b) j)) = Z.c⁻¹ • X.L (0, y) (S b) :=
      a2 b
    rw [hb', map_sub, map_sub, hf, value_eq_mul hs hs₁ hX hX₁ hZ hZ₁ h0 hw hD hL hσ, hL, k2,
      smul_mul_assoc, sub_self]
  rw [k1, map_zero] at hb'
  exact sub_eq_zero.1 hb'.symm

end

/-- **Static curves with the same end**: they have the same zeros where functions on the strip are
seen, and there the same unit fields and places. The fields of functions differ by rotations, as the
derivatives of the sections do. -/
theorem WideCurve.IsStatic.hasSameEnd [CompactSpace Y] {Z : StripSize g} {X₁ : WideCurve Y g}
    (hs : X.IsStatic Z.c) (hs₁ : X₁.IsStatic Z.c)
    (hX : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    (hX₁ : X₁.IsWide he u Z.K Z.κ A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') (hZ : X.Z = ∅)
    (hZ₁ : X₁.Z = ∅) {C : Set Y} (hC : IsClosed C)
    (hmem : ∀ X' ∈ ({X, X₁} : Set (WideCurve Y g)), ∀ y, (0, y) ∈ stripZeros X'.σ X'.π X'.L X'.L'
      (fun j => Icc (Z.q' j false - Z.r / 2) (Z.q' j true + Z.r / 2)) → y ∈ C)
    (h0 : ∀ y ∈ C, ∀ X' ∈ ({X, X₁} : Set (WideCurve Y g)), X'.σ 0 y = 0 ∧ ∃ j b,
      (X'.π (0, y)).re ∈ Ioo (Z.q' j false - Z.r) (Z.q' j true + Z.r) ∧
        X'.L (0, y) (EuclideanSpace.single j b) ≠ 0)
    (h1 : ∀ y ∈ C, X.v 0 y = X₁.v 0 y ∧ ∀ᶠ z in 𝓝 y, (X.σ 0 z = 0 ↔ X₁.σ 0 z = 0) ∧
      (X.σ 0 z = 0 → (X₁.π (0, z)).re = (X.π (0, z)).re))
    (hL : ∀ y ∈ C, ∀ w : ℍ[ℝ], ‖w‖ = 1 →
      (∀ b, pathDeriv e (fun _ => X₁.σ 0) 0 y b = pathDeriv e (fun _ => X.σ 0) 0 y b * w) →
        ∀ b, X₁.L (0, y) b = X.L (0, y) b * w)
    (hA : ∀ j, ∀ s ∈ Icc (Z.p j false) (Z.p j true) \ Icc 0 1, ∃ y ∈ C, (X.π (0, y)).re = s ∧
      ∀ b, X.L (0, y) (EuclideanSpace.single j b) = 0 → b = 0)
    (hS : X.stripTerm Z 0 = X₁.stripTerm Z 0) : X.HasSameEnd he u Z X₁ := by
  have hw (y : Y) (hy : y ∈ C) :=
    exists_derivMap_eq_mul hs hs₁ hX hX₁ hZ hZ₁ (h0 y hy) (h1 y hy).1
  choose! w hw hD using hw
  have hLw (y : Y) (hy : y ∈ C) := hL y hy (w y) (hw y hy) (hD y hy)
  have hσ (y : Y) (hy : y ∈ C) : ∀ᶠ z in 𝓝 y, X.σ 0 z = 0 →
      X₁.σ 0 z = 0 ∧ (X₁.π (0, z)).re = (X.π (0, z)).re :=
    (h1 y hy).2.mono fun z hz h => ⟨hz.1.1 h, hz.2 h⟩
  have hLw' (y : Y) (hy : y ∈ C) := value_eq_mul hs hs₁ hX hX₁ hZ hZ₁ (h0 y hy) (hw y hy) (hD y hy)
    (hLw y hy) (hσ y hy)
  have h0X (y : Y) (hy : y ∈ C) := h0 y hy X (by simp)
  let D (y : Y) := derivMap e (fun _ => X.σ 0) (0, y)
  let Q : LiftEnd Y g := ⟨C, fun y => (X.π (0, y)).re, fun y => (D y).adjoint ∘L X.L (0, y),
    fun y => (D y).adjoint ∘L X.L' (0, y), fun _ => 1⟩
  have hQ : Q.IsEnd e Z.c 1 (fun j => Icc (Z.q' j false - Z.r / 2) (Z.q' j true + Z.r / 2)) X.σ X.π
      X.L X.L' :=
    hs.isEnd Z.c_pos hX Z.r_pos hZ hC (hmem X (by simp)) h0X fun y _ => ⟨rfl, rfl, rfl, rfl⟩
  have hQ₁ : Q.IsEnd e Z.c 1 (fun j => Icc (Z.q' j false - Z.r / 2) (Z.q' j true + Z.r / 2)) X₁.σ
      X₁.π X₁.L X₁.L' := by
    have key {y : Y} (hy : y ∈ C) (a : ℍ[ℝ]) :
        (derivMap e (fun _ => X₁.σ 0) (0, y)).adjoint (a * w y) = (D y).adjoint a :=
      ext_inner_right ℝ fun b => by
        rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
          derivMap_apply, hD y hy, ← derivMap_apply _ (0, y)]
        simp only [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
          ← add_mul, norm_mul, hw y hy, mul_one, D]
    exact hs₁.isEnd Z.c_pos hX₁ Z.r_pos hZ₁ hC (hmem X₁ (by simp))
      (fun y hy => h0 y hy X₁ (by simp)) fun y hy =>
        ⟨((hσ y hy).self_of_nhds (h0X y hy).1).2.symm, ContinuousLinearMap.ext fun b =>
          (key hy _).symm.trans (congrArg _ (hLw y hy b).symm), ContinuousLinearMap.ext fun b =>
          (key hy _).symm.trans (congrArg _ (hLw' y hy b).symm), rfl⟩
  exact {
    isWide := hX
    isWide' := ⟨A, hX₁⟩
    isStatic := hs
    isStatic' := hs₁
    eq_empty := hZ
    eq_empty' := hZ₁
    exists_liftEnd := ⟨Q, hC, fun y hy => ⟨(h1 y hy).1, (h1 y hy).2.mono fun z hz => hz.1⟩,
      fun y hy => by
        obtain ⟨h2, j, b, h3, h4⟩ := h0X y hy
        have h5 := hX.mem_interior_and_imQ_mul (x := (0, y)) h2 hZ h3 h4 Z.r_pos
        have h6 := (hX.isCurveSetting.apply_adjoint_derivMap (interior_subset h5.1) h2).1 _
          (h5.2 (EuclideanSpace.single j b)).1
        rw [show X.σ = fun _ => X.σ 0 from funext hs.section_eq, derivMap_apply] at h6
        rw [← h6] at h4
        refine ⟨j, b, h3, ?_⟩
        rintro X' (rfl | rfl)
        · exact h4
        · rw [hD y hy]
          exact mul_ne_zero h4 (norm_ne_zero_iff.1 (by rw [hw y hy]; exact one_ne_zero)),
      fun X' hX' => by
        rcases hX' with rfl | rfl
        exacts [hQ, hQ₁]⟩
    stripTerm_eq := hS
    apply_eq := fun {z j} hz b => by
      obtain ⟨y, hy, h2, h3⟩ := hA j z.re hz
      exact layer_apply_eq hs hs₁ hX hX₁ hZ hZ₁ (h0 y hy) (hw y hy) (hD y hy) (hLw y hy) (hσ y hy)
        h2 hz h3 b }

end SeibergWitten.VortexSurface
