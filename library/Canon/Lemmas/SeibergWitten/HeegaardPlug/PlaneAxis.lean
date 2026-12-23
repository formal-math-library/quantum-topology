/-
Coordinates near a point of a plane outside a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlaneCoordinates
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Thinning
import Canon.Lemmas.SeibergWitten.VortexPosition.SmallerChart

/-!
# Coordinates near a point of a plane

Outside a plug the complex time and a coordinate of the pages are holomorphic coordinates of the
product with the line. We show that a small ball in them has the bounds that are asked of
coordinates along a surface. They are the same for all fields that agree with the field of the plug
near this ball.

## Main definition

* `SeibergWitten.HeegaardPlug.PlugField.HasPlaneChart`: these coordinates.

## Main result

* `SeibergWitten.HeegaardPlug.IsThinning.exists_hasPlaneChart`: they exist.
-/

open Complex EmbeddedContact Filter Manifold Metric Set Topology
open SeibergWitten.LargeField SeibergWitten.MovingPath SeibergWitten.VortexPosition
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Chart

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {Φ : ℂ × ℂ → ℝ × Y}

/-- The differential of coordinates depends on the frame at the point only. -/
theorem boxQuaternion_congr_frame {e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ} {p : ℂ × ℂ}
    (h : ∀ k, e' k (Φ p).2 = e k (Φ p).2) : boxQuaternion he' Φ p = boxQuaternion he Φ p := by
  refine ContinuousLinearMap.ext fun x => injective_tangentVector he' (p := Φ p) ?_
  have h1 (q : ℍ[ℝ]) : tangentVector e' (Φ p) q = tangentVector e (Φ p) q := by
    simp only [tangentVector, h]
    rfl
  rw [tangentVector_boxQuaternion, h1, tangentVector_boxQuaternion]

/-- Holomorphic coordinates have bounds on compact sets. -/
theorem exists_isFieldChart_of_isBox {v : Y → Fin 3 → ℝ} {U V W : Set (ℂ × ℂ)}
    (hΦ : IsBox (leftMul he v) W Φ fun _ => I • ContinuousLinearMap.id ℝ (ℂ × ℂ)) (hW : IsOpen W)
    (hU : IsCompact U) (hVU : V ⊆ U) (hUW : U ⊆ W) : ∃ K, IsFieldChart he (fun _ => v) K V Φ
      fun _ => I • ContinuousLinearMap.id ℝ (ℂ × ℂ) := by
  obtain ⟨C, hC, h1⟩ := exists_norm_le_boxQuaternion (he := he) hΦ hW hU hUW
  have h2 (k : ℕ) : ∃ C, ∀ p ∈ U, ‖iteratedFDeriv ℝ k (boxQuaternion he Φ) p‖ ≤ C :=
    hU.exists_bound_of_continuousOn ((((contDiffOn_boxQuaternion hW hΦ
      ).continuousOn_iteratedFDerivWithin (m := k) (by exact_mod_cast le_top)
        hW.uniqueDiffOn).congr fun p hp => (iteratedFDerivWithin_of_isOpen k hW hp).symm).mono hUW)
  choose B hB using h2
  refine ⟨max C (max (B 0) (max (B 1) (B 2))), hΦ.contMDiffOn.mono (hVU.trans hUW),
    hΦ.injOn.mono (hVU.trans hUW), contDiffOn_const, ⟨fun p _ x => by simp [smul_smul],
      fun p _ x => ?_, fun p q _ _ => ?_⟩, fun p hp x => boxQuaternion_apply hΦ (hUW (hVU hp)) x,
    fun p hp x => (h1 p (hVU hp) x).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
    fun p hp k hk => (hB k p (hVU hp)).trans (by interval_cases k <;> simp)⟩
  · change ‖I • x - I • x‖ ≤ _
    rw [sub_self, norm_zero]
    positivity
  · rw [sub_self, norm_zero]
    exact mul_nonneg (hC.trans (le_max_left _ _)) (norm_nonneg _)

end Chart

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}

/-- The set `O` lies in coordinates along the plane `σ₀`. They serve for all fields that agree with
that of the plug there. -/
def PlugField.HasPlaneChart {thin : Set (S × ℝ)} (F : PlugField o ι a b c thin T L) (σ₀ : ℂ)
    (O : Set (ℝ × M)) : Prop :=
  ∃ (K : ℝ) (Ψ : ℂ × ℂ → ℝ × M) (A : Set M), IsCompact A ∧
    (∀ y ∈ A, F.winding y ≠ 0 ∧ ∃ t ∈ Ioo (5 / 2) (T + 1 / 2), y ∈ F.slice t) ∧
    MapsTo Ψ (ball 0 2) (univ ×ˢ A) ∧ O ⊆ Ψ '' ball 0 1 ∧
    ∀ {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → M → Fin 3 → ℝ}
      {Z : Set (ℝ × M)}, (∀ y ∈ A, (∀ t, v t y = F.field y) ∧ ∀ᶠ z in 𝓝 y,
        ∀ k, e k z = F.frame k z) → (∀ p : ℝ × M, p.2 ∈ A → (p ∈ Z ↔ p ∈ F.plane σ₀)) →
      IsAxisChart he v K Z Ψ fun _ => I • ContinuousLinearMap.id ℝ (ℂ × ℂ)

/-- The points near a plane have a complex time. -/
theorem PlugField.HasPlaneChart.exists_winding_eq {thin : Set (S × ℝ)}
    {F : PlugField o ι a b c thin T L} {σ₀ : ℂ} {O : Set (ℝ × M)} (h : F.HasPlaneChart σ₀ O)
    (hT : 0 < T) {p : ℝ × M} (hp : p ∈ O) :
    ∃ z : ℂ, z.im ∈ Ioo (5 / 2) (T + 1 / 2) ∧ F.winding p.2 = exp (2 * π / T * z) := by
  obtain ⟨K, Ψ, A, -, hA, hΨ, hO, -⟩ := h
  obtain ⟨q, hq, rfl⟩ := hO hp
  obtain ⟨h0, t, ht, hy⟩ := hA _ (hΨ (ball_subset_ball one_le_two hq)).2
  obtain ⟨s, t', ht', h1⟩ := F.exists_winding_eq hT (s := t) (t := t)
    (mem_biUnion (left_mem_Icc.2 le_rfl) hy) h0
  exact ⟨s + t' * I, by simpa [le_antisymm ht'.2 ht'.1] using ht, h1⟩

/-- Coordinates near a point of a plane, over a given neighbourhood. -/
private theorem exists_isAxisChart {thin : Set (S × ℝ)} (F : PlugField o ι a b c thin T L) {σ₀ : ℂ}
    (hσ₀ : σ₀.im ∈ Ioo (5 / 2) (T + 1 / 2)) (hT : 6 < T) (w₀ : ℂ) {U : Set M}
    (hU : U ∈ 𝓝 (F.back (w₀, σ₀.im))) : ∃ (K : ℝ) (Ψ : ℂ × ℂ → ℝ × M), ∃ A ⊆ U, IsCompact A ∧
      (∀ y ∈ A, F.winding y ≠ 0 ∧ ∃ t ∈ Ioo (5 / 2) (T + 1 / 2), y ∈ F.slice t) ∧
      MapsTo Ψ (ball 0 2) (univ ×ˢ A) ∧ Ψ '' ball 0 1 ∈ 𝓝 (F.backMap (2 + I * σ₀, w₀)) ∧
      ∀ {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
        {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → M → Fin 3 → ℝ}
        {Z : Set (ℝ × M)}, (∀ y ∈ A, (∀ t, v t y = F.field y) ∧ ∀ᶠ z in 𝓝 y,
          ∀ k, e k z = F.frame k z) → (∀ p : ℝ × M, p.2 ∈ A → (p ∈ Z ↔ p ∈ F.plane σ₀)) →
        IsAxisChart he v K Z Ψ fun _ => I • ContinuousLinearMap.id ℝ (ℂ × ℂ) := by
  have hΦ := F.isBox_planeMap (σ₀ := σ₀)
  have hW := F.isComplexChart_planeMap (σ₀ := σ₀) |>.isOpen
  set W : Set (ℂ × ℂ) := {x | (x.1, (σ₀ + x.2).im) ∈ F.back.source ∩ F.back ⁻¹' F.handlesᶜ}
  have hw₀ : (w₀, 0) ∈ W ∩ {x | (σ₀ + x.2).im ∈ Ioo (5 / 2) (T + 1 / 2)} := by
    refine ⟨?_, by simpa using hσ₀⟩
    change (w₀, (σ₀ + 0).im) ∈ F.back.source ∩ F.back ⁻¹' F.handlesᶜ
    rw [add_zero]
    exact F.mem_back_source_of_mem hσ₀ hT w₀
  have hU' : ∀ᶠ x in 𝓝 (w₀, (0 : ℂ)), (F.planeMap σ₀ x).2 ∈ U :=
    (hΦ.contMDiffOn.continuousOn.continuousAt (hW.mem_nhds hw₀.1)).snd.eventually_mem (by
      rwa [F.planeMap_eq, add_zero])
  obtain ⟨r, hr, hrW⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem ((hW.inter (isOpen_Ioo.preimage (f := fun x : ℂ × ℂ => (σ₀ + x.2).im)
      (by fun_prop))).mem_nhds hw₀) hU')
  obtain ⟨s, hs, hs1, hsr⟩ : ∃ s > 0, s ≤ 1 ∧ 2 * s ≤ r :=
    ⟨min 1 (r / 2), by positivity, min_le_left _ _, by linarith [min_le_right 1 (r / 2)]⟩
  let Q : Set (ℂ × ℂ) := closedBall (w₀, 0) (2 * s)
  have hQ : IsCompact Q := isCompact_closedBall _ _
  have hQr : Q ⊆ _ := (closedBall_subset_closedBall hsr).trans hrW
  have hQW : Q ⊆ W ∩ {x | (σ₀ + x.2).im ∈ Ioo (5 / 2) (T + 1 / 2)} := hQr.trans inter_subset_left
  have hbQ : MapsTo (fun p : ℂ × ℂ => (w₀, 0) + s • p) (ball 0 2) (ball (w₀, 0) (2 * s)) :=
    fun p hp => by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
      nlinarith [mem_ball_zero_iff.1 hp]
  obtain ⟨K, hK⟩ := exists_isFieldChart_of_isBox hΦ hW hQ ball_subset_closedBall
    (hQW.trans inter_subset_left)
  have hK1 := hK.comp_smul isOpen_ball isOpen_ball hs hs1 hbQ
  have hpl (x : ℂ × ℂ) (hx : x ∈ Q) : F.planeMap σ₀ x ∈ F.plane (σ₀ + x.2) := by
    rw [PlugField.plane_eq_range hT (hQW hx).2]
    exact ⟨x.1, rfl⟩
  refine ⟨K / s, fun p => F.planeMap σ₀ ((w₀, 0) + s • p), (fun x => (F.planeMap σ₀ x).2) '' Q,
    image_subset_iff.2 fun x hx => (hQr hx).2, hQ.image_of_continuousOn
      (continuous_snd.comp_continuousOn (hΦ.contMDiffOn.continuousOn.mono
        (hQW.trans inter_subset_left))), ?_, fun p hp =>
          ⟨trivial, _, ball_subset_closedBall (hbQ hp), rfl⟩, ?_, fun {e he v Z} hv hZ => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨fun h => ?_, _, (hQW hx).2, PlugField.mem_slice_of_mem_plane (hpl x hx)⟩
    have h1 := PlugField.mem_plane_iff.1 (hpl x hx)
    exact exp_ne_zero _ (h1.symm.trans h)
  · refine mem_of_superset ((hΦ.isOpen_image hW isOpen_ball ((ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by linarith))).trans (hQW.trans inter_subset_left))).mem_nhds
        ⟨(w₀, 0), mem_ball_self hs, F.planeMap_zero w₀⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨s⁻¹ • (x - (w₀, 0)), ?_, by simp [smul_smul, hs.ne']⟩
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_lt_iff₀ hs,
      mul_one]
    exact mem_ball_iff_norm.1 hx
  · set Ψ : ℂ × ℂ → ℝ × M := fun p => F.planeMap σ₀ ((w₀, 0) + s • p)
    have hA (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ × ℂ) 2) :
        (Ψ p).2 ∈ (fun x => (F.planeMap σ₀ x).2) '' Q := ⟨_, ball_subset_closedBall (hbQ hp), rfl⟩
    have hb (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ × ℂ) 2) :
        ∀ᶠ q in 𝓝 p, boxQuaternion he Ψ q = boxQuaternion F.isFrame Ψ q :=
      ((hK1.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds hp)).continuousAt.snd.eventually
        (hv _ (hA p hp)).2).mono fun q hq => boxQuaternion_congr_frame hq
    have hK0 : 0 ≤ K / s := (norm_nonneg _).trans
      (hK1.norm_iteratedFDeriv_le 0 (mem_ball_self two_pos) 0 (by simp))
    refine ⟨⟨hK1.contMDiffOn, hK1.injOn, hK1.contDiffOn, hK1.isNearlyStandard, fun p hp x => ?_,
      fun p hp x => ?_, fun p hp k hk => ?_⟩, fun _ _ _ => rfl, fun p hp => ?_, fun p hp => ?_⟩
    · rw [(hb p hp).self_of_nhds, (hv _ (hA p hp)).1, hK1.boxQuaternion_apply p hp]
    · rw [(hb p hp).self_of_nhds]
      exact hK1.norm_le p hp x
    · rw [(EventuallyEq.iteratedFDeriv ℝ (hb p hp) k).self_of_nhds]
      exact hK1.norm_iteratedFDeriv_le p hp k hk
    · rw [iteratedFDeriv_const_of_ne two_ne_zero]
      simpa using hK0
    · have h1 := hpl _ (ball_subset_closedBall (hbQ hp))
      rw [hZ _ (hA p hp)]
      change _ = _ ↔ _
      rw [show exp (2 * π / T * (Ψ p).1) * F.winding (Ψ p).2 = _ from h1]
      have hT0 : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
      have h2 : ‖s • p.2‖ < T := by
        rw [norm_smul, Real.norm_of_nonneg hs.le]
        nlinarith [(norm_snd_le p).trans_lt (mem_ball_zero_iff.1 hp), norm_nonneg p.2]
      change exp (2 * π / T * (σ₀ + (0 + s • p.2))) = _ ↔ _
      rw [zero_add, mul_add, exp_add, mul_eq_left₀ (exp_ne_zero _), exp_eq_one_iff]
      refine ⟨fun ⟨n, hn⟩ => ?_, fun h => ⟨0, by simp [h]⟩⟩
      have h3 : s • p.2 = n * (T * I) := by
        rw [div_mul_eq_mul_div, div_eq_iff hT0] at hn
        exact mul_left_cancel₀ (by simp [Real.pi_ne_zero] : (2 * π : ℂ) ≠ 0) (hn.trans (by ring))
      have h4 : n = 0 := by
        rw [h3, norm_mul, norm_mul, norm_I, mul_one, norm_intCast, norm_real,
          Real.norm_of_nonneg (by linarith), mul_lt_iff_lt_one_left (by linarith)] at h2
        exact Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
      rw [h4, Int.cast_zero, zero_mul] at h3
      exact (smul_eq_zero.1 h3).resolve_left hs.ne'

/-- **Coordinates near a point of a plane** outside the plug, for all late fields of a sequence. -/
theorem IsThinning.exists_hasPlaneChart {thin : ℕ → Set (S × ℝ)}
    {F : ∀ n, PlugField o ι a b c (thin n) T L} (hF : IsThinning F) (hT : 6 < T) {σ₀ : ℂ}
    (hσ₀ : σ₀.im ∈ Ioo (5 / 2) (T + 1 / 2)) (w₀ : ℂ) :
    ∃ O ∈ 𝓝 ((F 0).backMap (2 + I * σ₀, w₀)), ∀ᶠ n in atTop, (F n).HasPlaneChart σ₀ O := by
  obtain ⟨m, hm⟩ := hF.exists_frame_eq ((F 0).back (w₀, σ₀.im))
    (.inl (.inr ((F 0).back.map_source ((F 0).mem_back_source_of_mem hσ₀ hT w₀).1)))
  obtain ⟨K, Ψ, A, hAU, hA, hAs, hΨ, hO, h⟩ := exists_isAxisChart (F m) hσ₀ hT w₀
    (hF.back_eq m ▸ hm.eventually_nhds)
  refine ⟨_, ?_, (eventually_ge_atTop m).mono fun n hn => ⟨K, Ψ, A, hA, fun y hy => ?_, hΨ,
    Subset.rfl, fun {e he v Z} hv hZ => h (fun y hy => ⟨fun t => ((hv y hy).1 t).trans ?_,
      ((hv y hy).2.and (hAU hy)).mono fun z hz k => (hz.1 k).trans (hz.2 n hn k)⟩)
        fun p hp => (hZ p hp).trans ?_⟩⟩
  · rwa [PlugField.backMap_eq, hF.back_eq m, hF.backHeight_eq m, ← PlugField.backMap_eq] at hO
  · simpa only [PlugField.slice, hF.winding_eq n, hF.winding_eq m] using hAs y hy
  · exact ExactField.field_eq ((hF.form_eq n).trans (hF.form_eq m).symm)
      fun k => (hAU hy).self_of_nhds n hn k
  · simp only [PlugField.plane, hF.winding_eq n, hF.winding_eq m]

end SeibergWitten.HeegaardPlug
