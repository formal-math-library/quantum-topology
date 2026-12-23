/-
The lattice of angular forms in the harmonic forms of a frame.
-/
import Canon.Lemmas.Manifold.AngularFormFrame
import Canon.Lemmas.Manifold.CircleLattice.Lattice
import Canon.Lemmas.Manifold.FrameForm
import Canon.Lemmas.Manifold.FrameHodge.ExactPart
import Mathlib.LinearAlgebra.Alternating.Basic

/-!
# The lattice of angular forms in the harmonic forms

On a closed three-manifold with a frame and an orthonormal basis `h k` of its harmonic forms, the
coefficient vectors `l` for which `∑ k, l k • h k` is the angular form of a map to the circle are
cocompact and only finitely many lie in a ball.  These are the translations of the harmonic
coordinates by the components of the gauge group.

## Main results

* `Manifold.FrameHodge.exists_bound_sub_angular`: cocompactness.
* `Manifold.FrameHodge.finite_angular_inter_closedBall`: local finiteness.
-/

open Set Filter Topology MeasureTheory Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.FrameHodge

/-- The coefficients whose form is the angular form of a smooth map to the circle. -/
def angularCoeffs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (e : Fin 3 → (x : M) → TangentSpace I x) {n : ℕ} (h : Fin n → M → Fin 3 → ℝ) :
    Set (Fin n → ℝ) :=
  {l | ∃ F : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ F ∧ (∀ x, ‖F x‖ = 1) ∧
    ∀ x i, angularForm I F x (fun _ => e i x) = ∑ k, l k * h k x i}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- A form is determined by its values on the frame. -/
theorem form_ext_frame (he : IsLocalFrameOn I E ∞ e univ) {k : ℕ} {x : M}
    {η θ : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ}
    (h : ∀ v : Fin k → Fin 3, η (fun i => e (v i) x) = θ (fun i => e (v i) x)) : η = θ := by
  refine ContinuousAlternatingMap.toAlternatingMap_injective ?_
  refine Module.Basis.ext_alternating (he.toBasisAt (mem_univ x)) fun v _ => ?_
  have hb : (fun i => he.toBasisAt (mem_univ x) (v i)) = fun i => e (v i) x :=
    funext fun i => he.toBasisAt_coe (mem_univ x) (v i)
  rw [hb]
  exact h v

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M]

/-- The form with closed components is closed. -/
theorem extDeriv_ofFrame_eq_zero (he : IsLocalFrameOn I E ∞ e univ) {a : Fin 3 → M → ℝ}
    (ha : ∀ l, ContMDiff I 𝓘(ℝ) ∞ (a l)) (hcl : ∀ k x, frameCurl he a k x = 0) :
    extDeriv I (ofFrame he a) = 0 := by
  funext x
  refine form_ext_frame he fun v => ?_
  set D : Fin 3 → Fin 3 → ℝ := fun i j => frameDeriv e i (a j) x - frameDeriv e j (a i) x -
    ∑ k, structureFunction he i j k x • a k x
  have hanti : ∀ i j, D i j = -D j i := fun i j => by
    simp only [D, structureFunction_swap he i j, neg_smul, Finset.sum_neg_distrib]
    ring
  have hadj : ∀ k : Fin 3, D (k + 1) (k + 2) = 0 := fun k => by
    simpa [D, frameCurl] using hcl k x
  have h0 : ∀ i j, D i j = 0 := fun i j => by
    have h01 : D 0 1 = 0 := hadj 2
    have h12 : D 1 2 = 0 := hadj 0
    have h20 : D 2 0 = 0 := hadj 1
    have hcases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases hcases i with rfl | rfl | rfl <;> rcases hcases j with rfl | rfl | rfl <;>
      first
        | exact h01
        | exact h12
        | exact h20
        | linarith [hanti 1 0, hanti 2 1, hanti 0 2, hanti 0 0, hanti 1 1, hanti 2 2]
  have hv : (fun i => e (v i) x) = ![e (v 0) x, e (v 1) x] := by
    funext i
    fin_cases i <;> rfl
  rw [hv, extDeriv_ofFrame_apply he ha]
  exact h0 (v 0) (v 1)

/-- A closed form has closed components. -/
theorem frameCurl_apply_eq_zero (he : IsLocalFrameOn I E ∞ e univ)
    {θ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ} (hθ : IsSmoothForm I θ)
    (hd : extDeriv I θ = 0) :
    ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun x i => θ x ![e i x]) ∧
      ofFrame he (fun i x => θ x ![e i x]) = θ ∧
        ∀ k x, frameCurl he (fun i x => θ x ![e i x]) k x = 0 := by
  have hs : ∀ i, ContMDiff I 𝓘(ℝ) ∞ fun x => θ x ![e i x] := fun i =>
    hθ.contMDiff_apply_vectorField (contMDiffOn_univ.1 (he.contMDiffOn i))
  have heq : ofFrame he (fun i x => θ x ![e i x]) = θ := by
    funext x
    refine form_ext_frame he fun v => ?_
    have hv : (fun i => e (v i) x) = ![e (v 0) x] := by
      funext i
      fin_cases i
      rfl
    rw [hv, ofFrame_apply_frame]
  refine ⟨contMDiff_pi_space.2 hs, heq, fun k x => ?_⟩
  have h := extDeriv_ofFrame_apply he hs (k + 1) (k + 2) x
  rw [heq, hd] at h
  simpa [frameCurl] using h.symm

end Manifold.FrameHodge

namespace Manifold.FrameHodge

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The coefficient vectors of an orthonormal basis of the harmonic forms represent the classes
of closed one-forms. -/
theorem exists_harmonicClassMap (he : IsLocalFrameOn I E ∞ e univ) {n : ℕ}
    {h : Fin n → M → Fin 3 → ℝ} (hh : ∀ k, h k ∈ harmonicForms he)
    (horth : ∀ k l, ∫ x, ∑ i, h k x i * h l x i ∂frameVolume e = if k = l then (1 : ℝ) else 0)
    (hexp : ∀ b ∈ harmonicForms he,
      b = ∑ k, (∫ x, ∑ i, b x i * h k x i ∂frameVolume e) • h k) :
    ∃ Φ : (Fin n → ℝ) →ₗ[ℝ] ((x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ),
      (∀ w, IsSmoothForm I (Φ w)) ∧ (∀ w, extDeriv I (Φ w) = 0) ∧
      (∀ (w : Fin n → ℝ) (f : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ f →
        (∀ x v, Φ w x ![v] = mvfderiv I f x v) → w = 0) ∧
      (∀ θ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ, IsSmoothForm I θ →
        extDeriv I θ = 0 → ∃ (w : Fin n → ℝ) (f : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ f ∧
          ∀ x v, θ x ![v] = Φ w x ![v] + mvfderiv I f x v) ∧
      ∀ w x i, Φ w x (fun _ => e i x) = ∑ k, w k * h k x i := by
  let comb : (Fin n → ℝ) → Fin 3 → M → ℝ := fun w i x => ∑ k, w k * h k x i
  have hmem : ∀ w, (fun x i => comb w i x) ∈ harmonicForms he := fun w => by
    have heq : (fun x i => comb w i x) = ∑ k, w k • h k := by
      funext x i
      simp [comb, Finset.sum_apply]
    rw [heq]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hh k)
  have hsm : ∀ w i, ContMDiff I 𝓘(ℝ) ∞ (comb w i) := fun w i =>
    contMDiff_pi_space.1 (contMDiff_and_signature_eq_zero (hmem w)).1 i
  let Φ : (Fin n → ℝ) →ₗ[ℝ] ((x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :=
    { toFun := fun w => ofFrame he (comb w)
      map_add' := fun w w' => funext fun x => ContinuousAlternatingMap.ext_fin_one fun v => by
        rw [Pi.add_apply, ContinuousAlternatingMap.add_apply, ofFrame_apply, ofFrame_apply,
          ofFrame_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [comb, add_mul, Finset.sum_add_distrib, mul_add]
      map_smul' := fun c w => funext fun x => ContinuousAlternatingMap.ext_fin_one fun v => by
        rw [RingHom.id_apply, Pi.smul_apply, ContinuousAlternatingMap.smul_apply, ofFrame_apply,
          ofFrame_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [comb, Finset.mul_sum, mul_assoc, mul_left_comm] }
  have hframe : ∀ (w : Fin n → ℝ) x i, Φ w x ![e i x] = comb w i x := fun w x i =>
    ofFrame_apply_frame he (comb w) i x
  refine ⟨Φ, fun w => isSmoothForm_ofFrame he (hsm w),
    fun w => extDeriv_ofFrame_eq_zero he (hsm w) ((mem_harmonicForms he).1 (hmem w)).2.1,
    fun w f hf hwf => ?_, fun θ hθ hd => ?_, fun w x i => ?_⟩
  · have h0 := eq_zero_of_mem_harmonicForms he (hmem w) hf fun x i => by
      rw [← hframe w x i, hwf x (e i x)]
      rfl
    have hcoef := hexp _ (hmem w)
    funext k
    have hk : ∫ x, ∑ i, comb w i x * h k x i ∂frameVolume e = w k := by
      have hint : ∀ l, Integrable (fun x => ∑ i, h l x i * h k x i) (frameVolume e) := fun l => by
        have := isLocallyFiniteMeasure_frameVolume he
        exact (continuous_finsetSum _ fun i _ =>
          ((continuous_apply i).comp (contMDiff_and_signature_eq_zero (hh l)).1.continuous).mul
            ((continuous_apply i).comp
              (contMDiff_and_signature_eq_zero (hh k)).1.continuous)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      have hfun : (fun x => ∑ i, comb w i x * h k x i) =
          fun x => ∑ l, w l * ∑ i, h l x i * h k x i := by
        funext x
        simp only [comb, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [mul_assoc]
      rw [hfun, integral_finsetSum _ fun l _ => (hint l).const_mul (w l)]
      simp [integral_const_mul, horth]
    rw [← hk]
    have hz : ∀ x i, comb w i x = 0 := fun x i => congrFun (congrFun h0 x) i
    simp [hz]
  · obtain ⟨hb, heq, hcl⟩ := frameCurl_apply_eq_zero he hθ hd
    obtain ⟨b, f, hbh, hf, hbf⟩ := exists_harmonic_add_frameDeriv he hb hcl
    refine ⟨fun k => ∫ x, ∑ i, b x i * h k x i ∂frameVolume e, f, hf, fun x v => ?_⟩
    have hbw : ∀ i, comb (fun k => ∫ x, ∑ i, b x i * h k x i ∂frameVolume e) i x = b x i :=
      fun i => by
        conv_rhs => rw [hexp b hbh]
        simp [comb, Finset.sum_apply]
    have key : θ x = Φ (fun k => ∫ x, ∑ i, b x i * h k x i ∂frameVolume e) x +
        ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
          (mvfderiv I f x) := by
      refine form_ext_frame he fun u => ?_
      have hu : (fun i => e (u i) x) = ![e (u 0) x] := by
        funext i
        fin_cases i
        rfl
      rw [hu, ContinuousAlternatingMap.add_apply, hframe, hbw]
      exact hbf x (u 0)
    rw [key]
    rfl
  · have hu : (fun _ : Fin 1 => e i x) = ![e i x] := by
      funext j
      fin_cases j
      rfl
    rw [hu, hframe]

/-- **Cocompactness**: every coefficient vector is within one bound of one whose form is an
angular form. -/
theorem exists_bound_sub_angular (he : IsLocalFrameOn I E ∞ e univ) {n : ℕ}
    {h : Fin n → M → Fin 3 → ℝ} (hh : ∀ k, h k ∈ harmonicForms he)
    (horth : ∀ k l, ∫ x, ∑ i, h k x i * h l x i ∂frameVolume e = if k = l then (1 : ℝ) else 0)
    (hexp : ∀ b ∈ harmonicForms he,
      b = ∑ k, (∫ x, ∑ i, b x i * h k x i ∂frameVolume e) • h k) :
    ∃ R : ℝ, ∀ w : Fin n → ℝ, ∃ l ∈ angularCoeffs I e h, ‖w - l‖ ≤ R := by
  obtain ⟨Φ, hs, hd, hinj, hsurj, hval⟩ := exists_harmonicClassMap he hh horth hexp
  obtain ⟨R, hR⟩ := CircleLattice.exists_bound_sub_angularForm Φ hinj hsurj hs hd
  refine ⟨R, fun w => ?_⟩
  obtain ⟨l, F, hF, hF1, hl, hle⟩ := hR w
  exact ⟨l, ⟨F, hF, hF1, fun x i => by rw [← hl, hval]⟩, hle⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- The difference of two coefficient vectors of angular forms is one. -/
theorem sub_mem_angularCoeffs {n : ℕ} {h : Fin n → M → Fin 3 → ℝ} {l l' : Fin n → ℝ}
    (hl : l ∈ angularCoeffs I e h) (hl' : l' ∈ angularCoeffs I e h) :
    l - l' ∈ angularCoeffs I e h := by
  obtain ⟨F, hF, hF1, hFl⟩ := hl
  obtain ⟨G, hG, hG1, hGl⟩ := hl'
  have hG' : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => starRingEnd ℂ (G x) :=
    Complex.conjCLE.contDiff.comp_contMDiff hG
  refine ⟨fun x => F x * starRingEnd ℂ (G x),
    (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).comp_contMDiff (hF.prodMk_space hG'),
    fun x => by simp [hF1, hG1], fun x i => ?_⟩
  rw [angularForm_mul I (hF.mdifferentiableAt (by simp)) (hG'.mdifferentiableAt (by simp))
    (hF1 x) (by simp [hG1]), ContinuousAlternatingMap.add_apply,
    CircleLattice.angularForm_conj hG hG1, Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
    hFl, hGl, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  simp [sub_mul]

/-- **Local finiteness**: only finitely many coefficient vectors in a ball have angular forms. -/
theorem finite_angular_inter_closedBall (he : IsLocalFrameOn I E ∞ e univ) {n : ℕ}
    {h : Fin n → M → Fin 3 → ℝ} (hh : ∀ k, h k ∈ harmonicForms he)
    (horth : ∀ k l, ∫ x, ∑ i, h k x i * h l x i ∂frameVolume e = if k = l then (1 : ℝ) else 0)
    (hexp : ∀ b ∈ harmonicForms he,
      b = ∑ k, (∫ x, ∑ i, b x i * h k x i ∂frameVolume e) • h k) (R : ℝ) :
    (angularCoeffs I e h ∩ Metric.closedBall 0 R).Finite := by
  obtain ⟨Φ, hs, hd, hinj, hsurj, hval⟩ := exists_harmonicClassMap he hh horth hexp
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (CircleLattice.eventually_eq_zero_of_angularForm Φ hs hd hinj)
  have hzero : ∀ l ∈ angularCoeffs I e h, dist l 0 < ε → l = 0 := by
    rintro l ⟨F, hF, hF1, hl⟩ hlt
    refine hball hlt F hF hF1 (funext fun x => form_ext_frame he fun u => ?_)
    have hu : (fun i => e (u i) x) = fun _ => e (u 0) x := by
      funext i
      fin_cases i
      rfl
    rw [hu, hval, hl]
  obtain ⟨t, -, ht, hcover⟩ :=
    (isCompact_closedBall (0 : Fin n → ℝ) R).finite_cover_balls (half_pos hε)
  choose c hc using fun l : ↥(angularCoeffs I e h ∩ Metric.closedBall 0 R) =>
    mem_iUnion₂.1 (hcover l.2.2)
  have := ht.to_subtype
  refine Set.finite_coe_iff.1 (Finite.of_injective (fun l => (⟨c l, (hc l).1⟩ : t)) fun l l' hll =>
    Subtype.ext (sub_eq_zero.1 (hzero _ (sub_mem_angularCoeffs l.2.1 l'.2.1) ?_)))
  have hcc : c l = c l' := congrArg Subtype.val hll
  have h1 := Metric.mem_ball.1 (hc l).2
  have h2 := Metric.mem_ball.1 (hc l').2
  rw [dist_zero_right, ← dist_eq_norm]
  calc dist (l : Fin n → ℝ) l' ≤ dist (l : Fin n → ℝ) (c l) + dist (l' : Fin n → ℝ) (c l) :=
        dist_triangle_right _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 (hcc ▸ h2)
    _ = ε := add_halves ε

end Manifold.FrameHodge

end
