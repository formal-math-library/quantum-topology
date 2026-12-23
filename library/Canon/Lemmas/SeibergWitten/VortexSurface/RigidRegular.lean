/-
Monopoles near a rigid path of pairs are regular.
-/
import Canon.Lemmas.MonopoleFloer.Levels.MovingEquation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.RegularEstimate
import Canon.Lemmas.SeibergWitten.VortexSurface.ClockVariation
import Canon.Lemmas.SeibergWitten.VortexSurface.PathSections

/-!
# Monopoles near a rigid path

Let the linearised Seiberg-Witten equations along a path of pairs and some clocks have an estimate.
Then the monopoles near this path are regular for all equations with small perturbations, if the
clocks are a condition and their dimension is not negative.

## Main result

* `SeibergWitten.VortexSurface.IsRigidWith.exists_isRegular`
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs FurtherProofs.MonopoleKnot Set
open FurtherProofs.InstantonKnot (MetricFrame)
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {D : SliceDatum} {z : ℝ → MonopoleFloer.Field D.Slice}
  {U : ℝ × D.Slice → SpinorPair ≃ₗᵢ[ℝ] PairSpace}
  (hU : ∀ c κ q, D.pathEquiv (c, κ) q = U q (extendedSection (c q.1, κ q.1) q.2))
include hU

/-- **The linearised equations along a path** on test fields. -/
private theorem linearisation_eq (hz : IsSmoothFamily z) {V : ℝ → D.Slice → SpinorPair}
    (hV : IsTestField univ V) (q : ℝ × D.Slice) :
    D.spinc.linearisation (D.pathEquiv (0, z)) (fun q => U q (V q.1 q.2)) q =
      U q (pathHessian D.isLocalFrameOn D.field 1 (fun t y => imQ ((z t).1 y)) (fun t => (z t).2)
        V q.1 q.2) := by
  obtain ⟨hc, hκ⟩ := isSmoothFamily_triple hV.1
  have h4 := linearisation_toPath D.isLocalFrameOn D.contMDiff_field D.field_ne_zero
    (c := fun t => (extendedSection.symm (V t)).1) (w := fun t => (extendedSection.symm (V t)).2)
    (hc.prodMk_space (hκ.1.prodMk_space hκ.2)) hz
  have h5 : toPath D.isLocalFrameOn D.contMDiff_field D.field_ne_zero
      (fun t => (extendedSection.symm (V t)).1) (fun t => (extendedSection.symm (V t)).2) =
        fun q => U q (V q.1 q.2) := pathEquiv_symm hU V
  rw [h5] at h4
  exact (congrFun h4 q).trans (pathEquiv_linearised hU isSmoothMap_zero rfl hz hV.1 q)

/-- **The derivative of the clock** on test fields. -/
theorem hasDerivAt_clock {b : ℝ → ℝ} (hb : Continuous b) (hbc : HasCompactSupport b)
    {η : D.Slice → Fin 3 → ℝ} (hη : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η)
    {u : ℝ × D.Slice → PairSpace} (hu : D.spinc.pairs.IsSmooth u) {V : ℝ → D.Slice → SpinorPair}
    (hV : IsTestField univ V) (c : ℝ) :
    HasDerivAt (fun s : ℝ => curvatureMean D.isLocalFrameOn D.field b η
      (D.neck.slice (u + s • fun q => U q (V q.1 q.2))) - c)
        (∫ p : ℝ × D.Slice, ⟪clockField D.isLocalFrameOn b η p.1 p.2, V p.1 p.2⟫
          ∂(volume.prod (frameVolume D.frame))) 0 := by
  obtain ⟨w, hw⟩ : ∃ w, w = fun q => U q (V q.1 q.2) := ⟨_, rfl⟩
  have hws : D.spinc.pairs.IsSmooth w := hw ▸ (isSmooth_section hU hV).1
  have h1 (t : ℝ) (y : D.Slice) : (D.neck.slice w t).1 y = (2 : ℝ) • imPart (V t y).fst := by
    have h2 : D.neck.slice w = fun t => (extendedSection.symm (V t)).2 := by
      rw [hw, ← pathEquiv_symm hU V]
      exact congrArg Prod.snd (D.pathEquiv.symm_apply_apply _)
    rw [h2]
    ext k
    fin_cases k <;> rfl
  have h2 (s : ℝ) : curvatureMean D.isLocalFrameOn D.field b η (D.neck.slice (u + s • w)) - c =
      s * (∫ p : ℝ × D.Slice, ⟪clockField D.isLocalFrameOn b η p.1 p.2, V p.1 p.2⟫
        ∂(volume.prod (frameVolume D.frame))) +
          (curvatureMean D.isLocalFrameOn D.field b η (D.neck.slice u) - c) := by
    have h3 := curvatureMean_sub D.isLocalFrameOn D.contMDiff_field D.field_ne_zero hb hbc hη
      (SliceDatum.isSmoothFamily_slices hu) (SliceDatum.isSmoothFamily_slices
        (hu.add (hws.const_smul s))) (V := fun t y => s • V t y) fun t y => by
          have h4 := congrArg (fun x : MonopoleFloer.Field D.Slice => x.1 y)
            (D.neck.slice_add_smul u w s t)
          refine (congrArg (· - _) h4).trans ((add_sub_cancel_left _ _).trans
            ((congrArg (s • ·) (h1 t y)).trans ?_))
          ext k
          fin_cases k <;> simp [imPart] <;> ring
    simp only [real_inner_smul_right, integral_const_mul] at h3
    rw [← h3]
    exact (sub_add_sub_cancel _ _ _).symm
  rw [← hw]
  simp only [h2]
  exact (((hasDerivAt_id (0 : ℝ)).mul_const _).add_const _).congr_deriv (one_mul _)

omit hU in
/-- **Monopoles near a rigid path are regular**, with its clocks as a condition, if the dimension of
the path is not negative.  They may solve the equations for other perturbations with a small
derivative `B`.  The spin-c structure `S` on the cylinder may be another one with the same smooth
fields and the same linearised equations. -/
theorem IsRigidWith.exists_isRegular {m : ℕ} {b : Fin m → ℝ → ℝ} (hb : ∀ i, Continuous (b i))
    (hbc : ∀ i, HasCompactSupport (b i)) {η : Fin m → D.Slice → Fin 3 → ℝ}
    (hη : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (η i))
    (h : IsRigidWith D.isLocalFrameOn D.field
      (fun i => clockField D.isLocalFrameOn (b i) (η i)) z)
    (hz : IsSmoothFamily z) {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × D.Slice) 4}
    (hμ : T.volume = (volume : Measure ℝ).prod (frameVolume D.frame)) {S : SpincBundle T}
    (hs : ∀ {v}, S.pairs.IsSmooth v ↔ D.spinc.pairs.IsSmooth v)
    (hl : ∀ {u w}, D.spinc.pairs.IsSmooth w → S.linearisation u w = D.spinc.linearisation u w)
    (hu : S.theory.IsField (D.pathEquiv (0, z)))
    {Φ : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ]
    (Λ : (Fin m → ℝ) ≃L[ℝ] Φ) {C : Unit → (ℝ × D.Slice → PairSpace) → Φ}
    (hC : S.theory.IsCondition C) {c : Fin m → ℝ} (hCb : ∀ v, C () v = Λ fun i =>
      curvatureMean D.isLocalFrameOn D.field (b i) (η i) (D.pathEquiv.symm v).2 - c i)
    {P : S.Family Unit} (hP : P.metric () = 1)
    (hB : P.IsTermDeriv () (D.pathEquiv (0, z)) 0) {d : ℤ}
    (hd : (P.problem C).HasDimension ((), D.pathEquiv (0, z)) d) (hd0 : 0 ≤ d) :
    ∃ δ > 0, ∀ {P' : S.Family Unit} {u : ℝ × D.Slice → PairSpace}
      {B : Lp PairSpace 2 T.volume →L[ℝ] Lp PairSpace 2 T.volume}, S.theory.IsField u →
      (∀ q, ‖u q - D.pathEquiv (0, z) q‖ ≤ δ) → P'.metric () = 1 → P'.IsTermDeriv () u B →
      ‖B‖ ≤ δ → (P'.problem C).IsRegular ((), u) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) D.Slice
  obtain ⟨U, hU⟩ := exists_forall_isometry D
  obtain ⟨K, hK⟩ := h.exists_le
  have h1 {P : S.Family Unit} (hP : P.metric () = 1) (q : ℝ × D.Slice) :
      (P.metric ()).toFun q = 1 := by
    rw [hP]
    rfl
  have h2 {v w : ℝ × D.Slice → PairSpace} (hv : S.pairs.IsSmooth v)
      {V : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V) (hw : w = fun q => U q (V q.1 q.2)) :
      HasDerivAt (fun s : ℝ => C () (v + s • w))
        (Λ fun i => ∫ p : ℝ × D.Slice, ⟪clockField D.isLocalFrameOn (b i) (η i) p.1 p.2, V p.1 p.2⟫
          ∂(volume.prod (frameVolume D.frame))) 0 := by
    simp only [hCb, hw]
    exact Λ.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_pi.2 fun i =>
      hasDerivAt_clock hU (hb i) (hbc i) (hη i) (hs.1 hv) hV (c i))
  have h3 : (P.problem C).IsRegular ((), D.pathEquiv (0, z)) := by
    refine SpincBundle.Family.isRegular_of_forall_le hu (h1 hP) hB hd hd0
      (K := |K| * (1 + ‖(Λ.symm : Φ →L[ℝ] Fin m → ℝ)‖)) fun w hw hwc a ha => ?_
    rw [hl (hs.1 hw)]
    obtain ⟨V, hV, rfl⟩ := exists_isTestField hU (hs.1 hw) hwc
    rw [ha.unique (h2 hu.1 hV rfl)]
    simp only [linearisation_eq hU hz hV, LinearIsometryEquiv.norm_map, hμ]
    obtain ⟨f, hf⟩ : ∃ f : Fin m → ℝ, f = fun i => ∫ p : ℝ × D.Slice,
        ⟪clockField D.isLocalFrameOn (b i) (η i) p.1 p.2, V p.1 p.2⟫
          ∂(volume.prod (frameVolume D.frame)) := ⟨_, rfl⟩
    have h4 := (Λ.symm : Φ →L[ℝ] Fin m → ℝ).le_opNorm (Λ f)
    rw [ContinuousLinearEquiv.coe_coe, Λ.symm_apply_apply] at h4
    rw [← hf]
    refine (hK V hV).trans ?_
    rw [← hf, mul_assoc]
    refine mul_le_mul (le_abs_self K) ?_ (add_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      (abs_nonneg K)
    have h5 {p k a : ℝ} (hp : 0 ≤ p) (hk : 0 ≤ k) (ha : 0 ≤ a) (hf : ‖f‖ ≤ k * a) :
        p + ‖f‖ ≤ (1 + k) * (p + a) := by
      nlinarith [mul_nonneg hk hp]
    exact h5 (Real.sqrt_nonneg _) (norm_nonneg _) (norm_nonneg _) h4
  obtain ⟨δ, hδ, h4⟩ := SpincBundle.Family.exists_isRegular hC hu (h1 hP) hB h3
    fun v w a hv hw hwc ha => by
      obtain ⟨V, hV, hw'⟩ := exists_isTestField hU (hs.1 hw) hwc
      rw [ha.unique (h2 hu.1 hV hw')]
      exact h2 hv.1 hV hw'
  exact ⟨δ, hδ, fun hu' huδ hP' => h4 hu' huδ (h1 hP')⟩

end SeibergWitten.VortexSurface
