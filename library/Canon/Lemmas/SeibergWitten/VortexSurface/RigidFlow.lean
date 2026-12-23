/-
The flow along a solution that is isolated for given clocks.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ConstantPerturbation
import Canon.Lemmas.MonopoleFloer.Levels.RigidValue
import Canon.Lemmas.SeibergWitten.VortexSurface.MovingLine
import Canon.Lemmas.SeibergWitten.VortexSurface.PathIndex
import Canon.Lemmas.SeibergWitten.VortexSurface.TemporalGauge

/-!
# The dimension of rigid lines

The Seiberg-Witten equations for a one-form that moves for a while may have a solution that is
isolated for given values of some clocks. Let the monopoles at its ends be nondegenerate, and let
the linearised equations have as many independent solutions as there are clocks. Then the spectral
flow from one end to the other is the number of the clocks.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.flow_eq_of_isRigidWith`
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace FurtherProofs.MonopoleKnot

section Cut

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- A path of functions that converges at both ends is near one that is constant far out. -/
private theorem exists_near_functions {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → Y → V} (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ fun p : ℝ × Y => f p.1 p.2)
    {a b : Y → V} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ a) (hb : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ b) {R δ : ℝ}
    (hR : 0 ≤ R) (h₀ : ∀ t ≤ -R, ∀ y, ‖f t y - a y‖ ≤ δ) (h₁ : ∀ t ≥ R, ∀ y, ‖f t y - b y‖ ≤ δ)
    (hδ : 0 ≤ δ) : ∃ g : ℝ → Y → V,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ (fun p : ℝ × Y => g p.1 p.2) ∧
      (∀ t ≤ -(R + 1), g t = a) ∧ (∀ t ≥ R + 1, g t = b) ∧ ∀ t y, ‖f t y - g t y‖ ≤ δ := by
  let β₀ (t : ℝ) := Real.smoothTransition (-t - R)
  let β₁ (t : ℝ) := Real.smoothTransition (t - R)
  have hβ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => β₀ p.1) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => β₁ p.1 :=
    ⟨(Real.smoothTransition.contDiff.comp (contDiff_neg.sub contDiff_const)).contMDiff.comp
      contMDiff_fst, (Real.smoothTransition.contDiff.comp
        (contDiff_id.sub contDiff_const)).contMDiff.comp contMDiff_fst⟩
  refine ⟨fun t y => f t y + (β₀ t • (a y - f t y) + β₁ t • (b y - f t y)), hf.add
    ((hβ.1.smul ((ha.comp contMDiff_snd).sub hf)).add (hβ.2.smul ((hb.comp contMDiff_snd).sub hf))),
    fun t ht => funext fun y => ?_, fun t ht => funext fun y => ?_, fun t y => ?_⟩
  · simp [β₀, β₁, Real.smoothTransition.one_of_one_le (show 1 ≤ -t - R by linarith),
      Real.smoothTransition.zero_of_nonpos (show t - R ≤ 0 by linarith)]
  · simp [β₀, β₁, Real.smoothTransition.one_of_one_le (show 1 ≤ t - R by linarith),
      Real.smoothTransition.zero_of_nonpos (show -t - R ≤ 0 by linarith)]
  · have h2 {β : ℝ} (hβ : β ∈ Icc 0 1) {v w : V} (h : ‖v - w‖ ≤ δ) : ‖β • (w - v)‖ ≤ δ := by
      rw [norm_smul, Real.norm_of_nonneg hβ.1, norm_sub_rev]
      exact (mul_le_of_le_one_left (norm_nonneg _) hβ.2).trans h
    have h3 (s : ℝ) : Real.smoothTransition s ∈ Icc 0 1 :=
      ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
    rw [sub_add_cancel_left, norm_neg]
    rcases le_total t (-R) with ht | ht
    · simpa [β₁, Real.smoothTransition.zero_of_nonpos (show t - R ≤ 0 by linarith)] using
        h2 (h3 _) (h₀ t ht y)
    rcases le_total R t with ht' | ht'
    · simpa [β₀, Real.smoothTransition.zero_of_nonpos (show -t - R ≤ 0 by linarith)] using
        h2 (h3 _) (h₁ t ht' y)
    · simpa [β₀, β₁, Real.smoothTransition.zero_of_nonpos (show -t - R ≤ 0 by linarith),
        Real.smoothTransition.zero_of_nonpos (show t - R ≤ 0 by linarith)] using hδ

/-- A path that converges at both ends is near one that is constant far out. -/
private theorem exists_near_path {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {x y : MonopoleFloer.Field Y} {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z)
    (hx : IsSmoothField x) (hy : IsSmoothField y) (h₀ : TendsToField e atBot z x)
    (h₁ : TendsToField e atTop z y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (z' : ℝ → MonopoleFloer.Field Y) (R : ℝ), IsSmoothFamily z' ∧ (∀ t ≤ -R, z' t = x) ∧
      (∀ t ≥ R, z' t = y) ∧ ∀ t p, ‖(z t).1 p - (z' t).1 p‖ ≤ δ ∧ ‖(z t).2 p - (z' t).2 p‖ ≤ δ := by
  obtain ⟨R₀, hR₀⟩ := eventually_atBot.1 ((h₀.1 [] δ hδ).and (h₀.2 [] δ hδ))
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 ((h₁.1 [] δ hδ).and (h₁.2 [] δ hδ))
  obtain ⟨R, hR, h2, h3⟩ : ∃ R, 0 ≤ R ∧ -R₀ ≤ R ∧ R₁ ≤ R := ⟨max 0 (max (-R₀) R₁), by simp⟩
  obtain ⟨A, hA, hA₀, hA₁, hA'⟩ := exists_near_functions hz.1 hx.1 hy.1 hR
    (fun t ht p => ((hR₀ t (by linarith)).1 p).le) (fun t ht p => ((hR₁ t (h3.trans ht)).1 p).le)
    hδ.le
  obtain ⟨φ, hφ, hφ₀, hφ₁, hφ'⟩ := exists_near_functions hz.2 hx.2 hy.2 hR
    (fun t ht p => ((hR₀ t (by linarith)).2 p).le) (fun t ht p => ((hR₁ t (h3.trans ht)).2 p).le)
    hδ.le
  exact ⟨fun t => (A t, φ t), R + 1, ⟨hA, hφ⟩, fun t ht => Prod.ext (hA₀ t ht) (hφ₀ t ht),
    fun t ht => Prod.ext (hA₁ t ht) (hφ₁ t ht), fun t p => ⟨hA' t p, hφ' t p⟩⟩

end Cut

namespace SliceDatum

variable {D : SliceDatum} {c a a' x y : MonopoleFloer.Field D.Slice}
  {z : ℝ → MonopoleFloer.Field D.Slice} {m : ℕ} {W : Fin m → ℝ → D.Slice → SpinorPair}

/-- **The flow along a rigid line** with as many columns as clocks is their number. -/
theorem flow_eq_of_isRigidWith (hD : D.perturbation = fun _ => c)
    (hq : IsTame D.isLocalFrameOn D.field fun _ => a)
    (hq' : IsTame D.isLocalFrameOn D.field fun _ => a') (hx : (D.perturb hq).IsNondegenerate x)
    (hy : (D.perturb hq').IsNondegenerate y) (hz : IsSmoothFamily z)
    (h₀ : TendsToField D.frame atBot z x) (h₁ : TendsToField D.frame atTop z y)
    (hW : ∀ i, IsTestField univ (W i)) (h : IsRigidWith D.isLocalFrameOn D.field W z)
    (hc : HasColumns D.isLocalFrameOn D.field m (fun t y => imQ ((z t).1 y)) fun t => (z t).2) :
    D.flow x y = m := by
  obtain ⟨k, hk⟩ := exists_hasFlow (zeroPart_mem_symmOps (D := D) hx.1.smooth)
  obtain ⟨k', hk'⟩ := exists_hasFlow (zeroPart_mem_symmOps (D := D) hy.1.smooth)
  rw [← HasDegree.sub_eq_flow hk hk' hx.1.smooth hy.1.smooth]
  replace hk := (hasDegree_iff_of_const hD hq hx.1.smooth).2 hk
  replace hk' := (hasDegree_iff_of_const hD hq' hy.1.smooth).2 hk'
  obtain ⟨δ, hδ, hc⟩ := hc.exists_forall_near D.contMDiff_field D.field_ne_zero
  obtain ⟨K, hK⟩ := h.exists_le
  obtain ⟨δ', hδ', h2, h3⟩ : ∃ δ' > 0, 3 * δ' ≤ δ ∧ |K| * (3 * δ') ≤ 1 / 2 := by
    refine ⟨min (δ / 3) (1 / (6 * (|K| + 1))), by positivity, ?_, ?_⟩
    · linarith [min_le_left (δ / 3) (1 / (6 * (|K| + 1)))]
    · have h2 := mul_le_mul_of_nonneg_left (min_le_right (δ / 3) (1 / (6 * (|K| + 1))))
        (abs_nonneg K)
      have h3 : |K| * (1 / (6 * (|K| + 1))) ≤ 1 / 6 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
  obtain ⟨z', R, hz', hz₀, hz₁, hzz⟩ := exists_near_path hz hx.1.smooth hy.1.smooth h₀ h₁ hδ'
  let A (t : ℝ) (p : D.Slice) : ℍ[ℝ] := imQ ((z' t).1 p)
  let φ (t : ℝ) := (z' t).2
  have hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × D.Slice => A p.1 p.2 :=
    imQCLM.contMDiff.comp hz'.1
  have hd (t : ℝ) (p : D.Slice) : ‖(z t).2 p - φ t p‖ + ‖imQ ((z t).1 p) - A t p‖ ≤ 3 * δ' := by
    have h4 : imQ ((z t).1 p) - A t p = imQ ((z t).1 p - (z' t).1 p) := (map_sub imQCLM _ _).symm
    rw [h4]
    linarith [hzz t p, VortexLine.norm_imQ_le (a := (z t).1 p - (z' t).1 p)]
  have hg (t : ℝ) : gaugeField D.isLocalFrameOn D.field
      (fun p => Complex.exp ((0 : ℝ) * Complex.I)) (fun p => imPart (A t p), φ t) = z' t :=
    gaugeField_imPart_imQ (z' t)
  obtain ⟨G, K', hG, hc⟩ := hc A φ hA hz'.2 fun t p => (hd t p).trans h2
  refine le_antisymm (sub_le_of_pathMean_le hq hq' hx hy hk hk' hA hz'.2 (γ := fun _ _ => 0)
    contMDiff_const (fun t p => by simp [A, imQ]) (fun t ht => (hg t).trans (hz₀ t ht))
    (fun t ht => (hg t).trans (hz₁ t ht)) hW (K := 2 * |K|) fun V hV => ?_)
    (le_sub_of_pathMean_le hq hq' hx hy hk hk' hA hz'.2 (γ := fun _ _ => 0) contMDiff_const
      (fun t p => by simp [A, imQ]) (fun t ht => (hg t).trans (hz₀ t ht))
      (fun t ht => (hg t).trans (hz₁ t ht)) hG hc)
  have h4 := (hV.pathHessian (he := D.isLocalFrameOn) D.contMDiff_field D.field_ne_zero hA hz'.2
    1).pathMean_le_add D.isLocalFrameOn hV (F := pathHessian D.isLocalFrameOn D.field 1
      (fun t y => imQ ((z t).1 y)) (fun t => (z t).2) V) zero_le_one (c := 3 * δ') (by positivity)
        fun t p => by
    rw [one_mul, ← sub_le_iff_le_add']
    exact (norm_sub_norm_le _ _).trans ((norm_pathHessian_sub_le D.field_ne_zero (.inl rfl) A φ V t
      p).trans (mul_le_mul_of_nonneg_right (hd t p) (norm_nonneg _)))
  have h5 : ‖fun i => ∫ p : ℝ × D.Slice, ⟪W i p.1 p.2, V p.1 p.2⟫
      ∂(volume.prod (frameVolume D.frame))‖ ≤ ∑ i, |∫ p : ℝ × D.Slice, ⟪V p.1 p.2, W i p.1 p.2⟫
        ∂(volume.prod (frameVolume D.frame))| := by
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2 fun i => ?_
    simp only [← real_inner_comm (V _ _)]
    exact Finset.single_le_sum (f := fun i => |∫ p : ℝ × D.Slice, ⟪W i p.1 p.2, V p.1 p.2⟫
      ∂(volume.prod (frameVolume D.frame))|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have h6 := (hK V hV).trans (mul_le_mul_of_nonneg_right (le_abs_self K)
    (add_nonneg (pathMean_nonneg _) (norm_nonneg _)))
  have h7 := mul_le_mul_of_nonneg_left (add_le_add h4 h5) (abs_nonneg K)
  have h8 := mul_le_mul_of_nonneg_right h3 (pathMean_nonneg (e := D.frame) V)
  linarith

end SliceDatum

end FurtherProofs.MonopoleKnot
