/-
The horizontal push of a fibred manifold in a fibre chart.
-/
import Canon.Lemmas.Skein.Fibred.AmbientPush
import Canon.Lemmas.Reidemeister.Smooth.StaticSmall

/-!
# The horizontal push in a fibre chart

In a fibre chart `ψ : ℝ³ → M` of a fibred manifold the points are moved horizontally by a
polynomial vector field with coefficients `b`, damped by the cube of a function `f` of the shadow
and by a function `μ` of the height.  For small coefficients these pushes are diffeomorphisms of
`M`, they form a smooth family starting at the identity, and they move compact sets little.

## Main definitions and results

* `Skein.Fibred.pushMap`: the horizontal push.
* `Skein.Fibred.IsFibreChart.eventually_exists_diffeomorph_pushMap`: for small coefficients the
  pushes with coefficients `Real.smoothTransition v • b` are a smooth family of diffeomorphisms.
* `Skein.Fibred.IsFibreChart.eventually_image_pushMap_subset`: for small coefficients a compact
  set stays inside a given open neighbourhood.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

open Reidemeister Reidemeister.Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
  {f : EuclideanSpace ℝ (Fin 2) → ℝ} {μ : ℝ → ℝ}

/-! ## The displacement in the chart -/

/-- The displacement of the horizontal push in the coordinates of the fibre chart, as a function
of the coefficients and the point: the horizontal lift of the polynomial field, damped by the
cube of the function `f` of the shadow and by the function `μ` of the height. -/
def pushDisp (S D : ℕ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) (μ : ℝ → ℝ)
    (z : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (f (shadowL z.2) ^ 3 * μ (z.2 2)) • horizLift (pertField S D z.1 z.2)

/-- The displacement at the coefficients `b` and the point `q`. -/
theorem pushDisp_apply (S D : ℕ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) (μ : ℝ → ℝ)
    (b : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) (q : EuclideanSpace ℝ (Fin 3)) :
    pushDisp S D f μ (b, q) = (f (shadowL q) ^ 3 * μ (q 2)) • horizLift (pertField S D b q) :=
  rfl

/-- The displacement is smooth in the coefficients and the point. -/
theorem contDiff_pushDisp (S D : ℕ) (hf : ContDiff ℝ ∞ f) (hμ : ContDiff ℝ ∞ μ) :
    ContDiff ℝ ∞ (pushDisp S D f μ) := by
  have h1 : ContDiff ℝ ∞ fun z : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) ×
      EuclideanSpace ℝ (Fin 3) => f (shadowL z.2) :=
    hf.comp (shadowL.contDiff.comp contDiff_snd)
  have h2 : ContDiff ℝ ∞ fun z : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) ×
      EuclideanSpace ℝ (Fin 3) => μ (z.2 2) :=
    hμ.comp ((contDiff_piLp_apply (p := 2) (i := (2 : Fin 3))).comp contDiff_snd)
  exact ((h1.pow 3).mul h2).smul (horizLift.contDiff.comp (contDiff_pertField S D))

/-- The displacement with zero coefficients vanishes. -/
@[simp]
theorem pushDisp_zero (S D : ℕ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) (μ : ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) : pushDisp S D f μ (0, q) = 0 := by
  simp [pushDisp_apply, pertField_zero]

/-- The cylinder over the closed unit disc with heights in the closed support of `μ`: the points
outside it are not displaced. -/
def pushCyl (μ : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | shadowL q ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧ q 2 ∈ tsupport μ}

/-- The cylinder is compact when `μ` has compact support. -/
theorem isCompact_pushCyl (hμc : HasCompactSupport μ) : IsCompact (pushCyl μ) := by
  have hc2 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 2 :=
    (continuous_apply 2).comp (PiLp.continuous_ofLp 2 _)
  have hcl : IsClosed (pushCyl μ) :=
    (Metric.isClosed_closedBall.preimage shadowL.continuous).inter
      ((isClosed_tsupport μ).preimage hc2)
  have hJ : Continuous fun z : EuclideanSpace ℝ (Fin 2) × ℝ =>
      (horizLift z.1 + z.2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) :
        EuclideanSpace ℝ (Fin 3)) :=
    (horizLift.continuous.comp continuous_fst).add (continuous_snd.smul continuous_const)
  refine ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).prod hμc).image hJ
    |>.of_isClosed_subset hcl ?_
  rintro q ⟨hq1, hq2⟩
  refine ⟨(shadowL q, q 2), ⟨hq1, hq2⟩, ?_⟩
  ext i
  fin_cases i <;> simp [horizLift, shadowL]

/-- The points outside the cylinder are not displaced, if `f` vanishes outside the open unit
disc. -/
theorem pushDisp_of_notMem (S D : ℕ)
    (hf1 : ∀ x, f x ≠ 0 → x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (b : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∉ pushCyl μ) : pushDisp S D f μ (b, q) = 0 := by
  by_cases h1 : f (shadowL q) = 0
  · simp [pushDisp_apply, h1]
  · have h2 : q 2 ∉ tsupport μ := fun h2 => hq ⟨Metric.ball_subset_closedBall (hf1 _ h1), h2⟩
    have h3 : μ (q 2) = 0 := image_eq_zero_of_notMem_tsupport h2
    simp [pushDisp_apply, h3]

/-! ## The horizontal push -/

open Classical in
/-- The **horizontal push** of `M` in the chart `ψ`: the point with coordinates `q` is moved
horizontally by the polynomial field with coefficients `b`, damped by the cube of the function
`f` of its shadow and by the function `μ` of its height; the points outside the image of the
chart are not moved. -/
def pushMap (ψ : EuclideanSpace ℝ (Fin 3) → M) (f : EuclideanSpace ℝ (Fin 2) → ℝ) (μ : ℝ → ℝ)
    (b : Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)) (x : M) : M :=
  if x ∈ Set.range ψ then
    ψ (fibreInv ψ x + (f (shadowL (fibreInv ψ x)) ^ 3 * μ (fibreInv ψ x 2)) •
      horizLift (pertField 43 23 b (fibreInv ψ x)))
  else x

omit [TopologicalSpace M] in
/-- The horizontal push does not move the points outside the image of the chart. -/
theorem pushMap_of_notMem (f : EuclideanSpace ℝ (Fin 2) → ℝ) (μ : ℝ → ℝ)
    (b : Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)) {x : M} (hx : x ∉ range ψ) :
    pushMap ψ f μ b x = x := by
  simp [pushMap, hx]

namespace IsFibreChart

/-- The horizontal push in the coordinates of the fibre chart. -/
theorem pushMap_apply (h : IsFibreChart o p e ψ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) (μ : ℝ → ℝ)
    (b : Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)) (q : EuclideanSpace ℝ (Fin 3)) :
    pushMap ψ f μ b (ψ q) =
      ψ (q + (f (shadowL q) ^ 3 * μ (q 2)) • horizLift (pertField 43 23 b q)) := by
  simp [pushMap, h.fibreInv_apply]

/-- The horizontal push with zero coefficients is the identity. -/
theorem pushMap_zero (h : IsFibreChart o p e ψ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) (μ : ℝ → ℝ)
    (x : M) : pushMap ψ f μ 0 x = x := by
  by_cases hx : x ∈ range ψ
  · obtain ⟨q, rfl⟩ := hx
    rw [h.pushMap_apply]
    simp [pertField_zero]
  · exact pushMap_of_notMem f μ 0 hx

/-- The horizontal push fixes the points which are not images of points of the cylinder, if `f`
vanishes outside the open unit disc. -/
theorem pushMap_of_notMem_image (h : IsFibreChart o p e ψ)
    (hf1 : ∀ x, f x ≠ 0 → x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (b : Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)) {x : M} (hx : x ∉ ψ '' pushCyl μ) :
    pushMap ψ f μ b x = x := by
  by_cases hr : x ∈ range ψ
  · obtain ⟨q, rfl⟩ := hr
    have h1 := pushDisp_of_notMem 43 23 hf1 b (μ := μ) (q := q) fun hq => hx ⟨q, hq, rfl⟩
    rw [pushDisp_apply] at h1
    rw [h.pushMap_apply, h1, add_zero]
  · exact pushMap_of_notMem f μ b hr

/-- **The horizontal pushes with small coefficients form a smooth family of diffeomorphisms.**
Let `f` be a smooth function on the plane which vanishes outside the unit disc and `μ` a smooth
function with compact support.  For all coefficient vectors `b` near zero there is a smooth
family of diffeomorphisms `φ v` of `M` such that `φ v` is the horizontal push with coefficients
`Real.smoothTransition v • b`; it starts at the identity and `φ 1` is the push with coefficients
`b`. -/
theorem eventually_exists_diffeomorph_pushMap [T2Space M] (hψ : IsFibreChart o p e ψ)
    (hf : ContDiff ℝ ∞ f)
    (hf1 : ∀ x, f x ≠ 0 → x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hμ : ContDiff ℝ ∞ μ) (hμc : HasCompactSupport μ) :
    ∀ᶠ b in 𝓝 (0 : Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)),
      ∃ φ : ℝ → M ≃ₘ⟮I, I⟯ M,
        ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => φ q.1 q.2) ∧
        ∀ v x, φ v x = pushMap ψ f μ (Real.smoothTransition v • b) x := by
  obtain ⟨ε, hε, hall⟩ := hψ.exists_pos_forall_diffeomorph_family
    (contDiff_pushDisp 43 23 hf hμ) (isCompact_pushCyl hμc)
    (fun a q hq => pushDisp_of_notMem 43 23 hf1 a hq) (pushDisp_zero 43 23 f μ)
  filter_upwards [Metric.ball_mem_nhds _ hε] with b hb
  obtain ⟨φ, h1, h2, h3⟩ := hall b (by simpa using hb)
  refine ⟨φ, h1, fun v x => ?_⟩
  by_cases hx : x ∈ range ψ
  · obtain ⟨q, rfl⟩ := hx
    rw [h2, hψ.pushMap_apply, pushDisp_apply]
  · rw [h3 v x fun hx' => hx (image_subset_range ψ _ hx'), pushMap_of_notMem _ _ _ hx]

/-- **Small coefficients push compact sets inside their open neighbourhoods.**  Let `f` be a
smooth function on the plane which vanishes outside the unit disc and `μ` a smooth function with
compact support.  For all coefficient vectors `b` near zero the horizontal pushes with
coefficients `w • b`, `0 ≤ w ≤ 1`, map the compact set `K` into its open neighbourhood `U`. -/
theorem eventually_image_pushMap_subset [T2Space M] (hψ : IsFibreChart o p e ψ)
    (hf : ContDiff ℝ ∞ f)
    (hf1 : ∀ x, f x ≠ 0 → x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hμ : ContDiff ℝ ∞ μ) (hμc : HasCompactSupport μ) {K U : Set M} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∀ᶠ b in 𝓝 (0 : Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)),
      ∀ w ∈ Set.Icc (0 : ℝ) 1, pushMap ψ f μ (w • b) '' K ⊆ U := by
  have hψc : Continuous ψ := hψ.contMDiff.continuous
  have hK' : IsCompact (pushCyl μ ∩ ψ ⁻¹' K) :=
    (isCompact_pushCyl hμc).inter_right (hK.isClosed.preimage hψc)
  have hK'V : pushCyl μ ∩ ψ ⁻¹' K ⊆ ψ ⁻¹' U := fun q hq => hKU hq.2
  obtain ⟨δ, hδ, hthick⟩ := hK'.exists_thickening_subset_open (hU.preimage hψc) hK'V
  obtain ⟨ε, hε, hsmall⟩ := exists_pos_forall_norm_lt (contDiff_pushDisp 43 23 hf hμ).continuous
    (isCompact_pushCyl hμc) (pushDisp_zero 43 23 f μ) hδ
  filter_upwards [Metric.ball_mem_nhds _ hε] with b hb
  rintro w ⟨hw0, hw1⟩ _ ⟨x, hx, rfl⟩
  have hwb : ‖w • b‖ < ε := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw0]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg b) hw1) (by simpa using hb)
  by_cases hq : x ∈ ψ '' pushCyl μ
  · obtain ⟨q, hq, rfl⟩ := hq
    rw [hψ.pushMap_apply]
    refine hthick ?_
    rw [Metric.mem_thickening_iff]
    refine ⟨q, ⟨hq, hx⟩, ?_⟩
    have h1 := hsmall (w • b) hwb q hq
    rw [pushDisp_apply] at h1
    rwa [dist_eq_norm, add_sub_cancel_left]
  · rw [hψ.pushMap_of_notMem_image hf1 (w • b) hq]
    exact hKU hx

end IsFibreChart

end Skein.Fibred
