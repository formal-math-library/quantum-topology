/-
The parts of order zero of the extended Hessians of pairs.
-/
import Canon.Lemmas.MonopoleFloer.Levels.FlowLimits
import Canon.Lemmas.MonopoleFloer.Push.Datum
import Canon.Lemmas.MonopoleFloer.Stable.NearDerivatives
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.Gap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.Labels

/-!
# The parts of order zero of extended Hessians

The extended Hessian of a pair is a fixed operator of first order and a bounded operator.  This part
of order zero depends continuously on the pair and on the derivative of the perturbation.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.IsPairTerm`: the part of order zero.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_norm_isPairTerm_sub_le`: parts of order zero at
  nearby pairs.
* `FurtherProofs.MonopoleKnot.SliceDatum.tendsto_of_isPairTerm`: **convergence** for small
  perturbations.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_forall_isPairTerm`: the parts of order zero along
  a path.
-/

open Filter Manifold MonopoleFloer Set UniformSpace
open FarTopology.InstantonClosed (FrameFields meanNorm meanNorm_le_mul)
open SeibergWitten (contMDiff_direction)
open scoped BoundedContinuousFunction ContDiff Manifold Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- Perturbations whose derivatives differ little in square mean. -/
private theorem exists_norm_perturbationOperator_sub_le {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {q q' : MonopoleFloer.Field Y → MonopoleFloer.Field Y} (hq : IsSmoothMap q)
      (hq' : IsSmoothMap q') {x x' : MonopoleFloer.Field Y} (hx : IsSmoothField x)
      (hx' : IsSmoothField x') {r : ℝ}, 0 ≤ r → (∀ v, IsSmoothField v →
        fieldNorm e 0 (fieldDerivative q ![v] x - fieldDerivative q' ![v] x') ≤
          r * fieldNorm e 0 v) → ∀ v : FrameFields he SpinorPair,
      ‖perturbationOperator hq hx v - perturbationOperator hq' hx' v‖ ≤ C * r * ‖v‖ := by
  obtain ⟨A, hA⟩ := exists_jetNorm_extendedSection_le he 0
  obtain ⟨B, hB⟩ := exists_fieldNorm_symm_le he 0
  refine ⟨|A| * |B|, by positivity, fun {q q'} hq hq' {x x'} hx hx' {r} hr h v => ?_⟩
  have hv := (isSmoothExtended_symm v.contMDiff).2
  set w := (extendedSection.symm v).2 with hw
  have hD := isSmoothField_fieldDerivative hq hx hv
  have hD' := isSmoothField_fieldDerivative hq' hx' hv
  have h7 : ⇑(perturbationOperator hq hx v - perturbationOperator hq' hx' v) =
      extendedSection (0, fieldDerivative q ![w] x - fieldDerivative q' ![w] x') := by
    have h8 : ((0 : Y → ℝ), fieldDerivative q ![w] x - fieldDerivative q' ![w] x') =
        (0, fieldDerivative q ![w] x) - (0, fieldDerivative q' ![w] x') :=
      Prod.ext (sub_zero _).symm rfl
    rw [h8, map_sub]
    rfl
  rw [FrameFields.norm_eq, FrameFields.norm_eq, h7]
  have h8 := hA (fieldDerivative q ![w] x - fieldDerivative q' ![w] x')
    ⟨hD.1.sub hD'.1, hD.2.sub hD'.2⟩
  have h9 : fieldNorm e 0 w ≤ |B| * meanNorm e v :=
    (hB _ v.contMDiff).trans (mul_le_mul_of_nonneg_right (le_abs_self B) ENNReal.toReal_nonneg)
  refine h8.trans (((mul_le_mul_of_nonneg_right (le_abs_self A) (Real.sqrt_nonneg _)).trans
    (mul_le_mul_of_nonneg_left ((h w hv).trans (mul_le_mul_of_nonneg_left h9 hr))
      (abs_nonneg A))).trans_eq ?_)
  ring

namespace SliceDatum

variable {D : SliceDatum}

variable (D) in
/-- The bounded operator `β` is the part of order zero of the extended Hessian at the pair `x` for
the perturbation `q`. -/
def IsPairTerm (q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice)
    (x : MonopoleFloer.Field D.Slice) (β : D.ZeroTerm) : Prop :=
  ∃ (hq : IsSmoothMap q) (hx : IsSmoothField x), ∀ v : FrameFields D.isLocalFrameOn SpinorPair,
    β (D.sectionEquiv v) = ((D.sectionEquiv (sliceOperator (contMDiff_direction D.isLocalFrameOn
      D.field D.contMDiff_field D.field_ne_zero) hq hx v) -
        D.isParallelSymbol_slicePairSymbol.operator (D.sectionEquiv v) : SmoothSection D.pairs) :
          Completion (SmoothSection D.pairs))

theorem isPairTerm_limitTerm {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x) :
    D.IsPairTerm D.perturbation x (D.limitTerm hx) :=
  ⟨D.isTame.smooth, hx, fun v => (D.limitTerm_coe hx _).trans (congrArg (fun w =>
    ((D.sectionEquiv (sliceOperator _ _ hx w) - D.isParallelSymbol_slicePairSymbol.operator
      (D.sectionEquiv v) : SmoothSection D.pairs) : Completion (SmoothSection D.pairs)))
        (D.sectionEquiv.symm_apply_apply v))⟩

variable (D) in
/-- **The parts of order zero depend continuously on the pairs and the perturbations.** -/
theorem exists_norm_isPairTerm_sub_le : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {q q' : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
      {x x' : MonopoleFloer.Field D.Slice} {β β' : D.ZeroTerm}, D.IsPairTerm q x β →
      D.IsPairTerm q' x' β' → ∀ {r : ℝ}, 0 ≤ r →
      (∀ p, ‖(x - x').1 p‖ ≤ r ∧ ‖(x - x').2 p‖ ≤ r) → (∀ v, IsSmoothField v →
        fieldNorm D.frame 0 (fieldDerivative q ![v] x - fieldDerivative q' ![v] x') ≤
          r * fieldNorm D.frame 0 v) → ‖β - β'‖ ≤ C * r := by
  have he := D.isLocalFrameOn
  have hn := contMDiff_direction he D.field D.contMDiff_field D.field_ne_zero
  obtain ⟨C, hC, h1⟩ := exists_norm_sliceTerm_sub_le (he := he) D.contMDiff_field D.field_ne_zero
  obtain ⟨K, hK, h2⟩ := exists_norm_perturbationOperator_sub_le he
  refine ⟨C + K, add_nonneg hC hK, fun {q q' x x' β β'} ⟨hq, hx, hβ⟩ ⟨hq', hx', hβ'⟩ {r} hr h3 h4 =>
    (β - β').opNorm_le_bound (by positivity) fun v => ?_⟩
  induction v using Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih v =>
    obtain ⟨v, rfl⟩ := D.sectionEquiv.surjective v
    rw [_root_.sub_apply, hβ, hβ', ← Completion.coe_sub, Completion.norm_coe, Completion.norm_coe,
      sub_sub_sub_cancel_right, ← map_sub, LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.norm_map, sliceOperator_eq_add hn hq hx, sliceOperator_eq_add hn hq' hx',
      LinearMap.add_apply, LinearMap.add_apply, add_sub_add_comm, add_mul, add_mul]
    refine norm_add_le_of_le ?_ (h2 hq hq' hx hx' hr h4 v)
    rw [FrameFields.norm_eq, FrameFields.norm_eq]
    refine meanNorm_le_mul he v.contMDiff.continuous (by positivity) fun p => ?_
    rw [FrameFields.coe_sub, coe_sliceOperator_zero hn hx, coe_sliceOperator_zero hn hx']
    refine le_of_eq_of_le ?_ ((sliceTerm D.field x he p - sliceTerm D.field x' he p).le_of_opNorm_le
      (h1 x' x p (h3 p).1 (h3 p).2) (v p))
    simp [FarTopology.InstantonClosed.systemApply]

/-- The part of order zero depends only on the derivative of the perturbation. -/
theorem IsPairTerm.eq {q q' : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
    {x : MonopoleFloer.Field D.Slice} {β β' : D.ZeroTerm} (h : D.IsPairTerm q x β)
    (h' : D.IsPairTerm q' x β')
    (hq : ∀ v, IsSmoothField v → fieldDerivative q ![v] x = fieldDerivative q' ![v] x) :
    β = β' := by
  obtain ⟨C, hC, h1⟩ := D.exists_norm_isPairTerm_sub_le
  refine sub_eq_zero.1 (norm_le_zero_iff.1 ((h1 h h' le_rfl (fun p => ?_) fun v hv => ?_).trans_eq
    (mul_zero C)))
  · rw [sub_self]
    exact ⟨norm_zero.le, norm_zero.le⟩
  · rw [hq v hv, sub_self, fieldNorm_zero_field D.isLocalFrameOn, zero_mul]

/-- Perturbations with the same derivative have the same part of order zero. -/
theorem IsPairTerm.congr {q q' : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
    {x : MonopoleFloer.Field D.Slice} {β : D.ZeroTerm} (h : D.IsPairTerm q x β)
    (hq' : IsSmoothMap q')
    (hq : ∀ v, IsSmoothField v → fieldDerivative q ![v] x = fieldDerivative q' ![v] x) :
    D.IsPairTerm q' x β := by
  obtain ⟨hs, hx, h1⟩ := h
  refine ⟨hq', hx, fun v => (h1 v).trans (congrArg (fun w =>
    ((D.sectionEquiv w - D.isParallelSymbol_slicePairSymbol.operator
      (D.sectionEquiv v) : SmoothSection D.pairs) : Completion (SmoothSection D.pairs))) ?_)⟩
  rw [sliceOperator_eq_add _ hs, sliceOperator_eq_add _ hq', LinearMap.add_apply,
    LinearMap.add_apply]
  have h2 : perturbationOperator hs hx v = perturbationOperator hq' hx v :=
    FrameFields.ext' (congrArg (fun w => extendedSection (0, w))
      (hq _ (isSmoothExtended_symm v.contMDiff).2))
  rw [h2]

/-- Tame perturbations have parts of order zero. -/
theorem exists_isPairTerm {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
    (hq : IsTame D.isLocalFrameOn D.field q) {x : MonopoleFloer.Field D.Slice}
    (hx : IsSmoothField x) : ∃ β, D.IsPairTerm q x β :=
  ⟨_, isPairTerm_limitTerm (D := D.perturb hq) hx⟩

section Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (Q : TameFamily D.isLocalFrameOn D.field E)

/-- **The parts of order zero for small perturbations** at pairs which converge. -/
theorem tendsto_of_isPairTerm {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {ε : ι → E}
    (hε : Tendsto ε l (𝓝 0)) {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
    (hq : IsTame D.isLocalFrameOn D.field q) {x : ι → MonopoleFloer.Field D.Slice}
    {w : MonopoleFloer.Field D.Slice}
    (hx : Tendsto (fun n => fieldNorm D.frame 2 (x n - w)) l (𝓝 0)) {β : ι → D.ZeroTerm}
    {γ : D.ZeroTerm} (hβ : ∀ n, D.IsPairTerm (q + Q.map (ε n)) (x n) (β n))
    (hγ : D.IsPairTerm q w γ) : Tendsto β l (𝓝 γ) := by
  refine tendsto_of_seq_tendsto fun s hs => ?_
  replace hε := hε.comp hs
  replace hx := hx.comp hs
  obtain ⟨C, hC, h1⟩ := D.exists_norm_isPairTerm_sub_le
  obtain ⟨K, hK, h2⟩ := exists_norm_le_fieldNorm D.isLocalFrameOn
  have hs (n : ℕ) : IsSmoothField (x (s n)) := (hβ (s n)).2.1
  have hw : IsSmoothField w := hγ.2.1
  refine Metric.tendsto_nhds.2 fun r hr => ?_
  have h3 := Q.eventually_fieldNorm_fieldDerivative_sub_le hs hw hx hε
    (η := r / (2 * (C + 1))) (by positivity) hq
  have h4 := hx.const_mul K
  rw [mul_zero] at h4
  filter_upwards [h3, h4.eventually_le_const (show 0 < r / (2 * (C + 1)) by positivity)]
    with n h5 h6
  rw [dist_eq_norm]
  refine (h1 (hβ (s n)) hγ (by positivity) (fun p => ?_) h5).trans_lt ?_
  · exact ⟨(h2 _ (isSmoothField_sub (hs n) hw) p).1.trans h6,
      (h2 _ (isSmoothField_sub (hs n) hw) p).2.trans h6⟩
  · rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith

/-- The parts of order zero for perturbations which converge. -/
theorem tendsto_of_isPairTerm_map {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {ε : ι → E}
    {δ : E} (hε : Tendsto ε l (𝓝 δ)) {x : ι → MonopoleFloer.Field D.Slice}
    {w : MonopoleFloer.Field D.Slice}
    (hx : Tendsto (fun n => fieldNorm D.frame 2 (x n - w)) l (𝓝 0)) {β : ι → D.ZeroTerm}
    {γ : D.ZeroTerm} (hβ : ∀ n, D.IsPairTerm (Q.map (ε n)) (x n) (β n))
    (hγ : D.IsPairTerm (Q.map δ) w γ) : Tendsto β l (𝓝 γ) := by
  refine tendsto_of_isPairTerm Q (ε := fun n => ε n - δ) (sub_self δ ▸ hε.sub_const δ) (Q.isTame δ)
    hx (fun n => ?_) hγ
  rw [map_sub, add_sub_cancel]
  exact hβ n

/-- **The parts of order zero along a path** of pairs with limits are a bounded path. -/
theorem exists_forall_isPairTerm {ε : ℝ → E} (hε : Continuous ε) {ε₀ ε₁ : E}
    (h₀ : Tendsto ε atBot (𝓝 ε₀)) (h₁ : Tendsto ε atTop (𝓝 ε₁))
    {z : ℝ → MonopoleFloer.Field D.Slice} (hz : IsSmoothFamily z)
    {x y : MonopoleFloer.Field D.Slice} (hx : TendsToField D.frame atBot z x)
    (hy : TendsToField D.frame atTop z y) :
    ∃ b : ℝ →ᵇ D.ZeroTerm, ∀ t, D.IsPairTerm (Q.map (ε t)) (z t) (b t) := by
  have he := D.isLocalFrameOn
  have hs := isSmoothField_slice hz
  have hx0 := hx.isSmoothField he hs
  have hy0 := hy.isSmoothField he hs
  choose b hb using fun t => exists_isPairTerm (Q.isTame (ε t)) (hs t)
  obtain ⟨β₀, hβ₀⟩ := exists_isPairTerm (Q.isTame ε₀) hx0
  obtain ⟨β₁, hβ₁⟩ := exists_isPairTerm (Q.isTame ε₁) hy0
  have h2 := tendsto_of_isPairTerm_map Q h₀ ((tendsToField_iff he hs hx0).1 hx 2) hb hβ₀
  have h3 := tendsto_of_isPairTerm_map Q h₁ ((tendsToField_iff he hs hy0).1 hy 2) hb hβ₁
  have hc : Continuous b := continuous_iff_continuousAt.2 fun τ => by
    have h := (continuous_fieldNorm_family he (z := fun t => z t - z τ) ⟨hz.1.sub
      ((hs τ).1.comp contMDiff_snd), hz.2.sub ((hs τ).2.comp contMDiff_snd)⟩ 2).tendsto τ
    rw [sub_self, fieldNorm_zero_field he] at h
    exact tendsto_of_isPairTerm_map Q (hε.tendsto τ) h hb (hb τ)
  obtain ⟨R, hR⟩ := eventually_atBot.1 (h2.norm.eventually_le_const (lt_add_one ‖β₀‖))
  obtain ⟨S, hS⟩ := eventually_atTop.1 (h3.norm.eventually_le_const (lt_add_one ‖β₁‖))
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc R S) hc.continuousOn
  refine ⟨.ofNormedAddCommGroup b hc (max K (max (‖β₀‖ + 1) (‖β₁‖ + 1))) fun t => ?_, hb⟩
  rcases le_total t R with h | h
  · exact (hR t h).trans ((le_max_left _ _).trans (le_max_right _ _))
  rcases le_total S t with h' | h'
  · exact (hS t h').trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact (hK t ⟨h, h'⟩).trans (le_max_left _ _)

end Family

end SliceDatum

end FurtherProofs.MonopoleKnot
