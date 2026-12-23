/-
The standard polar coordinates of pairs of points are regular.
-/
import Canon.Lemmas.Manifold.PairSpace.Criterion
import Canon.Lemmas.Manifold.PairSpace.Exchange
import Canon.Lemmas.Manifold.PairSpace.PolarMaps
import Canon.Lemmas.Manifold3.KKT.Anomaly.Extension.Lift

/-!
# The polar coordinates of pairs of points are regular

The polar coordinates in which a propagator is read are smooth, their domains are open in the set
where the depths are not negative, the faces are where the points are not distinct and finite, and
on the faces the direction is smooth and not zero.

## Main results

* `Manifold.PairPolar.IsStandard.isPolarMap`: these properties.
* `Manifold.PairPolar.forall_hasBoundaryValue_iff`: boundary values in these coordinates and forms
  on a manifold with corners.
* `Manifold.IsPropagator.hasBoundaryValue`: a propagator has its boundary values in all of these
  coordinates.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The model of pairs of points of three-manifolds. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M]

/-- A polar map with the points exchanged. -/
theorem IsPolarMap.swap {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ}
    {D : Set (M × M)} {Q : P → M × M} {dom : Set P} {depth : Fin k → P →L[ℝ] ℝ} {G : P → E₃}
    (h : IsPolarMap D Q dom depth G) (hD : ∀ p : M × M, p.swap ∈ D ↔ p ∈ D) :
    IsPolarMap D (fun q => (Q q).swap) dom depth fun q => -G q where
  exists_isOpen := h.exists_isOpen
  exists_depth := h.exists_depth
  contMDiffAt q hq := (contMDiffAt_snd.comp q (h.contMDiffAt q hq)).prodMk
    (contMDiffAt_fst.comp q (h.contMDiffAt q hq))
  mem_iff q hq := (hD _).trans (h.mem_iff q hq)
  contDiffAt q hq hi := (h.contDiffAt q hq hi).neg
  ne_zero q hq hi := neg_ne_zero.2 (h.ne_zero q hq hi)

namespace PairPolar

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Orientation (𝓡 3) M} {e : E₃ → M} {r : ℝ}
  {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- The coordinates near the diagonal. -/
theorem isPolarMap_diagonal (h : IsStandardAtInfinity o e r τ) (x₀ : M) :
    IsPolarMap (finitePairs e) (diagonal e τ x₀).pair (diagonal e τ x₀).domain
      (diagonal e τ x₀).depth (diagonal e τ x₀).direction := by
  set φ := extChartAt (𝓡 3) x₀ with hφ
  have hψ : ∀ z ∈ φ.target, ContMDiffAt 𝓘(ℝ, E₃) (𝓡 3) ∞ φ.symm z := fun z hz =>
    (contMDiffOn_extChartAt_symm x₀).contMDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hz)
  have hp : ContDiff ℝ ∞ fun q : E₃ × ℝ × E₃ => q.1 + q.2.1 • q.2.2 :=
    contDiff_fst.add (contDiff_snd.fst.smul contDiff_snd.snd)
  have hT : IsOpen {z | z ∈ φ.target ∧ φ.symm z ≠ e 0} :=
    (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage
      (isOpen_extChartAt_target x₀) isOpen_compl_singleton
  refine ⟨⟨{q | ((q.1 ∈ φ.target ∧ φ.symm q.1 ≠ e 0) ∧
    q.1 + q.2.1 • q.2.2 ∈ φ.target ∧ φ.symm (q.1 + q.2.1 • q.2.2) ≠ e 0) ∧ q.2.2 ≠ 0},
    ((hT.preimage continuous_fst).inter (hT.preimage hp.continuous)).inter
      (isOpen_compl_singleton.preimage continuous_snd.snd), ?_⟩,
    fun x => ⟨(0, x (0 : Fin 1), 0), ?_⟩, ?_, ?_, ?_, ?_⟩
  · ext q
    exact ⟨fun ⟨⟨a1, a2, a3, a4⟩, b1, b2⟩ => ⟨⟨⟨⟨a1, b1⟩, a2, b2⟩, a4⟩, fun _ => a3⟩,
      fun ⟨⟨⟨⟨a1, b1⟩, a2, b2⟩, a4⟩, a3⟩ => ⟨⟨a1, a2, a3 (0 : Fin 1), a4⟩, b1, b2⟩⟩
  · intro i
    rw [Fin.fin_one_eq_zero i]
    rfl
  · rintro q ⟨⟨a1, a2, -, -⟩, -, -⟩
    exact ((hψ _ a1).comp q contDiffAt_fst.contMDiffAt).prodMk
      ((hψ _ a2).comp q hp.contMDiff.contMDiffAt)
  · rintro q ⟨⟨a1, a2, a3, a4⟩, b1, b2⟩
    refine ⟨fun hq _ => a3.lt_of_ne' fun h0 => hq.1 (congrArg φ.symm ?_), fun hq =>
      ⟨fun he => smul_ne_zero (hq (0 : Fin 1)).ne' a4 (left_eq_add.1 (φ.symm.injOn a1 a2 he)),
        b1, b2⟩⟩
    show q.1 = q.1 + q.2.1 • q.2.2
    rw [h0, zero_smul, add_zero]
  · rintro q ⟨⟨a1, -, -, -⟩, b1, -⟩ -
    exact ContDiffAt.comp (g := framedDirection x₀ τ) (f := fun y : E₃ × ℝ × E₃ => (y.1, y.2.2)) q
      (contDiffAt_framedDirection isOpen_compl_singleton h.2.2.2.1 x₀ (w := (q.1, q.2.2)) a1 b1)
      (contDiffAt_fst.prodMk contDiffAt_snd.snd)
  · rintro q ⟨⟨a1, -, -, a4⟩, -, -⟩ - h0
    exact a4 (Manifold3.KKT.eq_zero_of_framedDirection_eq_zero a1 h0)

/-- The coordinates where the first point is near infinity. -/
theorem isPolarMap_first (h : IsStandardAtInfinity o e r τ) (x₀ : M) :
    IsPolarMap (finitePairs e) (first e r x₀).pair (first e r x₀).domain
      (first e r x₀).depth (first e r x₀).direction := by
  set φ := extChartAt (𝓡 3) x₀ with hφ
  have hm : ContDiff ℝ ∞ fun q : ℝ × E₃ × E₃ => q.1 • q.2.1 := contDiff_fst.smul contDiff_snd.fst
  have hes : ∀ q : ℝ × E₃ × E₃, ‖q.1 • q.2.1‖ < r → q.2.2 ∈ φ.target →
      ContMDiffAt 𝓘(ℝ, ℝ × E₃ × E₃) I₂ ∞ (first e r x₀).pair q := fun q h3 h4 =>
    ((h.1.contMDiffAt (h.mem_ball h3)).comp q hm.contMDiff.contMDiffAt).prodMk
      (((contMDiffOn_extChartAt_symm x₀).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds h4)).comp q contDiff_snd.snd.contMDiff.contMDiffAt)
  refine ⟨⟨{q | ((q.2.1 ≠ 0 ∧ ‖q.1 • q.2.1‖ < r) ∧ q.2.2 ∈ φ.target) ∧
    φ.symm q.2.2 ≠ e 0 ∧ φ.symm q.2.2 ≠ e (q.1 • q.2.1)}, ?_, ?_⟩,
    fun x => ⟨(x (0 : Fin 1), 0, 0), ?_⟩, ?_, ?_, ?_, ?_⟩
  · refine isOpen_iff_eventually.2 fun q ⟨⟨⟨h2, h3⟩, h4⟩, h5, h6⟩ => ?_
    have hQc : ContinuousAt (first e r x₀).pair q := (hes q h3 h4).continuousAt
    exact (((continuous_snd.fst.continuousAt.eventually_ne h2).and
      (hm.continuous.norm.continuousAt.eventually (gt_mem_nhds h3))).and
      ((continuous_snd.snd).continuousAt.eventually
        ((isOpen_extChartAt_target x₀).eventually_mem h4))).and
      ((hQc.snd.eventually_ne h5).and ((hQc.snd.prodMk hQc.fst).eventually
        ((isOpen_ne_fun continuous_fst continuous_snd).eventually_mem (x := (φ.symm q.2.2,
          e (q.1 • q.2.1))) h6)))
  · ext q
    exact ⟨fun ⟨a1, a2, a3, a4, a5, a6⟩ => ⟨⟨⟨⟨a2, a3⟩, a4⟩, a5, a6⟩, fun _ => a1⟩,
      fun ⟨⟨⟨⟨a2, a3⟩, a4⟩, a5, a6⟩, a1⟩ => ⟨a1 (0 : Fin 1), a2, a3, a4, a5, a6⟩⟩
  · intro i
    rw [Fin.fin_one_eq_zero i]
    rfl
  · rintro q ⟨-, -, a3, a4, -, -⟩
    exact hes q a3 a4
  · rintro q ⟨a1, a2, a3, -, a5, a6⟩
    refine ⟨fun hq _ => a1.lt_of_ne' fun h0 => hq.2.1 (congrArg e ?_), fun hq =>
      ⟨Ne.symm a6, fun he => ?_, a5⟩⟩
    · rw [h0, zero_smul]
    · exact smul_ne_zero (hq (0 : Fin 1)).ne' a2
        (h.1.2.1 (h.mem_ball a3) (Metric.mem_ball_self one_pos) he)
  · exact fun q _ _ => contDiffAt_snd.fst.neg
  · exact fun q hq _ => neg_ne_zero.2 hq.2.1

/-- Parameters with given depths. -/
private theorem exists_twoDepths (x : Fin 2 → ℝ) : ∃ w, ∀ i, twoDepths (E₃ × E₃) i w = x i :=
  ⟨(x 0, x 1, 0, 0), fun i => by fin_cases i <;> rfl⟩

private theorem forall_twoDepths_nonneg_iff {q : ℝ × ℝ × E₃ × E₃} :
    (∀ i, 0 ≤ twoDepths (E₃ × E₃) i q) ↔ 0 ≤ q.1 ∧ 0 ≤ q.2.1 := by
  rw [Fin.forall_fin_two]
  rfl

private theorem forall_twoDepths_pos_iff {q : ℝ × ℝ × E₃ × E₃} :
    (∀ i, 0 < twoDepths (E₃ × E₃) i q) ↔ 0 < q.1 ∧ 0 < q.2.1 := by
  rw [Fin.forall_fin_two]
  rfl

omit [T2Space M] in
/-- The coordinates where both points are near infinity. -/
theorem isPolarMap_both (h : IsStandardAtInfinity o e r τ) :
    IsPolarMap (finitePairs e) (both e r : PairPolar M _).pair (both e r : PairPolar M _).domain
      (both e r : PairPolar M _).depth (both e r : PairPolar M _).direction := by
  have h0 : (0 : E₃) ∈ Metric.ball (0 : E₃) 1 := Metric.mem_ball_self one_pos
  have hm₁ : ContDiff ℝ ∞ fun q : ℝ × ℝ × E₃ × E₃ => q.1 • q.2.2.1 :=
    contDiff_fst.smul contDiff_snd.snd.fst
  have hm : ContDiff ℝ ∞ fun q : ℝ × ℝ × E₃ × E₃ => q.2.2.1 + q.2.1 • q.2.2.2 :=
    contDiff_snd.snd.fst.add (contDiff_snd.fst.smul contDiff_snd.snd.snd)
  have hm₂ := contDiff_fst.smul hm
  refine ⟨⟨{q | q.2.2.1 ≠ 0 ∧ q.2.2.2 ≠ 0 ∧ q.2.2.1 + q.2.1 • q.2.2.2 ≠ 0 ∧
    ‖q.1 • q.2.2.1‖ < r ∧ ‖q.1 • (q.2.2.1 + q.2.1 • q.2.2.2)‖ < r}, ?_, ?_⟩, exists_twoDepths,
    ?_, ?_, ?_, ?_⟩
  · exact (isOpen_ne_fun continuous_snd.snd.fst continuous_const).inter
      ((isOpen_ne_fun continuous_snd.snd.snd continuous_const).inter
        ((isOpen_ne_fun hm.continuous continuous_const).inter
          ((isOpen_lt hm₁.continuous.norm continuous_const).inter
            (isOpen_lt hm₂.continuous.norm continuous_const))))
  · ext q
    exact ⟨fun ⟨a1, a2, a⟩ => ⟨a, forall_twoDepths_nonneg_iff.2 ⟨a1, a2⟩⟩, fun ⟨a, b⟩ =>
      ⟨(forall_twoDepths_nonneg_iff.1 b).1, (forall_twoDepths_nonneg_iff.1 b).2, a⟩⟩
  · rintro q ⟨-, -, -, -, -, a6, a7⟩
    exact ((h.1.contMDiffAt (h.mem_ball a6)).comp q hm₁.contMDiff.contMDiffAt).prodMk
      ((h.1.contMDiffAt (h.mem_ball a7)).comp q hm₂.contMDiff.contMDiffAt)
  · rintro q ⟨a1, a2, a3, a4, a5, a6, a7⟩
    refine Iff.trans ?_ forall_twoDepths_pos_iff.symm
    have e1 : (both e r : PairPolar M _).pair q ∈ finitePairs e ↔
        q.1 • q.2.2.1 ≠ q.1 • (q.2.2.1 + q.2.1 • q.2.2.2) ∧ q.1 • q.2.2.1 ≠ 0 ∧
          q.1 • (q.2.2.1 + q.2.1 • q.2.2.2) ≠ 0 :=
      and_congr (h.1.2.1.eq_iff (h.mem_ball a6) (h.mem_ball a7)).not
        (and_congr (h.1.2.1.eq_iff (h.mem_ball a6) h0).not
          (h.1.2.1.eq_iff (h.mem_ball a7) h0).not)
    rw [e1]
    constructor
    · rintro ⟨b1, b2, -⟩
      refine ⟨a1.lt_of_ne' (left_ne_zero_of_smul b2), a2.lt_of_ne' fun h' => b1 ?_⟩
      rw [h', zero_smul, add_zero]
    · rintro ⟨b1, b2⟩
      refine ⟨fun he => ?_, smul_ne_zero b1.ne' a3, smul_ne_zero b1.ne' a5⟩
      exact smul_ne_zero b2.ne' a4 (left_eq_add.1 (smul_right_injective E₃ b1.ne' he))
  · rintro q - -
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × E₃ × E₃ => infinityDirection q.2.1 q.2.2.1 q.2.2.2 := by
      unfold infinityDirection
      exact ((((contDiff_norm_sq ℝ).comp contDiff_snd.snd.fst).smul contDiff_snd.snd.snd).sub
        (((contDiff_const.mul (contDiff_snd.snd.fst.inner ℝ contDiff_snd.snd.snd)).add
          (contDiff_snd.fst.mul ((contDiff_norm_sq ℝ).comp contDiff_snd.snd.snd))).smul
            contDiff_snd.snd.fst))
    exact h1.contDiffAt
  · exact fun q hq _ => infinityDirection_ne_zero hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2.1

omit [T2Space M] in
/-- The coordinates where the first point tends to infinity faster. -/
theorem isPolarMap_faster (h : IsStandardAtInfinity o e r τ) :
    IsPolarMap (finitePairs e) (faster e r : PairPolar M _).pair
      (faster e r : PairPolar M _).domain (faster e r : PairPolar M _).depth
      (faster e r : PairPolar M _).direction := by
  have h0 : (0 : E₃) ∈ Metric.ball (0 : E₃) 1 := Metric.mem_ball_self one_pos
  have hm₁ : ContDiff ℝ ∞ fun q : ℝ × ℝ × E₃ × E₃ => (q.1 * q.2.1) • q.2.2.1 :=
    (contDiff_fst.mul contDiff_snd.fst).smul contDiff_snd.snd.fst
  have hm₂ : ContDiff ℝ ∞ fun q : ℝ × ℝ × E₃ × E₃ => q.1 • q.2.2.2 :=
    contDiff_fst.smul contDiff_snd.snd.snd
  refine ⟨⟨{q | q.2.2.1 ≠ 0 ∧ q.2.2.2 ≠ 0 ∧ q.2.1 • q.2.2.1 ≠ q.2.2.2 ∧
    ‖(q.1 * q.2.1) • q.2.2.1‖ < r ∧ ‖q.1 • q.2.2.2‖ < r}, ?_, ?_⟩, exists_twoDepths,
    ?_, ?_, ?_, ?_⟩
  · exact (isOpen_ne_fun continuous_snd.snd.fst continuous_const).inter
      ((isOpen_ne_fun continuous_snd.snd.snd continuous_const).inter
        ((isOpen_ne_fun (continuous_snd.fst.smul continuous_snd.snd.fst)
          continuous_snd.snd.snd).inter
          ((isOpen_lt hm₁.continuous.norm continuous_const).inter
            (isOpen_lt hm₂.continuous.norm continuous_const))))
  · ext q
    exact ⟨fun ⟨a1, a2, a⟩ => ⟨a, forall_twoDepths_nonneg_iff.2 ⟨a1, a2⟩⟩, fun ⟨a, b⟩ =>
      ⟨(forall_twoDepths_nonneg_iff.1 b).1, (forall_twoDepths_nonneg_iff.1 b).2, a⟩⟩
  · rintro q ⟨-, -, -, -, -, a6, a7⟩
    exact ((h.1.contMDiffAt (h.mem_ball a6)).comp q hm₁.contMDiff.contMDiffAt).prodMk
      ((h.1.contMDiffAt (h.mem_ball a7)).comp q hm₂.contMDiff.contMDiffAt)
  · rintro q ⟨a1, a2, a3, a4, a5, a6, a7⟩
    refine Iff.trans ?_ forall_twoDepths_pos_iff.symm
    have e1 : (faster e r : PairPolar M _).pair q ∈ finitePairs e ↔
        (q.1 * q.2.1) • q.2.2.1 ≠ q.1 • q.2.2.2 ∧ (q.1 * q.2.1) • q.2.2.1 ≠ 0 ∧
          q.1 • q.2.2.2 ≠ 0 :=
      and_congr (h.1.2.1.eq_iff (h.mem_ball a6) (h.mem_ball a7)).not
        (and_congr (h.1.2.1.eq_iff (h.mem_ball a6) h0).not
          (h.1.2.1.eq_iff (h.mem_ball a7) h0).not)
    rw [e1]
    constructor
    · rintro ⟨-, b2, -⟩
      have := left_ne_zero_of_smul b2
      exact ⟨a1.lt_of_ne' (left_ne_zero_of_mul this), a2.lt_of_ne' (right_ne_zero_of_mul this)⟩
    · rintro ⟨b1, b2⟩
      refine ⟨fun he => a5 ?_, smul_ne_zero (mul_pos b1 b2).ne' a3, smul_ne_zero b1.ne' a4⟩
      rw [mul_smul] at he
      exact smul_right_injective E₃ b1.ne' he
  · rintro q - -
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × E₃ × E₃ =>
        fasterInfinityDirection q.2.1 q.2.2.1 q.2.2.2 := by
      unfold fasterInfinityDirection
      exact (((contDiff_snd.fst.mul ((contDiff_norm_sq ℝ).comp contDiff_snd.snd.fst)).smul
        contDiff_snd.snd.snd).sub (((contDiff_norm_sq ℝ).comp contDiff_snd.snd.snd).smul
          contDiff_snd.snd.fst))
    exact h1.contDiffAt
  · exact fun q hq _ => fasterInfinityDirection_ne_zero hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2.1

/-- **The standard polar coordinates of pairs of points are regular.** -/
theorem IsStandard.isPolarMap (h : IsStandardAtInfinity o e r τ) {P : Type} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {p : PairPolar M P} (hp : p.IsStandard e r τ) :
    IsPolarMap (finitePairs e) p.pair p.domain p.depth p.direction := by
  have hswap : ∀ z : M × M, z.swap ∈ finitePairs e ↔ z ∈ finitePairs e := fun z =>
    ⟨fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
  cases hp with
  | diagonal x₀ => exact isPolarMap_diagonal h x₀
  | first x₀ => exact isPolarMap_first h x₀
  | second x₀ => exact (isPolarMap_first h x₀).swap hswap
  | both => exact isPolarMap_both h
  | faster => exact isPolarMap_faster h
  | slower => exact (isPolarMap_faster h).swap hswap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {C : Type*} [TopologicalSpace C] [ChartedSpace H C]
  [IsManifold J ∞ C] [T2Space C] {β : C → M × M} {γ : C → E₃}
  {η : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ}

/-- **Boundary values and forms on a manifold with corners.**  Let `C` be a manifold with corners
over the pairs of points of `M`, to which the standard polar coordinates lift and on which they have
local sections.  A form smooth at the pairs of distinct finite points has the boundary values of all
standard polar coordinates if and only if it extends to a smooth form on `C` which restricts on the
rest of `C` to the pull-back by `γ` of the invariant form of the sphere. -/
theorem forall_hasBoundaryValue_iff (h : IsStandardAtInfinity o e r τ) (hβ : ContMDiff J I₂ ∞ β)
    (hdense : Dense (β ⁻¹' finitePairs e)) (hinj : InjOn β (β ⁻¹' finitePairs e))
    (hη : IsSmoothFormOn I₂ (finitePairs e) η)
    (hL : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : PairPolar M P},
      p.IsStandard e r τ → LiftsTo J β γ p.pair p.domain p.depth p.direction)
    (hS : ∀ c, β c ∉ finitePairs e → ∃ (P : Type) (_ : NormedAddCommGroup P) (_ : NormedSpace ℝ P)
      (p : PairPolar M P), p.IsStandard e r τ ∧ HasSectionAt J β c p.pair p.domain) :
    (∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : PairPolar M P},
      p.IsStandard e r τ → HasBoundaryValue η p.pair p.domain p.depth p.direction) ↔
    ∃ θ : (c : C) → TangentSpace J c [⋀^Fin 2]→L[ℝ] ℝ, IsSmoothForm J θ ∧
      (∀ c, β c ∈ finitePairs e → θ c = pullback J I₂ β η c) ∧
        RestrictsToDirection J (β ⁻¹' finitePairs e)ᶜ γ θ := by
  refine ⟨fun hb => exists_isSmoothForm_of_forall_local hβ (isOpen_finitePairs e) hdense
    hη fun c hc => ?_, fun ⟨θ, hθ, he, hr⟩ {P} _ _ p hp =>
      hasBoundaryValue_of_isSmoothForm hβ hη (hp.isPolarMap h) (hL hp) hθ he hr⟩
  obtain ⟨P, _, _, p, hp, hpc⟩ := hS c hc
  exact exists_isSmoothFormOn_of_hasBoundaryValue hdense hinj (hp.isPolarMap h) (hL hp) hc hpc
    (hb hp)

end PairPolar

/-- **A propagator has its boundary values in all standard polar coordinates.** -/
theorem IsPropagator.hasBoundaryValue [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Orientation (𝓡 3) M}
    {e : E₃ → M} {r : ℝ} {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    {η : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ} (h : IsPropagator o e r τ η)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : PairPolar M P}
    (hp : p.IsStandard e r τ) : HasBoundaryValue η p.pair p.domain p.depth p.direction := by
  obtain ⟨h1, -, -, h4, h5, h6, h7⟩ := h
  have hQ : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : PairPolar M P},
      IsPolarMap (finitePairs e) p.pair p.domain p.depth p.direction → ∀ q ∈ p.domain,
        (∀ i, 0 < p.depth i q) →
          p.pair q ∈ finitePairs e ∧ MDifferentiableAt 𝓘(ℝ, P) I₂ p.pair q := fun hp q hq hd =>
    ⟨(hp.mem_iff q hq).2 hd, (hp.contMDiffAt q hq).mdifferentiableAt (by simp)⟩
  cases hp with
  | diagonal x₀ => exact (h5 x₀).1
  | first x₀ => exact (h5 x₀).2
  | second x₀ => exact (h5 x₀).2.swap h4 (hQ (PairPolar.isPolarMap_first h1 x₀))
  | both => exact h6
  | faster => exact h7
  | slower => exact h7.swap h4 (hQ (PairPolar.isPolarMap_faster h1))

end Manifold

end
