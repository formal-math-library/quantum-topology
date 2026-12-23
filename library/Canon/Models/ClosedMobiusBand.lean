import Canon.Models.MobiusBandSeam
import Mathlib.Geometry.Manifold.Instances.Real

open Set Topology Manifold Module Filter
open scoped ContDiff

noncomputable section

namespace Canon.Models.ClosedMobiusBand

open Canon.Models.MobiusBand

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "H2" => EuclideanHalfSpace 2
local notation "𝓗" => modelWithCornersEuclideanHalfSpace 2

/-- The closed band inside the open band: the image of `ℝ × [-1, 1]`. Ours. Witness: uncited. -/
def K : Set Band := mk '' (univ ×ˢ Icc (-1) 1)

/-- The closed Möbius band `ℝ × [-1, 1] / (t, y) ∼ (t + n, (-1)^n y)`. Ours. Witness: uncited. -/
def ClosedBand : Type := K

/-- The topology of the closed band: the subspace topology of the open band. Ours.
Witness: uncited. -/
instance : TopologicalSpace ClosedBand := inferInstanceAs (TopologicalSpace K)

/-- The point of the open band under a point of the closed band. Ours. Witness: uncited. -/
def val (x : ClosedBand) : Band := Subtype.val (p := (· ∈ K)) x

/-- Two points of the closed band with the same point of the open band are equal. Ours.
Witness: uncited. -/
theorem ext {x x' : ClosedBand} (h : val x = val x') : x = x' := Subtype.ext h

/-- The inclusion into the open band is continuous. Ours. Witness: uncited. -/
theorem continuous_val : Continuous val := continuous_subtype_val

/-- A deck map keeps `|y|`. Ours. Witness: uncited. -/
theorem abs_deck_snd (n : ℤ) (p : ℝ × ℝ) : |(deck n p).2| = |p.2| := by
  simp [deck, abs_mul]

/-- `mk p` lies in the closed band iff `|p.2| ≤ 1`. Ours. Witness: uncited. -/
theorem mk_mem_K_iff (p : ℝ × ℝ) : mk p ∈ K ↔ |p.2| ≤ 1 := by
  constructor
  · rintro ⟨q, ⟨-, hq⟩, h⟩
    obtain ⟨n, rfl⟩ := mk_eq_mk.1 h
    rw [abs_deck_snd]; exact abs_le.2 hq
  · intro h; exact ⟨p, ⟨trivial, abs_le.1 h⟩, rfl⟩

/-- The clamp of `y` to `[-1, 1]`. Ours. Witness: uncited. -/
def clamp (y : ℝ) : ℝ := max (-1) (min 1 y)

/-- The clamp lies in `[-1, 1]`. Ours. Witness: uncited. -/
theorem abs_clamp_le (y : ℝ) : |clamp y| ≤ 1 :=
  abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- The clamp fixes `[-1, 1]`. Ours. Witness: uncited. -/
theorem clamp_of_abs_le {y : ℝ} (h : |y| ≤ 1) : clamp y = y := by
  have := abs_le.1 h
  rw [clamp, min_eq_right this.2, max_eq_right this.1]

/-- The map `ℝ × ℝ → ClosedBand`, `(t, y) ↦ [t, clamp y]`. Ours. Witness: uncited. -/
def cmk (p : ℝ × ℝ) : ClosedBand :=
  ⟨mk (p.1, clamp p.2), (mk_mem_K_iff _).2 (abs_clamp_le _)⟩

/-- `cmk p` is `mk p` when `|p.2| ≤ 1`. Ours. Witness: uncited. -/
theorem val_cmk {p : ℝ × ℝ} (h : |p.2| ≤ 1) : val (cmk p) = mk p := by
  show mk (p.1, clamp p.2) = mk p
  rw [clamp_of_abs_le h]

/-- `cmk` is continuous. Ours. Witness: uncited. -/
theorem continuous_cmk : Continuous cmk :=
  (continuous_mk.comp (continuous_fst.prodMk
    (continuous_const.max (continuous_const.min continuous_snd)))).subtype_mk _

/-- The sign `σ` of a chart: `1` for `true` (lower edge), `-1` for `false` (upper edge). Ours.
Witness: uncited. -/
def sg (b : Bool) : ℝ := if b then 1 else -1

/-- `σ² = 1`. Ours. Witness: uncited. -/
theorem sg_mul_self (b : Bool) : sg b * sg b = 1 := by cases b <;> norm_num [sg]

/-- `|σ y| = |y|`. Ours. Witness: uncited. -/
theorem abs_sg_mul (b : Bool) (y : ℝ) : |sg b * y| = |y| := by cases b <;> simp [sg]

/-- The chart coordinates: `(t, y) ↦ (1 + σ y, t)`. Ours. Witness: uncited. -/
def psi (b : Bool) (p : ℝ × ℝ) : E2 := WithLp.toLp 2 ![1 + sg b * p.2, p.1]

/-- Their inverse: `z ↦ (z 1, σ (z 0 - 1))`. Ours. Witness: uncited. -/
def psiInv (b : Bool) (z : E2) : ℝ × ℝ := (z 1, sg b * (z 0 - 1))

/-- The first coordinate of `psi b p`. Ours. Witness: uncited. -/
@[simp] theorem psi_zero (b : Bool) (p : ℝ × ℝ) : psi b p 0 = 1 + sg b * p.2 := rfl

/-- The second coordinate of `psi b p`. Ours. Witness: uncited. -/
@[simp] theorem psi_one (b : Bool) (p : ℝ × ℝ) : psi b p 1 = p.1 := rfl

/-- `psiInv b ∘ psi b = id`. Ours. Witness: uncited. -/
theorem psiInv_psi (b : Bool) (p : ℝ × ℝ) : psiInv b (psi b p) = p := by
  refine Prod.ext rfl ?_
  show sg b * (1 + sg b * p.2 - 1) = p.2
  rw [add_sub_cancel_left, ← mul_assoc, sg_mul_self, one_mul]

/-- `psi b ∘ psiInv b = id`. Ours. Witness: uncited. -/
theorem psi_psiInv (b : Bool) (z : E2) : psi b (psiInv b z) = z := by
  refine (WithLp.ext_iff _).2 (funext fun i => ?_)
  fin_cases i
  · show 1 + sg b * (sg b * (z 0 - 1)) = z 0
    rw [← mul_assoc, sg_mul_self]; ring
  · rfl

/-- `psi b` is smooth. Ours. Witness: uncited. -/
theorem contDiff_psi (b : Bool) : ContDiff ℝ ∞ (psi b) := by
  have : psi b = fun p => (1 + sg b * p.2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      p.1 • EuclideanSpace.single 1 1 := by
    funext p; refine (WithLp.ext_iff _).2 (funext fun i => ?_); fin_cases i <;> simp [psi]
  rw [this]; fun_prop

/-- `psiInv b` is smooth. Ours. Witness: uncited. -/
theorem contDiff_psiInv (b : Bool) : ContDiff ℝ ∞ (psiInv b) := by
  show ContDiff ℝ ∞ fun z : E2 =>
    (EuclideanSpace.proj (1 : Fin 2) z, sg b * (EuclideanSpace.proj (0 : Fin 2) z - 1))
  exact (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).contDiff.prodMk
    (contDiff_const.mul
      ((EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).contDiff.sub contDiff_const))

/-- On the half-plane's range the model's inverse is the identity. Ours. Witness: uncited. -/
theorem val_symm {z : E2} (hz : 0 ≤ z 0) : ((𝓗).symm z).val = z :=
  (𝓗).right_inv (by rw [range_modelWithCornersEuclideanHalfSpace]; exact hz)

/-- The first coordinate of `psi b p` is non-negative when `|p.2| ≤ 1`. Ours.
Witness: uncited. -/
theorem psi_zero_nonneg (b : Bool) {p : ℝ × ℝ} (h : |p.2| ≤ 1) : 0 ≤ psi b p 0 := by
  have := (abs_le.1 ((abs_sg_mul b p.2).le.trans h)).1
  rw [psi_zero]; linarith

/-- The chart `cchart a b` of the closed band: on the strip over `(a - 1/2, a + 1/2)` less the
edge `σ y = 1`, the point `(t, y)` goes to `(1 + σ y, t)`. Ours. Witness: uncited. -/
def cchart (a : ℝ) (b : Bool) : OpenPartialHomeomorph ClosedBand H2 where
  toFun x := (𝓗).symm (psi b (chart a (val x)))
  invFun z := cmk (psiInv b z.val)
  source := {x | val x ∈ (chart a).source ∧ sg b * (chart a (val x)).2 < 1}
  target := {z | z.val 0 < 2 ∧ z.val 1 ∈ Ioo (a - 1/2) (a + 1/2)}
  map_source' := by
    rintro x ⟨hx, hy⟩
    have hp := (chart a).map_source hx
    have hK : |(chart a (val x)).2| ≤ 1 := by
      rw [← mk_mem_K_iff, show mk (chart a (val x)) = val x from (chart a).left_inv hx]; exact x.2
    have h0 := psi_zero_nonneg b hK
    refine ⟨?_, ?_⟩
    · rw [val_symm h0, psi_zero]; linarith
    · rw [val_symm h0, psi_one]; exact hp.1
  map_target' := by
    rintro z ⟨h2, h1⟩
    have hz0 : 0 ≤ z.val 0 := z.2
    have hq : |(psiInv b z.val).2| ≤ 1 := by
      rw [psiInv, abs_sg_mul]; exact abs_le.2 ⟨by linarith, by linarith⟩
    have hs : psiInv b z.val ∈ strip a := ⟨h1, trivial⟩
    show val (cmk _) ∈ (chart a).source ∧ sg b * (chart a (val (cmk _))).2 < 1
    rw [val_cmk hq, chart_mk a hs]
    refine ⟨⟨_, hs, rfl⟩, ?_⟩
    show sg b * (sg b * (z.val 0 - 1)) < 1
    rw [← mul_assoc, sg_mul_self]; linarith
  left_inv' := by
    rintro x ⟨hx, -⟩
    have hK : |(chart a (val x)).2| ≤ 1 := by
      rw [← mk_mem_K_iff, show mk (chart a (val x)) = val x from (chart a).left_inv hx]; exact x.2
    refine ext ?_
    show val (cmk (psiInv b ((𝓗).symm (psi b (chart a (val x)))).val)) = val x
    rw [show ((𝓗).symm (psi b (chart a (val x)))).val = psi b (chart a (val x)) from
      val_symm (psi_zero_nonneg b hK), psiInv_psi, val_cmk hK]
    exact (chart a).left_inv hx
  right_inv' := by
    rintro z ⟨h2, h1⟩
    have hz0 : 0 ≤ z.val 0 := z.2
    have hq : |(psiInv b z.val).2| ≤ 1 := by
      rw [psiInv, abs_sg_mul]; exact abs_le.2 ⟨by linarith, by linarith⟩
    have hs : psiInv b z.val ∈ strip a := ⟨h1, trivial⟩
    show (𝓗).symm (psi b (chart a (val (cmk _)))) = z
    rw [val_cmk hq, chart_mk a hs, psi_psiInv]
    exact (𝓗).left_inv z
  open_source := by
    have : IsOpen ((chart a).source ∩ chart a ⁻¹' {p | sg b * p.2 < 1}) :=
      (chart a).continuousOn.isOpen_inter_preimage (chart a).open_source
        (isOpen_lt (continuous_const.mul continuous_snd) continuous_const)
    exact this.preimage continuous_val
  open_target := by
    have h0 : Continuous fun z : H2 => z.val 0 :=
      (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).continuous.comp continuous_subtype_val
    have h1 : Continuous fun z : H2 => z.val 1 :=
      (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).continuous.comp continuous_subtype_val
    exact (isOpen_lt h0 continuous_const).inter (isOpen_Ioo.preimage h1)
  continuousOn_toFun := by
    refine (𝓗).continuous_symm.comp_continuousOn ((contDiff_psi b).continuous.comp_continuousOn
      ((chart a).continuousOn.comp continuous_val.continuousOn fun x hx => hx.1))
  continuousOn_invFun :=
    (continuous_cmk.comp ((contDiff_psiInv b).continuous.comp
      continuous_subtype_val)).continuousOn

/-- The chart at `x`: centred at the chosen representative `(t, y)` of `x`, lower-edge chart when
`y ≤ 0`, upper-edge chart otherwise. Ours. Witness: uncited. -/
def chartOf (x : ClosedBand) : OpenPartialHomeomorph ClosedBand H2 :=
  cchart (Quotient.out (val x)).1 (decide ((Quotient.out (val x)).2 ≤ 0))

/-- The chosen representative of a point of the open band lies in the strip of its chart and is
read back by it. Ours. Witness: uncited. -/
theorem chart_out (x : Band) : chart (Quotient.out x).1 x = Quotient.out x := by
  have h := chart_mk (Quotient.out x).1 (p := Quotient.out x) ⟨⟨by linarith, by linarith⟩, trivial⟩
  rwa [show mk (Quotient.out x) = x from Quotient.out_eq x] at h

/-- A point lies in the source of its chart. Ours. Witness: uncited. -/
theorem mem_chartOf_source (x : ClosedBand) : x ∈ (chartOf x).source := by
  refine ⟨⟨Quotient.out (val x), ⟨⟨by linarith, by linarith⟩, trivial⟩, Quotient.out_eq _⟩, ?_⟩
  rw [chart_out]
  by_cases h : (Quotient.out (val x)).2 ≤ 0
  · simp only [h, decide_true, sg, if_true, one_mul]; linarith
  · simp only [h, decide_false, sg, Bool.false_eq_true, if_false]; linarith

/-- The atlas of the closed band: all charts `cchart a b`. Ours. Witness: uncited. -/
instance : ChartedSpace H2 ClosedBand where
  atlas := range fun ab : ℝ × Bool => cchart ab.1 ab.2
  chartAt := chartOf
  mem_chart_source := mem_chartOf_source
  chart_mem_atlas x := ⟨((Quotient.out (val x)).1, decide ((Quotient.out (val x)).2 ≤ 0)), rfl⟩

/-- Near a point of both charts, the transition from `cchart a b` to `cchart a' b'` is the affine
map `psi b' ∘ deck n ∘ psiInv b`. Ours. Witness: uncited. -/
theorem transition_eventuallyEq (a a' : ℝ) (b b' : Bool) {z : E2}
    (hz : z ∈ (𝓗).symm ⁻¹' ((cchart a b).symm ≫ₕ cchart a' b').source ∩ range 𝓗) :
    ∃ n : ℤ, chart a' (mk (psiInv b z)) = deck n (psiInv b z) ∧
      (𝓗 ∘ ((cchart a b).symm ≫ₕ cchart a' b') ∘ (𝓗).symm) =ᶠ[𝓝[range 𝓗] z]
      (psi b' ∘ deck n ∘ psiInv b) ∧
      (𝓗 ∘ ((cchart a b).symm ≫ₕ cchart a' b') ∘ (𝓗).symm) z = (psi b' ∘ deck n ∘ psiInv b) z := by
  obtain ⟨⟨⟨h2, h1⟩, hsrc, -⟩, hr⟩ := hz
  have hr0 : 0 ≤ z 0 := by rw [range_modelWithCornersEuclideanHalfSpace] at hr; exact hr
  rw [val_symm hr0] at h2 h1
  have hq : |(psiInv b z).2| ≤ 1 := by
    rw [psiInv, abs_sg_mul]; exact abs_le.2 ⟨by linarith, by linarith⟩
  have hmk : mk (psiInv b z) ∈ (chart a').source := by
    have := hsrc
    change val (cmk (psiInv b ((𝓗).symm z).val)) ∈ _ at this
    rwa [val_symm hr0, val_cmk hq] at this
  obtain ⟨n, hn, hev⟩ := eventually_chart_mk a' hmk
  have key : ∀ w : E2, 0 ≤ w 0 → w 0 < 2 →
      chart a' (mk (psiInv b w)) = deck n (psiInv b w) →
      (𝓗 ∘ ((cchart a b).symm ≫ₕ cchart a' b') ∘ (𝓗).symm) w = (psi b' ∘ deck n ∘ psiInv b) w := by
    intro w hw0 hw2 hw
    have hqw : |(psiInv b w).2| ≤ 1 := by
      rw [psiInv, abs_sg_mul]; exact abs_le.2 ⟨by linarith, by linarith⟩
    show (((𝓗).symm (psi b' (chart a' (val (cmk (psiInv b ((𝓗).symm w).val)))))) : H2).val = _
    rw [val_symm hw0, val_cmk hqw, hw]
    refine val_symm (psi_zero_nonneg b' ?_)
    rw [abs_deck_snd]; exact hqw
  have hc : Continuous (psiInv b) := (contDiff_psiInv b).continuous
  have h0c : Continuous fun w : E2 => w 0 :=
    (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).continuous
  refine ⟨n, hn, ?_, key z hr0 h2 hev.self_of_nhds⟩
  have hA : ∀ᶠ w in 𝓝 z, w 0 < 2 := (isOpen_lt h0c continuous_const).mem_nhds h2
  have hB : ∀ᶠ w in 𝓝 z, chart a' (mk (psiInv b w)) = deck n (psiInv b w) :=
    hc.continuousAt.eventually hev
  filter_upwards [nhdsWithin_le_nhds hA, nhdsWithin_le_nhds hB, self_mem_nhdsWithin]
    with w hwA hwB hwr
  have hw0 : 0 ≤ w 0 := by rw [range_modelWithCornersEuclideanHalfSpace] at hwr; exact hwr
  exact key w hw0 hwA hwB

/-- The closed band is a smooth manifold with boundary over the half-plane model: the chart
transitions are locally affine. Ours. Witness: uncited. -/
instance : IsManifold 𝓗 ∞ ClosedBand := isManifold_of_contDiffOn _ _ _ (by
  intro e e' he he'
  obtain ⟨⟨a, b⟩, rfl⟩ : e ∈ range fun ab : ℝ × Bool => cchart ab.1 ab.2 := he
  obtain ⟨⟨a', b'⟩, rfl⟩ : e' ∈ range fun ab : ℝ × Bool => cchart ab.1 ab.2 := he'
  intro z hz
  obtain ⟨n, -, hev, hz'⟩ := transition_eventuallyEq a a' b b' hz
  have hG : ContDiff ℝ ∞ (psi b' ∘ deck n ∘ psiInv b) :=
    (contDiff_psi b').comp ((contDiff_deck n).comp (contDiff_psiInv b))
  exact (hG.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq
    (hev.filter_mono (nhdsWithin_mono _ inter_subset_right)) hz'))

/-- The linear map `diag(r, 1)` of the plane. Ours. Witness: uncited. -/
def Lm (r : ℝ) : E2 →L[ℝ] E2 :=
  r • (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).smulRight (EuclideanSpace.single 0 (1 : ℝ)) +
    (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).smulRight (EuclideanSpace.single 1 (1 : ℝ))

/-- The first coordinate of `Lm r v` is `r * v 0`. Ours. Witness: uncited. -/
@[simp] theorem Lm_apply_zero (r : ℝ) (v : E2) : Lm r v 0 = r * v 0 := by simp [Lm]

/-- The second coordinate of `Lm r v` is `v 1`. Ours. Witness: uncited. -/
@[simp] theorem Lm_apply_one (r : ℝ) (v : E2) : Lm r v 1 = v 1 := by simp [Lm]

/-- `Lm r ∘ Lm r' = Lm (r * r')`. Ours. Witness: uncited. -/
theorem Lm_Lm (r r' : ℝ) (v : E2) : Lm r (Lm r' v) = Lm (r * r') v := by
  refine (WithLp.ext_iff _).2 (funext fun i => ?_)
  fin_cases i
  · show Lm r (Lm r' v) 0 = Lm (r * r') v 0
    rw [Lm_apply_zero, Lm_apply_zero, Lm_apply_zero]; ring
  · show Lm r (Lm r' v) 1 = Lm (r * r') v 1
    rw [Lm_apply_one, Lm_apply_one, Lm_apply_one]

/-- The sign of the transition from `cchart _ b` to `cchart _ b'` with deck index `n`. Ours.
Witness: uncited. -/
def rho (b' : Bool) (n : ℤ) (b : Bool) : ℝ := sg b' * (-1 : ℝ) ^ n * sg b

/-- Transition signs multiply along a chain of three charts. Ours. Witness: uncited. -/
theorem rho_mul (b'' b' b : Bool) (j k : ℤ) : rho b'' j b' * rho b' k b = rho b'' (k + j) b := by
  simp only [rho]
  rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
  linear_combination (sg b'' * (-1 : ℝ) ^ j * (-1 : ℝ) ^ k * sg b) * sg_mul_self b'

/-- A chart sign is `1` or `-1`. Ours. Witness: uncited. -/
theorem sg_cases (b : Bool) : sg b = 1 ∨ sg b = -1 := by cases b <;> simp [sg]

/-- `(-1)^n` is `1` or `-1`. Ours. Witness: uncited. -/
theorem neg_one_zpow_cases (n : ℤ) : (-1 : ℝ) ^ n = 1 ∨ (-1 : ℝ) ^ n = -1 := by
  rcases Int.even_or_odd n with h | h
  · exact Or.inl h.neg_one_zpow
  · exact Or.inr h.neg_one_zpow

/-- The affine transition `psi b' ∘ deck n ∘ psiInv b` has derivative `Lm (rho b' n b)`. Ours.
Witness: uncited. -/
theorem hasFDerivAt_transition (b b' : Bool) (n : ℤ) (z : E2) :
    HasFDerivAt (psi b' ∘ deck n ∘ psiInv b) (Lm (rho b' n b)) z := by
  have h : (psi b' ∘ deck n ∘ psiInv b) =
      fun w => Lm (rho b' n b) w + WithLp.toLp 2 ![1 - rho b' n b, (n : ℝ)] := by
    funext w
    refine (WithLp.ext_iff _).2 (funext fun i => ?_)
    fin_cases i
    · show psi b' (deck n (psiInv b w)) 0 = Lm (rho b' n b) w 0 + (1 - rho b' n b)
      rw [psi_zero, Lm_apply_zero]; simp only [deck, psiInv, rho]; ring
    · show psi b' (deck n (psiInv b w)) 1 = Lm (rho b' n b) w 1 + n
      rw [psi_one, Lm_apply_one]; simp only [deck, psiInv]
  rw [h]; exact (Lm _).hasFDerivAt.add_const _

/-- A point of the source of `cchart a b` read in `cchart a b` lies in the set of the transition
to any chart `cchart a' b'` whose source also holds it. Ours. Witness: uncited. -/
theorem mem_transition_set (a a' : ℝ) (b b' : Bool) {x : ClosedBand}
    (hx : x ∈ (cchart a b).source) (hx' : x ∈ (cchart a' b').source) :
    𝓗 (cchart a b x) ∈ (𝓗).symm ⁻¹' ((cchart a b).symm ≫ₕ cchart a' b').source ∩ range 𝓗 := by
  refine ⟨?_, mem_range_self _⟩
  rw [mem_preimage, (𝓗).left_inv, OpenPartialHomeomorph.trans_source]
  exact ⟨(cchart a b).map_source hx, by
    rw [mem_preimage, (cchart a b).left_inv hx]; exact hx'⟩

/-- The chart coordinates of a point of the source of `cchart a b`. Ours. Witness: uncited. -/
theorem val_cchart (a : ℝ) (b : Bool) {x : ClosedBand} (hx : x ∈ (cchart a b).source) :
    (cchart a b x).val = psi b (chart a (val x)) := by
  have hK : |(chart a (val x)).2| ≤ 1 := by
    rw [← mk_mem_K_iff, show mk (chart a (val x)) = val x from (chart a).left_inv hx.1]
    exact x.2
  exact val_symm (psi_zero_nonneg b hK)

/-- The transition from `cchart a b` to `cchart a' b'` has, within the half-plane, derivative
`Lm (rho b' n b)` at every common point, `n` the deck index between the two strip charts. Ours.
Witness: uncited. -/
theorem hasFDerivWithinAt_transition (a a' : ℝ) (b b' : Bool) {x : ClosedBand}
    (hx : x ∈ (cchart a b).source) (hx' : x ∈ (cchart a' b').source) (n : ℤ)
    (hn : chart a' (val x) = deck n (chart a (val x))) :
    HasFDerivWithinAt (𝓗 ∘ ((cchart a b).symm ≫ₕ cchart a' b') ∘ (𝓗).symm) (Lm (rho b' n b))
      (range 𝓗) (𝓗 (cchart a b x)) := by
  obtain ⟨m, hm, hev, hz⟩ := transition_eventuallyEq a a' b b' (mem_transition_set a a' b b' hx hx')
  have hp : psiInv b (𝓗 (cchart a b x)) = chart a (val x) := by
    show psiInv b (cchart a b x).val = _
    rw [val_cchart a b hx, psiInv_psi]
  rw [hp, show mk (chart a (val x)) = val x from (chart a).left_inv hx.1, hn] at hm
  obtain rfl : m = n := (deck_inj hm).symm
  exact (hasFDerivAt_transition b b' m _).hasFDerivWithinAt.congr_of_eventuallyEq hev hz

/-- The same derivative as an `fderivWithin`. -/
theorem fderivWithin_transition (a a' : ℝ) (b b' : Bool) {x : ClosedBand}
    (hx : x ∈ (cchart a b).source) (hx' : x ∈ (cchart a' b').source) (n : ℤ)
    (hn : chart a' (val x) = deck n (chart a (val x))) :
    fderivWithin ℝ (𝓗 ∘ ((cchart a b).symm ≫ₕ cchart a' b') ∘ (𝓗).symm) (range 𝓗)
      (𝓗 (cchart a b x)) = Lm (rho b' n b) :=
  (hasFDerivWithinAt_transition a a' b b' hx hx' n hn).fderivWithin
    ((𝓗).uniqueDiffOn _ (mem_range_self _))

/-- The centre of the chart at `x`. Ours. Witness: uncited. -/
def ta (x : ClosedBand) : ℝ := (Quotient.out (val x)).1

/-- The edge flag of the chart at `x`. Ours. Witness: uncited. -/
def tb (x : ClosedBand) : Bool := decide ((Quotient.out (val x)).2 ≤ 0)

/-- The chart at `x` is `cchart (ta x) (tb x)`. Ours. Witness: uncited. -/
theorem chartAt_eq (x : ClosedBand) : chartAt H2 x = cchart (ta x) (tb x) := rfl

/-- The deck index from a strip chart holding `val x` to the chart at `x` exists. Ours.
Witness: uncited. -/
theorem exists_index (a : ℝ) {x : ClosedBand} (hx : val x ∈ (chart a).source) :
    ∃ k : ℤ, chart (ta x) (val x) = deck k (chart a (val x)) := by
  have hm : mk (chart a (val x)) = val x := (chart a).left_inv hx
  obtain ⟨k, hk, -⟩ := eventually_chart_mk (ta x) (p := chart a (val x))
    (by rw [hm]; exact (mem_chartOf_source x).1)
  exact ⟨k, by rw [← hk, hm]⟩

/-- The constant vector `w` of `cchart a b`, read in the chart at each point. Ours.
Witness: uncited. -/
def cframe (a : ℝ) (b : Bool) (w : E2) (x : ClosedBand) : TangentBundle 𝓗 ClosedBand :=
  ⟨x, fderivWithin ℝ (𝓗 ∘ ((cchart a b).symm ≫ₕ chartAt H2 x) ∘ (𝓗).symm) (range 𝓗)
    (𝓗 (cchart a b x)) w⟩

/-- On the source of `cchart a b`, the frame vector is `Lm (rho (tb x) k b) w`. Ours.
Witness: uncited. -/
theorem cframe_eq (a : ℝ) (b : Bool) (w : E2) {x : ClosedBand} (hx : x ∈ (cchart a b).source)
    (k : ℤ) (hk : chart (ta x) (val x) = deck k (chart a (val x))) :
    (cframe a b w x).2 = Lm (rho (tb x) k b) w := by
  show fderivWithin ℝ (𝓗 ∘ ((cchart a b).symm ≫ₕ cchart (ta x) (tb x)) ∘ (𝓗).symm) (range 𝓗)
    (𝓗 (cchart a b x)) w = _
  rw [fderivWithin_transition a (ta x) b (tb x) hx (mem_chartOf_source x) k hk]

/-- The frame of `cchart a b` is continuous on the chart's source. Ours. Witness: uncited. -/
theorem continuousOn_cframe (a : ℝ) (b : Bool) (w : E2) :
    ContinuousOn (cframe a b w) (cchart a b).source := by
  intro x₀ hx₀
  refine ((FiberBundle.continuousAt_totalSpace E2 (cframe a b w)).2
    ⟨continuousAt_id, ?_⟩).continuousWithinAt
  have hm₀ : mk (chart a (val x₀)) = val x₀ := (chart a).left_inv hx₀.1
  obtain ⟨m, -, hev⟩ := eventually_chart_mk (ta x₀) (p := chart a (val x₀))
    (by rw [hm₀]; exact (mem_chartOf_source x₀).1)
  have hc : ContinuousAt (fun x => chart a (val x)) x₀ :=
    ((chart a).continuousAt hx₀.1).comp continuous_val.continuousAt
  refine (continuousAt_const (y := Lm (rho (tb x₀) m b) w)).congr ?_
  filter_upwards [(cchart a b).open_source.mem_nhds hx₀, hc.preimage_mem_nhds hev,
    (chartAt H2 x₀).open_source.mem_nhds (mem_chart_source _ x₀)] with x hx hx' hx₀'
  obtain ⟨k, hk⟩ := exists_index a hx.1
  have hmx : mk (chart a (val x)) = val x := (chart a).left_inv hx.1
  have hxo : mk (chart (ta x) (val x)) = val x := (chart (ta x)).left_inv (mem_chartOf_source x).1
  obtain ⟨j, hj⟩ : ∃ j : ℤ, chart (ta x₀) (val x) = deck j (chart (ta x) (val x)) := by
    obtain ⟨j, hj, -⟩ := eventually_chart_mk (ta x₀) (p := chart (ta x) (val x))
      (by rw [hxo]; exact hx₀'.1)
    exact ⟨j, by rw [← hj, hxo]⟩
  have hjk : k + j = m := by
    refine deck_inj (p := chart a (val x)) ?_
    rw [← deck_deck, ← hk, ← hj]
    have := hx'
    simp only [mem_preimage] at this
    rw [← this, hmx]
  have hsrc : x ∈ (cchart (ta x₀) (tb x₀)).source := hx₀'
  change Lm (rho (tb x₀) m b) w = fderivWithin ℝ
    (𝓗 ∘ ((cchart (ta x) (tb x)).symm ≫ₕ cchart (ta x₀) (tb x₀)) ∘ (𝓗).symm) (range 𝓗)
    (𝓗 (cchart (ta x) (tb x) x)) (cframe a b w x).2
  rw [fderivWithin_transition (ta x) (ta x₀) (tb x) (tb x₀) (mem_chartOf_source x) hsrc j hj,
    cframe_eq a b w hx k hk, Lm_Lm, rho_mul, hjk]

/-- The plane has dimension `2`. Ours. Witness: uncited. -/
theorem finrank_E2 : finrank ℝ E2 = 2 := finrank_euclideanSpace_fin

/-- The standard basis of the plane, indexed by `Fin (finrank ℝ E2)`. Ours. Witness: uncited. -/
def eB : Basis (Fin (finrank ℝ E2)) ℝ E2 :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex (finCongr finrank_E2.symm)

/-- The index of the first vector of `eB`. Ours. Witness: uncited. -/
def j₀ : Fin (finrank ℝ E2) := finCongr finrank_E2.symm 0

/-- The vectors of `eB`: `e₀` at `j₀`, `e₁` elsewhere. Ours. Witness: uncited. -/
theorem eB_apply (i : Fin (finrank ℝ E2)) :
    eB i = if i = j₀ then EuclideanSpace.single 0 1 else EuclideanSpace.single 1 1 := by
  obtain ⟨j, rfl⟩ := (finCongr finrank_E2.symm).surjective i
  simp only [eB, Basis.reindex_apply, Equiv.symm_apply_apply, j₀,
    (finCongr finrank_E2.symm).injective.eq_iff, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply]
  fin_cases j <;> rfl

/-- The standard orientation of the plane. Ours. Witness: uncited. -/
def O₀ : Orientation ℝ E2 (Fin (finrank ℝ E2)) := eB.orientation

/-- `O₀` for a positive sign, `-O₀` otherwise. Ours. Witness: uncited. -/
def ori (r : ℝ) : Orientation ℝ E2 (Fin (finrank ℝ E2)) := if 0 < r then O₀ else -O₀

/-- Two signed orientations agree iff the signs are positive together. Ours. Witness: uncited. -/
theorem ori_eq_iff (r r' : ℝ) : ori r = ori r' ↔ (0 < r ↔ 0 < r') := by
  have h := Module.Ray.ne_neg_self O₀
  by_cases hr : 0 < r <;> by_cases hr' : 0 < r' <;> simp [ori, hr, hr', h, h.symm]

/-- The basis `Lm r (eB i)` for a sign `r`. Ours. Witness: uncited. -/
def ebas (r : ℝ) : Basis (Fin (finrank ℝ E2)) ℝ E2 := by
  classical
  exact if 0 < r then eB else eB.unitsSMul (Function.update 1 j₀ (-1))

/-- For `r = ±1` the vectors of `ebas r` are `Lm r (eB i)`. Ours. Witness: uncited. -/
theorem ebas_apply {r : ℝ} (hr : r = 1 ∨ r = -1) (i : Fin (finrank ℝ E2)) :
    ebas r i = Lm r (eB i) := by
  classical
  refine (WithLp.ext_iff _).2 (funext fun c => ?_)
  rcases hr with rfl | rfl
  · simp only [ebas, if_pos one_pos]
    fin_cases c
    · show eB i 0 = Lm 1 (eB i) 0
      rw [Lm_apply_zero, one_mul]
    · show eB i 1 = Lm 1 (eB i) 1
      rw [Lm_apply_one]
  · simp only [ebas, if_neg (by norm_num : ¬ (0 : ℝ) < -1), Basis.unitsSMul_apply]
    by_cases h : i = j₀
    · fin_cases c
      · show ((Function.update (1 : Fin (finrank ℝ E2) → ℝˣ) j₀ (-1) i) • eB i) 0 =
          Lm (-1) (eB i) 0
        rw [Lm_apply_zero, h, Function.update_self, eB_apply, if_pos rfl]; norm_num
      · show ((Function.update (1 : Fin (finrank ℝ E2) → ℝˣ) j₀ (-1) i) • eB i) 1 =
          Lm (-1) (eB i) 1
        rw [Lm_apply_one, h, Function.update_self, eB_apply, if_pos rfl]; norm_num
    · fin_cases c
      · show ((Function.update (1 : Fin (finrank ℝ E2) → ℝˣ) j₀ (-1) i) • eB i) 0 =
          Lm (-1) (eB i) 0
        rw [Lm_apply_zero, Function.update_of_ne h, eB_apply, if_neg h]; norm_num
      · show ((Function.update (1 : Fin (finrank ℝ E2) → ℝˣ) j₀ (-1) i) • eB i) 1 =
          Lm (-1) (eB i) 1
        rw [Lm_apply_one, Function.update_of_ne h, eB_apply, if_neg h]; norm_num

/-- The orientation of `ebas r` is `ori r`. Ours. Witness: uncited. -/
theorem ebas_orientation (r : ℝ) : (ebas r).orientation = ori r := by
  classical
  by_cases hr : 0 < r
  · simp only [ebas, ori, if_pos hr]; rfl
  · simp only [ebas, ori, if_neg hr, Basis.orientation_neg_single]; rfl

/-- A transition sign is `1` or `-1`. Ours. Witness: uncited. -/
theorem rho_cases (b' : Bool) (n : ℤ) (b : Bool) : rho b' n b = 1 ∨ rho b' n b = -1 := by
  rcases sg_cases b' with h1 | h1 <;> rcases sg_cases b with h2 | h2 <;>
    rcases neg_one_zpow_cases n with h3 | h3 <;> simp only [rho, h1, h2, h3] <;> norm_num

/-- The seam arc of the closed band: the image of `{0} × [-1, 1]`, i.e. the points over the
open band's seam. Ours. Witness: uncited. -/
def cseam : Set ClosedBand := {x | val x ∈ MobiusBand.seam}

/-- The seam is closed. Ours. Witness: uncited. -/
theorem isClosed_cseam : IsClosed cseam := isClosed_seam.preimage continuous_val

/-- Off the seam: the orientation of the square `(0, 1) × [-1, 1]`, read in the chart at `x`:
`-σ (-1)^⌊t⌋ O₀`, `(t, y)` the chosen representative and `σ` the sign of the chart at `x`. Ours.
Witness: uncited. -/
def orientC (x : ClosedBand) : Orientation ℝ (TangentSpace 𝓗 x) (Fin (finrank ℝ E2)) :=
  ori (-(sg (tb x)) * (-1 : ℝ) ^ ⌊ta x⌋)

/-- The fringe: tangent vectors pointing to increasing `t` (the second chart coordinate). Ours.
Witness: uncited. -/
def cfringe (x : ClosedBand) : Set (TangentSpace 𝓗 x) :=
  {v | 0 < (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ) v}

/-- The frame of `cchart a b` agrees with `orientC` at `x` iff `-σ (-1)^⌊t⌋ > 0`, `t` the first
coordinate of `x` in the strip chart `chart a`. Ours. Witness: uncited. -/
theorem frame_orient_iff (a : ℝ) (b : Bool) {x : ClosedBand} (k : ℤ)
    (hk : chart (ta x) (val x) = deck k (chart a (val x))) :
    ori (rho (tb x) k b) = orientC x ↔ 0 < -(sg b) * (-1 : ℝ) ^ ⌊(chart a (val x)).1⌋ := by
  have ht : ta x = (chart a (val x)).1 + k := by
    have h := congrArg Prod.fst hk
    rw [show chart (ta x) (val x) = Quotient.out (val x) from chart_out _] at h
    exact h
  rw [orientC, ori_eq_iff, ht, Int.floor_add_intCast, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
  rcases sg_cases (tb x) with h1 | h1 <;> rcases sg_cases b with h2 | h2 <;>
    rcases neg_one_zpow_cases k with h3 | h3 <;>
    rcases neg_one_zpow_cases ⌊(chart a (val x)).1⌋ with h4 | h4 <;>
    simp only [rho, h1, h2, h3, h4] <;> norm_num

/-- At every point of `cchart a b`'s source the frame of `cchart a b` is a basis with
orientation `ori (rho (tb x) k b)`. Ours. Witness: uncited. -/
theorem cframe_basis (a : ℝ) (b : Bool) {x : ClosedBand} (hx : x ∈ (cchart a b).source) :
    ∃ k : ℤ, chart (ta x) (val x) = deck k (chart a (val x)) ∧
      ∃ e : Basis (Fin (finrank ℝ E2)) ℝ (TangentSpace 𝓗 x),
        (∀ i, (cframe a b (eB i) x).proj = x ∧ e i = (cframe a b (eB i) x).2) ∧
        e.orientation = ori (rho (tb x) k b) := by
  obtain ⟨k, hk⟩ := exists_index a hx.1
  exact ⟨k, hk, ebas (rho (tb x) k b), fun i => ⟨rfl,
    (ebas_apply (rho_cases _ _ _) i).trans (cframe_eq a b _ hx k hk).symm⟩, ebas_orientation _⟩

/-- A boundary point is one whose chosen representative has `|y| = 1`. Ours.
Witness: uncited. -/
theorem mem_boundary_iff (x : ClosedBand) :
    x ∈ (𝓗).boundary ClosedBand ↔ |(Quotient.out (val x)).2| = 1 := by
  show (𝓗).IsBoundaryPoint x ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
  show 0 = (cchart (ta x) (tb x) x).val 0 ↔ _
  rw [val_cchart (ta x) (tb x) (mem_chartOf_source x),
    show chart (ta x) (val x) = Quotient.out (val x) from chart_out _, psi_zero]
  by_cases h : (Quotient.out (val x)).2 ≤ 0
  · simp only [tb, h, decide_true, sg, if_true, one_mul]
    rw [abs_of_nonpos h]; constructor <;> intro <;> linarith
  · simp only [tb, h, decide_false, sg, Bool.false_eq_true, if_false]
    rw [abs_of_pos (not_le.1 h)]; constructor <;> intro <;> linarith

/-- A boundary point is one with `|y| = 1` for any representative `(t, y)`. Ours.
Witness: uncited. -/
theorem mem_boundary_iff_of_mk {x : ClosedBand} {p : ℝ × ℝ} (h : mk p = val x) :
    x ∈ (𝓗).boundary ClosedBand ↔ |p.2| = 1 := by
  rw [mem_boundary_iff]
  obtain ⟨n, hn⟩ := mk_eq_mk.1 (h.trans (Quotient.out_eq (val x)).symm)
  rw [hn, abs_deck_snd]

/-- In a chart, the boundary points are those with first coordinate `0`. Ours.
Witness: uncited. -/
theorem mem_boundary_iff_chart (a : ℝ) (b : Bool) {y : ClosedBand}
    (hy : y ∈ (cchart a b).source) :
    y ∈ (𝓗).boundary ClosedBand ↔ (cchart a b y).val 0 = 0 := by
  rw [mem_boundary_iff_of_mk ((chart a).left_inv hy.1), val_cchart a b hy, psi_zero,
    ← abs_sg_mul b]
  have h := hy.2
  constructor
  · intro h1
    rcases (abs_eq zero_le_one).1 h1 with h2 | h2 <;> linarith
  · intro h1
    rw [show sg b * (chart a (val y)).2 = -1 by linarith]; norm_num

/-- A tangent cone of a set on which the first coordinate is constant lies in `w 0 = 0`. Ours.
Witness: uncited. -/
theorem tangentConeAt_subset_zero {s : Set E2} {z : E2} (hs : ∀ y ∈ s, y 0 = z 0) :
    tangentConeAt ℝ s z ⊆ {w | w 0 = 0} := by
  intro w hw
  let ℓ : E2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  obtain ⟨α, l, hl, c, d, -, hds, hcd⟩ := exists_fun_of_mem_tangentConeAt hw
  have h1 : Tendsto (fun n => ℓ (c n • d n)) l (𝓝 (ℓ w)) := (ℓ.continuous.tendsto w).comp hcd
  have h2 : (fun n => ℓ (c n • d n)) =ᶠ[l] fun _ => 0 := hds.mono fun n hn => by
    have h := hs _ hn
    have hd : ℓ (d n) = 0 := by
      have : ℓ (z + d n) = ℓ z := h
      rw [map_add] at this; linarith
    show ℓ (c n • d n) = 0
    rw [map_smul, hd, smul_zero]
  exact tendsto_nhds_unique (h1.congr' h2) tendsto_const_nhds

/-- At a boundary point the tangent cone of the boundary, in the chart at the point, lies in the
line `w 0 = 0`. Ours. Witness: uncited. -/
theorem tangentCone_boundary_subset (x : ClosedBand) (hx : x ∈ (𝓗).boundary ClosedBand) :
    tangentConeAt ℝ (extChartAt 𝓗 x '' ((extChartAt 𝓗 x).source ∩ (𝓗).boundary ClosedBand))
      (extChartAt 𝓗 x x) ⊆ {w | w 0 = 0} := by
  refine tangentConeAt_subset_zero ?_
  rintro _ ⟨y, ⟨hy, hyb⟩, rfl⟩
  rw [extChartAt_source] at hy
  have h1 := (mem_boundary_iff_chart (ta x) (tb x) hy).1 hyb
  have h2 := (mem_boundary_iff_chart (ta x) (tb x) (mem_chartOf_source x)).1 hx
  show (cchart (ta x) (tb x) y).val 0 = (cchart (ta x) (tb x) x).val 0
  rw [h1, h2]

/-- No point of the closed band is a corner point: at a boundary point the tangent cone of the
boundary does not span the plane. Ours. Witness: uncited. -/
theorem span_tangentCone_boundary_ne_top (x : ClosedBand) (hx : x ∈ (𝓗).boundary ClosedBand) :
    Submodule.span ℝ (tangentConeAt ℝ
      (extChartAt 𝓗 x '' ((extChartAt 𝓗 x).source ∩ (𝓗).boundary ClosedBand))
      (extChartAt 𝓗 x x)) ≠ ⊤ := by
  intro h
  let ℓ : E2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  have hle : Submodule.span ℝ (tangentConeAt ℝ
      (extChartAt 𝓗 x '' ((extChartAt 𝓗 x).source ∩ (𝓗).boundary ClosedBand))
      (extChartAt 𝓗 x x)) ≤ LinearMap.ker (ℓ : E2 →ₗ[ℝ] ℝ) :=
    Submodule.span_le.2 fun w hw => (tangentCone_boundary_subset x hx hw : w 0 = 0)
  rw [h] at hle
  have h3 : EuclideanSpace.single 0 (1 : ℝ) ∈ LinearMap.ker (ℓ : E2 →ₗ[ℝ] ℝ) :=
    hle Submodule.mem_top
  have h4 : (EuclideanSpace.single 0 (1 : ℝ) : E2) 0 = 0 := h3
  norm_num at h4

/-- At a boundary point, `e₁` (the `t` direction) lies in the tangent cone of the boundary,
read in the chart at the point. Ours. Witness: uncited. -/
theorem single_one_mem_tangentCone (x : ClosedBand) (hx : x ∈ (𝓗).boundary ClosedBand) :
    EuclideanSpace.single 1 (1 : ℝ) ∈ tangentConeAt ℝ
      (extChartAt 𝓗 x '' ((extChartAt 𝓗 x).source ∩ (𝓗).boundary ClosedBand))
      (extChartAt 𝓗 x x) := by
  set z := extChartAt 𝓗 x x with hz
  have hz0 : z 0 = 0 := (mem_boundary_iff_chart (ta x) (tb x) (mem_chartOf_source x)).1 hx
  set e1 : E2 := EuclideanSpace.single 1 (1 : ℝ) with he1
  have hline : ∀ t : ℝ, (z + t • e1) 0 = 0 := fun t => by simp [he1, hz0]
  have hc : Continuous fun t : ℝ => z + t • e1 := continuous_const.add
    (continuous_id.smul continuous_const)
  have htend : Tendsto (fun t : ℝ => z + t • e1) (𝓝 0) (𝓝[range 𝓗] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => ?_⟩
    · have := hc.tendsto 0; rwa [zero_smul, add_zero] at this
    · rw [range_modelWithCornersEuclideanHalfSpace]; exact (hline t).symm.le
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), z + t • e1 ∈ (extChartAt 𝓗 x).target :=
    htend (extChartAt_target_mem_nhdsWithin x)
  refine mem_tangentConeAt_of_seq (𝓝[>] (0 : ℝ)) (fun t => t⁻¹) (fun t => t • e1) ?_ ?_ ?_
  · exact ((continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℝ e1)).mono_left
      nhdsWithin_le_nhds
  · filter_upwards [nhdsWithin_le_nhds hev] with t ht
    refine ⟨(extChartAt 𝓗 x).symm (z + t • e1), ⟨(extChartAt 𝓗 x).map_target ht, ?_⟩,
      (extChartAt 𝓗 x).right_inv ht⟩
    have hs := (extChartAt 𝓗 x).map_target ht
    rw [extChartAt_source] at hs
    refine (mem_boundary_iff_chart (ta x) (tb x) hs).2 ?_
    have := (extChartAt 𝓗 x).right_inv ht
    show (extChartAt 𝓗 x ((extChartAt 𝓗 x).symm (z + t • e1))) 0 = 0
    rw [this]; exact hline t
  · refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => ?_)
    show e1 = t⁻¹ • t • e1
    rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

/-- The chosen representative satisfies the edge condition of the chart at the point. Ours.
Witness: uncited. -/
theorem sg_tb_mul_lt (x : ClosedBand) : sg (tb x) * (Quotient.out (val x)).2 < 1 := by
  by_cases h : (Quotient.out (val x)).2 ≤ 0
  · simp only [tb, h, decide_true, sg, if_true, one_mul]; linarith
  · simp only [tb, h, decide_false, sg, Bool.false_eq_true, if_false]; linarith

/-- A point whose chosen representative lies in `strip a` lies in the source of
`cchart a (tb x)`. Ours. Witness: uncited. -/
theorem mem_cchart_source_of_out {x : ClosedBand} {a : ℝ} (hs : Quotient.out (val x) ∈ strip a) :
    x ∈ (cchart a (tb x)).source := by
  have hc : chart a (val x) = Quotient.out (val x) := by
    have h := chart_mk a hs
    rwa [show mk (Quotient.out (val x)) = val x from Quotient.out_eq _] at h
  show val x ∈ (chart a).source ∧ sg (tb x) * (chart a (val x)).2 < 1
  exact ⟨⟨_, hs, Quotient.out_eq _⟩, by rw [hc]; exact sg_tb_mul_lt x⟩

/-- Off the seam the orientation is continuous: near `x₀`, the frame of the chart over the open
square containing `x₀` is positive everywhere or nowhere. Ours. Witness: uncited. -/
theorem exists_frame (x₀ : ClosedBand) (hx₀ : x₀ ∉ cseam) :
    ∃ U ∈ 𝓝 x₀, ∃ _hU : ∀ x ∈ U, x ∉ cseam,
      ∃ v : Fin (finrank ℝ E2) → ClosedBand → TangentBundle 𝓗 ClosedBand,
        (∀ i, ContinuousOn (v i) U) ∧ ∃ s : Bool, ∀ x (_hx : x ∈ U),
          ∃ e : Basis (Fin (finrank ℝ E2)) ℝ (TangentSpace 𝓗 x),
            (∀ i, (v i x).proj = x ∧ e i = (v i x).2) ∧ (e.orientation = orientC x ↔ s) := by
  set m := ⌊ta x₀⌋ with hm
  have hnot : ∀ p ∈ strip (m + 1/2), mk p ∉ MobiusBand.seam := by
    rintro p ⟨⟨h1, h2⟩, -⟩ hs
    obtain ⟨n, hn⟩ := (mk_mem_seam_iff p).1 hs
    rw [hn] at h1 h2
    have e1 : ((m : ℤ) : ℝ) < n := by linarith
    have e2 : ((n : ℤ) : ℝ) < ((m + 1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_lt.1 e1; have := Int.cast_lt.1 e2; omega
  have hne : ta x₀ ≠ m := fun h => hx₀ (by
    show val x₀ ∈ MobiusBand.seam
    rw [← Quotient.out_eq (val x₀)]; exact (mk_mem_seam_iff _).2 ⟨m, h⟩)
  have hlo : (m : ℝ) < ta x₀ := lt_of_le_of_ne (Int.floor_le _) (Ne.symm hne)
  have hhi : ta x₀ < m + 1 := Int.lt_floor_add_one _
  have hsrc : x₀ ∈ (cchart (m + 1/2) (tb x₀)).source := mem_cchart_source_of_out
    ⟨⟨show (m : ℝ) + 1/2 - 1/2 < ta x₀ by linarith,
      show ta x₀ < (m : ℝ) + 1/2 + 1/2 by linarith⟩, trivial⟩
  refine ⟨(cchart (m + 1/2) (tb x₀)).source, (cchart _ _).open_source.mem_nhds hsrc, ?_,
    fun i => cframe (m + 1/2) (tb x₀) (eB i), fun i => continuousOn_cframe _ _ _,
    decide (0 < -(sg (tb x₀)) * (-1 : ℝ) ^ m), fun x hx => ?_⟩
  · intro x hx hs
    obtain ⟨p, hp, hpx⟩ := hx.1
    exact hnot p hp (by rw [hpx]; exact hs)
  obtain ⟨k, hk, e, he, heo⟩ := cframe_basis (m + 1/2) (tb x₀) hx
  refine ⟨e, he, ?_⟩
  have ht := ((chart (m + 1/2)).map_source hx.1).1
  have hfl : ⌊(chart (m + 1/2) (val x)).1⌋ = m := by
    rw [Int.floor_eq_iff]; constructor <;> linarith [ht.1, ht.2]
  rw [heo]
  exact (frame_orient_iff _ _ k hk).trans (by rw [hfl, decide_eq_true_iff])

/-- The defining function of the seam on the source of `cchart a b`: the `t` coordinate minus
`a`. Ours. Witness: uncited. -/
def cdefFn (a : ℝ) (b : Bool) (x : ClosedBand) : ℝ := (cchart a b x).val 1 - a

/-- On the chart's source, `cdefFn a b` is the open band's `defFn a`. Ours. Witness: uncited. -/
theorem cdefFn_eq (a : ℝ) (b : Bool) {x : ClosedBand} (hx : x ∈ (cchart a b).source) :
    cdefFn a b x = defFn a (val x) := by
  rw [cdefFn, val_cchart a b hx, psi_one]; rfl

/-- `cdefFn a b` is smooth on the chart's source. Ours. Witness: uncited. -/
theorem contMDiffOn_cdefFn (a : ℝ) (b : Bool) :
    ContMDiffOn 𝓗 𝓘(ℝ, ℝ) ∞ (cdefFn a b) (cchart a b).source :=
  (((EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).contDiff.sub contDiff_const).contMDiff.comp
    (𝓗).contMDiff).comp_contMDiffOn
    (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
      (show cchart a b ∈ atlas H2 ClosedBand from mem_range_self (a, b))))

/-- The derivative of `cdefFn a b` is the second coordinate at every point of the chart's
source: every transition keeps the `t` direction. Ours. Witness: uncited. -/
theorem hasMFDerivAt_cdefFn (a : ℝ) (b : Bool) {x : ClosedBand}
    (hx : x ∈ (cchart a b).source) :
    HasMFDerivAt 𝓗 𝓘(ℝ, ℝ) (cdefFn a b) x (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ) := by
  refine ⟨(contMDiffOn_cdefFn a b).continuousOn.continuousAt
    ((cchart a b).open_source.mem_nhds hx), ?_⟩
  obtain ⟨k, hk⟩ := exists_index a hx.1
  have hk' : chart a (val x) = deck (-k) (chart (ta x) (val x)) := by
    rw [hk, deck_deck, add_neg_cancel, deck_zero]
  have hd := hasFDerivWithinAt_transition (ta x) a (tb x) b (mem_chartOf_source x) hx (-k) hk'
  have h2 := (((EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).hasFDerivAt).comp_hasFDerivWithinAt
    _ hd).sub_const a
  have heq : (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).comp (Lm (rho b (-k) (tb x))) =
      (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ) :=
    ContinuousLinearMap.ext fun v => Lm_apply_one _ v
  rw [heq] at h2
  exact h2

/-- `mfderiv (cdefFn a b) x` is the second coordinate. Ours. Witness: uncited. -/
theorem mfderiv_cdefFn (a : ℝ) (b : Bool) {x : ClosedBand} (hx : x ∈ (cchart a b).source) :
    mfderiv 𝓗 𝓘(ℝ, ℝ) (cdefFn a b) x = (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ) :=
  (hasMFDerivAt_cdefFn a b hx).mfderiv

/-- Two-sidedness: a seam point of `cchart n b`'s source is a limit of points of the source on
either side of `cdefFn n b`. Ours. Witness: uncited. -/
theorem mem_closure_sides_closed (n : ℤ) (b : Bool) {x : ClosedBand}
    (hx : x ∈ (cchart n b).source) (hxs : x ∈ cseam) :
    x ∈ closure {y | y ∈ (cchart n b).source ∧ 0 < cdefFn n b y} ∧
      x ∈ closure {y | y ∈ (cchart n b).source ∧ cdefFn n b y < 0} := by
  obtain ⟨p, hp, hpx⟩ := hx.1
  have hc := (defFn_eq_zero_iff n hx.1).2 hxs
  rw [defFn, ← hpx, chart_mk _ hp, sub_eq_zero] at hc
  have hK : |p.2| ≤ 1 := by rw [← mk_mem_K_iff, hpx]; exact x.2
  have hcx : chart n (val x) = p := by rw [← hpx]; exact chart_mk _ hp
  let f : ℝ → ClosedBand := fun e => cmk (p.1 + e, p.2)
  have hf : Continuous f := continuous_cmk.comp (by fun_prop)
  have hf0 : f 0 = x := ext (by
    show val (cmk (p.1 + 0, p.2)) = val x
    rw [add_zero, val_cmk hK]; exact hpx)
  have hin : ∀ e, |e| < 1/2 → (p.1 + e, p.2) ∈ strip n := fun e he =>
    ⟨⟨by rw [hc]; linarith [neg_abs_le e], by rw [hc]; linarith [le_abs_self e]⟩, trivial⟩
  have hmem : ∀ e, |e| < 1/2 → f e ∈ (cchart n b).source ∧ cdefFn n b (f e) = e := by
    intro e he
    have hv : val (f e) = mk (p.1 + e, p.2) := val_cmk hK
    have hch : chart n (val (f e)) = (p.1 + e, p.2) := by rw [hv]; exact chart_mk _ (hin e he)
    have hs : f e ∈ (cchart n b).source := by
      show val (f e) ∈ (chart n).source ∧ sg b * (chart n (val (f e))).2 < 1
      refine ⟨by rw [hv]; exact ⟨_, hin e he, rfl⟩, ?_⟩
      rw [hch]
      have := hx.2
      rw [hcx] at this
      exact this
    refine ⟨hs, ?_⟩
    rw [cdefFn_eq n b hs, defFn, hch, hc]; ring
  rw [← hf0]
  constructor
  · have h0 : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) (1/2)) := by
      rw [closure_Ioo (by norm_num)]; norm_num
    refine map_mem_closure hf h0 fun e he => ?_
    have he' : |e| < 1/2 := by rw [abs_of_pos he.1]; exact he.2
    obtain ⟨h1, h2⟩ := hmem e he'
    exact ⟨h1, by rw [h2]; exact he.1⟩
  · have h0 : (0 : ℝ) ∈ closure (Ioo (-1/2 : ℝ) 0) := by
      rw [closure_Ioo (by norm_num)]; norm_num
    refine map_mem_closure hf h0 fun e he => ?_
    have he' : |e| < 1/2 := by rw [abs_of_neg he.2]; linarith [he.1]
    obtain ⟨h1, h2⟩ := hmem e he'
    exact ⟨h1, by rw [h2]; exact he.2⟩

/-- Clause (v) on `cchart n b`: off the seam, the frame of the chart agrees with `orientC` iff the
point lies on the side `0 < cdefFn n b` exactly when `-σ (-1)^n > 0`. Ours. Witness: uncited. -/
theorem reversal_iff_closed (n : ℤ) (b : Bool) {x : ClosedBand} (hx : x ∈ (cchart n b).source)
    (hxs : x ∉ cseam) (k : ℤ) (hk : chart (ta x) (val x) = deck k (chart n (val x))) :
    ori (rho (tb x) k b) = orientC x ↔
      (0 < cdefFn n b x ↔ decide (0 < -(sg b) * (-1 : ℝ) ^ n) = true) := by
  rw [frame_orient_iff _ _ k hk, cdefFn_eq n b hx, decide_eq_true_iff, defFn]
  have ht := ((chart n).map_source hx.1).1
  have hne : (chart n (val x)).1 ≠ n := fun h =>
    hxs ((defFn_eq_zero_iff n hx.1).1 (by rw [defFn, h, sub_self]))
  rcases lt_or_gt_of_ne hne with h | h
  · have hfl : ⌊(chart n (val x)).1⌋ = n - 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [ht.1]
    have hneg : ¬ 0 < (chart n (val x)).1 - n := by linarith
    rw [hfl, zpow_sub₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]
    rcases sg_cases b with h1 | h1 <;> rcases neg_one_zpow_cases n with h3 | h3 <;>
      norm_num [h1, h3, hneg]
  · have hfl : ⌊(chart n (val x)).1⌋ = n := by
      rw [Int.floor_eq_iff]; constructor <;> linarith [ht.2]
    have hpos : 0 < (chart n (val x)).1 - n := by linarith
    rw [hfl]
    rcases sg_cases b with h1 | h1 <;> rcases neg_one_zpow_cases n with h3 | h3 <;>
      norm_num [h1, h3, hpos]

/-- Near every seam point a local defining function: `cdefFn n b` on the source of `cchart n b`,
with the field's seven clauses for `cseam`, `orientC` and `cfringe`; clause (vi) is met at the
seam's two end points on the boundary with the vector `e₁` of the boundary's tangent cone. Ours.
Witness: uncited. -/
theorem exists_defining_function (x₀ : ClosedBand) (hx₀ : x₀ ∈ cseam) :
    ∃ U ∈ 𝓝 x₀, ∃ φ : ClosedBand → ℝ,
    ContMDiffOn 𝓗 𝓘(ℝ, ℝ) ∞ φ U ∧
    (∀ x ∈ U, φ x = 0 ↔ x ∈ cseam) ∧
    (∀ x ∈ U, x ∈ cseam → mfderiv 𝓗 𝓘(ℝ, ℝ) φ x ≠ 0) ∧
    (∀ x ∈ U, x ∈ cseam → cfringe x = {v | @LT.lt ℝ _ 0 (mfderiv 𝓗 𝓘(ℝ, ℝ) φ x v)}) ∧
    (∃ v : Fin (finrank ℝ E2) → ClosedBand → TangentBundle 𝓗 ClosedBand,
      (∀ i, ContinuousOn (v i) U) ∧
      ∃ s : Bool, ∀ x ∈ U, ∃ e : Basis (Fin (finrank ℝ E2)) ℝ (TangentSpace 𝓗 x),
        (∀ i, (v i x).proj = x ∧ e i = (v i x).2) ∧
        ∀ _hx : x ∉ cseam, (e.orientation = orientC x ↔ (0 < φ x ↔ s))) ∧
    (∀ x ∈ U, x ∈ cseam → x ∈ (𝓗).boundary ClosedBand →
      ∃ w ∈ tangentConeAt ℝ
          (extChartAt 𝓗 x '' ((extChartAt 𝓗 x).source ∩ (𝓗).boundary ClosedBand))
          (extChartAt 𝓗 x x),
        fderivWithin ℝ (writtenInExtChartAt 𝓗 𝓘(ℝ, ℝ) x φ) (range 𝓗) (extChartAt 𝓗 x x) w ≠ 0) ∧
    (∀ x ∈ U, x ∈ cseam →
      x ∈ closure {y | y ∈ U ∧ 0 < φ y} ∧ x ∈ closure {y | y ∈ U ∧ φ y < 0}) := by
  obtain ⟨n, hn⟩ := (mk_mem_seam_iff (Quotient.out (val x₀))).1
    (by rw [show mk (Quotient.out (val x₀)) = val x₀ from Quotient.out_eq _]; exact hx₀)
  have hsrc : x₀ ∈ (cchart n (tb x₀)).source := mem_cchart_source_of_out
    ⟨⟨by rw [hn]; linarith, by rw [hn]; linarith⟩, trivial⟩
  refine ⟨(cchart n (tb x₀)).source, (cchart _ _).open_source.mem_nhds hsrc, cdefFn n (tb x₀),
    contMDiffOn_cdefFn _ _, fun x hx => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cdefFn_eq _ _ hx]; exact defFn_eq_zero_iff n hx.1
  · intro x hx _ h
    have h1 : (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ) (EuclideanSpace.single 1 1) = 0 := by
      rw [← mfderiv_cdefFn _ _ hx, h]; rfl
    norm_num at h1
  · intro x hx _
    rw [mfderiv_cdefFn _ _ hx]; rfl
  · refine ⟨fun i => cframe n (tb x₀) (eB i), fun i => continuousOn_cframe _ _ _,
      decide (0 < -(sg (tb x₀)) * (-1 : ℝ) ^ n), fun x hx => ?_⟩
    obtain ⟨k, hk, e, he, heo⟩ := cframe_basis n (tb x₀) hx
    exact ⟨e, he, fun hxs => by rw [heo]; exact reversal_iff_closed n _ hx hxs k hk⟩
  · intro x hx _ hb
    refine ⟨EuclideanSpace.single 1 1, single_one_mem_tangentCone x hb, ?_⟩
    have h2 : HasFDerivWithinAt (writtenInExtChartAt 𝓗 𝓘(ℝ, ℝ) x (cdefFn n (tb x₀)))
        (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ) (range 𝓗) (extChartAt 𝓗 x x) :=
      (hasMFDerivAt_cdefFn _ _ hx).2
    have hd : fderivWithin ℝ (writtenInExtChartAt 𝓗 𝓘(ℝ, ℝ) x (cdefFn n (tb x₀))) (range 𝓗)
        (extChartAt 𝓗 x x) = (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ) :=
      h2.fderivWithin ((𝓗).uniqueDiffOn _
        (extChartAt_target_subset_range x (mem_extChartAt_target x)))
    have h1 : (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ) (EuclideanSpace.single 1 1) = 1 := by
      norm_num
    rw [hd, h1]; exact one_ne_zero
  · intro x hx hxs; exact mem_closure_sides_closed n _ hx hxs

/-- The points `[0, ±1]` lie on the seam and on the boundary. Ours. Witness: uncited. -/
theorem ends_mem (y : ℝ) (hy : |y| = 1) :
    cmk (0, y) ∈ cseam ∧ cmk (0, y) ∈ (𝓗).boundary ClosedBand := by
  have hK : |((0 : ℝ), y).2| ≤ 1 := hy.le
  refine ⟨?_, (mem_boundary_iff_of_mk (val_cmk hK).symm).2 hy⟩
  show val (cmk (0, y)) ∈ MobiusBand.seam
  rw [val_cmk hK]; exact ⟨(0, y), ⟨rfl, trivial⟩, rfl⟩

/-- The seam meets the boundary in the two points `[0, -1]` and `[0, 1]`. Ours.
Witness: uncited. -/
theorem cseam_inter_boundary :
    cseam ∩ (𝓗).boundary ClosedBand = {cmk (0, -1), cmk (0, 1)} := by
  ext x
  constructor
  · rintro ⟨⟨q, ⟨hq1, -⟩, hqx⟩, hb⟩
    have h1 := (mem_boundary_iff_of_mk hqx).1 hb
    have hq : q = (0, q.2) := Prod.ext hq1 rfl
    have hx : x = cmk q := ext (by rw [val_cmk h1.le]; exact hqx.symm)
    rcases (abs_eq zero_le_one).1 h1 with h | h
    · right; rw [mem_singleton_iff, hx, hq, h]
    · left; rw [hx, hq, h]
  · rintro (rfl | h)
    · exact ends_mem (-1) (by norm_num)
    · rw [mem_singleton_iff] at h; rw [h]; exact ends_mem 1 (by norm_num)

/-- The two ends of the seam are distinct points. Ours. Witness: uncited. -/
theorem cmk_ends_ne : cmk (0, -1) ≠ cmk (0, 1) := by
  intro h
  have h' : mk (0, -1) = mk (0, 1) := by
    rw [← val_cmk (p := (0, -1)) (by norm_num), ← val_cmk (p := (0, 1)) (by norm_num), h]
  obtain ⟨n, hn⟩ := mk_eq_mk.1 h'
  have h1 : (0 : ℝ) = 0 + n := congrArg Prod.fst hn
  have hn0 : n = 0 := by exact_mod_cast (by linarith : (n : ℝ) = 0)
  have h2 : (1 : ℝ) = (-1) ^ n * -1 := congrArg Prod.snd hn
  rw [hn0, zpow_zero] at h2
  norm_num at h2

/-- The sign of the lower-edge chart is `1`. Ours. Witness: uncited. -/
theorem sg_true : sg true = 1 := if_pos rfl

/-- The sign of the upper-edge chart is `-1`. Ours. Witness: uncited. -/
theorem sg_false : sg false = -1 := if_neg Bool.false_ne_true

/-- `rho b' k b = rho b' k true * σ`, `σ` the sign of `b`. Ours. Witness: uncited. -/
theorem rho_eq_mul (b' : Bool) (k : ℤ) (b : Bool) : rho b' k b = rho b' k true * sg b := by
  unfold rho
  rw [sg_true, mul_one]

/-- A transition sign is not `0`. Ours. Witness: uncited. -/
theorem rho_ne_zero (b' : Bool) (k : ℤ) (b : Bool) : rho b' k b ≠ 0 := by
  rcases rho_cases b' k b with h | h <;> rw [h] <;> norm_num

/-- Lowering the deck index by one negates the transition sign. Ours. Witness: uncited. -/
theorem rho_sub_one (b' : Bool) (k : ℤ) (b : Bool) : rho b' (k - 1) b = -rho b' k b := by
  unfold rho
  rw [zpow_sub₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]
  ring

/-- `ori (-r) = -ori r` for `r ≠ 0`. Ours. Witness: uncited. -/
theorem ori_neg {r : ℝ} (hr : r ≠ 0) : ori (-r) = -ori r := by
  unfold ori
  rcases lt_or_gt_of_ne hr with h | h
  · rw [if_pos (neg_pos.2 h), if_neg (not_lt.2 h.le)]
    exact (neg_neg O₀).symm
  · rw [if_neg (not_lt.2 (neg_nonpos.2 h.le)), if_pos h]

/-- An orientation of the plane is `-O` iff it is not `O`. Ours. Witness: uncited. -/
theorem orient_eq_neg_iff (o O : Orientation ℝ E2 (Fin (finrank ℝ E2))) :
    o = -O ↔ ¬ o = O := by
  refine ⟨fun h h' => Module.Ray.ne_neg_self O (h'.symm.trans h), fun h => ?_⟩
  exact (Orientation.eq_or_eq_neg o O (Fintype.card_fin _)).resolve_left h

/-- Three orientations `o`, `φ`, `β` of the plane: `o = φ` iff `β = o` and `φ = β` are both true
or both false. Ours. Witness: uncited. -/
theorem orient_eq_iff_iff (o φ β : Orientation ℝ E2 (Fin (finrank ℝ E2))) :
    o = φ ↔ (β = o ↔ φ = β) := by
  by_cases h : β = o
  · subst h; exact ⟨fun h' => iff_of_true rfl h'.symm, fun h' => (h'.1 rfl).symm⟩
  · have hβ : β = -o := (orient_eq_neg_iff β o).2 h
    subst hβ
    rw [iff_false_intro h, false_iff, orient_eq_neg_iff, not_not, eq_comm]

/-- For `r ≠ 0`: `o = ori r` iff `o = ori (r σ)` holds exactly when `σ = 1` (`b = true`). Ours.
Witness: uncited. -/
theorem orient_eq_ori_iff (o : Orientation ℝ E2 (Fin (finrank ℝ E2))) {r : ℝ} (hr : r ≠ 0)
    (b : Bool) : o = ori r ↔ (o = ori (r * sg b) ↔ b = true) := by
  cases b
  · rw [sg_false, mul_neg_one, ori_neg hr, orient_eq_neg_iff]
    exact ⟨fun h => ⟨fun h' => absurd h h', fun h' => absurd h' Bool.false_ne_true⟩,
      fun h => by_contra fun h' => Bool.false_ne_true (h.1 h')⟩
  · rw [sg_true, mul_one]
    exact ⟨fun h => iff_of_true h rfl, fun h => h.2 rfl⟩

/-- Near a point `x₀` of the source of `cchart a b`, the frame of `cchart a b` read in the tangent
trivialization at `x₀` is the constant `Lm (rho (tb x₀) m b)`. Ours. Witness: uncited. -/
theorem eventually_triv_cframe (a : ℝ) (b : Bool) {x₀ : ClosedBand}
    (hx₀ : x₀ ∈ (cchart a b).source) :
    ∃ m : ℤ, ∀ᶠ x in 𝓝 x₀, ∀ w : E2,
      (trivializationAt E2 (TangentSpace 𝓗) x₀ (cframe a b w x)).2 = Lm (rho (tb x₀) m b) w := by
  have hm₀ : mk (chart a (val x₀)) = val x₀ := (chart a).left_inv hx₀.1
  obtain ⟨m, -, hev⟩ := eventually_chart_mk (ta x₀) (p := chart a (val x₀))
    (by rw [hm₀]; exact (mem_chartOf_source x₀).1)
  have hc : ContinuousAt (fun x => chart a (val x)) x₀ :=
    ((chart a).continuousAt hx₀.1).comp continuous_val.continuousAt
  refine ⟨m, ?_⟩
  filter_upwards [(cchart a b).open_source.mem_nhds hx₀, hc.preimage_mem_nhds hev,
    (chartAt H2 x₀).open_source.mem_nhds (mem_chart_source _ x₀)] with x hx hx' hx₀' w
  obtain ⟨k, hk⟩ := exists_index a hx.1
  have hmx : mk (chart a (val x)) = val x := (chart a).left_inv hx.1
  have hxo : mk (chart (ta x) (val x)) = val x := (chart (ta x)).left_inv (mem_chartOf_source x).1
  obtain ⟨j, hj⟩ : ∃ j : ℤ, chart (ta x₀) (val x) = deck j (chart (ta x) (val x)) := by
    obtain ⟨j, hj, -⟩ := eventually_chart_mk (ta x₀) (p := chart (ta x) (val x))
      (by rw [hxo]; exact hx₀'.1)
    exact ⟨j, by rw [← hj, hxo]⟩
  have hjk : k + j = m := by
    refine deck_inj (p := chart a (val x)) ?_
    rw [← deck_deck, ← hk, ← hj]
    have := hx'
    simp only [mem_preimage] at this
    rw [← this, hmx]
  have hsrc : x ∈ (cchart (ta x₀) (tb x₀)).source := hx₀'
  change fderivWithin ℝ
    (𝓗 ∘ ((cchart (ta x) (tb x)).symm ≫ₕ cchart (ta x₀) (tb x₀)) ∘ (𝓗).symm) (range 𝓗)
    (𝓗 (cchart (ta x) (tb x) x)) (cframe a b w x).2 = Lm (rho (tb x₀) m b) w
  rw [fderivWithin_transition (ta x) (ta x₀) (tb x) (tb x₀) (mem_chartOf_source x) hsrc j hj,
    cframe_eq a b w hx k hk, Lm_Lm, rho_mul, hjk]

/-- Near a point `x₀` of the source of `cchart a b`, a continuous frame `v` (a basis at each point
of `U`) is positive for the orientation of the frame of `cchart a b` everywhere or nowhere: their
determinant, read in the tangent trivialization at `x₀`, is continuous at `x₀` and not `0`
there. Ours. Witness: uncited. -/
theorem cframe_sign_const (a : ℝ) (b : Bool) {x₀ : ClosedBand} (hx₀ : x₀ ∈ (cchart a b).source)
    {U : Set ClosedBand} (hU : U ∈ 𝓝 x₀)
    (v : Fin (finrank ℝ E2) → ClosedBand → TangentBundle 𝓗 ClosedBand)
    (hv : ∀ i, ContinuousOn (v i) U)
    (hb : ∀ x ∈ U, ∃ e : Basis (Fin (finrank ℝ E2)) ℝ (TangentSpace 𝓗 x),
      ∀ i, (v i x).proj = x ∧ e i = (v i x).2) :
    ∃ t : Prop, ∀ᶠ x in 𝓝 x₀,
      ∀ e f : Basis (Fin (finrank ℝ E2)) ℝ (TangentSpace 𝓗 x),
        (∀ i, e i = (v i x).2) → (∀ i, f i = (cframe a b (eB i) x).2) →
        (f.orientation = e.orientation ↔ t) := by
  obtain ⟨m, hm⟩ := eventually_triv_cframe a b hx₀
  set T := trivializationAt E2 (TangentSpace 𝓗) x₀ with hT
  set B₀ := ebas (rho (tb x₀) m b) with hB₀
  let g : ClosedBand → ℝ := fun x => B₀.det fun i => (T (v i x)).2
  have hproj : ∀ x ∈ U, ∀ i, (v i x).proj = x := fun x hx i => by
    obtain ⟨e, he⟩ := hb x hx; exact (he i).1
  have hx₀T : x₀ ∈ T.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have hx₀U : x₀ ∈ U := mem_of_mem_nhds hU
  have key : ∀ᶠ x in 𝓝 x₀, ∀ e f : Basis (Fin (finrank ℝ E2)) ℝ (TangentSpace 𝓗 x),
      (∀ i, e i = (v i x).2) → (∀ i, f i = (cframe a b (eB i) x).2) → f.det e = g x := by
    filter_upwards [hU, hm, T.open_baseSet.mem_nhds hx₀T] with x hxU hxm hxT e f he hf
    let L := T.linearEquivAt ℝ x hxT
    have hL : ∀ z : TangentBundle 𝓗 ClosedBand, z.proj = x → (T z).2 = L z.2 := by
      rintro ⟨y, u⟩ rfl; rfl
    have hmap : f.map L = B₀ := Basis.eq_of_apply_eq fun i => by
      rw [Basis.map_apply, hf i, ← hL _ rfl, hxm]
      exact (ebas_apply (rho_cases _ _ _) i).symm
    have h1 : f.det e = (f.map L).det (L ∘ e) := by
      rw [Basis.det_map]
      congr 1
      funext i
      exact (L.symm_apply_apply (e i)).symm
    rw [h1, hmap]
    show B₀.det (L ∘ e) = B₀.det fun i => (T (v i x)).2
    congr 1
    funext i
    change L (e i) = (T (v i x)).2
    rw [he i, hL (v i x) (hproj x hxU i)]
  have hdet : Continuous fun w : Fin (finrank ℝ E2) → E2 => B₀.det w := by
    have h : (fun w => B₀.det w) = fun w => (B₀.toMatrix w).det := funext fun w => B₀.det_apply w
    rw [h]
    exact Continuous.matrix_det (continuous_matrix fun i j =>
      (LinearMap.continuous_of_finiteDimensional (B₀.coord i)).comp (continuous_apply j))
  have hg : ContinuousAt g x₀ := by
    show ContinuousAt (fun x => B₀.det fun i => (T (v i x)).2) x₀
    refine hdet.continuousAt.comp (f := fun x i => (T (v i x)).2) (continuousAt_pi.2 fun i => ?_)
    have hTc : ContinuousAt T (v i x₀) := T.continuousOn.continuousAt
      (T.open_source.mem_nhds (T.mem_source.2 (by rw [hproj x₀ hx₀U i]; exact hx₀T)))
    exact continuous_snd.continuousAt.comp (hTc.comp ((hv i).continuousAt hU))
  have hg0 : g x₀ ≠ 0 := by
    obtain ⟨e, he⟩ := hb x₀ hx₀U
    obtain ⟨-, -, f, hf, -⟩ := cframe_basis a b hx₀
    rw [← key.self_of_nhds e f (fun i => (he i).2) (fun i => (hf i).2)]
    exact (f.isUnit_det e).ne_zero
  have hsign : ∀ᶠ x in 𝓝 x₀, (0 < g x ↔ 0 < g x₀) := by
    rcases lt_or_gt_of_ne hg0 with h | h
    · filter_upwards [hg.eventually (gt_mem_nhds h)] with x hx
      exact iff_of_false (not_lt.2 hx.le) (not_lt.2 h.le)
    · filter_upwards [hg.eventually (lt_mem_nhds h)] with x hx
      exact iff_of_true hx h
  refine ⟨0 < g x₀, ?_⟩
  filter_upwards [key, hsign] with x hk hs e f he hf
  rw [Basis.orientation_eq_iff_det_pos, hk e f he hf]
  exact hs

/-- For an orientation `o` of every tangent plane, `AgreesC o p`: at `cmk p`, `o` is the
orientation of the frame of the lower-edge strip chart through `(p.1, clamp p.2)`, read in the
chart at `cmk p`, i.e. `ori (rho (tb (cmk p)) k true)`, `k` the deck index from
`(p.1, clamp p.2)` to the chosen representative. Ours. Witness: uncited. -/
def AgreesC (o : ∀ x : ClosedBand, Orientation ℝ (TangentSpace 𝓗 x) (Fin (finrank ℝ E2)))
    (p : ℝ × ℝ) : Prop :=
  ∀ k : ℤ, Quotient.out (val (cmk p)) = deck k (p.1, clamp p.2) →
    o (cmk p) = ori (rho (tb (cmk p)) k true)

/-- `AgreesC` at one deck index `k`. Ours. Witness: uncited. -/
theorem agreesC_iff (o : ∀ x : ClosedBand, Orientation ℝ (TangentSpace 𝓗 x) (Fin (finrank ℝ E2)))
    (p : ℝ × ℝ) (k : ℤ) (hk : Quotient.out (val (cmk p)) = deck k (p.1, clamp p.2)) :
    AgreesC o p ↔ o (cmk p) = ori (rho (tb (cmk p)) k true) := by
  refine ⟨fun h => h k hk, fun h j hj => ?_⟩
  rw [deck_inj (hj.symm.trans hk)]
  exact h

/-- The deck transformation `(t, y) ↦ (t + 1, -y)` reverses the comparison: for `|p.2| ≤ 1`,
`AgreesC o (deck 1 p)` iff not `AgreesC o p` (the same point, one deck index less). Ours.
Witness: uncited. -/
theorem agreesC_deck_one
    (o : ∀ x : ClosedBand, Orientation ℝ (TangentSpace 𝓗 x) (Fin (finrank ℝ E2)))
    {p : ℝ × ℝ} (hp : |p.2| ≤ 1) : AgreesC o (deck 1 p) ↔ ¬ AgreesC o p := by
  have hp' : |(deck 1 p).2| ≤ 1 := by rw [abs_deck_snd]; exact hp
  have hx : cmk (deck 1 p) = cmk p :=
    ext (by rw [val_cmk hp', val_cmk hp]; exact (mk_eq_mk.2 ⟨1, rfl⟩).symm)
  have hq : (p.1, clamp p.2) = p := Prod.ext rfl (clamp_of_abs_le hp)
  have hq' : ((deck 1 p).1, clamp (deck 1 p).2) = deck 1 p := Prod.ext rfl (clamp_of_abs_le hp')
  obtain ⟨k, hk⟩ := mk_eq_mk.1 ((val_cmk hp).symm.trans (Quotient.out_eq (val (cmk p))).symm)
  have hk0 : Quotient.out (val (cmk p)) = deck k (p.1, clamp p.2) := by rw [hq]; exact hk
  have hk1 : Quotient.out (val (cmk (deck 1 p))) =
      deck (k - 1) ((deck 1 p).1, clamp (deck 1 p).2) := by
    rw [hq', deck_deck, hx, hk]
    congr 1
    ring
  rw [agreesC_iff o _ _ hk1, agreesC_iff o _ _ hk0, hx, rho_sub_one,
    ori_neg (rho_ne_zero _ _ _)]
  exact orient_eq_neg_iff _ _

/-- If `o` is continuous in the sense of `exists_frame` (near every point a continuous frame is
positive for `o` everywhere or nowhere), then `AgreesC o p` is locally constant in `p`: near
`p₀`, the frame from the hypothesis and the frame of the strip chart at `p₀.1` keep one relative
sign. Ours. Witness: uncited. -/
theorem eventually_agreesC
    (o : ∀ x : ClosedBand, Orientation ℝ (TangentSpace 𝓗 x) (Fin (finrank ℝ E2)))
    (hfr : ∀ x₀ : ClosedBand, ∃ U ∈ 𝓝 x₀,
      ∃ v : Fin (finrank ℝ E2) → ClosedBand → TangentBundle 𝓗 ClosedBand,
        (∀ i, ContinuousOn (v i) U) ∧ ∃ s : Bool, ∀ x (_hx : x ∈ U),
          ∃ e : Basis (Fin (finrank ℝ E2)) ℝ (TangentSpace 𝓗 x),
            (∀ i, (v i x).proj = x ∧ e i = (v i x).2) ∧ (e.orientation = o x ↔ s))
    (p₀ : ℝ × ℝ) : ∀ᶠ p in 𝓝 p₀, (AgreesC o p ↔ AgreesC o p₀) := by
  have hqc : Continuous fun p : ℝ × ℝ => (p.1, clamp p.2) :=
    continuous_fst.prodMk (continuous_const.max (continuous_const.min continuous_snd))
  have hs₀ : (p₀.1, clamp p₀.2) ∈ strip p₀.1 :=
    ⟨⟨show p₀.1 - 1/2 < p₀.1 by linarith, show p₀.1 < p₀.1 + 1/2 by linarith⟩, trivial⟩
  have hsg : sg (decide (clamp p₀.2 ≤ 0)) * clamp p₀.2 < 1 := by
    by_cases h : clamp p₀.2 ≤ 0
    · simp only [h, decide_true, sg, if_true, one_mul]; linarith
    · simp only [h, decide_false, sg, Bool.false_eq_true, if_false]; linarith
  have hx₀ : cmk p₀ ∈ (cchart p₀.1 (decide (clamp p₀.2 ≤ 0))).source :=
    ⟨⟨_, hs₀, rfl⟩, by
      show sg (decide (clamp p₀.2 ≤ 0)) * (chart p₀.1 (mk (p₀.1, clamp p₀.2))).2 < 1
      rw [chart_mk _ hs₀]; exact hsg⟩
  obtain ⟨U, hU, v, hv, s, hb⟩ := hfr (cmk p₀)
  obtain ⟨t, ht⟩ := cframe_sign_const p₀.1 (decide (clamp p₀.2 ≤ 0)) hx₀ hU v hv
    fun x hx => by obtain ⟨e, he, -⟩ := hb x hx; exact ⟨e, he⟩
  have key : ∀ p : ℝ × ℝ, (p.1, clamp p.2) ∈ strip p₀.1 →
      cmk p ∈ (cchart p₀.1 (decide (clamp p₀.2 ≤ 0))).source → cmk p ∈ U →
      (∀ e f : Basis (Fin (finrank ℝ E2)) ℝ (TangentSpace 𝓗 (cmk p)),
        (∀ i, e i = (v i (cmk p)).2) →
        (∀ i, f i = (cframe p₀.1 (decide (clamp p₀.2 ≤ 0)) (eB i) (cmk p)).2) →
        (f.orientation = e.orientation ↔ t)) →
      (AgreesC o p ↔ ((s = true ↔ t) ↔ decide (clamp p₀.2 ≤ 0) = true)) := by
    intro p hp hpx hpU hpt
    obtain ⟨k, hk, f, hf, hfo⟩ := cframe_basis p₀.1 (decide (clamp p₀.2 ≤ 0)) hpx
    have hk' := (chart_out (val (cmk p))).symm.trans hk
    rw [show chart p₀.1 (val (cmk p)) = (p.1, clamp p.2) from chart_mk _ hp] at hk'
    rw [agreesC_iff o p k hk']
    obtain ⟨e, he, heo⟩ := hb (cmk p) hpU
    have h1 : o (cmk p) = f.orientation ↔ (s = true ↔ t) :=
      (orient_eq_iff_iff _ _ e.orientation).trans
        (iff_congr heo (hpt e f (fun i => (he i).2) (fun i => (hf i).2)))
    have h2 : o (cmk p) = ori (rho (tb (cmk p)) k (decide (clamp p₀.2 ≤ 0))) ↔
        (s = true ↔ t) :=
      ⟨fun h => h1.1 (h.trans hfo.symm), fun h => (h1.2 h).trans hfo⟩
    have hR : ori (rho (tb (cmk p)) k true * sg (decide (clamp p₀.2 ≤ 0))) =
        ori (rho (tb (cmk p)) k (decide (clamp p₀.2 ≤ 0))) := by
      rw [← rho_eq_mul]
    exact (orient_eq_ori_iff (o (cmk p)) (rho_ne_zero _ _ _) _).trans
      (iff_congr ⟨fun h => h2.1 (h.trans hR), fun h => (h2.2 h).trans hR.symm⟩ Iff.rfl)
  have hev : ∀ᶠ p in 𝓝 p₀, (p.1, clamp p.2) ∈ strip p₀.1 ∧
      cmk p ∈ (cchart p₀.1 (decide (clamp p₀.2 ≤ 0))).source ∧ cmk p ∈ U ∧
      (∀ e f : Basis (Fin (finrank ℝ E2)) ℝ (TangentSpace 𝓗 (cmk p)),
        (∀ i, e i = (v i (cmk p)).2) →
        (∀ i, f i = (cframe p₀.1 (decide (clamp p₀.2 ≤ 0)) (eB i) (cmk p)).2) →
        (f.orientation = e.orientation ↔ t)) := by
    filter_upwards [hqc.continuousAt.preimage_mem_nhds ((isOpen_strip _).mem_nhds hs₀),
      continuous_cmk.continuousAt.preimage_mem_nhds ((cchart _ _).open_source.mem_nhds hx₀),
      continuous_cmk.continuousAt.preimage_mem_nhds hU, continuous_cmk.continuousAt.eventually ht]
      with p h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  have hk₀ := hev.self_of_nhds
  filter_upwards [hev] with p hp
  exact (key p hp.1 hp.2.1 hp.2.2.1 hp.2.2.2).trans
    (key p₀ hk₀.1 hk₀.2.1 hk₀.2.2.1 hk₀.2.2.2).symm

/-- The closed band is one-sided: no orientation `o` of every tangent plane is continuous in the
sense of the field `exists_frame` (near every point a continuous frame is positive for `o`
everywhere or nowhere). `AgreesC o p` is locally constant on the connected plane `ℝ × ℝ`, hence
constant, while `deck 1` negates it at `(0, 0)`. Ours. Witness: uncited. -/
theorem not_exists_continuous_orientation
    (o : ∀ x : ClosedBand, Orientation ℝ (TangentSpace 𝓗 x) (Fin (finrank ℝ E2)))
    (hfr : ∀ x₀ : ClosedBand, ∃ U ∈ 𝓝 x₀,
      ∃ v : Fin (finrank ℝ E2) → ClosedBand → TangentBundle 𝓗 ClosedBand,
        (∀ i, ContinuousOn (v i) U) ∧ ∃ s : Bool, ∀ x (_hx : x ∈ U),
          ∃ e : Basis (Fin (finrank ℝ E2)) ℝ (TangentSpace 𝓗 x),
            (∀ i, (v i x).proj = x ∧ e i = (v i x).2) ∧ (e.orientation = o x ↔ s)) :
    False := by
  set A : Set (ℝ × ℝ) := {p | AgreesC o p} with hA
  have hev : ∀ p₀, ∀ᶠ p in 𝓝 p₀, (p ∈ A ↔ p₀ ∈ A) := eventually_agreesC o hfr
  have hAo : IsOpen A := isOpen_iff_mem_nhds.2 fun p₀ h => (hev p₀).mono fun _ hp => hp.2 h
  have hAc : IsClosed A := isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun p₀ h =>
    (hev p₀).mono fun _ hp h' => h (hp.1 h'))
  have h2 : deck 1 (0, 0) ∈ A ↔ (0, 0) ∉ A := agreesC_deck_one o (p := (0, 0)) (by norm_num)
  rcases isClopen_iff.1 ⟨hAc, hAo⟩ with h | h
  · rw [h] at h2; exact notMem_empty _ (h2.2 (notMem_empty _))
  · rw [h] at h2; exact h2.1 (mem_univ _) (mem_univ _)

end Canon.Models.ClosedMobiusBand
