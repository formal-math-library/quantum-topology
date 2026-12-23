/-
A family of surfaces slowed down at the ends and moved horizontally by a small polynomial map.
-/
import Canon.Lemmas.SurfaceKnot.Genericity
import Canon.Lemmas.SurfaceKnot.Perturb.Jets
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Small horizontal perturbations of a family of surfaces

A family with an ambient isotopy is first slowed down, so as to rest near the ends of the unit
interval, and then composed with the maps `y ↦ y + w(t) ρ(y) p(t, y)` of four-space, where `p` is
a horizontal polynomial map, `ρ` a cut-off and the weight `w` is non-zero only away from the ends.
For small `p` these are diffeomorphisms, so that the result is again a family with an ambient
isotopy.

* `SurfaceKnot.Family.perturbed`, `SurfaceKnot.Family.Ambient.perturbed`: the result.
* `SurfaceKnot.Family.eventually_isSmall`: small coefficients give diffeomorphisms.
* `SurfaceKnot.Family.shadow_perturbed`: the perturbed projection.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff NNReal

-- the space of jets is a product of spaces of iterated linear maps
set_option maxSynthPendingDepth 3

namespace SurfaceKnot

/-- The slowed time: zero up to `1/4` and one from `3/4` on. -/
def timeTrack (t : ℝ) : ℝ := Real.smoothTransition (2 * t - 1 / 2)

theorem contDiff_timeTrack : ContDiff ℝ ∞ timeTrack :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem timeTrack_mem (t : ℝ) : timeTrack t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem timeTrack_zero : timeTrack 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)

theorem timeTrack_one : timeTrack 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)

/-- The weight of the perturbation: non-zero exactly between `1/8` and `7/8`. -/
def pertWeight (t : ℝ) : ℝ :=
  Real.smoothTransition (8 * t - 1) * Real.smoothTransition (7 - 8 * t)

theorem contDiff_pertWeight : ContDiff ℝ ∞ pertWeight :=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))

/-- Where the weight is zero the slowed time is zero or one. -/
theorem timeTrack_of_pertWeight_eq_zero {t : ℝ} (h : pertWeight t = 0) :
    timeTrack t = 0 ∨ timeTrack t = 1 := by
  rcases mul_eq_zero.1 h with h | h <;> rw [Real.smoothTransition.zero_iff_nonpos] at h
  · exact Or.inl (Real.smoothTransition.zero_of_nonpos (by linarith))
  · exact Or.inr (Real.smoothTransition.one_of_one_le (by linarith))

theorem pertWeight_zero : pertWeight 0 = 0 := by
  rw [pertWeight, Real.smoothTransition.zero_of_nonpos (by norm_num), zero_mul]

theorem pertWeight_one : pertWeight 1 = 0 := by
  rw [pertWeight, Real.smoothTransition.zero_of_nonpos (show (7 : ℝ) - 8 * 1 ≤ 0 by norm_num),
    mul_zero]

/-- Where the weight is not zero the time lies in the unit interval. -/
theorem mem_Icc_of_pertWeight_ne_zero {t : ℝ} (h : pertWeight t ≠ 0) : t ∈ Icc (0 : ℝ) 1 := by
  have h1 : ¬ 8 * t - 1 ≤ 0 := fun h' =>
    left_ne_zero_of_mul h (Real.smoothTransition.zero_of_nonpos h')
  have h2 : ¬ 7 - 8 * t ≤ 0 := fun h' =>
    right_ne_zero_of_mul h (Real.smoothTransition.zero_of_nonpos h')
  constructor <;> linarith

/-- The point of four-space over a point of three-space at height zero, as a linear map. -/
def flatLift : E3 →L[ℝ] E4 :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (Fin.snoc (fun j => EuclideanSpace.proj j) 0))

@[simp] theorem proj_flatLift (x : E3) : proj (flatLift x) = x := by
  ext i
  simp [flatLift]

@[simp] theorem height_flatLift (x : E3) : lastCoord (flatLift x) = 0 := by
  show (Fin.snoc (α := fun _ : Fin 4 => E3 →L[ℝ] ℝ) (fun j => EuclideanSpace.proj j) 0)
    (Fin.last 3) x = 0
  rw [Fin.snoc_last]
  rfl

/-- The coordinates of a point of space-time. -/
def timeSpace : ℝ × E4 →L[ℝ] Fin 5 → ℝ :=
  ContinuousLinearMap.pi (Fin.cons (ContinuousLinearMap.fst ℝ ℝ E4)
    fun j => (EuclideanSpace.proj j).comp (ContinuousLinearMap.snd ℝ ℝ E4))

theorem injective_timeSpace : Function.Injective timeSpace := by
  refine (injective_iff_map_eq_zero timeSpace).2 fun p hp => ?_
  have h0 := congrFun hp 0
  simp only [timeSpace, ContinuousLinearMap.pi_apply, Fin.cons_zero] at h0
  refine Prod.ext h0 (WithLp.ofLp_injective 2 (funext fun j => ?_))
  have := congrFun hp j.succ
  simpa [timeSpace] using this

/-- The horizontal displacement of four-space with given coefficients at a time. -/
def shift (ρ : ContDiffBump (0 : E4)) (c : Coeff) (p : ℝ × E4) : E4 :=
  (pertWeight p.1 * ρ p.2) • flatLift (toE3 (GenericProjection.polyMap c (timeSpace p)))

theorem contDiff_shift (ρ : ContDiffBump (0 : E4)) (c : Coeff) : ContDiff ℝ ∞ (shift ρ c) := by
  have h1 : ContDiff ℝ ∞ (GenericProjection.polyMap c ∘ timeSpace) :=
    (GenericProjection.contDiff_polyMap_apply c).comp timeSpace.contDiff
  have h2 : ContDiff ℝ ∞ fun p : ℝ × E4 => pertWeight p.1 * ρ p.2 :=
    (contDiff_pertWeight.comp contDiff_fst).mul (ρ.contDiff.comp contDiff_snd)
  have h3 : ContDiff ℝ ∞ ((flatLift.comp toE3) ∘ (GenericProjection.polyMap c ∘ timeSpace)) :=
    ContDiff.comp (g := flatLift.comp toE3) (flatLift.comp toE3).contDiff h1
  refine contDiff_iff_contDiffAt.2 fun p => ((h2.smul h3).contDiffAt).congr_of_eventuallyEq
    (.of_forall fun q => ?_)
  simp only [shift, Pi.smul_apply', Function.comp_apply, ContinuousLinearMap.comp_apply]

theorem shift_add (ρ : ContDiffBump (0 : E4)) (c c' : Coeff) (p : ℝ × E4) :
    shift ρ (c + c') p = shift ρ c p + shift ρ c' p := by
  simp [shift, GenericProjection.polyMap_add, smul_add]

theorem shift_smul (ρ : ContDiffBump (0 : E4)) (r : ℝ) (c : Coeff) (p : ℝ × E4) :
    shift ρ (r • c) p = r • shift ρ c p := by
  simp [shift, GenericProjection.polyMap_smul, smul_comm r]

theorem shift_of_weight_eq_zero (ρ : ContDiffBump (0 : E4)) (c : Coeff) {t : ℝ}
    (h : pertWeight t = 0) (y : E4) : shift ρ c (t, y) = 0 := by
  simp [shift, h]

/-- The displacement is Lipschitz. -/
theorem exists_lipschitz_shift (ρ : ContDiffBump (0 : E4)) (c : Coeff) :
    ∃ K : ℝ≥0, LipschitzWith K (shift ρ c) := by
  have hsupp : HasCompactSupport (shift ρ c) := by
    refine HasCompactSupport.intro ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_closedBall (0 : E4) ρ.rOut)) fun p hp => ?_
    rcases eq_or_ne (pertWeight p.1) 0 with h | h
    · exact shift_of_weight_eq_zero ρ c h p.2
    · have : p.2 ∉ Metric.closedBall (0 : E4) ρ.rOut := fun h' =>
        hp ⟨mem_Icc_of_pertWeight_ne_zero h, h'⟩
      rw [Metric.mem_closedBall, not_le] at this
      simp [shift, ρ.zero_of_le_dist this.le]
  obtain ⟨C, hC⟩ := Continuous.bounded_above_of_compact_support
    ((contDiff_shift ρ c).continuous_fderiv (by simp)) (hsupp.fderiv ℝ)
  exact ⟨C.toNNReal, lipschitzWith_of_nnnorm_fderiv_le
    ((contDiff_shift ρ c).differentiable (by simp)) fun x => by
      rw [← NNReal.coe_le_coe, coe_nnnorm]
      exact (hC x).trans (Real.le_coe_toNNReal C)⟩

/-- Coefficients whose displacement has Lipschitz constant one half at each time. -/
def IsSmall (ρ : ContDiffBump (0 : E4)) (c : Coeff) : Prop :=
  ∀ t, LipschitzWith (1 / 2) fun y => shift ρ c (t, y)

/-- Small coefficients are small. -/
theorem eventually_isSmall (ρ : ContDiffBump (0 : E4)) : ∀ᶠ c in 𝓝 (0 : Coeff), IsSmall ρ c := by
  let b := Module.finBasis ℝ Coeff
  choose K hK using fun i => exists_lipschitz_shift ρ (b i)
  let L : Coeff → ℝ := fun c => ∑ i, |b.repr c i| * K i
  have hL : Continuous L := by
    refine continuous_finsetSum _ fun i _ => ((Continuous.abs ?_).mul continuous_const)
    exact (LinearMap.continuous_of_finiteDimensional (b.coord i))
  filter_upwards [hL.continuousAt.eventually (Iio_mem_nhds (show L 0 < 1 / 2 by simp [L]))]
    with c hc t
  refine LipschitzWith.of_dist_le_mul fun y y' => ?_
  have hsum : ∀ p, shift ρ c p = ∑ i, b.repr c i • shift ρ (b i) p := fun p => by
    let S : Coeff →ₗ[ℝ] E4 :=
      { toFun := fun c => shift ρ c p
        map_add' := fun a a' => shift_add ρ a a' p
        map_smul' := fun r a => shift_smul ρ r a p }
    have := congrArg S (b.sum_repr c).symm
    rw [map_sum] at this
    simpa only [map_smul, S, LinearMap.coe_mk, AddHom.coe_mk] using this
  have hb : ∀ i, ‖b.repr c i • shift ρ (b i) (t, y) - b.repr c i • shift ρ (b i) (t, y')‖ ≤
      |b.repr c i| * K i * dist y y' := fun i => by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc, ← dist_eq_norm]
    refine mul_le_mul_of_nonneg_left (((hK i).dist_le_mul _ _).trans_eq ?_) (abs_nonneg _)
    rw [dist_prod_same_left]
  calc dist (shift ρ c (t, y)) (shift ρ c (t, y'))
      = ‖∑ i, (b.repr c i • shift ρ (b i) (t, y) - b.repr c i • shift ρ (b i) (t, y'))‖ := by
        rw [dist_eq_norm, Finset.sum_sub_distrib, ← hsum, ← hsum]
    _ ≤ ∑ i, |b.repr c i| * K i * dist y y' := (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun i _ => hb i)
    _ = L c * dist y y' := (Finset.sum_mul _ _ _).symm
    _ ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist y y' := by
        refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
        simpa using hc.le

namespace IsSmall

variable {ρ : ContDiffBump (0 : E4)} {c : Coeff}

/-- The displaced identity expands distances by at least one half. -/
theorem dist_le (h : IsSmall ρ c) (t : ℝ) (y y' : E4) :
    dist y y' ≤ 2 * dist (y + shift ρ c (t, y)) (y' + shift ρ c (t, y')) := by
  have h1 := (h t).dist_le_mul y y'
  rw [dist_eq_norm, dist_eq_norm] at h1 ⊢
  push_cast at h1
  have h2 : y - y' = (y + shift ρ c (t, y) - (y' + shift ρ c (t, y'))) -
      (shift ρ c (t, y) - shift ρ c (t, y')) := by abel
  have h3 := norm_sub_le (y + shift ρ c (t, y) - (y' + shift ρ c (t, y')))
    (shift ρ c (t, y) - shift ρ c (t, y'))
  rw [← h2] at h3
  linarith

theorem bijective (h : IsSmall ρ c) (t : ℝ) :
    Function.Bijective fun y => y + shift ρ c (t, y) := by
  refine ⟨fun y y' hyy' => dist_le_zero.1 ((h.dist_le t y y').trans ?_), fun z => ?_⟩
  · simp only at hyy'
    simp [hyy']
  · have hc : ContractingWith (1 / 2 : ℝ≥0) fun y => z - shift ρ c (t, y) :=
      ⟨by norm_num, LipschitzWith.of_dist_le_mul fun y y' => by
        rw [dist_sub_left]
        exact (h t).dist_le_mul y y'⟩
    refine ⟨hc.fixedPoint, ?_⟩
    have := hc.fixedPoint_isFixedPt
    rw [Function.IsFixedPt] at this
    simp only at this ⊢
    conv_lhs => arg 1; rw [← this]
    abel

/-- The displaced identity as an equivalence. -/
def equiv (h : IsSmall ρ c) (t : ℝ) : E4 ≃ E4 := Equiv.ofBijective _ (h.bijective t)

theorem equiv_apply (h : IsSmall ρ c) (t : ℝ) (y : E4) : h.equiv t y = y + shift ρ c (t, y) := rfl

theorem continuous_equiv (h : IsSmall ρ c) :
    Continuous fun p : ℝ × E4 => h.equiv p.1 p.2 := by
  simp only [equiv_apply]
  exact continuous_snd.add (contDiff_shift ρ c).continuous

theorem continuous_equiv_symm (h : IsSmall ρ c) :
    Continuous fun p : ℝ × E4 => (h.equiv p.1).symm p.2 := by
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  set y₀ := (h.equiv p₀.1).symm p₀.2
  have hy₀ : y₀ + shift ρ c (p₀.1, y₀) = p₀.2 := (h.equiv p₀.1).apply_symm_apply p₀.2
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun p => dist_nonneg) (fun p => ?_)
    (g := fun p => 2 * dist p.2 (y₀ + shift ρ c (p.1, y₀))) ?_)
  · have := h.dist_le p.1 ((h.equiv p.1).symm p.2) y₀
    rwa [show (h.equiv p.1).symm p.2 + shift ρ c (p.1, (h.equiv p.1).symm p.2) = p.2 from
      (h.equiv p.1).apply_symm_apply p.2] at this
  · have hg : Continuous fun p : ℝ × E4 => 2 * dist p.2 (y₀ + shift ρ c (p.1, y₀)) :=
      continuous_const.mul (continuous_snd.dist (continuous_const.add
        ((contDiff_shift ρ c).continuous.comp (continuous_fst.prodMk continuous_const))))
    simpa [hy₀] using hg.tendsto p₀

/-- The displaced identity as a homeomorphism. -/
def homeo (h : IsSmall ρ c) (t : ℝ) : E4 ≃ₜ E4 where
  toEquiv := h.equiv t
  continuous_toFun := by
    have hp : Continuous fun y : E4 => ((t, y) : ℝ × E4) := continuous_const.prodMk continuous_id
    have := h.continuous_equiv.comp hp
    simp only [Function.comp_def] at this
    exact this
  continuous_invFun := by
    have hp : Continuous fun y : E4 => ((t, y) : ℝ × E4) := continuous_const.prodMk continuous_id
    have := h.continuous_equiv_symm.comp hp
    simp only [Function.comp_def] at this
    exact this

/-- The displaced identity is smooth with injective derivative. -/
theorem injective_fderiv (h : IsSmall ρ c) (t : ℝ) (y v : E4)
    (hv : fderiv ℝ (fun y => y + shift ρ c (t, y)) y v = 0) : v = 0 := by
  have hd : DifferentiableAt ℝ (fun y => shift ρ c (t, y)) y :=
    (((contDiff_shift ρ c).differentiable (by simp)).comp
      ((differentiable_const t).prodMk differentiable_id)).differentiableAt
  have hn := norm_fderiv_le_of_lipschitz ℝ (x₀ := y) (h t)
  rw [fderiv_fun_add differentiableAt_fun_id hd, fderiv_fun_id, add_apply,
    ContinuousLinearMap.id_apply, add_eq_zero_iff_eq_neg] at hv
  have h1 := (fderiv ℝ (fun y => shift ρ c (t, y)) y).le_of_opNorm_le hn v
  have h2 : ‖v‖ = ‖fderiv ℝ (fun y => shift ρ c (t, y)) y v‖ := by
    conv_lhs => rw [hv, norm_neg]
  rw [← h2] at h1
  push_cast at h1
  exact norm_le_zero_iff.1 (by linarith [norm_nonneg v])

end IsSmall

namespace Family

variable {M : Type*} [TopologicalSpace M] {A : Atlas M} (e : Family A)
  {ρ : ContDiffBump (0 : E4)} {c : Coeff}

/-- A family slowed down near the ends of the unit interval. -/
def slowed : Family A where
  toFun t := e.toFun (timeTrack t)
  continuous_uncurry := e.continuous_uncurry.comp
    ((contDiff_timeTrack.continuous.comp continuous_fst).prodMk continuous_snd)
  injective _ := e.injective _
  contDiffOn a := (e.contDiffOn a).comp
    ((contDiff_timeTrack.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
    fun _ hp => ⟨trivial, hp.2⟩
  immersion _ := e.immersion _

/-- The family slowed down and displaced. -/
def perturbed (h : IsSmall ρ c) : Family A where
  toFun t a := e.slowed.toFun t a + shift ρ c (t, e.slowed.toFun t a)
  continuous_uncurry := e.slowed.continuous_uncurry.add
    ((contDiff_shift ρ c).continuous.comp (continuous_fst.prodMk e.slowed.continuous_uncurry))
  injective t := (h.bijective t).injective.comp (e.slowed.injective t)
  contDiffOn a := (e.slowed.contDiffOn a).add ((contDiff_shift ρ c).comp_contDiffOn
    (contDiffOn_fst.prodMk (e.slowed.contDiffOn a)))
  immersion t a := by
    set Φ : E4 → E4 := fun y => y + shift ρ c (t, y)
    have hd : DifferentiableAt ℝ (e.slowed.toFun t ∘ (A.chart a).symm) (A.chart a a) :=
      (((e.slowed.contDiffOn a).contDiffAt ((isOpen_univ.prod (A.chart a).open_target).mem_nhds
        (x := (t, A.chart a a)) ⟨trivial, (A.chart a).map_source (A.mem_source a)⟩)
          ).differentiableAt (by simp)).comp _
            ((differentiableAt_const t).prodMk differentiableAt_id)
    have hΦ : Differentiable ℝ Φ := differentiable_id.add
      (((contDiff_shift ρ c).differentiable (by simp)).comp
        ((differentiable_const t).prodMk differentiable_id))
    have heq : A.tangent (fun b => Φ (e.slowed.toFun t b)) a =
        fun i => fderiv ℝ Φ (e.slowed.toFun t a) (A.tangent (e.slowed.toFun t) a i) := by
      funext i
      rw [Atlas.tangent, show (fun b => Φ (e.slowed.toFun t b)) ∘ (A.chart a).symm =
        Φ ∘ (e.slowed.toFun t ∘ (A.chart a).symm) from rfl, fderiv_comp _ hΦ.differentiableAt hd]
      simp [Atlas.tangent, (A.chart a).left_inv (A.mem_source a)]
    change LinearIndependent ℝ (A.tangent (fun b => Φ (e.slowed.toFun t b)) a)
    rw [heq]
    exact (e.slowed.immersion t a).map' (fderiv ℝ Φ (e.slowed.toFun t a)).toLinearMap
      (LinearMap.ker_eq_bot'.2 fun v hv => h.injective_fderiv t _ v hv)

/-- The ambient isotopy of the perturbed family. -/
def Ambient.perturbed {e : Family A} (H : e.Ambient) (h : IsSmall ρ c) :
    (e.perturbed h).Ambient where
  toHomeo t := (H.toHomeo (timeTrack t)).trans
    (h.homeo t)
  continuous_uncurry := by
    have h1 : Continuous fun p : ℝ × E4 => H.toHomeo (timeTrack p.1) p.2 :=
      H.continuous_uncurry.comp
        ((contDiff_timeTrack.continuous.comp continuous_fst).prodMk continuous_snd)
    show Continuous fun p : ℝ × E4 => h.equiv p.1 (H.toHomeo (timeTrack p.1) p.2)
    exact h.continuous_equiv.comp (continuous_fst.prodMk h1)
  continuous_symm :=
    H.continuous_symm.comp (((contDiff_timeTrack.continuous.comp continuous_fst)).prodMk
      (h.continuous_equiv_symm))
  apply_eq t a := by
    change H.toHomeo (timeTrack t)
          (e.toFun (timeTrack 0) a + shift ρ c (0, e.toFun (timeTrack 0) a))
        + shift ρ c (t, H.toHomeo (timeTrack t)
          (e.toFun (timeTrack 0) a + shift ρ c (0, e.toFun (timeTrack 0) a))) = _
    rw [shift_of_weight_eq_zero ρ c pertWeight_zero, add_zero, timeTrack_zero, H.apply_eq]
    rfl

/-- Where the weight is zero the perturbed family is one of the ends. -/
theorem toFun_perturbed_of_weight_eq_zero (h : IsSmall ρ c) {t : ℝ} (ht : pertWeight t = 0) :
    (e.perturbed h).toFun t = e.toFun 0 ∨ (e.perturbed h).toFun t = e.toFun 1 := by
  have h1 : (e.perturbed h).toFun t = e.toFun (timeTrack t) :=
    funext fun a => by simp [perturbed, slowed, shift_of_weight_eq_zero ρ c ht]
  rcases timeTrack_of_pertWeight_eq_zero ht with h2 | h2 <;> simp [h1, h2]

/-- The perturbed family has the old ends. -/
theorem toFun_perturbed_zero (h : IsSmall ρ c) : (e.perturbed h).toFun 0 = e.toFun 0 :=
  funext fun a => by
    simp [perturbed, slowed, shift_of_weight_eq_zero ρ c pertWeight_zero, timeTrack_zero]

/-- The perturbed family has the old ends. -/
theorem toFun_perturbed_one (h : IsSmall ρ c) : (e.perturbed h).toFun 1 = e.toFun 1 :=
  funext fun a => by
    simp [perturbed, slowed, shift_of_weight_eq_zero ρ c pertWeight_one, timeTrack_one]

/-- The perturbed projection, at points where the cut-off is one. -/
theorem shadow_perturbed (h : IsSmall ρ c) (t : ℝ) (a : M)
    (ha : e.slowed.toFun t a ∈ Metric.closedBall (0 : E4) ρ.rIn) :
    (e.perturbed h).shadow t a = e.slowed.shadow t a +
      pertWeight t • toE3 (GenericProjection.polyMap c (timeSpace (t, e.slowed.toFun t a))) := by
  simp [shadow, perturbed, shift, ρ.one_of_mem_closedBall ha, map_add]

end Family

end SurfaceKnot
