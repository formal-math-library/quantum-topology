import Canon.Other.Proofs.Lemmas.Braid.SeifertModel.ExteriorCurves
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.ModelLongitudes
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.ModelSteps
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.Meridian
import Canon.Other.Proofs.Lemmas.Manifold.Unknot.Tube

/-!
# Meridian discs in embedded tubes

An embedding of the circle times the plane carries a disc of its planes to a meridian disc of the
image of the core. In this way a block of the model gives each member of a chain, and the round
circle, a meridian disc bounded by the next member.

## Main results

* `Canon.Link.isMeridianDisc_slice`
* `Canon.IsBlockPlacing.exists_disc_chainTube`, `Canon.IsBlockPlacing.exists_disc_roundCircle`
-/

noncomputable section

open Set Metric Function Topology Complex
open scoped Manifold ContDiff ComplexConjugate

attribute [local instance] finrank_real_complex_fact'

namespace Canon

/-- Where a tube is a local diffeomorphism a smooth map reads off the disc coordinate. -/
theorem exists_contDiffAt_discCoord {Φ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
    (hl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ Φ) (hi : Injective Φ) (q : Circle × ℂ) :
    ∃ g : EuclideanSpace ℝ (Fin 3) → ℂ, ContDiffAt ℝ ∞ g (Φ q) ∧
      ∀ᶠ y in 𝓝 (Φ q), ∀ p, y = Φ p → g y = p.2 := by
  refine ⟨fun y => ((hl q).localInverse y).2, ?_, ?_⟩
  · exact (contMDiffAt_snd.comp (Φ q) (hl q).localInverse_contMDiffAt).contDiffAt
  · filter_upwards [(hl q).localInverse_open_source.mem_nhds (hl q).localInverse_mem_source] with
      y hy p hp
    show ((hl q).localInverse y).2 = p.2
    rw [hi (((hl q).localInverse_right_inv hy).trans hp)]

namespace Link

/-- The disc of radius one half in a plane of an embedded tube about a component, clear of the
other components, is a meridian disc. -/
theorem isMeridianDisc_slice {M : Link} {i : Fin M.numComponents}
    {Φ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
    (hl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ Φ) (hi : Injective Φ) (z₀ : Circle)
    (hcore : range (M.curve i) = range fun z => Φ (z, 0))
    (havoid : ∀ k ≠ i, ∀ x : ℂ, ‖x‖ ≤ 1 / 2 → Φ (z₀, x) ∉ range (M.curve k)) :
    M.IsMeridianDisc i fun x => Φ (z₀, x / 2) := by
  set η : ℂ → EuclideanSpace ℝ (Fin 3) := fun x => Φ (z₀, x / 2)
  have hs : ContDiff ℝ ∞ η :=
    (hl.contMDiff.comp (contMDiff_const.prodMk
      (contDiff_id.div_const (2 : ℂ)).contMDiff)).contDiff
  set L : ℂ →L[ℝ] ℂ := ((2 : ℂ)⁻¹) • ContinuousLinearMap.id ℝ ℂ
  have hread : ∀ x : ℂ, ∃ g : EuclideanSpace ℝ (Fin 3) → ℂ, ContDiffAt ℝ ∞ g (η x) ∧
      (∀ᶠ y in 𝓝 (η x), ∀ p, y = Φ p → g y = p.2) ∧
      (fderiv ℝ g (η x)).comp (fderiv ℝ η x) = L := fun x => by
    obtain ⟨g, hg, hg'⟩ := exists_contDiffAt_discCoord hl hi (z₀, x / 2)
    refine ⟨g, hg, hg', ?_⟩
    have h1 := ((hg.differentiableAt (by simp)).hasFDerivAt).comp x
      (hs.differentiable (by simp) x).hasFDerivAt
    refine h1.unique ((L.hasFDerivAt).congr_of_eventuallyEq ?_)
    filter_upwards [hs.continuous.continuousAt.eventually hg'] with x' hx'
    simp [L, hx' _ rfl, div_eq_inv_mul]
  obtain ⟨t₀, ht₀⟩ : η 0 ∈ range (M.curve i) := hcore ▸ ⟨z₀, by simp [η]⟩
  refine ⟨hs, fun x _ v w e => ?_, fun x _ x' _ e => ?_, ⟨t₀, ht₀.symm, fun v e => ?_⟩,
    fun x hx hx0 hm => ?_⟩
  · obtain ⟨g, -, -, hg⟩ := hread x
    have h : L v = L w := by
      rw [← hg, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, e]
    exact mul_left_cancel₀ (inv_ne_zero two_ne_zero) (by simpa [L] using h)
  · simpa using congrArg Prod.snd (hi e)
  · obtain ⟨g, hgd, hgz, hg⟩ := hread 0
    rw [← ht₀] at hgd hgz hg
    have h1 : HasDerivAt (fun t => g (M.curve i t))
        (fderiv ℝ g (M.curve i t₀) (deriv (M.curve i) t₀)) t₀ :=
      (hgd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t₀
        ((M.smooth i).differentiable (by simp) t₀).hasDerivAt
    have h2 : HasDerivAt (fun t => g (M.curve i t)) 0 t₀ := by
      refine (hasDerivAt_const t₀ (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [(M.smooth i).continuous.continuousAt.eventually hgz] with t ht
      obtain ⟨z, hz⟩ : M.curve i t ∈ range fun z => Φ (z, 0) := hcore ▸ mem_range_self t
      exact ht _ hz.symm
    have h : L v = 0 := by
      rw [← hg, ContinuousLinearMap.comp_apply, e, h1.unique h2]
    refine M.deriv_ne_zero i t₀ (e.symm.trans ?_)
    rw [show v = 0 by simpa [L] using h, map_zero]
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hm
    rcases eq_or_ne k i with rfl | hki
    · obtain ⟨z, hz⟩ := hcore ▸ hk
      exact hx0 (by simpa using (congrArg Prod.snd (hi hz)).symm)
    · refine havoid k hki (x / 2) ?_ hk
      rw [mem_closedBall_zero_iff] at hx
      rw [norm_div, Complex.norm_ofNat]
      linarith

end Link

theorem isLocalDiffeomorph_meridianTube_squeezeTorus_iterate : ∀ k : ℕ,
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      (meridianTube ∘ squeezeTorus)^[k]
  | 0 => fun _ => SlamDunk.isLocalDiffeomorphAt_prod (SlamDunk.isLocalDiffeomorphAt_circle_id _)
      (h := fun w : ℂ => w) ((Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph _)
  | k + 1 => iterate_succ' (meridianTube ∘ squeezeTorus) k ▸ fun q =>
      (isLocalDiffeomorph_meridianTube_squeezeTorus_iterate k q).comp _ _
        (isLocalDiffeomorph_meridianTube_squeezeTorus _)

/-- The meridian circle of the core at the point one. -/
theorem meridianTube_zero (w : Circle) : meridianTube (w, 0) = (1, (w : ℂ) / 2) := by
  have h : Complex.arg ((2 : ℂ)⁻¹) = 0 := by
    simp [Complex.arg_eq_zero_iff]
  refine Prod.ext ?_ ?_
  · simp [meridianTube, exchangeCircles, h]
  · simp [meridianTube, exchangeCircles]
    ring

theorem chainTube_core (k : ℕ) (z : Circle) : chainTube k (z, 0) = meridianTube^[k] (z, 0) := by
  simp [chainTube, coreTube]

/-- A member of a chain in a block. -/
def memberCore (y : ℂ) (ρ : ℝ) (k : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  range fun z : Circle => blockTube y ρ (chainTube k (z, 0))

/-- The round circle is the unit circle of the horizontal plane. -/
theorem range_roundCircle :
    range roundCircle = range fun z : Circle => !₂[(z : ℂ).re, (z : ℂ).im, 0] := by
  refine Set.ext fun v => ⟨?_, ?_⟩
  · rintro ⟨t, rfl⟩
    exact ⟨Circle.exp (2 * Real.pi * t), by
      simp only [roundCircle, Circle.coe_exp, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    refine ⟨s / (2 * Real.pi), ?_⟩
    simp [roundCircle, Circle.coe_exp, mul_div_cancel₀ _
      (show (2 : ℝ) * Real.pi ≠ 0 by positivity)]

namespace IsBlockPlacing

variable {ι : Type*} {y : ι → ℂ} {ρ : ℝ}

/-- The points of a block have their points of the disc in the disc of the block. -/
theorem firstCoord_mem_closedBall (hy : IsBlockPlacing y ρ) (i : ι) {q : Circle × ℂ}
    (hq : ‖q.2‖ ≤ 2) :
    SphereThree.firstCoord (toSphereThree (blockTube (y i) ρ q)) ∈ closedBall (y i) (2 * ρ) :=
  hy.firstCoord_blockTube i hq ▸ hy.mem_closedBall i hq

/-- A member of a chain has a meridian disc in its block, bounded by the next one and clear of
the earlier ones. -/
theorem exists_disc_chainTube (hy : IsBlockPlacing y ρ) {M : Link} {p : Fin M.numComponents}
    (i : ι) (k : ℕ) (hp : range (M.curve p) = memberCore (y i) ρ k)
    (hother : ∀ q ≠ p, range (M.curve q) ⊆ range roundCircle ∨ (∃ j < k, range (M.curve q) =
        memberCore (y i) ρ j) ∨
      ∀ v ∈ range (M.curve q),
        SphereThree.firstCoord (toSphereThree v) ∉ closedBall (y i) (2 * ρ)) :
    ∃ η, M.IsMeridianDisc p η ∧ η '' sphere 0 1 = memberCore (y i) ρ (k + 1) := by
  set Φ : Circle × ℂ → EuclideanSpace ℝ (Fin 3) :=
    (blockTube (y i) ρ ∘ squeezeTorus) ∘ (meridianTube ∘ squeezeTorus)^[k] with hΦdef
  have hl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ Φ := fun q =>
    (isLocalDiffeomorph_meridianTube_squeezeTorus_iterate k q).comp _ _
      (hy.isLocalDiffeomorph_blockTube_squeezeTorus i _)
  have hi : Injective Φ :=
    (hy.injective_blockTube_squeezeTorus i).comp (injective_meridianTube_squeezeTorus.iterate k)
  have hΦ : ∀ q : Circle × ℂ, ‖q.2‖ < 1 → Φ q = blockTube (y i) ρ (meridianTube^[k] q) :=
    fun q hq => by
      rw [hΦdef, comp_apply, iterate_meridianTube_squeezeTorus _ hq, comp_apply,
        squeezeTorus_of_le (norm_meridianTube_iterate_snd_lt k hq).le]
  refine ⟨_, Link.isMeridianDisc_slice hl hi 1 ?_ fun q hq x hx hm => ?_, ?_⟩
  · refine hp.trans (congrArg range (funext fun z => ?_))
    rw [hΦ (z, 0) (by simp), chainTube_core]
  · have hx' : ‖x‖ < 1 := by linarith
    have hball : SphereThree.firstCoord (toSphereThree (Φ (1, x))) ∈ closedBall (y i) (2 * ρ) := by
      rw [hΦ (1, x) hx']
      exact hy.firstCoord_mem_closedBall i (by
        linarith [norm_meridianTube_iterate_snd_lt k (q := ((1 : Circle), x)) hx'])
    rcases hother q hq with ho | ⟨j, hj, hc⟩ | ho
    · obtain ⟨t, ht⟩ := ho hm
      have h1 := norm_firstCoord_roundCircle t
      rw [ht] at h1
      have h2 := hy.subset_ball i hball
      rw [mem_ball_zero_iff, h1] at h2
      exact lt_irrefl _ h2
    · obtain ⟨z, hz⟩ := hc ▸ hm
      obtain ⟨d, rfl⟩ : ∃ d, k = j + (d + 1) := ⟨k - j - 1, by omega⟩
      have h0 : (blockTube (y i) ρ ∘ squeezeTorus) ((meridianTube ∘ squeezeTorus)^[j] (z, 0)) =
          Φ (1, x) := by
        refine Eq.trans ?_ hz
        show _ = blockTube (y i) ρ (chainTube j (z, 0))
        rw [chainTube_core, comp_apply, iterate_meridianTube_squeezeTorus _ (by simp),
          squeezeTorus_of_le (norm_meridianTube_iterate_snd_lt j (by simp)).le]
      have h1 := hy.injective_blockTube_squeezeTorus i h0
      rw [iterate_add_apply] at h1
      have h2 := congrArg Prod.snd (injective_meridianTube_squeezeTorus.iterate j h1)
      rw [iterate_meridianTube_squeezeTorus _ hx', iterate_succ_apply'] at h2
      have h3 : (3 : ℝ) / 8 ≤ ‖(meridianTube (meridianTube^[d] ((1 : Circle), x))).2‖ :=
        three_eighths_le_norm_closedMeridianTube ((meridianTube^[d] ((1 : Circle), x)).1,
          ⟨(meridianTube^[d] ((1 : Circle), x)).2,
            mem_closedBall_zero_iff.2 (norm_meridianTube_iterate_snd_lt d hx').le⟩)
      rw [← h2] at h3
      norm_num at h3
    · exact ho _ hm hball
  · have key : ∀ w : Circle, Φ (1, (w : ℂ) / 2) =
        blockTube (y i) ρ (chainTube (k + 1) (w, 0)) := fun w => by
      rw [hΦ _ (by simp [Circle.norm_coe]; norm_num), chainTube_core, iterate_succ_apply,
        meridianTube_zero]
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, (key ⟨x, hx⟩).symm⟩
    · rintro ⟨w, rfl⟩
      exact ⟨w, w.2, key w⟩

/-- The round circle has a meridian disc bounded by the first member of the chain of a block,
clear of what lies off the ray through the block. -/
theorem exists_disc_roundCircle (hy : IsBlockPlacing y ρ) {M : Link} {p : Fin M.numComponents}
    (i : ι) (hp : range (M.curve p) = range roundCircle)
    (hother : ∀ q ≠ p, ∀ v ∈ range (M.curve q), ∀ t ∈ Icc (1 : ℝ) (1 / ‖y i‖),
      SphereThree.firstCoord (toSphereThree v) ≠ t * y i) :
    ∃ η, M.IsMeridianDisc p η ∧ η '' sphere 0 1 = memberCore (y i) ρ 0 := by
  have hdom : ∀ z : Circle, (z, y i) ∈ chartDomain := fun z => by
    simpa using hy.mem_chartDomain i z (x := 0) (by simp)
  have hy0 : 0 < ‖y i‖ := norm_pos_iff.2 (hdom 1).1
  have hy1 : ‖y i‖ < 1 := (hdom 1).2
  set z₀ : Circle := Circle.exp (y i).arg with hz₀
  have hz : (y i) = (‖y i‖ : ℂ) * (z₀ : ℂ) := by
    rw [hz₀, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  set a : ℂ := ((2 * fibreHeight (y i) / ‖y i‖ : ℝ) : ℂ) * I with ha
  have ha0 : a ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 (ne_of_gt (by
    have := fibreHeight_pos hy1; positivity))) I_ne_zero
  have hna : ‖a‖ = 2 * fibreHeight (y i) / ‖y i‖ := by
    rw [ha, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by
      have := fibreHeight_pos hy1; positivity)]
  set Φ : Circle × ℂ → EuclideanSpace ℝ (Fin 3) := fun q => UnknotTube.tube (q.1, a * q.2)
  have hl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ Φ := fun q =>
    (SlamDunk.isLocalDiffeomorphAt_prod (SlamDunk.isLocalDiffeomorphAt_circle_id _)
      (h := fun w : ℂ => a * w)
      ((ContinuousLinearEquiv.toDiffeomorph
        ((ContinuousLinearEquiv.smulLeft (Units.mk0 a ha0) : ℂ ≃L[ℂ] ℂ).restrictScalars ℝ)
          ).isLocalDiffeomorph _ |>.congr_of_eventuallyEq (.of_forall fun w => by simp))).comp _ _
      (UnknotTube.isLocalDiffeomorph_tube _)
  have hi : Injective Φ := fun q q' e => by
    have h := UnknotTube.isOpenEmbedding_tube.injective e
    exact Prod.ext (congrArg Prod.fst h :) (mul_left_cancel₀ ha0 (congrArg Prod.snd h :))
  have hfirst : ∀ x : ℂ, SphereThree.firstCoord (toSphereThree (Φ (z₀, x))) =
      (((√(1 + ‖a * x‖ ^ 2))⁻¹ / ‖y i‖ : ℝ) : ℂ) * y i := fun x => by
    rw [show Φ (z₀, x) = UnknotTube.tube (z₀, a * x) from rfl, toSphereThree_tube,
      SphereThree.firstCoord_standardTubeMap, Complex.normSq_eq_norm_sq]
    conv_rhs => arg 2; rw [hz]
    have h1 : (‖y i‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 hy0.ne'
    have h2 : (√(1 + ‖a * x‖ ^ 2) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
    push_cast
    field_simp
  have hsq : (1 + ‖a‖ ^ 2 / 4) * ‖y i‖ ^ 2 = 1 := by
    rw [hna, div_pow, mul_pow, sq_fibreHeight hy1]
    field_simp
    ring
  refine ⟨_, Link.isMeridianDisc_slice hl hi z₀ ?_ fun q hq x hx hm => ?_, ?_⟩
  · refine hp.trans (range_roundCircle.trans (congrArg range (funext fun z => ?_)))
    simp [Φ, UnknotTube.tube, UnknotTube.tubeMap, UnknotTube.den, UnknotTube.point]
  · refine hother q hq _ hm _ ⟨?_, ?_⟩ (hfirst x)
    · rw [le_div_iff₀ hy0, one_mul, le_inv_comm₀ hy0 (by positivity)]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [inv_pow, ← one_div, le_div_iff₀ (by positivity), norm_mul, mul_pow]
      nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hx 2) (sq_nonneg ‖a‖),
        sq_nonneg ‖y i‖]
    · gcongr
      exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by nlinarith [norm_nonneg (a * x)]))
  · have key : ∀ w : Circle, Φ (z₀, (w : ℂ) / 2) = blockTube (y i) ρ (w, 0) := fun w => by
      apply toSphereThree_injective
      have hv : Complex.normSq (a * ((w : ℂ) / 2)) = ‖a‖ ^ 2 / 4 := by
        rw [Complex.normSq_eq_norm_sq, norm_mul, norm_div, Circle.norm_coe, Complex.norm_ofNat]
        ring
      have hr : √(1 + ‖a‖ ^ 2 / 4) = ‖y i‖⁻¹ := by
        rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), inv_pow]
        field_simp
        linear_combination 4 * hsq
      refine SphereThree.ext_coord ?_ ?_
      · rw [show Φ (z₀, (w : ℂ) / 2) = UnknotTube.tube (z₀, a * ((w : ℂ) / 2)) from rfl,
          toSphereThree_tube, SphereThree.firstCoord_standardTubeMap, hv, hr, blockTube,
          mul_zero, add_zero, firstCoord_exteriorChart (hdom w)]
        conv_rhs => rw [hz]
        push_cast
        field_simp
      · rw [show Φ (z₀, (w : ℂ) / 2) = UnknotTube.tube (z₀, a * ((w : ℂ) / 2)) from rfl,
          toSphereThree_tube, SphereThree.secondCoord_standardTubeMap, hv, hr, blockTube,
          mul_zero, add_zero, secondCoord_exteriorChart (hdom w), ha]
        have : (‖y i‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 hy0.ne'
        push_cast
        field_simp
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨w, rfl⟩ : ∃ w : Circle, (w : ℂ) = x := ⟨⟨x, hx⟩, rfl⟩
      exact ⟨w, ((key w).trans (congrArg (blockTube (y i) ρ) (chainTube_core 0 w).symm)).symm⟩
    · rintro ⟨w, rfl⟩
      exact ⟨w, w.2, (key w).trans (congrArg (blockTube (y i) ρ) (chainTube_core 0 w).symm)⟩

end IsBlockPlacing

end Canon

end
