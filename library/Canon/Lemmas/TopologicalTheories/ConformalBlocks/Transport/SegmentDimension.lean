/-
Segments in holomorphic families between curves with the same germs at the points.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Based
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Dimension
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.HolomorphicCurves
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.NormalForm
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Vacua

/-!
# The dimension of the vacua along a segment

Two pointed curves with the same germs of coordinates at the same points are the ends of a segment
in a holomorphic family: the Beltrami coefficient of the second against the first vanishes near
the points, so its complex multiples of modulus a little over one still are coefficients of
structures with these coordinates.  Where the expansions along the segment move in families
analytic in the parameter the dimension of the vacua is constant.  With the normal form at the
points this gives one dimension for all pointed curves on a marked surface.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.exists_holomorphicFamily_segment`: the segment.
* `FarTopology.ConformalBlocks.finrank_vacua_eq_of_preconnected`: locally analytic motions give
  constant dimension.
* `FarTopology.ConformalBlocks.finrank_vacua_eq_of_holomorphicFamilies`: one dimension.
-/

open BordismB CFT Complex Set Filter Topology Function Metric Module
open StableMappingClass.Moduli
open FarTopology.Beltrami (coefficientOf)
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FarTopology.ConformalBlocks

/-- The modulus of a Beltrami field is bounded by a number less than one. -/
theorem IsBeltramiField.exists_bound {S : BordismB.ClosedOrientedManifold 2}
    {C₀ : ComplexStructure S} {μ : atlas ℂ C₀.Curve → ℂ → ℂ} (hμ : IsBeltramiField μ) :
    ∃ ρ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ e : atlas ℂ C₀.Curve, ∀ z ∈ (C₀.carrierChart e).target,
      ‖μ e z‖ ≤ ρ := by
  let ch : S.carrier → atlas ℂ C₀.Curve := fun y => ⟨_, chart_mem_atlas ℂ (M := C₀.Curve) y⟩
  let ν : S.carrier → ℝ := fun y => ‖μ (ch y) (C₀.carrierChart (ch y) y)‖
  have key : ∀ (e : atlas ℂ C₀.Curve), ∀ y ∈ (C₀.carrierChart e).source,
      ν y = ‖μ e (C₀.carrierChart e y)‖ := by
    intro e y hy
    have hy' : y ∈ (C₀.carrierChart (ch y)).source := C₀.mem_preferredChart_source y
    have hmem : C₀.carrierChart (ch y) y ∈ ((ch y).1.symm.trans e.1).source := by
      rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
      refine ⟨(ch y).1.map_source hy', ?_⟩
      show (ch y).1.symm ((ch y).1 y) ∈ e.1.source
      rw [(ch y).1.left_inv hy']
      exact hy
    have h := (hμ.isCoefficient e (ch y)).2 _ hmem
    rw [show ((ch y).1.symm.trans e.1) (C₀.carrierChart (ch y) y) = C₀.carrierChart e y from
      congrArg e.1 ((ch y).1.left_inv hy')] at h
    have hd : deriv ((ch y).1.symm.trans e.1) (C₀.carrierChart (ch y) y) ≠ 0 :=
      (C₀.deriv_changeOfChart_ne_zero (ch y).2 e.2 hy' hy).2
    have h1 := congrArg (fun w : ℂ => ‖w‖) h
    simp only [norm_mul, RCLike.norm_conj] at h1
    exact mul_right_cancel₀ (norm_ne_zero_iff.2 hd) h1
  have hν : Continuous ν := continuous_iff_continuousAt.2 fun x => by
    have hx : x ∈ (C₀.carrierChart (ch x)).source := C₀.mem_preferredChart_source x
    refine ((((hμ.isCoefficient (ch x) (ch x)).1.continuousOn.continuousAt
      ((C₀.carrierChart (ch x)).open_target.mem_nhds ((C₀.carrierChart (ch x)).map_source hx))).comp
        ((C₀.carrierChart (ch x)).continuousAt hx)).norm).congr ?_
    filter_upwards [(C₀.carrierChart (ch x)).open_source.mem_nhds hx] with y hy
    exact (key _ y hy).symm
  rcases isEmpty_or_nonempty S.carrier with hE | hE
  · exact ⟨0, le_rfl, one_pos, fun e z hz => (hE.false ((C₀.carrierChart e).symm z)).elim⟩
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hν.continuousOn
  refine ⟨ν x, norm_nonneg _, hμ.norm_lt _ _ ((C₀.carrierChart (ch x)).map_source
    (C₀.mem_preferredChart_source x)), fun e z hz => ?_⟩
  have h := key e _ ((C₀.carrierChart e).map_target hz)
  rw [(C₀.carrierChart e).right_inv hz] at h
  exact h ▸ hx (mem_univ _)

namespace PointedCurve

variable {S : MarkedSurface} {m : ℕ}

/-- **The segment**: curves with the same points and germs of coordinates are the ends of the
real segment `[0, 1]` of a holomorphic family. -/
theorem exists_holomorphicFamily_segment {a b : PointedCurve S m} (hp : b.point = a.point)
    (hcoord : ∀ i, b.coord i =ᶠ[𝓝 (a.point i)] a.coord i) :
    ∃ (c : ℂ → PointedCurve S m) (U : Set ℂ),
      IsHolomorphicFamily c a.complexStructure U ∧ (∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) ∈ U) ∧
      IsExtension (Embedding.refl _) a (c 0) ∧ IsExtension (Embedding.refl _) b (c 1) := by
  set C₀ := a.complexStructure
  set μ := coefficientOf (C₀.change b.complexStructure)
  have hμ : IsBeltramiField μ := C₀.isBeltramiField_coefficientOf b.complexStructure
  -- neighbourhoods of the points on which the coordinates agree
  have hO : ∀ i, ∃ O : Set S.surface.carrier, IsOpen O ∧ a.point i ∈ O ∧
      O ⊆ a.coordDomain i ∩ b.coordDomain i ∧ EqOn (b.coord i) (a.coord i) O := fun i => by
    have hm : a.coordDomain i ∩ b.coordDomain i ∈ 𝓝 (a.point i) := inter_mem
      ((a.insertion.coord i).open_source.mem_nhds (a.insertion.2 i).2.1)
      ((b.insertion.coord i).open_source.mem_nhds
        (show a.point i ∈ b.coordDomain i from congrFun hp i ▸ (b.insertion.2 i).2.1))
    obtain ⟨O, hsub, hOo, hiO⟩ := mem_nhds_iff.1 (inter_mem hm (hcoord i))
    exact ⟨O, hOo, hiO, fun y hy => (hsub hy).1, fun y hy => (hsub hy).2⟩
  choose O hOo hiO hOd hOeq using hO
  have hreal : ∀ i, ∀ y ∈ O i, MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (a.coord i) y := fun i y hy =>
    ((a.contMDiffOn_coord i).contMDiffAt
      ((a.insertion.coord i).open_source.mem_nhds (hOd i hy).1)).mdifferentiableAt (by simp)
  have hol : ∀ i, ∀ y ∈ O i,
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := b.complexStructure.Curve) (a.coord i) y := fun i y hy =>
    (((contMDiffOn_of_mem_maximalAtlas (b.insertion.2 i).1).contMDiffAt
      ((b.insertion.coord i).open_source.mem_nhds (hOd i hy).2)).mdifferentiableAt
        (by simp)).congr_of_eventuallyEq
      (eventually_of_mem ((hOo i).mem_nhds hy) fun w hw => (hOeq i hw).symm)
  have hzero : ∀ i (e : atlas ℂ C₀.Curve), ∀ z ∈ (C₀.carrierChart e).target,
      (C₀.carrierChart e).symm z ∈ O i → μ e z = 0 := by
    intro i e z hz hzO
    set y := (C₀.carrierChart e).symm z
    have hy : y ∈ (C₀.carrierChart e).source := (C₀.carrierChart e).map_target hz
    have h1 := (C₀.mdifferentiableAt_iff_beltrami b.complexStructure (hreal i y hzO) e hy).1
      (hol i y hzO)
    obtain ⟨hd, hne⟩ := exists_deriv_ne_zero_transition (Y := C₀.Curve)
      (IsManifold.subset_maximalAtlas e.2) (a.insertion.2 i).1 hy (hOd i hzO).1
    rw [show C₀.carrierChart e y = z from (C₀.carrierChart e).right_inv hz] at h1
    change DifferentiableAt ℂ (a.coord i ∘ (C₀.carrierChart e).symm)
      (C₀.carrierChart e y) at hd
    change deriv (a.coord i ∘ (C₀.carrierChart e).symm) (C₀.carrierChart e y) ≠ 0 at hne
    rw [show C₀.carrierChart e y = z from (C₀.carrierChart e).right_inv hz] at hd hne
    rw [(wirtinger_of_differentiableAt hd).2, (wirtinger_of_differentiableAt hd).1] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_right hne
  -- the disc of parameters
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := hμ.exists_bound
  set r : ℝ := 2 / (1 + ρ) with hr
  have hr1 : 1 < r := by rw [hr, lt_div_iff₀ (by linarith)]; linarith
  have hrρ : r * ρ < 1 := by rw [hr, div_mul_eq_mul_div, div_lt_one (by linarith)]; linarith
  let bump : ContDiffBump (0 : ℂ) := ⟨(1 + r) / 2, r, by linarith, by linarith⟩
  let T : ℂ → ℂ := fun s => (bump s : ℝ) • s
  have hT : ContDiff ℝ ∞ T := bump.contDiff.smul contDiff_id
  have hTle : ∀ s, ‖T s‖ ≤ r := fun s => by
    by_cases hs : s ∈ ball (0 : ℂ) r
    · rw [mem_ball_zero_iff] at hs
      rw [norm_smul, Real.norm_of_nonneg bump.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg s) bump.le_one).trans hs.le
    · have h0 : bump s = 0 := notMem_support.1 (bump.support_eq.symm ▸ hs)
      rw [norm_smul, h0, norm_zero, zero_mul]
      linarith
  have hTid : ∀ s ∈ ball (0 : ℂ) ((1 + r) / 2), T s = s := fun s hs => by
    show (bump s : ℝ) • s = s
    rw [bump.one_of_mem_closedBall (ball_subset_closedBall hs), one_smul]
  let M : ℂ → atlas ℂ C₀.Curve → ℂ → ℂ := fun s e z => T s * μ e z
  have hM : ∀ s, IsBeltramiField (M s) := fun s => by
    refine ⟨fun e e' => ⟨(hμ.isCoefficient e e).1.const_smul (T s), fun z hz => ?_⟩,
      fun e z hz => ?_⟩
    · linear_combination T s * (hμ.isCoefficient e e').2 z hz
    · calc ‖T s * μ e z‖ = ‖T s‖ * ‖μ e z‖ := norm_mul _ _
        _ ≤ r * ρ := mul_le_mul (hTle s) (hρ e z hz) (norm_nonneg _) (by linarith)
        _ < 1 := hrρ
  have hMs : Beltrami.IsSmoothFamilyOn M univ := fun e =>
    (hT.comp contDiff_fst).contDiffOn.mul
      ((hμ.isCoefficient e e).1.comp contDiffOn_snd fun q hq => hq.2)
  let C : ℂ → ComplexStructure S.surface := fun s => (hM s).toComplexStructure
  have hCc : ∀ s (e : atlas ℂ C₀.Curve),
      EqOn (coefficientOf (C₀.change (C s)) e) (M s e) (C₀.carrierChart e).target := fun s e =>
    (hM s).coefficient_toComplexStructure e
  have hC : ComplexStructure.IsSmoothFamily C :=
    ComplexStructure.isSmoothFamily_of_coefficient hM hMs hCc
  -- the coordinates are those of the first curve
  obtain ⟨F, hF⟩ := a.exists_isBasedAt
  have hz : ∀ i, IsNormalisedFamilyOn C (F.point i) (F.dir i) (fun _ => a.coord i) univ := by
    refine fun i s _ => ⟨(hF i).2, univ ×ˢ O i, prod_mem_nhds univ_mem
      ((hOo i).mem_nhds (show F.point i ∈ O i by rw [← (hF i).1]; exact hiO i)),
      (a.contMDiffOn_coord i).comp contMDiffOn_snd fun q hq => (hOd i hq.2).1, fun q y hy => ?_⟩
    refine (ComplexStructure.mdifferentiableAt_iff_of_eqOn (hCc q) (hreal i y hy.2)).2
      fun e he => ?_
    have h0 := hzero i e _ ((C₀.carrierChart e).map_source he)
      (by rw [(C₀.carrierChart e).left_inv he]; exact hy.2)
    have hd := (exists_deriv_ne_zero_transition (Y := C₀.Curve)
      (IsManifold.subset_maximalAtlas e.2) (a.insertion.2 i).1 he (hOd i hy.2).1).1
    change DifferentiableAt ℂ (a.coord i ∘ (C₀.carrierChart e).symm) (C₀.carrierChart e y) at hd
    rw [(wirtinger_of_differentiableAt hd).2]
    show _ = T q * μ e (C₀.carrierChart e y) * _
    rw [h0, mul_zero, zero_mul]
  obtain ⟨c, hc, hcp⟩ := exists_based_family_of_normalised F hC hz
  have hcpt : ∀ s i, (c s).point i = a.point i := fun s i =>
    ((hcp s).2.1 i).1.trans (hF i).1.symm
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) ∈ ball (0 : ℂ) ((1 + r) / 2) := fun t ht => by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht.1]
    linarith [ht.2]
  refine ⟨c, ball 0 ((1 + r) / 2), ⟨isOpen_ball, hc, fun s _ t _ i => by rw [hcpt, hcpt],
    fun e z hz => ?_, fun i s _ => Eventually.of_forall fun q => ?_⟩, hmem, ?_, ?_⟩
  · refine (differentiableOn_id.mul_const (μ e z)).congr fun s hs => ?_
    rw [(hcp s).1, hCc s e hz]
    exact congrArg (· * μ e z) (hTid s hs)
  · rw [show (fun t => (c t).coord i q.2) = fun _ => a.coord i q.2 from
      funext fun t => (hcp t).2.2 i q.2]
    exact differentiableAt_const _
  · refine ⟨?_, fun i => ?_⟩
    · rw [(hcp 0).1]
      refine ComplexStructure.mdifferentiable_id_symm
        (C₀.mdifferentiable_id_of_coefficient_eqOn fun e z hz => ?_)
      rw [hCc 0 e hz, show M 0 e z = 0 from mul_eq_zero_of_left (hTid 0 (mem_ball_self
        (by linarith))) _]
      exact (C₀.coefficientOf_change_self e hz).symm
    · rw [Embedding.coe_refl, Sum.map_id_id]
      exact ⟨hcpt 0 i, Eventually.of_forall ((hcp 0).2.2 i)⟩
  · refine ⟨?_, fun i => ?_⟩
    · rw [(hcp 1).1]
      refine ComplexStructure.mdifferentiable_id_symm
        (C₀.mdifferentiable_id_of_coefficient_eqOn fun e z hz => ?_)
      have h1 : (1 : ℂ) ∈ ball (0 : ℂ) ((1 + r) / 2) := by
        simpa using hmem 1 ⟨zero_le_one, le_rfl⟩
      rw [hCc 1 e hz, show M 1 e z = T 1 * μ e z from rfl, hTid 1 h1, one_mul]
    · rw [Embedding.coe_refl, Sum.map_id_id]
      refine ⟨(hcpt 1 i).trans (congrFun hp i).symm, ?_⟩
      show (c 1).coord i =ᶠ[𝓝 (b.point i)] b.coord i
      rw [congrFun hp i]
      filter_upwards [hcoord i] with y hy
      exact ((hcp 1).2.2 i y).trans hy.symm

end PointedCurve

variable {N : ℕ} (hN : 2 ≤ N) {K : ℕ} {S : MarkedSurface}

/-- **Constant dimension along a line**: when near each parameter of a preconnected set the
expansions move in analytic families with motion series. -/
theorem finrank_vacua_eq_of_preconnected {m : ℕ} [DecidableEq (PointIndex S m)]
    {l : S.points → Weight N K} {c : ℝ → PointedCurve S m} {A : Set ℝ} (hA : IsPreconnected A)
    (h : ∀ t ∈ A, ∃ (I : Set ℝ) (ℓ : ℝ → PointIndex S m → LaurentSeries ℂ), IsOpen I ∧ t ∈ I ∧
      IsPreconnected I ∧ HasFunctionFamilies ω I (fun s => (c s).insertion.expansions) ∧
      IsMotionSeries ω I 1 (fun s => (c s).insertion.expansions) ℓ)
    {s t : ℝ} (hs : s ∈ A) (ht : t ∈ A) :
    finrank ℂ (vacua hN (c s) l) = finrank ℂ (vacua hN (c t) l) := by
  refine hA.induction₂ (fun x y => finrank ℂ (vacua hN (c x) l) = finrank ℂ (vacua hN (c y) l))
    (fun x hx => ?_) (fun x y z _ _ _ => Eq.trans) (fun x y _ _ => Eq.symm) hs ht
  obtain ⟨I, ℓ, hI, hxI, hIc, hX, hℓ⟩ := h x hx
  exact eventually_of_mem (mem_nhdsWithin_of_mem_nhds (hI.mem_nhds hxI)) fun y hy =>
    finrank_vacua_eq (hN := hN) hI hIc hX hℓ hxI hy

/-- **One dimension of the vacua for all pointed curves on a marked surface**, from analytic
families and motion series along the real lines of holomorphic families. -/
theorem finrank_vacua_eq_of_holomorphicFamilies
    (hline : ∀ {n : ℕ} [DecidableEq (PointIndex S n)] {c : ℂ → PointedCurve S n}
      {C₀ : ComplexStructure S.surface} {U : Set ℂ}, PointedCurve.IsHolomorphicFamily c C₀ U →
      ∀ t : ℝ, (t : ℂ) ∈ U →
      ∃ (I : Set ℝ) (ℓ : ℝ → PointIndex S n → LaurentSeries ℂ), IsOpen I ∧ t ∈ I ∧
        IsPreconnected I ∧
        HasFunctionFamilies ω I (fun s : ℝ => (c s).insertion.expansions) ∧
        IsMotionSeries ω I 1 (fun s : ℝ => (c s).insertion.expansions) ℓ)
    {m m' : ℕ} (c : PointedCurve S m) (c' : PointedCurve S m') (l : S.points → Weight N K) :
    finrank ℂ (vacua hN c l) = finrank ℂ (vacua hN c' l) := by
  refine finrank_vacua_eq_of_point_eq hN (fun {n} a b l hab => ?_) c c' l
  classical
  obtain ⟨b', hb'p, hb'c, hb'd⟩ := exists_pointedCurve_coord_eventuallyEq (N := N) hN (K := K) hab
  obtain ⟨γ, U, hγ, hIcc, h0, h1⟩ :=
    PointedCurve.exists_holomorphicFamily_segment hb'p hb'c
  have h := finrank_vacua_eq_of_preconnected hN (c := fun s : ℝ => γ s) (l := l)
    (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)) (fun t ht => hline hγ t (hIcc t ht))
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  simp only [Complex.ofReal_zero, Complex.ofReal_one] at h
  exact (exists_vacua_equiv_isPropagation hN h0 (l := l)).choose.finrank_eq.symm.trans
    (h.trans ((exists_vacua_equiv_isPropagation hN h1 (l := l)).choose.finrank_eq.trans (hb'd l)))

end FarTopology.ConformalBlocks

end
