/-
Tests for tunnel systems and the tunnel number of a knot.
-/
import Canon.Manifold3.TunnelNumber
import Canon.Lemmas.Manifold3.TunnelModels
import Canon.Lemmas.Manifold3.TunnelOne
import Canon.Lemmas.Knot.SphereTubeWinding
import Canon.Lemmas.Knot.VerticalTube
import Canon.Lemmas.Manifold3.SmoothHandlebody

/-!
# Tests for `Knot.Link.IsTunnelNeighbourhood` and `Knot.Link.tunnelNumber`

* The great circle of the 3-sphere has tunnel number `0`; in general the value is `0` exactly
  when the exterior of the knot is a solid torus.
* The semicircle `(cos s, 0, sin s, 0)` is a tunnel of the great circle, with an explicit
  neighbourhood, which contains the knot and the arc.  Another neighbourhood of the two has a
  handlebody of genus `2` as exterior, so this one arc shows that the tunnel number is at most `1`.
* Non-examples: an arc with an end off the knot, the whole space as a neighbourhood, the tube
  alone as a neighbourhood of one arc, and knots in `ℝ³`, whose value is `⊤`.
-/

namespace Knot.TunnelNumberSanity

noncomputable section

open scoped Manifold ContDiff
open Set Metric Manifold3 Knot.SphereTube Knot.SphereTunnel Filter

attribute [local instance] Knot.SphereTunnel.fact_finrank

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Knot.Link (𝓡 3) M 1} {t : ℕ} {τ : Fin t → ℝ → M} {N : Set M}

/-- A tunnel system bounds the tunnel number. -/
theorem tunnelNumber_le [IsManifold (𝓡 3) ∞ M] [T2Space M] (h : K.IsTunnelNeighbourhood τ N)
    (hH : IsSmoothHandlebody (t + 1) (closure Nᶜ)) : K.tunnelNumber ≤ t :=
  iInf₂_le t ⟨τ, N, h, hH⟩

/-- A closed tube is a neighbourhood of the knot with no arcs. -/
theorem isTunnelNeighbourhood_closedTube (T : Knot.Tube K) :
    K.IsTunnelNeighbourhood (fun i : Fin 0 => i.elim0) T.closedTube :=
  ⟨fun i => i.elim0, fun i => i.elim0, T, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, by simp⟩

/-- The tunnel number is `0` exactly when the exterior of the knot is a solid torus. -/
theorem tunnelNumber_eq_zero_iff [IsManifold (𝓡 3) ∞ M] [T2Space M] :
    K.tunnelNumber = 0 ↔ ∃ T : Knot.Tube K, IsSmoothHandlebody 1 (closure T.closedTubeᶜ) := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have h1 : (1 : ℕ∞) ≤ K.tunnelNumber := by
      refine le_iInf₂ fun s hs => ?_
      rcases Nat.eq_zero_or_pos s with rfl | hpos
      · obtain ⟨τ, N, ⟨-, -, T, φ, -, -, -, -, rfl⟩, hH⟩ := hs
        exact absurd (by simpa using hH) (hne T)
      · exact_mod_cast hpos
    simp [h] at h1
  · rintro ⟨T, hT⟩
    exact nonpos_iff_eq_zero.1 ((tunnelNumber_le (isTunnelNeighbourhood_closedTube T)
      (by simpa using hT)).trans (by simp))

/-- The neighbourhood contains the knot. -/
theorem range_subset (h : K.IsTunnelNeighbourhood τ N) : range (K 0) ⊆ N := by
  obtain ⟨-, -, T, φ, -, -, -, -, rfl⟩ := h
  rintro _ ⟨s, rfl⟩
  refine Or.inl (mem_iUnion.2 ⟨0, (s, 0), ⟨mem_univ _, ?_⟩, T.core 0 s⟩)
  simp

/-- The model contains the whole axis. -/
theorem mem_tunnelModel_of_axis {q : EuclideanSpace ℝ (Fin 3)} (h0 : q 0 = 0) (h1 : q 1 = 0) :
    q ∈ tunnelModel := by
  rw [tunnelModel, mem_ofPred_eq, h0, h1]
  norm_num [Real.smoothTransition.zero]
  nlinarith [sq_nonneg (q 2)]

/-- The neighbourhood contains the arcs. -/
theorem arc_subset (h : K.IsTunnelNeighbourhood τ N) (i : Fin t) : τ i '' Icc 0 1 ⊆ N := by
  obtain ⟨-, -, T, φ, -, -, -, harc, rfl⟩ := h
  obtain ⟨a, b, v, w, hv, hw, he⟩ := harc i
  rw [he]
  have hrad : ∀ (a : ℝ) (v : ℂ), ‖v‖ = 1 → (fun r : ℝ => T 0 (a, (r : ℂ) * v)) '' Icc 0 1 ⊆
      T.closedTube := by
    rintro a v hv _ ⟨r, hr, rfl⟩
    refine mem_iUnion.2 ⟨0, (a, (r : ℂ) * v), ⟨mem_univ _, ?_⟩, rfl⟩
    rw [mem_closedBall_zero_iff, norm_mul, hv, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.1]
    exact hr.2
  rintro x (⟨q, hq, rfl⟩ | hx | hx)
  · exact Or.inr (mem_iUnion.2 ⟨i, q, mem_tunnelModel_of_axis hq.1 hq.2.1, rfl⟩)
  · exact Or.inl (hrad a v hv hx)
  · exact Or.inl (hrad b w hw hx)

/-- Away from the unit cylinder the model is `1 ≤ |z|`. -/
theorem mem_tunnelModel_iff_of_one_le {q : EuclideanSpace ℝ (Fin 3)}
    (h : 1 ≤ q 0 ^ 2 + q 1 ^ 2) : q ∈ tunnelModel ↔ 1 ≤ |q 2| := by
  rw [tunnelModel, mem_ofPred_eq, Real.smoothTransition.one_of_one_le h,
    ← one_le_sq_iff_one_le_abs]
  simp

/-- An arc with an end off the knot is not a tunnel. -/
theorem not_isTunnelNeighbourhood_of_end (i : Fin t) (h : τ i 0 ∉ range (K 0)) :
    ¬ K.IsTunnelNeighbourhood τ N := fun hT => by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∩ τ i ⁻¹' range (K 0) := by
    rw [(hT.1 i).2.2]; exact mem_insert _ _
  exact h h0.2

/-- The whole space is no neighbourhood of a knot without arcs. -/
theorem not_isTunnelNeighbourhood_univ (τ : Fin 0 → ℝ → M) :
    ¬ K.IsTunnelNeighbourhood τ univ := by
  rintro ⟨-, -, T, φ, -, -, -, -, hN⟩
  have h2 : T 0 (0, 2) ∈ T.closedTube := by
    have : T 0 (0, 2) ∈ (univ : Set M) := mem_univ _
    rw [hN] at this
    simpa using this
  obtain ⟨i, ⟨s, w⟩, ⟨-, hw⟩, he⟩ := mem_iUnion.1 h2
  obtain ⟨-, rfl, -⟩ := T.injective he
  simp at hw

/-- The complement of the cylinder and the slab leaves a bounded part of the model. -/
theorem tunnelModel_subset :
    tunnelModel ⊆ {q | 1 ≤ |q 2|} ∪ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 := by
  intro q hq
  by_cases hz : 1 ≤ |q 2|
  · exact Or.inl hz
  · refine Or.inr ?_
    have hu : q 0 ^ 2 + q 1 ^ 2 < 1 := by
      by_contra hc
      exact hz ((mem_tunnelModel_iff_of_one_le (not_lt.1 hc)).1 hq)
    have h2 : q 2 ^ 2 < 1 := by
      rw [← one_le_sq_iff_one_le_abs, not_le] at hz
      exact hz
    rw [mem_closedBall_zero_iff, ← abs_of_nonneg (norm_nonneg q), ← abs_two, ← sq_le_sq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    linarith

/-- A neighbourhood lies in a compact set. -/
theorem exists_isCompact_superset [T2Space M] (h : K.IsTunnelNeighbourhood τ N) :
    ∃ C, IsCompact C ∧ N ⊆ C := by
  obtain ⟨-, -, T, φ, hφ, -, hpre, -, rfl⟩ := h
  refine ⟨T.closedTube ∪ ⋃ i, φ i '' closedBall 0 2, T.isCompact_closedTube.union
    (isCompact_iUnion fun i => (isCompact_closedBall _ _).image (IsLocalDiffeomorph.contMDiff (hφ i).1).continuous), ?_⟩
  refine union_subset subset_union_left (iUnion_subset fun i => ?_)
  rintro _ ⟨q, hq, rfl⟩
  rcases tunnelModel_subset hq with hz | hb
  · left
    rw [← hpre i] at hz
    exact hz
  · exact Or.inr (mem_iUnion.2 ⟨i, q, hb, rfl⟩)

/-- **Non-example.**  A knot in euclidean space has no tunnel system with a handlebody exterior. -/
theorem tunnelNumber_euclidean (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    K.tunnelNumber = ⊤ := by
  refine iInf₂_eq_top.2 fun s hs => ?_
  obtain ⟨τ, N, h, hH⟩ := hs
  obtain ⟨C, hC, hNC⟩ := exists_isCompact_superset h
  refine absurd ?_ (noncompact_univ (EuclideanSpace ℝ (Fin 3)))
  refine (hC.union hH.isCompact).of_isClosed_subset isClosed_univ fun x _ => ?_
  by_cases hx : x ∈ N
  · exact Or.inl (hNC hx)
  · exact Or.inr (subset_closure hx)

/-- The round circle of the unit cube is such a knot. -/
theorem tunnelNumber_circle : Knot.VerticalTube.circle.tunnelNumber = ⊤ :=
  tunnelNumber_euclidean _

/-! ### The great circle of the three-sphere -/

/-- The standard handlebody of genus one. -/
theorem smoothHandlebody_one :
    smoothHandlebody 1 =
      {q | q 2 ^ 2 + (q 0 ^ 2 + q 1 ^ 2 - 5 / 9) ^ 2 ≤ (4 / 9) ^ 2} := by
  ext q
  simp only [smoothHandlebody, mem_ofPred_eq, Finset.univ_unique, Finset.prod_singleton,
    Fin.default_eq_zero, Fin.val_zero, Nat.cast_zero, Nat.cast_one]
  constructor <;> intro h <;> ring_nf at h ⊢ <;> linarith

/-- The closure of the complement of the standard closed tube. -/
theorem closure_compl_closedTube :
    closure (tube 0).closedTubeᶜ = {y : S3 | 1 / 2 ≤ y.1 2 ^ 2 + y.1 3 ^ 2} := by
  have hA : (tube 0).closedTubeᶜ = {y : S3 | 1 / 2 < y.1 2 ^ 2 + y.1 3 ^ 2} := by
    ext y; simp [mem_closedTube_tube_iff]
  rw [hA]
  refine subset_antisymm (closure_lt_subset_le continuous_const (by fun_prop)) fun y hy => ?_
  rw [mem_ofPred_eq] at hy
  rcases hy.lt_or_eq with hlt | heq
  · exact subset_closure hlt
  let v : ℕ → EuclideanSpace ℝ (Fin 4) := fun n =>
    !₂[y.1 0, y.1 1, (1 + 1 / ((n : ℝ) + 1)) * y.1 2, (1 + 1 / ((n : ℝ) + 1)) * y.1 3]
  have hy1 : ‖y.1‖ = 1 := norm_eq_of_mem_sphere y
  have hsq : y.1 0 ^ 2 + y.1 1 ^ 2 = 1 / 2 := by
    have h := EuclideanSpace.norm_sq_eq y.1
    rw [hy1, Fin.sum_univ_four] at h
    simp [sq_abs] at h
    linarith
  have hv : ∀ n, ‖v n‖ ^ 2 = 1 / 2 + (1 + 1 / ((n : ℝ) + 1)) ^ 2 / 2 := fun n => by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [v]
    simp [mul_pow]
    linear_combination hsq - (1 + ((n : ℝ) + 1)⁻¹) ^ 2 * heq
  have hpos : ∀ n, 0 < ‖v n‖ := fun n => by
    have : 0 < ‖v n‖ ^ 2 := by rw [hv n]; positivity
    nlinarith [norm_nonneg (v n)]
  let z : ℕ → S3 := fun n => ⟨‖v n‖⁻¹ • v n, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (hpos n).ne']⟩
  refine mem_closure_of_tendsto (f := z) (b := atTop) ?_ (Eventually.of_forall fun n => ?_)
  · rw [tendsto_subtype_rng]
    have he : y.1 = !₂[y.1 0, y.1 1, y.1 2, y.1 3] := by
      ext i; fin_cases i <;> rfl
    have h1 : Tendsto v atTop (nhds y.1) := by
      have hc : Continuous fun c : ℝ => (!₂[y.1 0, y.1 1, (1 + c) * y.1 2, (1 + c) * y.1 3] :
          EuclideanSpace ℝ (Fin 4)) := by fun_prop
      have h := (hc.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simp only [add_zero, one_mul, ← he] at h
      exact h
    have h2 := (h1.norm.inv₀ (by rw [hy1]; exact one_ne_zero)).smul h1
    simpa [hy1] using h2
  · have hc : 1 < (1 + 1 / ((n : ℝ) + 1)) ^ 2 :=
      one_lt_pow₀ (lt_add_of_pos_right 1 (by positivity)) two_ne_zero
    change 1 / 2 < (‖v n‖⁻¹ * (v n) 2) ^ 2 + (‖v n‖⁻¹ * (v n) 3) ^ 2
    have h23 : (v n) 2 ^ 2 + (v n) 3 ^ 2 = (1 + 1 / ((n : ℝ) + 1)) ^ 2 / 2 := by
      simp [v, mul_pow]
      linear_combination -(1 + ((n : ℝ) + 1)⁻¹) ^ 2 * heq
    rw [mul_pow, mul_pow, ← mul_add, h23, inv_pow, hv n, inv_mul_eq_div, lt_div_iff₀ (by positivity)]
    linarith

/-- The exterior of the great circle is a solid torus. -/
theorem isSmoothHandlebody_exterior :
    IsSmoothHandlebody 1 (closure (tube 0).closedTubeᶜ) := by
  refine ⟨exteriorMap, fun q => ?_, ?_, ?_⟩
  · have hq : q.1 ∈ smoothHandlebody 1 := q.2
    simp only [smoothHandlebody_one, mem_ofPred_eq] at hq
    exact isLocalDiffeomorphAt_exteriorMap (by nlinarith [sq_nonneg (q.1 2)])
  · refine injOn_exteriorMap.mono fun q hq => ?_
    rw [smoothHandlebody_one, mem_ofPred_eq] at hq
    rw [mem_ofPred_eq]
    nlinarith [sq_nonneg (q 2)]
  · rw [smoothHandlebody_one, image_exteriorMap, closure_compl_closedTube]

/-- **Value.**  The great circle, an unknot, has tunnel number `0`. -/
theorem tunnelNumber_greatCircle : greatCircle.tunnelNumber = 0 :=
  tunnelNumber_eq_zero_iff.2 ⟨tube 0, isSmoothHandlebody_exterior⟩

/-- The points of the semicircle. -/
theorem image_semicircle :
    semicircle '' Icc 0 1 = {y : S3 | y.1 1 = 0 ∧ y.1 3 = 0 ∧ 0 ≤ y.1 2} := by
  ext y
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨by simp [semicircle], by simp [semicircle], ?_⟩
    simpa [semicircle] using Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg Real.pi_pos.le hs.1) (mul_le_of_le_one_right Real.pi_pos.le hs.2)
  · rintro ⟨h1, h3, h2⟩
    have h := EuclideanSpace.norm_sq_eq y.1
    rw [norm_eq_of_mem_sphere y, Fin.sum_univ_four, h1, h3] at h
    simp [sq_abs] at h
    have hb : -1 ≤ y.1 0 ∧ y.1 0 ≤ 1 :=
      abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg (y.1 2)]))
    refine ⟨Real.arccos (y.1 0) / Real.pi,
      ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
        (div_le_one Real.pi_pos).2 (Real.arccos_le_pi _)⟩, Subtype.ext ?_⟩
    have hθ : Real.pi * (Real.arccos (y.1 0) / Real.pi) = Real.arccos (y.1 0) :=
      mul_div_cancel₀ _ Real.pi_ne_zero
    ext i
    fin_cases i <;> simp [semicircle, hθ, h1, h3]
    · exact Real.cos_arccos hb.1 hb.2
    · rw [Real.sin_arccos, show 1 - y.1 0 ^ 2 = y.1 2 ^ 2 by linarith, Real.sqrt_sq h2]

/-- A point of the standard tube over the parameter `a`, at real disc coordinate. -/
theorem coe_tube_apply_real (a r : ℝ) :
    (tube 0 0 (a, (r : ℂ))).1 =
      (Real.sqrt (1 + r ^ 2))⁻¹ • !₂[Real.cos a, Real.sin a, r, 0] := by
  change tubeFun 0 (a, (r : ℂ)) = _
  simp [tubeFun, rho, twist]

/-- The semicircle is the middle segment in the chart and two radial segments. -/
theorem image_semicircle_eq :
    semicircle '' Icc 0 1 = chartMap '' {q | q 0 = 0 ∧ q 1 = 0 ∧ |q 2| ≤ 1} ∪
      ((fun r : ℝ => tube 0 0 (0, (r : ℂ) * 1)) '' Icc 0 1 ∪
        (fun r : ℝ => tube 0 0 (Real.pi, (r : ℂ) * 1)) '' Icc 0 1) := by
  rw [image_semicircle]
  ext y
  constructor
  · rintro ⟨h1, h3, h2⟩
    have h := EuclideanSpace.norm_sq_eq y.1
    rw [norm_eq_of_mem_sphere y, Fin.sum_univ_four, h1, h3] at h
    simp [sq_abs] at h
    by_cases hA : |y.1 0| ≤ y.1 2
    · have hp : 0 < y.1 2 := lt_of_le_of_ne h2 fun e => by
        rw [← e, abs_nonpos_iff] at hA
        rw [hA, ← e] at h
        norm_num at h
      refine Or.inl ⟨!₂[0, 0, y.1 0 / y.1 2],
        ⟨by simp, by simp, by simpa [abs_div, abs_of_pos hp, div_le_one hp] using hA⟩,
        Subtype.ext ?_⟩
      have hs : Real.sqrt (1 + (y.1 0 / y.1 2) ^ 2) = (y.1 2)⁻¹ := by
        rw [div_pow, one_add_div (by positivity), Real.sqrt_div (by positivity),
          show y.1 2 ^ 2 + y.1 0 ^ 2 = 1 by linarith, Real.sqrt_one, Real.sqrt_sq h2, one_div]
      rw [coe_chartMap_axis (by simp) (by simp)]
      ext i
      fin_cases i <;> simp [hs, h1, h3]
      field_simp
    · rw [abs_le] at hA
      push Not at hA
      by_cases hB : 0 ≤ y.1 0
      · have hlt : y.1 2 < y.1 0 := by
          by_contra hc
          push Not at hc
          linarith [hA (by linarith)]
        have hp : 0 < y.1 0 := by linarith
        refine Or.inr (Or.inl ⟨y.1 2 / y.1 0,
          ⟨div_nonneg h2 hB, (div_le_one hp).2 hlt.le⟩, Subtype.ext ?_⟩)
        simp only [mul_one, coe_tube_apply_real]
        have hs : Real.sqrt (1 + (y.1 2 / y.1 0) ^ 2) = (y.1 0)⁻¹ := by
          rw [div_pow, one_add_div (by positivity), Real.sqrt_div (by positivity),
            show y.1 0 ^ 2 + y.1 2 ^ 2 = 1 by linarith, Real.sqrt_one, Real.sqrt_sq hB, one_div]
        ext i
        fin_cases i <;> simp [hs, h1, h3]
        field_simp
      · push Not at hB
        have hlt : y.1 2 < -y.1 0 := by
          by_contra hc
          push Not at hc
          linarith [hA (by linarith)]
        have hp : 0 < -y.1 0 := by linarith
        refine Or.inr (Or.inr ⟨y.1 2 / -y.1 0,
          ⟨div_nonneg h2 hp.le, (div_le_one hp).2 hlt.le⟩, Subtype.ext ?_⟩)
        simp only [mul_one, coe_tube_apply_real]
        have hs : Real.sqrt (1 + (y.1 2 / -y.1 0) ^ 2) = (-y.1 0)⁻¹ := by
          rw [div_pow, neg_sq, one_add_div (pow_ne_zero 2 (by linarith)),
            Real.sqrt_div (by positivity), show y.1 0 ^ 2 + y.1 2 ^ 2 = 1 by linarith,
            Real.sqrt_one, show y.1 0 ^ 2 = (-y.1 0) ^ 2 by ring, Real.sqrt_sq hp.le, one_div]
        ext i
        fin_cases i <;> simp [hs, h1, h3]
        field_simp [hB.ne]
  · rintro (⟨q, ⟨h0, h1, -⟩, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
    · rw [mem_ofPred_eq, coe_chartMap_axis h0 h1]
      exact ⟨by simp, by simp, by simp⟩
    all_goals
      rw [mem_ofPred_eq]
      simp only [mul_one, coe_tube_apply_real]
      refine ⟨by simp, by simp, ?_⟩
      simp
      exact mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) hr.1

/-- The one-tunnel neighbourhood of the great circle and the semicircle. -/
theorem isTunnelNeighbourhood_semicircle :
    greatCircle.IsTunnelNeighbourhood (fun _ : Fin 1 => semicircle)
      ((tube 0).closedTube ∪ chartMap '' tunnelModel) := by
  refine ⟨fun _ => ⟨?_, ?_, ?_⟩, fun i j hij => absurd (Subsingleton.elim i j) hij, tube 0,
    fun _ => chartMap, fun _ => ⟨isLocalDiffeomorph_chartMap, injective_chartMap⟩,
    fun i j hij => absurd (Subsingleton.elim i j) hij, fun _ => ?_,
    fun _ => ⟨0, Real.pi, 1, 1, norm_one, norm_one, image_semicircle_eq⟩, ?_⟩
  · exact (Continuous.subtype_mk (by fun_prop) _).continuousOn
  · intro a ha b hb hab
    have h := congrArg (fun y : S3 => y.1 0) hab
    simp [semicircle] at h
    have := Real.injOn_cos
      ⟨mul_nonneg Real.pi_pos.le ha.1, mul_le_of_le_one_right Real.pi_pos.le ha.2⟩
      ⟨mul_nonneg Real.pi_pos.le hb.1, mul_le_of_le_one_right Real.pi_pos.le hb.2⟩ h
    exact mul_left_cancel₀ Real.pi_ne_zero this
  · rw [range_greatCircle]
    ext s
    simp only [mem_inter_iff, mem_preimage, Sphere3.greatCircle, mem_ofPred_eq, semicircle,
      mem_insert_iff, mem_singleton_iff]
    simp
    constructor
    · rintro ⟨hs, h⟩
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h
      have hn' : (n : ℝ) = s := mul_right_cancel₀ Real.pi_ne_zero (hn.trans (mul_comm _ _))
      have h0 : (0 : ℤ) ≤ n := by exact_mod_cast hn' ▸ hs.1
      have h1 : n ≤ 1 := by exact_mod_cast hn' ▸ hs.2
      interval_cases n
      · exact Or.inl (by simpa using hn'.symm)
      · exact Or.inr (by simpa using hn'.symm)
    · rintro (rfl | rfl) <;> simp
  · ext q
    rw [mem_preimage, mem_closedTube_tube_iff, chartMap_mem_iff, mem_ofPred_eq]
  · simp [iUnion_const]

/-- The neighbourhood of the great circle and the semicircle read in the chart of
`Manifold3.TunnelOne`. -/
theorem isTunnelNeighbourhood_oneTunnel :
    greatCircle.IsTunnelNeighbourhood (fun _ : Fin 1 => semicircle)
      ((tube 0).closedTube ∪ TunnelOne.oneTunnelChart '' tunnelModel) := by
  obtain ⟨harc, hdis, -⟩ := isTunnelNeighbourhood_semicircle
  refine ⟨harc, hdis, tube 0, fun _ => TunnelOne.oneTunnelChart,
    fun _ => ⟨TunnelOne.isLocalDiffeomorph_oneTunnelChart, TunnelOne.injective_oneTunnelChart⟩,
    fun i j hij => absurd (Subsingleton.elim i j) hij, fun _ => ?_,
    fun _ => ⟨0, Real.pi, 1, 1, norm_one, norm_one, ?_⟩, by simp [iUnion_const]⟩
  · ext q
    rw [mem_preimage, mem_closedTube_tube_iff, TunnelOne.oneTunnelChart_mem_tube, mem_ofPred_eq]
  · rw [image_semicircle_eq]
    exact congrArg (· ∪ _) (image_congr fun q hq =>
      (TunnelOne.oneTunnelChart_axis hq.1 hq.2.1).symm)

/-- The exterior of the great circle with this tunnel is a handlebody of genus two. -/
theorem isSmoothHandlebody_oneTunnel :
    IsSmoothHandlebody 2
      (closure ((tube 0).closedTube ∪ TunnelOne.oneTunnelChart '' tunnelModel)ᶜ) := by
  have h : (tube 0).closedTube = {y : S3 | y.1 2 ^ 2 + y.1 3 ^ 2 ≤ 1 / 2} := by
    ext y
    rw [mem_closedTube_tube_iff, mem_ofPred_eq]
  rw [h]
  exact TunnelOne.isSmoothHandlebody_closure_compl

/-- **Value.**  The semicircle with a neighbourhood whose exterior is a handlebody of genus two is
a system of one tunnel of the great circle, which so has tunnel number at most `1`. -/
theorem tunnelNumber_greatCircle_le_one :
    greatCircle.IsTunnelNeighbourhood (fun _ : Fin 1 => semicircle)
        ((tube 0).closedTube ∪ TunnelOne.oneTunnelChart '' tunnelModel) ∧
      IsSmoothHandlebody 2
        (closure ((tube 0).closedTube ∪ TunnelOne.oneTunnelChart '' tunnelModel)ᶜ) ∧
      greatCircle.tunnelNumber ≤ 1 :=
  ⟨isTunnelNeighbourhood_oneTunnel, isSmoothHandlebody_oneTunnel,
    (tunnelNumber_le (t := 1) isTunnelNeighbourhood_oneTunnel isSmoothHandlebody_oneTunnel).trans
      Nat.cast_one.le⟩

/-- **Non-example.**  The tube around the great circle alone is no neighbourhood of the great
circle with the semicircle, whose midpoint is off the tube. -/
theorem not_isTunnelNeighbourhood_semicircle_tube :
    ¬ greatCircle.IsTunnelNeighbourhood (fun _ : Fin 1 => semicircle) (tube 0).closedTube := by
  intro h
  have hm := arc_subset h 0 (mem_image_of_mem semicircle (x := (1 / 2 : ℝ)) ⟨by norm_num,
    by norm_num⟩)
  rw [mem_closedTube_tube_iff] at hm
  simp [semicircle, ← div_eq_mul_inv] at hm
  norm_num at hm

end

end Knot.TunnelNumberSanity
