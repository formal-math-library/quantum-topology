import Canon.Other.Proofs.Lemmas.Manifold.Flow
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Limits
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SphereModel.Field
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SphereModel.Wells
import Canon.Other.Proofs.Lemmas.Manifold.OrientedSphereThree

/-!
# Flows of every genus on the three-sphere

In `ℝ³` the product of a field with `g + 1` wells, one with two wells and the linear one has
`2g + 2` sources, `3g + 1` saddles of index one and `g` of index two, all of one index at one
height. Cut off to the radial field outside a ball, it extends to the sphere with a single sink
at the pole. The height still increases along the orbits; so the branches into the saddles of
index one come from sources and those out of the saddles of index two go to the sink.

## Main results

* `exists_linearZeroFlow_sphere`: the sphere has a flow of each genus with one sink and branches
  to extrema.
-/

noncomputable section

open Set Filter Real
open scoped Manifold ContDiff Topology

namespace Canon

open SphereThree

/-- The product of the three fields. -/
def boxField (g : ℕ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[wellField g (p 0), wellField 1 (p 1), p 2]

/-- A squared radius beyond which the height increases along the radial field. -/
def boxBound (g : ℕ) : ℝ := 8 * g ^ 2 + 8 * g + 40

/-- The product field, cut off to the radial one. -/
def modelField (g : ℕ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  smoothTransition (boxBound g + 1 - sqLength p) • (boxField g p - p) + p

/-- The height on `ℝ³`. -/
def modelHeight (g : ℕ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  wellHeight g (p 0) + wellHeight 1 (p 1) + p 2 ^ 2 / 2

/-- The derivative of the height at `p` in the direction `v`. -/
def modelHeightRate (g : ℕ) (p v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  wellSlope g (p 0) * v 0 + wellSlope 1 (p 1) * v 1 + p 2 * v 2

/-- A point of the lattice of zeros. -/
def modelZeroPoint (jk : ℕ × ℕ) : EuclideanSpace ℝ (Fin 3) := !₂[(jk.1 : ℝ), (jk.2 : ℝ), 0]

/-- The lattice points at which `i` rates are negative. -/
def latticeIndices (g i : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (2 * g + 1) ×ˢ Finset.range 3).filter fun jk => jk.1 % 2 + jk.2 % 2 = i

variable {g : ℕ}

/-- Membership among the lattice points of an index. -/
theorem mem_latticeIndices {i : ℕ} {jk : ℕ × ℕ} :
    jk ∈ latticeIndices g i ↔ (jk.1 ≤ 2 * g ∧ jk.2 ≤ 2) ∧ jk.1 % 2 + jk.2 % 2 = i := by
  simp [latticeIndices, Nat.lt_succ_iff]

/-- The numbers of sources and of saddles of index one. -/
theorem card_latticeIndices (g : ℕ) :
    (latticeIndices g 0).card = 2 * (g + 1) ∧ (latticeIndices g 1).card = 3 * g + 1 := by
  have hsum : ∀ i, (latticeIndices g i).card = ∑ j ∈ Finset.range (2 * g + 1),
      ((Finset.range 3).filter fun k => j % 2 + k % 2 = i).card := fun i => by
    simp only [latticeIndices, Finset.card_filter, Finset.sum_product]
  rw [hsum, hsum]
  clear hsum
  induction g with
  | zero => decide
  | succ n ih =>
    have h1 : (2 * n + 1) % 2 = 1 := by omega
    have h2 : (2 * n + 1 + 1) % 2 = 0 := by omega
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring]
    simp only [Finset.sum_range_succ _ (2 * n + 1 + 1), Finset.sum_range_succ _ (2 * n + 1), h1, h2,
      ih.1, ih.2]
    rw [show ((Finset.range 3).filter fun k => 1 + k % 2 = 0).card = 0 by decide,
      show ((Finset.range 3).filter fun k => 0 + k % 2 = 0).card = 2 by decide,
      show ((Finset.range 3).filter fun k => 1 + k % 2 = 1).card = 2 by decide,
      show ((Finset.range 3).filter fun k => 0 + k % 2 = 1).card = 1 by decide]
    omega

/-- The field is smooth. -/
theorem contDiff_modelField (g : ℕ) : ContDiff ℝ ∞ (modelField g) := by
  have hp : ∀ l, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p l := fun l =>
    (EuclideanSpace.proj (𝕜 := ℝ) l).contDiff
  have hb : ContDiff ℝ ∞ (boxField g) := by
    refine contDiff_euclidean.2 fun l => ?_
    fin_cases l
    exacts [(contDiff_wellField g).comp (hp 0), (contDiff_wellField 1).comp (hp 1), hp 2]
  have hs : ContDiff ℝ ∞ sqLength := (((hp 0).pow 2).add ((hp 1).pow 2)).add ((hp 2).pow 2)
  exact ((smoothTransition.contDiff.comp (contDiff_const.sub hs)).smul
    (hb.sub contDiff_id)).add contDiff_id

/-- Far out the field is radial. -/
theorem modelField_eq_self {p : EuclideanSpace ℝ (Fin 3)}
    (hp : boxBound g + 1 < sqLength p) : modelField g p = p := by
  simp [modelField, smoothTransition.zero_of_nonpos (by linarith :
    boxBound g + 1 - sqLength p ≤ 0)]

/-- Inside the ball the field is the product. -/
theorem modelField_eq_boxField {p : EuclideanSpace ℝ (Fin 3)}
    (hp : sqLength p ≤ boxBound g) : modelField g p = boxField g p := by
  simp [modelField, smoothTransition.one_of_one_le (by linarith :
    1 ≤ boxBound g + 1 - sqLength p)]

/-- Away from the lattice of zeros the height increases along the field. -/
theorem modelHeightRate_pos {p : EuclideanSpace ℝ (Fin 3)}
    (hp : ∀ jk : ℕ × ℕ, jk.1 ≤ 2 * g → jk.2 ≤ 2 → p ≠ modelZeroPoint jk) :
    0 < modelHeightRate g p (modelField g p) := by
  set c := smoothTransition (boxBound g + 1 - sqLength p)
  have hlin : modelHeightRate g p (modelField g p) =
      c * modelHeightRate g p (boxField g p) + (1 - c) * modelHeightRate g p p := by
    simp [modelHeightRate, modelField, c]
    ring
  have hF : 0 < modelHeightRate g p (boxField g p) := by
    have n0 := wellSlope_mul_wellField_nonneg (n := g) (p 0)
    have n1 := wellSlope_mul_wellField_nonneg (n := 1) (p 1)
    have e : modelHeightRate g p (boxField g p) = wellSlope g (p 0) * wellField g (p 0) +
        wellSlope 1 (p 1) * wellField 1 (p 1) + p 2 * p 2 := by
      simp [modelHeightRate, boxField]
    rw [e]
    by_cases h0 : ∀ j : ℕ, j ≤ 2 * g → p 0 ≠ j
    · nlinarith [wellSlope_mul_wellField_pos h0]
    by_cases h1 : ∀ k : ℕ, k ≤ 2 * 1 → p 1 ≠ k
    · nlinarith [wellSlope_mul_wellField_pos h1]
    push Not at h0 h1
    obtain ⟨j, hj, hj'⟩ := h0
    obtain ⟨k, hk, hk'⟩ := h1
    have h2 : p 2 ≠ 0 := fun h => hp (j, k) hj hk (PiLp.ext fun l => by
      fin_cases l <;> simp [modelZeroPoint, hj', hk', h])
    nlinarith [mul_self_pos.2 h2]
  rw [hlin]
  by_cases hs : sqLength p ≤ boxBound g
  · have hc : c = 1 := smoothTransition.one_of_one_le (by linarith)
    simpa [hc] using hF
  · have hP : 0 < modelHeightRate g p p := by
      have a := sq_sub_le_wellSlope_mul g (p 0)
      have b := sq_sub_le_wellSlope_mul 1 (p 1)
      simp only [sqLength, boxBound, not_le] at hs
      simp only [modelHeightRate]
      push_cast at b
      nlinarith [sq_nonneg (p 2)]
    rcases (smoothTransition.nonneg (boxBound g + 1 - sqLength p)).eq_or_lt with h | h
    · simpa [c, ← h] using hP
    · exact add_pos_of_pos_of_nonneg (mul_pos h hF)
        (mul_nonneg (sub_nonneg.2 (smoothTransition.le_one _)) hP.le)

/-- The height at a lattice point. -/
theorem modelHeight_modelZeroPoint {i : ℕ} {jk : ℕ × ℕ} (h : jk ∈ latticeIndices g i) :
    modelHeight g (modelZeroPoint jk) = 2 * i - 2 := by
  obtain ⟨⟨hj, hk⟩, rfl⟩ := mem_latticeIndices.1 h
  have a := wellHeight_natCast hj
  have b := wellHeight_natCast (n := 1) (k := jk.2) (by omega)
  rcases Nat.mod_two_eq_zero_or_one jk.1 with e | e <;>
    rcases Nat.mod_two_eq_zero_or_one jk.2 with e' | e' <;>
      rw [neg_one_pow_eq_pow_mod_two, e] at a <;> rw [neg_one_pow_eq_pow_mod_two, e'] at b <;>
        simp [modelHeight, modelZeroPoint, a, b, e, e'] <;> norm_num

/-- At a lattice point the field has a linear zero with as many negative rates as odd
coordinates. -/
theorem isLinearZero_modelZeroPoint {i : ℕ} {jk : ℕ × ℕ} (h : jk ∈ latticeIndices g i) :
    IsLinearZero (sphereField (modelField g)) (toSphereThree (modelZeroPoint jk)) i := by
  obtain ⟨⟨hj, hk⟩, rfl⟩ := mem_latticeIndices.1 h
  obtain ⟨j, k⟩ := jk
  simp only at hj hk ⊢
  have hX : ∀ x ∈ Metric.ball (modelZeroPoint (j, k)) (1 / 16), modelField g x =
      !₂[(-1) ^ j * (x 0 - j), (-1) ^ k * (x 1 - k), x 2] := by
    intro x hx
    rw [mem_ball_iff_norm] at hx
    have hl : ∀ l, |(x - modelZeroPoint (j, k)) l| < 1 / 16 := fun l =>
      (PiLp.norm_apply_le _ l).trans_lt hx
    have h0 : |x 0 - j| < 1 / 16 := by simpa [modelZeroPoint] using hl 0
    have h1 : |x 1 - k| < 1 / 16 := by simpa [modelZeroPoint] using hl 1
    have h2 : |x 2| < 1 / 16 := by simpa [modelZeroPoint] using hl 2
    have hj' : (j : ℝ) ≤ 2 * g := by exact_mod_cast hj
    have hk' : (k : ℝ) ≤ 2 := by exact_mod_cast hk
    rw [modelField_eq_boxField, boxField, wellField_eq hj h0,
      wellField_eq (n := 1) (k := k) (by omega) h1]
    simp only [sqLength, boxBound]
    have nj := Nat.cast_nonneg (α := ℝ) j
    have ng := Nat.cast_nonneg (α := ℝ) g
    have nk := Nat.cast_nonneg (α := ℝ) k
    have b0 : x 0 ^ 2 ≤ (2 * g + 1) ^ 2 :=
      sq_le_sq' (by linarith [(abs_lt.1 h0).1]) (by linarith [(abs_lt.1 h0).2])
    have b1 : x 1 ^ 2 ≤ 3 ^ 2 :=
      sq_le_sq' (by linarith [(abs_lt.1 h1).1]) (by linarith [(abs_lt.1 h1).2])
    have b2 : x 2 ^ 2 ≤ 1 := by nlinarith [abs_lt.1 h2]
    nlinarith [Nat.cast_nonneg (α := ℝ) g]
  have hε : (0 : ℝ) < 1 / 16 := by norm_num
  rcases Nat.mod_two_eq_zero_or_one j with e | e <;>
    rcases Nat.mod_two_eq_zero_or_one k with e' | e' <;> rw [e, e']
  rotate_left
  · refine isLinearZero_toSphereThree (by norm_num) hε
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 3) 1)).toContinuousLinearEquiv
      fun x hx l => ?_
    rw [hX x hx, neg_one_pow_eq_pow_mod_two, e, neg_one_pow_eq_pow_mod_two (n := k), e']
    fin_cases l <;> simp [morseSign, modelZeroPoint, Equiv.swap_apply_def]
  all_goals
    refine isLinearZero_toSphereThree (by norm_num) hε (.refl ℝ _) fun x hx l => ?_
    rw [hX x hx, neg_one_pow_eq_pow_mod_two, e, neg_one_pow_eq_pow_mod_two (n := k), e']
    fin_cases l <;> simp [morseSign, modelZeroPoint]

/-- The zeros of the model on the sphere, by their numbers of negative rates. -/
def modelZeros (g i : ℕ) : Finset SphereThree :=
  if i = 3 then {northPole} else (latticeIndices g i).image (toSphereThree ∘ modelZeroPoint)

/-- The height on the sphere, bounded by its value zero at the pole. -/
def modelLevel (g : ℕ) : SphereThree → ℝ :=
  extendAtPole (fun p => -(modelHeight g p + 3)⁻¹) 0

/-- The height stays above `-3`. -/
theorem modelHeight_add_three_pos (g : ℕ) (p : EuclideanSpace ℝ (Fin 3)) :
    0 < modelHeight g p + 3 := by
  have := neg_one_le_wellHeight g (p 0)
  have := neg_one_le_wellHeight 1 (p 1)
  unfold modelHeight
  nlinarith [sq_nonneg (p 2)]

/-- The height on the sphere is continuous. -/
theorem continuous_modelLevel (g : ℕ) : Continuous (modelLevel g) := by
  have hw : ∀ n, Continuous (wellHeight n) := fun n =>
    continuous_iff_continuousAt.2 fun x => (hasDerivAt_wellHeight n x).continuousAt
  have hp : ∀ l, Continuous fun p : EuclideanSpace ℝ (Fin 3) => p l := fun l =>
    (EuclideanSpace.proj (𝕜 := ℝ) l).continuous
  have hV : Continuous fun p => modelHeight g p + 3 :=
    ((((hw g).comp (hp 0)).add ((hw 1).comp (hp 1))).add
      (((hp 2).pow 2).div_const 2)).add continuous_const
  refine continuous_extendAtPole
    (hV.inv₀ fun p => (modelHeight_add_three_pos g p).ne').neg ?_
  have htop : Tendsto (fun p => modelHeight g p + 3) (cocompact _) atTop := by
    refine tendsto_atTop_mono (f := fun p => ‖p‖ ^ 2 / 2 - (4 * g ^ 2 + 6)) (fun p => ?_) ?_
    · have a := sq_half_sub_le_wellHeight g (p 0)
      have b := sq_half_sub_le_wellHeight 1 (p 1)
      push_cast at b
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [norm_eq_abs, sq_abs, modelHeight]
      linarith
    · exact tendsto_atTop_add_const_right _ _
        (((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop).atTop_div_const
          two_pos)
  simpa using htop.inv_tendsto_atTop.neg

/-- The height at a zero is fixed by its index. -/
theorem modelLevel_of_mem {i : ℕ} {q : SphereThree} (hq : q ∈ modelZeros g i) :
    (i = 0 ∧ modelLevel g q = -1) ∨ (i = 1 ∧ modelLevel g q = -(1 / 3)) ∨
      (i = 2 ∧ modelLevel g q = -(1 / 5)) ∨ (i = 3 ∧ modelLevel g q = 0) := by
  unfold modelZeros at hq
  split_ifs at hq with hi
  · obtain rfl := Finset.mem_singleton.1 hq
    exact .inr (.inr (.inr ⟨hi, if_pos rfl⟩))
  · obtain ⟨jk, hjk, rfl⟩ := Finset.mem_image.1 hq
    have h := mem_latticeIndices.1 hjk
    rw [modelLevel, extendAtPole, Function.comp_apply, if_neg (toSphereThree_ne_northPole _),
      ofSphereThree_toSphereThree, modelHeight_modelZeroPoint hjk]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> norm_num

/-- Where the field does not vanish the height increases; so its zeros are the listed ones. -/
theorem modelHeightRate_pos_of_forall {p : EuclideanSpace ℝ (Fin 3)}
    (hp : ∀ i, toSphereThree p ∉ modelZeros g i) :
    0 < modelHeightRate g p (modelField g p) := by
  refine modelHeightRate_pos fun jk hj hk e => hp (jk.1 % 2 + jk.2 % 2) ?_
  rw [modelZeros, if_neg (by omega)]
  exact Finset.mem_image.2 ⟨jk, mem_latticeIndices.2 ⟨⟨hj, hk⟩, rfl⟩, by rw [e]; rfl⟩

/-- The zeros of the field on the sphere. -/
theorem sphereField_modelField_eq_zero_iff {q : SphereThree} :
    sphereField (modelField g) q = 0 ↔ ∃ i, q ∈ modelZeros g i := by
  constructor
  · intro h
    by_cases hq : q = northPole
    · exact ⟨3, by simp [modelZeros, hq]⟩
    by_contra hne
    push Not at hne
    have h0 := differential_ofSphereThree_sphereField (X := modelField g) hq
    rw [h, map_zero] at h0
    have := modelHeightRate_pos_of_forall (g := g) (p := ofSphereThree q)
      (by rwa [toSphereThree_ofSphereThree hq])
    rw [← h0] at this
    simp [modelHeightRate] at this
  · rintro ⟨i, hi⟩
    unfold modelZeros at hi
    split_ifs at hi
    · rw [Finset.mem_singleton.1 hi, sphereField_northPole]
    · obtain ⟨jk, hjk, rfl⟩ := Finset.mem_image.1 hi
      obtain ⟨-, φ, hφ, hp, h0, hX⟩ := isLinearZero_modelZeroPoint hjk
      have hm : φ.MDifferentiable (𝓡 3) (𝓡 3) :=
        ⟨(contMDiffOn_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp),
          (contMDiffOn_symm_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp)⟩
      have hd : Function.Injective
          (differential (𝓡 3) (𝓡 3) φ (toSphereThree (modelZeroPoint jk))) :=
        (hm.mfderiv_bijective hp).1
      refine hd ?_
      rw [map_zero]
      ext l
      exact (hX _ hp l).trans (by simp [h0])

/-- Away from its zeros the height increases strictly along the orbits. -/
theorem strictMono_modelLevel {φ : ℝ → SphereThree → SphereThree}
    (hφ : IsFlowOf φ (sphereField (modelField g)))
    (hs : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun q => (⟨q, sphereField (modelField g) q⟩ : TangentBundle (𝓡 3) SphereThree))
    {y : SphereThree} (hy : sphereField (modelField g) y ≠ 0) :
    StrictMono fun t => modelLevel g (φ t y) := by
  set X := modelField g
  have hne : ∀ t, sphereField X (φ t y) ≠ 0 := fun t h => hy <| by
    have e := hφ.eq_self_of_field_eq_zero hs h (-t)
    rw [hφ.neg_apply] at e
    exact e ▸ h
  have hN : ∀ t, φ t y ≠ northPole := fun t h => hne t (by rw [h, sphereField_northPole])
  set γ := fun t => ofSphereThree (φ t y)
  have hV : StrictMono fun t => modelHeight g (γ t) := by
    refine strictMono_of_hasDerivAt_pos
      (f' := fun t => modelHeightRate g (γ t) (X (γ t))) (fun t => ?_) fun t => ?_
    · have h := hasDerivAt_ofSphereThree_comp (hN t) (hφ.isIntegralCurve y t)
      have hl : ∀ l, HasDerivAt (fun s => γ s l) (X (γ t) l) t := fun l =>
        (EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt.comp_hasDerivAt t h
      exact ((((hasDerivAt_wellHeight g _).comp t (hl 0)).add
        ((hasDerivAt_wellHeight 1 _).comp t (hl 1))).add
        (((hl 2).fun_pow 2).div_const 2)).congr_deriv (by simp [modelHeightRate]; ring)
    · refine modelHeightRate_pos_of_forall fun i hi => hne t ?_
      rw [toSphereThree_ofSphereThree (hN t)] at hi
      exact sphereField_modelField_eq_zero_iff.2 ⟨i, hi⟩
  intro a b hab
  simp only [modelLevel, extendAtPole, if_neg (hN _), neg_lt_neg_iff]
  exact inv_strictAnti₀ (modelHeight_add_three_pos g _) (by linarith [hV hab])

/-- The three-sphere has, for every genus, a flow with linear zeros whose saddle branches go to
extrema and which has one sink. -/
theorem exists_linearZeroFlow_sphere (g : ℕ) :
    ∃ H : LinearZeroFlow orientedSphereThree,
      H.HasBranchesToExtrema ∧ (H.zeros 3).card = 1 ∧ H.genus = g := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 4)
  have hs := contMDiff_sphereField (contDiff_modelField g)
    (fun p (hp : boxBound g + 1 < sqLength p) => modelField_eq_self hp)
  obtain ⟨φ, hc, h0, hadd, hint⟩ := exists_flow hs
  have hF : IsFlowOf φ (sphereField (modelField g)) := ⟨hc, h0, hadd, hint⟩
  set C := {q : SphereThree | sphereField (modelField g) q = 0}
  have hC : C.Finite := by
    refine ((Set.finite_Iio 4).biUnion fun i _ => (modelZeros g i).finite_toSet).subset
      fun q hq => ?_
    obtain ⟨i, hi⟩ := sphereField_modelField_eq_zero_iff.1 hq
    exact mem_biUnion (mem_Iio.2 (by
      rcases modelLevel_of_mem hi with h | h | h | h <;> omega)) hi
  have hfix : ∀ p ∈ C, ∀ t, φ t p = p := fun p hp t => hF.eq_self_of_field_eq_zero hs hp t
  have hmono : ∀ y ∉ C, StrictMono fun t => modelLevel g (φ t y) := fun y hy =>
    strictMono_modelLevel hF hs hy
  have hfwd := exists_tendsto_atTop_of_strictMono hF.continuous hF.map_add
    (continuous_modelLevel g) hC hfix hmono
  have hbwd : ∀ y, ∃ p ∈ C, Tendsto (fun t => φ t y) atBot (𝓝 p) := fun y => by
    obtain ⟨p, hp, h⟩ := exists_tendsto_atTop_of_strictMono hF.reverse.continuous
      hF.reverse.map_add (continuous_modelLevel g).neg hC (fun p hp t => hfix p hp (-t))
      (fun z hz a b hab => neg_lt_neg (hmono z hz (neg_lt_neg hab))) y
    exact ⟨p, hp, by simpa [Function.comp_def] using h.comp tendsto_neg_atBot_atTop⟩
  -- The height of a non-constant orbit lies strictly between those of its limits.
  have hlt : ∀ {x q : SphereThree}, Tendsto (fun t => φ t x) atTop (𝓝 q) → x ≠ q →
      ∀ {p}, Tendsto (fun t => φ t x) atBot (𝓝 p) →
        modelLevel g p < modelLevel g x ∧ modelLevel g x < modelLevel g q := by
    intro x q hq hne p hp
    have hx : x ∉ C := fun h => hne (tendsto_nhds_unique
      (by simp [hfix x h]) hq)
    have hm := hmono x hx
    have h1 := hm.monotone.ge_of_tendsto (((continuous_modelLevel g).tendsto q).comp hq) 1
    have h2 := hm.monotone.le_of_tendsto (((continuous_modelLevel g).tendsto p).comp hp) (-1)
    have h3 : modelLevel g (φ (-1) x) < modelLevel g (φ 0 x) := hm (by norm_num)
    have h4 : modelLevel g (φ 0 x) < modelLevel g (φ 1 x) := hm one_pos
    rw [h0] at h3 h4
    exact ⟨h2.trans_lt h3, h4.trans_le h1⟩
  have hz : ∀ i, ∀ q ∈ modelZeros g i, IsLinearZero (sphereField (modelField g)) q i := by
    intro i q hq
    by_cases hi : i = 3
    · subst hi
      rw [modelZeros, if_pos rfl] at hq
      obtain rfl : q = northPole := Finset.mem_singleton.1 hq
      exact isLinearZero_northPole fun p hp => modelField_eq_self hp
    · rw [modelZeros, if_neg hi] at hq
      obtain ⟨jk, hjk, rfl⟩ := Finset.mem_image.1 hq
      exact isLinearZero_modelZeroPoint hjk
  have hinj : Function.Injective (toSphereThree ∘ modelZeroPoint) :=
    toSphereThree_injective.comp fun a b h => by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
      simp [modelZeroPoint] at h0 h1
      exact Prod.ext h0 h1
  have hgenus : ((modelZeros g 1).card : ℤ) - (modelZeros g 0).card + 1 = g := by
    rw [modelZeros, if_neg (by omega), modelZeros, if_neg (by omega),
      Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hinj,
      (card_latticeIndices g).1, (card_latticeIndices g).2]
    push_cast
    ring
  refine ⟨LinearZeroFlow.mk (M := orientedSphereThree) (sphereField (modelField g)) φ
    (modelZeros g) hF hs hz (fun q hq => sphereField_modelField_eq_zero_iff.1 hq) hbwd hfwd,
    ⟨?_, ?_⟩, (congrArg Finset.card (if_pos rfl)).trans (Finset.card_singleton _), hgenus⟩
  · intro x q hq hne hlim
    obtain ⟨p, hp, hb⟩ := hbwd x
    obtain ⟨i, hi⟩ := sphereField_modelField_eq_zero_iff.1 hp
    refine ⟨p, ?_, hb⟩
    have h := (hlt hlim hne hb).1.trans (hlt hlim hne hb).2
    rcases modelLevel_of_mem hi with ⟨rfl, -⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩
    · exact hi
    all_goals
      rcases modelLevel_of_mem hq with ⟨h', -⟩ | ⟨-, e'⟩ | ⟨h', -⟩ | ⟨h', -⟩ <;>
        first | omega | (rw [e, e'] at h; norm_num at h)
  · intro x q hq hne hlim
    obtain ⟨p, hp, hb⟩ := hfwd x
    obtain ⟨i, hi⟩ := sphereField_modelField_eq_zero_iff.1 hp
    refine ⟨p, ?_, hb⟩
    have hxp : x ≠ p := fun e => hne (tendsto_nhds_unique (f := fun t => φ t x) (l := atBot)
      (by subst e; simp only [hfix x hp]; exact tendsto_const_nhds) hlim)
    have h := (hlt hb hxp hlim).1.trans (hlt hb hxp hlim).2
    rcases modelLevel_of_mem hi with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨rfl, -⟩
    all_goals first
      | exact hi
      | (rcases modelLevel_of_mem hq with ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, e'⟩ | ⟨h', -⟩ <;>
          first | omega | (rw [e, e'] at h; norm_num at h))

end Canon
