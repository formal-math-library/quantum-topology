import Canon.Lemmas.Topology.MappingTorus.Basic
import Canon.Lemmas.Topology.MappingTorus.Bundle
import Canon.Manifold3.TorusBundle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.LocalAtTarget

/-!
# Shears level by level

The torus times the circle less `2 * m` horizontal circles, at the levels `exp (πik / m)`
alternately in the two directions, is the mapping torus of a product of elementary shears less as
many circles: past the level `k` the torus is sheared along the `k`th direction by the argument of
the point `(1 - τ) + τ c`, `c` the coordinate across, which vanishes on the circle only.

## Main definitions

* `Canon.TorusNecklace.levelMap`: the shears;
* `Canon.TorusNecklace.sweepHomeomorph`: the identification of the complements;
* `Canon.TorusNecklace.ringTube`: the tubes about the circles in the mapping torus.

## Main results

* `Canon.TorusNecklace.isOpenEmbedding_ringTube`.
-/

noncomputable section

open Set Topology Metric
open scoped MatrixGroups Manifold ContDiff

namespace Canon.TorusNecklace

/-- A point of the torus. -/
abbrev Pt : Type := Circle × Circle

/-- The coordinate of the torus across the ring of number `k`. -/
def cross (k : ℤ) (p : Pt) : Circle := if Even k then p.1 else p.2

/-- The coordinate of the torus along the ring of number `k`. -/
def along (k : ℤ) (p : Pt) : Circle := if Even k then p.2 else p.1

/-- The point with given coordinates across and along. -/
def point (k : ℤ) (c d : Circle) : Pt := if Even k then (c, d) else (d, c)

theorem point_cross_along (k : ℤ) (p : Pt) : point k (cross k p) (along k p) = p := by
  unfold point cross along; split_ifs <;> rfl

theorem cross_point (k : ℤ) (c d : Circle) : cross k (point k c d) = c := by
  unfold point cross; split_ifs <;> rfl

theorem along_point (k : ℤ) (c d : Circle) : along k (point k c d) = d := by
  unfold point along; split_ifs <;> rfl

theorem continuous_cross (k : ℤ) : Continuous (cross k) := by
  unfold cross; split_ifs <;> fun_prop

theorem continuous_along (k : ℤ) : Continuous (along k) := by
  unfold along; split_ifs <;> fun_prop

theorem continuous_point (k : ℤ) : Continuous fun q : Circle × Circle => point k q.1 q.2 := by
  unfold point; split_ifs <;> fun_prop

/-- The chord from `1` to a point of the circle. -/
def chord (c : Circle) (τ : ℝ) : ℂ := (1 - τ : ℝ) + (τ : ℝ) * c

theorem chord_ne_zero {c : Circle} {τ : ℝ} (h : τ ∈ Icc (0 : ℝ) 1)
    (hc : c = Circle.exp Real.pi → τ ≠ 1 / 2) : chord c τ ≠ 0 := by
  intro e
  have e1 : ((τ - 1 : ℝ) : ℂ) = (τ : ℂ) * c := by
    rw [chord] at e; push_cast at e ⊢; linear_combination -e
  have hn := congrArg norm e1
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonpos (by linarith [h.2]), abs_of_nonneg h.1] at hn
  refine hc (Circle.ext ?_) (by linarith)
  have hτ : τ = 1 / 2 := by linarith
  rw [hτ] at e1
  rw [Circle.coe_exp, Complex.exp_pi_mul_I]
  push_cast at e1
  linear_combination -2 * e1

theorem continuous_chord : Continuous fun q : Circle × ℝ => chord q.1 q.2 := by
  unfold chord; fun_prop

/-- The direction of the chord. -/
def twist (c : Circle) (τ : ℝ) : Circle := Circle.exp (chord c τ).arg

theorem twist_zero (c : Circle) : twist c 0 = 1 := by simp [twist, chord]

theorem twist_one (c : Circle) : twist c 1 = c := by simp [twist, chord, Circle.exp_arg]

theorem coe_twist {c : Circle} {τ : ℝ} (h : chord c τ ≠ 0) :
    (twist c τ : ℂ) = chord c τ / ‖chord c τ‖ := by
  rw [twist, Circle.coe_exp, eq_div_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h)),
    mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I _

theorem continuousOn_twist :
    ContinuousOn (fun q : Circle × ℝ => twist q.1 q.2) {q | chord q.1 q.2 ≠ 0} := by
  intro q hq
  refine ContinuousAt.continuousWithinAt (IsInducing.subtypeVal.continuousAt_iff.2 ?_)
  have hc := continuous_chord.continuousAt (x := q)
  refine (hc.div (Complex.continuous_ofReal.continuousAt.comp hc.norm)
    (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hq))).congr ?_
  filter_upwards [(isOpen_ne.preimage continuous_chord).mem_nhds hq] with q' hq'
  exact (coe_twist hq').symm

/-- The shear along the ring of number `k` by a power of the twist. -/
def shear (k e : ℤ) (τ : ℝ) (p : Pt) : Pt :=
  point k (cross k p) (along k p * twist (cross k p) τ ^ e)

theorem cross_shear (k e : ℤ) (τ : ℝ) (p : Pt) : cross k (shear k e τ p) = cross k p :=
  cross_point _ _ _

theorem shear_shear (k e e' : ℤ) (τ : ℝ) (p : Pt) :
    shear k e τ (shear k e' τ p) = shear k (e' + e) τ p := by
  simp only [shear, cross_point, along_point]
  rw [zpow_add, mul_assoc]

theorem shear_zero (k : ℤ) (τ : ℝ) (p : Pt) : shear k 0 τ p = p := by
  simp [shear, point_cross_along]

theorem shear_zero_param (k e : ℤ) (p : Pt) : shear k e 0 p = p := by
  simp [shear, twist_zero, point_cross_along]

/-- The matrix of the shear along the ring of number `k`. -/
def shearMatrix (k e : ℤ) : SL(2, ℤ) :=
  if Even k then ⟨!![1, 0; e, 1], by simp [Matrix.det_fin_two_of]⟩
  else ⟨!![1, e; 0, 1], by simp [Matrix.det_fin_two_of]⟩

theorem torusAutomorphism_mul_apply (A B : SL(2, ℤ)) (x : Pt) :
    Manifold3.torusAutomorphism (A * B) x =
      Manifold3.torusAutomorphism A (Manifold3.torusAutomorphism B x) := by
  show Torus.linMap _ _ _ _ x = Torus.linMap _ _ _ _ (Torus.linMap _ _ _ _ x)
  rw [Torus.linMap_comp]
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

theorem torusAutomorphism_one (x : Pt) : Manifold3.torusAutomorphism 1 x = x := by
  show Torus.linMap _ _ _ _ x = x
  simp [Torus.linMap]

theorem torusAutomorphism_inv_apply (A : SL(2, ℤ)) (x : Pt) :
    Manifold3.torusAutomorphism A⁻¹ (Manifold3.torusAutomorphism A x) = x := by
  rw [← torusAutomorphism_mul_apply, inv_mul_cancel, torusAutomorphism_one]

theorem torusAutomorphism_apply_inv (A : SL(2, ℤ)) (x : Pt) :
    Manifold3.torusAutomorphism A (Manifold3.torusAutomorphism A⁻¹ x) = x := by
  rw [← torusAutomorphism_mul_apply, mul_inv_cancel, torusAutomorphism_one]

theorem continuous_torusAutomorphism (A : SL(2, ℤ)) :
    Continuous (Manifold3.torusAutomorphism A) :=
  (Manifold3.torusAutomorphism A).continuous

theorem shear_one_param (k e : ℤ) (p : Pt) :
    shear k e 1 p = Manifold3.torusAutomorphism (shearMatrix k e) p := by
  show _ = Torus.linMap _ _ _ _ p
  unfold shear shearMatrix point cross along Torus.linMap
  split_ifs with h <;> simp [h, twist_one, mul_comm]

theorem shearMatrix_neg (k e : ℤ) : shearMatrix k (-e) = (shearMatrix k e)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left (Subtype.ext ?_)
  show (shearMatrix k (-e) : Matrix (Fin 2) (Fin 2) ℤ) * shearMatrix k e = 1
  by_cases h : Even k <;> simp [shearMatrix, h, Matrix.one_fin_two]

variable (m : ℕ) (e : ℤ → ℤ)

/-- The product of the first `n` shears. -/
def partialWord (n : ℕ) : SL(2, ℤ) :=
  ((List.range n).map fun i => shearMatrix i (e i)).prod

/-- The product of all shears of a period. -/
def monodromy : SL(2, ℤ) := partialWord e (2 * m)

/-- The product of the shears up to the level `k`, for every integer. -/
def sweep (k : ℤ) : SL(2, ℤ) :=
  monodromy m e ^ (k / (2 * m : ℤ)) * partialWord e (k % (2 * m : ℤ)).toNat

theorem partialWord_succ (n : ℕ) :
    partialWord e (n + 1) = partialWord e n * shearMatrix n (e n) := by
  simp [partialWord, List.range_succ]

variable {e} [NeZero m]

theorem two_m_pos : (0 : ℤ) < 2 * m := by
  have := Nat.pos_of_ne_zero (NeZero.ne m); omega

theorem sweep_succ (he : Function.Periodic e (2 * m)) (k : ℤ) :
    sweep m e (k + 1) = sweep m e k * shearMatrix k (e k) := by
  have hM := two_m_pos m
  have hr0 := Int.emod_nonneg k hM.ne'
  have hr1 := Int.emod_lt_of_pos k hM
  have hk := Int.emod_add_mul_ediv k (2 * m)
  have hs : shearMatrix k (e k) =
      shearMatrix ((k % (2 * m : ℤ)).toNat : ℤ) (e (k % (2 * m : ℤ)).toNat) := by
    rw [Int.toNat_of_nonneg hr0]
    have hek : e k = e (k % (2 * m : ℤ)) := by
      have := he.int_mul (k / (2 * m : ℤ)) (k % (2 * m : ℤ))
      rw [Int.cast_id] at this
      rw [← this]
      congr 1
      linarith [hk]
    have hp : Even k ↔ Even (k % (2 * m : ℤ)) := by
      conv_lhs => rw [← hk]
      simp [Int.even_add, mul_assoc]
    simp only [shearMatrix, hek, hp]
  rw [hs, sweep, sweep, mul_assoc, ← partialWord_succ]
  rcases lt_or_ge (k % (2 * m : ℤ) + 1) (2 * m) with h | h
  · have e1 : (k + 1) / (2 * m : ℤ) = k / (2 * m) ∧ (k + 1) % (2 * m : ℤ) = k % (2 * m) + 1 :=
      (Int.ediv_emod_unique hM).2 ⟨by linarith, by omega, h⟩
    rw [e1.1, e1.2]
    congr 2
    omega
  · have e1 : (k + 1) / (2 * m : ℤ) = k / (2 * m) + 1 ∧ (k + 1) % (2 * m : ℤ) = 0 :=
      (Int.ediv_emod_unique hM).2 ⟨by rw [mul_add, mul_one]; linarith, le_rfl, hM⟩
    rw [e1.1, e1.2, zpow_add_one, mul_assoc]
    congr 1
    simp only [Int.toNat_zero, monodromy]
    rw [show partialWord e 0 = 1 from rfl, mul_one]
    congr 1
    omega

theorem sweep_add_period (k : ℤ) : sweep m e (k + 2 * m) = monodromy m e * sweep m e k := by
  have h1 : (k + 2 * m) / (2 * m : ℤ) = k / (2 * m) + 1 := by
    rw [Int.add_ediv_of_dvd_right dvd_rfl, Int.ediv_self (two_m_pos m).ne']
  rw [sweep, sweep, h1, Int.add_emod_right, zpow_add_one, ← mul_assoc,
    (Commute.self_zpow (monodromy m e) (k / (2 * m : ℤ))).eq]

omit [NeZero m] in
theorem sweep_zero : sweep m e 0 = 1 := by
  simp [sweep, partialWord]

/-- The ring whose band contains the level `v`. -/
def nearestLevel (v : ℝ) : ℤ := ⌊v + 1 / 2⌋

/-- The parameter of the twist in the band of the ring of number `k`. -/
def bandParam (k : ℤ) (v : ℝ) : ℝ := max 0 (min 1 (2 * (v - k) + 1 / 2))

theorem bandParam_mem (k : ℤ) (v : ℝ) : bandParam k v ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem bandParam_eq_half_iff {k : ℤ} {v : ℝ} : bandParam k v = 1 / 2 ↔ v = k := by
  constructor
  · intro h
    unfold bandParam at h
    rcases max_choice (0 : ℝ) (min 1 (2 * (v - k) + 1 / 2)) with e | e <;> rw [e] at h
    · norm_num at h
    rcases min_choice (1 : ℝ) (2 * (v - k) + 1 / 2) with e' | e' <;> rw [e'] at h
    · norm_num at h
    · linarith
  · rintro rfl; norm_num [bandParam]

theorem bandParam_of_abs_le {k : ℤ} {v : ℝ} (h : |v - k| ≤ 1 / 4) :
    bandParam k v = 2 * (v - k) + 1 / 2 := by
  obtain ⟨h0, h1⟩ := abs_le.1 h
  rw [bandParam, min_eq_right (by linarith), max_eq_right (by linarith)]

theorem continuous_bandParam (k : ℤ) : Continuous (bandParam k) := by
  unfold bandParam; fun_prop

/-- Off the rings. -/
def offRings : Set (Pt × ℝ) := {x | ∀ k : ℤ, x.2 = k → cross k x.1 ≠ Circle.exp Real.pi}

variable (e) in
/-- The shear in the band of the ring of number `k`, after those below it. -/
def bandMap (k : ℤ) (x : Pt × ℝ) : Pt :=
  Manifold3.torusAutomorphism (sweep m e k) (shear k (e k) (bandParam k x.2) x.1)

variable (e) in
/-- The inverse of `bandMap`. -/
def bandInv (k : ℤ) (x : Pt × ℝ) : Pt :=
  shear k (-e k) (bandParam k x.2) (Manifold3.torusAutomorphism (sweep m e k)⁻¹ x.1)

variable (e) in
/-- The shears of all bands together. -/
def levelMap (x : Pt × ℝ) : Pt := bandMap m e (nearestLevel x.2) x

variable (e) in
/-- The inverse of `levelMap`. -/
def levelInv (x : Pt × ℝ) : Pt := bandInv m e (nearestLevel x.2) x

omit [NeZero m] in
theorem bandInv_bandMap (k : ℤ) (x : Pt × ℝ) : bandInv m e k (bandMap m e k x, x.2) = x.1 := by
  rw [bandInv, bandMap, torusAutomorphism_inv_apply, shear_shear, add_neg_cancel, shear_zero]

omit [NeZero m] in
theorem bandMap_bandInv (k : ℤ) (x : Pt × ℝ) : bandMap m e k (bandInv m e k x, x.2) = x.1 := by
  rw [bandMap, bandInv, shear_shear, neg_add_cancel, shear_zero, torusAutomorphism_apply_inv]

omit [NeZero m] in
theorem levelInv_levelMap (x : Pt × ℝ) : levelInv m e (levelMap m e x, x.2) = x.1 :=
  bandInv_bandMap m _ x

omit [NeZero m] in
theorem levelMap_levelInv (x : Pt × ℝ) : levelMap m e (levelInv m e x, x.2) = x.1 :=
  bandMap_bandInv m _ x

theorem nearestLevel_cases {k : ℤ} {v : ℝ} (h : v ∈ Icc ((k : ℝ) - 1 / 2) (k + 1 / 2)) :
    nearestLevel v = k ∨ (v = k + 1 / 2 ∧ nearestLevel v = k + 1) := by
  rcases h.2.eq_or_lt with e | e
  · refine Or.inr ⟨e, ?_⟩
    rw [nearestLevel, e, show (k : ℝ) + 1 / 2 + 1 / 2 = ((k + 1 : ℤ) : ℝ) by push_cast; ring,
      Int.floor_intCast]
  · exact Or.inl (Int.floor_eq_iff.2 ⟨by linarith [h.1], by linarith⟩)

theorem mem_band_nearestLevel (v : ℝ) :
    v ∈ Icc ((nearestLevel v : ℝ) - 1 / 2) (nearestLevel v + 1 / 2) := by
  have h0 := Int.floor_le (v + 1 / 2)
  have h1 := Int.lt_floor_add_one (v + 1 / 2)
  rw [nearestLevel]
  exact ⟨by linarith, by linarith⟩

theorem levelMap_eq (he : Function.Periodic e (2 * m)) {k : ℤ} {x : Pt × ℝ}
    (h : x.2 ∈ Icc ((k : ℝ) - 1 / 2) (k + 1 / 2)) :
    levelMap m e x = bandMap m e k x ∧ levelInv m e x = bandInv m e k x := by
  rcases nearestLevel_cases h with h' | ⟨hv, h'⟩
  · exact ⟨by rw [levelMap, h'], by rw [levelInv, h']⟩
  · have p0 : bandParam (k + 1) x.2 = 0 := by rw [bandParam, hv]; push_cast; norm_num
    have p1 : bandParam k x.2 = 1 := by rw [bandParam, hv]; norm_num
    constructor
    · rw [levelMap, h', bandMap, bandMap, p0, p1, shear_zero_param, shear_one_param,
        ← torusAutomorphism_mul_apply, sweep_succ m he]
    · rw [levelInv, h', bandInv, bandInv, p0, p1, shear_zero_param, sweep_succ m he,
        shear_one_param, ← torusAutomorphism_mul_apply, mul_inv_rev]
      rw [shearMatrix_neg]

theorem levelMap_add_period (he : Function.Periodic e (2 * m)) (x : Pt × ℝ) :
    levelMap m e (x.1, x.2 + 2 * m) =
      Manifold3.torusAutomorphism (monodromy m e) (levelMap m e x) := by
  have hk : nearestLevel (x.2 + 2 * m) = nearestLevel x.2 + 2 * m := by
    rw [nearestLevel, nearestLevel, add_right_comm,
      show (2 * m : ℝ) = ((2 * m : ℤ) : ℝ) by push_cast; rfl, Int.floor_add_intCast]
  have hp : ∀ k : ℤ, bandParam (k + 2 * m) (x.2 + 2 * m) = bandParam k x.2 := fun k => by
    unfold bandParam; push_cast; ring_nf
  have hs : ∀ (k : ℤ) (τ : ℝ) (p : Pt),
      shear (k + 2 * m) (e (k + 2 * m)) τ p = shear k (e k) τ p := fun k τ p => by
    have hev : Even (k + 2 * (m : ℤ)) ↔ Even k := by simp [Int.even_add]
    simp only [shear, point, cross, along, hev, he k]
  simp only [levelMap, bandMap, hk, hp, hs]
  rw [sweep_add_period, torusAutomorphism_mul_apply]

theorem levelMap_add_period_mul (he : Function.Periodic e (2 * m)) (n : ℤ) (x : Pt × ℝ) :
    levelMap m e (x.1, x.2 + 2 * m * n) =
      ((Manifold3.torusAutomorphism (monodromy m e)).toHomeomorph ^ n : Pt ≃ₜ Pt)
        (levelMap m e x) := by
  set φ := (Manifold3.torusAutomorphism (monodromy m e)).toHomeomorph with hφ
  have step : ∀ n : ℤ, levelMap m e (x.1, x.2 + 2 * m * ((n + 1 : ℤ) : ℝ)) =
      φ (levelMap m e (x.1, x.2 + 2 * m * n)) := fun n => by
    refine Eq.trans ?_ (levelMap_add_period m he (x.1, x.2 + 2 * m * n))
    congr 2
    push_cast; ring
  have pow : ∀ n : ℤ, (φ ^ (n + 1) : Pt ≃ₜ Pt) (levelMap m e x) =
      φ ((φ ^ n : Pt ≃ₜ Pt) (levelMap m e x)) := fun n => by
    rw [add_comm n 1, zpow_one_add]; rfl
  induction n with
  | zero => simp
  | succ i ih => rw [step, pow, ih]
  | pred i ih =>
    refine φ.injective ?_
    rw [← step, ← pow, sub_add_cancel]
    exact ih

theorem locallyFinite_bands :
    LocallyFinite fun k : ℤ => Icc ((k : ℝ) - 1 / 2) (k + 1 / 2) := fun v => by
  refine ⟨Ioo (v - 1) (v + 1), Ioo_mem_nhds (sub_one_lt v) (lt_add_one v),
    (finite_Icc (⌊v⌋ - 2) (⌊v⌋ + 3)).subset ?_⟩
  rintro k ⟨y, ⟨hA, hB⟩, hC, hD⟩
  have a := Int.floor_le v
  have b := Int.lt_floor_add_one v
  constructor
  · have : ((⌊v⌋ - 2 : ℤ) : ℝ) ≤ k := by push_cast; linarith
    exact_mod_cast this
  · have : (k : ℝ) ≤ ((⌊v⌋ + 3 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this

theorem continuous_shear (k n : ℤ) :
    Continuous fun x : ↥({x : Pt × ℝ | x.2 = k → cross k x.1 ≠ Circle.exp Real.pi}) =>
      shear k n (bandParam k (x : Pt × ℝ).2) (x : Pt × ℝ).1 := by
  have hv : Continuous fun x : ↥({x : Pt × ℝ | x.2 = k → cross k x.1 ≠ Circle.exp Real.pi}) =>
      (x : Pt × ℝ) := continuous_subtype_val
  have hc := (continuous_cross k).comp (continuous_fst.comp hv)
  have ht : Continuous fun x : ↥({x : Pt × ℝ | x.2 = k → cross k x.1 ≠ Circle.exp Real.pi}) =>
      twist (cross k (x : Pt × ℝ).1) (bandParam k (x : Pt × ℝ).2) := by
    refine continuousOn_twist.comp_continuous
      (f := fun x : ↥({x : Pt × ℝ | x.2 = k → cross k x.1 ≠ Circle.exp Real.pi}) =>
        (cross k (x : Pt × ℝ).1, bandParam k (x : Pt × ℝ).2))
      (hc.prodMk ((continuous_bandParam k).comp (continuous_snd.comp hv))) fun x => ?_
    exact chord_ne_zero (bandParam_mem _ _) fun h h' => x.2 (bandParam_eq_half_iff.1 h') h
  exact (continuous_point k).comp
    (hc.prodMk (((continuous_along k).comp (continuous_fst.comp hv)).mul (ht.zpow n)))

theorem continuous_levelMap (he : Function.Periodic e (2 * m)) :
    Continuous fun x : ↥(offRings : Set (Pt × ℝ)) => levelMap m e x := by
  refine (locallyFinite_bands.preimage_continuous
    (g := fun x : ↥(offRings : Set (Pt × ℝ)) => (x : Pt × ℝ).2) (by fun_prop)).continuous
    (eq_univ_of_forall fun x => mem_iUnion.2 ⟨_, mem_band_nearestLevel (x : Pt × ℝ).2⟩)
    (fun k => isClosed_Icc.preimage (continuous_snd.comp continuous_subtype_val)) fun k => ?_
  refine ContinuousOn.congr ?_ fun x hx => (levelMap_eq m he hx).1
  have hS : Continuous fun x : ↥(offRings : Set (Pt × ℝ)) =>
      (⟨x, x.2 k⟩ : ↥({x : Pt × ℝ | x.2 = k → cross k x.1 ≠ Circle.exp Real.pi})) :=
    continuous_subtype_val.subtype_mk _
  have := (continuous_shear k (e k)).comp hS
  exact ((continuous_torusAutomorphism (sweep m e k)).comp this).continuousOn

/-- Off the images of the rings. -/
def offImages (e : ℤ → ℤ) : Set (Pt × ℝ) :=
  {x | ∀ k : ℤ, x.2 = k →
    cross k (Manifold3.torusAutomorphism (sweep m e k)⁻¹ x.1) ≠ Circle.exp Real.pi}

theorem mem_offImages_iff (he : Function.Periodic e (2 * m)) (x : Pt × ℝ) :
    (levelMap m e x, x.2) ∈ offImages m e ↔ x ∈ offRings := by
  refine forall₂_congr fun k hk => ?_
  have hb : x.2 ∈ Icc ((k : ℝ) - 1 / 2) (k + 1 / 2) := by
    simp only at hk
    constructor <;> linarith
  rw [(levelMap_eq m he hb).1, bandMap, torusAutomorphism_inv_apply, cross_shear]

theorem continuous_levelInv (he : Function.Periodic e (2 * m)) :
    Continuous fun x : ↥(offImages m e) => levelInv m e x := by
  refine (locallyFinite_bands.preimage_continuous
    (g := fun x : ↥(offImages m e) => (x : Pt × ℝ).2) (by fun_prop)).continuous
    (eq_univ_of_forall fun x => mem_iUnion.2 ⟨_, mem_band_nearestLevel (x : Pt × ℝ).2⟩)
    (fun k => isClosed_Icc.preimage (continuous_snd.comp continuous_subtype_val)) fun k => ?_
  refine ContinuousOn.congr ?_ fun x hx => (levelMap_eq m he hx).2
  have hS : Continuous fun x : ↥(offImages m e) =>
      (⟨(Manifold3.torusAutomorphism (sweep m e k)⁻¹ (x : Pt × ℝ).1, (x : Pt × ℝ).2), x.2 k⟩ :
        ↥({x : Pt × ℝ | x.2 = k → cross k x.1 ≠ Circle.exp Real.pi})) :=
    (((continuous_torusAutomorphism _).comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  exact ((continuous_shear k (-e k)).comp hS).continuousOn

/-- The rings in the torus times the circle. -/
def ringCircles : Set (Pt × Circle) :=
  {x | ∃ k : ℤ, cross k x.1 = Circle.exp Real.pi ∧ x.2 = Circle.exp (Real.pi * k / m)}

/-- The monodromy as a homeomorphism. -/
def monodromyHomeomorph (e : ℤ → ℤ) : Pt ≃ₜ Pt :=
  (Manifold3.torusAutomorphism (monodromy m e)).toHomeomorph

/-- The rings in the mapping torus. -/
def ringImages (e : ℤ → ℤ) : Set (MappingTorusB (monodromyHomeomorph m e)) :=
  {y | ∃ (k : ℤ) (p : Pt), cross k p = Circle.exp Real.pi ∧
    y = MappingTorusB.mk _ (Manifold3.torusAutomorphism (sweep m e k) p, (k : ℝ) / (2 * m))}

/-- The point of the torus times the circle at a height. -/
def heightPoint (x : Pt × ℝ) : Pt × Circle := (x.1, Circle.exp (2 * Real.pi * x.2))

omit [NeZero m] in
theorem heightPoint_surjective : Function.Surjective heightPoint := fun x => by
  obtain ⟨s, hs⟩ := Circle.exp_surjective x.2
  refine ⟨(x.1, s / (2 * Real.pi)), Prod.ext rfl ?_⟩
  show Circle.exp _ = _
  rw [mul_div_cancel₀ _ (by positivity), hs]

theorem isOpenMap_heightPoint : IsOpenMap heightPoint :=
  IsOpenMap.id.prodMap (Circle.isCoveringMap_exp.isOpenMap.comp
    (Homeomorph.mulLeft₀ (2 * Real.pi) (by positivity)).isOpenMap)

theorem continuous_heightPoint : Continuous heightPoint := by unfold heightPoint; fun_prop

theorem heightPoint_mem_compl_iff (x : Pt × ℝ) :
    heightPoint x ∈ (ringCircles m)ᶜ ↔ (x.1, 2 * m * x.2) ∈ offRings := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  constructor
  · intro h k hk hc
    refine h ⟨k, hc, congrArg Circle.exp ?_⟩
    simp only at hk
    rw [← hk]
    field_simp
  · rintro h ⟨k, hc, hk⟩
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 hk
    refine h (k + 2 * m * n) ?_ ?_
    · push_cast
      have : 2 * Real.pi * x.2 * m = Real.pi * k + n * (2 * Real.pi) * m := by
        rw [hn]; field_simp
      show 2 * (m : ℝ) * x.2 = _
      exact mul_left_cancel₀ Real.pi_ne_zero (by linear_combination this)
    · have he : Even (k + 2 * (m : ℤ) * n) ↔ Even k := by simp [Int.even_add, mul_assoc]
      simp only [cross, he]
      exact hc

theorem mk_mem_compl_iff (y : Pt × ℝ) :
    MappingTorusB.mk (monodromyHomeomorph m e) y ∈ (ringImages m e)ᶜ ↔
      (y.1, 2 * m * y.2) ∈ offImages m e := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  constructor
  · intro h k hk hc
    refine h ⟨k, _, hc, ?_⟩
    simp only at hk
    rw [torusAutomorphism_apply_inv, ← hk]
    congr 1
    exact Prod.ext rfl (by field_simp)
  · rintro h ⟨k, p, hc, hy⟩
    obtain ⟨n, hn⟩ := (MappingTorusB.mk_eq_mk_iff _).1 hy.symm
    subst hn
    refine h (k + 2 * m * n) ?_ ?_
    · push_cast
      field_simp
    · have hs : ∀ n : ℤ, sweep m e (k + 2 * m * n) = monodromy m e ^ n * sweep m e k := by
        intro n
        rw [sweep, sweep, Int.add_mul_ediv_left _ _ (two_m_pos m).ne', Int.add_mul_emod_self_left,
          zpow_add, ← mul_assoc, (Commute.zpow_zpow_self _ _ n).eq]
      have hz : ∀ (n : ℤ) (z : Pt), ((monodromyHomeomorph m e ^ n : Pt ≃ₜ Pt)) z =
          Manifold3.torusAutomorphism (monodromy m e ^ n) z := by
        intro n
        induction n with
        | zero => intro z; simp [torusAutomorphism_one]
        | succ i ih =>
          intro z
          rw [zpow_add_one, zpow_add_one, Homeomorph.mul_apply, torusAutomorphism_mul_apply, ih]
          rfl
        | pred i ih =>
          intro z
          rw [zpow_sub_one, zpow_sub_one, Homeomorph.mul_apply, torusAutomorphism_mul_apply, ih]
          congr 1
          refine (monodromyHomeomorph m e).injective ?_
          exact ((monodromyHomeomorph m e).apply_symm_apply z).trans
            (torusAutomorphism_apply_inv _ z).symm
      have hev : Even (k + 2 * (m : ℤ) * n) ↔ Even k := by simp [Int.even_add, mul_assoc]
      simp only
      rw [hs, hz, mul_inv_rev, torusAutomorphism_mul_apply, torusAutomorphism_inv_apply,
        torusAutomorphism_inv_apply]
      simp only [cross, hev]
      exact hc

theorem mk_levelMap_eq (he : Function.Periodic e (2 * m)) {x y : Pt × ℝ}
    (h : heightPoint x = heightPoint y) :
    MappingTorusB.mk (monodromyHomeomorph m e) (levelMap m e (x.1, 2 * m * x.2), x.2) =
      MappingTorusB.mk (monodromyHomeomorph m e) (levelMap m e (y.1, 2 * m * y.2), y.2) := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  obtain ⟨n, hn⟩ := MappingTorusB.exp_two_pi_mul_eq_iff.1 h2
  refine (MappingTorusB.mk_eq_mk_iff _).2 ⟨n, Prod.ext ?_ hn⟩
  show levelMap m e (y.1, 2 * m * y.2) = _
  rw [← h1, hn, mul_add, levelMap_add_period_mul m he n (x.1, 2 * m * x.2)]
  rfl

/-- A height of a point of the torus times the circle. -/
def heightRep (x : Pt × Circle) : Pt × ℝ := Classical.choose (heightPoint_surjective x)

theorem heightPoint_heightRep (x : Pt × Circle) : heightPoint (heightRep x) = x :=
  Classical.choose_spec (heightPoint_surjective x)

variable (e) in
/-- The shears carried to the mapping torus. -/
def sweepFun (x : Pt × Circle) : MappingTorusB (monodromyHomeomorph m e) :=
  MappingTorusB.mk _ (levelMap m e ((heightRep x).1, 2 * m * (heightRep x).2), (heightRep x).2)

theorem sweepFun_heightPoint (he : Function.Periodic e (2 * m)) (x : Pt × ℝ) :
    sweepFun m e (heightPoint x) =
      MappingTorusB.mk _ (levelMap m e (x.1, 2 * m * x.2), x.2) :=
  mk_levelMap_eq m he (heightPoint_heightRep _)

theorem sweepFun_mem (he : Function.Periodic e (2 * m)) {x : Pt × Circle}
    (hx : x ∈ (ringCircles m)ᶜ) : sweepFun m e x ∈ (ringImages m e)ᶜ := by
  rw [← heightPoint_heightRep x, heightPoint_mem_compl_iff] at hx
  exact (mk_mem_compl_iff m _).2 ((mem_offImages_iff m he _).2 hx)

theorem injective_sweepFun (he : Function.Periodic e (2 * m)) : Function.Injective (sweepFun m e) := by
  intro x y h
  obtain ⟨n, hn⟩ := (MappingTorusB.mk_eq_mk_iff _).1 h
  obtain ⟨h1, h2⟩ := Prod.mk.inj hn
  rw [← heightPoint_heightRep x, ← heightPoint_heightRep y]
  have e2 : (2 : ℝ) * m * (heightRep y).2 = 2 * m * (heightRep x).2 + 2 * m * n := by
    rw [h2]; ring
  simp only at h1 h2
  rw [monodromyHomeomorph, ← levelMap_add_period_mul m he n ((heightRep x).1, 2 * m * (heightRep x).2), ← e2] at h1
  have h3 : (heightRep y).1 = (heightRep x).1 := by
    have a := congrArg (fun p => levelInv m e (p, 2 * m * (heightRep y).2)) h1
    rwa [levelInv_levelMap m ((heightRep y).1, _), levelInv_levelMap m ((heightRep x).1, _)] at a
  exact Prod.ext h3.symm (MappingTorusB.exp_two_pi_mul_eq_iff.2 ⟨n, h2⟩)

theorem exists_sweepFun_eq (he : Function.Periodic e (2 * m))
    {y : MappingTorusB (monodromyHomeomorph m e)} (hy : y ∈ (ringImages m e)ᶜ) :
    ∃ x ∈ (ringCircles m)ᶜ, sweepFun m e x = y := by
  obtain ⟨p, rfl⟩ := MappingTorusB.mk_surjective _ y
  refine ⟨heightPoint (levelInv m e (p.1, 2 * m * p.2), p.2), ?_, ?_⟩
  · rw [heightPoint_mem_compl_iff, ← mem_offImages_iff m he,
      levelMap_levelInv m (p.1, 2 * m * p.2)]
    exact (mk_mem_compl_iff m p).1 hy
  · rw [sweepFun_heightPoint m he, levelMap_levelInv m (p.1, 2 * m * p.2)]

/-- The torus times the circle less the rings is the mapping torus less their images. -/
def sweepHomeomorph (he : Function.Periodic e (2 * m)) :
    ↥(ringCircles m)ᶜ ≃ₜ ↥(ringImages m e)ᶜ :=
  (Equiv.ofBijective (fun x : ↥(ringCircles m)ᶜ => (⟨sweepFun m e x, sweepFun_mem m he x.2⟩ : ↥(ringImages m e)ᶜ))
    ⟨fun x y h => Subtype.ext (injective_sweepFun m he (congrArg Subtype.val h)), fun y => by
      obtain ⟨x, hx, h⟩ := exists_sweepFun_eq m he y.2
      exact ⟨⟨x, hx⟩, Subtype.ext h⟩⟩).toHomeomorphOfContinuousOpen (by
    refine Continuous.subtype_mk ?_ _
    have hq : IsQuotientMap ((ringCircles m)ᶜ.restrictPreimage heightPoint) :=
      (isOpenMap_heightPoint.restrictPreimage _).isQuotientMap
        continuous_heightPoint.restrictPreimage
        (restrictPreimage_surjective _ heightPoint_surjective)
    rw [hq.continuous_iff]
    refine (show Continuous fun x : ↥(heightPoint ⁻¹' (ringCircles m)ᶜ) =>
      MappingTorusB.mk (monodromyHomeomorph m e)
        (levelMap m e ((x : Pt × ℝ).1, 2 * m * (x : Pt × ℝ).2), (x : Pt × ℝ).2) from ?_).congr
      fun x => (sweepFun_heightPoint m he x).symm
    have h : Continuous fun x : ↥(heightPoint ⁻¹' (ringCircles m)ᶜ) =>
        (⟨((x : Pt × ℝ).1, 2 * m * (x : Pt × ℝ).2), (heightPoint_mem_compl_iff m _).1 x.2⟩ :
          ↥(offRings : Set (Pt × ℝ))) :=
      (((continuous_fst.comp continuous_subtype_val).prodMk
        (continuous_const.mul (continuous_snd.comp continuous_subtype_val)))).subtype_mk _
    exact (MappingTorusB.continuous_mk _).comp (((continuous_levelMap m he).comp h).prodMk
      (continuous_snd.comp continuous_subtype_val))) (by
    intro U hU
    have hq : IsQuotientMap
        ((ringImages m e)ᶜ.restrictPreimage (MappingTorusB.mk (monodromyHomeomorph m e))) :=
      ((MappingTorusB.isOpenMap_mk _).restrictPreimage _).isQuotientMap
        (MappingTorusB.continuous_mk _).restrictPreimage
        (restrictPreimage_surjective _ (MappingTorusB.mk_surjective _))
    rw [← hq.isOpen_preimage]
    have hc : Continuous fun p : ↥(MappingTorusB.mk (monodromyHomeomorph m e) ⁻¹'
        (ringImages m e)ᶜ) =>
        (⟨heightPoint (levelInv m e ((p : Pt × ℝ).1, 2 * m * (p : Pt × ℝ).2), (p : Pt × ℝ).2), by
          rw [heightPoint_mem_compl_iff, ← mem_offImages_iff m he,
            levelMap_levelInv m ((p : Pt × ℝ).1, 2 * m * (p : Pt × ℝ).2)]
          exact (mk_mem_compl_iff m _).1 p.2⟩ : ↥(ringCircles m)ᶜ) := by
      refine Continuous.subtype_mk (continuous_heightPoint.comp (Continuous.prodMk ?_
        (continuous_snd.comp continuous_subtype_val))) _
      have h : Continuous fun p : ↥(MappingTorusB.mk (monodromyHomeomorph m e) ⁻¹'
          (ringImages m e)ᶜ) =>
          (⟨((p : Pt × ℝ).1, 2 * m * (p : Pt × ℝ).2), (mk_mem_compl_iff m _).1 p.2⟩ :
            ↥(offImages m e)) :=
        (((continuous_fst.comp continuous_subtype_val).prodMk
          (continuous_const.mul (continuous_snd.comp continuous_subtype_val)))).subtype_mk _
      exact (continuous_levelInv m he).comp h
    convert hU.preimage hc using 1
    ext p
    simp only [mem_preimage, mem_image]
    constructor
    · rintro ⟨x, hx, hxp⟩
      convert hx using 1
      refine Subtype.ext (injective_sweepFun m he ?_)
      have hxp' := congrArg Subtype.val hxp
      change sweepFun m e x = MappingTorusB.mk (monodromyHomeomorph m e) (p : Pt × ℝ) at hxp'
      rw [hxp', sweepFun_heightPoint m he,
        levelMap_levelInv m ((p : Pt × ℝ).1, 2 * m * (p : Pt × ℝ).2)]
    · intro hp
      refine ⟨_, hp, Subtype.ext ?_⟩
      show sweepFun m e _ = MappingTorusB.mk (monodromyHomeomorph m e) (p : Pt × ℝ)
      rw [sweepFun_heightPoint m he,
        levelMap_levelInv m ((p : Pt × ℝ).1, 2 * m * (p : Pt × ℝ).2)])

/-- The squeeze of the line into the middle of a band. -/
def squeeze (x : ℝ) : ℝ := Real.arctan x / (4 * Real.pi)

theorem abs_squeeze_lt (x : ℝ) : |squeeze x| < 1 / 8 := by
  rw [squeeze, abs_div, abs_of_pos (by positivity : 0 < 4 * Real.pi),
    div_lt_iff₀ (by positivity)]
  have := abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan x, Real.arctan_lt_pi_div_two x⟩
  linarith

theorem isOpenEmbedding_squeeze : IsOpenEmbedding squeeze :=
  (Homeomorph.mulRight₀ ((4 * Real.pi)⁻¹) (by positivity)).isOpenEmbedding.comp
    (Real.coe_tanPartialHomeomorph_symm ▸ Real.tanPartialHomeomorph.symm.isOpenEmbedding rfl)

/-- The point of the torus near the ring of number `k` with given coordinates. -/
def nearRing (e : ℤ → ℤ) (k : ℤ) (q : Circle × ℂ) : Pt × ℝ :=
  (Manifold3.torusAutomorphism (sweep m e k)
      (point k (Circle.exp (Real.pi + 2 * Real.pi * squeeze q.2.re)) q.1),
    ((k : ℝ) + squeeze q.2.im) / (2 * m))

/-- The tube about the ring of number `k` in the mapping torus. -/
def ringTube (e : ℤ → ℤ) (k : ℤ) (q : Circle × ℂ) : MappingTorusB (monodromyHomeomorph m e) :=
  MappingTorusB.mk _ (nearRing m e k q)

theorem isOpenEmbedding_ringTube (k : ℤ) : IsOpenEmbedding (ringTube m e k) := by
  have hm : (0 : ℝ) < 2 * m := by exact_mod_cast two_m_pos m
  let P : Pt ≃ₜ Pt :=
    { toFun := fun q => point k q.2 q.1
      invFun := fun p => (along k p, cross k p)
      left_inv := fun q => by simp [cross_point, along_point]
      right_inv := fun p => point_cross_along k p
      continuous_toFun := (continuous_point k).comp (f := fun q : Pt => (q.2, q.1)) (by fun_prop)
      continuous_invFun := (continuous_along k).prodMk (continuous_cross k) }
  have hexp : IsOpenEmbedding fun x : ℝ =>
      Circle.exp (Real.pi + 2 * Real.pi * squeeze x) := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap (by
      have := isOpenEmbedding_squeeze.continuous; fun_prop) ?_ ?_
    · intro x y h
      obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h
      obtain ⟨a, b⟩ := abs_lt.1 (abs_squeeze_lt x)
      obtain ⟨c, d⟩ := abs_lt.1 (abs_squeeze_lt y)
      have hd : squeeze x - squeeze y = n :=
        mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) (by linear_combination hn)
      obtain rfl : n = 0 := by
        have h1 : (-1 : ℝ) < n := by linarith
        have h2 : (n : ℝ) < 1 := by linarith
        have : (-1 : ℤ) < n := by exact_mod_cast h1
        have : n < (1 : ℤ) := by exact_mod_cast h2
        omega
      rw [Int.cast_zero, sub_eq_zero] at hd
      exact isOpenEmbedding_squeeze.injective hd
    · exact Circle.isCoveringMap_exp.isOpenMap.comp ((Homeomorph.addLeft Real.pi).isOpenMap.comp
        ((Homeomorph.mulLeft₀ (2 * Real.pi) (by positivity)).isOpenMap.comp
          isOpenEmbedding_squeeze.isOpenMap))
  have hlev : IsOpenEmbedding fun x : ℝ => ((k : ℝ) + squeeze x) / (2 * m) :=
    ((Homeomorph.addLeft (k : ℝ)).trans (Homeomorph.mulRight₀ (2 * (m : ℝ))⁻¹
      (inv_ne_zero hm.ne'))).isOpenEmbedding.comp isOpenEmbedding_squeeze
  have hnear : IsOpenEmbedding (nearRing m e k) := by
    let E : Circle × ℂ ≃ₜ (Circle × ℝ) × ℝ :=
      ((Homeomorph.refl Circle).prodCongr Complex.equivRealProdCLM.toHomeomorph).trans
        (Homeomorph.prodAssoc Circle ℝ ℝ).symm
    exact (((Manifold3.torusAutomorphism (sweep m e k)).toHomeomorph.isOpenEmbedding.comp
      (P.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap hexp))).prodMap hlev).comp
        E.isOpenEmbedding
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((MappingTorusB.continuous_mk _).comp hnear.continuous) ?_
    ((MappingTorusB.isOpenMap_mk _).comp hnear.isOpenMap)
  intro p q h
  have hstrip : ∀ p : Circle × ℂ, (nearRing m e k p).2 ∈
      Ioo (((k : ℝ) - 1 / 2) / (2 * m)) (((k : ℝ) - 1 / 2) / (2 * m) + 1) := fun p => by
    obtain ⟨a, b⟩ := abs_lt.1 (abs_squeeze_lt p.2.im)
    have h1 : (1 : ℝ) ≤ 2 * m := by exact_mod_cast Int.add_one_le_iff.2 (two_m_pos m)
    simp only [nearRing]
    rw [div_add_one hm.ne']
    exact ⟨(div_lt_div_iff_of_pos_right hm).2 (by linarith),
      (div_lt_div_iff_of_pos_right hm).2 (by linarith)⟩
  exact hnear.injective (MappingTorusB.injOn_mk_strip _ _ (hstrip p) (hstrip q) h)

omit [NeZero m] in
theorem range_ringTube_zero (k : ℤ) :
    (range fun z : Circle => ringTube m e k (z, 0)) =
      {y | ∃ p : Pt, cross k p = Circle.exp Real.pi ∧
        y = MappingTorusB.mk _ (Manifold3.torusAutomorphism (sweep m e k) p, (k : ℝ) / (2 * m))} := by
  have h0 : ∀ z : Circle, nearRing m e k (z, 0) =
      (Manifold3.torusAutomorphism (sweep m e k) (point k (Circle.exp Real.pi) z),
        (k : ℝ) / (2 * m)) := fun z => by simp [nearRing, squeeze]
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨_, cross_point k _ z, congrArg (MappingTorusB.mk _) (h0 z)⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨along k p, (congrArg (MappingTorusB.mk _) (h0 _)).trans ?_⟩
    rw [← hp, point_cross_along]

end Canon.TorusNecklace

end
