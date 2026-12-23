/-
Circles isotopic to the two seams of a surface of genus three separate it together.
-/
import Canon.Lemmas.Surface.GenusThreePair
import Canon.Lemmas.Topology.CircleMissesPoint
import Canon.Surface.CurveClass

/-!
# Curves isotopic to the two seams separate together

Each seam is where a map to the circle, constant away from it, takes the value `-1`.  The product
of the two maps has a real logarithm, and an isotopy changes either map by a factor with a real
logarithm.  So if `c₀`, `c₁` are isotopic to the seams and disjoint, the function that this gives
has, off `c₁`, values on the two sides of an odd multiple of `π` at two points on either side of
`c₀`, and no value at that multiple off `c₀`.

## Main results

* `Surface.GenusThreePair.not_isPreconnected_compl_of_isotopic`
-/

open Set Topology Real

noncomputable section

namespace Surface.GenusThreePair

/-- The profile is positive near the circle `K`. -/
theorem height_pos_of_mem_band {w : EuclideanSpace ℝ (Fin 2)} (h1 : 1 / 72 ≤ dist' w)
    (h2 : dist' w ≤ 1 / 24) : 0 < height w := by
  unfold dist' at h1 h2
  rw [height_eq]
  refine mul_pos (TorusTunnel.profile_pos (by linarith)) (mul_pos ?_ ?_) <;>
    nlinarith [sq_nonneg (w 0 - 2 / 3 - 1 / 15), sq_nonneg (w 0 - 2 / 3 + 1 / 15),
      sq_nonneg (w 1)]

/-- The phase across `K`: it grows from `0` to `2 π` over the band. -/
def bandPhase (q : ↥carrier) : ℝ := 2 * π * max 0 (min 1 (1 / 2 + 36 * (axis q - 1 / 36)))

/-- The phase is continuous. -/
theorem continuous_bandPhase : Continuous bandPhase :=
  continuous_const.mul (continuous_const.max (continuous_const.min
    (continuous_const.add (continuous_const.mul (continuous_axis.sub continuous_const)))))

/-- Where the surface meets the horizontal plane the phase is `0` or `2 π`. -/
theorem exp_bandPhase_of_two_eq_zero {q : ↥carrier}
    (h : (q : EuclideanSpace ℝ (Fin 3)) 2 = 0) : Circle.exp (bandPhase q) = 1 := by
  have h2 := sq_two q
  rw [h] at h2
  rcases le_or_gt (axis q) (1 / 72) with hlo | hlo
  · rw [bandPhase, max_eq_left ((min_le_right _ _).trans (by linarith)), mul_zero, Circle.exp_zero]
  · rcases le_or_gt (1 / 24) (axis q) with hhi | hhi
    · rw [bandPhase, min_eq_left (by linarith), max_eq_right zero_le_one, mul_one,
        Circle.exp_two_pi]
    · rw [axis_eq] at hlo hhi
      have := height_pos_of_mem_band hlo.le hhi.le
      exact absurd h2 (by linarith [this])

/-- The map to the circle which turns once across the seam of the sign `s` and is one on the
other sheet. -/
def seamDual (s : ℝ) (hs : s ≠ 0) : C(↥carrier, Circle) where
  toFun q := if s * (q : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0 then 1 else Circle.exp (bandPhase q)
  continuous_toFun := by
    refine Continuous.if_le continuous_const (Circle.exp.continuous.comp continuous_bandPhase)
      (continuous_const.mul ((TorusTunnel.continuous_coord 2).comp continuous_subtype_val))
      continuous_const fun q hq => ?_
    rcases mul_eq_zero.1 hq with h | h
    · exact absurd h hs
    · exact (exp_bandPhase_of_two_eq_zero h).symm

/-- The product of the two maps has the phase for logarithm. -/
theorem seamDual_mul (q : ↥carrier) :
    seamDual 1 one_ne_zero q * seamDual (-1) (neg_ne_zero.2 one_ne_zero) q =
      Circle.exp (bandPhase q) := by
  simp only [seamDual, ContinuousMap.coe_mk, one_mul, neg_mul, neg_nonpos]
  rcases lt_trichotomy ((q : EuclideanSpace ℝ (Fin 3)) 2) 0 with h | h | h
  · rw [if_pos h.le, if_neg (not_le.2 h), one_mul]
  · rw [if_pos h.le, if_pos h.ge, mul_one, exp_bandPhase_of_two_eq_zero h]
  · rw [if_neg (not_le.2 h), if_pos h.le, mul_one]

/-- The map takes the value `-1` only on its seam. -/
theorem mem_seam_of_seamDual_eq {s : ℝ} {hs : s ≠ 0} {q : ↥carrier}
    (h : seamDual s hs q = Circle.exp π) : q ∈ seam s := by
  have hπ := pi_pos
  have hne : (1 : Circle) ≠ Circle.exp π := fun e => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 e.symm
    have h0 : (0 : ℝ) < m := by nlinarith
    have h1 : (m : ℝ) < 1 := by nlinarith
    norm_cast at h0 h1
    omega
  simp only [seamDual, ContinuousMap.coe_mk] at h
  split_ifs at h with hle
  · exact absurd h hne
  · refine ⟨?_, not_le.1 hle⟩
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    unfold bandPhase at hm
    set p := max 0 (min 1 (1 / 2 + 36 * (axis q - 1 / 36))) with hp
    have hp' : p = 1 / 2 + m := by nlinarith
    have hp0 : 0 ≤ p := le_max_left _ _
    have hp1 : p ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have h0 : (-1 : ℝ) < m := by linarith
    have h1 : (m : ℝ) < 1 := by linarith
    norm_cast at h0 h1
    obtain rfl : m = 0 := by omega
    rw [Int.cast_zero, add_zero, hp] at hp'
    have hmax : min 1 (1 / 2 + 36 * (axis q - 1 / 36)) = 1 / 2 := by
      rcases max_cases (0 : ℝ) (min 1 (1 / 2 + 36 * (axis q - 1 / 36))) with ⟨e, -⟩ | ⟨e, -⟩ <;>
        linarith
    rcases min_cases (1 : ℝ) (1 / 2 + 36 * (axis q - 1 / 36)) with ⟨e, -⟩ | ⟨e, -⟩ <;> linarith

/-- An isotopy changes a map to the circle by a factor with a real logarithm. -/
theorem exists_log_of_isotopy {X : Type*} [TopologicalSpace X] (u : C(X, Circle))
    {k : unitInterval → X ≃ₜ X} (hk : Continuous fun p : unitInterval × X => k p.1 p.2)
    (hk0 : k 0 = Homeomorph.refl X) :
    ∃ R : C(X, ℝ), ∀ x, u (k 1 x) = u x * Circle.exp (R x) := by
  let K : C(unitInterval × X, Circle) := ⟨fun p => u (k p.1 p.2) * (u p.2)⁻¹,
    (u.continuous.comp hk).mul (u.continuous.comp continuous_snd).inv⟩
  have K0 : ∀ x, K (0, x) = Circle.exp ((ContinuousMap.const X (0 : ℝ)) x) := fun x => by
    simp [K, hk0]
  let L := Circle.isCoveringMap_exp.liftHomotopy K (ContinuousMap.const X 0) K0
  refine ⟨⟨fun x => L (1, x), by fun_prop⟩, fun x => ?_⟩
  have hL : Circle.exp (L (1, x)) = K (1, x) :=
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts K (ContinuousMap.const X 0) K0) (1, x)
  change u (k 1 x) = u x * Circle.exp (L (1, x))
  rw [hL]
  change u (k 1 x) = u x * (u (k 1 x) * (u x)⁻¹)
  rw [mul_comm (u (k 1 x)), mul_inv_cancel_left]

/-- The point over `(5/6 + t, 0)` on the upper sheet. -/
def crossing (t : Icc (-1 / 100 : ℝ) (1 / 100)) : ↥carrier :=
  lift 1 (one_mul 1) ⟨planePoint (5 / 6 + t) 0, (height_pos_of_mem_band
    (by simp only [dist', planePoint_zero, planePoint_one]; nlinarith [t.2.1, t.2.2])
    (by simp only [dist', planePoint_zero, planePoint_one]; nlinarith [t.2.1, t.2.2])).le⟩

/-- The upper map along the crossing. -/
theorem seamDual_crossing (t : Icc (-1 / 100 : ℝ) (1 / 100)) :
    seamDual 1 one_ne_zero (crossing t) =
      Circle.exp (π + 2 * π * 36 * ((t : ℝ) / 3 + (t : ℝ) ^ 2)) := by
  have ht := t.2.1
  have ht' := t.2.2
  have hax : axis (crossing t) = (1 / 6 + (t : ℝ)) ^ 2 := by
    rw [axis_eq, crossing, base_lift, dist', planePoint_zero, planePoint_one]
    ring
  have hpos : 0 < (crossing t : EuclideanSpace ℝ (Fin 3)) 2 := by
    change 0 < 1 * √_
    rw [one_mul]
    exact Real.sqrt_pos.2 (height_pos_of_mem_band
      (by simp only [dist', planePoint_zero, planePoint_one]; nlinarith)
      (by simp only [dist', planePoint_zero, planePoint_one]; nlinarith))
  simp only [seamDual, ContinuousMap.coe_mk, one_mul]
  rw [if_neg (not_le.2 hpos), bandPhase, hax, min_eq_right (by nlinarith),
    max_eq_right (by nlinarith)]
  congr 1
  ring

/-- The factors that cancel when the two maps are compared. -/
theorem cancel_factors {G : Type*} [CommGroup G] (a b c d e : G) :
    a * c = a * b * c * d * (b⁻¹ * d⁻¹ * e) * e⁻¹ := by
  rw [mul_assoc (a * b * c * d), mul_inv_cancel_right, ← mul_inv,
    show a * b * c * d = a * c * (b * d) by ac_rfl, mul_inv_cancel_right]

/-- **Two curves isotopic to the two seams separate together**, whatever else is removed. -/
theorem not_isPreconnected_compl_of_isotopic {c₀ c₁ K : Set ↥carrier}
    (h₀ : IsotopicWithCompactSupport c₀ (seam 1))
    (h₁ : IsotopicWithCompactSupport c₁ (seam (-1))) (hc₁ : IsClosed c₁) (hK : IsClosed K)
    (hd : Disjoint c₀ (c₁ ∪ K)) : ¬ IsPreconnected (c₀ ∪ (c₁ ∪ K))ᶜ := by
  intro hW
  obtain ⟨k, hk, hk0, -, hk1⟩ := h₀
  obtain ⟨l, hl, hl0, -, hl1⟩ := h₁
  obtain ⟨R, hR⟩ := exists_log_of_isotopy (seamDual 1 one_ne_zero) hk hk0
  obtain ⟨R', hR'⟩ := exists_log_of_isotopy (seamDual (-1) (neg_ne_zero.2 one_ne_zero)) hl hl0
  -- the upper map carried back: `-1` on `c₀` only
  have h0 : ∀ x, seamDual 1 one_ne_zero (k 1 x) = Circle.exp π → x ∈ c₀ := fun x hx => by
    have := mem_seam_of_seamDual_eq hx
    rw [← hk1] at this
    exact (k 1).injective.mem_set_image.1 this
  -- the lower map carried back has a logarithm off `c₁`
  obtain ⟨θ, hθ⟩ := Circle.exists_continuous_lift_of_forall_ne
    (⟨fun x : ↥c₁ᶜ => seamDual (-1) (neg_ne_zero.2 one_ne_zero) (l 1 x),
      ((seamDual (-1) (neg_ne_zero.2 one_ne_zero)).continuous.comp
      ((l 1).continuous.comp continuous_subtype_val))⟩) (Circle.exp π) fun x hx => x.2 <| by
      have := mem_seam_of_seamDual_eq (hs := neg_ne_zero.2 one_ne_zero) hx
      rw [← hl1] at this
      exact (l 1).injective.mem_set_image.1 this
  let F : ↥c₁ᶜ → ℝ := fun x => bandPhase x + R x + R' x - θ x - π
  have hFc : Continuous F :=
    ((((continuous_bandPhase.comp continuous_subtype_val).add
      (R.continuous.comp continuous_subtype_val)).add
      (R'.continuous.comp continuous_subtype_val)).sub θ.continuous).sub continuous_const
  have hF : ∀ x : ↥c₁ᶜ, seamDual 1 one_ne_zero (k 1 x) = Circle.exp (F x) := fun x => by
    have h := hθ x
    simp only [ContinuousMap.coe_mk] at h
    rw [hR'] at h
    rw [hR]
    simp only [F, Circle.exp_sub, Circle.exp_add]
    rw [← seamDual_mul]
    have hθ' : Circle.exp (θ x) =
        seamDual (-1) (neg_ne_zero.2 one_ne_zero) x * Circle.exp (R' x) * (Circle.exp π)⁻¹ := by
      rw [h, mul_comm (Circle.exp π), mul_inv_cancel_right]
    rw [hθ']
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    exact cancel_factors _ _ _ _ _
  -- a short arc across `c₀`
  let p : Icc (-1 / 100 : ℝ) (1 / 100) → ↥carrier := fun t => (k 1).symm (crossing t)
  have hpc : Continuous p := (k 1).symm.continuous.comp ((continuous_lift _ _).comp
    ((continuous_planePoint (continuous_const.add continuous_subtype_val)
      continuous_const).subtype_mk _))
  have hphase : ∀ t, seamDual 1 one_ne_zero (k 1 (p t)) =
      Circle.exp (π + 2 * π * 36 * ((t : ℝ) / 3 + (t : ℝ) ^ 2)) := fun t => by
    change seamDual 1 one_ne_zero (k 1 ((k 1).symm (crossing t))) = _
    rw [Homeomorph.apply_symm_apply, seamDual_crossing]
  let t₀ : Icc (-1 / 100 : ℝ) (1 / 100) := ⟨0, by norm_num, by norm_num⟩
  have hp0 : p t₀ ∈ c₀ := h0 _ (by rw [hphase]; simp [t₀])
  have hopen : IsOpen (p ⁻¹' (c₁ ∪ K)ᶜ) := (hc₁.union hK).isOpen_compl.preimage hpc
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen t₀ (disjoint_left.1 hd hp0)
  set d := min (δ / 2) (1 / 100) with hdd
  have hd0 : 0 < d := lt_min (half_pos hδ) (by norm_num)
  have hd1 : d ≤ 1 / 100 := min_le_right _ _
  let A : Set ℝ := Icc (-d) d
  let q : A → Icc (-1 / 100 : ℝ) (1 / 100) := fun t =>
    ⟨t, by linarith [t.2.1], by linarith [t.2.2]⟩
  have hq : ∀ t : A, p (q t) ∈ (c₁ ∪ K)ᶜ := fun t => hball <| by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    change |(t : ℝ) - 0| < δ
    rw [sub_zero, abs_lt]
    have : d ≤ δ / 2 := min_le_left _ _
    constructor <;> linarith [t.2.1, t.2.2]
  let P : A → ↥c₁ᶜ := fun t => ⟨p (q t), fun h => hq t (Or.inl h)⟩
  have hPc : Continuous fun t => F (P t) :=
    hFc.comp ((hpc.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _)
  let φ : ℝ → ℝ := fun t => π + 2 * π * 36 * (t / 3 + t ^ 2)
  -- along the arc `F` is the phase up to one constant
  obtain ⟨m, hm⟩ : ∃ m : ℤ, ∀ t : A, F (P t) = φ t + m * (2 * π) := by
    have hex : ∀ t : A, ∃ m : ℤ, F (P t) = φ t + m * (2 * π) := fun t =>
      Circle.exp_eq_exp.1 ((hF (P t)).symm.trans (hphase (q t)))
    choose m hm using hex
    have : PreconnectedSpace A := Subtype.preconnectedSpace isPreconnected_Icc
    refine ⟨m ⟨0, by linarith, hd0.le⟩, fun t => ?_⟩
    have e : ∀ s : A, ((m s : ℤ) : ℝ) = (F (P s) - φ s) / (2 * π) := fun s => by
      rw [hm s, add_sub_cancel_left, mul_div_assoc, div_self (by positivity), mul_one]
    rw [hm t]
    have := eq_of_forall_exists_int (f := fun s : A => (F (P s) - φ s) / (2 * π))
      ((hPc.sub (by fun_prop)).div_const _) (fun s => ⟨m s, (e s).symm⟩) t ⟨0, by linarith, hd0.le⟩
    rw [← e, ← e] at this
    rw [this]
  -- the ends of the arc lie off `c₀`, on the two sides of an odd multiple of `π`
  let W : Set ↥c₁ᶜ := {x | (x : ↥carrier) ∈ (c₀ ∪ (c₁ ∪ K))ᶜ}
  have hWc : IsPreconnected W := by
    refine (IsInducing.subtypeVal.isPreconnected_image.1 ?_)
    convert hW using 1
    exact Subtype.image_preimage_coe _ _ |>.trans
      (inter_eq_right.2 fun x hx h => hx (Or.inr (Or.inl h)))
  have hend : ∀ t : A, (t : ℝ) ≠ 0 → P t ∈ W := fun t ht hx => by
    rcases hx with hx | hx
    · have hx' : k 1 (p (q t)) ∈ seam 1 := hk1 ▸ mem_image_of_mem _ hx
      change k 1 ((k 1).symm (crossing (q t))) ∈ _ at hx'
      rw [Homeomorph.apply_symm_apply] at hx'
      have h := hx'.1
      rw [axis_eq, crossing, base_lift, dist', planePoint_zero, planePoint_one] at h
      change (5 / 6 + (t : ℝ) - 2 / 3) ^ 2 + 0 ^ 2 = 1 / 36 at h
      have : (t : ℝ) * ((t : ℝ) + 1 / 3) = 0 := by linarith [pow_two (5 / 6 + (t : ℝ) - 2 / 3)]
      rcases mul_eq_zero.1 this with h' | h'
      · exact ht h'
      · linarith [t.2.1]
    · exact hq t hx
  let a : A := ⟨-d, le_rfl, by linarith⟩
  let b : A := ⟨d, by linarith, le_rfl⟩
  have ha : F (P a) < π + m * (2 * π) := by
    rw [hm]
    have : -d / 3 + (-d) ^ 2 < 0 := by nlinarith
    change π + 2 * π * 36 * (-d / 3 + (-d) ^ 2) + _ < _
    nlinarith [pi_pos]
  have hb : π + m * (2 * π) < F (P b) := by
    rw [hm]
    have : 0 < d / 3 + d ^ 2 := by positivity
    change _ < π + 2 * π * 36 * (d / 3 + d ^ 2) + _
    nlinarith [pi_pos]
  obtain ⟨x, hx, hxF⟩ := hWc.intermediate_value (hend a (by simp [a, hd0.ne']))
    (hend b hd0.ne') hFc.continuousOn ⟨ha.le, hb.le⟩
  refine hx (Or.inl (h0 _ ?_))
  rw [hF, hxF, Circle.exp_eq_exp]
  exact ⟨m, rfl⟩

end Surface.GenusThreePair
