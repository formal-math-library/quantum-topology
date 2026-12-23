/-
The exterior of a torus knot inside a lens space.
-/
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Manifold3.LensSpace.Covering
import Canon.Lemmas.Manifold3.LensSpace.SmoothModel
import Canon.Lemmas.Manifold3.TorusKnotSurgery.EquivariantTube
import Canon.Lemmas.Manifold3.TorusKnotSurgery.LensTwist
import Canon.Manifold3.DehnFilling
import Canon.Manifold3.LensSpace

/-!
# The exterior of a torus knot inside a lens space

Let `T` be the untwisted tube of the torus knot `T(p, q)` and `N = 1 + m p q ≠ 0`.  The twisting
map descends to a homeomorphism of the complement of the image of the tube in `L(|N|, -m p²)` onto
the exterior of `T`, and the image of the tube is a solid torus.

## Main results

* `Manifold3.TorusKnotSurgery.mem_exterior_iff`: the exterior of the untwisted tube in terms of
  latitude and turn.
* `Manifold3.TorusKnotSurgery.twistMap_tube`: the twisting map on the tube.
* `Manifold3.TorusKnotSurgery.exists_gluing_lensSpace`: the lens space is glued of the exterior
  and a solid torus, with meridian the curve `u ↦ T (f u, u)`.
-/

open Metric Real Complex Set Topology
open Knot.TorusKnotTube (eps eps_pos eps_le_half bend tube unbend)
open scoped Manifold ComplexConjugate

noncomputable section

namespace Manifold3.TorusKnotSurgery

open Manifold3.WeightedAction (fstCoord sndCoord ofCoord)

variable {p q : ℤ} (hpq : Int.gcd p q = 1)

/-- A point of the sphere of `ℝ⁴` as a point of the sphere of `ℂ²`. -/
def toComplexSphere (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  ComplexSphere.mk (fstCoord x) (sndCoord x) (WeightedAction.norm_sq_add_norm_sq x)

/-- The first coordinate of the point in `ℂ²`. -/
theorem toComplexSphere_zero (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (toComplexSphere x : EuclideanSpace ℂ (Fin 2)) 0 = fstCoord x := rfl

/-- The second coordinate of the point in `ℂ²`. -/
theorem toComplexSphere_one (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (toComplexSphere x : EuclideanSpace ℂ (Fin 2)) 1 = sndCoord x := rfl

/-- The passage from the sphere of `ℝ⁴` to that of `ℂ²` is continuous. -/
theorem continuous_toComplexSphere : Continuous toComplexSphere := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
    (continuous_pi fun i => ?_)) _
  fin_cases i
  · exact WeightedAction.continuous_fstCoord
  · exact WeightedAction.continuous_sndCoord

/-- The passage from the sphere of `ℝ⁴` to that of `ℂ²` is onto. -/
theorem surjective_toComplexSphere : Function.Surjective toComplexSphere := fun y =>
  ⟨ofCoord ((y : EuclideanSpace ℂ (Fin 2)) 0) ((y : EuclideanSpace ℂ (Fin 2)) 1)
      (ComplexSphere.norm_sq_add y), ComplexSphere.ext rfl rfl⟩

/-! ### The tube in latitude and turn -/

/-- The bent point lies within the radius of the tube iff `‖w‖ < 1`. -/
theorem norm_bend_zero_le_iff (p q : ℤ) (w : ℂ) :
    (bend p q 0 (0, w)).re ^ 2 + (bend p q 0 (0, w)).im ^ 2 < rad p q ^ 2 ↔ ‖w‖ < 1 := by
  have hrho := Knot.SphereTube.rho_pos (0, w)
  have hsq : Knot.SphereTube.rho (0, w) ^ 2 = 1 + ‖w‖ ^ 2 := Knot.SphereTube.rho_sq _
  have he : (bend p q 0 (0, w)).re ^ 2 + (bend p q 0 (0, w)).im ^ 2 =
      eps p q ^ 2 * (‖w‖ ^ 2 / (1 + ‖w‖ ^ 2)) := by
    rw [← hsq, ← div_pow, ← mul_pow, ← mul_div_assoc, ← Knot.TorusKnotTube.norm_bend p q 0 (0, w),
      Complex.sq_norm, Complex.normSq_apply, sq, sq]
  rw [he, rad, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv (eps p q ^ 2),
    mul_lt_mul_iff_right₀ (by have := eps_pos p q; positivity), div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith [norm_nonneg w]

/-- Every complex number of modulus less than `eps p q` is a bent point. -/
theorem exists_bend_eq (p q : ℤ) {ζ : ℂ} (h : ‖ζ‖ < eps p q) : ∃ w, bend p q 0 (0, w) = ζ := by
  have hε := eps_pos p q
  set a := 1 - ‖ζ‖ ^ 2 / eps p q ^ 2 with ha
  have ha0 : 0 < a := by
    rw [ha, sub_pos, div_lt_one (by positivity)]
    exact pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
  refine ⟨((√a)⁻¹ / eps p q : ℝ) • ζ, ?_⟩
  have hrho : Knot.SphereTube.rho (0, ((√a)⁻¹ / eps p q : ℝ) • ζ) = (√a)⁻¹ := by
    rw [Knot.SphereTube.rho, norm_smul, Real.norm_of_nonneg (by positivity),
      ← Real.sqrt_inv, Real.sqrt_inv, mul_pow, div_pow, inv_pow, Real.sq_sqrt ha0.le,
      ← Real.sqrt_inv]
    congr 1
    field_simp
    rw [ha]
    field_simp
    ring
  have hsa := Real.sqrt_pos.2 ha0
  rw [bend, hrho]
  simp only [Knot.SphereTube.twist, Int.cast_zero, zero_mul, Complex.exp_zero, one_mul,
    Complex.real_smul]
  push_cast
  have hεc : (eps p q : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have hac : (√a : ℂ) ≠ 0 := by exact_mod_cast hsa.ne'
  field_simp

/-- The latitude of a point of the tube is the imaginary part of its bent coordinate. -/
theorem latitude_tube (t : ℝ) (w : ℂ) :
    latitude (fstCoord (tube p q hpq 0 0 (t, w))) (sndCoord (tube p q hpq 0 0 (t, w))) =
      (bend p q 0 (0, w)).im := by
  have h := Knot.TorusKnotTube.angle_mem_Ioo p q 0 (0, w)
  rw [(coord_tube hpq t w).1, (coord_tube hpq t w).2, latitude, norm_mul, norm_mul,
    Circle.norm_coe, Circle.norm_coe, Complex.norm_real, Complex.norm_real, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, ← Real.cos_two_mul',
    show 2 * (π / 4 - (bend p q 0 (0, w)).im) = π / 2 - 2 * (bend p q 0 (0, w)).im by ring,
    Real.cos_pi_div_two_sub, Real.arcsin_sin (by linarith [h.2]) (by linarith [h.1])]
  ring

/-- On the tube the turn is the exponential of `-(p² + q²) c`, with `c + i s` the bent coordinate.
-/
theorem turn_tube (t : ℝ) (w : ℂ) :
    turn p q (fstCoord (tube p q hpq 0 0 (t, w))) (sndCoord (tube p q hpq 0 0 (t, w))) =
      Circle.exp (-(((p : ℝ) ^ 2 + (q : ℝ) ^ 2) * (bend p q 0 (0, w)).re)) := by
  rw [(coord_tube hpq t w).1, (coord_tube hpq t w).2, turn,
    unitDir_ofReal_mul (Knot.TorusKnotTube.cos_angle_pos p q 0 (0, w)),
    unitDir_ofReal_mul (Knot.TorusKnotTube.sin_angle_pos p q 0 (0, w)), ← Circle.exp_zsmul,
    ← Circle.exp_zsmul, ← Circle.exp_add]
  congr 1
  simp only [zsmul_eq_mul, Int.cast_neg]
  ring

/-- The exterior of the untwisted tube consists of the points that are off the tube. -/
theorem mem_exterior_iff (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ (tube p q hpq 0).exterior ↔ OffTube p q (fstCoord x) (sndCoord x) := by
  constructor
  · intro hx c hc he
    set z := fstCoord x
    set w := sndCoord x
    set s := latitude z w
    have hr := rad_pos p q
    have hs : |s| < rad p q :=
      abs_lt_of_sq_lt_sq (lt_of_le_of_lt (le_add_of_nonneg_left (sq_nonneg c)) hc) hr.le
    have hr2 := rad_lt_half p q
    have hxs : ‖z‖ ^ 2 + ‖w‖ ^ 2 = 1 := WeightedAction.norm_sq_add_norm_sq x
    obtain ⟨hs1, hs2⟩ := abs_lt.1 hs
    have hz : z ≠ 0 := (ne_zero_of_abs_latitude_lt hxs).2 (by linarith)
    have hw : w ≠ 0 := (ne_zero_of_abs_latitude_lt hxs).1 (by linarith)
    obtain ⟨v, hv⟩ := exists_bend_eq p q (ζ := ⟨c, s⟩) (by
      refine lt_trans ?_ (rad_lt_eps p q)
      refine (abs_lt_of_sq_lt_sq ?_ hr.le).trans_le' (le_abs_self _)
      rw [Complex.sq_norm, Complex.normSq_mk, ← sq, ← sq]
      exact hc)
    -- the circle coordinate
    obtain ⟨a, b, hab⟩ := (Int.isCoprime_iff_gcd_eq_one.2 hpq)
    set A := unitDir z * Circle.exp ((p : ℝ) * c)
    set B := unitDir w * Circle.exp (-((q : ℝ) * c))
    have hAB : A ^ p = B ^ q := by
      have h1 : unitDir z ^ p =
          Circle.exp (-(((p : ℝ) ^ 2 + (q : ℝ) ^ 2) * c)) * unitDir w ^ q := by
        rw [he, turn, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
      simp only [A, B, mul_zpow, h1]
      rw [mul_right_comm, ← Circle.exp_zsmul, ← Circle.exp_zsmul, ← Circle.exp_add, mul_comm]
      congr 2
      simp only [zsmul_eq_mul]
      ring
    set γ := A ^ b * B ^ a
    have hγA : γ ^ q = A := by
      calc γ ^ q = A ^ (b * q) * (B ^ q) ^ a := by
            rw [mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, mul_comm a q]
        _ = A := by rw [← hAB, ← zpow_mul, ← zpow_add,
              show b * q + p * a = 1 by linarith, zpow_one]
    have hγB : γ ^ p = B := by
      calc γ ^ p = (A ^ p) ^ b * B ^ (a * p) := by
            rw [mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, mul_comm b p]
        _ = B := by rw [hAB, ← zpow_mul, ← zpow_add,
              show q * b + a * p = 1 by linarith, zpow_one]
    set t := Complex.arg (γ : ℂ)
    have hxt : x = tube p q hpq 0 0 (t, v) := by
      have hA' : π / 4 - s ∈ Ioo 0 (π / 2) := by
        have := Knot.TorusKnotTube.angle_mem_Ioo p q 0 (0, v)
        rwa [hv] at this
      have h2s : Real.sin (2 * s) = ‖z‖ ^ 2 - ‖w‖ ^ 2 := by
        rw [show 2 * s = Real.arcsin (‖z‖ ^ 2 - ‖w‖ ^ 2) by simp only [s, latitude]; ring]
        exact Real.sin_arcsin (by nlinarith) (by nlinarith)
      have := Real.pi_pos
      have hc2 := Real.cos_two_mul' (π / 4 - s)
      rw [show 2 * (π / 4 - s) = π / 2 - 2 * s by ring, Real.cos_pi_div_two_sub, h2s] at hc2
      have h1 := Real.cos_sq_add_sin_sq (π / 4 - s)
      have hcos : Real.cos (π / 4 - s) = ‖z‖ :=
        (sq_eq_sq₀ (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hA'.1], hA'.2.le⟩)
          (norm_nonneg _)).1 (by linarith)
      have hsin : Real.sin (π / 4 - s) = ‖w‖ :=
        (sq_eq_sq₀ (Real.sin_nonneg_of_nonneg_of_le_pi hA'.1.le (by linarith [hA'.2]))
          (norm_nonneg _)).1 (by linarith)
      refine WeightedAction.ext_coord ?_ ?_
      · rw [(coord_tube hpq t v).1, hv, hcos]
        conv_lhs => rw [show fstCoord x = z from rfl, ← norm_mul_unitDir z]
        congr 2
        rw [sub_eq_add_neg, Circle.exp_add, ← zsmul_eq_mul, Circle.exp_zsmul, Circle.exp_arg, hγA,
          Circle.exp_neg, mul_inv_cancel_right]
      · rw [(coord_tube hpq t v).2, hv, hsin]
        conv_lhs => rw [show sndCoord x = w from rfl, ← norm_mul_unitDir w]
        congr 2
        rw [Circle.exp_add, ← zsmul_eq_mul, Circle.exp_zsmul, Circle.exp_arg, hγB, mul_assoc,
          ← Circle.exp_add, neg_add_cancel, Circle.exp_zero, mul_one]
    refine hx ((hxt ▸ (tube p q hpq 0).apply_mem_openTube_iff.2 ?_))
    rw [← norm_bend_zero_le_iff p q v, hv]
    exact hc
  · intro h hx
    obtain ⟨i, ⟨t, v⟩, ⟨-, hv⟩, rfl⟩ := mem_iUnion.1 hx
    obtain rfl : i = 0 := Subsingleton.elim _ _
    refine h (bend p q 0 (0, v)).re ?_ (turn_tube hpq t v).symm
    rw [latitude_tube hpq]
    exact (norm_bend_zero_le_iff p q v).2 (by simpa using hv)

/-- The shift of the circle coordinate under the twisting map. -/
def tubeShift (m p q : ℤ) (w : ℂ) : ℝ :=
  -((m : ℝ) * ((p : ℝ) ^ 2 * (bend p q 0 (0, w)).re +
    weight p q (bend p q 0 (0, w)).im *
      angleRep (Circle.exp (-(((p : ℝ) ^ 2 + (q : ℝ) ^ 2) * (bend p q 0 (0, w)).re)))))

/-- The twisting map on the tube. -/
theorem twistMap_tube (m : ℤ) (t : ℝ) (w : ℂ) :
    twistMap p q m (toComplexSphere (tube p q hpq 0 0 (t, w))) =
      tube p q hpq 0 0 ((1 + m * p * q : ℤ) * t + tubeShift m p q w, w) := by
  refine WeightedAction.ext_coord ?_ ?_
  · rw [fstCoord_twistMap, toComplexSphere_zero, toComplexSphere_one, twistFst,
      latitude_tube hpq, turn_tube hpq, shiftDir, (coord_tube hpq t w).1,
      (coord_tube hpq _ w).1, unitDir_ofReal_mul (Knot.TorusKnotTube.cos_angle_pos p q 0 (0, w)),
      norm_mul, Circle.norm_coe, Complex.norm_real, mul_one,
      Real.norm_of_nonneg (Knot.TorusKnotTube.cos_angle_pos p q 0 (0, w)).le,
      ← Circle.exp_zsmul, ← Circle.exp_zsmul, ← Circle.exp_add]
    congr 3
    simp only [zsmul_eq_mul, tubeShift]
    push_cast
    ring
  · rw [sndCoord_twistMap, toComplexSphere_zero, toComplexSphere_one, twistSnd,
      latitude_tube hpq, turn_tube hpq, shiftDir, (coord_tube hpq t w).1, (coord_tube hpq t w).2,
      (coord_tube hpq _ w).2, unitDir_ofReal_mul (Knot.TorusKnotTube.cos_angle_pos p q 0 (0, w)),
      unitDir_ofReal_mul (Knot.TorusKnotTube.sin_angle_pos p q 0 (0, w)),
      norm_mul, Circle.norm_coe, Complex.norm_real, mul_one,
      Real.norm_of_nonneg (Knot.TorusKnotTube.sin_angle_pos p q 0 (0, w)).le,
      ← Circle.exp_zsmul, ← Circle.exp_zsmul, ← Circle.exp_add, ← Circle.exp_add]
    congr 3
    simp only [zsmul_eq_mul, tubeShift]
    push_cast
    ring

/-- The twisting map sends exactly the points off the tube to its exterior. -/
theorem twistMap_mem_exterior_iff (m : ℤ) (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    twistMap p q m x ∈ (tube p q hpq 0).exterior ↔ x ∈ offTubeSet p q := by
  rw [mem_exterior_iff hpq]
  simp only [offTubeSet, Set.mem_ofPred_eq, OffTube, latitude_twistMap]
  refine forall_congr' fun c => forall_congr' fun hc => ?_
  have hr2 := rad_lt_half p q
  have hs := abs_lt.1 (abs_lt_of_sq_lt_sq (lt_of_le_of_lt (le_add_of_nonneg_left (sq_nonneg c)) hc)
    (rad_pos p q).le)
  have hx := ComplexSphere.norm_sq_add x
  rw [turn_twistMap p q m x ((ne_zero_of_abs_latitude_lt hx).2 (by linarith [hs.1]))
    ((ne_zero_of_abs_latitude_lt hx).1 (by linarith [hs.2]))]

/-- In the sphere of `ℝ⁴` the points off the tube form its exterior. -/
theorem preimage_toComplexSphere_offTubeSet :
    toComplexSphere ⁻¹' offTubeSet p q = (tube p q hpq 0).exterior :=
  Set.ext fun x => (mem_exterior_iff hpq x).symm

/-- The lens space `L(|1 + m p q|, -m p²)` is glued of the exterior of the untwisted tube of
`T(p, q)` and a solid torus, whose meridian is the curve `u ↦ T (f u, u)` for the shift `f`. -/
theorem exists_gluing_lensSpace (m : ℤ) (hN : 1 + m * p * q ≠ 0)
    (c : Fin 1 → Circle → (tube p q hpq 0).exterior)
    (hc : ∀ i (u : Circle), (c i u : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      tube p q hpq 0 0 (tubeShift m p q u, u)) :
    ∃ (j : (tube p q hpq 0).exterior → LensSpace (1 + m * p * q).natAbs (-(m * p * p)))
      (g : Fin 1 → closedBall (0 : ℂ) 1 × Circle →
        LensSpace (1 + m * p * q).natAbs (-(m * p * p))),
      IsDehnFillingGluing j g (fun i => Subtype.val ⁻¹' (tube p q hpq 0).boundaryTorus i) c := by
  set N := 1 + m * p * q with hNdef
  set n := N.natAbs with hn
  set a := -(m * p * p)
  set T := tube p q hpq 0
  set π' := LensSpace.mk n a
  have hn0 : n ≠ 0 := Int.natAbs_ne_zero.2 hN
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hker : ∀ x y, π' x = π' y ↔ twistMap p q m x = twistMap p q m y := fun x y => by
    rw [twistMap_eq_iff hN]
    exact LensSpace.mk_eq_mk_iff n a x y
  have hπ : IsQuotientMap π' := isQuotientMap_quotient_mk'
  have : T2Space (LensSpace n a) :=
    ComplexSphere.t2Space_of_cyclic hπ (Circle.exp_two_pi_div_pow_self n) (Nat.pos_of_ne_zero hn0)
      (LensSpace.mk_eq_mk_iff n a)
  -- the exterior
  have hclosed : IsClosed (offTubeSet p q) := by
    rw [← surjective_toComplexSphere.image_preimage (offTubeSet p q),
      preimage_toComplexSphere_offTubeSet hpq]
    exact ((T.isClosed_exterior.isCompact).image continuous_toComplexSphere).isClosed
  have : CompactSpace (offTubeSet p q) := isCompact_iff_compactSpace.1 hclosed.isCompact
  have : CompactSpace T.exterior := isCompact_iff_compactSpace.1 T.isClosed_exterior.isCompact
  set Ψ : offTubeSet p q → T.exterior :=
    fun x => ⟨twistMap p q m x, (twistMap_mem_exterior_iff hpq m x.1).2 x.2⟩
  have hΨc : Continuous Ψ :=
    (continuousOn_iff_continuous_domRestrict.1 (continuousOn_twistMap p q m)).subtype_mk _
  have hΨs : Function.Surjective Ψ := fun y => by
    obtain ⟨x, hx, hoff⟩ := exists_twistMap_eq (p := p) (q := q) (m := m) hN y.1
    exact ⟨⟨x, hoff ((mem_exterior_iff hpq y.1).1 y.2)⟩, Subtype.ext hx⟩
  have hΨq : IsQuotientMap Ψ := hΨc.isClosedMap.isQuotientMap hΨc hΨs
  set j : T.exterior → LensSpace n a := fun y => π' (hΨs y).choose.1
  have hj : ∀ x, j (Ψ x) = π' x := fun x =>
    (hker _ _).2 (congrArg Subtype.val (hΨs (Ψ x)).choose_spec)
  have hjc : Continuous j :=
    hΨq.continuous_iff.2 ((hπ.continuous.comp continuous_subtype_val).congr fun x => (hj x).symm)
  have hji : Function.Injective j := fun y y' h => by
    obtain ⟨x, rfl⟩ := hΨs y
    obtain ⟨x', rfl⟩ := hΨs y'
    rw [hj, hj, hker] at h
    exact Subtype.ext h
  -- the solid torus
  set H : ℝ × ℂ → LensSpace n a :=
    fun x => π' (toComplexSphere (T 0 (x.1 / n, x.2))) with hH
  have hHc : Continuous H :=
    hπ.continuous.comp (continuous_toComplexSphere.comp ((T.continuous 0).comp (by fun_prop)))
  have hHeq : ∀ t t' : ℝ, ∀ w w' : ℂ,
      H (t, w) = H (t', w') ↔ w = w' ∧ ∃ k : ℤ, t - t' = k * (2 * π) := by
    intro t t' w w'
    simp only [H]
    rw [hker, twistMap_tube hpq, twistMap_tube hpq, T.apply_eq_iff]
    simp only [true_and]
    have hsign : ((1 + m * p * q : ℤ) : ℝ) / n = 1 ∨ ((1 + m * p * q : ℤ) : ℝ) / n = -1 := by
      rcases Int.natAbs_eq N with h | h
      · left; rw [show (1 + m * p * q : ℤ) = (n : ℤ) from h]; push_cast; field_simp
      · right; rw [show (1 + m * p * q : ℤ) = -(n : ℤ) from h]; push_cast; field_simp
    refine and_congr_right fun hw => ?_
    subst hw
    simp only [add_sub_add_right_eq_sub]
    rw [mul_div, mul_div, ← sub_div, ← mul_sub, mul_div_right_comm]
    rcases hsign with h | h <;> rw [h]
    · simp
    · constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨-k, by push_cast; linarith⟩
  set g : closedBall (0 : ℂ) 1 × Circle → LensSpace n a :=
    fun x => H (Complex.arg (x.2 : ℂ), (x.1 : ℂ)) with hgdef
  have hgexp : ∀ (w : closedBall (0 : ℂ) 1) (t : ℝ), g (w, Circle.exp t) = H (t, (w : ℂ)) := by
    intro w t
    refine (hHeq _ _ _ _).2 ⟨rfl, ?_⟩
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
    exact ⟨k, by linarith⟩
  have hgc : Continuous g := by
    have hq : IsQuotientMap (Prod.map (id : closedBall (0 : ℂ) 1 → _) Circle.exp) :=
      (IsOpenMap.id.prodMap isLocalHomeomorph_circleExp.isOpenMap).isQuotientMap
        (continuous_id.prodMap Circle.exp.continuous)
        (Function.Surjective.prodMap Function.surjective_id fun z => ⟨_, Circle.exp_arg z⟩)
    rw [hq.continuous_iff]
    have he : g ∘ Prod.map id Circle.exp =
        fun x : closedBall (0 : ℂ) 1 × ℝ => H (x.2, (x.1 : ℂ)) := funext fun x => hgexp x.1 x.2
    rw [he]
    exact hHc.comp (by fun_prop)
  have hgi : Function.Injective g := fun x y h => by
    obtain ⟨hw, k, hk⟩ := (hHeq _ _ _ _).1 h
    refine Prod.ext (Subtype.ext hw) ?_
    rw [← Circle.exp_arg x.2, ← Circle.exp_arg y.2, Circle.exp_eq_exp]
    exact ⟨k, by linarith⟩
  -- where the two pieces meet
  have hmeet : ∀ y x, j y = g x →
      ‖(x.1 : ℂ)‖ = 1 ∧ (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ T.boundaryTorus 0 := by
    intro y x h
    obtain ⟨z, rfl⟩ := hΨs y
    rw [hj] at h
    have h' := (hker _ _).1 h
    rw [twistMap_tube hpq] at h'
    have hy : (Ψ z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ T.exterior := (Ψ z).2
    simp only [Ψ] at hy ⊢
    rw [h'] at hy ⊢
    have h1 := le_antisymm (mem_closedBall_zero_iff.1 x.1.2) (T.apply_mem_exterior_iff.1 hy)
    exact ⟨h1, T.apply_mem_boundaryTorus_iff.2 ⟨rfl, h1⟩⟩
  have hbd : ∀ (x : closedBall (0 : ℂ) 1 × Circle), ‖(x.1 : ℂ)‖ = 1 →
      ∃ y : T.exterior, (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
          T 0 (N * (Complex.arg (x.2 : ℂ) / n) + tubeShift m p q x.1, x.1) ∧ j y = g x := by
    intro x hx
    have hz : toComplexSphere (T 0 (Complex.arg (x.2 : ℂ) / n, x.1)) ∈ offTubeSet p q :=
      (mem_exterior_iff hpq _).1 (T.apply_mem_exterior_iff.2 hx.ge)
    exact ⟨Ψ ⟨_, hz⟩, twistMap_tube hpq m _ _, hj _⟩
  have hbd' : ∀ y : T.exterior, (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ T.boundaryTorus 0 →
      ∃ x, ‖(x.1 : ℂ)‖ = 1 ∧ g x = j y := by
    rintro y ⟨⟨t, w⟩, ⟨-, hw⟩, htw⟩
    have hw1 : ‖w‖ = 1 := by simpa using hw
    set t0 := (t - tubeShift m p q w) / N
    have hz : toComplexSphere (T 0 (t0, w)) ∈ offTubeSet p q :=
      (mem_exterior_iff hpq _).1 (T.apply_mem_exterior_iff.2 hw1.ge)
    refine ⟨(⟨w, by simp [hw1]⟩, Circle.exp (n * t0)), hw1, ?_⟩
    have hy : y = Ψ ⟨_, hz⟩ := Subtype.ext (by
      rw [← htw]
      change _ = twistMap p q m _
      rw [twistMap_tube hpq]
      congr 2
      have : (N : ℝ) ≠ 0 := Int.cast_ne_zero.2 hN
      simp only [t0, ← hNdef]
      field_simp
      ring)
    rw [hy, hj, hgexp]
    simp only [H]
    rw [mul_div_cancel_left₀ _ hnR.ne']
  refine ⟨j, fun _ => g, (hjc.isClosedEmbedding hji),
    fun _ => hgc.isClosedEmbedding hgi, fun i k h => absurd (Subsingleton.elim i k) h,
    ?_, ?_, ?_, ?_⟩
  · refine Set.eq_univ_of_forall fun P => ?_
    obtain ⟨x, rfl⟩ := hπ.surjective P
    by_cases hx : x ∈ offTubeSet p q
    · exact Or.inl ⟨Ψ ⟨x, hx⟩, hj _⟩
    · obtain ⟨y, rfl⟩ := surjective_toComplexSphere x
      have hy : y ∈ T.openTube := not_not.1 fun h => hx ((mem_exterior_iff hpq y).1 h)
      obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hy
      obtain rfl : i = 0 := Subsingleton.elim _ _
      have hw1 : ‖w‖ < 1 := by simpa using hw
      refine Or.inr (mem_iUnion.2 ⟨0, (⟨w, by simpa using hw1.le⟩, Circle.exp (n * t)), ?_⟩)
      change g _ = _
      rw [hgexp]
      simp only [H]
      rw [mul_div_cancel_left₀ _ hnR.ne']
  · intro i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    ext P
    constructor
    · rintro ⟨⟨y, rfl⟩, ⟨x, hx⟩⟩
      exact ⟨y, (hmeet y x hx.symm).2, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, -, hx⟩ := hbd' y hy
      exact ⟨⟨y, rfl⟩, ⟨x, hx⟩⟩
  · intro i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    ext P
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hyx⟩ := hbd x hx
      refine ⟨y, ?_, hyx⟩
      change (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ T.boundaryTorus 0
      rw [hy]
      exact T.apply_mem_boundaryTorus_iff.2 ⟨rfl, hx⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, hx1, hx⟩ := hbd' y hy
      exact ⟨x, hx1, hx⟩
  · intro i u
    obtain ⟨y, hy, hyx⟩ := hbd (solidTorusMeridian u) (Circle.norm_coe u)
    refine hyx.symm.trans (congrArg j (Subtype.ext ?_))
    rw [hy, hc]
    simp [solidTorusMeridian, T]

end Manifold3.TorusKnotSurgery
