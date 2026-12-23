import Canon.Other.Proofs.Lemmas.Manifold.SpinBall.SpinorParity
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Capped
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CoreFinger

/-!
# Loops of isomorphisms of the quaternions

A closed curve of isomorphisms of `ℍ` whose turned triples turn an odd number of times is, after
the Gram–Schmidt deformation, given by two closed curves of unit quaternions, so it extends over
the plane. This is the extension of a trivialisation over a handle of even framing.

## Main results

* `Canon.SpinBall.HasOddTurn.exists_antipodal_lift`
* `Canon.SpinBall.exists_sphere_extension`
* `Canon.SpinBall.exists_disc_extension`
-/

noncomputable section

open Set Metric Function Topology Module Quaternion
open scoped Quaternion Real unitInterval

namespace Canon.SpinBall

/-- An odd closed curve of triples has a lift between opposite unit quaternions. -/
theorem HasOddTurn.exists_antipodal_lift {f : ℝ → ℍ[ℝ] × ℍ[ℝ] × ℍ[ℝ]} (h : HasOddTurn f) :
    ∃ q : C(ℝ, UnitQuaternion), (∀ t, q (t + 1) = -q t) ∧
      ∀ t, rawPair (q t) = framePair (f t).1 (f t).2.1 (f t).2.2 := by
  obtain ⟨δ, hδ, hp⟩ := h
  let e : C(ℝ, Circle) := ⟨fun t => Circle.exp (2 * π * t), by fun_prop⟩
  let cov := isQuotientCoveringMap_pairMap.isCoveringMap
  obtain ⟨q₀, hq₀⟩ := surjective_pairMap (δ (e 0))
  obtain ⟨Q, ⟨-, hQ⟩, -⟩ := cov.existsUnique_continuousMap_lifts (δ.comp e) 0 q₀ hq₀
  have hQ' : ∀ t, pairMap (Q t) = δ (e t) := congrFun hQ
  have he : ∀ t, e (t + 1) = e t := fun t => by simp [e, mul_add, Circle.exp_add]
  refine ⟨Q, ?_, fun t => (congrArg Subtype.val (hQ' t)).trans (hδ t)⟩
  let Q₁ : C(ℝ, UnitQuaternion) := Q.comp ⟨fun t => t + 1, by fun_prop⟩
  let Qn : C(ℝ, UnitQuaternion) :=
    ⟨fun t => -Q t, (continuous_subtype_val.comp Q.continuous).neg.subtype_mk _⟩
  have hQ₁ : pairMap ∘ Q₁ = pairMap ∘ Q := funext fun t => by
    show pairMap (Q (t + 1)) = pairMap (Q t)
    rw [hQ', hQ', he]
  rcases pairMap_eq_iff.1 (show pairMap (Q₁ 0) = pairMap (Q 0) from congrFun hQ₁ 0) with h0 | h0
  · exfalso
    have hper : Periodic Q 1 := fun t => congrFun
      (cov.eq_of_comp_eq Q₁.continuous Q.continuous hQ₁ 0 h0) t
    obtain ⟨g, hg⟩ := exists_continuousMap_circle (S := Unit)
      (Q.comp ⟨Prod.snd, continuous_snd⟩) fun _ => hper
    let P : C(Circle, UnitQuaternion) := g.comp ⟨fun z => ((), z), by fun_prop⟩
    have hP : (⟨pairMap, continuous_pairMap⟩ : C(UnitQuaternion, Pair)).comp P = δ :=
      ContinuousMap.ext fun z => by
        obtain ⟨a, rfl⟩ := Circle.exp_surjective z
        obtain ⟨t, rfl⟩ : ∃ t, a = 2 * π * t := ⟨a / (2 * π), by field_simp⟩
        exact (congrArg pairMap (hg () t)).trans (hQ' t)
    have : SimplyConnectedSpace UnitQuaternion := simplyConnectedSpace_sphere (by
      rw [Quaternion.finrank_eq_four]; norm_num)
    have hz : closedCurveClass P = 0 := by
      have : Subsingleton (AbelianizedFundamentalGroup UnitQuaternion (P 1)) :=
        RiemannSphere.firstHomology_subsingleton (P 1)
      rw [closedCurveClass, Subsingleton.elim (abelianizedClass (curveClass P)) 0]
      exact map_zero _
    rw [← hP, ← singularHomologyMap_closedCurveClass, hz, map_zero, map_zero] at hp
    exact absurd hp (by decide)
  · refine fun t => congrFun (cov.eq_of_comp_eq Q₁.continuous Qn.continuous ?_ 0 h0) t
    refine hQ₁.trans (funext fun t => ?_)
    exact (pairMap_eq_iff.2 (Or.inr rfl)).symm

/-- The weight of the fixed part of a radial deformation. -/
def innerWeight (r : ℝ) : ℝ :=
  max 0 (min 1 (2 - 2 * r))

theorem innerWeight_mem (r : ℝ) : innerWeight r ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem innerWeight_of_one_le {r : ℝ} (h : 1 ≤ r) : innerWeight r = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

theorem innerWeight_of_le_half {r : ℝ} (h : r ≤ 1 / 2) : innerWeight r = 1 := by
  rw [innerWeight, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem continuous_innerWeight : Continuous innerWeight := by
  unfold innerWeight
  fun_prop

/-- A closed curve in a simply connected space extends over the plane, constantly along the rays
outside the unit disc. -/
theorem exists_sphere_extension {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    (f : C(ℝ, X)) (hf : Periodic f 1) :
    ∃ N : C(ℂ, X), ∀ r : ℝ, 1 ≤ r → ∀ t, N (r * unitPoint t) = f t := by
  have h01 : f 1 = f 0 := by simpa using hf 0
  let p : Path (f 0) (f 0) := ⟨f.comp ⟨fun t : unitInterval => (t : ℝ), by fun_prop⟩,
    by simp, by simp [h01]⟩
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic p (Path.refl (f 0))
  let h : ℝ → ℝ → X := fun s t =>
    H (projIcc 0 1 zero_le_one s, projIcc 0 1 zero_le_one t)
  have hh : Continuous (uncurry h) := H.continuous.comp
    ((continuous_projIcc.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd))
  have hfr : Continuous fun y : unitInterval × ℝ => h y.1 (Int.fract y.2) := by
    have := ContinuousOn.comp_fract (f := fun (y : unitInterval × ℝ) t => h y.1 t)
      (s := fun y : unitInterval × ℝ => y.2) (h := ?_) continuous_snd ?_
    · exact this
    · exact (hh.comp ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
        continuous_snd)).continuousOn
    · intro s
      simp [h]
  obtain ⟨g, hg⟩ := exists_continuousMap_circle ⟨_, hfr⟩ fun s t => by simp
  have hg0 : ∀ c : Circle, g (1, c) = f 0 := fun c => by
    obtain ⟨a, rfl⟩ := Circle.exp_surjective c
    rw [show a = 2 * π * (a / (2 * π)) by field_simp, hg]
    simp [h]
  have hN : Continuous fun z : ℂ => g (⟨innerWeight ‖z‖, innerWeight_mem _⟩, circleDir z) := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    rcases eq_or_ne z 0 with rfl | hz
    · refine (continuousAt_const (y := f 0)).congr ?_
      filter_upwards [ball_mem_nhds (0 : ℂ) (half_pos one_pos)] with w hw
      rw [mem_ball_zero_iff] at hw
      rw [show (⟨innerWeight ‖w‖, innerWeight_mem _⟩ : unitInterval) = 1 from
        Subtype.ext (innerWeight_of_le_half hw.le), hg0]
    · exact g.continuous.continuousAt.comp (ContinuousAt.prodMk
        ((continuous_innerWeight.comp continuous_norm).subtype_mk _).continuousAt
        (continuousAt_circleDir hz))
  refine ⟨⟨_, hN⟩, fun r hr t => ?_⟩
  have hr0 : 0 < r := one_pos.trans_le hr
  have hnorm : ‖(r : ℂ) * unitPoint t‖ = r := by simp [unitPoint, abs_of_pos hr0, -Circle.coe_exp, Circle.norm_coe]
  show g _ = f t
  rw [show (⟨innerWeight ‖(r : ℂ) * unitPoint t‖, innerWeight_mem _⟩ : unitInterval) = 0 from
      Subtype.ext (show innerWeight _ = (0 : ℝ) by rw [hnorm, innerWeight_of_one_le hr]),
    show circleDir ((r : ℂ) * unitPoint t) = Circle.exp (2 * π * t) from circleDir_mul hr0 _, hg]
  have hx : Int.fract t ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  show h (0 : unitInterval) (Int.fract t) = f t
  simp only [h, projIcc_of_mem zero_le_one hx]
  simp [p]
  conv_rhs => rw [← Int.fract_add_floor t]
  simpa using ((hf.int_mul ⌊t⌋) (Int.fract t)).symm

/-- A triangular map of `ℍ` with non-zero diagonal is bijective. -/
theorem bijective_of_triangular (T : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
    (h0 : (T 1).re ≠ 0) (h1 : (T qI).imI ≠ 0) (h2 : (T qJ).imJ ≠ 0) (h3 : (T (qI * qJ)).imK ≠ 0)
    (e0 : (T 1).imI = 0 ∧ (T 1).imJ = 0 ∧ (T 1).imK = 0)
    (e1 : (T qI).imJ = 0 ∧ (T qI).imK = 0) (e2 : (T qJ).imK = 0) : Bijective T := by
  have key : Injective T.toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    have hd : x = x.re • 1 + x.imI • qI + x.imJ • qJ + x.imK • (qI * qJ) := by
      ext <;> simp
    rw [hd] at hx
    simp only [ContinuousLinearMap.coe_coe, map_add, map_smul] at hx
    have a := congrArg (fun y : ℍ[ℝ] => y.imK) hx
    simp [e0.2.2, e1.2, e2, h3] at a
    have b := congrArg (fun y : ℍ[ℝ] => y.imJ) hx
    simp [e0.2.1, e1.1, h2, a] at b
    have c := congrArg (fun y : ℍ[ℝ] => y.imI) hx
    simp [e0.1, h1, a, b] at c
    have d := congrArg (fun y : ℍ[ℝ] => y.re) hx
    simp [h0, a, b, c] at d
    ext <;> simp [a, b, c, d]
  exact ⟨key, LinearMap.injective_iff_surjective.1 key⟩

/-- Read in the frame of a lift of the pair, a triple is triangular with positive diagonal. -/
theorem triangular_of_rawPair {u v w q : ℍ[ℝ]} (h : LinearIndependent ℝ ![u, v, w])
    (hq : ‖q‖ = 1) (hp : rawPair q = framePair u v w) :
    star q * star (unit u) * u * q = (‖u‖ : ℍ[ℝ]) ∧
    (∃ a b : ℝ, 0 < b ∧ star q * star (unit u) * v * q = (a : ℍ[ℝ]) + b • qI) ∧
    ∃ a b c : ℝ, 0 < c ∧ star q * star (unit u) * w * q = (a : ℍ[ℝ]) + b • qI + c • qJ := by
  have hu : u ≠ 0 := h.ne_zero 0
  have hn : (0 : ℝ) < ‖u‖ := norm_pos_iff.2 hu
  have hqq : star q * q = 1 := by
    rw [star_mul_self, normSq_eq_norm_mul_self, hq, mul_one, coe_one]
  have hstar : star (unit u) = ‖u‖⁻¹ • star u := by simp [unit]
  have hconj : ∀ r : ℝ, ∀ x : ℍ[ℝ], star q * ((r : ℍ[ℝ]) + x) * q =
      (r : ℍ[ℝ]) + star q * x * q := fun r x => by
    rw [mul_add, add_mul, mul_assoc, coe_mul_eq_smul, mul_smul_comm, hqq, ← coe_mul_eq_smul,
      mul_one]
  have hback : ∀ x : ℍ[ℝ], star q * (q * x * star q) * q = x := fun x => by
    simp only [← mul_assoc, hqq, one_mul]
    rw [mul_assoc, hqq, mul_one]
  have hsplit : ∀ x : ℍ[ℝ], star q * star (unit u) * x * q =
      ‖u‖⁻¹ • (((star u * x).re : ℍ[ℝ]) + star q * conjProd u x * q) := fun x => by
    rw [hstar, ← hconj]
    simp only [mul_smul_comm, smul_mul_assoc, mul_assoc, conjProd]
    congr 2
    rw [← mul_assoc (star u)]
    congr 1
    exact (Quaternion.re_add_im _).symm
  set c₁ := conjProd u v
  set o := orthPart (unit c₁) (conjProd u w)
  have hc₁ : 0 < ‖c₁‖ := norm_pos_iff.2 (conjProd_ne_zero h)
  have ho : 0 < ‖o‖ := norm_pos_iff.2 (orthPart_ne_zero h)
  have hI : star q * unit c₁ * q = qI := by
    rw [← show q * qI * star q = unit c₁ from congrArg Prod.fst hp, hback]
  have hJ : star q * unit o * q = qJ := by
    rw [← show q * qJ * star q = unit o from congrArg Prod.snd hp, hback]
  have hnorm : ∀ {x : ℍ[ℝ]}, 0 < ‖x‖ → x = ‖x‖ • unit x := fun hx => by
    rw [unit, smul_inv_smul₀ hx.ne']
  refine ⟨?_, ⟨‖u‖⁻¹ * (star u * v).re, ‖u‖⁻¹ * ‖c₁‖, by positivity, ?_⟩,
    ‖u‖⁻¹ * (star u * w).re, ‖u‖⁻¹ * (conjProd u w * star (unit c₁)).re, ‖u‖⁻¹ * ‖o‖,
    by positivity, ?_⟩
  · rw [hstar]
    simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
    rw [← mul_assoc (star u), star_mul_self, coe_mul_eq_smul, mul_smul_comm, hqq, smul_smul,
      normSq_eq_norm_mul_self, inv_mul_cancel_left₀ hn.ne', ← coe_mul_eq_smul, mul_one]
  · rw [hsplit, show conjProd u v = c₁ from rfl]
    conv_lhs => rw [hnorm hc₁]
    rw [mul_smul_comm, smul_mul_assoc, hI,
      smul_add, smul_smul, ← coe_smul, smul_eq_mul]
  · have e : conjProd u w =
        (conjProd u w * star (unit c₁)).re • unit c₁ + ‖o‖ • unit o := by
      rw [← hnorm ho]
      simp [o, orthPart]
    rw [hsplit]
    conv_lhs => rw [e]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hI, hJ, smul_add, smul_smul,
      ← coe_smul, smul_eq_mul]
    abel

/-- The rotation by half the angle in the plane of `1` and `i`. -/
def halfTurn (t : ℝ) : ℍ[ℝ] :=
  (Real.cos (π * t) : ℍ[ℝ]) + Real.sin (π * t) • qI

theorem continuous_halfTurn : Continuous halfTurn := by
  exact (Quaternion.continuous_coe.comp (by fun_prop : Continuous fun t => Real.cos (π * t))).add
    ((by fun_prop : Continuous fun t => Real.sin (π * t)).smul continuous_const)

theorem halfTurn_add_one (t : ℝ) : halfTurn (t + 1) = -halfTurn t := by
  rw [halfTurn, halfTurn, mul_add, mul_one, Real.cos_add_pi, Real.sin_add_pi]
  push_cast
  module

theorem norm_halfTurn (t : ℝ) : ‖halfTurn t‖ = 1 := by
  have h : ‖halfTurn t‖ * ‖halfTurn t‖ = 1 := by
    rw [← normSq_eq_norm_mul_self, normSq_def']
    simp [halfTurn]
  nlinarith [norm_nonneg (halfTurn t)]

theorem halfTurn_mul_self (t : ℝ) :
    halfTurn t * halfTurn t = (Real.cos (2 * π * t) : ℍ[ℝ]) + Real.sin (2 * π * t) • qI := by
  have hc : Real.cos (2 * π * t) = Real.cos (π * t) ^ 2 - Real.sin (π * t) ^ 2 := by
    rw [mul_assoc, Real.cos_two_mul']
  have hs : Real.sin (2 * π * t) = 2 * Real.sin (π * t) * Real.cos (π * t) := by
    rw [mul_assoc, Real.sin_two_mul]
  ext <;> simp [halfTurn, hc, hs, pow_two]
  ring

theorem halfTurn_mul_qI (t : ℝ) :
    halfTurn t * qI * halfTurn t =
      ((-Real.sin (2 * π * t) : ℝ) : ℍ[ℝ]) + Real.cos (2 * π * t) • qI := by
  have hc : Real.cos (2 * π * t) = Real.cos (π * t) ^ 2 - Real.sin (π * t) ^ 2 := by
    rw [mul_assoc, Real.cos_two_mul']
  have hs : Real.sin (2 * π * t) = 2 * Real.sin (π * t) * Real.cos (π * t) := by
    rw [mul_assoc, Real.sin_two_mul]
  ext <;> simp [halfTurn, hc, hs] <;> ring

theorem halfTurn_mul_qJ (t : ℝ) : halfTurn t * qJ * halfTurn t = qJ := by
  have := Real.cos_sq_add_sin_sq (π * t)
  ext <;> simp [halfTurn] <;> linarith

/-- Multiplication by unit quaternions on both sides is bijective. -/
theorem bijective_conj {a b : ℍ[ℝ]} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    Bijective fun x => a * x * b := by
  have e : ∀ {c : ℍ[ℝ]}, ‖c‖ = 1 → c * star c = 1 ∧ star c * c = 1 := fun hc => by
    constructor <;> simp [self_mul_star, star_mul_self, normSq_eq_norm_mul_self, hc]
  refine bijective_iff_has_inverse.2 ⟨fun y => star a * y * star b, fun y => ?_, fun y => ?_⟩ <;>
    simp only [← mul_assoc, (e ha).1, (e ha).2, one_mul] <;>
    simp only [mul_assoc, (e hb).1, (e hb).2, mul_one]

/-- The segment between two maps of `ℍ`. -/
def blend (μ : ℝ) (A B : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  (ContinuousLinearMap.lsmul ℝ ℝ (1 - μ)).comp A + (ContinuousLinearMap.lsmul ℝ ℝ μ).comp B

theorem blend_apply (μ : ℝ) (A B : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (x : ℍ[ℝ]) :
    blend μ A B x = (1 - μ) • A x + μ • B x :=
  rfl

theorem blend_zero (A B : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) : blend 0 A B = A :=
  ContinuousLinearMap.ext fun x => by simp [blend_apply]

theorem blend_one (A B : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) : blend 1 A B = B :=
  ContinuousLinearMap.ext fun x => by simp [blend_apply]

theorem continuous_blend :
    Continuous fun p : ℝ × (ℍ[ℝ] →L[ℝ] ℍ[ℝ]) × (ℍ[ℝ] →L[ℝ] ℍ[ℝ]) => blend p.1 p.2.1 p.2.2 := by
  have hl : Continuous fun a : ℝ => (ContinuousLinearMap.lsmul ℝ ℝ a : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) :=
    (ContinuousLinearMap.lsmul ℝ ℝ).continuous
  exact ((hl.comp (continuous_const.sub continuous_fst)).clm_comp continuous_snd.fst).add
    ((hl.comp continuous_fst).clm_comp continuous_snd.snd)

/-- The factor `ε` on the last coordinate. -/
def lastScale (ε : ℝ) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => x + ((ε - 1) * x.imK) • (qI * qJ)
      map_add' := fun x y => by simp only [imK_add]; module
      map_smul' := fun a x => by simp only [imK_smul, smul_eq_mul, RingHom.id_apply]; module }

theorem lastScale_apply (ε : ℝ) (x : ℍ[ℝ]) : lastScale ε x = x + ((ε - 1) * x.imK) • (qI * qJ) :=
  rfl

/-- The last scaling commutes with the turns in the plane of `1` and `i`. -/
theorem lastScale_turn (ε t : ℝ) (x : ℍ[ℝ]) :
    star (halfTurn t) * lastScale ε x * star (halfTurn t) =
      lastScale ε (star (halfTurn t) * x * star (halfTurn t)) := by
  have := Real.cos_sq_add_sin_sq (π * t)
  rw [lastScale_apply, lastScale_apply]
  ext <;> simp [halfTurn] <;> grind

/-- A closed family of triangular isomorphisms with positive first diagonal entries is joined to
one last scaling. -/
theorem exists_bijective_blend (S : ℝ → ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (hc : Continuous S)
    (hb : ∀ t, Bijective (S t)) (h0 : ∀ t, ∃ a : ℝ, 0 < a ∧ S t 1 = (a : ℍ[ℝ]))
    (h1 : ∀ t, ∃ a b : ℝ, 0 < b ∧ S t qI = (a : ℍ[ℝ]) + b • qI)
    (h2 : ∀ t, ∃ a b c : ℝ, 0 < c ∧ S t qJ = (a : ℍ[ℝ]) + b • qI + c • qJ) :
    ∃ ε : ℝ, Bijective (lastScale ε) ∧
      ∀ t, ∀ μ ∈ Icc (0 : ℝ) 1, Bijective (blend μ (S t) (lastScale ε)) := by
  have hSk : ∀ t, (S t (qI * qJ)).imK ≠ 0 := fun t h => by
    obtain ⟨a₀, -, e₀⟩ := h0 t
    obtain ⟨a₁, b₁, -, e₁⟩ := h1 t
    obtain ⟨a₂, b₂, c₂, -, e₂⟩ := h2 t
    obtain ⟨x, hx⟩ := (hb t).2 (qI * qJ)
    have hd : x = x.re • 1 + x.imI • qI + x.imJ • qJ + x.imK • (qI * qJ) := by ext <;> simp
    rw [hd] at hx
    simp only [map_add, map_smul, e₀, e₁, e₂] at hx
    have := congrArg (fun y : ℍ[ℝ] => y.imK) hx
    simp [h] at this
  refine ⟨if 0 < (S 0 (qI * qJ)).imK then 1 else -1, ?_⟩
  set ε : ℝ := if 0 < (S 0 (qI * qJ)).imK then 1 else -1 with hε
  have h2' : ε * ε = 1 := by rw [hε]; split_ifs <;> norm_num
  have hpos : ∀ {μ p : ℝ}, μ ∈ Icc (0 : ℝ) 1 → 0 < p → (1 - μ) * p + μ ≠ 0 :=
    fun {μ p} hμ hp => by nlinarith [mul_nonneg (sub_nonneg.2 hμ.2) hp.le, hμ.1]
  have hεk : ∀ t, 0 < ε * (S t (qI * qJ)).imK := by
    have h0' : 0 < ε * (S 0 (qI * qJ)).imK := by
      rw [hε]
      split_ifs with h
      · linarith
      · linarith [lt_of_le_of_ne (not_lt.1 h) (hSk 0)]
    intro t
    by_contra hn
    obtain ⟨s, -, hs⟩ := isPreconnected_univ.intermediate_value (mem_univ t) (mem_univ (0 : ℝ))
      (continuous_const.mul
        (Quaternion.continuous_imK.comp (hc.clm_apply continuous_const))).continuousOn
      ⟨not_lt.1 hn, h0'.le⟩
    rcases mul_eq_zero.1 hs with h | h
    · exact mul_self_ne_zero.1 (h2'.symm ▸ one_ne_zero) h
    · exact hSk s h
  refine ⟨?_, fun t μ hμ => ?_⟩
  · refine bijective_of_triangular _ ?_ ?_ ?_ ?_ ⟨?_, ?_, ?_⟩ ⟨?_, ?_⟩ ?_ <;>
      simp [lastScale_apply]
    intro h
    rw [h] at h2'
    simp at h2'
  obtain ⟨a₀, ha₀, e₀⟩ := h0 t
  obtain ⟨a₁, b₁, hb₁, e₁⟩ := h1 t
  obtain ⟨a₂, b₂, c₂, hc₂, e₂⟩ := h2 t
  refine bijective_of_triangular _ ?_ ?_ ?_ ?_ ⟨?_, ?_, ?_⟩ ⟨?_, ?_⟩ ?_ <;>
    simp [blend_apply, e₀, e₁, e₂, lastScale_apply, hpos hμ ha₀, hpos hμ hb₁, hpos hμ hc₂]
  intro h
  refine hpos hμ (hεk t) ?_
  linear_combination ε * h - μ * h2'

/-- The two loops absorb the turns. -/
theorem mul_turn_eq {a q h x : ℍ[ℝ]} (hq : star q * q = 1) (hh : star h * h = 1) :
    a * q * star h * star h * star q * (q * h) * x * star (q * h) =
      a * q * (star h * x * star h) * star q := by
  simp only [star_mul, ← mul_assoc]
  rw [mul_assoc _ (star q) q, hq, mul_one, mul_assoc _ (star h) h, hh, mul_one]

/-- A closed curve of isomorphisms of `ℍ` whose turned triples are odd extends over the plane by
isomorphisms, constantly along the rays outside the unit disc. -/
theorem exists_disc_extension (G : ℝ → ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (hc : Continuous G)
    (hper : Periodic G 1) (hb : ∀ t, Bijective (G t))
    (hodd : HasOddTurn fun t => (G t (halfTurn t * halfTurn t), G t (halfTurn t * qI * halfTurn t),
      G t qJ)) :
    ∃ N : ℂ → ℍ[ℝ] →L[ℝ] ℍ[ℝ], Continuous N ∧ (∀ z, Bijective (N z)) ∧
      ∀ r : ℝ, 1 ≤ r → ∀ t, N (r * unitPoint t) = G t := by
  obtain ⟨q, hq1, hq⟩ := hodd.exists_antipodal_lift
  have hhs : ∀ t, halfTurn t * star (halfTurn t) = 1 ∧ star (halfTurn t) * halfTurn t = 1 :=
    fun t => by
      constructor <;>
        simp [self_mul_star, star_mul_self, normSq_eq_norm_mul_self, norm_halfTurn]
  let P : ℝ → ℍ[ℝ] →L[ℝ] ℍ[ℝ] := fun t =>
    (G t).comp (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (halfTurn t) (halfTurn t))
  have hP : ∀ t x, P t x = G t (halfTurn t * x * halfTurn t) := fun t x => by simp [P]
  have hPb : ∀ t, Bijective (P t) := fun t =>
    (hb t).comp (bijective_conj (norm_halfTurn t) (norm_halfTurn t))
  have hPc : Continuous P := hc.clm_comp
    (((ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ]).continuous.comp continuous_halfTurn).clm_apply
      continuous_halfTurn)
  set u : ℝ → ℍ[ℝ] := fun t => P t 1 with hu
  have hind : ∀ t, LinearIndependent ℝ ![u t, P t qI, P t qJ] := fun t => by
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hu, ← map_smul, ← map_add] at hg
    have h := (hPb t).1 (hg.trans (map_zero _).symm)
    intro i
    fin_cases i
    · simpa using congrArg (fun y : ℍ[ℝ] => y.re) h
    · simpa using congrArg (fun y : ℍ[ℝ] => y.imI) h
    · simpa using congrArg (fun y : ℍ[ℝ] => y.imJ) h
  have hu0 : ∀ t, u t ≠ 0 := fun t => (hind t).ne_zero 0
  have hun : ∀ t, ‖unit (u t)‖ = 1 := fun t => norm_smul_inv_norm (hu0 t)
  have huc : Continuous fun t => unit (u t) := by
    have : Continuous u := hPc.clm_apply continuous_const
    exact (this.norm.inv₀ fun t => norm_ne_zero_iff.2 (hu0 t)).smul this
  have hqn : ∀ t, ‖(q t : ℍ[ℝ])‖ = 1 := fun t => mem_sphere_zero_iff_norm.1 (q t).2
  have hqc : Continuous fun t => (q t : ℍ[ℝ]) := continuous_subtype_val.comp q.continuous
  have htri : ∀ t, rawPair (q t) = framePair (u t) (P t qI) (P t qJ) := fun t => by
    rw [hq t]
    simp [hu, hP, halfTurn_mul_qJ]
  let S : ℝ → ℍ[ℝ] →L[ℝ] ℍ[ℝ] := fun t =>
    (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (star (q t : ℍ[ℝ]) * star (unit (u t))) (q t)).comp
      (P t)
  have hS : ∀ t x, S t x = star (q t : ℍ[ℝ]) * star (unit (u t)) * P t x * q t :=
    fun t x => by simp [S]
  have hSc : Continuous S :=
    (((ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ]).continuous.comp
      (hqc.star.mul huc.star)).clm_apply hqc).clm_comp hPc
  have hSb : ∀ t, Bijective (S t) := fun t =>
    (bijective_conj (by simp [norm_mul, hun, hqn]) (hqn t)).comp (hPb t)
  have hinv : ∀ t x, unit (u t) * q t * S t x * star (q t : ℍ[ℝ]) = P t x := fun t x => by
    rw [hS]
    simp only [← mul_assoc]
    rw [mul_assoc (unit (u t)) (q t : ℍ[ℝ]), mul_star_unit, mul_one, self_mul_star,
      normSq_unit (hu0 t), coe_one, one_mul, mul_assoc, mul_star_unit, mul_one]
  have htriS := fun t => triangular_of_rawPair (hind t) (hqn t) (htri t)
  obtain ⟨ε, hR, hblend⟩ := exists_bijective_blend S hSc hSb
    (fun t => ⟨_, norm_pos_iff.2 (hu0 t), (hS t 1).trans (htriS t).1⟩)
    (fun t => by simpa only [hS] using (htriS t).2.1)
    (fun t => by simpa only [hS] using (htriS t).2.2)
  -- the two closed curves of unit quaternions
  let UL : C(ℝ, UnitQuaternion) := ⟨fun t => ⟨unit (u t) * q t * star (halfTurn t) *
      star (halfTurn t) * star (q t : ℍ[ℝ]), mem_sphere_zero_iff_norm.2 (by
        simp [norm_mul, hun, hqn, norm_halfTurn])⟩,
    ((((huc.mul hqc).mul continuous_halfTurn.star).mul continuous_halfTurn.star).mul
      hqc.star).subtype_mk _⟩
  let QL : C(ℝ, UnitQuaternion) := ⟨fun t => ⟨q t * halfTurn t, mem_sphere_zero_iff_norm.2 (by
    simp [norm_mul, hqn, norm_halfTurn])⟩, (hqc.mul continuous_halfTurn).subtype_mk _⟩
  have huper : ∀ t, u (t + 1) = u t := fun t => by
    simp [hu, hP, hper t, halfTurn_add_one]
  have : SimplyConnectedSpace UnitQuaternion := simplyConnectedSpace_sphere (by
    rw [Quaternion.finrank_eq_four]; norm_num)
  obtain ⟨NU, hNU⟩ := exists_sphere_extension UL fun t => Subtype.ext (by
    simp [UL, huper, hq1, halfTurn_add_one])
  obtain ⟨NQ, hNQ⟩ := exists_sphere_extension QL fun t => Subtype.ext (by
    simp [QL, hq1, halfTurn_add_one])
  obtain ⟨g, hg⟩ := exists_continuousMap_circle (S := Unit)
    ⟨fun p : Unit × ℝ => G p.2, hc.comp continuous_snd⟩ fun _ t => hper t
  let inner : ℂ → ℍ[ℝ] →L[ℝ] ℍ[ℝ] := fun z => (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ]
    ((NU (2 * z) : ℍ[ℝ]) * (NQ (2 * z) : ℍ[ℝ])) (star (NQ (2 * z) : ℍ[ℝ]))).comp (lastScale ε)
  have hinner : Continuous inner := by
    have h2 : Continuous fun z : ℂ => 2 * z := continuous_const.mul continuous_id
    have hU := continuous_subtype_val.comp (NU.continuous.comp h2)
    have hQ := continuous_subtype_val.comp (NQ.continuous.comp h2)
    exact (((ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ]).continuous.comp (hU.mul hQ)).clm_apply
      hQ.star).clm_comp continuous_const
  have hNn : ∀ p : UnitQuaternion, ‖(p : ℍ[ℝ])‖ = 1 := fun p => mem_sphere_zero_iff_norm.1 p.2
  refine ⟨fun z => blend (innerWeight ‖z‖) (g ((), circleDir z)) (inner z),
    continuous_iff_continuousAt.2 fun z => ?_, fun z => ?_, fun r hr t => ?_⟩
  · rcases eq_or_ne z 0 with rfl | hz
    · refine hinner.continuousAt.congr ?_
      filter_upwards [ball_mem_nhds (0 : ℂ) (half_pos one_pos)] with w hw
      rw [mem_ball_zero_iff] at hw
      rw [innerWeight_of_le_half hw.le, blend_one]
    · have hgd : ContinuousAt (fun w => g ((), circleDir w)) z :=
        g.continuous.continuousAt.comp (f := fun w => ((), circleDir w))
          (continuousAt_const.prodMk (continuousAt_circleDir hz))
      have hw : ContinuousAt (fun w : ℂ => (innerWeight ‖w‖, g ((), circleDir w), inner w)) z :=
        (continuous_innerWeight.comp continuous_norm).continuousAt.prodMk
          (hgd.prodMk hinner.continuousAt)
      exact continuous_blend.continuousAt.comp
        (f := fun w : ℂ => (innerWeight ‖w‖, g ((), circleDir w), inner w)) hw
  · dsimp only
    rcases le_or_gt ‖z‖ (1 / 2) with hz | hz
    · rw [innerWeight_of_le_half hz, blend_one]
      exact (bijective_conj (by simp [norm_mul, hNn])
        (by simp [hNn])).comp hR
    obtain ⟨a, ha⟩ := Circle.exp_surjective (circleDir z)
    obtain ⟨t, rfl⟩ : ∃ t, a = 2 * π * t := ⟨a / (2 * π), by field_simp⟩
    have hz2 : 2 * z = ((2 * ‖z‖ : ℝ) : ℂ) * unitPoint t := by
      rw [show unitPoint t = (circleDir z : ℂ) from congrArg Subtype.val ha]
      push_cast
      rw [mul_assoc, norm_mul_circleDir]
    set μ := innerWeight ‖z‖
    have e1 : g ((), circleDir z) = G t := by rw [← ha]; exact hg () t
    have hfac : ∀ x, blend μ (g ((), circleDir z)) (inner z) x = unit (u t) * q t *
        blend μ (S t) (lastScale ε) (star (halfTurn t) * x * star (halfTurn t)) *
        star (q t : ℍ[ℝ]) := fun x => by
      simp only [blend_apply, inner, e1, hz2, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.mulLeftRight_apply, hNU _ (show (1 : ℝ) ≤ 2 * ‖z‖ by linarith),
        hNQ _ (show (1 : ℝ) ≤ 2 * ‖z‖ by linarith), mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
        hinv, ← lastScale_turn]
      congr 1
      · congr 1
        rw [hP]
        congr 1
        simp only [← mul_assoc, (hhs t).1, one_mul]
        rw [mul_assoc, (hhs t).2, mul_one]
      · congr 1
        have eU : (UL t : ℍ[ℝ]) = unit (u t) * q t * star (halfTurn t) * star (halfTurn t) *
          star (q t : ℍ[ℝ]) := rfl
        have eQ : (QL t : ℍ[ℝ]) = q t * halfTurn t := rfl
        rw [eU, eQ]
        exact mul_turn_eq (star_mul_unit (q t)) (hhs t).2
    rw [show ⇑(blend μ (g ((), circleDir z)) (inner z)) = fun x => unit (u t) * q t *
      blend μ (S t) (lastScale ε) (star (halfTurn t) * x * star (halfTurn t)) *
        star (q t : ℍ[ℝ]) from funext hfac]
    exact (bijective_conj (a := unit (u t) * q t) (by simp [norm_mul, hun, hqn])
      (by simp [hqn])).comp ((hblend t μ (innerWeight_mem _)).comp
        (bijective_conj (by simp [norm_halfTurn])
          (by simp [norm_halfTurn])))
  · have hr0 : 0 < r := one_pos.trans_le hr
    have hn : ‖(r : ℂ) * unitPoint t‖ = r := by
      simp [unitPoint, abs_of_pos hr0, -Circle.coe_exp, Circle.norm_coe]
    have hd : circleDir ((r : ℂ) * unitPoint t) = Circle.exp (2 * π * t) := circleDir_mul hr0 _
    dsimp only
    rw [hn, innerWeight_of_one_le hr, blend_zero, hd]
    exact hg () t

end Canon.SpinBall

end
