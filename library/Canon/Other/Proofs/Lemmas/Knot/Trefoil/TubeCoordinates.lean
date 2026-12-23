import Canon.Other.Proofs.Lemmas.Manifold.Tube.Exterior
import Canon.Other.Proofs.Manifold.TopologicalOrientation
import Canon.Other.Proofs.Manifold.FirstHomology
import Canon.Other.Proofs.Lemmas.Knot.ExteriorGroup.CentralLoop
import Canon.Other.Proofs.Lemmas.Knot.TorusKnotGroup
import Canon.Other.Proofs.Lemmas.Knot.TorusLoops
import Canon.Other.Proofs.Lemmas.Knot.Trefoil.Tube
import Canon.Other.Proofs.Lemmas.Manifold.StandardTubeOrientation
import Canon.Other.Proofs.Lemmas.Topology.CircleDegree

/-!
# Coordinates on a tube about the trefoil

The trefoil is an orbit of the rotation with weights `(2, 3)`, and `(5/3 w)² - (5/4 z)³` turns
six times along each orbit and vanishes on the trefoil alone. The framing of the tube below is
three turns back from the orbits' coordinates, so that the orbit on the boundary torus is six
meridians and one longitude.
-/

noncomputable section

open Topology Real
open scoped unitInterval

namespace Canon.KnotExample

open SphereThree

/-- The shear `(z, w) ↦ (z, z⁻³ w)` of `S¹ × ℂ`. -/
def circleTripleTwist : Circle × ℂ ≃ₜ Circle × ℂ where
  toFun p := (p.1, (((p.1 ^ 3)⁻¹ : Circle) : ℂ) * p.2)
  invFun p := (p.1, ((p.1 ^ 3 : Circle) : ℂ) * p.2)
  left_inv p := Prod.ext rfl (by
    show ((p.1 ^ 3 : Circle) : ℂ) * ((((p.1 ^ 3)⁻¹ : Circle) : ℂ) * p.2) = p.2
    rw [← mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul])
  right_inv p := Prod.ext rfl (by
    show (((p.1 ^ 3)⁻¹ : Circle) : ℂ) * (((p.1 ^ 3 : Circle) : ℂ) * p.2) = p.2
    rw [← mul_assoc, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_mul])
  continuous_toFun := by
    refine continuous_fst.prodMk (Continuous.mul ?_ continuous_snd)
    exact continuous_subtype_val.comp ((((continuous_fst (X := Circle) (Y := ℂ))).pow 3).inv)
  continuous_invFun := by
    refine continuous_fst.prodMk (Continuous.mul ?_ continuous_snd)
    exact continuous_subtype_val.comp (continuous_fst.pow 3)

/-- The open tube about the trefoil. -/
def trefoilTubeMap : Circle × ℂ → SphereThree :=
  standardTubeMap ∘ twoStrandTubeMap (3 / 4) 3 ∘ circleTripleTwist

theorem isOpenEmbedding_trefoilTubeMap : IsOpenEmbedding trefoilTubeMap :=
  isOpenEmbedding_standardTubeMap.comp
    ((isOpenEmbedding_twoStrandTubeMap (by norm_num) (by decide)).comp
      circleTripleTwist.isOpenEmbedding)

/-- The closed tube about the trefoil with framing zero. -/
def trefoilTube (p : SolidTorus) : SphereThree := trefoilTubeMap (p.1, p.2)

theorem isTube_trefoilTube : IsTube trefoilTube :=
  ⟨trefoilTubeMap, isOpenEmbedding_trefoilTubeMap, fun _ => rfl⟩

theorem tubeCore_trefoilTube : tubeCore trefoilTube = trefoilKnot.sphereImage := by
  have h0 : ∀ z, trefoilTubeMap (z, 0) = standardTubeMap (twoStrandTubeMap (3 / 4) 3 (z, 0)) :=
    fun z => by simp [trefoilTubeMap, circleTripleTwist]
  ext q
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨a, rfl⟩ : ∃ a, Circle.exp a = z := ⟨_, Circle.exp_arg z⟩
    refine ⟨trefoilCurve (a / (2 * π)), Set.mem_iUnion.2 ⟨⟨0, one_pos⟩, _, rfl⟩, ?_⟩
    rw [toSphereThree_trefoilCurve, ← standardTubeMap_twoStrand,
      mul_div_cancel₀ a (by positivity : (2 * π) ≠ 0)]
    exact (h0 _).symm
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hp
    exact ⟨Circle.exp (2 * π * t), (h0 _).trans
      ((standardTubeMap_twoStrand t).trans (toSphereThree_trefoilCurve t).symm)⟩

/-- The function `(5/3 w)² - (5/4 z)³`. -/
def cuspEquation (q : SphereThree) : ℂ :=
  (5 / 3 * secondCoord q) ^ 2 - (5 / 4 * firstCoord q) ^ 3

theorem continuous_cuspEquation : Continuous cuspEquation :=
  ((continuous_secondCoord.const_mul _).pow 2).sub ((continuous_firstCoord.const_mul _).pow 3)

theorem cuspEquation_eq_zero_iff (q : SphereThree) :
    cuspEquation q = 0 ↔ q ∈ trefoilKnot.sphereImage := by
  have h1 : (trefoilCoord q).1 = 5 / 4 * firstCoord q := by
    rw [trefoilCoord]; apply Complex.ext <;> simp [firstCoord]
  have h2 : (trefoilCoord q).2 = 5 / 3 * secondCoord q := by
    rw [trefoilCoord]; apply Complex.ext <;> simp [secondCoord]
  rw [cuspEquation, ← h1, ← h2, mem_sphereImage_iff, sub_eq_zero]
  set z := (trefoilCoord q).1 with hz
  set w := (trefoilCoord q).2 with hw
  constructor
  · intro h
    rcases eq_or_ne z 0 with h0 | h0
    · rw [h0, zero_pow three_ne_zero] at h
      exact ⟨0, Prod.ext (by simp [← hz, h0]) (by simp [← hw, (pow_eq_zero_iff two_ne_zero).1 h])⟩
    · refine ⟨w / z, Prod.ext ?_ ?_⟩
      · show (w / z) ^ 2 = _
        rw [div_pow, h, ← hz]; field_simp
      · show (w / z) ^ 3 = _
        rw [div_pow, ← hw, div_eq_iff (pow_ne_zero _ h0), ← h]; ring
  · rintro ⟨x, hx⟩
    rw [hz, hw, ← hx]
    ring

theorem cuspEquation_weightedRotation (u : Circle) (q : SphereThree) :
    cuspEquation (weightedRotation 3 2 u q) = ((u ^ 6 : Circle) : ℂ) * cuspEquation q := by
  simp only [cuspEquation, weightedRotation, firstCoord_ofCoords, secondCoord_ofCoords,
    zpow_ofNat, Circle.coe_pow]
  ring

theorem continuous_weightedRotation :
    Continuous fun p : Circle × SphereThree => weightedRotation 3 2 p.1 p.2 :=
  continuous_ofCoords
    ((continuous_subtype_val.comp (continuous_fst.pow 2)).mul
      (continuous_firstCoord.comp continuous_snd))
    ((continuous_subtype_val.comp ((continuous_zpow (G := Circle) 3).comp continuous_fst)).mul
      (continuous_secondCoord.comp continuous_snd)) _

theorem weightedRotation_mem_compl (u : Circle) {q : SphereThree}
    (hq : q ∈ (tubeCore trefoilTube)ᶜ) :
    weightedRotation 3 2 u q ∈ (tubeCore trefoilTube)ᶜ := by
  rw [tubeCore_trefoilTube, Set.mem_compl_iff, ← cuspEquation_eq_zero_iff] at hq ⊢
  rw [cuspEquation_weightedRotation]
  exact mul_ne_zero (Circle.coe_ne_zero _) hq

theorem univBall_apply (w : ℂ) :
    OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 8) w =
      (((1 / 8) * (√(1 + ‖w‖ ^ 2))⁻¹ : ℝ) : ℂ) * w := by
  rw [OpenPartialHomeomorph.univBall, dif_pos (by norm_num : (0 : ℝ) < 1 / 8)]
  simp [OpenPartialHomeomorph.univUnitBall_apply, OpenPartialHomeomorph.unitBallBall,
    Complex.real_smul, mul_assoc]

/-- The orbit of a point of the boundary torus runs six times round and once along it. -/
theorem trefoilTube_orbit (u : Circle) :
    trefoilTube (SolidTorus.boundaryMap (u, u ^ 6)) =
      weightedRotation 3 2 u (trefoilTube (SolidTorus.boundaryMap (1, 1))) := by
  have h : (((u ^ 3)⁻¹ : Circle) : ℂ) * ((u ^ 6 : Circle) : ℂ) = (u : ℂ) ^ 3 := by
    rw [← Circle.coe_mul, show (u ^ 3)⁻¹ * u ^ 6 = u ^ 3 by
      rw [inv_mul_eq_iff_eq_mul, ← pow_add], Circle.coe_pow]
  have hn : ∀ z : ℂ, ‖(u : ℂ) ^ 3 * z‖ = ‖z‖ := fun z => by simp [Circle.norm_coe]
  simp only [trefoilTube, trefoilTubeMap, Function.comp_apply, circleTripleTwist,
    Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, SolidTorus.boundaryMap, twoStrandTubeMap,
    univBall_apply, h, Circle.coe_one, mul_one, one_pow, inv_one, norm_one]
  have hnorm : ‖(u : ℂ) ^ 3‖ = 1 := by simp [Circle.norm_coe]
  rw [hnorm]
  rw [one_pow]
  set e : ℂ := (((1 / 8) * (√(1 + (1 : ℝ)))⁻¹ : ℝ) : ℂ)
  have hv : ((3 / 4 : ℝ) : ℂ) * (u : ℂ) ^ 3 + e * (u : ℂ) ^ 3 =
      (u : ℂ) ^ 3 * (((3 / 4 : ℝ) : ℂ) + e) := by ring
  refine ext_coord ?_ ?_
  · simp only [weightedRotation, firstCoord_ofCoords, firstCoord_standardTubeMap]
    rw [hv, Complex.normSq_mul, Complex.normSq_eq_norm_sq ((u : ℂ) ^ 3), hnorm, one_pow, one_mul,
      Circle.coe_one, Circle.coe_pow, mul_one_div]
  · simp only [weightedRotation, secondCoord_ofCoords, secondCoord_standardTubeMap]
    rw [hv, Complex.normSq_mul, Complex.normSq_eq_norm_sq ((u : ℂ) ^ 3), hnorm, one_pow, one_mul,
      zpow_ofNat, Circle.coe_pow, mul_div_assoc]

/-- The angle of `cuspEquation`, on the complement of the trefoil. -/
def cuspAngle : C(↥(tubeCore trefoilTube)ᶜ, Circle) :=
  have hne : ∀ q : ↥(tubeCore trefoilTube)ᶜ, cuspEquation q.1 ≠ 0 := fun q h =>
    q.2 ((Set.ext_iff.1 tubeCore_trefoilTube q.1).2 ((cuspEquation_eq_zero_iff _).1 h))
  ⟨fun q => ⟨cuspEquation q.1 / (‖cuspEquation q.1‖ : ℂ),
      mem_sphere_zero_iff_norm.2 (by simp [hne q])⟩,
    ((continuous_cuspEquation.comp continuous_subtype_val).div
      (Complex.continuous_ofReal.comp
        (continuous_cuspEquation.comp continuous_subtype_val).norm)
      fun q => by simpa using hne q).subtype_mk _⟩

/-- The base point, `τ (1, 1)`. -/
abbrev tubeBase : ↥(tubeCore trefoilTube)ᶜ := isTube_trefoilTube.torusInCompl (1, 1)

/-- The value of `cuspEquation` on a point of the meridian circle through the base point. -/
theorem re_cuspEquation_meridian_pos (w : Circle) :
    0 < (cuspEquation (trefoilTube (SolidTorus.boundaryMap (1, w))) *
      (starRingEnd ℂ) (w : ℂ)).re := by
  set d : ℝ := 1 / 8 * (√2)⁻¹ with hd
  have h2 : (1 : ℝ) ≤ √2 ∧ √2 ≤ 2 :=
    ⟨Real.one_le_sqrt.2 (by norm_num), Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩⟩
  have hd0 : 0 < d := by positivity
  have hd1 : d ≤ 1 / 8 := mul_le_of_le_one_right (by norm_num) (inv_le_one_of_one_le₀ h2.1)
  set v : ℂ := ((3 / 4 : ℝ) : ℂ) + (d : ℂ) * (w : ℂ) with hv
  set s : ℝ := √(1 + Complex.normSq v) with hs
  have hval : cuspEquation (trefoilTube (SolidTorus.boundaryMap (1, w))) =
      (25 / 9 * v ^ 2 * s - 125 / 64) / (s : ℂ) ^ 3 := by
    have hs0 : (s : ℂ) ≠ 0 := by
      simp only [ne_eq, Complex.ofReal_eq_zero, hs]
      exact Real.sqrt_ne_zero'.2 (by linarith [Complex.normSq_nonneg v])
    simp only [cuspEquation, trefoilTube, trefoilTubeMap, Function.comp_apply, circleTripleTwist,
      Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, SolidTorus.boundaryMap, twoStrandTubeMap,
      univBall_apply, firstCoord_standardTubeMap, secondCoord_standardTubeMap, Circle.coe_one,
      one_pow, inv_one, one_mul, mul_one, Circle.norm_coe]
    norm_num only
    rw [show ((3 / 4 : ℝ) : ℂ) + ((1 / 8 * (√2)⁻¹ : ℝ) : ℂ) * (w : ℂ) = v from rfl, ← hs]
    field_simp
    ring
  have hc : (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 = 1 := by
    have := Circle.normSq_coe w
    rw [Complex.normSq_apply] at this
    linear_combination this
  have hs2 : s ^ 2 = 25 / 16 + d * (3 / 2 * (w : ℂ).re + d) := by
    rw [hs, Real.sq_sqrt (by linarith [Complex.normSq_nonneg v]), hv, Complex.normSq_apply]
    simp
    linear_combination d ^ 2 * hc
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 (by linarith [Complex.normSq_nonneg v])
  have hre : -1 ≤ (w : ℂ).re ∧ (w : ℂ).re ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have hk : |s - 5 / 4| ≤ d * (3 / 4) := by
    have hm : (s - 5 / 4) * (s + 5 / 4) = d * (3 / 2 * (w : ℂ).re + d) := by
      linear_combination hs2
    rw [abs_le]
    constructor <;> nlinarith
  rw [hval, div_mul_eq_mul_div, ← Complex.ofReal_pow, Complex.div_ofReal_re]
  refine div_pos ?_ (by positivity)
  have key : ((25 / 9 * v ^ 2 * s - 125 / 64) * (starRingEnd ℂ) (w : ℂ)).re =
      25 / 9 * s * d * (3 / 2 + d * (w : ℂ).re) + 25 / 16 * (s - 5 / 4) * (w : ℂ).re := by
    rw [hv]
    simp [Complex.mul_re, Complex.mul_im, pow_two, Complex.div_ofNat_re, Complex.div_ofNat_im]
    linear_combination (25 / 9 * s * (3 / 2 * d + d ^ 2 * (w : ℂ).re)) * hc
  rw [key]
  rw [abs_le] at hk
  have h1 : 1 / 4 * d + 25 / 16 * (d * (3 / 4)) ≤ 25 / 9 * s * d * (3 / 2 + d * (w : ℂ).re) := by
    have : 11 / 8 ≤ 3 / 2 + d * (w : ℂ).re := by nlinarith
    have : d * (11 / 8) ≤ s * d * (3 / 2 + d * (w : ℂ).re) :=
      mul_le_mul (le_mul_of_one_le_left hd0.le hs1) this (by norm_num) (by positivity)
    nlinarith
  nlinarith [mul_nonneg hd0.le (sub_nonneg.2 hre.2)]

theorem cuspAngle_base : cuspAngle tubeBase = 1 := by
  have h := re_cuspEquation_meridian_pos 1
  set g := cuspEquation (trefoilTube (SolidTorus.boundaryMap (1, 1))) with hg
  have him : g.im = 0 := by
    rw [hg]
    simp only [cuspEquation, trefoilTube, trefoilTubeMap, Function.comp_apply, circleTripleTwist,
      Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, SolidTorus.boundaryMap, twoStrandTubeMap,
      univBall_apply, firstCoord_standardTubeMap, secondCoord_standardTubeMap, Circle.coe_one,
      one_pow, inv_one, mul_one, norm_one]
    norm_num [Complex.mul_im, Complex.mul_re, pow_succ, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.div_ofReal_re, Complex.div_ofReal_im]
  simp at h
  refine Circle.ext ?_
  show g / (‖g‖ : ℂ) = 1
  have hgre : g = (g.re : ℂ) := Complex.ext rfl him
  rw [hgre, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h, div_self]
  exact_mod_cast h.ne'

/-- The degree of `cuspEquation` along loops. -/
def cuspDegree : FundamentalGroup ↥(tubeCore trefoilTube)ᶜ tubeBase →* Multiplicative ℤ :=
  Circle.degreeEquiv.toMonoidHom.comp (FundamentalGroup.mapOfEq cuspAngle cuspAngle_base)

theorem torusInCompl_comp_apply_one (a b : ℤ) :
    (isTube_trefoilTube.torusInCompl.comp
      ((ContinuousMap.mk (((1, 1) : Torus) * ·) (continuous_const_mul _)).comp
        (torusCurve a b))) 1 = tubeBase := by
  simp [torusCurve]

/-- The class of the loop of `a` meridians and `b` longitudes. -/
def torusClass (a b : ℤ) : FundamentalGroup ↥(tubeCore trefoilTube)ᶜ tubeBase :=
  FundamentalGroup.mapOfEq _ (torusInCompl_comp_apply_one a b)
    (FundamentalGroup.fromPath ⟦circlePath⟧)

theorem torusClass_mul (a b a' b' : ℤ) :
    torusClass a b * torusClass a' b' = torusClass (a + a') (b + b') :=
  torusLoop_mul isTube_trefoilTube.torusInCompl (1, 1) a b a' b' torusInCompl_comp_apply_one

theorem torusClass_pow (n : ℕ) : torusClass 1 0 ^ (n + 1) = torusClass (n + 1) 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, torusClass_mul, add_zero]; push_cast; rfl

theorem mapOfEq_eq_curveClass {X : Type*} [TopologicalSpace X] {γ γ' : C(Circle, X)} (e : γ = γ')
    (h : γ 1 = γ' 1) :
    FundamentalGroup.mapOfEq γ h (FundamentalGroup.fromPath ⟦circlePath⟧) = curveClass γ' := by
  subst e
  exact (FundamentalGroup.mapOfEq_apply _ _ _).trans (Path.Homotopic.Quotient.cast_rfl_rfl _)

theorem torusClass_path (a b : ℤ) :
    ∃ p : Path tubeBase tubeBase, torusClass a b = FundamentalGroup.fromPath (.mk p) ∧
      ∀ t, p t = isTube_trefoilTube.torusInCompl (torusCurve a b (Circle.exp (2 * π * t))) := by
  refine ⟨(circlePath.map (ContinuousMap.continuous _)).cast
    (torusInCompl_comp_apply_one a b).symm (torusInCompl_comp_apply_one a b).symm,
    mapOfEq_fromPath _ (torusInCompl_comp_apply_one a b) circlePath, fun t => ?_⟩
  simp [circlePath, show ((1, 1) : Torus) = 1 from rfl]

theorem cuspDegree_of_lift {p : Path tubeBase tubeBase} {k : ℤ} (L : C(I, ℝ))
    (hL : ∀ s, Circle.exp (L s) = cuspAngle (p s)) (hd : L 1 - L 0 = 2 * π * k) :
    cuspDegree (FundamentalGroup.fromPath (.mk p)) = Multiplicative.ofAdd k := by
  simp only [cuspDegree, MonoidHom.comp_apply, mapOfEq_fromPath]
  exact Circle.degreeEquiv_of_lift L (fun s => hL s) hd

theorem cuspDegree_torusClass_meridian :
    cuspDegree (torusClass 1 0) = Multiplicative.ofAdd 1 := by
  obtain ⟨p, hp, hpt⟩ := torusClass_path 1 0
  rw [hp]
  let w : I → Circle := fun t => Circle.exp (2 * π * t)
  let G : I → ℂ := fun t =>
    cuspEquation (trefoilTube (SolidTorus.boundaryMap (1, w t))) * (starRingEnd ℂ) (w t : ℂ)
  have hG : ∀ t, 0 < (G t).re := fun t => re_cuspEquation_meridian_pos (w t)
  have hGc : Continuous G := by
    refine ((continuous_cuspEquation.comp (isTube_trefoilTube.isEmbedding.continuous.comp
      (SolidTorus.continuous_boundaryMap.comp (continuous_const.prodMk ?_)))).mul
      (Complex.continuous_conj.comp (continuous_subtype_val.comp ?_))) <;>
      exact Circle.exp.continuous.comp (by fun_prop)
  have harg : Continuous fun t => Complex.arg (G t) :=
    continuous_iff_continuousAt.2 fun t =>
      (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl (hG t)))).comp hGc.continuousAt
  refine cuspDegree_of_lift ⟨fun t => 2 * π * t + Complex.arg (G t), by fun_prop⟩ (fun t => ?_) ?_
  · have hpoint : (p t).1 = trefoilTube (SolidTorus.boundaryMap (1, w t)) := by
      rw [hpt]
      simp [torusCurve, IsTube.torusInCompl, knotExteriorToCompl, IsTubeFamily.boundaryTorus, w]
    refine Circle.ext ?_
    show (Circle.exp (2 * π * (t : ℝ) + Complex.arg (G t)) : ℂ) =
      cuspEquation (p t).1 / (‖cuspEquation (p t).1‖ : ℂ)
    rw [hpoint]
    set g := cuspEquation (trefoilTube (SolidTorus.boundaryMap (1, w t))) with hgdef
    have hG0 : G t ≠ 0 := fun h => (hG t).ne' (by rw [h, Complex.zero_re])
    have hnG : ‖G t‖ = ‖g‖ := by
      simp only [G, ← hgdef, norm_mul, Complex.norm_conj, Circle.norm_coe, mul_one]
    have key : (Circle.exp (Complex.arg (G t)) : ℂ) = G t / (‖G t‖ : ℂ) := by
      rw [Circle.coe_exp, eq_div_iff (by simpa using hG0), mul_comm]
      exact Complex.norm_mul_exp_arg_mul_I _
    rw [Circle.exp_add, Circle.coe_mul, key, hnG]
    show (w t : ℂ) * (g * (starRingEnd ℂ) (w t : ℂ) / (‖g‖ : ℂ)) = _
    rw [← mul_div_assoc, mul_left_comm, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one,
      mul_one]
  · have h01 : G 1 = G 0 := by simp [G, w]
    simp [h01]

theorem val_torusInCompl_orbit (u : Circle) :
    (isTube_trefoilTube.torusInCompl (torusCurve 6 1 u)).1 =
      weightedRotation 3 2 u tubeBase.1 := by
  show trefoilTube (SolidTorus.boundaryMap (u ^ (1 : ℤ), u ^ (6 : ℤ))) = _
  rw [zpow_one, zpow_ofNat]
  exact trefoilTube_orbit u

theorem cuspDegree_orbit : cuspDegree (torusClass 6 1) = Multiplicative.ofAdd 6 := by
  obtain ⟨p, hp, hpt⟩ := torusClass_path 6 1
  rw [hp]
  refine cuspDegree_of_lift ⟨fun t => 6 * (2 * π * t), by fun_prop⟩ (fun t => ?_) (by simp; ring)
  have hpoint : (p t).1 = weightedRotation 3 2 (Circle.exp (2 * π * t)) tubeBase.1 := by
    rw [hpt, ← val_torusInCompl_orbit]
  refine Circle.ext ?_
  show (Circle.exp (6 * (2 * π * (t : ℝ))) : ℂ) =
    cuspEquation (p t).1 / (‖cuspEquation (p t).1‖ : ℂ)
  rw [hpoint, cuspEquation_weightedRotation, norm_mul, Circle.norm_coe, one_mul, mul_div_assoc]
  have hb : cuspEquation tubeBase.1 / (‖cuspEquation tubeBase.1‖ : ℂ) = 1 :=
    congrArg Subtype.val cuspAngle_base
  rw [hb, mul_one, ← Circle.exp_nsmul, nsmul_eq_mul]
  norm_num

/-- The longitude is six meridians back from the orbit. -/
theorem torusClass_zero_one : torusClass 0 1 = torusClass 6 1 * (torusClass 1 0 ^ 6)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq, torusClass_pow 5, torusClass_mul]
  norm_num

/-- The orbit class is central. -/
theorem torusClass_orbit_comm (g : FundamentalGroup ↥(tubeCore trefoilTube)ᶜ tubeBase) :
    torusClass 6 1 * g = g * torusClass 6 1 := by
  let Φ : C(Circle × ↥(tubeCore trefoilTube)ᶜ, ↥(tubeCore trefoilTube)ᶜ) :=
    ⟨fun a => ⟨_, weightedRotation_mem_compl a.1 a.2.2⟩,
      (continuous_weightedRotation.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  have hΦ : ∀ y, Φ (1, y) = y := fun y =>
    Subtype.ext (ext_coord (by simp [Φ, weightedRotation]) (by simp [Φ, weightedRotation]))
  induction g using Path.Homotopic.Quotient.ind with
  | mk q =>
  obtain ⟨p, hp, hpt⟩ := torusClass_path 6 1
  have e1 : FundamentalGroup.mapOfEq Φ (hΦ tubeBase) (FundamentalGroup.fromPath
      (.mk ((Circle.powerLoop 1).prod (Path.refl tubeBase)))) =
      FundamentalGroup.fromPath (.mk p) := by
    rw [mapOfEq_fromPath]
    refine congrArg _ (congrArg _ (Path.ext (funext fun t => Subtype.ext ?_)))
    rw [hpt, val_torusInCompl_orbit]
    simp [Φ, Circle.powerLoop]
  have e2 : FundamentalGroup.mapOfEq Φ (hΦ tubeBase) (FundamentalGroup.fromPath
      (.mk ((Path.refl (1 : Circle)).prod q))) = FundamentalGroup.fromPath (.mk q) := by
    rw [mapOfEq_fromPath]
    exact congrArg _ (congrArg _ (Path.ext (funext fun t => hΦ (q t))))
  have key := (commute_prod_inl_inr (Circle.powerLoop 1) q).map
    (FundamentalGroup.mapOfEq Φ (hΦ tubeBase))
  rw [e1, e2] at key
  rw [hp]
  exact key.eq

/-- In the coordinates `(t, x + i y)` the two-strand shear after the twist. -/
def trefoilCoordinates (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let e : ℝ := 1 / 8 * (√(1 + v 1 ^ 2 + v 2 ^ 2))⁻¹
  !₂[2 * v 0,
    3 / 4 * Real.cos (3 * v 0) + e * (Real.cos (3 * v 0) * v 1 + Real.sin (3 * v 0) * v 2),
    3 / 4 * Real.sin (3 * v 0) + e * (Real.cos (3 * v 0) * v 2 - Real.sin (3 * v 0) * v 1)]

theorem trefoilTubeMap_chart (v : EuclideanSpace ℝ (Fin 3)) :
    ofSphereThree (trefoilTubeMap (Circle.exp (v 0), ⟨v 1, v 2⟩)) =
      standardTubeChart (trefoilCoordinates v) := by
  have h3 : Circle.exp (v 0) ^ 3 = Circle.exp (3 * v 0) := by
    rw [← Circle.exp_nsmul, nsmul_eq_mul]; norm_num
  have h2 : Circle.exp (v 0) ^ 2 = Circle.exp (2 * v 0) := by
    rw [← Circle.exp_nsmul, nsmul_eq_mul]; norm_num
  have hn : ‖(((Circle.exp (3 * v 0))⁻¹ : Circle) : ℂ) * (⟨v 1, v 2⟩ : ℂ)‖ ^ 2 =
      v 1 ^ 2 + v 2 ^ 2 := by
    rw [norm_mul, Circle.norm_coe, one_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
    ring
  simp only [trefoilTubeMap, Function.comp_apply, circleTripleTwist, Homeomorph.homeomorph_mk_coe,
    Equiv.coe_fn_mk, twoStrandTubeMap, univBall_apply, standardTubeChart, h3]
  rw [← Circle.coe_pow, h3, h2, hn, ← add_assoc]
  have hexp : ∀ a, (Circle.exp a : ℂ) = ⟨Real.cos a, Real.sin a⟩ := fun a =>
    Complex.ext (by simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re])
      (by simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_im])
  rw [← Circle.exp_neg, hexp, hexp]
  congr 3
  apply Complex.ext <;>
    simp [trefoilCoordinates, Complex.mul_re, Complex.mul_im] <;>
    ring_nf <;> simp

theorem continuous_trefoilCoordinates : Continuous trefoilCoordinates := by
  have he : Continuous fun v : EuclideanSpace ℝ (Fin 3) =>
      1 / 8 * (√(1 + v 1 ^ 2 + v 2 ^ 2))⁻¹ :=
    continuous_const.mul (Continuous.inv₀ (by fun_prop) fun v =>
      Real.sqrt_ne_zero'.2 (by positivity))
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp only <;> fun_prop

theorem locally_injective_trefoilChart (p : EuclideanSpace ℝ (Fin 3)) :
    ∃ r > 0, Set.InjOn (standardTubeChart ∘ trefoilCoordinates) (Metric.ball p r) := by
  refine ⟨π, pi_pos, fun u hu v hv h => ?_⟩
  have hne : ∀ w, trefoilTubeMap w ≠ northPole := fun w => standardTubeMap_ne_northPole _
  have h' : trefoilTubeMap (Circle.exp (u 0), ⟨u 1, u 2⟩) =
      trefoilTubeMap (Circle.exp (v 0), ⟨v 1, v 2⟩) := by
    rw [← toSphereThree_ofSphereThree (hne (Circle.exp (u 0), ⟨u 1, u 2⟩)),
      ← toSphereThree_ofSphereThree (hne (Circle.exp (v 0), ⟨v 1, v 2⟩))]
    exact congrArg toSphereThree (((trefoilTubeMap_chart u).trans h).trans
      (trefoilTubeMap_chart v).symm)
  have h'' := isOpenEmbedding_trefoilTubeMap.injective h'
  simp only [Prod.mk.injEq, Complex.ext_iff] at h''
  obtain ⟨he, h1, h2⟩ := h''
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
  have hb : ∀ x ∈ Metric.ball p π, |x 0 - p 0| < π := fun x hx => by
    refine lt_of_le_of_lt ?_ (mem_ball_iff_norm.1 hx)
    simpa using PiLp.norm_apply_le (x - p) 0
  have hu' := abs_lt.1 (hb u hu)
  have hv' := abs_lt.1 (hb v hv)
  have hm1 : (m : ℝ) < 1 := by nlinarith [pi_pos]
  have hm2 : -1 < (m : ℝ) := by nlinarith [pi_pos]
  obtain rfl : m = 0 := by
    have : m < 1 := by exact_mod_cast hm1
    have : -1 < m := by exact_mod_cast hm2
    omega
  ext i
  fin_cases i
  · simpa using hm
  · exact h1
  · exact h2

/-- The derivative of `trefoilCoordinates` at the origin, as a matrix. -/
def coordinatesDerivative : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2, 0, 0; 0, 1 / 8, 0; 9 / 4, 0, 1 / 8]

theorem hasFDerivAt_trefoilCoordinates :
    HasFDerivAt trefoilCoordinates
      (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin coordinatesDerivative)) 0 := by
  let p : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  have hp : ∀ i, HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) => v i) (p i) 0 :=
    fun i => (p i).hasFDerivAt
  have hR : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) => 1 + v 1 ^ 2 + v 2 ^ 2)
      (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) 0 := by
    refine ((((hp 1).pow 2).const_add 1).add ((hp 2).pow 2)).congr_fderiv ?_
    ext v
    simp
  have he := ((hasDerivAt_inv (by simp)).comp_hasFDerivAt (0 : EuclideanSpace ℝ (Fin 3))
    (hR.sqrt (by simp))).const_mul (1 / 8 : ℝ)
  have h3 := (hp 0).const_mul (3 : ℝ)
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  intro i
  rw [hasFDerivWithinAt_univ]
  fin_cases i <;> simp only [trefoilCoordinates]
  · refine ((hp 0).const_mul (2 : ℝ)).congr_fderiv ?_
    ext v
    simp [p, coordinatesDerivative, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · refine ((h3.cos.const_mul (3 / 4 : ℝ)).add
      (he.mul ((h3.cos.mul (hp 1)).add (h3.sin.mul (hp 2))))).congr_fderiv ?_
    ext v
    simp [p, coordinatesDerivative, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · refine ((h3.sin.const_mul (3 / 4 : ℝ)).add
      (he.mul ((h3.cos.mul (hp 2)).sub (h3.sin.mul (hp 1))))).congr_fderiv ?_
    ext v
    simp [p, coordinatesDerivative, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring

theorem det_toEuclideanLin_coordinatesDerivative :
    LinearMap.det (Matrix.toEuclideanLin coordinatesDerivative) = 1 / 32 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, coordinatesDerivative, Matrix.toLpLin_apply]
  norm_num

/-- The tube about the trefoil preserves orientation at every point of its chart. -/
theorem isOrientationPreservingAt_trefoilTubeMap (v : EuclideanSpace ℝ (Fin 3)) :
    IsOrientationPreservingAt
      (fun u => ofSphereThree (trefoilTubeMap (Circle.exp (u 0), ⟨u 1, u 2⟩))) v := by
  rw [funext trefoilTubeMap_chart]
  let L := LinearMap.equivOfDetNeZero (Matrix.toEuclideanLin coordinatesDerivative) (by
    rw [det_toEuclideanLin_coordinatesDerivative]; norm_num)
  have hc := continuous_standardTubeChart.comp continuous_trefoilCoordinates
  refine isOrientationPreservingAt_iff.2 ((hasLocalClass_iff_of_locally_injective
    hc locally_injective_trefoilChart v 0).2 ?_)
  refine isOrientationPreservingAt_iff.1 (IsOrientationPreservingAt.comp
    (isOrientationPreservingAt_standardTubeChart _) ?_ continuous_trefoilCoordinates.continuousAt
    (Filter.Eventually.of_forall fun _ => continuous_standardTubeChart.continuousAt) ?_)
  · rw [isOrientationPreservingAt_iff_det_pos (L := L.toContinuousLinearEquiv)
      hasFDerivAt_trefoilCoordinates
      (Filter.Eventually.of_forall fun _ => continuous_trefoilCoordinates.continuousAt)]
    show 0 < LinearMap.det (Matrix.toEuclideanLin coordinatesDerivative)
    rw [det_toEuclideanLin_coordinatesDerivative]
    norm_num
  · obtain ⟨r, hr, hi⟩ := locally_injective_standardTubeChart (trefoilCoordinates 0)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hr),
      self_mem_nhdsWithin] with y hy hne h
    exact hne (hi hy (Metric.mem_ball_self hr) h)

end Canon.KnotExample

end
