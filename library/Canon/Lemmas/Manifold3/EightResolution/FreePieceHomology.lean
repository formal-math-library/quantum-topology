/-
The first homology of the central free piece of the resolution.
-/
import Canon.Lemmas.Manifold3.EightResolution.Punctured
import Canon.Lemmas.SingularHomology.CircleDegree
import Canon.Lemmas.SingularHomology.FirstHomologyUnion
import Canon.Lemmas.SingularHomology.HurewiczCircle
import Canon.Lemmas.Topology.InvarianceOfDomainPlane

/-!
# The first homology of the central free piece

The central free piece is the set of the pairs `(s, t)` with `s ≠ 0` and `t ≠ 0, 1`.  Its first
homology is detected by three winding numbers: those of `s`, of `t` and of `t - 1` about zero.

## Main definitions and results

* `Manifold3.EightResolution.winding`: the three winding numbers, as a linear map.
* `Manifold3.EightResolution.injective_winding`: they detect the first homology.
* `Manifold3.EightResolution.winding_map_generator`: their values on a loop whose three
  coordinates are close to multiples of powers.
-/

open Set Topology
open SingularHomology (integralH1)

noncomputable section

namespace Manifold3

namespace EightResolution

/-- The identification of the first homology of the circle with the integers. -/
def circleH1Equiv : integralH1 Circle ≃ₗ[ℤ] ℤ :=
  Hurewicz.circleHomologyOneEquiv (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv

/-- The class of the circle. -/
def circleGenerator : integralH1 Circle := circleH1Equiv.symm 1

/-- A power map has winding number its exponent. -/
theorem circleH1Equiv_zpow_generator (n : ℤ) :
    circleH1Equiv (integralH1.map (Circle.zpowMap n) circleGenerator) = n := by
  refine (Hurewicz.circleHomologyOneEquiv_map_zpowMap
    (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv n circleGenerator).trans ?_
  change n * circleH1Equiv (circleH1Equiv.symm 1) = n
  rw [LinearEquiv.apply_symm_apply, mul_one]

/-- The first axis of the torus. -/
def torusAxisFst : C(Circle, Circle × Circle) :=
  (ContinuousMap.id Circle).prodMk (ContinuousMap.const Circle 1)

/-- The second axis of the torus. -/
def torusAxisSnd : C(Circle, Circle × Circle) :=
  (ContinuousMap.const Circle 1).prodMk (ContinuousMap.id Circle)

/-- The first projection of the first axis. -/
theorem map_fst_torusAxisFst (y : integralH1 Circle) :
    integralH1.map ContinuousMap.fst (integralH1.map torusAxisFst y) = y := by
  rw [← integralH1.map_comp_apply, show ContinuousMap.fst.comp torusAxisFst =
    ContinuousMap.id Circle from rfl, integralH1.map_id, LinearMap.id_apply]

/-- The second projection of the first axis. -/
theorem map_snd_torusAxisFst (y : integralH1 Circle) :
    integralH1.map ContinuousMap.snd (integralH1.map torusAxisFst y) = 0 := by
  rw [← integralH1.map_comp_apply, show ContinuousMap.snd.comp torusAxisFst =
    ContinuousMap.const Circle 1 from rfl, integralH1.map_const, LinearMap.zero_apply]

/-- The first projection of the second axis. -/
theorem map_fst_torusAxisSnd (y : integralH1 Circle) :
    integralH1.map ContinuousMap.fst (integralH1.map torusAxisSnd y) = 0 := by
  rw [← integralH1.map_comp_apply, show ContinuousMap.fst.comp torusAxisSnd =
    ContinuousMap.const Circle 1 from rfl, integralH1.map_const, LinearMap.zero_apply]

/-- The second projection of the second axis. -/
theorem map_snd_torusAxisSnd (y : integralH1 Circle) :
    integralH1.map ContinuousMap.snd (integralH1.map torusAxisSnd y) = y := by
  rw [← integralH1.map_comp_apply, show ContinuousMap.snd.comp torusAxisSnd =
    ContinuousMap.id Circle from rfl, integralH1.map_id, LinearMap.id_apply]

/-- The first homology of the torus is detected by the two projections. -/
theorem injective_map_fst_prod_map_snd :
    Function.Injective ((integralH1.map (ContinuousMap.fst : C(Circle × Circle, Circle))).prod
      (integralH1.map (ContinuousMap.snd : C(Circle × Circle, Circle)))) := by
  set P := (integralH1.map (ContinuousMap.fst : C(Circle × Circle, Circle))).prod
      (integralH1.map (ContinuousMap.snd : C(Circle × Circle, Circle))) with hP
  have hsurj : Function.Surjective P := fun x =>
    ⟨integralH1.map torusAxisFst x.1 + integralH1.map torusAxisSnd x.2, by
      simp [hP, map_fst_torusAxisFst, map_fst_torusAxisSnd, map_snd_torusAxisFst,
        map_snd_torusAxisSnd]⟩
  let e : integralH1 (Circle × Circle) ≃+ ℤ × ℤ :=
    (Hurewicz.homologyOneTorusLinearEquiv (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
      ULift.moduleEquiv).toAddEquiv
  let E : integralH1 Circle × integralH1 Circle ≃+ ℤ × ℤ :=
    circleH1Equiv.toAddEquiv.prodCongr circleH1Equiv.toAddEquiv
  let Q : ℤ × ℤ →+ ℤ × ℤ :=
    E.toAddMonoidHom.comp (P.toAddMonoidHom.comp e.symm.toAddMonoidHom)
  have hQs : Function.Surjective Q := E.surjective.comp (hsurj.comp e.symm.surjective)
  have hQ : Function.Injective Q :=
    OrzechProperty.injective_of_surjective_endomorphism (R := ℤ) Q.toIntLinearMap hQs
  intro x y h
  apply e.injective
  apply hQ
  change E (P (e.symm (e x))) = E (P (e.symm (e y)))
  rw [e.symm_apply_apply, e.symm_apply_apply, h]

/-- The central free piece, as a space. -/
abbrev FreePiece : Type := ↥centralFree

/-- The central free set is open. -/
theorem isOpen_centralFree : IsOpen centralFree :=
  ((isOpen_ne_fun continuous_fst continuous_const).inter
    ((isOpen_ne_fun continuous_snd continuous_const).inter
      (isOpen_ne_fun continuous_snd continuous_const)))

/-- The three functions whose winding numbers detect the homology: `s`, `t` and `t - 1`. -/
def freeCoordinate : Fin 3 → C(FreePiece, ℂ) :=
  ![⟨fun p => p.1.1, by fun_prop⟩, ⟨fun p => p.1.2, by fun_prop⟩,
    ⟨fun p => p.1.2 - 1, by fun_prop⟩]

/-- The three functions do not vanish. -/
theorem freeCoordinate_ne_zero (k : Fin 3) (p : FreePiece) : freeCoordinate k p ≠ 0 := by
  obtain ⟨⟨s, t⟩, h1, h2, h3⟩ := p
  fin_cases k
  · exact h1
  · exact h2
  · exact sub_ne_zero.2 h3

/-- The three winding numbers of a class of the central free piece. -/
def winding : integralH1 FreePiece →ₗ[ℤ] Fin 3 → ℤ :=
  LinearMap.pi fun k => circleH1Equiv.toLinearMap.comp
    (integralH1.map (Circle.unitDirection (freeCoordinate k) (freeCoordinate_ne_zero k)))

/-- A nowhere vanishing function on the circle close to `c z ^ n` has the direction of the power
map, up to homotopy. -/
theorem unitDirection_homotopic_zpowMap (g : C(Circle, ℂ)) (hg : ∀ z, g z ≠ 0) {c : ℂ}
    (hc : c ≠ 0) (n : ℤ) (h : ∀ z : Circle, ‖g z - c * (z : ℂ) ^ n‖ < ‖c‖) :
    (Circle.unitDirection g hg).Homotopic (Circle.zpowMap n) := by
  have hm : Continuous fun z : Circle => c * (z : ℂ) ^ n :=
    continuous_const.mul ((continuous_subtype_val.comp (Circle.zpowMap n).continuous).congr
      fun z => Circle.coe_zpow z n)
  let m : C(Circle, ℂ) := ⟨fun z => c * (z : ℂ) ^ n, hm⟩
  have hm0 : ∀ z, m z ≠ 0 := fun z => mul_ne_zero hc (zpow_ne_zero _ (Circle.coe_ne_zero z))
  let H : C(unitInterval × Circle, ℂ) :=
    ⟨fun p => m p.2 + ((1 - (p.1 : ℝ) : ℝ) : ℂ) * (g p.2 - m p.2), by fun_prop⟩
  have hH : ∀ p, H p ≠ 0 := fun p h0 => by
    have h1 : ‖m p.2‖ = (1 - (p.1 : ℝ)) * ‖g p.2 - m p.2‖ := by
      refine (congrArg norm (eq_neg_of_add_eq_zero_left h0)).trans ?_
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 p.1.2.2)]
    have h2 : ‖m p.2‖ = ‖c‖ := by
      simp only [m, ContinuousMap.coe_mk, norm_mul, norm_zpow, Circle.norm_coe, one_zpow, mul_one]
    have h3 : (1 - (p.1 : ℝ)) * ‖g p.2 - m p.2‖ ≤ ‖g p.2 - m p.2‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ p.1.2.1)
    exact absurd (h p.2) (not_lt.2 (h2 ▸ h1 ▸ h3))
  refine (Circle.unitDirection_homotopic H hH g m hg hm0 (fun z => ?_) fun z => ?_).trans ?_
  · simp [H]
  · simp [H]
  -- a constant factor of modulus one is homotopic to one
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective ⟨c / ‖c‖, by simp [Submonoid.unitSphere, hc]⟩
  refine ⟨{
    toFun := fun p => Circle.exp ((1 - (p.1 : ℝ)) * θ) * Circle.zpowMap n p.2
    continuous_toFun := by fun_prop
    map_zero_left := fun z => ?_
    map_one_left := fun z => by simp }⟩
  have h0 : Circle.exp ((1 - ((0 : unitInterval) : ℝ)) * θ) = Circle.exp θ := by simp
  rw [h0, hθ]
  refine Subtype.ext ?_
  rw [Circle.coe_unitDirection]
  simp only [m, ContinuousMap.coe_mk, norm_mul, norm_zpow, Circle.norm_coe, one_zpow, mul_one,
    Circle.zpowMap, div_eq_mul_inv]
  change c * (‖c‖ : ℂ)⁻¹ * ((z ^ n : Circle) : ℂ) = _
  rw [Circle.coe_zpow]
  ring

/-- **Winding numbers of a loop.**  The `k`-th winding number of a loop is `n` if along it the
`k`-th function is close to `c z ^ n`. -/
theorem winding_map_generator (γ : C(Circle, FreePiece)) (k : Fin 3) {c : ℂ} (hc : c ≠ 0) (n : ℤ)
    (h : ∀ z : Circle, ‖freeCoordinate k (γ z) - c * (z : ℂ) ^ n‖ < ‖c‖) :
    winding (integralH1.map γ circleGenerator) k = n := by
  have hh : ((Circle.unitDirection (freeCoordinate k) (freeCoordinate_ne_zero k)).comp γ).Homotopic
      (Circle.zpowMap n) :=
    unitDirection_homotopic_zpowMap ((freeCoordinate k).comp γ)
      (fun z => freeCoordinate_ne_zero k (γ z)) hc n h
  simp only [winding, LinearMap.pi_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply]
  rw [← integralH1.map_comp_apply, integralH1.map_eq_of_homotopic hh, circleH1Equiv_zpow_generator]

/-- The left half of the central free piece: `s ≠ 0`, `t ≠ 0` and `re t < 2/3`. -/
def leftHalf : Set (ℂ × ℂ) := {p | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2.re < 2 / 3}

/-- The left half is open. -/
theorem isOpen_leftHalf : IsOpen leftHalf :=
  (isOpen_ne_fun continuous_fst continuous_const).inter
    ((isOpen_ne_fun continuous_snd continuous_const).inter
      (isOpen_lt (Complex.continuous_re.comp continuous_snd) continuous_const))

/-- A torus in the left half. -/
def halfTorus : C(Circle × Circle, ↥leftHalf) where
  toFun q := ⟨((q.1 : ℂ), (q.2 : ℂ) / 4), Circle.coe_ne_zero _, by simp, by
    have h : (q.2 : ℂ).re ≤ 1 := (Complex.re_le_norm _).trans_eq (Circle.norm_coe q.2)
    simp only [Complex.div_ofNat_re]
    linarith⟩
  continuous_toFun := by fun_prop

/-- The two angles of a point of the left half. -/
def halfAngles : C(↥leftHalf, Circle × Circle) :=
  (Circle.unitDirection ⟨fun p : ↥leftHalf => p.1.1, by fun_prop⟩ fun p => p.2.1).prodMk
    (Circle.unitDirection ⟨fun p : ↥leftHalf => p.1.2, by fun_prop⟩ fun p => p.2.2.1)

/-- The left half deforms onto the torus. -/
theorem halfTorus_comp_halfAngles :
    (halfTorus.comp halfAngles).Homotopic (ContinuousMap.id ↥leftHalf) := by
  -- the factors that bring the norms to `1` and `1 / 4`
  have hpos : ∀ (u : unitInterval) (r a : ℝ), 0 < r → 0 < a →
      0 < (1 - (u : ℝ)) * (a / r) + (u : ℝ) := by
    intro u r a hr ha
    rcases u.2.1.lt_or_eq with hu | hu
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 u.2.2) (by positivity)) hu
    · rw [← hu]
      simpa using div_pos ha hr
  refine ⟨{
    toFun := fun q => ⟨((((1 - (q.1 : ℝ)) * (1 / ‖q.2.1.1‖) + (q.1 : ℝ) : ℝ) : ℂ) * q.2.1.1,
      (((1 - (q.1 : ℝ)) * (1 / 4 / ‖q.2.1.2‖) + (q.1 : ℝ) : ℝ) : ℂ) * q.2.1.2), ?_, ?_, ?_⟩
    continuous_toFun := ?_
    map_zero_left := fun p => ?_
    map_one_left := fun p => ?_ }⟩
  · exact mul_ne_zero (Complex.ofReal_ne_zero.2
      (hpos q.1 _ 1 (norm_pos_iff.2 q.2.2.1) one_pos).ne') q.2.2.1
  · exact mul_ne_zero (Complex.ofReal_ne_zero.2
      (hpos q.1 _ (1 / 4) (norm_pos_iff.2 q.2.2.2.1) (by norm_num)).ne') q.2.2.2.1
  · have hr := norm_pos_iff.2 q.2.2.2.1
    have hre : q.2.1.2.re / ‖q.2.1.2‖ ≤ 1 := (div_le_one hr).2 (Complex.re_le_norm _)
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have e : ((1 - (q.1 : ℝ)) * (1 / 4 / ‖q.2.1.2‖) + (q.1 : ℝ)) * q.2.1.2.re =
        (1 - (q.1 : ℝ)) * ((q.2.1.2.re / ‖q.2.1.2‖) / 4) + (q.1 : ℝ) * q.2.1.2.re := by ring
    rw [e]
    calc _ ≤ (1 - (q.1 : ℝ)) * (1 / 4) + (q.1 : ℝ) * q.2.1.2.re := by
          have := q.1.2.2
          gcongr
      _ < 2 / 3 := by
          have h2 := q.2.2.2.2
          rcases q.1.2.1.lt_or_eq with hu | hu
          · nlinarith [q.1.2.2]
          · rw [← hu]
            norm_num
  · refine Continuous.subtype_mk ?_ _
    have h1 : Continuous fun q : unitInterval × ↥leftHalf => ‖q.2.1.1‖ := by fun_prop
    have h2 : Continuous fun q : unitInterval × ↥leftHalf => ‖q.2.1.2‖ := by fun_prop
    exact ((Complex.continuous_ofReal.comp (((continuous_const.sub (by fun_prop)).mul
      (continuous_const.div h1 fun q => norm_ne_zero_iff.2 q.2.2.1)).add (by fun_prop))).mul
      (by fun_prop)).prodMk ((Complex.continuous_ofReal.comp (((continuous_const.sub
        (by fun_prop)).mul (continuous_const.div h2 fun q => norm_ne_zero_iff.2 q.2.2.2.1)).add
        (by fun_prop))).mul (by fun_prop))
  · refine Subtype.ext (Prod.ext ?_ ?_) <;>
      simp [halfTorus, halfAngles, Circle.coe_unitDirection] <;> ring
  · exact Subtype.ext (Prod.ext (by simp) (by simp))

/-- The left half is path-connected. -/
instance : PathConnectedSpace ↥leftHalf := by
  obtain ⟨H⟩ := halfTorus_comp_halfAngles
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  refine ⟨⟨halfTorus (1, 1)⟩, fun p q => ?_⟩
  exact ((H.evalAt p).symm.cast rfl rfl |> fun γ => Joined.trans ⟨γ⟩
    (((PathConnectedSpace.joined (halfAngles p) (halfAngles q)).map halfTorus.continuous).trans
      ⟨H.evalAt q⟩))

/-- The two copies of the left half in the central free piece: itself, and its image under
`t ↦ 1 - t`. -/
def halfIncl : Fin 2 → C(↥leftHalf, FreePiece) :=
  ![⟨fun p => ⟨p.1, p.2.1, p.2.2.1, fun h => by
      have h' := p.2.2.2
      rw [h, Complex.one_re] at h'
      norm_num at h'⟩, by fun_prop⟩,
    ⟨fun p => ⟨(p.1.1, 1 - p.1.2), p.2.1, fun h => by
      have h' := p.2.2.2
      rw [← sub_eq_zero.1 h, Complex.one_re] at h'
      norm_num at h', fun h => p.2.2.1 (by simpa using h)⟩, by fun_prop⟩]

/-- The two copies are open. -/
theorem isOpenEmbedding_halfIncl (k : Fin 2) : IsOpenEmbedding (halfIncl k) := by
  refine IsOpenEmbedding.of_comp (halfIncl k) isOpen_centralFree.isOpenEmbedding_subtypeVal ?_
  fin_cases k
  · exact isOpen_leftHalf.isOpenEmbedding_subtypeVal
  · exact ((Homeomorph.refl ℂ).prodCongr (Homeomorph.subLeft (1 : ℂ))).isOpenEmbedding.comp
      isOpen_leftHalf.isOpenEmbedding_subtypeVal

/-- Membership in the first copy. -/
theorem mem_range_halfIncl_zero {p : FreePiece} : p ∈ range (halfIncl 0) ↔ p.1.2.re < 2 / 3 :=
  ⟨fun ⟨a, h⟩ => h ▸ a.2.2.2, fun h => ⟨⟨p.1, p.2.1, p.2.2.1, h⟩, Subtype.ext rfl⟩⟩

/-- Membership in the second copy. -/
theorem mem_range_halfIncl_one {p : FreePiece} : p ∈ range (halfIncl 1) ↔ 1 / 3 < p.1.2.re := by
  constructor
  · rintro ⟨a, rfl⟩
    have := a.2.2.2
    change 1 / 3 < (1 - a.1.2).re
    rw [Complex.sub_re, Complex.one_re]
    linarith
  · intro h
    refine ⟨⟨(p.1.1, 1 - p.1.2), p.2.1, sub_ne_zero.2 (Ne.symm p.2.2.2), ?_⟩,
      Subtype.ext (Prod.ext rfl (sub_sub_cancel 1 p.1.2))⟩
    rw [Complex.sub_re, Complex.one_re]
    linarith

/-- The three winding numbers of the circles in the two copies. -/
theorem winding_halfIncl_fst :
    winding (integralH1.map ((halfIncl 0).comp
        (halfTorus.comp torusAxisFst))
      circleGenerator) = ![1, 0, 0] := by
  funext k
  fin_cases k
  · exact winding_map_generator _ 0 (c := 1) one_ne_zero 1 fun z => by
      simp [freeCoordinate, halfIncl, halfTorus, torusAxisFst]
  · exact winding_map_generator _ 1 (c := 1 / 4) (by norm_num) 0 fun z => by
      simp [freeCoordinate, halfIncl, halfTorus, torusAxisFst]
  · exact winding_map_generator _ 2 (c := 1 / 4 - 1) (by norm_num) 0 fun z => by
      simp [freeCoordinate, halfIncl, halfTorus, torusAxisFst]
      norm_num

/-- The three winding numbers of the small circle about `t = 0`. -/
theorem winding_halfIncl_zero_snd :
    winding (integralH1.map ((halfIncl 0).comp
        (halfTorus.comp torusAxisSnd))
      circleGenerator) = ![0, 1, 0] := by
  funext k
  fin_cases k
  · exact winding_map_generator _ 0 (c := 1) one_ne_zero 0 fun z => by
      simp [freeCoordinate, halfIncl, halfTorus, torusAxisSnd]
  · exact winding_map_generator _ 1 (c := 1 / 4) (by norm_num) 1 fun z => by
      simp [freeCoordinate, halfIncl, halfTorus, torusAxisSnd, div_eq_inv_mul]
  · exact winding_map_generator _ 2 (c := -1) (by norm_num) 0 fun z => by
      simp [freeCoordinate, halfIncl, halfTorus, torusAxisSnd, Circle.norm_coe]
      norm_num

/-- The three winding numbers of the small circle about `t = 1`. -/
theorem winding_halfIncl_one_snd :
    winding (integralH1.map ((halfIncl 1).comp
        (halfTorus.comp torusAxisSnd))
      circleGenerator) = ![0, 0, 1] := by
  funext k
  fin_cases k
  · exact winding_map_generator _ 0 (c := 1) one_ne_zero 0 fun z => by
      simp [freeCoordinate, halfIncl, halfTorus, torusAxisSnd]
  · exact winding_map_generator _ 1 (c := 1) one_ne_zero 0 fun z => by
      simp [freeCoordinate, halfIncl, halfTorus, torusAxisSnd, Circle.norm_coe]
      norm_num
  · exact winding_map_generator _ 2 (c := -(1 / 4)) (by norm_num) 1 fun z => by
      simp [freeCoordinate, halfIncl, halfTorus, torusAxisSnd, div_eq_inv_mul]

/-- **The three winding numbers detect the first homology of the central free piece.** -/
theorem injective_winding : Function.Injective winding := by
  let i := torusAxisFst
  let j := torusAxisSnd
  let f := integralH1.map ((halfIncl 0).comp (halfTorus.comp i)) circleGenerator
  let c : Fin 2 → integralH1 FreePiece := fun k =>
    integralH1.map ((halfIncl k).comp (halfTorus.comp j)) circleGenerator
  -- every class of a copy is a combination of its two circles
  have hhalf : ∀ (k : Fin 2) (y : integralH1 ↥leftHalf), ∃ a b : ℤ, integralH1.map (halfIncl k) y =
      a • integralH1.map ((halfIncl k).comp (halfTorus.comp i)) circleGenerator + b • c k := by
    intro k y
    obtain ⟨t, rfl⟩ := integralH1.surjective_map_of_comp_homotopic_id halfTorus_comp_halfAngles y
    have hgenC : ∀ y : integralH1 Circle, y = circleH1Equiv y • circleGenerator := fun y => by
      apply circleH1Equiv.injective
      rw [map_zsmul, circleGenerator, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
    set a := circleH1Equiv (integralH1.map ContinuousMap.fst t) with ha
    set b := circleH1Equiv (integralH1.map ContinuousMap.snd t) with hb
    have ht : t = a • integralH1.map i circleGenerator + b • integralH1.map j circleGenerator := by
      apply injective_map_fst_prod_map_snd
      simp [map_fst_torusAxisFst, map_fst_torusAxisSnd, map_snd_torusAxisFst,
        map_snd_torusAxisSnd, i, j, ha, hb, ← hgenC]
      exact ⟨zsmul_zero _, zsmul_zero _⟩
    refine ⟨a, b, ?_⟩
    conv_lhs => rw [ht]
    simp only [c, map_add, map_zsmul, integralH1.map_comp_apply]
  -- the circle in `s` is the same in the two copies
  have hf : integralH1.map ((halfIncl 1).comp (halfTorus.comp i)) circleGenerator = f := by
    refine LinearMap.congr_fun (integralH1.map_eq_of_homotopic ⟨?_⟩) _
    exact {
      toFun := fun q => ⟨((q.2 : ℂ), (((3 : ℝ) / 4 - (q.1 : ℝ) / 2 : ℝ) : ℂ)),
        Circle.coe_ne_zero _, by
          rw [Complex.ofReal_ne_zero]
          linarith [q.1.2.2], by
          rw [Ne, Complex.ofReal_eq_one]
          linarith [q.1.2.1]⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun z => Subtype.ext (Prod.ext rfl (by simp [halfIncl, halfTorus, torusAxisFst, i]; norm_num))
      map_one_left := fun z =>
        Subtype.ext (Prod.ext rfl (by simp [halfIncl, halfTorus, torusAxisFst, i]; norm_num)) }
  have hgen : ∀ x, ∃ u v w : ℤ, x = u • f + v • c 0 + w • c 1 := by
    intro x
    have hW : IsPathConnected (range (halfIncl 0) ∩ range (halfIncl 1)) := by
      refine IsInducing.subtypeVal.isPathConnected_iff.2 ?_
      have hS : Subtype.val '' (range (halfIncl 0) ∩ range (halfIncl 1)) =
          ({0}ᶜ : Set ℂ) ×ˢ (Complex.re ⁻¹' Ioo (1 / 3) (2 / 3)) := by
        ext q
        simp only [mem_image, mem_inter_iff, mem_range_halfIncl_zero, mem_range_halfIncl_one,
          mem_prod, mem_compl_iff, mem_singleton_iff, mem_preimage, mem_Ioo]
        constructor
        · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
          exact ⟨p.2.1, h2, h1⟩
        · rintro ⟨h1, h2, h3⟩
          refine ⟨⟨q, h1, fun h => ?_, fun h => ?_⟩, ⟨h3, h2⟩, rfl⟩ <;>
            · have := congrArg Complex.re h
              simp only [Complex.zero_re, Complex.one_re] at this
              linarith
      rw [hS]
      exact (isPathConnected_compl_singleton_of_one_lt_rank
        (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) 0).prod
        (((convex_Ioo _ _).linear_preimage Complex.reLm).isPathConnected
          ⟨1 / 2, by norm_num [Complex.reLm]⟩)
    have hcov : range (halfIncl 0) ∪ range (halfIncl 1) = univ := by
      refine eq_univ_of_forall fun p => ?_
      rw [mem_union, mem_range_halfIncl_zero, mem_range_halfIncl_one]
      by_contra h
      push Not at h
      linarith [h.1, h.2]
    have hmem : x ∈ LinearMap.range (integralH1.map (halfIncl 0)) ⊔
        LinearMap.range (integralH1.map (halfIncl 1)) := by
      rw [integralH1.range_map_sup_range_map_eq_top (isOpenEmbedding_halfIncl 0)
        (isOpenEmbedding_halfIncl 1) hcov hW]
      trivial
    obtain ⟨_, ⟨y₀, rfl⟩, _, ⟨y₁, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hmem
    obtain ⟨a, b, h0⟩ := hhalf 0 y₀
    obtain ⟨a', b', h1⟩ := hhalf 1 y₁
    refine ⟨a + a', b, b', ?_⟩
    rw [h0, h1, hf]
    simp only [c]
    rw [add_zsmul]
    abel
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨u, v, w, rfl⟩ := hgen x
  rw [map_add, map_add, map_zsmul, map_zsmul, map_zsmul] at hx
  simp only [f, c, i, j, winding_halfIncl_fst, winding_halfIncl_zero_snd,
    winding_halfIncl_one_snd] at hx
  have h0 := congrFun hx 0
  have h1 := congrFun hx 1
  have h2 := congrFun hx 2
  simp at h0 h1 h2
  rw [h0, h1, h2, zero_smul, zero_smul, zero_smul, add_zero, add_zero]

end EightResolution

end Manifold3
