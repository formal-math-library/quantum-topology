import Canon.Other.Proofs.Lemmas.Manifold.Circle.ProdSphere
import Canon.Other.Proofs.Lemmas.Manifold.Descent
import Canon.Other.Proofs.Lemmas.Manifold.OpensVal
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.UnknotSurgery
import Canon.Other.Proofs.Manifold.Oriented

/-!
# Surgery on the unknot with framing zero

`S¹ × S²` is a smooth manifold as the quotient of `ℝ³ ∖ 0` by a dilation. The part over the sphere
less a point is the complement of the unit circle in `S³`, and the circle over that point is the
core of a new solid torus, so zero surgery on the unknot gives `S¹ × S²`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Metric Real Function Module Canon.SphereThree

namespace Canon.CircleSurgery

/-- Space less the origin. -/
def puncturedSpace : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨{0}ᶜ, isOpen_compl_singleton⟩

/-- The product of the circle and the two-sphere, as a smooth manifold in three variables. -/
def CircleTimesSphere : Type := Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

instance : TopologicalSpace CircleTimesSphere :=
  inferInstanceAs (TopologicalSpace (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))

instance : T2Space CircleTimesSphere :=
  inferInstanceAs (T2Space (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))

instance : CompactSpace CircleTimesSphere :=
  inferInstanceAs (CompactSpace (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))

/-- The quotient map, `x ↦ (exp (i log ‖x‖), x / ‖x‖)`. -/
def dilationProj (x : puncturedSpace) : CircleTimesSphere := CircleProdSphere.quotientMap x.1

lemma ne_zero_of_mem (x : puncturedSpace) : (x : EuclideanSpace ℝ (Fin 3)) ≠ 0 := x.2

lemma surjective_dilationProj : Surjective dilationProj := fun p => by
  obtain ⟨t, ht⟩ := Circle.exp_surjective p.1
  exact ⟨⟨CircleProdSphere.polar (t, p.2),
    smul_ne_zero (exp_pos t).ne' (ne_of_mem_sphere p.2.2 one_ne_zero)⟩,
    (CircleProdSphere.quotientMap_polar _).trans (Prod.ext ht rfl)⟩

lemma isLocalHomeomorph_dilationProj : IsLocalHomeomorph dilationProj := by
  let h : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ puncturedSpace :=
    ((expOrderIso.toHomeomorph.prodCongr (Homeomorph.refl _)).trans
      (Homeomorph.prodComm _ _)).trans (homeomorphUnitSphereProd _).symm
  have e : dilationProj = Prod.map Circle.exp id ∘ h.symm := funext fun x => by
    obtain ⟨p, rfl⟩ := h.surjective x
    rw [comp_apply, h.symm_apply_apply]
    exact CircleProdSphere.quotientMap_polar p
  have hp : IsLocalHomeomorph
      (Prod.map Circle.exp (id : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → _)) := fun x => by
    obtain ⟨f, hx, hf⟩ := isLocalHomeomorph_circleExp x.1
    exact ⟨f.prod (OpenPartialHomeomorph.refl _), ⟨hx, mem_univ _⟩,
      funext fun y => Prod.ext (congrFun hf y.1) rfl⟩
  rw [e]
  exact hp.comp h.symm.isLocalHomeomorph

/-- Multiplication by a positive number. -/
def dilate (c : ℝ) (hc : 0 < c) (x : puncturedSpace) : puncturedSpace :=
  ⟨c • (x : EuclideanSpace ℝ (Fin 3)), smul_ne_zero hc.ne' x.2⟩

lemma dilationProj_dilate (k : ℤ) (x : puncturedSpace) :
    dilationProj (dilate _ (exp_pos (k * (2 * π))) x) = dilationProj x := by
  have hx := norm_pos_iff.2 (ne_zero_of_mem x)
  have hp : CircleProdSphere.polar (log ‖(x : EuclideanSpace ℝ (Fin 3))‖,
      (CircleProdSphere.quotientMap x.1).2) = x.1 := by
    simp [CircleProdSphere.polar, CircleProdSphere.quotientMap, exp_log hx, ne_zero_of_mem x,
      smul_smul, hx.ne']
  have e : ((dilate _ (exp_pos (k * (2 * π))) x : puncturedSpace) : EuclideanSpace ℝ (Fin 3)) =
      CircleProdSphere.polar (k * (2 * π) + log ‖(x : EuclideanSpace ℝ (Fin 3))‖,
        (CircleProdSphere.quotientMap x.1).2) := by
    refine (congrArg (exp ((k : ℝ) * (2 * π)) • ·) hp.symm).trans ?_
    simp [CircleProdSphere.polar, smul_smul, exp_add]
  rw [dilationProj, e, CircleProdSphere.quotientMap_polar, dilationProj]
  refine Prod.ext ?_ rfl
  simp only [CircleProdSphere.quotientMap]
  exact Circle.exp_eq_exp.2 ⟨k, by ring⟩

lemma contMDiff_dilate (c : ℝ) (hc : 0 < c) : ContMDiff (𝓡 3) (𝓡 3) ∞ (dilate c hc) := fun x =>
  (puncturedSpace.isLocalDiffeomorph_val _).contMDiffAt_of_comp_o
    (Continuous.subtype_mk (by fun_prop) _).continuousAt
    (((contDiff_id.const_smul c).contMDiff.comp contMDiff_subtype_val) x)

lemma exists_dilate_eq {u v : puncturedSpace} (h : dilationProj u = dilationProj v) :
    ∃ k : ℤ, dilate _ (exp_pos (k * (2 * π))) u = v := by
  obtain ⟨k, -, hk⟩ := CircleProdSphere.exists_int_smul v.2 u.2 h.symm
  exact ⟨k, Subtype.ext hk.symm⟩

lemma hasSmoothLifts_dilationProj : HasSmoothLifts (𝓡 3) ∞ dilationProj := fun u v h => by
  obtain ⟨k, hk⟩ := exists_dilate_eq h
  exact ⟨_, contMDiff_dilate _ _ u, hk, .of_forall (dilationProj_dilate k)⟩

instance : ChartedSpace (EuclideanSpace ℝ (Fin 3)) CircleTimesSphere :=
  isLocalHomeomorph_dilationProj.chartedSpace surjective_dilationProj

instance : IsManifold (𝓡 3) ∞ CircleTimesSphere :=
  hasSmoothLifts_dilationProj.isManifold isLocalHomeomorph_dilationProj surjective_dilationProj

lemma isLocalDiffeomorph_dilationProj :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ dilationProj :=
  hasSmoothLifts_dilationProj.isLocalDiffeomorph isLocalHomeomorph_dilationProj
    surjective_dilationProj

/-- The standard orientation of space less the origin. -/
def puncturedOrientation : ManifoldOrientation (𝓡 3) puncturedSpace :=
  (standardOrientation 3).restrict puncturedSpace

/-- The orientation of the quotient that the quotient map carries down. -/
def dilationOrientation : ManifoldOrientation (𝓡 3) CircleTimesSphere :=
  ManifoldOrientation.ofMap
    (fun z => pushOrientation (LinearEquiv.ofBijective
      (differential (𝓡 3) (𝓡 3) dilationProj (surjInv surjective_dilationProj z)).toLinearMap
      (bijective_differential (isLocalDiffeomorph_dilationProj _) (by simp)))
      (puncturedOrientation.orient (surjInv surjective_dilationProj z)))
    fun z => ⟨puncturedOrientation, dilationProj, surjInv surjective_dilationProj z,
      surjInv_eq _ z, (isLocalDiffeomorph_dilationProj.contMDiff.of_le (by simp)) _,
      (isLocalHomeomorph_dilationProj.map_nhds_eq _).ge, .of_forall fun u => by
        obtain ⟨k, hk⟩ := exists_dilate_eq (surjInv_eq surjective_dilationProj
          (dilationProj u)).symm
        set g := dilate _ (exp_pos (k * (2 * π)))
        have hd := contMDiff_dilate _ (exp_pos (k * (2 * π)))
        have hp := isLocalDiffeomorph_dilationProj.contMDiff
        have hg : differential (𝓡 3) (𝓡 3) g u =
            exp (k * (2 * π)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) := by
          have h1 := mfderiv_comp u
            ((contMDiff_subtype_val (U := puncturedSpace) (I := 𝓡 3) (n := ∞)).mdifferentiable
              (by simp) (g u))
            (hd.mdifferentiable (by simp) u)
          have h2 := ((contMDiff_subtype_val (U := puncturedSpace) (I := 𝓡 3) (n := ∞)).mdifferentiable
            (by simp) u).hasMFDerivAt.const_smul (exp (k * (2 * π)))
          have h3 := h2.mfderiv
          rw [mfderiv_opens_val] at h3
          refine Eq.trans ?_ h3
          refine Eq.trans ?_ h1.symm
          rw [mfderiv_opens_val]
          exact (ContinuousLinearMap.id_comp _).symm
        have hgo : PreservesOrientation (differential (𝓡 3) (𝓡 3) g u).toLinearMap
            (puncturedOrientation.orient u) (puncturedOrientation.orient (g u)) := by
          rw [hg, puncturedOrientation, standardOrientation,
            ManifoldOrientation.restrict_ofVectorSpace_orient,
            ManifoldOrientation.restrict_ofVectorSpace_orient]
          refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
          simp [LinearMap.det_smul, exp_pos]
        have hc : differential (𝓡 3) (𝓡 3) dilationProj u =
            (differential (𝓡 3) (𝓡 3) dilationProj (g u)).comp
              (differential (𝓡 3) (𝓡 3) g u) := by
          rw [← differential_comp (hp.mdifferentiable (by simp) _) (hd.mdifferentiable (by simp) u),
            show dilationProj ∘ g = dilationProj from funext (dilationProj_dilate k)]
        have key : ∀ v, g u = v → PreservesOrientation
            ((differential (𝓡 3) (𝓡 3) dilationProj (g u)).comp
              (differential (𝓡 3) (𝓡 3) g u)).toLinearMap (puncturedOrientation.orient u)
            (pushOrientation (LinearEquiv.ofBijective
              (differential (𝓡 3) (𝓡 3) dilationProj v).toLinearMap
              (bijective_differential (isLocalDiffeomorph_dilationProj _) (by simp)))
              (puncturedOrientation.orient v)) := by
          rintro _ rfl
          exact hgo.comp (preservesOrientation_push (LinearEquiv.ofBijective
            (differential (𝓡 3) (𝓡 3) dilationProj (g u)).toLinearMap
            (bijective_differential (isLocalDiffeomorph_dilationProj _) (by simp))) _)
        rw [hc]
        exact key _ hk⟩

/-- A point of the sphere, by stereographic projection from a pole. -/
def sphereVec (ε : ℤˣ) (v : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  (1 + Complex.normSq v)⁻¹ • !₂[2 * v.re, 2 * v.im, ((ε : ℤ) : ℝ) * (1 - Complex.normSq v)]

/-- Spherical coordinates with a stereographic angle. -/
def polarVec (ε : ℤˣ) (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  exp (2 * π * p.1) • sphereVec ε p.2

/-- The inverse of these coordinates. -/
def polarVecInv (ε : ℤˣ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ × ℂ :=
  (log ‖x‖ / (2 * π), (‖x‖ + ((ε : ℤ) : ℝ) * x 2)⁻¹ • ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I))

lemma units_sq (ε : ℤˣ) : ((ε : ℤ) : ℝ) * ((ε : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

lemma norm_sphereVec (ε : ℤˣ) (v : ℂ) : ‖sphereVec ε v‖ = 1 := by
  have h : 0 < 1 + Complex.normSq v := by linarith [Complex.normSq_nonneg v]
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp [sphereVec, mul_pow]
  field_simp
  rw [Complex.normSq_apply, pow_two (((ε : ℤ) : ℝ)), units_sq]
  ring

lemma norm_polarVec (ε : ℤˣ) (p : ℝ × ℂ) : ‖polarVec ε p‖ = exp (2 * π * p.1) := by
  rw [polarVec, norm_smul, norm_sphereVec, mul_one, norm_eq_abs, abs_exp]

lemma sphereVec_denom (ε : ℤˣ) (v : ℂ) :
    1 + ((ε : ℤ) : ℝ) * sphereVec ε v 2 = 2 * (1 + Complex.normSq v)⁻¹ := by
  have h : 0 < 1 + Complex.normSq v := by linarith [Complex.normSq_nonneg v]
  simp [sphereVec]
  field_simp
  rw [pow_two, units_sq]
  ring

lemma polarVec_denom_pos (ε : ℤˣ) (p : ℝ × ℂ) :
    0 < ‖polarVec ε p‖ + ((ε : ℤ) : ℝ) * polarVec ε p 2 := by
  have h : 0 < 1 + Complex.normSq p.2 := by linarith [Complex.normSq_nonneg p.2]
  rw [norm_polarVec, polarVec, PiLp.smul_apply, smul_eq_mul, mul_left_comm,
    show exp (2 * π * p.1) + exp (2 * π * p.1) * (((ε : ℤ) : ℝ) * sphereVec ε p.2 2) =
      exp (2 * π * p.1) * (1 + ((ε : ℤ) : ℝ) * sphereVec ε p.2 2) by ring, sphereVec_denom]
  positivity

lemma polarVecInv_polarVec (ε : ℤˣ) (p : ℝ × ℂ) : polarVecInv ε (polarVec ε p) = p := by
  have h : 0 < 1 + Complex.normSq p.2 := by linarith [Complex.normSq_nonneg p.2]
  refine Prod.ext ?_ ?_
  · simp [polarVecInv, norm_polarVec]
  · simp only [polarVecInv, norm_polarVec]
    rw [polarVec, PiLp.smul_apply, smul_eq_mul, mul_left_comm,
      show exp (2 * π * p.1) + exp (2 * π * p.1) * (((ε : ℤ) : ℝ) * sphereVec ε p.2 2) =
        exp (2 * π * p.1) * (1 + ((ε : ℤ) : ℝ) * sphereVec ε p.2 2) by ring, sphereVec_denom]
    apply Complex.ext <;>
      simp only [Complex.smul_re, Complex.smul_im, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;>
      simp [sphereVec] <;> field_simp

lemma polarVec_polarVecInv (ε : ℤˣ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : 0 < ‖x‖ + ((ε : ℤ) : ℝ) * x 2) : polarVec ε (polarVecInv ε x) = x := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 fun h => by simp [h] at hx
  have hsq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have he := units_sq ε
  set d := ‖x‖ + ((ε : ℤ) : ℝ) * x 2 with hd
  have hs : 1 + Complex.normSq (polarVecInv ε x).2 = 2 * ‖x‖ / d := by
    simp [polarVecInv, Complex.normSq_apply]
    rw [← hd]
    field_simp
    linear_combination -hsq + (x 2 ^ 2) * he
  rw [polarVec, sphereVec, hs, show exp (2 * π * (polarVecInv ε x).1) = ‖x‖ by
    simp [polarVecInv, mul_div_cancel₀ _ two_pi_pos.ne', exp_log hn]]
  rw [show 1 - Complex.normSq (polarVecInv ε x).2 = 2 - 2 * ‖x‖ / d by linarith [hs]]
  ext i
  fin_cases i <;> simp [polarVecInv, ← hd] <;> field_simp
  rw [hd]
  linear_combination x 2 * he

lemma contDiff_polarVec (ε : ℤˣ) : ContDiff ℝ ∞ (polarVec ε) := by
  have hn : ContDiff ℝ ∞ fun p : ℝ × ℂ => Complex.normSq p.2 := by
    simp only [Complex.normSq_eq_norm_sq]; exact contDiff_snd.norm_sq ℝ
  have hre : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  refine (contDiff_exp.comp (contDiff_const.mul contDiff_fst)).smul (((contDiff_const.add hn).inv
    fun p => ne_of_gt (by linarith [Complex.normSq_nonneg p.2])).smul
      (contDiff_euclidean.2 fun i => ?_))
  fin_cases i <;> simp <;> fun_prop

lemma isLocalDiffeomorphAt_polarVec (ε : ℤˣ) (p : ℝ × ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (polarVec ε) p := by
  refine ⟨{ toFun := polarVec ε
            invFun := polarVecInv ε
            source := univ
            target := {x | 0 < ‖x‖ + ((ε : ℤ) : ℝ) * x 2}
            map_source' := fun q _ => polarVec_denom_pos ε q
            map_target' := fun _ _ => mem_univ _
            left_inv' := fun q _ => polarVecInv_polarVec ε q
            right_inv' := fun _ hx => polarVec_polarVecInv ε hx
            open_source := isOpen_univ
            open_target := isOpen_lt continuous_const (by fun_prop)
            contMDiffOn_toFun := (contDiff_polarVec ε).contMDiff.contMDiffOn
            contMDiffOn_invFun := ?_ }, mem_univ _, fun _ _ => rfl⟩
  refine ContDiffOn.contMDiffOn fun x (hx : 0 < ‖x‖ + _) => ContDiffAt.contDiffWithinAt ?_
  have h0 : x ≠ 0 := fun h => by simp [h] at hx
  have hn : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) => ‖y‖) x := contDiffAt_norm ℝ h0
  have hj : ∀ j : Fin 3, ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) => (y j : ℂ) := fun j =>
    Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  refine ((hn.log (norm_ne_zero_iff.2 h0)).div_const _).prodMk (((hn.add (by fun_prop)).inv
    hx.ne').smul ?_)
  exact ((hj 0).add ((hj 1).mul contDiff_const)).contDiffAt

/-- These coordinates in space less the origin. -/
def polarPoint (ε : ℤˣ) (p : ℝ × ℂ) : puncturedSpace :=
  ⟨polarVec ε p, norm_pos_iff.1 ((norm_polarVec ε p).symm ▸ exp_pos _)⟩

/-- Coordinates on the product over the sphere less a pole. -/
def stereoProd (ε : ℤˣ) (p : ℝ × ℂ) : CircleTimesSphere := dilationProj (polarPoint ε p)

/-- A point of the sphere in stereographic coordinates. -/
def spherePt (ε : ℤˣ) (v : ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨sphereVec ε v, mem_sphere_zero_iff_norm.2 (norm_sphereVec ε v)⟩

lemma stereoProd_eq (ε : ℤˣ) (p : ℝ × ℂ) :
    stereoProd ε p = (Circle.exp (2 * π * p.1), spherePt ε p.2) :=
  CircleProdSphere.quotientMap_polar (2 * π * p.1, spherePt ε p.2)

lemma spherePt_injective (ε : ℤˣ) : Injective (spherePt ε) := fun v w h => by
  have := congrArg (fun x => (polarVecInv ε (exp (2 * π * 0) • x.1)).2) h
  simpa [spherePt, polarVec, polarVecInv_polarVec ε (0, v)] using
    ((congrArg Prod.snd (polarVecInv_polarVec ε (0, v))).symm.trans this).trans
      (congrArg Prod.snd (polarVecInv_polarVec ε (0, w)))

lemma isLocalDiffeomorphAt_stereoProd (ε : ℤˣ) (p : ℝ × ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (stereoProd ε) p :=
  ((puncturedSpace.isLocalDiffeomorph_val (polarPoint ε p)).of_comp
    ((contDiff_polarVec ε).continuous.subtype_mk _).continuousAt
    (isLocalDiffeomorphAt_polarVec ε p)).comp (K := 𝓡 3) (P := CircleTimesSphere)
      (isLocalDiffeomorph_dilationProj _)

/-- The complement of the unit circle as the part over the sphere less the north pole. -/
def flatExterior (q : SphereThree) : CircleTimesSphere :=
  stereoProd (-1) (q.wCoord.arg / (2 * π), ‖q.wCoord‖⁻¹ • q.zCoord)

lemma spherePt_inv {v : ℂ} (hv : v ≠ 0) :
    spherePt (-1) ((Complex.normSq v)⁻¹ • v) = spherePt 1 v := by
  refine Subtype.ext ?_
  have h0 := Complex.normSq_pos.2 hv
  have h : 0 < 1 + Complex.normSq v := by linarith
  have e : Complex.normSq ((Complex.normSq v)⁻¹ • v) = (Complex.normSq v)⁻¹ := by
    rw [Complex.real_smul, map_mul, Complex.normSq_ofReal]
    field_simp
  simp only [spherePt, sphereVec, e]
  ext i
  fin_cases i <;> simp <;> field_simp <;> ring

lemma flatExterior_of_coords {q : SphereThree} {z : ℂ} {ρ t : ℝ} (hρ : 0 < ρ)
    (hz : q.zCoord = z) (hw : q.wCoord = ρ * Circle.exp (2 * π * t)) :
    flatExterior q = (Circle.exp (2 * π * t), spherePt (-1) (ρ⁻¹ • z)) := by
  have hn : ‖q.wCoord‖ = ρ := by simp [hw, abs_of_pos hρ, Complex.norm_exp]
  rw [flatExterior, stereoProd_eq, hn, hz, mul_div_cancel₀ _ two_pi_pos.ne']
  refine Prod.ext ?_ rfl
  show Circle.exp q.wCoord.arg = _
  rw [hw, Complex.arg_real_mul _ hρ, Circle.exp_arg]

/-- The reversal of the discs that turns them once. -/
def turnDisc (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1, starRingEnd ℂ p.2 * Complex.exp ((2 * π * p.1 : ℝ) * Complex.I))

lemma turnDisc_turnDisc (p : ℝ × ℂ) : turnDisc (turnDisc p) = p := by
  refine Prod.ext rfl ?_
  simp [turnDisc, ← Complex.exp_conj, mul_assoc, ← Complex.exp_add, map_ofNat]

lemma isLocalDiffeomorphAt_turnDisc (p : ℝ × ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ turnDisc p := by
  have h : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ turnDisc :=
    (contDiff_fst.prodMk ((Complex.conjCLE.contDiff.comp contDiff_snd).mul
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)).mul
        contDiff_const).cexp)).contMDiff
  exact ⟨{ toFun := turnDisc
           invFun := turnDisc
           source := univ
           target := univ
           map_source' := fun _ _ => mem_univ _
           map_target' := fun _ _ => mem_univ _
           left_inv' := fun q _ => turnDisc_turnDisc q
           right_inv' := fun q _ => turnDisc_turnDisc q
           open_source := isOpen_univ
           open_target := isOpen_univ
           contMDiffOn_toFun := h.contMDiffOn
           contMDiffOn_invFun := h.contMDiffOn }, mem_univ _, fun _ _ => rfl⟩

lemma flatExterior_twistSolid (p : ℝ × ℂ) :
    flatExterior (twistSolid false p) = stereoProd (-1) (turnDisc p) := by
  have hk : 0 < (√(1 + Complex.normSq p.2))⁻¹ :=
    inv_pos.2 (sqrt_pos.2 (by linarith [Complex.normSq_nonneg p.2]))
  rw [stereoProd_eq, flatExterior_of_coords (t := p.1) hk
    (congrArg Prod.fst (coords_twistSolid false p))
    ((congrArg Prod.snd (coords_twistSolid false p)).trans (by
      simp [twistCore, Complex.real_smul]))]
  simp [twistCore, turnDisc, conjIf, ← mul_assoc]
  rw [mul_inv_cancel₀ (by exact_mod_cast (inv_pos.1 hk).ne'), one_mul]

lemma wCoord_twistSolid_ne_zero (p : ℝ × ℂ) : (twistSolid false p).wCoord ≠ 0 :=
  (setOf_wCoord_ne_zero_eq_range false).ge ⟨p, rfl⟩

lemma isLocalDiffeomorphAt_flatExterior {q : SphereThree} (hq : q.wCoord ≠ 0) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ flatExterior q := by
  obtain ⟨p, rfl⟩ := (setOf_wCoord_ne_zero_eq_range false).le hq
  refine (isLocalDiffeomorphAt_twistSolid false p).of_comp_right ?_
  exact ((isLocalDiffeomorphAt_turnDisc p).comp (K := 𝓡 3) (P := CircleTimesSphere)
    (isLocalDiffeomorphAt_stereoProd (-1) _)).congr_of_eventuallyEq
      (.of_forall flatExterior_twistSolid)

lemma flatExterior_injOn : InjOn flatExterior {q : SphereThree | q.wCoord ≠ 0} := by
  intro q hq q' hq' h
  obtain ⟨⟨s, v⟩, rfl⟩ := (setOf_wCoord_ne_zero_eq_range false).le hq
  obtain ⟨⟨t, w⟩, rfl⟩ := (setOf_wCoord_ne_zero_eq_range false).le hq'
  rw [flatExterior_twistSolid, flatExterior_twistSolid, stereoProd_eq, stereoProd_eq] at h
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h)
  have ht : s = t + k := mul_left_cancel₀ two_pi_pos.ne' (by simp [turnDisc] at hk; linarith)
  have hper : twistSolid false (t + k, v) = twistSolid false (t, v) := by
    simpa using (show Periodic (fun x => twistSolid false (x, v)) 1 from
      fun x => twistSolid_add_one false x v).int_mul k t
  have hv : (turnDisc (s, v)).2 = (turnDisc (t, w)).2 :=
    spherePt_injective _ (congrArg Prod.snd h)
  have he : turnDisc (t + k, v) = ((t + k : ℝ), (turnDisc (t, v)).2) := by
    simp [turnDisc, mul_add, add_mul, Complex.exp_add, mul_comm (2 * (π : ℂ)) (k : ℂ),
      mul_assoc (k : ℂ), Complex.exp_int_mul_two_pi_mul_I]
  subst ht
  rw [he] at hv
  replace hv : (turnDisc (t, v)).2 = (turnDisc (t, w)).2 := hv
  have : v = w := by
    have e := congrArg Prod.snd ((turnDisc_turnDisc (t, v)).symm.trans
      ((congrArg turnDisc (show turnDisc (t, v) = turnDisc (t, w) from Prod.ext rfl hv)).trans
        (turnDisc_turnDisc (t, w))))
    exact e
  rw [hper, this]

open Classical in
/-- The orientation in which the complement of the circle has that of the sphere. -/
def flatOrientation : ManifoldOrientation (𝓡 3) CircleTimesSphere :=
  if PreservesOrientationAt (ManifoldOrientation.sphere 3) dilationOrientation flatExterior
    twistBase then dilationOrientation else -dilationOrientation

lemma preservesOrientationAt_flatExterior {q : SphereThree} (hq : q.wCoord ≠ 0) :
    PreservesOrientationAt (ManifoldOrientation.sphere 3) flatOrientation flatExterior q := by
  have hb : twistBase.wCoord ≠ 0 := by simp [twistBase, wCoord, SphereThree.mk', Complex.ext_iff]
  refine PreservesOrientationAt.of_isPreconnected (s := {q : SphereThree | q.wCoord ≠ 0}) ?_
    (fun y hy => (isLocalDiffeomorphAt_flatExterior hy).contMDiffAt.of_le (by simp))
    (fun y hy => bijective_differential (isLocalDiffeomorphAt_flatExterior hy) (by simp))
    hb ?_ hq
  · rw [setOf_wCoord_ne_zero_eq_range false]
    exact isPreconnected_range (contMDiff_twistSolid false).continuous
  · unfold flatOrientation
    split_ifs with h
    · exact h
    · exact (preservesOrientationAt_or_neg
        (bijective_differential (isLocalDiffeomorphAt_flatExterior hb) (by simp))).resolve_left h

/-- The product of circle and sphere is the surgery on the unknot along the untwisted tube. -/
theorem isSurgeryGluing_flat :
    (Link.unlink 1).IsSurgeryGluing flatOrientation (fun _ => circleTube 0) flatExterior
      (fun _ => stereoProd 1) := by
  have hU : ∀ q, q ∉ (Link.unlink 1).sphereImage → q.wCoord ≠ 0 := fun q hq => by
    rwa [sphereImage_unlink_one] at hq
  refine
    { tubes := isOpenTubeFamily_circleTube 0
      exterior_localDiffeomorph := fun q hq => isLocalDiffeomorphAt_flatExterior (hU q hq)
      exterior_injective := fun p hp q hq h => flatExterior_injOn (hU p hp) (hU q hq) h
      exterior_oriented := fun x hx => ?_
      solid_localDiffeomorph := fun _ p => isLocalDiffeomorphAt_stereoProd 1 p
      solid_periodic := fun _ t z => by
        rw [stereoProd_eq, stereoProd_eq]
        refine Prod.ext ?_ rfl
        simp [mul_add, Circle.exp_add, Circle.exp_two_pi]
      gluing := fun _ t u r hr => ?_
      core_eq_imp := fun i j s t h => ⟨Subsingleton.elim (α := Fin 1) i j, ?_⟩
      core_notMem := fun _ t => ?_
      cover := fun x => ?_ }
  · have hw := hU (toSphereThree x) fun ⟨y, hy, hyx⟩ => hx (toSphereThree_injective hyx ▸ hy)
    exact isPositiveFrame_differential_single ((preservesOrientationAt_flatExterior hw).comp
      (preservesOrientationAt_toSphereThree x)
      (((isLocalDiffeomorphAt_flatExterior hw).contMDiffAt).mdifferentiableAt (by simp))
      ((contMDiff_toSphereThree x).mdifferentiableAt (by simp)))
  · set v : ℂ := r * unitPoint t
    have hv : Complex.normSq v = r ^ 2 := by
      simp [v, unitPoint, pow_two, Complex.normSq_eq_norm_sq, Complex.norm_exp]
    set k := (√(1 + Complex.normSq v))⁻¹
    have hk : 0 < k := inv_pos.2 (sqrt_pos.2 (by linarith [Complex.normSq_nonneg v]))
    have hc := coords_toSphereThree_circleTube 0 (u, v)
    rw [stereoProd_eq, flatExterior_of_coords (mul_pos hk hr) (congrArg Prod.fst hc)
      (t := t) ((congrArg Prod.snd hc).trans (by
        simp [twistCoord, v, k, unitPoint, Complex.real_smul, mul_assoc]))]
    refine Prod.ext rfl ?_
    have hu : (r : ℂ) * unitPoint u ≠ 0 := by simp [hr.ne', unitPoint]
    rw [← spherePt_inv hu]
    simp [twistCoord, unitPoint, Complex.real_smul, k, Complex.normSq_eq_norm_sq,
      Complex.norm_exp]
    congr 1
    have : (√(1 + ‖v‖ ^ 2) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (sqrt_pos.2 (by positivity)).ne'
    field_simp
  · rw [stereoProd_eq, stereoProd_eq] at h
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h)
    exact ⟨-n, by
      push_cast
      exact mul_left_cancel₀ two_pi_pos.ne' (by simp at hn; linear_combination -hn)⟩
  · rintro ⟨q, -, h⟩
    rw [flatExterior, stereoProd_eq, stereoProd_eq] at h
    set v := ‖q.wCoord‖⁻¹ • q.zCoord
    have h2 := congrArg (fun y : CircleTimesSphere => y.2.1 2) h
    simp [spherePt, sphereVec] at h2
    have hv : 0 < 1 + Complex.normSq v := by linarith [Complex.normSq_nonneg v]
    field_simp at h2
    linarith
  · obtain ⟨c, P⟩ := x
    obtain ⟨T, hT⟩ := Circle.exp_surjective c
    have hP : ‖(P : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.1 P.2
    have key : ∀ ε : ℤˣ, 0 < 1 + ((ε : ℤ) : ℝ) * P.1 2 →
        spherePt ε (polarVecInv ε P.1).2 = P := fun ε hε => Subtype.ext <| by
      have h := polarVec_polarVecInv ε (x := P.1) (by rwa [hP])
      rwa [polarVec, show (polarVecInv ε P.1).1 = 0 by simp [polarVecInv, hP], mul_zero, exp_zero,
        one_smul] at h
    by_cases hlt : P.1 2 < 1
    · left
      set a := (polarVecInv (-1) P.1).2
      refine ⟨twistSolid false (turnDisc (T / (2 * π), a)), ?_, ?_⟩
      · rw [sphereImage_unlink_one]; exact wCoord_twistSolid_ne_zero _
      · rw [flatExterior_twistSolid, turnDisc_turnDisc, stereoProd_eq,
          mul_div_cancel₀ _ two_pi_pos.ne', hT, key (-1) (by simp; linarith)]
    · right
      have hsq : P.1 0 ^ 2 + P.1 1 ^ 2 + P.1 2 ^ 2 = 1 := by
        have := EuclideanSpace.norm_sq_eq P.1
        rw [hP, Fin.sum_univ_three] at this
        simpa using this.symm
      have h0 : P.1 0 = 0 := by nlinarith
      have h1 : P.1 1 = 0 := by nlinarith
      refine ⟨⟨0, Nat.zero_lt_one⟩, T / (2 * π), ?_⟩
      rw [stereoProd_eq, mul_div_cancel₀ _ two_pi_pos.ne', hT, ← key 1 (by simp; linarith),
        show (polarVecInv 1 P.1).2 = 0 by simp [polarVecInv, h0, h1]]

/-- The product of the circle and the two-sphere as a closed oriented manifold. -/
def circleTimesSphereManifold : ClosedOrientedManifold 3 where
  carrier := CircleTimesSphere
  orientation := flatOrientation

/-- Surgery on the unknot with framing zero gives the product of the circle and the sphere. -/
theorem isIntegralSurgery_unlink_one_zero :
    (Link.unlink 1).IsIntegralSurgery (fun _ => 0) circleTimesSphereManifold.orientation := by
  refine ⟨_, _, _, ⟨isOpenTubeFamily_circleTube _, fun i => ?_⟩, isSurgeryGluing_flat⟩
  obtain rfl : i = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim (α := Fin 1) _ _
  rw [curve_unlink_one]
  exact linkingNumber_circleTube (Or.inl rfl)

end Canon.CircleSurgery

end
