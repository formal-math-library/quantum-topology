import Canon.Other.Proofs.Lemmas.Manifold.RiemannSphere
import Canon.Other.Proofs.Lemmas.Manifold.SpinBall.TurnParity
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FrameLinkingParity
import Canon.Other.Proofs.Lemmas.Skein.FramingParity.SignWrithe

/-!
# The parity of the frame of a framed knot

A unit quaternion gives a unit spinor over the frame of the pair it covers, compatibly with signs.
So the quaternion cover turns once along the frame of a framed knot exactly when the monodromy of
the spinor covering is `-1`, that is when the framing number is even.

## Main results

* `Canon.SpatialFramedLink.parity_frame_eq`
-/

noncomputable section

open Set Metric Function Topology Complex
open scoped Quaternion Real

namespace Canon.SpinBall

open Skein.FrameParity

/-- The imaginary coordinates of a quaternion. -/
def imagVector (p : ℍ[ℝ]) : EuclideanSpace ℝ (Fin 3) := !₂[p.imI, p.imJ, p.imK]

lemma imagVector_spaceQuaternion (v : EuclideanSpace ℝ (Fin 3)) :
    imagVector (spaceQuaternion v) = v := by
  ext i
  fin_cases i <;>
    simp [imagVector, spaceQuaternion_imI, spaceQuaternion_imJ, spaceQuaternion_imK]

lemma imagVector_add_smul (p r : ℍ[ℝ]) (c e : ℝ) :
    imagVector (c • p + e • r) = c • imagVector p + e • imagVector r := by
  ext i
  fin_cases i <;> simp [imagVector]

/-- The two complex coordinates of a quaternion that cover the frame of its pair. -/
def rawSpinor (q : ℍ[ℝ]) : ℂ × ℂ :=
  (⟨1 / 2, -(1 / 2)⟩ * ⟨q.re - q.imJ, -(q.imI + q.imK)⟩,
    ⟨1 / 2, -(1 / 2)⟩ * ⟨q.re + q.imJ, -(q.imI - q.imK)⟩)

/-- The unit spinor over the frame of the pair of a unit quaternion. -/
def quaternionSpinor (q : UnitQuaternion) : Spinor :=
  ⟨rawSpinor q, by
    have h := normSq_coe_unit q
    rw [Quaternion.normSq_def'] at h
    simp [rawSpinor, Complex.normSq_apply]
    linear_combination h⟩

lemma continuous_quaternionSpinor : Continuous quaternionSpinor := by
  refine continuous_induced_rng.2 ?_
  show Continuous fun q : UnitQuaternion => rawSpinor q
  have hq : Continuous fun q : UnitQuaternion => (q : ℍ[ℝ]) := continuous_subtype_val
  have := Quaternion.continuous_re.comp hq
  have := Quaternion.continuous_imI.comp hq
  have := Quaternion.continuous_imJ.comp hq
  have := Quaternion.continuous_imK.comp hq
  simp only [rawSpinor, Complex.mk_eq_add_mul_I, comp_def] at *
  fun_prop

/-- The scalar `-1` among the fourth roots of unity. -/
def negOneRoot : rootsOfUnity 4 ℂ :=
  ⟨-1, (_root_.mem_rootsOfUnity 4 _).2 (Units.ext (by norm_num))⟩

lemma quaternionSpinor_neg (q : UnitQuaternion) :
    quaternionSpinor (-q) = negOneRoot • quaternionSpinor q := by
  refine Subtype.ext ?_
  rw [Spinor.smul_val]
  show rawSpinor (-(q : ℍ[ℝ])) = _
  simp [rawSpinor, quaternionSpinor, negOneRoot, Complex.ext_iff]
  constructor <;> constructor <;> ring

/-- A positive factor of the framing vector does not change the frame. -/
lemma frameArray_smul_left (v T : EuclideanSpace ℝ (Fin 3)) {c : ℝ} (hc : 0 < c) :
    frameArray (c • v) T = frameArray v T := by
  have e : normalNull (c • v) T = ((c ^ 2 : ℝ) : ℂ) • normalNull v T := by
    funext i
    rw [Pi.smul_apply, normalNull_eq, normalNull_eq, norm_smul, Real.norm_of_nonneg hc.le]
    fin_cases i <;> simp [crossMatrix] <;> ring
  funext i j
  simp only [frameArray, e, vecSq_smul, normSq_ofReal, quad, Pi.smul_apply, Complex.real_smul,
    smul_eq_mul]
  push_cast
  have : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
  field_simp

/-- The spinor of a unit quaternion lies over the frame of its pair. -/
lemma frame_quaternionSpinor (q : UnitQuaternion) :
    (quaternionSpinor q).frame =
      frameArray (imagVector (rawPair q).1) (imagVector (rawPair q).2) := by
  have h := normSq_coe_unit q
  rw [Quaternion.normSq_def'] at h
  have hn : ‖imagVector (rawPair (q : ℍ[ℝ])).1‖ = 1 := by
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    rw [sq_norm_eq]
    obtain ⟨hr, -, h1, -⟩ := isPair_rawPair q
    rw [Quaternion.normSq_def', hr] at h1
    simp only [imagVector]
    simpa using h1
  have hz : normalNull (imagVector (rawPair (q : ℍ[ℝ])).1) (imagVector (rawPair (q : ℍ[ℝ])).2) =
      nullVector (quaternionSpinor q).1 := by
    show _ = nullVector (rawSpinor q)
    generalize (q : ℍ[ℝ]) = p at h hn ⊢
    funext i
    rw [normalNull_eq, hn]
    fin_cases i <;> apply Complex.ext <;>
      simp [rawSpinor, nullVector, imagVector, rawPair, crossMatrix, sq] <;>
      first
        | ring1
        | linear_combination (2 * (p.imI * p.imK + p.re * p.imJ)) * h
        | linear_combination (2 * (p.imJ * p.imK - p.re * p.imI)) * h
        | linear_combination (p.re ^ 2 - p.imI ^ 2 - p.imJ ^ 2 + p.imK ^ 2) * h
  have hv : vecSq (nullVector (quaternionSpinor q).1) = 2 := by
    have h2 := sqNorm_quad_nullVector (quaternionSpinor q).1
    rw [sqNorm_quad, (quaternionSpinor q).2] at h2
    nlinarith [(vecSq_pos (Spinor.nullVector_ne_zero (quaternionSpinor q))).le]
  rw [Spinor.frame, frameArray, hz, hv]

/-- The spinor of a lift of the pair of two vectors lies over their frame. -/
lemma frame_quaternionSpinor_of_pair {v T : EuclideanSpace ℝ (Fin 3)}
    (h : LinearIndependent ℝ ![v, T]) {q : UnitQuaternion}
    (hq : rawPair q = framePair 1 (spaceQuaternion v) (spaceQuaternion T)) :
    (quaternionSpinor q).frame = frameArray v T := by
  have hl := linearIndependent_one_spaceQuaternion h
  have h0 := conjProd_ne_zero hl
  have h1 := orthPart_ne_zero hl
  rw [frame_quaternionSpinor, hq]
  simp only [framePair, conjProd_one_spaceQuaternion] at h0 h1 ⊢
  set c := ‖spaceQuaternion v‖⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 (norm_pos_iff.2 h0)
  set m := (spaceQuaternion T * star (unit (spaceQuaternion v))).re
  set d := ‖orthPart (unit (spaceQuaternion v)) (spaceQuaternion T)‖⁻¹
  have hd0 : 0 < d := inv_pos.2 (norm_pos_iff.2 h1)
  have e1 : imagVector (unit (spaceQuaternion v)) = c • v := by
    simpa [unit, imagVector_spaceQuaternion] using
      imagVector_add_smul (spaceQuaternion v) (spaceQuaternion v) c 0
  have e2 : imagVector (unit (orthPart (unit (spaceQuaternion v)) (spaceQuaternion T))) =
      d • T + (-(d * m)) • (c • v) := by
    rw [show unit (orthPart (unit (spaceQuaternion v)) (spaceQuaternion T)) =
      d • spaceQuaternion T + (-(d * m * c)) • spaceQuaternion v by
        simp only [unit, orthPart, m, d, c]
        module,
      imagVector_add_smul, imagVector_spaceQuaternion, imagVector_spaceQuaternion]
    module
  rw [e1, e2, frameArray_add_smul _ _ hd0.ne', frameArray_smul_left _ _ hc0]

/-- A closed curve of pairs with a closed lift is even. -/
theorem parity_eq_zero_of_lift (Q : C(Circle, UnitQuaternion)) :
    parity (loopHomologyClass ((⟨pairMap, continuous_pairMap⟩ : C(UnitQuaternion, Pair)).comp Q)) =
      0 := by
  have : SimplyConnectedSpace UnitQuaternion := simplyConnectedSpace_sphere (by
    rw [Quaternion.finrank_eq_four]; norm_num)
  have h0 : loopHomologyClass Q = 0 := by
    have : Subsingleton (AbelianizedFundamentalGroup UnitQuaternion (Q 1)) :=
      RiemannSphere.firstHomology_subsingleton (Q 1)
    rw [loopHomologyClass, Subsingleton.elim (abelianizedClass (curveClass Q)) 0, map_zero]
  rw [← singularHomologyMap_loopHomologyClass, h0, map_zero, map_zero]

end Canon.SpinBall

namespace Canon.SpatialFramedLink

open SpinBall Skein Skein.FrameParity

/-- The frame of framing vector and velocity along a framed knot is odd exactly when the framing
number is even. -/
theorem parity_frame_eq (G : SpatialFramedLink) (hG : G.IsKnot) (i : Fin G.numComponents)
    (a b : C(Circle, EuclideanSpace ℝ (Fin 3))) (h : ∀ z, LinearIndependent ℝ ![a z, b z])
    (ha : ∀ t, a (Circle.exp (2 * π * t)) = G.framing i t)
    (hb : ∀ t, b (Circle.exp (2 * π * t)) = deriv (G.curve i) t) :
    parity (loopHomologyClass (spacePairMap a b h)) = 1 + (G.framingNumber i : ZMod 2) := by
  set δ := spacePairMap a b h
  let e : C(ℝ, Circle) := ⟨fun t => Circle.exp (2 * π * t), by fun_prop⟩
  let cov := isQuotientCoveringMap_pairMap.isCoveringMap
  obtain ⟨q₀, hq₀⟩ := surjective_pairMap (δ (e 0))
  obtain ⟨Q, ⟨-, hQ⟩, -⟩ := cov.existsUnique_continuousMap_lifts (δ.comp e) 0 q₀ hq₀
  have hQ' : ∀ t, pairMap (Q t) = δ (e t) := congrFun hQ
  have he : ∀ t, e (t + 1) = e t := fun t => by
    simp [e, mul_add, Circle.exp_add]
  let S : C(ℝ, Spinor) := (⟨quaternionSpinor, continuous_quaternionSpinor⟩ :
    C(UnitQuaternion, Spinor)).comp Q
  set c := curveMap (liftLink G.toFramedLink) i
  have hS : ∀ t, Skein.FrameParity.frameMap (S t) = retract (c t) := fun t => by
    refine Subtype.ext ?_
    rw [show c t = framedLine _ (independent_framing G.toFramedLink i t) from
        curve_liftLink G.toFramedLink i t,
      retract_framedLine]
    refine (frame_quaternionSpinor_of_pair (h (e t)) (congrArg Subtype.val (hQ' t))).trans ?_
    exact congrArg₂ frameArray (ha t) (hb t)
  have hc1 : c 0 = c 1 := by
    simpa [c, curveMap] using ((liftLink G.toFramedLink).periodic_curve i 0).symm
  have hn : G.numComponents = 1 := hG
  have hsub : Subsingleton (Fin G.numComponents) := by
    rw [hn]
    infer_instance
  have : Subsingleton (Fin (liftLink G.toFramedLink).numComponents) := hsub
  have htr : linkTrace frameRep (liftLink G.toFramedLink) = -(gain c 0 1 + (gain c 0 1)⁻¹) := by
    rw [linkTrace]
    exact (Fintype.prod_subsingleton _ i).trans (by rw [loopTrace, slTrace_transport])
  have hsign := frameSign_toFramedLink G hG i
  have he1 : e 1 = e 0 := by simpa using he 0
  rcases pairMap_eq_iff.1 ((hQ' 1).trans ((congrArg δ he1).trans (hQ' 0).symm))
    with h1 | h1
  · have hg : gain c 0 1 = 1 := by
      rw [gain_eq_inv_of_lift c S hS hc1 (g := 1) (by simp [S, h1])]
      simp
    rw [frameSign, htr, hg] at hsign
    norm_num at hsign
    have hodd : Odd (G.framingNumber i) := by
      rcases Int.even_or_odd (G.framingNumber i) with hf | hf
      · rw [Int.negOnePow_even _ hf] at hsign; norm_num at hsign
      · exact hf
    rw [ZMod.intCast_eq_one_iff_odd.2 hodd, show (1 : ZMod 2) + 1 = 0 by decide]
    have hper : ∀ t, Q (t + 1) = Q t := by
      let Q' : C(ℝ, UnitQuaternion) := Q.comp ⟨fun t => t + 1, by fun_prop⟩
      refine congrFun (cov.eq_of_comp_eq Q'.continuous Q.continuous (funext fun t => ?_) 0
        (by simpa [Q'] using h1))
      show pairMap (Q (t + 1)) = pairMap (Q t)
      rw [hQ', hQ', he]
    obtain ⟨g, hg'⟩ := exists_continuousMap_circle (S := Unit)
      (Q.comp ⟨Prod.snd, continuous_snd⟩) fun _ t => hper t
    let Q₁ : C(Circle, UnitQuaternion) := g.comp ⟨fun z => ((), z), by fun_prop⟩
    rw [show δ = (⟨pairMap, continuous_pairMap⟩ : C(UnitQuaternion, Pair)).comp Q₁ from
      ContinuousMap.ext fun z => by
        obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
        rw [show θ = 2 * π * (θ / (2 * π)) by field_simp]
        show δ _ = pairMap (g ((), _))
        rw [hg']
        exact (hQ' _).symm]
    exact parity_eq_zero_of_lift Q₁
  · have hg : gain c 0 1 = -1 := by
      rw [gain_eq_inv_of_lift c S hS hc1 (g := negOneRoot)
        (by simp [S, h1, quaternionSpinor_neg])]
      simp [negOneRoot]
    rw [frameSign, htr, hg] at hsign
    norm_num at hsign
    have hev : Even (G.framingNumber i) := by
      rcases Int.even_or_odd (G.framingNumber i) with hf | hf
      · exact hf
      · rw [Int.negOnePow_odd _ hf] at hsign; norm_num at hsign
    rw [ZMod.intCast_eq_zero_iff_even.2 hev, add_zero,
      show loopHomologyClass δ = closedCurveClass δ by
        rw [loopHomologyClass, hurewiczHom_eq_toHomology]; rfl]
    exact parity_eq_one δ (Q.comp ⟨Subtype.val, continuous_subtype_val⟩) (fun t => hQ' t) h1

end Canon.SpatialFramedLink

end
