import Canon.Other.Proofs.Lemmas.Analysis.CoreInterpolation
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.CurveIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.MappingClass
import Canon.Other.Proofs.Manifold.StandardOrientation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The twist class of a band depends only on its core

Two orientation preserving bands of an oriented surface with the same core, or with cores that
have the same points, have the same twist class: the second is read in the first on a thin strip,
where linear interpolation joins it to the identity through bands.

## Main results

* `Canon.Band.twistClass_eq_of_range_eq`: bands about the same curve have equal twist classes.
-/

noncomputable section

open Set Function Filter Module
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {e e' : ℝ × ℝ → M}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A band composed with an injective immersion of the strip commuting with the translation is a
band. -/
theorem IsAnnularBand.comp_planeMap (he : IsAnnularBand I e) {G : ℝ × ℝ → ℝ × ℝ}
    (hG : ContDiff ℝ ∞ G) (hper : ∀ q, G (q + (1, 0)) = G q + (1, 0)) (hinj : Injective G)
    (hbij : ∀ q, Bijective (fderiv ℝ G q)) : IsAnnularBand I (e ∘ G) where
  contMDiff := he.contMDiff.comp hG.contMDiff
  periodic x s := by
    show e (G (x + 1, s)) = e (G (x, s))
    rw [show (x + 1, s) = (x, s) + ((1 : ℝ), (0 : ℝ)) by simp, hper,
      show G (x, s) + (1, 0) = ((G (x, s)).1 + 1, (G (x, s)).2) by ext <;> simp, he.periodic]
  injective_mod p q h := by
    obtain ⟨h₂, m, hm⟩ := he.injective_mod _ _ h
    have hp : Periodic (fun q => G q - q) ((1 : ℝ), (0 : ℝ)) := fun q => by
      show G (q + (1, 0)) - (q + (1, 0)) = G q - q
      rw [hper, add_sub_add_right_eq_sub]
    have h' := hp.zsmul m p
    simp only [Prod.smul_mk, zsmul_eq_mul, mul_one, mul_zero, sub_eq_iff_eq_add] at h'
    have hq : q = p + ((m : ℝ), 0) := hinj (by
      rw [h', show G q = G p + ((m : ℝ), 0) by ext <;> simp [hm, h₂]]
      abel)
    exact ⟨by simp [hq], m, by simp [hq]⟩
  bijective_mfderiv q := by
    rw [mfderiv_comp q ((he.contMDiff.mdifferentiable (by simp)) _)
      ((hG.differentiable (by simp) q).mdifferentiableAt), mfderiv_eq_fderiv]
    exact (he.bijective_mfderiv (G q)).comp (hbij q)

/-- A linear map of the plane fixing the first axis pointwise, or scaling it, has determinant the
product of its diagonal. -/
lemma det_of_apply_fst {A : ℝ × ℝ →L[ℝ] ℝ × ℝ} {a : ℝ} (h : A (1, 0) = (a, 0)) :
    LinearMap.det A.toLinearMap = a * (A (0, 1)).2 := by
  rw [← LinearMap.det_toMatrix (Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, h]

variable (p : Orientation ℝ (ℝ × ℝ) (Fin (finrank ℝ (ℝ × ℝ)))) {o : ManifoldOrientation I M}

/-- A positive band composed with a map of positive Jacobian is positive. -/
theorem IsAnnularBand.isOrientationPreserving_comp (he : IsAnnularBand I e)
    (hp : IsOrientationPreserving (ManifoldOrientation.ofVectorSpace p) o e) {G : ℝ × ℝ → ℝ × ℝ}
    (hG : ContDiff ℝ ∞ G) (hdet : ∀ q, 0 < LinearMap.det (fderiv ℝ G q).toLinearMap) :
    IsOrientationPreserving (ManifoldOrientation.ofVectorSpace p) o (e ∘ G) := fun q => by
  refine PreservesOrientationAt.comp (o' := ManifoldOrientation.ofVectorSpace p) (hp (G q)) ?_
    ((he.contMDiff.mdifferentiable (by simp)) _) (hG.differentiable (by simp) q).mdifferentiableAt
  show PreservesOrientation (differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) G q).toLinearMap p p
  rw [preservesOrientation_self_iff_det_pos]
  unfold differential
  rw [mfderiv_eq_fderiv]
  exact hdet q

namespace Band

variable [I.Boundaryless] [T2Space M]

/-- Bands obtained from one band by a smooth family of maps of the strip have one twist class. -/
theorem twistClass_comp_eq (he : IsAnnularBand I e) {G : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hG : ContDiff ℝ ∞ fun z : ℝ × (ℝ × ℝ) => G z.1 z.2)
    (hband : ∀ τ, IsAnnularBand I (e ∘ G τ)) (n : ℤ) :
    twistClass o (hband 0) n = twistClass o (hband 1) n :=
  twistClass_eq_of_family o
    (he.contMDiff.comp (hG.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd))) hband n

variable {σ : ℝ → ℝ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] in
/-- Changing both parameters separately by increasing functions keeps a band. -/
theorem isAnnularBand_comp_prod (he : IsAnnularBand I e) {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u)
    (hu1 : ∀ x, u (x + 1) = u x + 1) (hu' : ∀ x, 0 < deriv u x) (hσ : ContDiff ℝ ∞ σ)
    (hσ' : ∀ y, 0 < deriv σ y) : IsAnnularBand I (e ∘ Prod.map u σ) := by
  have hd : ∀ q : ℝ × ℝ, HasFDerivAt (Prod.map u σ)
      ((deriv u q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (deriv σ q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) q := fun q =>
    (((hu.differentiable (by simp) q.1).hasDerivAt).comp_hasFDerivAt q hasFDerivAt_fst).prodMk
      (((hσ.differentiable (by simp) q.2).hasDerivAt).comp_hasFDerivAt q hasFDerivAt_snd)
  refine he.comp_planeMap ((hu.comp contDiff_fst).prodMk (hσ.comp contDiff_snd))
    (fun q => by ext <;> simp [hu1])
    ((strictMono_of_deriv_pos hu').injective.prodMap (strictMono_of_deriv_pos hσ').injective)
    fun q => ?_
  rw [(hd q).fderiv]
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_, fun w =>
    ⟨(w.1 / deriv u q.1, w.2 / deriv σ q.2), ?_⟩⟩
  · simp [(hu' q.1).ne', (hσ' q.2).ne', Prod.ext_iff] at hv
    exact Prod.ext hv.1 hv.2
  · ext <;> simp [mul_div_cancel₀ _ (hu' q.1).ne', mul_div_cancel₀ _ (hσ' q.2).ne']

/-- Changing both parameters separately by increasing functions does not change the twist
class. -/
theorem twistClass_comp_prod (he : IsAnnularBand I e) {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u)
    (hu1 : ∀ x, u (x + 1) = u x + 1) (hu' : ∀ x, 0 < deriv u x) (hσ : ContDiff ℝ ∞ σ)
    (hσ' : ∀ y, 0 < deriv σ y) (he' : IsAnnularBand I (e ∘ Prod.map u σ)) (n : ℤ) :
    twistClass o he n = twistClass o he' n := by
  let τ := Real.smoothTransition
  let mix : (ℝ → ℝ) → ℝ → ℝ → ℝ := fun f t x => x + τ t * (f x - x)
  have hmix : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ fun z : ℝ × ℝ => mix f z.1 z.2 := fun f hf =>
    contDiff_snd.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      ((hf.comp contDiff_snd).sub contDiff_snd))
  have hpos : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → (∀ x, 0 < deriv f x) →
      ∀ t x, 0 < deriv (mix f t) x := fun f hf hf' t x => by
    rw [((hasDerivAt_id' x).fun_add ((((hf.differentiable (by simp) x).hasDerivAt).fun_sub
      (hasDerivAt_id' x)).const_mul (τ t))).deriv]
    rcases eq_or_lt_of_le (Real.smoothTransition.le_one t) with h | h
    · simp [τ, h, hf' x]
    · linarith [mul_nonneg (Real.smoothTransition.nonneg t) (hf' x).le,
        show τ t * (deriv f x - 1) = τ t * deriv f x - τ t by ring]
  let G : ℝ → ℝ × ℝ → ℝ × ℝ := fun t => Prod.map (mix u t) (mix σ t)
  have hband : ∀ t, IsAnnularBand I (e ∘ G t) := fun t =>
    isAnnularBand_comp_prod he ((hmix u hu).comp (contDiff_const.prodMk contDiff_id))
      (fun x => by simp [mix, hu1]; ring) (hpos u hu hu' t)
      ((hmix σ hσ).comp (contDiff_const.prodMk contDiff_id)) (hpos σ hσ hσ' t)
  have h := twistClass_comp_eq (o := o) he (G := G)
    (((hmix u hu).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).prodMk
      ((hmix σ hσ).comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)))) hband n
  have h0 : e ∘ G 0 = e := funext fun q => by simp [G, mix, τ]
  have h1 : e ∘ G 1 = e ∘ Prod.map u σ := funext fun q => by simp [G, mix, τ]
  rw [twistClass_congr o (hband 0) he (by rw [h0]),
    twistClass_congr o (hband 1) he' (by rw [h1])] at h
  exact h

/-- Positive bands with the same core have the same twist class. -/
theorem twistClass_eq_of_core (hE : finrank ℝ E = 2) (he : IsAnnularBand I e)
    (hp : IsOrientationPreserving (ManifoldOrientation.ofVectorSpace p) o e)
    (he' : IsAnnularBand I e')
    (hp' : IsOrientationPreserving (ManifoldOrientation.ofVectorSpace p) o e')
    (hcore : ∀ t, e' (t, 0) = e (t, 0)) (n : ℤ) :
    twistClass o he n = twistClass o he' n := by
  obtain ⟨U, l, hU, h0U, hl, hprop, hl₀⟩ :=
    (he.isSmoothBand one_pos).exists_lift hE (Φ := fun z : ℝ × ℝ => e' (z.2, z.1))
      (he'.contMDiff.comp (contDiff_snd.prodMk contDiff_fst).contMDiff)
      (fun u t => he'.periodic t u) (u₀ := 0) hcore
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hU 0 h0U
  have hsquash : ∀ r > (0 : ℝ), ContDiff ℝ ∞ (fun y => r / 2 * Real.arctan y) ∧
      (∀ y, 0 < deriv (fun y => r / 2 * Real.arctan y) y) ∧
      ∀ y, |r / 2 * Real.arctan y| < r := fun r hr => by
    refine ⟨contDiff_const.mul Real.contDiff_arctan, fun y => ?_, fun y => ?_⟩
    · rw [((Real.hasDerivAt_arctan y).const_mul (r / 2)).deriv]
      positivity
    · rw [abs_mul, abs_of_pos (show 0 < r / 2 by linarith)]
      have : |Real.arctan y| < 2 := by
        rw [abs_lt]
        constructor <;>
          linarith [Real.neg_pi_div_two_lt_arctan y, Real.arctan_lt_pi_div_two y, Real.pi_le_four]
      nlinarith
  obtain ⟨hσ, hσ', hσb⟩ := hsquash η hη
  set σ : ℝ → ℝ := fun y => η / 2 * Real.arctan y
  have hσU : ∀ y, σ y ∈ U := fun y => hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact hσb y)
  let L : ℝ × ℝ → ℝ × ℝ := fun q => l (σ q.2, q.1)
  have hLsm : ContDiff ℝ ∞ L :=
    hl.comp_contDiff ((hσ.comp contDiff_snd).prodMk contDiff_fst) fun q => ⟨hσU _, trivial⟩
  have hLcore : ∀ t, L (t, 0) = (t, 0) := fun t => by simp [L, σ, hl₀]
  have hLper : ∀ q, L (q + (1, 0)) = L q + (1, 0) := fun q => by
    simp [L, (hprop _ (hσU q.2) q.1).2.2]
  have heL : e ∘ L = e' ∘ Prod.map id σ := funext fun q => (hprop _ (hσU q.2) q.1).2.1
  have hband' := isAnnularBand_comp_prod he' (u := id) contDiff_id (fun _ => rfl)
    (fun x => by simp) hσ hσ'
  have hfst : ∀ t, fderiv ℝ L (t, 0) (1, 0) = (1, 0) := fun t => by
    have h₂ : HasDerivAt (fun u : ℝ => (u, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) t :=
      HasDerivAt.prodMk (hasDerivAt_id' t) (hasDerivAt_const t (0 : ℝ))
    refine (HasFDerivAt.comp_hasDerivAt (f := fun u : ℝ => (u, (0 : ℝ))) t
      (hLsm.differentiable (by simp) (t, 0)).hasFDerivAt h₂).unique ?_
    rw [show L ∘ (fun u : ℝ => (u, (0 : ℝ))) = fun u : ℝ => (u, (0 : ℝ)) from funext hLcore]
    exact h₂
  have hLpos : ∀ t, 0 < (fderiv ℝ L (t, 0) (0, 1)).2 := fun t => by
    have hcomp : PreservesOrientationAt (ManifoldOrientation.ofVectorSpace p) o (e ∘ L) (t, 0) := by
      rw [heL]
      refine he'.isOrientationPreserving_comp p hp' ((contDiff_fst).prodMk (hσ.comp contDiff_snd))
        (fun q => ?_) (t, 0)
      have hd : HasFDerivAt (fun q : ℝ × ℝ => (q.1, σ q.2)) ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (deriv σ q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
        hasFDerivAt_fst.prodMk
          (((hσ.differentiable (by simp) q.2).hasDerivAt).comp_hasFDerivAt q hasFDerivAt_snd)
      show 0 < LinearMap.det (fderiv ℝ (fun q : ℝ × ℝ => (q.1, σ q.2)) q).toLinearMap
      rw [hd.fderiv, det_of_apply_fst (a := 1) (by simp)]
      simpa using hσ' q.2
    have h : PreservesOrientation (differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) L (t, 0)).toLinearMap
        p p := PreservesOrientationAt.of_comp_left (hp (L (t, 0))) hcomp
      ((he.contMDiff.mdifferentiable (by simp)) _) (hLsm.differentiable (by simp) _).mdifferentiableAt
    rw [preservesOrientation_self_iff_det_pos] at h
    unfold differential at h
    rw [mfderiv_eq_fderiv, det_of_apply_fst (hfst t), one_mul] at h
    exact h
  obtain ⟨δ, hδ, hint⟩ := exists_thinStrip_interpolation hLsm hLper hLcore hLpos
  obtain ⟨hκ, hκ', hκb⟩ := hsquash δ hδ
  set κ : ℝ → ℝ := fun y => δ / 2 * Real.arctan y
  let G : ℝ → ℝ × ℝ → ℝ × ℝ := fun t q =>
    (1 - Real.smoothTransition t) • Prod.map id κ q + Real.smoothTransition t • L (Prod.map id κ q)
  have hP : ContDiff ℝ ∞ (Prod.map id κ : ℝ × ℝ → ℝ × ℝ) :=
    contDiff_fst.prodMk (hκ.comp contDiff_snd)
  have hG : ContDiff ℝ ∞ fun z : ℝ × (ℝ × ℝ) => G z.1 z.2 :=
    ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).smul
      (hP.comp contDiff_snd)).add ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
        (hLsm.comp (hP.comp contDiff_snd)))
  have hband : ∀ t, IsAnnularBand I (e ∘ G t) := fun t => by
    obtain ⟨hi, hb⟩ := hint (Real.smoothTransition t)
      ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
    have hPd : ∀ q : ℝ × ℝ, HasFDerivAt (Prod.map id κ : ℝ × ℝ → ℝ × ℝ)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (deriv κ q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) q := fun q =>
      hasFDerivAt_fst.prodMk
        (((hκ.differentiable (by simp) q.2).hasDerivAt).comp_hasFDerivAt q hasFDerivAt_snd)
    refine he.comp_planeMap (hG.comp (contDiff_const.prodMk contDiff_id)) (fun q => ?_)
      (fun a b hab => ?_) fun q => ?_
    · have : Prod.map id κ (q + ((1 : ℝ), (0 : ℝ))) = Prod.map id κ q + (1, 0) := by
        ext <;> simp
      simp only [G, this, hLper]
      module
    · exact (injective_id.prodMap (strictMono_of_deriv_pos hκ').injective)
        (hi (show |(Prod.map id κ a).2| < δ from hκb _)
          (show |(Prod.map id κ b).2| < δ from hκb _) hab)
    · have hM : DifferentiableAt ℝ (fun w : ℝ × ℝ => (1 - Real.smoothTransition t) • w +
          Real.smoothTransition t • L w) (Prod.map id κ q) := by
        have := hLsm.differentiable (by simp)
        fun_prop
      show Bijective (fderiv ℝ ((fun w : ℝ × ℝ => (1 - Real.smoothTransition t) • w +
        Real.smoothTransition t • L w) ∘ Prod.map id κ) q)
      rw [fderiv_comp q hM (hPd q).differentiableAt, (hPd q).fderiv]
      refine (hb _ (hκb _)).comp ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_, fun w =>
        ⟨(w.1, w.2 / deriv κ q.2), ?_⟩⟩
      · simp [(hκ' q.2).ne', Prod.ext_iff] at hv
        exact Prod.ext hv.1 hv.2
      · ext <;> simp [mul_div_cancel₀ _ (hκ' q.2).ne']
  have h := twistClass_comp_eq (o := o) he (G := G) hG hband n
  have hκband := isAnnularBand_comp_prod he (u := id) contDiff_id (fun _ => rfl)
    (fun x => by simp) hκ hκ'
  have hκ'band := isAnnularBand_comp_prod hband' (u := id) contDiff_id (fun _ => rfl)
    (fun x => by simp) hκ hκ'
  rw [twistClass_comp_prod he contDiff_id (fun _ => rfl) (fun x => by simp) hκ hκ' hκband n,
    twistClass_comp_prod he' contDiff_id (fun _ => rfl) (fun x => by simp) hσ hσ' hband' n,
    twistClass_comp_prod hband' contDiff_id (fun _ => rfl) (fun x => by simp) hκ hκ' hκ'band n]
  have h0 : e ∘ G 0 = e ∘ Prod.map id κ := funext fun q => by simp [G]
  have h1 : e ∘ G 1 = (e' ∘ Prod.map id σ) ∘ Prod.map id κ := by
    rw [← heL]
    exact funext fun q => by simp [G]
  rw [twistClass_congr o (hband 0) hκband (by rw [h0]),
    twistClass_congr o (hband 1) hκ'band (by rw [h1])] at h
  exact h

/-- Positive bands about curves with the same points have the same twist class. -/
theorem twistClass_eq_of_range_eq (hE : finrank ℝ E = 2) {γ γ' : SimpleClosedCurve I M}
    (hr : γ.range = γ'.range) (he : IsAnnularBand I e)
    (hp : IsOrientationPreserving (ManifoldOrientation.ofVectorSpace p) o e)
    (hc : ∀ t, e (t, 0) = γ t) (he' : IsAnnularBand I e')
    (hp' : IsOrientationPreserving (ManifoldOrientation.ofVectorSpace p) o e')
    (hc' : ∀ t, e' (t, 0) = γ' t) (n : ℤ) :
    twistClass o he n = twistClass o he' n := by
  obtain ⟨u, hu, huγ⟩ := SimpleClosedCurve.exists_eq_reparam (γ := γ) (δ := γ') hr.le
  have huγ' : ∀ t, γ' (u t) = γ t := congrFun huγ
  obtain ⟨d, hd, hud⟩ := hu.exists_shift
  have main : ∀ (f : ℝ × ℝ → M) (hf : IsAnnularBand I f),
      IsOrientationPreserving (ManifoldOrientation.ofVectorSpace p) o f →
      ∀ v : ℝ → ℝ, ContDiff ℝ ∞ v → (∀ x, v (x + 1) = v x + 1) → (∀ x, 0 < deriv v x) →
      (∀ t, f (v t, 0) = γ t) → twistClass o he n = twistClass o hf n := by
    intro f hf hfp v hv hv1 hv' hfc
    have hb := isAnnularBand_comp_prod hf hv hv1 hv' contDiff_id (fun y => by simp)
    rw [twistClass_comp_prod hf hv hv1 hv' contDiff_id (fun y => by simp) hb n]
    refine twistClass_eq_of_core p hE he hp hb (hf.isOrientationPreserving_comp p hfp
      ((hv.comp contDiff_fst).prodMk contDiff_snd) fun q => ?_) (fun t => by simp [hfc, hc]) n
    have hd : HasFDerivAt (fun q : ℝ × ℝ => (v q.1, q.2)) ((deriv v q.1 •
        ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
      (((hv.differentiable (by simp) q.1).hasDerivAt).comp_hasFDerivAt q hasFDerivAt_fst).prodMk
        hasFDerivAt_snd
    show 0 < LinearMap.det (fderiv ℝ (fun q : ℝ × ℝ => (v q.1, q.2)) q).toLinearMap
    rw [hd.fderiv, det_of_apply_fst (a := deriv v q.1) (by simp)]
    simpa using hv' q.1
  rcases hd with rfl | rfl
  · have hsign : ∀ x, 0 < deriv u x := by
      refine fun x => lt_of_le_of_ne (Monotone.deriv_nonneg ?_) (hu.deriv_ne_zero x).symm
      rcases hu.contDiff.continuous.strictMono_of_inj hu.injective with h | h
      · exact h.monotone
      · have := h (show (0 : ℝ) < 0 + 1 by norm_num)
        rw [hud] at this
        norm_num at this
    exact main e' he' hp' u hu.contDiff (fun x => by rw [hud]; norm_num) hsign
      fun t => by rw [hc', huγ']
  · have hflip : ∀ q : ℝ × ℝ, HasFDerivAt (fun x : ℝ × ℝ => -x)
        (-ContinuousLinearMap.id ℝ (ℝ × ℝ)) q := fun q => (hasFDerivAt_id q).fun_neg
    have hneg : IsAnnularBand I fun q => e' (-q) := by
      refine ⟨he'.contMDiff.comp contDiff_neg.contMDiff, fun x s => ?_, fun a b h => ?_,
        fun q => ?_⟩
      · show e' (-(x + 1), -s) = e' (-x, -s)
        rw [← he'.periodic (-(x + 1)) (-s), show -(x + 1) + 1 = -x by ring]
      · obtain ⟨h₂, m, hm⟩ := he'.injective_mod _ _ h
        exact ⟨by simpa using h₂, -m, by simp at hm; push_cast; linarith⟩
      · rw [show (fun q : ℝ × ℝ => e' (-q)) = e' ∘ fun q => -q from rfl,
          mfderiv_comp q ((he'.contMDiff.mdifferentiable (by simp)) _)
            (hflip q).differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, (hflip q).fderiv]
        exact (he'.bijective_mfderiv (-q)).comp (by
          exact ⟨fun a b h => neg_injective h, fun w => ⟨-w, neg_neg w⟩⟩)
    have hsign : ∀ x, 0 < deriv (fun t => -u t) x := by
      refine fun x => lt_of_le_of_ne (Monotone.deriv_nonneg ?_) ?_
      · rcases hu.contDiff.continuous.strictMono_of_inj hu.injective with h | h
        · have := h (show (0 : ℝ) < 0 + 1 by norm_num)
          rw [hud] at this
          norm_num at this
        · exact fun a b hab => neg_le_neg (h.antitone hab)
      · exact fun h => hu.deriv_ne_zero x (by simpa [deriv.fun_neg] using h.symm)
    rw [main _ hneg (he'.isOrientationPreserving_comp p hp' contDiff_neg fun q => by
        show 0 < LinearMap.det (fderiv ℝ (fun x : ℝ × ℝ => -x) q).toLinearMap
        rw [(hflip q).fderiv, det_of_apply_fst (a := -1) (by simp)]
        simp)
      (fun t => -u t) hu.contDiff.neg (fun x => by rw [hud]; push_cast; ring) hsign
      (fun t => by simp [hc', huγ'])]
    exact twistClass_congr o hneg he' (twist_comp_neg he' hneg n)

end Band

end Canon
