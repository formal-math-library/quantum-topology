import Canon.Other.Proofs.Lemmas.Manifold.OpensVal
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Skein.Torus.AngleLink
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Polar coordinates on a level of the model pretzel knot

A level of the model knot is a torus, with the angle `u` along the inner circle and `w` around it,
less the two sides at `(3/4, 1/4)` and `(1/4, 3/4)`. Polar coordinates in the plane, with `-u` as
the angle and `w = s / (s + 3)` at the squared radius `s`, map the plane less `0`, `(0, 1)` and
`(0, -3)` into it: the origin goes to the end `w = 0` and the other two points to the sides.

## Main definitions

* `Canon.PretzelTwoThree.levelTorus`: the torus less the sides, oriented by `(u, w)`.
* `Canon.PretzelTwoThree.polarPlane`, `Canon.PretzelTwoThree.polarEmbedding`

## Main results

* `Canon.PretzelTwoThree.isOrientationPreserving_polarEmbedding`
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff Topology

namespace Canon.PretzelTwoThree

open Skein.Torus (angleMap planeManifoldOrientation planeOrientation)

/-- The point of the torus at the angles `u` and `w` in turns. -/
def levelPoint (x : ℝ × ℝ) : Torus := angleMap 1 (2 * π * x.1, 2 * π * x.2)

lemma contMDiff_levelPoint : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) ∞ levelPoint :=
  (Skein.Torus.contMDiff_angleMap 1).comp
    ((contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)).contMDiff

lemma levelPoint_eq_iff {x y : ℝ × ℝ} :
    levelPoint x = levelPoint y ↔ ∃ k l : ℤ, x = y + ((k : ℝ), (l : ℝ)) := by
  rw [levelPoint, levelPoint, Skein.Torus.angleMap_one_eq_iff]
  refine ⟨fun ⟨⟨k, hk⟩, l, hl⟩ => ⟨k, l, Prod.ext ?_ ?_⟩, fun ⟨k, l, h⟩ => ?_⟩
  · refine mul_left_cancel₀ two_pi_pos.ne' ?_
    simp only [Prod.fst_add] at hk ⊢
    linear_combination hk
  · refine mul_left_cancel₀ two_pi_pos.ne' ?_
    simp only [Prod.snd_add] at hl ⊢
    linear_combination hl
  · subst h
    exact ⟨⟨k, by simp only [Prod.fst_add]; ring⟩, l, by simp only [Prod.snd_add]; ring⟩

/-- The torus less the two sides. -/
def levelTorus : TopologicalSpace.Opens Torus :=
  ⟨{levelPoint (3 / 4, 1 / 4), levelPoint (1 / 4, 3 / 4)}ᶜ,
    (toFinite _).isClosed.isOpen_compl⟩

lemma mem_levelTorus {z : Torus} :
    z ∈ levelTorus ↔ z ≠ levelPoint (3 / 4, 1 / 4) ∧ z ≠ levelPoint (1 / 4, 3 / 4) := by
  show z ∈ ({levelPoint (3 / 4, 1 / 4), levelPoint (1 / 4, 3 / 4)}ᶜ : Set Torus) ↔ _
  simp

lemma levelPoint_mem_levelTorus {x : ℝ × ℝ} :
    levelPoint x ∈ levelTorus ↔ ∀ k l : ℤ, x ≠ (3 / 4 + (k : ℝ), 1 / 4 + (l : ℝ)) ∧
      x ≠ (1 / 4 + (k : ℝ), 3 / 4 + (l : ℝ)) := by
  simp only [mem_levelTorus, Ne, levelPoint_eq_iff, Prod.mk_add_mk]
  exact ⟨fun h k l => ⟨fun e => h.1 ⟨k, l, e⟩, fun e => h.2 ⟨k, l, e⟩⟩,
    fun h => ⟨fun ⟨k, l, e⟩ => (h k l).1 e, fun ⟨k, l, e⟩ => (h k l).2 e⟩⟩

/-- The level is oriented by the angle along the inner circle, then the one around it. -/
def levelOrientation : ManifoldOrientation ((𝓡 1).prod (𝓡 1)) levelTorus :=
  Skein.Torus.orientation.restrict levelTorus

/-- The angle around the inner circle at the squared radius `s`. -/
def radialAngle (s : ℝ) : ℝ := s / (s + 3)

lemma radialAngle_mem {s : ℝ} (hs : 0 < s) : radialAngle s ∈ Ioo (0 : ℝ) 1 :=
  ⟨div_pos hs (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

lemma hasDerivAt_radialAngle {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt radialAngle (3 / (s + 3) ^ 2) s :=
  ((hasDerivAt_id' s).div ((hasDerivAt_id' s).add_const 3) (by linarith)).congr_deriv (by ring)

lemma contDiffAt_radialAngle {s : ℝ} (hs : 0 ≤ s) : ContDiffAt ℝ ∞ radialAngle s :=
  contDiffAt_id.div (contDiffAt_id.add contDiffAt_const) (by linarith)

lemma radialAngle_injective {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : radialAngle s = radialAngle t) : s = t := by
  rw [radialAngle, radialAngle, div_eq_div_iff (by linarith) (by linarith)] at h
  linarith

/-- The plane less `0`, `(0, 1)` and `(0, -3)`. -/
def polarPlane : TopologicalSpace.Opens (ℝ × ℝ) :=
  ⟨{(0, 0), (0, 1), (0, -3)}ᶜ, (toFinite _).isClosed.isOpen_compl⟩

lemma mem_polarPlane {p : ℝ × ℝ} :
    p ∈ polarPlane ↔ p ≠ (0, 0) ∧ p ≠ (0, 1) ∧ p ≠ (0, -3) := by
  show p ∈ ({(0, 0), (0, 1), (0, -3)}ᶜ : Set (ℝ × ℝ)) ↔ _
  simp

/-- The two angles in turns of a point of the plane. -/
def polarAngles (p : ℝ × ℝ) : ℝ × ℝ :=
  (-Complex.arg (Complex.equivRealProdCLM.symm p) / (2 * π), radialAngle (p.1 ^ 2 + p.2 ^ 2))

/-- The point of the torus at the polar coordinates of a point of the plane. -/
def polarTorus (p : ℝ × ℝ) : Torus := levelPoint (polarAngles p)

lemma normSq_symm (p : ℝ × ℝ) :
    ‖Complex.equivRealProdCLM.symm p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

lemma symm_ne_zero {p : ℝ × ℝ} (hp : p ≠ (0, 0)) : Complex.equivRealProdCLM.symm p ≠ 0 :=
  fun h => hp (Complex.equivRealProdCLM.symm.injective (h.trans (map_zero _).symm))

lemma sq_add_sq_pos {p : ℝ × ℝ} (hp : p ≠ (0, 0)) : 0 < p.1 ^ 2 + p.2 ^ 2 := by
  rw [← normSq_symm]
  exact pow_pos (norm_pos_iff.2 (symm_ne_zero hp)) 2

/-- Points with the same angles are equal. -/
lemma eq_of_polarTorus_eq {p q : ℝ × ℝ} (hp : p ≠ (0, 0)) (hq : q ≠ (0, 0))
    (h : polarTorus p = polarTorus q) : p = q := by
  obtain ⟨k, l, e⟩ := levelPoint_eq_iff.1 h
  have e₁ := congrArg Prod.fst e
  have e₂ := congrArg Prod.snd e
  simp only [polarAngles, Prod.fst_add, Prod.snd_add] at e₁ e₂
  have hl : l = 0 := by
    obtain ⟨a, b⟩ := radialAngle_mem (sq_add_sq_pos hp)
    obtain ⟨c, d⟩ := radialAngle_mem (sq_add_sq_pos hq)
    have : -1 < l ∧ l < 1 := ⟨by exact_mod_cast (show (-1 : ℝ) < l by linarith),
      by exact_mod_cast (show (l : ℝ) < 1 by linarith)⟩
    omega
  rw [hl, Int.cast_zero, add_zero] at e₂
  have hk : k = 0 := by
    obtain ⟨a, b⟩ := Complex.arg_mem_Ioc (Complex.equivRealProdCLM.symm p)
    obtain ⟨c, d⟩ := Complex.arg_mem_Ioc (Complex.equivRealProdCLM.symm q)
    have e' : Complex.arg (Complex.equivRealProdCLM.symm q) -
        Complex.arg (Complex.equivRealProdCLM.symm p) = k * (2 * π) := by
      field_simp at e₁
      linarith
    have h₁ : (-1 : ℝ) < k := by nlinarith [two_pi_pos]
    have h₂ : (k : ℝ) < 1 := by nlinarith [two_pi_pos]
    have : -1 < k ∧ k < 1 := ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
    omega
  rw [hk, Int.cast_zero, add_zero] at e₁
  refine Complex.equivRealProdCLM.symm.injective (Complex.ext_norm_arg ?_ ?_)
  · refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [normSq_symm, normSq_symm]
    exact radialAngle_injective (sq_add_sq_pos hp).le (sq_add_sq_pos hq).le e₂
  · field_simp at e₁
    linarith

/-- The angle of a point on the positive or negative second axis. -/
lemma arg_symm_axis {y : ℝ} (hy : y ≠ 0) :
    Complex.arg (Complex.equivRealProdCLM.symm (0, y)) = if 0 < y then π / 2 else -(π / 2) := by
  have e : Complex.equivRealProdCLM.symm ((0 : ℝ), y) = (y : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [e]
  split_ifs with h
  · rw [Complex.arg_real_mul _ h, Complex.arg_I]
  · rw [show (y : ℂ) * Complex.I = ((-y : ℝ) : ℂ) * -Complex.I by push_cast; ring,
      Complex.arg_real_mul _ (neg_pos.2 (lt_of_le_of_ne (not_lt.1 h) hy)), Complex.arg_neg_I]

lemma polarTorus_one : polarTorus (0, 1) = levelPoint (3 / 4, 1 / 4) :=
  levelPoint_eq_iff.2 ⟨-1, 0, by
    rw [polarAngles, arg_symm_axis one_ne_zero, if_pos one_pos, radialAngle, Prod.mk_add_mk]
    refine Prod.ext ?_ ?_ <;> simp only <;> push_cast <;> field_simp <;> norm_num⟩

lemma polarTorus_neg_three : polarTorus (0, -3) = levelPoint (1 / 4, 3 / 4) :=
  levelPoint_eq_iff.2 ⟨0, 0, by
    rw [polarAngles, arg_symm_axis (by norm_num : (-3 : ℝ) ≠ 0), if_neg (by norm_num), radialAngle,
      Prod.mk_add_mk]
    refine Prod.ext ?_ ?_ <;> simp only <;> push_cast <;> field_simp <;> norm_num⟩

lemma polarTorus_mem {p : ℝ × ℝ} (hp : p ∈ polarPlane) : polarTorus p ∈ levelTorus := by
  obtain ⟨h₀, h₁, h₂⟩ := mem_polarPlane.1 hp
  rw [mem_levelTorus, ← polarTorus_one, ← polarTorus_neg_three]
  exact ⟨fun e => h₁ (eq_of_polarTorus_eq h₀ (by simp) e),
    fun e => h₂ (eq_of_polarTorus_eq h₀ (by simp) e)⟩

/-- Off the origin the polar coordinates form a smooth positive map. -/
theorem polarTorus_spec {p₀ : ℝ × ℝ} (hp : p₀ ≠ (0, 0)) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) ∞ polarTorus p₀ ∧
      PreservesOrientationAt planeManifoldOrientation Skein.Torus.orientation polarTorus p₀ := by
  set E := Complex.equivRealProdCLM.symm
  set z₀ := E p₀ with hz₀
  have hz : z₀ ≠ 0 := symm_ne_zero hp
  set a := Complex.arg z₀
  let C : ℝ × ℝ → ℂ := fun p => Complex.log (E p * z₀⁻¹)
  let q : ℝ × ℝ → ℝ × ℝ := fun p => (-(a + (C p).im), 2 * π * radialAngle (p.1 ^ 2 + p.2 ^ 2))
  have hs : 0 < p₀.1 ^ 2 + p₀.2 ^ 2 := sq_add_sq_pos hp
  have h1 : E p₀ * z₀⁻¹ ∈ Complex.slitPlane := by simp [← hz₀, hz]
  have hq : ContDiffAt ℝ ∞ q p₀ :=
    ((contDiffAt_const.add (Complex.imCLM.contDiff.contDiffAt.comp p₀
      (((Complex.contDiffAt_log h1).restrict_scalars ℝ).comp p₀
        (E.contDiff.contDiffAt.mul contDiffAt_const)))).neg).prodMk
      (contDiffAt_const.mul ((contDiffAt_radialAngle hs.le).comp p₀
        ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).contDiffAt))
  have heq : polarTorus =ᶠ[𝓝 p₀] angleMap 1 ∘ q := by
    filter_upwards [(E.continuous.mul continuous_const).continuousAt.preimage_mem_nhds
      (Complex.isOpen_slitPlane.mem_nhds h1)] with p (hps : E p * z₀⁻¹ ∈ Complex.slitPlane)
    have hne : E p * z₀⁻¹ ≠ 0 := Complex.slitPlane_ne_zero hps
    have hang : Circle.exp (a + Complex.arg (E p * z₀⁻¹)) = Circle.exp (Complex.arg (E p)) := by
      rw [← Real.Angle.toCircle_coe, ← Real.Angle.toCircle_coe, Real.Angle.coe_add,
        ← Complex.arg_mul_coe_angle hz hne]
      congr 3
      field_simp
    refine Prod.ext ?_ ?_
    · simp only [polarTorus, levelPoint, polarAngles, angleMap, comp_apply, q, C, Complex.log_im,
        Prod.fst_one, one_mul]
      rw [Circle.exp_neg, hang, ← Circle.exp_neg]
      congr 1
      field_simp
      rfl
    · simp [polarTorus, levelPoint, polarAngles, angleMap, q]
  refine ⟨((Skein.Torus.contMDiff_angleMap 1).contMDiffAt.comp p₀
    (contMDiffAt_iff_contDiffAt.2 hq)).congr_of_eventuallyEq heq, ?_⟩
  refine ((?_ : PreservesOrientationAt planeManifoldOrientation Skein.Torus.orientation
    (angleMap 1 ∘ q) p₀)).congr heq
  refine PreservesOrientationAt.comp (o' := planeManifoldOrientation)
    (Skein.Torus.isOrientationPreserving_angleMap (q p₀)) ?_
    ((Skein.Torus.contMDiff_angleMap 1).mdifferentiableAt (by simp))
    (hq.contMDiffAt.mdifferentiableAt (by simp))
  have hC : HasFDerivAt C ((z₀⁻¹ • ContinuousLinearMap.id ℝ ℂ).comp (E : ℝ × ℝ →L[ℝ] ℂ)) p₀ := by
    have h := ((Complex.hasStrictFDerivAt_log_real h1).hasFDerivAt).comp p₀
      (E.hasFDerivAt.mul_const z₀⁻¹)
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [← hz₀, hz]
  have hqd := ((Complex.imCLM.hasFDerivAt.comp p₀ hC).const_add a).neg.prodMk
    (((hasDerivAt_radialAngle hs.le).comp_hasFDerivAt p₀
      (((hasDerivAt_pow 2 p₀.1).comp_hasFDerivAt p₀ hasFDerivAt_fst).fun_add
        ((hasDerivAt_pow 2 p₀.2).comp_hasFDerivAt p₀ hasFDerivAt_snd))).const_mul (2 * π))
  show PreservesOrientation (differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) q p₀).toLinearMap
    planeOrientation planeOrientation
  rw [differential, mfderiv_eq_fderiv]
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  rw [HasFDerivAt.fderiv (f := q) hqd, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, E, z₀, Complex.normSq_apply]
  have h3 : 0 < p₀.1 ^ 2 + p₀.2 ^ 2 + 3 := by linarith
  have hn : 0 < p₀.1 * p₀.1 + p₀.2 * p₀.2 := by nlinarith
  field_simp
  nlinarith [mul_pos pi_pos hn]

/-- Off the cut the two angles depend smoothly on the point. -/
lemma contDiffAt_polarAngles {p : ℝ × ℝ}
    (h : Complex.equivRealProdCLM.symm p ∈ Complex.slitPlane) : ContDiffAt ℝ ∞ polarAngles p := by
  have ha : ContDiffAt ℝ ∞ (fun p => Complex.arg (Complex.equivRealProdCLM.symm p)) p := by
    simpa [comp_def, Complex.log_im] using Complex.imCLM.contDiff.contDiffAt.comp p
      (((Complex.contDiffAt_log h).restrict_scalars ℝ).comp p
        Complex.equivRealProdCLM.symm.contDiff.contDiffAt)
  exact (ha.neg.div_const _).prodMk
    (ContDiffAt.comp (g := radialAngle) (f := fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) p
      (contDiffAt_radialAngle (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).contDiffAt)

/-- Off the cut the derivative of the two angles kills no vector. -/
lemma injective_fderiv_polarAngles {p : ℝ × ℝ}
    (h : Complex.equivRealProdCLM.symm p ∈ Complex.slitPlane) :
    Injective (fderiv ℝ polarAngles p) := by
  have hp := polarTorus_spec (p₀ := p) fun e => Complex.slitPlane_ne_zero h
    (by rw [e]; exact map_zero _)
  refine (injective_iff_map_eq_zero _).2 fun v hv =>
    (PreservesOrientation.bijective hp.2).injective (Eq.trans ?_ (map_zero _).symm)
  show mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (levelPoint ∘ polarAngles) p v = 0
  refine (mfderiv_comp_apply p (contMDiff_levelPoint.mdifferentiableAt (by simp))
    ((contDiffAt_polarAngles h).contMDiffAt.mdifferentiableAt (by simp)) v).trans ?_
  rw [show mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) polarAngles p v = 0 by
    rw [mfderiv_eq_fderiv]; exact hv]
  exact map_zero _

/-- The polar coordinates as a map into the level. -/
def polarEmbedding (p : polarPlane) : levelTorus := ⟨polarTorus p, polarTorus_mem p.2⟩

theorem contMDiff_polarEmbedding :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) ∞ polarEmbedding := fun p =>
  (ContMDiffAt.subtypeVal_comp_iff levelTorus _ p).1
    ((polarTorus_spec (mem_polarPlane.1 p.2).1).1.comp p contMDiff_subtype_val.contMDiffAt)

theorem injective_polarEmbedding : Injective polarEmbedding := fun p q h =>
  Subtype.ext (eq_of_polarTorus_eq (mem_polarPlane.1 p.2).1 (mem_polarPlane.1 q.2).1
    (congrArg Subtype.val h))

theorem isOrientationPreserving_polarEmbedding :
    IsOrientationPreserving (planeManifoldOrientation.restrict polarPlane) levelOrientation
      polarEmbedding := fun p => by
  obtain ⟨hs, ho⟩ := polarTorus_spec (mem_polarPlane.1 p.2).1
  refine PreservesOrientationAt.of_comp_left (g := Subtype.val)
    (ManifoldOrientation.isOrientationPreserving_restrict _ _ _)
    (ho.comp (ManifoldOrientation.isOrientationPreserving_restrict planeManifoldOrientation
      polarPlane p) (hs.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)))
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    (contMDiff_polarEmbedding.mdifferentiableAt (by simp))

end Canon.PretzelTwoThree

end
