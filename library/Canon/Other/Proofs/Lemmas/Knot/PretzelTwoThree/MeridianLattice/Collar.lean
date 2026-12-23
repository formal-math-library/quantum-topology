import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.MeridianLattice.PolarChart
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.StraightChart
import Canon.Other.Proofs.Lemmas.Skein.Torus.SpaceEmbedding
import Canon.Other.Proofs.Skein.SkeinAlgebra.Map
import Canon.Other.Proofs.Skein.SkeinModule.Map

/-!
# The top levels of the model pretzel knot as a collar

The levels of the times between `16/100` and `20/100` form a thickened torus less the two sides in
the complement of the model knot. With the heights running towards the inner circle the straight
coordinates become positive, so the collar carries skeins of the thickened level to skeins of the
complement, and greater heights go to inner levels.

## Main definitions

* `Canon.PretzelTwoThree.collarTime`, `Canon.PretzelTwoThree.collarEmbedding`
* `Canon.PretzelTwoThree.collarClass`

## Main results

* `Canon.PretzelTwoThree.isOrientationPreserving_collarEmbedding`
* `Canon.PretzelTwoThree.tangentMap_collarEmbedding`
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff Topology

namespace Canon.PretzelTwoThree

open Skein.Torus (angleMap angleCover planeManifoldOrientation)
open Canon.Skein (thickeningOrientation)

private abbrev E := EuclideanSpace ℝ (Fin 3)

local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩

/-- The time of the height `t`. -/
def collarTime (t : ℝ) : ℝ := 18 / 100 - (2 * t - 1) / 50

lemma collarTime_mem {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    collarTime t ∈ Icc (3 / 20 : ℝ) (22 / 100) := by
  rw [collarTime]
  exact ⟨by linarith [ht.2], by linarith [ht.1]⟩

lemma collarTime_mem_Icc {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    collarTime t ∈ Icc (3 / 20 : ℝ) (9 / 20) :=
  ⟨(collarTime_mem ht).1, (collarTime_mem ht).2.trans (by norm_num)⟩

/-- The coordinates of the point of the sphere at a point of the torus and a height. -/
def collarVector (p : Torus × ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[√(1 - knotRadius (collarTime p.2) ^ 2) * (p.1.1 : ℂ).re,
    √(1 - knotRadius (collarTime p.2) ^ 2) * (p.1.1 : ℂ).im,
    knotRadius (collarTime p.2) * (p.1.2 : ℂ).re, knotRadius (collarTime p.2) * (p.1.2 : ℂ).im]

/-- The point of space at a point of the torus and a height. -/
def collarPoint (p : Torus × openUnitInterval) : E :=
  stereographicExtension (collarVector (p.1, (p.2 : ℝ)))

/-- The collar in angles in radians and a height. -/
def collarShell (n : ℤ) (p : (ℝ × ℝ) × ℝ) : E :=
  straightPoint n (p.1.1 / (2 * π), p.1.2 / (2 * π), collarTime p.2)

lemma collarVector_angleMap (v : ℝ × ℝ) (t : ℝ) :
    collarVector (angleMap 1 v, t) =
      torusVector (v.1 / (2 * π)) (v.2 / (2 * π)) (knotRadius (collarTime t)) := by
  simp [collarVector, torusVector, angleMap, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, mul_div_cancel₀]

lemma collarPoint_angleCover (n : ℤ) (p : (ℝ × ℝ) × openUnitInterval) :
    collarPoint (angleCover p) = collarShell n (p.1, (p.2 : ℝ)) := by
  rw [collarPoint, collarShell, straightPoint, levelShear_top (collarTime_mem p.2.2).2, torusPoint,
    ← collarVector_angleMap]
  rfl

lemma collarPoint_levelPoint (n : ℤ) (x : ℝ × ℝ) (t : openUnitInterval) :
    collarPoint (levelPoint x, t) = straightPoint n (x.1, x.2, collarTime t) := by
  rw [show (levelPoint x, t) = angleCover ((2 * π * x.1, 2 * π * x.2), t) from rfl,
    collarPoint_angleCover n, collarShell]
  simp [pi_ne_zero]

/-- Every point of the torus is at some angles. -/
lemma exists_levelPoint (z : Torus) : ∃ x, levelPoint x = z :=
  ⟨(Complex.arg z.1 / (2 * π), Complex.arg z.2 / (2 * π)), by
    rw [levelPoint, mul_div_cancel₀ _ two_pi_pos.ne', mul_div_cancel₀ _ two_pi_pos.ne']
    exact Prod.ext (by simp [angleMap, Circle.exp_arg]) (by simp [angleMap, Circle.exp_arg])⟩

/-- The collar on the two complex coordinates of the torus and the height. -/
def collarMap (q : ℂ × ℂ × ℝ) : E :=
  stereographicExtension !₂[√(1 - knotRadius (collarTime q.2.2) ^ 2) * q.1.re,
    √(1 - knotRadius (collarTime q.2.2) ^ 2) * q.1.im,
    knotRadius (collarTime q.2.2) * q.2.1.re, knotRadius (collarTime q.2.2) * q.2.1.im]

lemma contDiffAt_collarMap (x : ℝ × ℝ) (t : ℝ) :
    ContDiffAt ℝ ∞ collarMap
      (((levelPoint x).1 : ℂ), ((levelPoint x).2 : ℂ), t) := by
  refine (contDiffAt_stereographicExtension ?_).comp _ (contDiffAt_euclidean.2 fun i => ?_)
  · show collarVector (levelPoint x, t) 3 ≠ 1
    rw [levelPoint, collarVector_angleMap]
    exact torusVector_three_ne_one (knotRadius_sq_lt_one _)
  · have hr : ContDiff ℝ ∞ fun q : ℂ × ℂ × ℝ => knotRadius (collarTime q.2.2) :=
      contDiff_knotRadius.comp (by unfold collarTime; fun_prop)
    have hs : ContDiff ℝ ∞ fun q : ℂ × ℂ × ℝ => √(1 - knotRadius (collarTime q.2.2) ^ 2) :=
      (contDiff_const.sub (hr.pow 2)).sqrt fun q => (sub_pos.2 (knotRadius_sq_lt_one _)).ne'
    have a : ContDiff ℝ ∞ fun q : ℂ × ℂ × ℝ => q.1.re := Complex.reCLM.contDiff.comp contDiff_fst
    have b : ContDiff ℝ ∞ fun q : ℂ × ℂ × ℝ => q.1.im := Complex.imCLM.contDiff.comp contDiff_fst
    have c : ContDiff ℝ ∞ fun q : ℂ × ℂ × ℝ => q.2.1.re :=
      Complex.reCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)
    have d : ContDiff ℝ ∞ fun q : ℂ × ℂ × ℝ => q.2.1.im :=
      Complex.imCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)
    fin_cases i <;> simp <;> fun_prop

lemma contMDiff_collarPoint :
    ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) ∞ collarPoint := by
  have h1 : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ fun z : Torus => (z.1 : ℂ) :=
    contMDiff_coe_sphere.comp contMDiff_fst
  have h2 : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ fun z : Torus => (z.2 : ℂ) :=
    contMDiff_coe_sphere.comp contMDiff_snd
  have h : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ × ℂ × ℝ) ∞
      fun p : Torus × openUnitInterval => ((p.1.1 : ℂ), (p.1.2 : ℂ), (p.2 : ℝ)) :=
    (h1.comp contMDiff_fst).prodMk_space
      ((h2.comp contMDiff_fst).prodMk_space (contMDiff_subtype_val.comp contMDiff_snd))
  intro p
  obtain ⟨x, hx⟩ := exists_levelPoint p.1
  have hc := contDiffAt_collarMap x (p.2 : ℝ)
  rw [hx] at hc
  exact (ContMDiffAt.comp (g := collarMap) p hc.contMDiffAt (h p) :)

lemma contMDiff_collarShell (n : ℤ) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓡 3) ∞ (collarShell n) := by
  have h : ContDiff ℝ ∞ (collarShell n) := contDiff_straightPoint.comp (by
    unfold collarTime; fun_prop)
  exact h.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)

lemma fderiv_collarShell (n : ℤ) (p w : (ℝ × ℝ) × ℝ) :
    fderiv ℝ (collarShell n) p w = fderiv ℝ (straightPoint n)
      (p.1.1 / (2 * π), p.1.2 / (2 * π), collarTime p.2)
      (w.1.1 / (2 * π), w.1.2 / (2 * π), -w.2 / 25) := by
  have hl : HasDerivAt (fun t : ℝ => p + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p
  have hi : HasDerivAt (fun t : ℝ => ((p + t • w).1.1 / (2 * π), (p + t • w).1.2 / (2 * π),
      collarTime (p + t • w).2)) (w.1.1 / (2 * π), w.1.2 / (2 * π), -w.2 / 25) 0 := by
    have a : ∀ x y : ℝ, HasDerivAt (fun t : ℝ => x + t * y) y 0 := fun x y => by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const y).const_add x
    have h3 := ((((a p.2 w.2).const_mul 2).sub_const 1).div_const 50).const_sub (18 / 100)
    exact ((a _ _).div_const _).prodMk (((a _ _).div_const _).prodMk
      (h3.congr_deriv (by ring)))
  have hc : Differentiable ℝ (collarShell n) :=
    (contDiff_straightPoint.comp (by unfold collarTime; fun_prop :
      ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ =>
        ((p.1.1 / (2 * π), p.1.2 / (2 * π), collarTime p.2) : ℝ × ℝ × ℝ))).differentiable (by simp)
  exact ((hc p).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)).unique
    ((contDiff_straightPoint.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℝ) hi (by simp))

lemma differential_collarShell (n : ℤ) (p : (ℝ × ℝ) × ℝ) :
    differential (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓡 3) (collarShell n) p =
      fderiv ℝ (collarShell n) p := by
  rw [differential, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact mfderiv_eq_fderiv

lemma preservesOrientationAt_collarShell (n : ℤ) (v : ℝ × ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    PreservesOrientationAt (planeManifoldOrientation.prod ManifoldOrientation.real)
      (standardOrientation 3) (collarShell n) (v, t) := by
  show PreservesOrientation (differential (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓡 3) (collarShell n)
    (v, t)).toLinearMap (prodOrientation Skein.Torus.planeOrientation realOrientation)
      (euclideanOrientation 3)
  rw [differential_collarShell]
  refine Skein.Torus.preservesOrientation_of_det _ ?_
  simp only [ContinuousLinearMap.coe_coe, fderiv_collarShell]
  set x : ℝ × ℝ × ℝ := (v.1 / (2 * π), v.2 / (2 * π), collarTime t)
  set D := fderiv ℝ (straightPoint n) x
  have hneg := det_straightPoint_neg (n := n) (x := x) (collarTime_mem_Icc ht)
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three] at hneg
  simp [LinearMap.toMatrix_apply] at hneg
  have s : ∀ a b c : ℝ, D (a, b, c) = a • D (1, 0, 0) + b • D (0, 1, 0) + c • D (0, 0, 1) :=
    fun a b c => by
      rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
      simp
  rw [s (1 / (2 * π)), s (0 / (2 * π)) (1 / (2 * π)), s (0 / (2 * π)) (0 / (2 * π)) (-1 / 25),
    Matrix.det_fin_three]
  simp
  have hπ : 0 < (2 * π)⁻¹ * (2 * π)⁻¹ * (1 / 25) := by positivity
  simp only [D] at hneg ⊢
  generalize (fderiv ℝ (straightPoint n) x) (1, 0, 0) = a at *
  generalize (fderiv ℝ (straightPoint n) x) (0, 1, 0) = b at *
  generalize (fderiv ℝ (straightPoint n) x) (0, 0, 1) = c at *
  have := mul_neg_of_pos_of_neg hπ (sub_neg.2 hneg)
  rw [mul_inv] at this
  linear_combination this

/-- The collar preserves the orientation of the thickened torus. -/
theorem isOrientationPreserving_collarPoint :
    IsOrientationPreserving (thickeningOrientation Skein.Torus.orientation) (standardOrientation 3)
      collarPoint := by
  rintro ⟨z, h⟩
  obtain ⟨x, rfl⟩ := exists_levelPoint z
  refine PreservesOrientationAt.of_comp_right (f := angleCover)
    (x := ((2 * π * x.1, 2 * π * x.2), h)) (o := thickeningOrientation planeManifoldOrientation)
    (Skein.Torus.isOrientationPreserving_angleCover _) ?_
    (contMDiff_collarPoint.mdifferentiableAt (by simp))
    (Skein.Torus.contMDiff_angleCover.mdifferentiableAt (by simp))
  rw [show collarPoint ∘ angleCover = collarShell 0 ∘ Prod.map id Subtype.val from
    funext (collarPoint_angleCover 0)]
  refine PreservesOrientationAt.comp (preservesOrientationAt_collarShell 0 _ h.2) ?_
    ((contMDiff_collarShell 0).mdifferentiableAt (by simp))
    ((contMDiff_id.prodMap contMDiff_subtype_val).mdifferentiableAt (n := ∞) (by simp))
  exact (isOrientationPreserving_id planeManifoldOrientation).prodMap
    (ManifoldOrientation.isOrientationPreserving_restrict ManifoldOrientation.real openUnitInterval)
    mdifferentiable_id (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp)) _

variable (n : ℤ)

/-- The thickened level in the complement of the model knot. -/
def collarEmbedding (p : levelTorus × openUnitInterval) : (modelKnot n).sphereComplement :=
  ⟨toSphereThree (collarPoint (p.1.1, p.2)), fun ⟨q, hq, he⟩ => by
    obtain ⟨x, hx⟩ := exists_levelPoint p.1.1
    rw [← hx, collarPoint_levelPoint n] at he
    exact straightPoint_notMem (c := fun _ : ℝ => (x.1, x.2, collarTime p.2)) (t := 0)
      (fun _ => levelPoint_mem_levelTorus.1 (hx ▸ p.1.2)) (collarTime_mem_Icc p.2.2)
      (toSphereThree_injective he ▸ hq)⟩

theorem contMDiff_collarEmbedding :
    ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) ∞ (collarEmbedding n) := fun p =>
  (ContMDiffWithinAt.subtypeVal_comp_iff _ _ univ p).1
    ((contMDiff_toSphereThree.comp
      (contMDiff_collarPoint.comp (contMDiff_subtype_val.prodMap contMDiff_id))) p)

theorem injective_collarEmbedding : Injective (collarEmbedding n) := by
  rintro ⟨⟨z, hz⟩, s⟩ ⟨⟨z', hz'⟩, s'⟩ h
  obtain ⟨x, rfl⟩ := exists_levelPoint z
  obtain ⟨y, rfl⟩ := exists_levelPoint z'
  have e := toSphereThree_injective (congrArg Subtype.val h)
  rw [collarPoint_levelPoint n, collarPoint_levelPoint n] at e
  obtain ⟨hθ, k, l, hk, hl⟩ := eq_of_straightPoint_eq (x := (x.1, x.2, collarTime s))
    (y := (y.1, y.2, collarTime s')) (collarTime_mem_Icc s.2) (collarTime_mem_Icc s'.2) e
  simp only [collarTime] at hθ
  exact Prod.ext (Subtype.ext (levelPoint_eq_iff.2 ⟨k, l, Prod.ext hk hl⟩))
    (Subtype.ext (by linarith))

theorem isOrientationPreserving_collarEmbedding :
    IsOrientationPreserving (thickeningOrientation levelOrientation)
      (modelKnot n).complementOrientation (collarEmbedding n) := fun p => by
  have hi : IsOrientationPreserving (thickeningOrientation levelOrientation)
      (thickeningOrientation Skein.Torus.orientation)
      (Prod.map Subtype.val id : levelTorus × openUnitInterval → Torus × openUnitInterval) :=
    (ManifoldOrientation.isOrientationPreserving_restrict _ _).prodMap
      (isOrientationPreserving_id _)
      (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp)) mdifferentiable_id
  have hm : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) ∞
      (Prod.map Subtype.val id : levelTorus × openUnitInterval → Torus × openUnitInterval) :=
    contMDiff_subtype_val.prodMap contMDiff_id
  have hc : PreservesOrientationAt (thickeningOrientation levelOrientation) (standardOrientation 3)
      (collarPoint ∘ Prod.map (Subtype.val : levelTorus → Torus) id) p :=
    PreservesOrientationAt.comp (isOrientationPreserving_collarPoint _) (hi p)
      (contMDiff_collarPoint.mdifferentiableAt (by simp)) (hm.mdifferentiableAt (by simp))
  exact PreservesOrientationAt.of_comp_left (g := Subtype.val)
    (ManifoldOrientation.isOrientationPreserving_restrict _ _ _)
    ((preservesOrientationAt_toSphereThree _).comp hc
      (contMDiff_toSphereThree.mdifferentiableAt (by simp))
      ((contMDiff_collarPoint.comp hm).mdifferentiableAt (by simp)))
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    ((contMDiff_collarEmbedding n).mdifferentiableAt (by simp))

/-- A vertical vector of the collar is a multiple of the straight field. -/
theorem tangentMap_collarEmbedding {x : ℝ × ℝ} {z : levelTorus} (hz : (z : Torus) = levelPoint x)
    (h : openUnitInterval) (a : ℝ) :
    tangentMap (𝓡 3) (𝓡 3) Subtype.val
        (tangentMap (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) (collarEmbedding n)
          ⟨(z, h), ((0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)), a)⟩) =
      tangentMap (𝓡 3) (𝓡 3) toSphereThree (Skein.spaceFramedPoint
        (straightPoint n (x.1, x.2, collarTime h))
        ((-a / 25) • straightField n (x.1, x.2, collarTime h))) := by
  set M : levelTorus × openUnitInterval → Torus × openUnitInterval := Prod.map Subtype.val id
  have hm : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) ∞ M :=
    contMDiff_subtype_val.prodMap contMDiff_id
  rw [← tangentMap_comp_at _ ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      ((contMDiff_collarEmbedding n).mdifferentiableAt (by simp)),
    show (Subtype.val ∘ collarEmbedding n) = toSphereThree ∘ (collarPoint ∘ M) from rfl,
    tangentMap_comp_at _ (contMDiff_toSphereThree.mdifferentiableAt (by simp))
      ((contMDiff_collarPoint.comp hm).mdifferentiableAt (by simp))]
  refine congrArg (tangentMap (𝓡 3) (𝓡 3) toSphereThree) (Bundle.TotalSpace.ext
    (by rw [← collarPoint_levelPoint n, ← hz]; rfl) (heq_of_eq ?_))
  show mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) (collarPoint ∘ M) (z, h) _ = _
  rw [mfderiv_comp_apply _ (contMDiff_collarPoint.mdifferentiableAt (by simp))
    (hm.mdifferentiableAt (by simp))]
  rw [show mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) M (z, h)
      ((0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)), a) =
      ((0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)), a) by
    rw [show M = Prod.map Subtype.val id from rfl,
      mfderiv_prodMap ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
        mdifferentiableAt_id, mfderiv_id]
    exact Prod.ext (mfderiv ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) Subtype.val z).map_zero rfl]
  set v : ℝ × ℝ := (2 * π * x.1, 2 * π * x.2)
  have e1 := mfderiv_comp_apply (g := collarPoint) (f := angleCover) (v, h)
    (contMDiff_collarPoint.mdifferentiableAt (by simp))
    (Skein.Torus.contMDiff_angleCover.mdifferentiableAt (by simp)) ((0 : ℝ × ℝ), a)
  rw [show collarPoint ∘ angleCover = collarShell n ∘ Prod.map id Subtype.val from
    funext (collarPoint_angleCover n)] at e1
  have hval : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : openUnitInterval → ℝ) h :=
    (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  have hid : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) id v := mdifferentiableAt_id
  have e0 := mfderiv_comp_apply (g := collarShell n) (f := Prod.map id Subtype.val) (v, h)
    ((contMDiff_collarShell n).mdifferentiableAt (by simp)) (hid.prodMap hval)
    ((0 : ℝ × ℝ), a)
  replace e1 := e0.symm.trans e1
  have e2 : mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) angleCover (v, h)
      ((0 : ℝ × ℝ), a) =
      ((0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)), a) := by
    rw [show angleCover = Prod.map (angleMap 1) id from rfl,
      mfderiv_prodMap ((Skein.Torus.contMDiff_angleMap 1).mdifferentiableAt (by simp))
        mdifferentiableAt_id, mfderiv_id]
    exact Prod.ext (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (angleMap 1) v).map_zero rfl
  have e3 : mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ))
      (Prod.map id (Subtype.val : openUnitInterval → ℝ)) (v, h) ((0 : ℝ × ℝ), a) =
      ((0 : ℝ × ℝ), a) := by
    rw [mfderiv_prodMap hid hval, mfderiv_id, Skein.Torus.differential_height]
    rfl
  rw [e2, e3] at e1
  rw [show M (z, h) = angleCover (v, h) from Prod.ext hz rfl]
  refine e1.symm.trans ?_
  show differential (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓡 3) (collarShell n) (v, (h : ℝ)) ((0, 0), a) = _
  rw [differential_collarShell, fderiv_collarShell]
  simp only [v, mul_div_cancel_left₀ _ two_pi_pos.ne', zero_div]
  rw [straightField, ← map_smul, Prod.smul_mk, Prod.smul_mk, smul_eq_mul, smul_eq_mul, mul_zero,
    mul_one]
  rfl

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The skein of the complement of a skein of the level, placed in the collar. -/
def collarClass :
    SkeinAlgebra levelOrientation R A →ₗ[R]
      SkeinModule (modelKnot n).complementOrientation R A :=
  SkeinModule.map R A (contMDiff_collarEmbedding n) (injective_collarEmbedding n)
    (isOrientationPreserving_collarEmbedding n)

variable {R A}

theorem collarClass_mk
    (L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (levelTorus × openUnitInterval)) :
    collarClass n R A (SkeinAlgebra.mk _ _ _ L) =
      SkeinModule.mk (modelKnot n).complementOrientation R A
        (L.map (contMDiff_collarEmbedding n) (injective_collarEmbedding n)
          (isOrientationPreserving_collarEmbedding n).injective_mfderiv) :=
  SkeinModule.map_mk _ _ _ L

end Canon.PretzelTwoThree

end
