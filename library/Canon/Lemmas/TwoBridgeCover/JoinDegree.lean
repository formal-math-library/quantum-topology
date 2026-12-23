/-
The degree of the join of a power of the pillowcase map.
-/
import Canon.Lemmas.TwoBridgeCover.JoinMap
import Canon.Lemmas.Manifold3.ComplexSphere.Homology
import Canon.Lemmas.SingularHomology.RelativeFunctor

/-!
# The degree of the covering of the sphere along a two-bridge plat

In suitable coordinates the join of the pillowcase map is homotopic to the power map of exponent
two after an exchange of real coordinates, and raising the second circle to the power `n` is the
power map of exponent `n`.  So the join of `(v, u) ↦ pillow (v, u ^ n)` multiplies the third
homology by a number that is not zero.

## Main results

* `Knot.TwoBridgeCover.exists_degree_joinMap_pillow`
-/

open Metric Set Topology Function CategoryTheory AlgebraicTopology
open scoped ComplexConjugate Real
open Manifold3

noncomputable section

namespace Knot.TwoBridgeCover

/-- The unit sphere of `ℂ²`. -/
private abbrev 𝕊 : Type := ↥(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)

/-- The unit sphere of `ℝ⁴`. -/
private abbrev 𝕊₃ : Type := ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- The action of a self-map of the sphere of `ℂ²` on the third integral homology. -/
abbrev homologyThree (f : C(𝕊, 𝕊)) :
    (singularChainComplexB ℤ 𝕊).homology 3 →ₗ[ℤ] (singularChainComplexB ℤ 𝕊).homology 3 :=
  (HomologicalComplex.homologyMap (singularChainMap ℤ f) 3).hom

/-- Homotopic self-maps of the sphere agree on the third homology. -/
theorem homologyMap_three_eq_of_homotopic {f g : C(𝕊, 𝕊)} (h : f.Homotopic g) :
    homologyThree f = homologyThree g :=
  congrArg ModuleCat.Hom.hom (singularHomologyFunctor_map_eq_of_homotopic
    (ModuleCat.of ℤ (ULift.{0} ℤ)) 3 (f := TopCat.ofHom f) (g := TopCat.ofHom g) h)

/-- The action of a composite on the third homology is the composite of the actions. -/
theorem homologyMap_three_comp (g f : C(𝕊, 𝕊))
    (c : (singularChainComplexB ℤ 𝕊).homology 3) :
    homologyThree (g.comp f) c = homologyThree g (homologyThree f c) := by
  show (HomologicalComplex.homologyMap (singularChainMap ℤ (g.comp f)) 3).hom c = _
  rw [singularChainMap_comp, HomologicalComplex.homologyMap_comp]
  rfl

/-- The squared lengths of the two pairs of coordinates of a point of the sphere add up to one. -/
theorem norm_sq_add_pairs (x : 𝕊₃) :
    ‖(⟨x.1 0, x.1 1⟩ : ℂ)‖ ^ 2 + ‖(⟨x.1 2, x.1 3⟩ : ℂ)‖ ^ 2 = 1 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_mk, Complex.normSq_mk]
  linarith [sum_sq_eq_one x]

/-- The sphere of `ℝ⁴` as the sphere of `ℂ²`, by `x ↦ (x₀ + i x₁, x₂ + i x₃)`. -/
def toComplexSphere : 𝕊₃ ≃ₜ 𝕊 where
  toFun x := ComplexSphere.mk ⟨x.1 0, x.1 1⟩ ⟨x.1 2, x.1 3⟩ (norm_sq_add_pairs x)
  invFun y := ⟨!₂[(y.1 0).re, (y.1 0).im, (y.1 1).re, (y.1 1).im], mem_sphere_four (by
    have h := ComplexSphere.norm_sq_add y
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at h
    linarith)⟩
  left_inv x := Subtype.ext (by ext i; fin_cases i <;> simp)
  right_inv y := by apply ComplexSphere.ext <;> apply Complex.ext <;> simp
  continuous_toFun := continuous_sphere_mk
    (continuous_complex_mk (by fun_prop) (by fun_prop))
    (continuous_complex_mk (by fun_prop) (by fun_prop)) norm_sq_add_pairs
  continuous_invFun := by
    have h : ∀ i, Continuous fun y : 𝕊 => (y : EuclideanSpace ℂ (Fin 2)) i := continuous_coord_apply
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i
    · exact Complex.continuous_re.comp (h 0)
    · exact Complex.continuous_im.comp (h 0)
    · exact Complex.continuous_re.comp (h 1)
    · exact Complex.continuous_im.comp (h 1)

/-- The squared lengths are kept by the exchange of the real coordinates and by its inverse. -/
theorem norm_sq_add_mixed (y : 𝕊) :
    ‖(⟨(y.1 0).re, (y.1 1).re⟩ : ℂ)‖ ^ 2 + ‖(⟨(y.1 1).im, (y.1 0).im⟩ : ℂ)‖ ^ 2 = 1 ∧
      ‖(⟨(y.1 0).re, (y.1 1).im⟩ : ℂ)‖ ^ 2 + ‖(⟨(y.1 0).im, (y.1 1).re⟩ : ℂ)‖ ^ 2 = 1 := by
  have h := ComplexSphere.norm_sq_add y
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at h
  simp only [Complex.sq_norm, Complex.normSq_mk]
  constructor <;> linarith

/-- The exchange `(z, w) ↦ (re z + i re w, im w + i im z)` of the real coordinates. -/
def mixCoords : 𝕊 ≃ₜ 𝕊 where
  toFun y := ComplexSphere.mk ⟨(y.1 0).re, (y.1 1).re⟩ ⟨(y.1 1).im, (y.1 0).im⟩
    (norm_sq_add_mixed y).1
  invFun y := ComplexSphere.mk ⟨(y.1 0).re, (y.1 1).im⟩ ⟨(y.1 0).im, (y.1 1).re⟩
    (norm_sq_add_mixed y).2
  left_inv y := by apply ComplexSphere.ext <;> apply Complex.ext <;> simp
  right_inv y := by apply ComplexSphere.ext <;> apply Complex.ext <;> simp
  continuous_toFun := by
    have h : ∀ i, Continuous fun y : 𝕊 => (y : EuclideanSpace ℂ (Fin 2)) i := continuous_coord_apply
    exact continuous_sphere_mk
      (continuous_complex_mk (Complex.continuous_re.comp (h 0)) (Complex.continuous_re.comp (h 1)))
      (continuous_complex_mk (Complex.continuous_im.comp (h 1)) (Complex.continuous_im.comp (h 0)))
      fun y => (norm_sq_add_mixed y).1
  continuous_invFun := by
    have h : ∀ i, Continuous fun y : 𝕊 => (y : EuclideanSpace ℂ (Fin 2)) i := continuous_coord_apply
    exact continuous_sphere_mk
      (continuous_complex_mk (Complex.continuous_re.comp (h 0)) (Complex.continuous_im.comp (h 1)))
      (continuous_complex_mk (Complex.continuous_im.comp (h 0)) (Complex.continuous_re.comp (h 1)))
      fun y => (norm_sq_add_mixed y).2

/-- In complex coordinates the join of the pillowcase map is homotopic to the power map of
exponent two after the exchange of coordinates. -/
theorem homotopic_join_pillow :
    ((toComplexSphere : C(𝕊₃, 𝕊)).comp (joinMap (pillowMap (ContinuousMap.id _)))).Homotopic
      ((ComplexSphere.powerMap 2).comp (mixCoords : C(𝕊, 𝕊))) := by
  refine homotopic_of_forall_ne_neg _ _ fun x h => ?_
  set z := (x : EuclideanSpace ℂ (Fin 2)) 0 with hzdef
  set w := (x : EuclideanSpace ℂ (Fin 2)) 1 with hwdef
  set V := pillowVec (dir z) (dir w) with hV
  have hN : 0 < ‖V‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (pillowVec_ne_zero _ _))
  have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 1) h
  simp only [ContinuousMap.comp_apply, joinMap, ContinuousMap.coe_mk, pillowMap,
    PiLp.neg_apply, ComplexSphere.powerMap_zero,
    ComplexSphere.powerMap_one] at h0 h1
  obtain ⟨e0, e1⟩ := Complex.ext_iff.1 h0
  obtain ⟨e2, e3⟩ := Complex.ext_iff.1 h1
  simp [toComplexSphere, mixCoords, join, torusDir, coe_pillow, joinRadius, joinHeight,
    pillowVec, ← hzdef, ← hwdef] at e0 e1 e2 e3
  change 2 * ‖z‖ * ‖w‖ * (‖V‖⁻¹ * ((dir z : Circle) : ℂ).re) = -z.re at e0
  change 2 * ‖z‖ * ‖w‖ * (‖V‖⁻¹ * ((dir w : Circle) : ℂ).re) = -w.re at e1
  change 2 * ‖z‖ * ‖w‖ * (‖V‖⁻¹ * (((dir z : Circle) : ℂ).im * ((dir w : Circle) : ℂ).im)) =
    -(ComplexSphere.powC 2 ⟨w.im, z.im⟩).im at e3
  have hz := norm_mul_dir z
  have hw := norm_mul_dir w
  have hzr := (congrArg Complex.re hz).symm
  have hzi := (congrArg Complex.im hz).symm
  have hwr := (congrArg Complex.re hw).symm
  have hwi := (congrArg Complex.im hw).symm
  simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul] at hzr hzi hwr hwi
  have hnorm := ComplexSphere.norm_sq_add x
  rw [← hzdef, ← hwdef] at hnorm
  -- the first coordinates vanish
  have hzre : z.re = 0 := by
    have : z.re * (2 * ‖w‖ * ‖V‖⁻¹ + 1) = 0 := by linear_combination e0 + 2 * ‖w‖ * ‖V‖⁻¹ * hzr
    exact (mul_eq_zero.1 this).resolve_right (by positivity)
  have hwre : w.re = 0 := by
    have : w.re * (2 * ‖z‖ * ‖V‖⁻¹ + 1) = 0 := by linear_combination e1 + 2 * ‖z‖ * ‖V‖⁻¹ * hwr
    exact (mul_eq_zero.1 this).resolve_right (by positivity)
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, hzre, hwre]
    at e2
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, hzre, hwre]
    at hnorm
  have hv : ‖(⟨w.im, z.im⟩ : ℂ)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]
    linarith
  rw [ComplexSphere.powC, hv, Complex.ofReal_one, one_mul, div_one, zpow_two] at e2 e3
  simp only [Complex.mul_re, Complex.mul_im] at e2 e3
  have hprod : z.im * w.im * (2 * ‖V‖⁻¹ + 2) = 0 := by
    linear_combination e3 + 2 * ‖V‖⁻¹ * w.im * hzi +
      2 * ‖V‖⁻¹ * ‖z‖ * ((dir z : Circle) : ℂ).im * hwi
  have hzw : z.im * w.im = 0 := (mul_eq_zero.1 hprod).resolve_right (by positivity)
  rcases mul_eq_zero.1 hzw with h' | h' <;> rw [h'] at e2 hnorm <;> linarith

/-- A power of the second circle is a power map. -/
theorem joinMap_pillow_shearPower (n : ℕ) :
    joinMap (pillowMap (shearPower n 0)) =
      (joinMap (pillowMap (ContinuousMap.id _))).comp (ComplexSphere.powerMap n) := by
  refine ContinuousMap.ext fun x => Subtype.ext ?_
  set z := (x : EuclideanSpace ℂ (Fin 2)) 0 with hzdef
  set w := (x : EuclideanSpace ℂ (Fin 2)) 1 with hwdef
  have hr : joinRadius (ComplexSphere.powerMap n x) = joinRadius x := by
    simp [joinRadius, ComplexSphere.norm_powC]
  have hh : joinHeight (ComplexSphere.powerMap n x) = joinHeight x := by
    simp [joinHeight, ComplexSphere.norm_powC]
  by_cases hw : w = 0
  · have h0 : joinRadius x = 0 := by simp [joinRadius, ← hwdef, hw]
    simp [joinMap, join, hr, hh, h0]
  · have hd : torusDir (ComplexSphere.powerMap n x) = ((torusDir x).1, (torusDir x).2 ^ n) := by
      refine Prod.ext rfl (Circle.ext ?_)
      simp only [torusDir, ComplexSphere.powerMap_one, ← hwdef, Circle.coe_pow, coe_dir hw]
      rw [coe_dir (fun h => hw (ComplexSphere.powC_eq_zero_iff.1 h)), ComplexSphere.norm_powC,
        ComplexSphere.powC, mul_div_cancel_left₀ _
          (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)), zpow_natCast]
    simp [joinMap, join, pillowMap, shearPower, hr, hh, hd]

/-- The join of `(v, u) ↦ pillow (v, u ^ n)` multiplies the third homology by a non-zero number. -/
theorem exists_degree_joinMap_pillow {n : ℕ} (hn : 0 < n) :
    ∃ D : ℤ, D ≠ 0 ∧ ∀ c,
      homologyThree ((toComplexSphere : C(𝕊₃, 𝕊)).comp (joinMap (pillowMap (shearPower n 0)))) c =
        D • c := by
  obtain ⟨ε, hε, hmix⟩ : ∃ ε : ℤ, ε ≠ 0 ∧ ∀ c, homologyThree (mixCoords : C(𝕊, 𝕊)) c = ε • c := by
    rcases ComplexSphere.homologyMap_homeomorph_eq_or_eq_neg mixCoords with h | h
    · exact ⟨1, one_ne_zero, fun c => (h c).trans (one_zsmul c).symm⟩
    · exact ⟨-1, by norm_num, fun c => (h c).trans (neg_one_zsmul c).symm⟩
  refine ⟨2 * (ε * n), mul_ne_zero two_ne_zero (mul_ne_zero hε (by exact_mod_cast hn.ne')),
    fun c => ?_⟩
  rw [joinMap_pillow_shearPower, ← ContinuousMap.comp_assoc, homologyMap_three_comp,
    ComplexSphere.homologyMap_powerMap,
    homologyMap_three_eq_of_homotopic homotopic_join_pillow,
    homologyMap_three_comp, hmix, ComplexSphere.homologyMap_powerMap, smul_smul, smul_smul]
  ring_nf

end Knot.TwoBridgeCover

end
