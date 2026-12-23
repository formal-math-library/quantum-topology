import Canon.Other.Proofs.Lemmas.Manifold.Surface.MappingClassFamily
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Moving a point of the twice punctured plane

The plane with the points `-1` and `1` removed is the union of two half-open parts: the plane
slit downwards from the two points and the plane slit upwards. Over either part the evaluation of
diffeomorphisms at `0` has a smooth section, made of three shears which fix the two points.

## Main definitions

* `Canon.FourPuncturedSphere.sectionMap`: the section over the part of sign `σ`.
-/

noncomputable section

open Complex
open scoped Manifold ContDiff

namespace Canon.FourPuncturedSphere

/-- The three marked points of the plane; with infinity they are four points of the sphere. -/
def points : Finset ℂ := {-1, 0, 1}

/-- The two points at rest. -/
def restPoints : Set ℂ := {-1, 1}

/-- A point differs from both points at rest if its real part is not `±1`. -/
theorem notMem_restPoints {z : ℂ} (h : z.re ^ 2 ≠ 1) : z ∉ restPoints := by
  rintro (rfl | rfl) <;> simp at h

/-- A complex number with smooth real and imaginary part is smooth. -/
theorem contDiffAt_mk {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g : X → ℝ} {x : X}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun q => (⟨f q, g q⟩ : ℂ)) x := by
  rw [show (fun q => (⟨f q, g q⟩ : ℂ)) = fun q => equivRealProdCLM.symm (f q, g q) from
    funext fun q => Complex.ext (by simp) (by simp)]
  exact equivRealProdCLM.symm.contDiff.contDiffAt.comp x (hf.prodMk hg)

/-- The real part is smooth in any smooth argument. -/
@[fun_prop] theorem contDiff_re : ContDiff ℝ ∞ Complex.re := reCLM.contDiff

/-- The imaginary part is smooth in any smooth argument. -/
@[fun_prop] theorem contDiff_im : ContDiff ℝ ∞ Complex.im := imCLM.contDiff

/-- The vertical shear by `c` times a profile that vanishes over the points at rest. -/
def vertical (c : ℝ) : ℂ ≃ₜ ℂ where
  toFun z := ⟨z.re, z.im + c * (1 - z.re ^ 2)⟩
  invFun z := ⟨z.re, z.im - c * (1 - z.re ^ 2)⟩
  left_inv z := Complex.ext rfl (by simp)
  right_inv z := Complex.ext rfl (by simp)
  continuous_toFun :=
    equivRealProdCLM.symm.continuous.comp (continuous_re.prodMk (by fun_prop))
  continuous_invFun :=
    equivRealProdCLM.symm.continuous.comp (continuous_re.prodMk (by fun_prop))

/-- The horizontal shear by `k` times the height. -/
def horizontal (k : ℝ) : ℂ ≃ₜ ℂ where
  toFun z := ⟨z.re + k * z.im, z.im⟩
  invFun z := ⟨z.re - k * z.im, z.im⟩
  left_inv z := Complex.ext (by simp) rfl
  right_inv z := Complex.ext (by simp) rfl
  continuous_toFun :=
    equivRealProdCLM.symm.continuous.comp ((show Continuous fun z : ℂ => z.re + k * z.im by
      fun_prop).prodMk continuous_im)
  continuous_invFun :=
    equivRealProdCLM.symm.continuous.comp ((show Continuous fun z : ℂ => z.re - k * z.im by
      fun_prop).prodMk continuous_im)

/-- The value of a vertical shear. -/
@[simp] theorem vertical_apply (c : ℝ) (z : ℂ) :
    vertical c z = ⟨z.re, z.im + c * (1 - z.re ^ 2)⟩ := rfl

/-- The value of the inverse of a vertical shear. -/
@[simp] theorem vertical_symm_apply (c : ℝ) (z : ℂ) :
    (vertical c).symm z = ⟨z.re, z.im - c * (1 - z.re ^ 2)⟩ := rfl

/-- The value of a horizontal shear. -/
@[simp] theorem horizontal_apply (k : ℝ) (z : ℂ) :
    horizontal k z = ⟨z.re + k * z.im, z.im⟩ := rfl

/-- The value of the inverse of a horizontal shear. -/
@[simp] theorem horizontal_symm_apply (k : ℝ) (z : ℂ) :
    (horizontal k).symm z = ⟨z.re - k * z.im, z.im⟩ := rfl

/-- A vertical shear is smoothly isotopic to the identity with the points at rest fixed. -/
theorem vertical_mem (c : ℝ) : IsSmoothlyIsotopicToId 𝓘(ℝ, ℂ) restPoints (vertical c) := by
  refine ⟨fun p => vertical (p.1 * c) p.2, fun p => (vertical (p.1 * c)).symm p.2, ?_, ?_,
    fun t x => Homeomorph.symm_apply_apply _ _, fun t x => Homeomorph.apply_symm_apply _ _,
    ?_, fun x => by simp, fun x => by simp⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff]
    simp only [vertical_apply]
    exact contDiff_iff_contDiffAt.2 fun _ => contDiffAt_mk (by fun_prop) (by fun_prop)
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff]
    simp only [vertical_symm_apply]
    exact contDiff_iff_contDiffAt.2 fun _ => contDiffAt_mk (by fun_prop) (by fun_prop)
  · rintro t p (rfl | rfl) <;> exact Complex.ext (by simp) (by simp)

/-- A horizontal shear is smoothly isotopic to the identity with the points at rest fixed. -/
theorem horizontal_mem (k : ℝ) : IsSmoothlyIsotopicToId 𝓘(ℝ, ℂ) restPoints (horizontal k) := by
  refine ⟨fun p => horizontal (p.1 * k) p.2, fun p => (horizontal (p.1 * k)).symm p.2, ?_, ?_,
    fun t x => Homeomorph.symm_apply_apply _ _, fun t x => Homeomorph.apply_symm_apply _ _,
    ?_, fun x => by simp, fun x => by simp⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff]
    simp only [horizontal_apply]
    exact contDiff_iff_contDiffAt.2 fun _ => contDiffAt_mk (by fun_prop) (by fun_prop)
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff]
    simp only [horizontal_symm_apply]
    exact contDiff_iff_contDiffAt.2 fun _ => contDiffAt_mk (by fun_prop) (by fun_prop)
  · rintro t p (rfl | rfl) <;> exact Complex.ext (by simp) (by simp)

/-- The sign of a part: `1` for the part slit downwards, `-1` for the part slit upwards. -/
def sign (σ : Bool) : ℝ := bif σ then 1 else -1

/-- A sign squares to one. -/
theorem sign_mul_self (σ : Bool) : sign σ * sign σ = 1 := by cases σ <;> norm_num [sign]

/-- The part of sign `σ`: the plane without the two half-lines that leave the points at rest
against that sign. -/
def domain (σ : Bool) : Set ℂ := {z | 0 < sign σ * z.im ∨ z.re ^ 2 ≠ 1}

/-- Each part is open. -/
theorem isOpen_domain (σ : Bool) : IsOpen (domain σ) :=
  (isOpen_lt continuous_const (continuous_const.mul continuous_im)).union
    (isOpen_ne_fun (continuous_re.pow 2) continuous_const)

/-- Every point not at rest lies in one of the two parts. -/
theorem exists_mem_domain {z : ℂ} (h : z ∉ restPoints) : ∃ σ, z ∈ domain σ := by
  by_cases hre : z.re ^ 2 = 1
  · have him : z.im ≠ 0 := fun h0 => h <| by
      rcases sq_eq_one_iff.1 hre with h1 | h1
      · exact Or.inr (Complex.ext (by simp [h1]) (by simp [h0]))
      · exact Or.inl (Complex.ext (by simp [h1]) (by simp [h0]))
    rcases him.lt_or_gt with hneg | hpos
    · exact ⟨false, Or.inl (by simp [sign, hneg])⟩
    · exact ⟨true, Or.inl (by simp [sign, hpos])⟩
  · exact ⟨true, Or.inr hre⟩

/-- The height at which a point is passed horizontally to above `z`. -/
def height (σ : Bool) (z : ℂ) : ℝ :=
  (sign σ * z.im + Real.sqrt (z.im ^ 2 + (z.re ^ 2 - 1) ^ 2)) / 2

/-- The radicand of the height is positive on a part. -/
theorem radicand_pos {σ : Bool} {z : ℂ} (h : z ∈ domain σ) :
    0 < z.im ^ 2 + (z.re ^ 2 - 1) ^ 2 := by
  rcases h with h | h
  · have : z.im ≠ 0 := fun h0 => by simp [h0] at h
    positivity
  · have : z.re ^ 2 - 1 ≠ 0 := sub_ne_zero.2 h
    positivity

/-- The height is positive on its part. -/
theorem height_pos {σ : Bool} {z : ℂ} (h : z ∈ domain σ) : 0 < height σ z := by
  have hs := Real.sq_sqrt (radicand_pos h).le
  have hn := Real.sqrt_nonneg (z.im ^ 2 + (z.re ^ 2 - 1) ^ 2)
  have h2 : (sign σ * z.im) ^ 2 = z.im ^ 2 := by rw [mul_pow, sq (sign σ), sign_mul_self, one_mul]
  unfold height
  rcases h with h | h
  · linarith
  · have : 0 < (z.re ^ 2 - 1) ^ 2 := by
      have : z.re ^ 2 - 1 ≠ 0 := sub_ne_zero.2 h
      positivity
    have h3 := abs_lt.1 (show |sign σ * z.im| < Real.sqrt (z.im ^ 2 + (z.re ^ 2 - 1) ^ 2) from by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith))
    linarith [h3.1]

/-- The height is smooth on its part. -/
theorem contDiffAt_height {σ : Bool} {z : ℂ} (h : z ∈ domain σ) :
    ContDiffAt ℝ ∞ (height σ) z := by
  unfold height
  refine ((contDiffAt_const.mul imCLM.contDiff.contDiffAt).add ?_).div_const _
  refine ContDiffAt.sqrt ?_ (radicand_pos h).ne'
  fun_prop

/-- The section over the part of sign `σ`: a diffeomorphism of the plane fixing the points at rest
and carrying `0` to `z`. -/
def sectionMap (σ : Bool) (z : ℂ) : ℂ ≃ₜ ℂ :=
  vertical (sign σ * ((z.re ^ 2 - 1) / (4 * height σ z))) *
    horizontal (sign σ * (z.re / height σ z)) * vertical (sign σ * height σ z)

/-- The section at `z` carries `0` to `z`. -/
theorem sectionMap_zero_apply {σ : Bool} {z : ℂ} (h : z ∈ domain σ) : sectionMap σ z 0 = z := by
  have hh := (height_pos h).ne'
  have hs := Real.sq_sqrt (radicand_pos h).le
  refine Complex.ext ?_ ?_
  · simp [sectionMap]
    field_simp
    rw [sq, sign_mul_self, one_mul]
  · simp [sectionMap]
    field_simp
    unfold height
    cases σ <;> simp only [sign, cond_false, cond_true] at hs ⊢ <;> ring_nf at hs ⊢ <;> linarith

/-- The section at `0` is the identity. -/
theorem sectionMap_self_zero (σ : Bool) : sectionMap σ 0 = 1 := by
  ext z
  refine Complex.ext ?_ ?_ <;> simp [sectionMap, height]
  ring

/-- Each value of the section is isotopic to the identity with the points at rest fixed. -/
theorem sectionMap_mem (σ : Bool) (z : ℂ) :
    IsSmoothlyIsotopicToId 𝓘(ℝ, ℂ) restPoints (sectionMap σ z) :=
  ((vertical_mem _).comp (horizontal_mem _)).comp (vertical_mem _)

/-- Each value of the section fixes the points at rest. -/
theorem sectionMap_apply_rest (σ : Bool) (z : ℂ) {p : ℂ} (hp : p ∈ restPoints) :
    sectionMap σ z p = p := by
  obtain ⟨F, G, -, -, -, -, hP, -, h1⟩ := sectionMap_mem σ z
  rw [← h1, hP 1 p hp]

/-- Each value of the section is smooth. -/
theorem contDiff_sectionMap (σ : Bool) (z : ℂ) : ContDiff ℝ ∞ (sectionMap σ z) := by
  obtain ⟨F, G, hF, -, -, -, -, -, h1⟩ := sectionMap_mem σ z
  rw [show (sectionMap σ z : ℂ → ℂ) = fun x => F (1, x) from funext fun x => (h1 x).symm]
  exact contMDiff_iff_contDiff.1 (hF.comp (contMDiff_const.prodMk contMDiff_id))

/-- The section is smooth in both arguments over its part. -/
theorem contDiffAt_sectionMap {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {σ : Bool}
    {u v : X → ℂ} {x : X} (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x)
    (h : u x ∈ domain σ) : ContDiffAt ℝ ∞ (fun q => sectionMap σ (u q) (v q)) x := by
  have hh : ContDiffAt ℝ ∞ (fun q => height σ (u q)) x := (contDiffAt_height h).comp x hu
  have hne := (height_pos h).ne'
  simp only [sectionMap, Homeomorph.mul_apply, vertical_apply, horizontal_apply]
  refine contDiffAt_mk ?_ ?_ <;> fun_prop (disch := simpa using hne)

/-- The inverse of the section is smooth in both arguments over its part. -/
theorem contDiffAt_sectionMap_symm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {σ : Bool}
    {u v : X → ℂ} {x : X} (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x)
    (h : u x ∈ domain σ) : ContDiffAt ℝ ∞ (fun q => (sectionMap σ (u q)).symm (v q)) x := by
  have hh : ContDiffAt ℝ ∞ (fun q => height σ (u q)) x := (contDiffAt_height h).comp x hu
  have hne := (height_pos h).ne'
  have e : ∀ a b : ℂ ≃ₜ ℂ, ∀ x, (a * b).symm x = b.symm (a.symm x) := fun _ _ _ => rfl
  simp only [sectionMap, e, vertical_symm_apply, horizontal_symm_apply]
  refine contDiffAt_mk ?_ ?_ <;> fun_prop (disch := simpa using hne)

end Canon.FourPuncturedSphere

end
