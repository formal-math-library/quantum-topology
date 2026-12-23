/-
The Jones–Wenzl element on three strands in the Temperley–Lieb planar algebra.
-/
import Canon.Lemmas.PlanarAlgebra.ShadedTemperleyLieb.Basis
import Canon.Lemmas.PlanarAlgebra.ShadedTemperleyLieb.Subfactor
import Canon.PlanarAlgebra.Shaded.Subfactor

/-!
# The Jones–Wenzl element on three strands

With `e₁`, `e₂` the two pairings on three strands that have one cap and one cup above each other,
the element `f = 1 - δ/(δ² - 1) (e₁ + e₂) + 1/(δ² - 1) (e₁e₂ + e₂e₁)` of the Temperley–Lieb
planar algebra is killed by `e₁` and `e₂`, is a self-adjoint idempotent and has the trace
`δ³ - 2δ`.  At `δ = √2 = 2 cos (π/4)` this makes it a non-zero element of the kernel of the trace
form.

## Main results

* `ShadedPlanar.jonesWenzlThree_mul_cupCap`, `ShadedPlanar.star_jonesWenzlThree`,
  `ShadedPlanar.jonesWenzlThree_mul_self`, `ShadedPlanar.rightTrace_jonesWenzlThree`.
* `ShadedPlanar.exists_traceForm_kernel`: the trace form is degenerate at `δ² = 2`.
-/

noncomputable section

namespace ShadedPlanar

open TemperleyLiebB PlanarEmbedding
open scoped ComplexConjugate

/-- The pairing (0 5)(1 4)(2 3), the identity of three strands. -/
def threeStrands : Diagram 0 6 :=
  ⟨Sum.map _root_.id ![5, 4, 3, 2, 1, 0], by decide⟩

/-- The pairing (0 1)(2 3)(4 5): a cup and a cap on the first two of three strands. -/
def cupCapFirst : Diagram 0 6 :=
  ⟨Sum.map _root_.id ![1, 0, 3, 2, 5, 4], by decide⟩

/-- The pairing (0 5)(1 2)(3 4): a cup and a cap on the last two of three strands. -/
def cupCapLast : Diagram 0 6 :=
  ⟨Sum.map _root_.id ![5, 2, 1, 4, 3, 0], by decide⟩

/-- The pairing (0 1)(2 5)(3 4), the product of `cupCapFirst` above `cupCapLast`. -/
def cupCapFirstLast : Diagram 0 6 :=
  ⟨Sum.map _root_.id ![1, 0, 5, 4, 3, 2], by decide⟩

/-- The pairing (0 3)(1 2)(4 5), the product of `cupCapLast` above `cupCapFirst`. -/
def cupCapLastFirst : Diagram 0 6 :=
  ⟨Sum.map _root_.id ![3, 2, 1, 0, 5, 4], by decide⟩

variable (δ : ℝ)

/-- The Jones–Wenzl element on three strands: `1 - δ/(δ² - 1) (e₁ + e₂) + 1/(δ² - 1) (e₁e₂ + e₂e₁)`
in the colour with three strands and the distinguished interval unshaded. -/
def jonesWenzlThree : TemperleyLiebSpace (false, 3) :=
  Finsupp.single threeStrands 1
    - ((δ : ℂ) / ((δ : ℂ) ^ 2 - 1)) •
      (Finsupp.single cupCapFirst 1 + Finsupp.single cupCapLast 1)
    + (1 / ((δ : ℂ) ^ 2 - 1)) •
      (Finsupp.single cupCapFirstLast 1 + Finsupp.single cupCapLastFirst 1)

private theorem isPlanarStarAlgebra_temperleyLieb :
    IsPlanarStarAlgebra (temperleyLieb δ) :=
  ((starCalculus δ).isPlanarStarAlgebra (temperleyLieb δ) (fun c => boxEmb (2 * c.2))
    (fun _ => boxEmb_injective _) (fun _ => boxEmb_mem)
    (fun T z => boxEmb_stackWord δ z T.word T.valid _) fun _ => boxEmb_star δ).1

private theorem exists_bilinear :
    ∃ B : TemperleyLiebSpace (false, 3) →ₗ[ℂ] TemperleyLiebSpace (false, 3) →ₗ[ℂ]
        TemperleyLiebSpace (false, 3),
      ∀ u v, (temperleyLieb δ).mul (s := false) (n := 3) u v = B u v := by
  obtain ⟨f, hf⟩ := (isPlanarStarAlgebra_temperleyLieb δ).multilinear (Picture.mul false 3)
  have e : ∀ u v : TemperleyLiebSpace (false, 3),
      (temperleyLieb δ).mul (s := false) (n := 3) u v = f fun b => bif b then v else u :=
    fun u v => (hf _).symm
  have eu : ∀ u v : TemperleyLiebSpace (false, 3),
      (temperleyLieb δ).mul (s := false) (n := 3) u v =
        f (Function.update (fun _ => v) false u) := fun u v => by
    rw [e]
    exact congrArg f (funext fun b => by cases b <;> simp)
  have ev : ∀ u v : TemperleyLiebSpace (false, 3),
      (temperleyLieb δ).mul (s := false) (n := 3) u v =
        f (Function.update (fun _ => u) true v) := fun u v => by
    rw [e]
    exact congrArg f (funext fun b => by cases b <;> simp)
  exact ⟨LinearMap.mk₂ ℂ (fun u v => (temperleyLieb δ).mul (s := false) (n := 3) u v)
    (fun u u' v => by simp only [eu, f.map_update_add])
    (fun a u v => by simp only [eu, f.map_update_smul])
    (fun u v v' => by simp only [ev, f.map_update_add])
    (fun a u v => by simp only [ev, f.map_update_smul]), fun u v => rfl⟩

private theorem exists_linear_closure :
    ∃ L : TemperleyLiebSpace (false, 3) →ₗ[ℂ] TemperleyLiebSpace (false, 0),
      ∀ u, (temperleyLieb δ).act (Picture.closeRight false 3) (fun _ => u) = L u := by
  obtain ⟨f, hf⟩ := (isPlanarStarAlgebra_temperleyLieb δ).multilinear (Picture.closeRight false 3)
  have e : ∀ u w : TemperleyLiebSpace (false, 3),
      (temperleyLieb δ).act (Picture.closeRight false 3) (fun _ => u) =
        f (Function.update (fun _ => w) () u) := fun u w =>
    (hf _).symm.trans (congrArg f (funext fun _ => by simp))
  exact ⟨{ toFun := fun u => (temperleyLieb δ).act (Picture.closeRight false 3) fun _ => u
           map_add' := fun u v => by simp only [e _ 0, f.map_update_add]
           map_smul' := fun a u => by simp only [e _ 0, f.map_update_smul, RingHom.id_apply] },
    fun u => rfl⟩

private theorem mul_single_three (d d' D : Diagram 0 6) (k : ℕ)
    (h : stackDiagrams (X := fun _ : Bool => ((false, 3) : Colour))
      (fun b => bif b then d' else d) 0
      (Picture.mul false 3).word _ (Picture.mul false 3).valid (Diagram.id 0, 0) = (D, k)) :
    (temperleyLieb δ).mul (s := false) (n := 3) (Finsupp.single d 1) (Finsupp.single d' 1) =
      Finsupp.single D ((δ : ℂ) ^ k) := by
  have e : (fun b : Bool => bif b then (Finsupp.single d' (1 : ℂ)) else Finsupp.single d 1) =
      fun b => Finsupp.single (bif b then d' else d) 1 := funext fun b => by cases b <;> rfl
  show (temperleyLieb δ).act (Picture.mul false 3) _ = _
  rw [e]
  exact temperleyLieb_act_single_eq (X := fun _ : Bool => ((false, 3) : Colour))
    (Y := (false, 3)) δ _ (fun b => bif b then d' else d) h

variable {δ}

/-- The Jones–Wenzl element on three strands is killed from the right by the four pairings with
a cup and a cap, and kept by the identity. -/
private theorem mul_pairings (hδ : (δ : ℂ) ^ 2 - 1 ≠ 0) :
    (temperleyLieb δ).mul (s := false) (n := 3) (jonesWenzlThree δ)
        (Finsupp.single threeStrands 1) = jonesWenzlThree δ ∧
      ∀ d ∈ [cupCapFirst, cupCapLast, cupCapFirstLast, cupCapLastFirst],
        (temperleyLieb δ).mul (s := false) (n := 3) (jonesWenzlThree δ)
          (Finsupp.single d 1) = 0 := by
  obtain ⟨B, hB⟩ := exists_bilinear δ
  have t00 := mul_single_three δ threeStrands threeStrands threeStrands 0 (by decide +kernel)
  have t10 := mul_single_three δ cupCapFirst threeStrands cupCapFirst 0 (by decide +kernel)
  have t20 := mul_single_three δ cupCapLast threeStrands cupCapLast 0 (by decide +kernel)
  have t30 := mul_single_three δ cupCapFirstLast threeStrands cupCapFirstLast 0
    (by decide +kernel)
  have t40 := mul_single_three δ cupCapLastFirst threeStrands cupCapLastFirst 0
    (by decide +kernel)
  have t01 := mul_single_three δ threeStrands cupCapFirst cupCapFirst 0 (by decide +kernel)
  have t11 := mul_single_three δ cupCapFirst cupCapFirst cupCapFirst 1 (by decide +kernel)
  have t21 := mul_single_three δ cupCapLast cupCapFirst cupCapLastFirst 0 (by decide +kernel)
  have t31 := mul_single_three δ cupCapFirstLast cupCapFirst cupCapFirst 0 (by decide +kernel)
  have t41 := mul_single_three δ cupCapLastFirst cupCapFirst cupCapLastFirst 1
    (by decide +kernel)
  have t02 := mul_single_three δ threeStrands cupCapLast cupCapLast 0 (by decide +kernel)
  have t12 := mul_single_three δ cupCapFirst cupCapLast cupCapFirstLast 0 (by decide +kernel)
  have t22 := mul_single_three δ cupCapLast cupCapLast cupCapLast 1 (by decide +kernel)
  have t32 := mul_single_three δ cupCapFirstLast cupCapLast cupCapFirstLast 1
    (by decide +kernel)
  have t42 := mul_single_three δ cupCapLastFirst cupCapLast cupCapLast 0 (by decide +kernel)
  have t03 := mul_single_three δ threeStrands cupCapFirstLast cupCapFirstLast 0
    (by decide +kernel)
  have t13 := mul_single_three δ cupCapFirst cupCapFirstLast cupCapFirstLast 1
    (by decide +kernel)
  have t23 := mul_single_three δ cupCapLast cupCapFirstLast cupCapLast 0 (by decide +kernel)
  have t33 := mul_single_three δ cupCapFirstLast cupCapFirstLast cupCapFirstLast 0
    (by decide +kernel)
  have t43 := mul_single_three δ cupCapLastFirst cupCapFirstLast cupCapLast 1 (by decide +kernel)
  have t04 := mul_single_three δ threeStrands cupCapLastFirst cupCapLastFirst 0
    (by decide +kernel)
  have t14 := mul_single_three δ cupCapFirst cupCapLastFirst cupCapFirst 0 (by decide +kernel)
  have t24 := mul_single_three δ cupCapLast cupCapLastFirst cupCapLastFirst 1
    (by decide +kernel)
  have t34 := mul_single_three δ cupCapFirstLast cupCapLastFirst cupCapFirst 1 (by decide +kernel)
  have t44 := mul_single_three δ cupCapLastFirst cupCapLastFirst cupCapLastFirst 0
    (by decide +kernel)
  rw [hB] at *
  constructor
  · simp only [jonesWenzlThree, map_add, map_sub, map_smul, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, t00, t10, t20, t30, t40, pow_zero]
  · intro d hd
    rw [hB]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    all_goals
      simp only [jonesWenzlThree, map_add, map_sub, map_smul, LinearMap.add_apply,
        LinearMap.sub_apply, LinearMap.smul_apply, t01, t11, t21, t31, t41, t02, t12, t22, t32,
        t42, t03, t13, t23, t33, t43, t04, t14, t24, t34, t44, pow_zero, pow_one]
      ext D
      simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.single_apply,
        Finsupp.zero_apply, smul_eq_mul]
      field_simp
      split_ifs <;> subst_vars <;> ring

/-- The element is killed by both pairings with one cup above one cap. -/
theorem jonesWenzlThree_mul_cupCap (hδ : δ ^ 2 ≠ 1) :
    (temperleyLieb δ).mul (s := false) (n := 3) (jonesWenzlThree δ)
        (Finsupp.single cupCapFirst 1) = 0 ∧
      (temperleyLieb δ).mul (s := false) (n := 3) (jonesWenzlThree δ)
        (Finsupp.single cupCapLast 1) = 0 := by
  have h := (mul_pairings (δ := δ) (by exact_mod_cast sub_ne_zero.2 hδ)).2
  exact ⟨h _ (by simp), h _ (by simp)⟩

/-- The element is idempotent. -/
theorem jonesWenzlThree_mul_self (hδ : δ ^ 2 ≠ 1) :
    (temperleyLieb δ).mul (s := false) (n := 3) (jonesWenzlThree δ) (jonesWenzlThree δ) =
      jonesWenzlThree δ := by
  obtain ⟨h0, h⟩ := mul_pairings (δ := δ) (by exact_mod_cast sub_ne_zero.2 hδ)
  obtain ⟨B, hB⟩ := exists_bilinear δ
  simp only [hB] at h0 h ⊢
  generalize hf : jonesWenzlThree δ = f at *
  conv_lhs => arg 2; rw [← hf, jonesWenzlThree]
  simp only [map_add, map_sub, map_smul, h0, h _ List.mem_cons_self,
    h cupCapLast (by simp), h cupCapFirstLast (by simp), h cupCapLastFirst (by simp)]
  simp

/-- The involution keeps the element. -/
theorem star_jonesWenzlThree :
    (temperleyLieb δ).star (c := (false, 3)) (jonesWenzlThree δ) = jonesWenzlThree δ := by
  have h0 : threeStrands.mirrorCast rfl rfl = threeStrands := by decide +kernel
  have h1 : cupCapFirst.mirrorCast rfl rfl = cupCapFirst := by decide +kernel
  have h2 : cupCapLast.mirrorCast rfl rfl = cupCapLast := by decide +kernel
  have h3 : cupCapFirstLast.mirrorCast rfl rfl = cupCapLastFirst := by decide +kernel
  have h4 : cupCapLastFirst.mirrorCast rfl rfl = cupCapFirstLast := by decide +kernel
  show Finsupp.mapRange conj (map_zero _) (mirrorLin rfl rfl (jonesWenzlThree δ)) = _
  simp only [jonesWenzlThree, map_add, map_sub, map_smul, mirrorLin_single, h0, h1, h2, h3, h4]
  ext D
  simp only [Finsupp.mapRange_apply, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply,
    Finsupp.single_apply, smul_eq_mul, map_add, map_sub, map_mul, map_div₀, map_one, map_pow,
    Complex.conj_ofReal, apply_ite conj, map_zero]
  ring

/-- The trace of the element is `δ³ - 2δ`. -/
theorem rightTrace_jonesWenzlThree (hδ : δ ^ 2 ≠ 1) :
    (temperleyLieb δ).rightTrace (jonesWenzlThree δ) = (δ : ℂ) ^ 3 - 2 * δ := by
  have hne : (δ : ℂ) ^ 2 - 1 ≠ 0 := by exact_mod_cast sub_ne_zero.2 hδ
  obtain ⟨L, hL⟩ := exists_linear_closure δ
  have hc : ∀ (d : Diagram 0 6) (k : ℕ),
      stackDiagrams (X := fun _ : Unit => ((false, 3) : Colour)) (fun _ => d) 0
        (Picture.closeRight false 3).word _ (Picture.closeRight false 3).valid
        (Diagram.id 0, 0) = (Diagram.id 0, k) →
      L (Finsupp.single d 1) = Finsupp.single (Diagram.id 0) ((δ : ℂ) ^ k) := fun d k h =>
    (hL _).symm.trans (temperleyLieb_act_single_eq (X := fun _ : Unit => ((false, 3) : Colour))
      (Y := (false, 0)) δ _ (fun _ => d) h)
  have c0 := hc threeStrands 3 (by decide +kernel)
  have c1 := hc cupCapFirst 2 (by decide +kernel)
  have c2 := hc cupCapLast 2 (by decide +kernel)
  have c3 := hc cupCapFirstLast 1 (by decide +kernel)
  have c4 := hc cupCapLastFirst 1 (by decide +kernel)
  have hval : L (jonesWenzlThree δ) =
      Finsupp.single (Diagram.id 0) ((δ : ℂ) ^ 3 - 2 * δ) := by
    simp only [jonesWenzlThree, map_add, map_sub, map_smul, c0, c1, c2, c3, c4,
      Finsupp.smul_single, ← Finsupp.single_add, ← Finsupp.single_sub, smul_eq_mul]
    congr 1
    field_simp
    ring
  show (temperleyLieb δ).scalar false _ = _
  rw [hL, hval, Operations.scalar]
  have he : (temperleyLieb δ).empty false = Finsupp.single (Diagram.id 0) (1 : ℂ) := rfl
  have hu : ∃! c : ℂ, c • (temperleyLieb δ).empty false =
      Finsupp.single (Diagram.id 0) ((δ : ℂ) ^ 3 - 2 * δ) :=
    ⟨(δ : ℂ) ^ 3 - 2 * δ,
        by simp only [he, Finsupp.smul_single, smul_eq_mul, mul_one], fun c hc => by
      simp only [he, Finsupp.smul_single, smul_eq_mul, mul_one] at hc
      exact Finsupp.single_injective _ hc⟩
  rw [dif_pos hu]
  exact hu.unique hu.exists.choose_spec (by rw [he, Finsupp.smul_single, smul_eq_mul, mul_one])

/-- At `δ² = 2` a non-zero element is in the kernel of the trace form: `tr (f* f) = 0`. -/
theorem exists_traceForm_kernel (hδ : δ ^ 2 = 2) :
    ∃ x : TemperleyLiebSpace (false, 3), x ≠ 0 ∧
      (temperleyLieb δ).rightTrace ((temperleyLieb δ).mul ((temperleyLieb δ).star x) x) = 0 := by
  have h1 : δ ^ 2 ≠ 1 := by rw [hδ]; norm_num
  refine ⟨jonesWenzlThree δ, fun h => ?_, ?_⟩
  · have e := congrArg (fun v : TemperleyLiebSpace (false, 3) => v threeStrands) h
    simp only [jonesWenzlThree, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply,
      Finsupp.zero_apply, Finsupp.single_apply, smul_eq_mul] at e
    simp [show cupCapFirst ≠ threeStrands by decide, show cupCapLast ≠ threeStrands by decide,
      show cupCapFirstLast ≠ threeStrands by decide,
      show cupCapLastFirst ≠ threeStrands by decide] at e
  · rw [star_jonesWenzlThree, jonesWenzlThree_mul_self h1, rightTrace_jonesWenzlThree h1]
    have : (δ : ℂ) ^ 2 = 2 := by exact_mod_cast hδ
    linear_combination (δ : ℂ) * this

end ShadedPlanar

end
