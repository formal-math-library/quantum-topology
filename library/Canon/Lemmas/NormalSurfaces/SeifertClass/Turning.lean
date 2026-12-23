/-
The turning of a path about a point and sums of it along the words of a group.
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Data.Int.Order.Units
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.UnitInterval

/-!
# Turning and sums along words

The turning of a path about a point off it is the change of the angle, in turns.  Let the letters
of a free group go to a group `G` and carry a function of `G` each, the value at `p` being that
of the letter read from `p`.  A word then has the sum of the values of its letters, each read
from where the word has arrived.

## Main definitions

* `NormalSurfaces.SeifertClass.turning`: the turning.
* `NormalSurfaces.SeifertClass.wordSum`: the sum along a word.
* `NormalSurfaces.SeifertClass.signedTotal`: its total over all starting points, with signs.

## Main results

* `NormalSurfaces.SeifertClass.turning_eq`: the turning is read from any logarithm along the path.
* `NormalSurfaces.SeifertClass.wordSum_coboundary`: the sums of differences telescope.
* `NormalSurfaces.SeifertClass.signedTotal_mul`: totals of finitely supported sums are crossed.
-/

open scoped unitInterval

noncomputable section

namespace NormalSurfaces.SeifertClass

open Classical in
/-- The turning of a path about a point: the change of an argument along it, in turns; zero if
the path meets the point. -/
def turning (y : ℂ) (γ : I → ℂ) : ℝ :=
  if h : ∃ L : C(I, ℂ), ∀ t, γ t - y = Complex.exp (L t) then
    ((h.choose 1).im - (h.choose 0).im) / (2 * Real.pi)
  else 0

/-- Logarithms along a path differ by a constant, so any of them gives the turning. -/
theorem turning_eq {y : ℂ} {γ : I → ℂ} (L : C(I, ℂ)) (h : ∀ t, γ t - y = Complex.exp (L t)) :
    turning y γ = ((L 1).im - (L 0).im) / (2 * Real.pi) := by
  have he : ∃ L : C(I, ℂ), ∀ t, γ t - y = Complex.exp (L t) := ⟨L, h⟩
  rw [turning, dif_pos he]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 ((he.choose_spec 0).symm.trans (h 0))
  have hcont : Continuous fun t => L t + k * (2 * Real.pi * Complex.I) := by fun_prop
  have hcomp : (fun z : ℂ => (⟨_, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) ∘ he.choose =
      (fun z : ℂ => (⟨_, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) ∘
        fun t => L t + k * (2 * Real.pi * Complex.I) := by
    funext t
    refine Subtype.ext ?_
    show Complex.exp (he.choose t) = Complex.exp (L t + k * (2 * Real.pi * Complex.I))
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    exact (he.choose_spec t).symm.trans (h t)
  have heq := Complex.isCoveringMap_exp.eq_of_comp_eq he.choose.continuous hcont hcomp 0 hk
  rw [congrFun heq 1, congrFun heq 0]
  simp

/-- A path off a point has a continuous logarithm of the difference to it. -/
theorem exists_log_path {y : ℂ} {γ : I → ℂ} (hγ : Continuous γ) (h : ∀ t, γ t ≠ y) :
    ∃ L : C(I, ℂ), ∀ t, γ t - y = Complex.exp (L t) := by
  have h0 : Complex.exp (Complex.log (γ 0 - y)) = γ 0 - y :=
    Complex.exp_log (sub_ne_zero.2 (h 0))
  let Γ : C(I, {z : ℂ // z ≠ 0}) := ⟨fun t => ⟨γ t - y, sub_ne_zero.2 (h t)⟩, by fun_prop⟩
  have hΓ : Γ 0 = ⟨_, (Complex.log (γ 0 - y)).exp_ne_zero⟩ := Subtype.ext h0.symm
  exact ⟨Complex.isCoveringMap_exp.liftPath Γ _ hΓ, fun t => congrArg Subtype.val
    (congrFun (Complex.isCoveringMap_exp.liftPath_lifts Γ _ hΓ) t).symm⟩

/-- The turning of a path off a point is congruent modulo one to the difference of the angles of
its ends. -/
theorem exists_turning_eq {y : ℂ} {γ : I → ℂ} (hγ : Continuous γ) (h : ∀ t, γ t ≠ y) :
    ∃ m : ℤ, turning y γ =
      ((γ 1 - y).arg - (γ 0 - y).arg) / (2 * Real.pi) + m := by
  obtain ⟨L, hL'⟩ := exists_log_path hγ h
  obtain ⟨k₁, h₁⟩ := Complex.exp_eq_exp_iff_exists_int.1
    ((hL' 1).symm.trans (Complex.exp_log (sub_ne_zero.2 (h 1))).symm)
  obtain ⟨k₀, h₀⟩ := Complex.exp_eq_exp_iff_exists_int.1
    ((hL' 0).symm.trans (Complex.exp_log (sub_ne_zero.2 (h 0))).symm)
  refine ⟨k₁ - k₀, ?_⟩
  rw [turning_eq L hL', h₁, h₀]
  simp [Complex.log_im]
  field_simp
  ring

variable {X G : Type*} [Group G]

/-- One letter as a step: move along it and add its value. -/
def letterStep (π : X → G) (c : X → G → ℝ) (a : X) : Equiv.Perm (G × ℝ) where
  toFun p := (p.1 * π a, p.2 + c a p.1)
  invFun p := (p.1 * (π a)⁻¹, p.2 - c a (p.1 * (π a)⁻¹))
  left_inv p := by simp
  right_inv p := by simp

/-- The steps of the letters of a word, the first letter first. -/
def wordStep (π : X → G) (c : X → G → ℝ) : FreeGroup X →* (Equiv.Perm (G × ℝ))ᵐᵒᵖ :=
  FreeGroup.lift fun a => MulOpposite.op (letterStep π c a)

/-- The sum of the values along a word read from `p`. -/
def wordSum (π : X → G) (c : X → G → ℝ) (W : FreeGroup X) (p : G) : ℝ :=
  ((wordStep π c W).unop (p, 0)).2

/-- The total of the sums along a word over all starting points, with the signs of these. -/
def signedTotal (sgn : G → ℤˣ) (π : X → G) (c : X → G → ℝ) (W : FreeGroup X) : ℝ :=
  ∑ᶠ p, ((sgn p : ℤ) : ℝ) * wordSum π c W p

/-- A word moves a starting point by its image and adds the same wherever the sum stands. -/
theorem wordStep_apply (π : X → G) (c : X → G → ℝ) (W : FreeGroup X) :
    ∀ (p : G) (t : ℝ), (wordStep π c W).unop (p, t) =
      (p * FreeGroup.lift π W, t + wordSum π c W p) := by
  induction W using FreeGroup.induction_on with
  | C1 => intro p t; simp [wordSum]
  | of a => intro p t; simp [wordSum, wordStep, letterStep]
  | inv_of a _ => intro p t; simp [wordSum, wordStep, letterStep, sub_eq_add_neg]
  | mul u v hu hv =>
    intro p t
    have hsum : wordSum π c (u * v) p =
        wordSum π c u p + wordSum π c v (p * FreeGroup.lift π u) := by
      show ((wordStep π c (u * v)).unop (p, 0)).2 = _
      rw [map_mul, MulOpposite.unop_mul, Equiv.Perm.mul_apply, hu, hv]
      simp
    rw [map_mul, MulOpposite.unop_mul, Equiv.Perm.mul_apply, hu, hv, map_mul, hsum]
    simp [mul_assoc, add_assoc]

/-- The sum along a product of words. -/
theorem wordSum_mul (π : X → G) (c : X → G → ℝ) (u v : FreeGroup X) (p : G) :
    wordSum π c (u * v) p = wordSum π c u p + wordSum π c v (p * FreeGroup.lift π u) := by
  show ((wordStep π c (u * v)).unop (p, 0)).2 = _
  rw [map_mul, MulOpposite.unop_mul, Equiv.Perm.mul_apply, wordStep_apply, wordStep_apply]
  simp

/-- The sum along the empty word. -/
theorem wordSum_one (π : X → G) (c : X → G → ℝ) (p : G) : wordSum π c 1 p = 0 := by
  simp [wordSum]

/-- The sum along a letter. -/
theorem wordSum_of (π : X → G) (c : X → G → ℝ) (a : X) (p : G) :
    wordSum π c (FreeGroup.of a) p = c a p := by
  simp [wordSum, wordStep, letterStep]

/-- The sum along an inverse word. -/
theorem wordSum_inv (π : X → G) (c : X → G → ℝ) (u : FreeGroup X) (p : G) :
    wordSum π c u⁻¹ p = -wordSum π c u (p * (FreeGroup.lift π u)⁻¹) := by
  have h := wordSum_mul π c u⁻¹ u p
  rw [inv_mul_cancel, wordSum_one, map_inv] at h
  linarith

/-- The sums are linear in the values of the letters. -/
theorem wordSum_add_smul (π : X → G) (c c' : X → G → ℝ) (k : ℝ) (W : FreeGroup X) :
    ∀ p, wordSum π (fun a q => c a q + k * c' a q) W p =
      wordSum π c W p + k * wordSum π c' W p := by
  induction W using FreeGroup.induction_on with
  | C1 => intro p; simp [wordSum_one]
  | of a => intro p; simp [wordSum_of]
  | inv_of a ih =>
    intro p
    rw [wordSum_inv, wordSum_inv, wordSum_inv, ih]
    ring
  | mul u v hu hv =>
    intro p
    rw [wordSum_mul, wordSum_mul, wordSum_mul, hu, hv]
    ring

/-- The sums of differences of a function telescope. -/
theorem wordSum_coboundary (π : X → G) (u : G → ℝ) (W : FreeGroup X) :
    ∀ p, wordSum π (fun a q => u (q * π a) - u q) W p = u (p * FreeGroup.lift π W) - u p := by
  induction W using FreeGroup.induction_on with
  | C1 => intro p; simp [wordSum_one]
  | of a => intro p; simp [wordSum_of]
  | inv_of a ih =>
    intro p
    rw [wordSum_inv, ih, map_inv, inv_mul_cancel_right]
    ring
  | mul u v hu hv =>
    intro p
    rw [wordSum_mul, hu, hv, map_mul, mul_assoc]
    ring

/-- The sums along the words that replace the letters. -/
theorem wordSum_comp {Y G' : Type*} [Group G'] (π : X → G) (π' : Y → G') (c' : Y → G' → ℝ)
    (Φ : FreeGroup X →* FreeGroup Y) (θ : G →* G')
    (hθ : ∀ a, θ (π a) = FreeGroup.lift π' (Φ (FreeGroup.of a))) (W : FreeGroup X) :
    ∀ p, wordSum π (fun a q => wordSum π' c' (Φ (FreeGroup.of a)) (θ q)) W p =
      wordSum π' c' (Φ W) (θ p) := by
  have hmap : ∀ u, θ (FreeGroup.lift π u) = FreeGroup.lift π' (Φ u) := fun u =>
    DFunLike.congr_fun (FreeGroup.ext_hom (θ.comp (FreeGroup.lift π))
      ((FreeGroup.lift π').comp Φ) fun a => by simpa using hθ a) u
  induction W using FreeGroup.induction_on with
  | C1 => intro p; simp [wordSum_one]
  | of a => intro p; simp [wordSum_of]
  | inv_of a ih =>
    intro p
    rw [wordSum_inv, ih, map_inv, wordSum_inv, map_mul, map_inv, hmap]
  | mul u v hu hv =>
    intro p
    rw [wordSum_mul, hu, hv, map_mul Φ, wordSum_mul, map_mul θ, hmap]

/-- If each letter has finitely many non-zero values, so does each word. -/
theorem finite_wordSum_ne_zero (π : X → G) {c : X → G → ℝ}
    (hc : ∀ a, {p | c a p ≠ 0}.Finite) (W : FreeGroup X) :
    {p | wordSum π c W p ≠ 0}.Finite := by
  induction W using FreeGroup.induction_on with
  | C1 => simp [wordSum_one]
  | of a => simpa [wordSum_of] using hc a
  | inv_of a ih =>
    refine (ih.preimage (f := fun p => p * (FreeGroup.lift π (FreeGroup.of a))⁻¹)
      (mul_left_injective _).injOn).subset fun p hp => ?_
    simpa [wordSum_inv] using hp
  | mul u v hu hv =>
    refine (hu.union (hv.preimage (f := fun p => p * FreeGroup.lift π u)
      (mul_left_injective _).injOn)).subset fun p hp => ?_
    simp only [Set.mem_ofPred_eq, wordSum_mul] at hp
    by_contra hne
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_preimage, not_or, not_not] at hne
    exact hp (by rw [hne.1, hne.2, add_zero])

/-- The totals of a product: crossed in the signs, where the sums are finitely supported. -/
theorem signedTotal_mul (sgn : G →* ℤˣ) (π : X → G) (c : X → G → ℝ) {u v : FreeGroup X}
    (hu : {p | wordSum π c u p ≠ 0}.Finite) (hv : {p | wordSum π c v p ≠ 0}.Finite) :
    signedTotal sgn π c (u * v) = signedTotal sgn π c u +
      ((sgn (FreeGroup.lift π u) : ℤ) : ℝ) * signedTotal sgn π c v := by
  set g := FreeGroup.lift π u
  have hu' : (Function.support fun p => ((sgn p : ℤ) : ℝ) * wordSum π c u p).Finite :=
    hu.subset fun p hp => right_ne_zero_of_mul hp
  have hv' : (Function.support fun p => ((sgn p : ℤ) : ℝ) * wordSum π c v (p * g)).Finite :=
    (hv.preimage (f := fun p => p * g) (mul_left_injective g).injOn).subset fun p hp =>
      right_ne_zero_of_mul hp
  have hsq : ∀ x : ℤˣ, ((x : ℤ) : ℝ) * ((x : ℤ) : ℝ) = 1 := fun x => by
    rcases Int.units_eq_one_or x with h | h <;> simp [h]
  rw [signedTotal, finsum_congr fun p => by rw [wordSum_mul, mul_add],
    finsum_add_distrib hu' hv', signedTotal, signedTotal, mul_finsum']
  swap
  · exact hv.subset fun p hp => right_ne_zero_of_mul hp
  congr 1
  rw [← finsum_comp_equiv (Equiv.mulRight g)
    (f := fun p => ((sgn g : ℤ) : ℝ) * (((sgn p : ℤ) : ℝ) * wordSum π c v p))]
  refine finsum_congr fun p => ?_
  simp only [Equiv.coe_mulRight, map_mul, Units.val_mul, Int.cast_mul]
  linear_combination -(((sgn p : ℤ) : ℝ) * wordSum π c v (p * g)) * hsq (sgn g)

end NormalSurfaces.SeifertClass
