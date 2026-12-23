/-
The angle between a Lagrangian subspace and a turning line at the trivial character.
-/
import Canon.Lemmas.Gauge.SpecialUnitary
import Canon.Lemmas.Walker.Frames.Handlebody
import Canon.Lemmas.Walker.Turning.Logarithm
import Canon.Lemmas.Walker.Turning.MeetMatrix
import Canon.Lemmas.Walker.Turning.SweepArgument
import Canon.Lemmas.Walker.Turning.Transverse

/-!
# A turning line at the trivial character

At the trivial character the normal vectors of a handlebody are the complex combinations of the real
homomorphisms that extend to it.  We compute how the angle between this space and a product of real
lines changes when the line of one handle turns and never meets the space.

## Main results

* `ComparisonTheorems.Walker.meetingAngle_angleSide_add`
* `ComparisonTheorems.Walker.eq_zero_of_mem_angleSide`
* `ComparisonTheorems.Walker.normalVectors_movedRestrictions_one`
-/

open Complex Function Set Matrix
open scoped Real

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ} {F : Type*} [Group F] {a b : Fin g → F}

/-- **The angle between a Lagrangian subspace and a turning line.**  On the handle `j` the line with
the angle `φ` turns from that on which the first generator is trivial to that on which the second
one is; on the other handles the second generator is trivial.  While the product of these lines does
not meet the space `L`, its angle with `L` changes as `-φ / π`. -/
theorem meetingAngle_angleSide_add (B : FreeGroupBasis (Fin g ⊕ Fin g) F)
    (ha : ∀ i, B (Sum.inl i) = a i) (hb : ∀ i, B (Sum.inr i) = b i) {j : Fin g} {L : Set (F → ℂ)}
    (hL : ∀ z ∈ L, IsCrossed (character 0) z) {V : unitaryGroup (Fin g) ℂ}
    (hV : HasMatrix a b 0 V.1 L)
    (h : ∀ φ ∈ Icc (-(π / 2)) 0, ∀ z ∈ L,
      z ∈ angleSide a b 0 (update 1 j (Real.cos φ)) (update 0 j (Real.sin φ)) → z = 0)
    {φ φ' : ℝ} (hφ : φ ∈ Icc (-(π / 2)) 0) (hφ' : φ' ∈ Icc (-(π / 2)) 0) :
    meetingAngle a b 0 L
          (angleSide a b 0 (update 1 j (Real.cos φ)) (update 0 j (Real.sin φ))) + φ / π =
      meetingAngle a b 0 L
          (angleSide a b 0 (update 1 j (Real.cos φ')) (update 0 j (Real.sin φ'))) + φ' / π := by
  have := Subtype.preconnectedSpace (isPreconnected_Icc (a := -(π / 2)) (b := (0 : ℝ)))
  let ψ (φ : ℝ) : Fin g → ℝ := Pi.single j φ
  have h1 (φ : ℝ) : (update 1 j (Real.cos φ) : Fin g → ℝ) = (fun i => Real.cos (ψ φ i)) ∧
      (update 0 j (Real.sin φ) : Fin g → ℝ) = fun i => Real.sin (ψ φ i) := by
    constructor <;> funext i <;> rcases eq_or_ne i j with rfl | hi <;> simp [ψ, *]
  let W (φ : ℝ) : unitaryGroup (Fin g) ℂ :=
    ⟨diagonal fun i => exp (I * (π + 2 * ψ φ i : ℝ)), Gauge.diagonal_exp_mem_unitaryGroup _⟩
  have hW (φ : ℝ) : HasMatrix a b 0 (W φ).1
      (angleSide a b 0 (update 1 j (Real.cos φ)) (update 0 j (Real.sin φ))) := by
    rw [(h1 φ).1, (h1 φ).2]
    have h2 (i : Fin g) := handleForm_angleVector (x := (0 : Additive F →+ ℝ) (.ofMul (a i)))
      (y := (0 : Additive F →+ ℝ) (.ofMul (b i))) (X := Real.cos (ψ φ i)) (Y := Real.sin (ψ φ i))
      (by simp) (by
        by_contra! h3
        simpa [h3] using Real.cos_sq_add_sin_sq (ψ φ i))
    refine hasMatrix_diagonal B ha hb (fun i => (h2 i).1) fun i => (h2 i).2.trans ?_
    congr 1
    generalize ψ φ i = ψ
    simp only [AddMonoidHom.zero_apply, add_zero, mul_zero, round_zero, Int.cast_zero, zpow_zero,
      ofReal_zero, neg_zero, zero_mul, exp_zero, one_mul]
    have h3 : (Real.cos ψ - Real.sin ψ * I : ℂ) = exp (-(ψ * I)) := by
      rw [ofReal_cos, ofReal_sin, ← neg_mul, exp_mul_I, cos_neg, sin_neg]
      ring
    rw [h3, ofReal_cos, ofReal_sin, ← exp_mul_I, ← exp_sub, ← exp_add_pi_mul_I]
    congr 1
    push_cast
    ring
  have hc : Continuous W := by
    refine Continuous.subtype_mk (Continuous.matrix_diagonal (continuous_pi fun i => ?_)) _
    have := (continuous_single (A := fun _ : Fin g => ℝ) j)
    fun_prop
  let D (φ : ℝ) : ℝ := g / 2 + φ / π
  have hD : IsArgument a b (fun _ : Icc (-(π / 2)) 0 => (0 : Additive F →+ ℝ))
      (fun φ => angleSide a b 0 (update 1 j (Real.cos φ)) (update 0 j (Real.sin φ)))
      fun φ => D φ := by
    refine ⟨by fun_prop, fun φ => ⟨_, hW φ, ?_⟩⟩
    rw [det_diagonal, ← exp_sum, ← Finset.mul_sum, ← ofReal_sum, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_pi_single', if_pos (Finset.mem_univ j)]
    congr 1
    simp only [D, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  have hA : IsArgument a b (fun _ : Icc (-(π / 2)) 0 => (0 : Additive F →+ ℝ)) (fun _ => L)
      fun _ => arg V.1.det / (2 * π) := by
    refine ⟨continuous_const, fun _ => ⟨_, hV, ?_⟩⟩
    have h3 := congrArg Subtype.val (Circle.exp_arg (unitaryDet V))
    rw [Circle.coe_exp] at h3
    refine h3.symm.trans (congrArg exp ?_)
    push_cast
    field_simp
    rfl
  have h3 := hA.sub_sub_meetingAngle_eq (V := .const _ V)
    (W := (⟨fun φ => W φ, by fun_prop⟩ : C(Icc (-(π / 2)) 0, unitaryGroup (Fin g) ℂ)))
    (fun _ => hV) (fun φ => hW φ) hD (fun p y hy => ?_) ⟨φ, hφ⟩ ⟨φ', hφ'⟩
  · simp only [D] at h3
    linarith
  · obtain ⟨z, hz, rfl⟩ : y ∈ coordinate a b 0 1 '' L := hV.1 ▸ mem_univ _
    obtain ⟨w, hw, h4⟩ : coordinate a b 0 1 z ∈ coordinate a b 0 1 '' _ := (hW p).1 ▸ mem_univ _
    obtain rfl : w = z := eq_of_coordinate_eq (B := B) (funext fun i => (ha i).symm)
      (funext fun i => (hb i).symm) hw.1 (hL z hz) h4 (by
        rw [hV.2 z hz, (hW p).2 w hw, h4]
        exact hy.symm)
    rw [h p p.2 w hz hw, map_zero]

/-- Let the values of a space `E` of real homomorphisms at the second generators determine them, and
let the intersection form vanish on it.  If one of its members is positive at both generators of the
handle `j` and vanishes at the other second generators, then the complex combinations of `E` have
only zero in common with the product of lines. -/
theorem eq_zero_of_mem_angleSide {E : Type*} [AddCommGroup E] [Module ℝ E]
    {l : E →ₗ[ℝ] Additive F →+ ℝ} (hl : ∀ x y, intersectionForm a b (l x) (l y) = 0)
    (hl' : ∀ x, (∀ i, l x (.ofMul (b i)) = 0) → l x = 0) {j : Fin g} {x₀ : E}
    (h₀ : ∀ i ≠ j, l x₀ (.ofMul (b i)) = 0) (ha : 0 < l x₀ (.ofMul (a j)))
    (hb : 0 < l x₀ (.ofMul (b j))) {φ : ℝ} (hφ : φ ∈ Icc (-(π / 2)) 0) {x y : E} {z : F → ℂ}
    (hz : ∀ γ, z γ = l x (.ofMul γ) + l y (.ofMul γ) * I)
    (h : z ∈ angleSide a b 0 (update 1 j (Real.cos φ)) (update 0 j (Real.sin φ))) : z = 0 := by
  have key (w : E) (r : ℝ) (h1 : ∀ i ≠ j, l w (.ofMul (b i)) = 0)
      (h2 : l w (.ofMul (a j)) = r * Real.cos φ) (h3 : l w (.ofMul (b j)) = r * Real.sin φ) :
      l w = 0 := by
    have h4 := hl w x₀
    rw [intersectionForm, Finset.sum_eq_single j (fun i _ hi => by rw [h₀ i hi, h1 i hi]; ring)
      (by simp), h2, h3] at h4
    have h5 : 0 < Real.cos φ * l x₀ (.ofMul (b j)) - Real.sin φ * l x₀ (.ofMul (a j)) := by
      have h6 := Real.pi_pos
      have h7 := Real.cos_nonneg_of_mem_Icc ⟨hφ.1, by linarith [hφ.2]⟩
      have h8 := Real.sin_nonpos_of_nonpos_of_neg_pi_le hφ.2 (by linarith [hφ.1])
      rcases h7.lt_or_eq with h7 | h7
      · nlinarith
      · have h9 : Real.sin φ < 0 := h8.lt_of_ne fun h9 => by
          simpa [← h7, h9] using Real.cos_sq_add_sin_sq φ
        nlinarith
    have h6 : r = 0 := by
      refine (mul_eq_zero.1 (?_ : r * (Real.cos φ * l x₀ (.ofMul (b j)) -
        Real.sin φ * l x₀ (.ofMul (a j))) = 0)).resolve_right h5.ne'
      linear_combination h4
    refine hl' w fun i => ?_
    rcases eq_or_ne i j with rfl | hi
    · rw [h3, h6, zero_mul]
    · exact h1 i hi
  have h1 (i : Fin g) : ∃ c : ℂ, z (a i) = c * (update 1 j (Real.cos φ) : Fin g → ℝ) i ∧
      z (b i) = c * (update 0 j (Real.sin φ) : Fin g → ℝ) i := by
    obtain ⟨c, hc⟩ := h.2 i
    refine ⟨c, ?_⟩
    simpa [handleValue, squareCharacter_character, angleVector, Prod.ext_iff] using hc
  obtain ⟨c, h2, h3⟩ := h1 j
  rw [hz, update_self] at h2 h3
  have h4 (i : Fin g) (hi : i ≠ j) : l x (.ofMul (b i)) = 0 ∧ l y (.ofMul (b i)) = 0 := by
    obtain ⟨c, -, h4⟩ := h1 i
    rw [hz, update_of_ne hi] at h4
    exact ⟨by simpa using congrArg re h4, by simpa using congrArg im h4⟩
  have h5 := key x c.re (fun i hi => (h4 i hi).1) (by simpa [-ofReal_cos] using congrArg re h2)
    (by simpa [-ofReal_sin] using congrArg re h3)
  have h6 := key y c.im (fun i hi => (h4 i hi).2) (by simpa [-ofReal_cos] using congrArg im h2)
    (by simpa [-ofReal_sin] using congrArg im h3)
  funext γ
  simp [hz, h5, h6]

/-- At the trivial character the normal vectors of a handlebody are the complex combinations of the
real homomorphisms that extend to it. -/
theorem normalVectors_movedRestrictions_one {ι Γ G : Type*} [Fintype ι] [Group Γ] [Group G]
    (x : FreeGroupBasis ι G) {p : F →* Γ} (hp : Surjective p) {q : Γ →* G} (hq : Surjective q) :
    normalVectors (movedRestrictions p q id) 1 = {z | ∃ y w : ι → ℝ, ∀ γ, z γ =
      basisLogarithm x (q.comp p) y (.ofMul γ) + basisLogarithm x (q.comp p) w (.ofMul γ) * I} := by
  have h1 (y w : ι → ℝ) : IsCrossed (1 : G →* Circle) fun γ =>
      (basisLogarithm x (.id G) y (.ofMul γ) + basisLogarithm x (.id G) w (.ofMul γ) * I : ℂ) := by
    intro γ δ
    simp only [ofMul_mul, map_add, MonoidHom.one_apply, Circle.coe_one]
    push_cast
    ring
  have h2 := normalVectors_movedRestrictions_id hp hq x 1
  rw [MonoidHom.one_comp] at h2
  rw [h2]
  ext z
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨fun i => (z (x i)).re, fun i => (z (x i)).im, fun γ => ?_⟩
    refine congrFun (isCrossed_ext x hz (h1 _ _) fun i => ?_) (q.comp p γ)
    simp [basisLogarithm]
  · rintro ⟨y, w, h⟩
    exact ⟨_, mem_ofPred.2 (h1 y w), funext fun γ => (h γ).symm⟩

end ComparisonTheorems.Walker
