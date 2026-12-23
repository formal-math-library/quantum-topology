/-
The shifts at which the twist of two modules is defined and intertwines.
-/
import Canon.Lemmas.QuantumGroup.GTL.Tensor.GammaPsi
import Canon.Lemmas.QuantumGroup.GTL.Tensor.Intertwine
import Canon.Lemmas.QuantumGroup.GTL.Tensor.ModuleTensor
import Canon.Lemmas.QuantumGroup.GTL.Tensor.RMatrix

/-!
# Admissible shifts of two modules

`IsTensorShift C ħ l c σ V W P K s` collects what the tensor product `V ⊗_s W` and the twist of
sign `σ` at `s` need: `s` separates the bounds `P` of the two modules, keeps their union
non-congruent, and lies where the solution of the difference equation is regular.  At such a shift
the twist is invertible and moves past the currents; outside a discrete set every shift is one.

## Main results

* `QuantumGroup.GTL.IsTensorShift.moves`
* `QuantumGroup.GTL.exists_eventually_isTensorShift`
-/

noncomputable section

open Filter Topology Finset
open scoped Matrix.Norms.Operator TensorProduct ModuleCat

namespace QuantumGroup.GTL

open Yangian

universe u v w

variable {I : Type u} [Fintype I] {C : CartanDatum I} {ħ : ℂ} {l : ℕ}
  {c : I → I → LaurentPolynomial ℤ} {σ : Bool}

section Pair

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [FiniteDimensional ℂ R]
  {π : RepPair C ħ R} {P : Bool → I → Finset ℂ} {K : ℕ}

/-- **The twist moves past the currents at a slot shift in the regular set of any exceptional
set of the step.** -/
theorem RepPair.IsSlotShift.moves_twistElt [DecidableEq I] {s : ℂ} (hs : π.IsSlotShift P K s)
    (h : ∀ b, IsPoleBound (π.rep b) (P b) K) (hc : C.IsTCartanInverse l c)
    (hlħ : (l * ħ : ℂ) ≠ 0) (hω : ∀ t : ℝ, t ≤ 0 → stepShift ħ l σ ≠ t) {F : Finset ℂ}
    (hF : IsStep (π.step l c σ) (π.stepVal l c σ) (sgn σ • π.stepLog l c 2) F)
    (hsF : s ∈ regStepSet F (stepShift ħ l σ)) (b ε : Bool) (k : I) {p : ℂ} (hp : p ∈ P b k) :
    Moves π.cartan.val (fun n => xPart (π.rep b) (P b) K ε k p n) K p (π.twistElt l c σ s)
      fun z => regProd 1 (π.slotMult P K b ε k) (sgn ε • π.log (!b) k 0) (slotDir b * z + s) := by
  classical
  obtain ⟨Q₀, hQ₀, -, hu, hmem⟩ := hs.exists_perSet h b k hp
  set Q : Finset ℂ := Q₀.image (slotDir b * ·)
  have hQ : IsRegular (π.slotMult P K b ε k) (sgn ε • π.log (!b) k 0) Q :=
    RepPair.isRegular_slotMult hQ₀ hu
  obtain ⟨Q', -, hm⟩ := RepPair.exists_isMovedBy h hc σ b ε hp
  have hm' : IsMovedBy π.cartan.val (fun n => xPart (π.rep b) (P b) K ε k p n) K p (slotDir b)
      (stepShift ħ l σ) (π.stepVal l c σ) (π.slotLog b ε k) (π.slotMult P K b ε k) Q :=
    ⟨hm.eq_zero, hm.ne_zero, hQ.analytic, hm.atInfty⟩
  have hsQ : slotDir b * p + s ∈ regSet 1 Q := fun n hn => by
    obtain ⟨q, hq, e⟩ := mem_image.1 hn
    have hd := slotDir_mul_self b
    cases b
    · exact hmem q hq (n + 1) (by
        simp only [slotDir, Bool.false_eq_true, if_false] at e ⊢
        push_cast
        linear_combination e)
    · exact hmem q hq (-(n + 1)) (by
        simp only [slotDir, if_true] at e ⊢
        push_cast
        linear_combination -e)
  rw [RepPair.twistElt, ← RepPair.neg_inv_smul_stepLog σ]
  refine hm'.moves_regStepSolution hF hω hQ (fun n₀ => ?_) hsF hsQ
  rw [RepPair.neg_inv_smul_stepLog]
  exact RepPair.stepResidue_mul h hc hlħ b ε hp n₀

end Pair

variable (C ħ) (V : Type v) [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
  [IsScalarTower ℂ (Yangian C ħ) V] [FiniteDimensional ℂ V]
  (W : Type w) [AddCommGroup W] [Module ℂ W] [Module (Yangian C ħ) W]
  [IsScalarTower ℂ (Yangian C ħ) W] [FiniteDimensional ℂ W]
  (P : Bool → I → Finset ℂ) (K : ℕ) (l c σ)

/-- The shift `s` is admissible for the tensor product of `V` and `W`, with poles bounded by `P`,
and for the twist of sign `σ`. -/
structure IsTensorShift (s : ℂ) : Prop where
  /-- A bound for the poles of the first module. -/
  bound_left : IsPoleBound (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] _) (P true) K
  /-- A bound for the poles of the second module. -/
  bound_right : IsPoleBound (Algebra.lsmul ℂ ℂ W : Yangian C ħ →ₐ[ℂ] _) (P false) K
  /-- The poles of the first module moved by `s` avoid those of the second. -/
  genericShift : IsGenericShift (P true) (P false) s
  /-- The poles of the tensor product are non-congruent. -/
  nonCongruent (i : I) :
    Complex.IsNonCongruent (((P true i).image (· + s) ∪ P false i : Finset ℂ) : Set ℂ)
  /-- The poles of either module avoid the degenerate values of the other one. -/
  slotShift : (RepPair.ofModules C ħ V W).IsSlotShift P K s
  /-- The solution of the difference equation is regular at `s`. -/
  regular : ∃ F : Finset ℂ,
    IsStep ((RepPair.ofModules C ħ V W).step l c σ) ((RepPair.ofModules C ħ V W).stepVal l c σ)
      (sgn σ • (RepPair.ofModules C ħ V W).stepLog l c 2) F ∧
    s ∈ regStepSet F (stepShift ħ l σ)

variable {C ħ V W P K l c σ} {s : ℂ}

/-- The bounds of the pair. -/
theorem IsTensorShift.bound (hs : IsTensorShift C ħ l c σ V W P K s) (b : Bool) :
    IsPoleBound ((RepPair.ofModules C ħ V W).rep b) (P b) K :=
  isPoleBound_ofModules hs.bound_left hs.bound_right b

/-- The bounds of the modules are non-congruent. -/
theorem IsTensorShift.nonCongruent_bound (hs : IsTensorShift C ħ l c σ V W P K s) :
    ∀ b i, Complex.IsNonCongruent (P b i : Set ℂ) := fun b i => by
  obtain ⟨h₁, h₂⟩ := isNonCongruent_of_union (hs.nonCongruent i)
  cases b
  exacts [h₂, h₁]

/-- The twist at an admissible shift moves past the currents of either module. -/
theorem IsTensorShift.moves [DecidableEq I] (hs : IsTensorShift C ħ l c σ V W P K s)
    (hc : C.IsTCartanInverse l c) (hlħ : (l * ħ : ℂ) ≠ 0)
    (hω : ∀ t : ℝ, t ≤ 0 → stepShift ħ l σ ≠ t) (b ε : Bool) (i : I) :
    ∀ p ∈ P b i, Moves (RepPair.ofModules C ħ V W).cartan.val
      (fun n => xPart ((RepPair.ofModules C ħ V W).rep b) (P b) K ε i p n) K p
      ((RepPair.ofModules C ħ V W).twistElt l c σ s)
      fun z => regProd 1 ((RepPair.ofModules C ħ V W).slotMult P K b ε i)
        (sgn ε • (RepPair.ofModules C ħ V W).log (!b) i 0) (slotDir b * z + s) :=
  fun _ hp =>
    let ⟨_, hF, hsF⟩ := hs.regular
    hs.slotShift.moves_twistElt hs.bound hc hlħ hω hF hsF b ε i hp

/-- The twist at an admissible shift is invertible. -/
theorem IsTensorShift.isUnit_twistElt (hs : IsTensorShift C ħ l c σ V W P K s)
    (hω : ∀ t : ℝ, t ≤ 0 → stepShift ħ l σ ≠ t) :
    IsUnit ((RepPair.ofModules C ħ V W).twistElt l c σ s) := by
  obtain ⟨F, hF, hsF⟩ := hs.regular
  have hu := hF.isUnit_regStepSolution hω hsF
  rwa [RepPair.neg_inv_smul_stepLog] at hu

/-- **Outside a discrete set every shift is admissible.** -/
theorem eventually_isTensorShift (hω : ∀ t : ℝ, t ≤ 0 → stepShift ħ l σ ≠ t)
    (hV : IsPoleBound (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] _) (P true) K)
    (hW : IsPoleBound (Algebra.lsmul ℂ ℂ W : Yangian C ħ →ₐ[ℂ] _) (P false) K)
    (hP : ∀ b i, Complex.IsNonCongruent (P b i : Set ℂ)) :
    ∀ᶠ s in codiscrete ℂ, IsTensorShift C ħ l c σ V W P K s := by
  obtain ⟨F, hF⟩ :=
    RepPair.exists_isStep (l := l) (c := c) (isPoleBound_ofModules hV hW) σ
  filter_upwards [eventually_isGenericShift (P true) (P false),
    eventually_all.2 fun i => eventually_isNonCongruent_union (P true i) (P false i)
      (hP true i) (hP false i),
    RepPair.eventually_isSlotShift (π := RepPair.ofModules C ħ V W)
      (isPoleBound_ofModules hV hW),
    regStepSet_mem_codiscrete hω F] with s h₁ h₂ h₃ h₄
  exact ⟨hV, hW, h₁, h₂, h₃, F, hF, h₄⟩

/-- Two modules with non-congruent poles have bounds for which almost every shift is admissible,
inside the poles of their series `ξ_i(u)`. -/
theorem exists_eventually_isTensorShift (hω : ∀ t : ℝ, t ≤ 0 → stepShift ħ l σ ≠ t)
    (V W : ModuleCat.{v} (Yangian C ħ)) [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (hV : ∀ i, Complex.IsNonCongruent (xiPoles C ħ V i))
    (hW : ∀ i, Complex.IsNonCongruent (xiPoles C ħ W i)) :
    ∃ (P : Bool → I → Finset ℂ) (K : ℕ),
      (∀ i, (P true i : Set ℂ) ⊆ xiPoles C ħ V i) ∧
      (∀ i, (P false i : Set ℂ) ⊆ xiPoles C ħ W i) ∧
      ∀ᶠ s in codiscrete ℂ, IsTensorShift C ħ l c σ V W P K s := by
  have hħ : ħ ≠ 0 := fun h0 => hω 0 le_rfl (by simp [stepShift, h0])
  obtain ⟨P, Q, K, hVb, hWb, hP, hQ⟩ := exists_isPoleBound_pair hħ V W
  exact ⟨fun b => if b then P else Q, K, hP, hQ, eventually_isTensorShift hω hVb hWb fun b i => by
    cases b
    exacts [isNonCongruent_mono (hW i) (hQ i), isNonCongruent_mono (hV i) (hP i)]⟩

end QuantumGroup.GTL

end
