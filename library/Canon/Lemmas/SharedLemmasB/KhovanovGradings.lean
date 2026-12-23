/-
The grading of Khovanov's algebra and that of the universal rank two Frobenius system.
-/
import Canon.Khovanov.RankTwoGrading
import Canon.Topology.Knot.Khovanov.Frobenius

/-!
# Two gradings of Khovanov's algebra

The algebra `ℤ[X] / X²` is what is left of `ℤ[c][X] / X²` at `c = 0`, and of the universal rank two
system `ℤ[h, t][X] / (X² - h X - t)` at `h = t = 0`.  Both systems are graded.  The gradings that
they leave on `ℤ[X] / X²` differ by the change `n ↦ 1 - n` of the degree: the first has `1` in
degree `1` and `X` in degree `-1`, the second `1` in degree `0` and `X` in degree `2`.

## Main definitions

* `SharedLemmasB.KhovanovGradings.ofGroundRing`: the homomorphism with `c ↦ 0`.
* `SharedLemmasB.KhovanovGradings.ofUniversal`: the homomorphism with `h, t ↦ 0`.

## Main results

* `SharedLemmasB.KhovanovGradings.image_frobeniusGrading`,
  `SharedLemmasB.KhovanovGradings.image_universalAlgebraGrading`: the images of the parts.
-/

noncomputable section

open KhovanovB MvPolynomial TrivSqZeroExt
open scoped QuadraticAlgebra

namespace SharedLemmasB.KhovanovGradings

/-- The homomorphism from `ℤ[c][X] / X²` to `ℤ[X] / X²` with `c ↦ 0`. -/
def ofGroundRing : DualNumber Khovanov.GroundRing →+* DualNumber ℤ where
  toFun a := inl (constantCoeff a.fst) + inr (constantCoeff a.snd)
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

/-- The homomorphism from `ℤ[h, t][X] / (X² - h X - t)` to `ℤ[X] / X²` with `h, t ↦ 0`. -/
def ofUniversal :
    QuadraticAlgebra (MvPolynomial (Fin 2) ℤ) universalT universalH →+* DualNumber ℤ where
  toFun a := inl (constantCoeff a.re) + inr (constantCoeff a.im)
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

/-- The constant terms of the polynomials of a given weight. -/
theorem exists_constantCoeff_eq_iff {σ : Type*} (w : σ → ℤ) (n z : ℤ) :
    (∃ p ∈ weightedHomogeneousSubmodule ℤ w n, constantCoeff p = z) ↔ n = 0 ∨ z = 0 := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine or_iff_not_imp_right.2 fun h => ?_
    have := hp h
    simpa using this.symm
  · rintro (rfl | rfl)
    · exact ⟨C z, isWeightedHomogeneous_C w z, constantCoeff_C _ z⟩
    · exact ⟨0, zero_mem _, map_zero _⟩

/-- The parts of Khovanov's algebra by coordinates. -/
theorem mem_grading_iff (n : ℤ) (a : DualNumber ℤ) :
    a ∈ Khovanov.grading ℤ n ↔ (n = 1 ∨ a.fst = 0) ∧ (n = -1 ∨ a.snd = 0) := by
  rw [Khovanov.grading]
  split_ifs with h1 h2
  · rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨z, rfl⟩
      simp [h1]
    · rintro ⟨-, h⟩
      exact ⟨a.fst, by ext <;> simp [h.resolve_left (by omega)]⟩
  · rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨z, rfl⟩
      simp [h2]
    · rintro ⟨h, -⟩
      exact ⟨a.snd, by ext <;> simp [h.resolve_left h1]⟩
  · simp [h1, h2, TrivSqZeroExt.ext_iff]

/-- At `c = 0` the parts of the grading of `ℤ[c][X] / X²` become those of `ℤ[X] / X²`. -/
theorem image_frobeniusGrading (n : ℤ) :
    ofGroundRing '' (Khovanov.frobeniusGrading n : Set (DualNumber Khovanov.GroundRing)) =
      Khovanov.grading ℤ n := by
  ext a
  rw [SetLike.mem_coe, mem_grading_iff, ← sub_eq_zero (a := n), ← sub_eq_zero (a := n) (b := -1),
    sub_neg_eq_add, ← exists_constantCoeff_eq_iff (fun _ : Unit => (2 : ℤ)),
    ← exists_constantCoeff_eq_iff (fun _ : Unit => (2 : ℤ))]
  constructor
  · rintro ⟨b, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨_, h1, by simp [ofGroundRing]⟩, ⟨_, h2, by simp [ofGroundRing]⟩⟩
  · rintro ⟨⟨p, hp, h1⟩, ⟨r, hr, h2⟩⟩
    refine ⟨inl p + inr r, ⟨?_, ?_⟩, by ext <;> simp [ofGroundRing, h1, h2]⟩
    · rwa [fst_add, fst_inl, fst_inr, add_zero]
    · rwa [snd_add, snd_inl, snd_inr, zero_add]

/-- At `h = t = 0` the part of degree `n` of the universal system becomes the part of degree
`1 - n` of `ℤ[X] / X²`. -/
theorem image_universalAlgebraGrading (n : ℤ) :
    ofUniversal '' (universalAlgebraGrading n : Set _) = (Khovanov.grading ℤ (1 - n) : Set _) := by
  ext a
  rw [SetLike.mem_coe, mem_grading_iff, show (1 - n = 1 ↔ n = 0) by omega,
    show (1 - n = -1 ↔ n - 2 = 0) by omega, ← exists_constantCoeff_eq_iff ![(2 : ℤ), 4],
    ← exists_constantCoeff_eq_iff ![(2 : ℤ), 4]]
  constructor
  · rintro ⟨b, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨_, h1, by simp [ofUniversal]⟩, ⟨_, h2, by simp [ofUniversal]⟩⟩
  · rintro ⟨⟨p, hp, h1⟩, ⟨r, hr, h2⟩⟩
    exact ⟨⟨p, r⟩, ⟨hp, hr⟩, by ext <;> simp [ofUniversal, h1, h2]⟩

end SharedLemmasB.KhovanovGradings
