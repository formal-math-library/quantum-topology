import Canon.Other.Proofs.FiniteType.Associator
import Canon.Other.Proofs.Lemmas.FiniteType.Associator.Substitution
import Canon.Other.Proofs.Lemmas.FiniteType.Completion.DegreeCongruence

/-!
# Associators and twists that agree below a degree

Two associators that agree below degree `n` differ in degree `n` by an element that every
deletion kills, that the exchange of the outer strands negates, whose coboundary vanishes and
whose cyclic sum vanishes. Twisting by `1 + f`, with `f` of degree `n`, changes this difference by
the coboundary of `f`, and a sequence of such twists has a limit.
-/

noncomputable section

namespace Canon.FiniteType

open GradedCompletion

variable {R : Type*} [CommRing R] {m n : ℕ}

namespace ChordSeries

theorem component_zero_of_isStronglyInvertible {Φ : ChordSeries R 3}
    (h : IsStronglyInvertible Φ) : GradedCompletion.component 0 Φ = 1 :=
  component_zero_eq_one_iff.2 (component_zero_of_pullStrands (0 : Fin 3).succAbove (by
    rw [show pullStrands (0 : Fin 3).succAbove Φ = 1 from h 0, component_zero_one]))

/-- The part of order `n` of a product moves linearly with the factors. -/
theorem component_mul_sub_mul {x x' y y' : ChordSeries R m} (hx : x' - x ∈ degreeGE n)
    (hy : y' - y ∈ degreeGE n) (hx₀ : GradedCompletion.component 0 x = 1)
    (hy₀ : GradedCompletion.component 0 y' = 1) :
    component R m n (x' * y' - x * y) =
      component R m n (x' - x) + component R m n (y' - y) := by
  simp only [component, LinearMap.comp_apply,
    GradedCompletion.component_mul_sub_mul hx hy hx₀ hy₀, map_add]

variable {Φ Ψ : ChordSeries R 3}

theorem deleteStrand_component_sub (hΦ : IsStronglyInvertible Φ) (hΨ : IsStronglyInvertible Ψ)
    (i : Fin 3) : FramedChordSpace.deleteStrand i (component R 3 n (Ψ - Φ)) = 0 := by
  rw [FramedChordSpace.deleteStrand, ← component_pullStrands, map_sub,
    show pullStrands i.succAbove Ψ = 1 from hΨ i, show pullStrands i.succAbove Φ = 1 from hΦ i,
    sub_self, map_zero]

theorem skew_component_sub (hΦ : IsSkewSymmetric Φ) (hΨ : IsSkewSymmetric Ψ)
    (hΦ₀ : GradedCompletion.component 0 Φ = 1) (hΨ₀ : GradedCompletion.component 0 Ψ = 1)
    (h : Ψ - Φ ∈ degreeGE n) :
    FramedChordSpace.permuteStrands (Equiv.swap 0 2) (component R 3 n (Ψ - Φ)) =
      -component R 3 n (Ψ - Φ) := by
  have hP : permuteStrands (Equiv.swap (0 : Fin 3) 2) Ψ -
      permuteStrands (Equiv.swap (0 : Fin 3) 2) Φ ∈ degreeGE n := by
    rw [← map_sub]
    exact extendStrands_mem_degreeGE _ h
  have key := component_mul_sub_mul h hP hΦ₀ (component_zero_extendStrands _ hΨ₀)
  rw [hΦ.1, hΨ.1, sub_self, map_zero, ← map_sub, permuteStrands, component_extendStrands] at key
  exact eq_neg_of_add_eq_zero_right key.symm

theorem coboundary_component_sub (hΦ : SatisfiesPentagon Φ) (hΨ : SatisfiesPentagon Ψ)
    (hΦ₀ : GradedCompletion.component 0 Φ = 1) (hΨ₀ : GradedCompletion.component 0 Ψ = 1)
    (h : Ψ - Φ ∈ degreeGE n) :
    FramedChordSpace.extendStrands (Fin.succEmb 3) (component R 3 n (Ψ - Φ)) +
        FramedChordSpace.doubleStrand 1 (component R 3 n (Ψ - Φ)) +
        FramedChordSpace.extendStrands Fin.castSuccEmb (component R 3 n (Ψ - Φ)) =
      FramedChordSpace.doubleStrand 2 (component R 3 n (Ψ - Φ)) +
        FramedChordSpace.doubleStrand 0 (component R 3 n (Ψ - Φ)) := by
  have hi : idTensor Ψ - idTensor Φ ∈ degreeGE n := by
    rw [← map_sub]; exact extendStrands_mem_degreeGE _ h
  have ht : tensorId Ψ - tensorId Φ ∈ degreeGE n := by
    rw [← map_sub]; exact extendStrands_mem_degreeGE _ h
  have hd : ∀ i : Fin 3, doubleStrand i Ψ - doubleStrand i Φ ∈ degreeGE n := fun i => by
    rw [← map_sub]; exact pullStrands_mem_degreeGE _ h
  have hd₀ : ∀ i : Fin 3, GradedCompletion.component 0 (doubleStrand i Ψ) = 1 := fun i =>
    component_zero_pullStrands _ hΨ₀
  have hl := component_mul_sub_mul (GradedCompletion.mul_sub_mul_mem_degreeGE hi (hd 1)) ht
    (component_zero_mul_eq_one (x := idTensor Φ) (component_zero_extendStrands _ hΦ₀)
      (component_zero_pullStrands _ hΦ₀ : GradedCompletion.component 0 (doubleStrand 1 Φ) = 1))
    (component_zero_extendStrands _ hΨ₀)
  rw [component_mul_sub_mul hi (hd 1) (component_zero_extendStrands _ hΦ₀) (hd₀ 1)] at hl
  have hr := component_mul_sub_mul (hd 2) (hd 0)
    (component_zero_pullStrands _ hΦ₀) (hd₀ 0)
  rw [show idTensor Ψ * doubleStrand 1 Ψ * tensorId Ψ -
      idTensor Φ * doubleStrand 1 Φ * tensorId Φ =
      doubleStrand 2 Ψ * doubleStrand 0 Ψ - doubleStrand 2 Φ * doubleStrand 0 Φ from
    congrArg₂ (· - ·) hΨ hΦ, hr] at hl
  simpa only [← map_sub, idTensor, tensorId, doubleStrand, FramedChordSpace.doubleStrand,
    component_extendStrands, component_pullStrands] using hl.symm

variable [Algebra ℚ R]

theorem component_zero_expHalfChord (i j : Fin m) :
    GradedCompletion.component 0 (expHalfChord (R := R) i j) = 1 :=
  component_zero_exp _ _

theorem hexagon_component_sub (hΦ : SatisfiesHexagon Φ) (hΨ : SatisfiesHexagon Ψ)
    (hΦ₀ : GradedCompletion.component 0 Φ = 1) (hΨ₀ : GradedCompletion.component 0 Ψ = 1)
    (h : Ψ - Φ ∈ degreeGE n) :
    FramedChordSpace.permuteStrands (finRotate 3) (component R 3 n (Ψ - Φ)) +
        component R 3 n (Ψ - Φ) =
      FramedChordSpace.permuteStrands (Equiv.swap 0 1) (component R 3 n (Ψ - Φ)) := by
  have hp : ∀ σ : Equiv.Perm (Fin 3), permuteStrands σ Ψ - permuteStrands σ Φ ∈ degreeGE n :=
    fun σ => by rw [← map_sub]; exact extendStrands_mem_degreeGE _ h
  have hz : ∀ x : ChordSeries R 3, x - x ∈ degreeGE n := fun x => by
    rw [sub_self]; exact zero_mem _
  have hD : GradedCompletion.component 0
      (doubleStrand 1 (expHalfChord (R := R) (0 : Fin 2) 1)) = 1 :=
    component_zero_pullStrands _ (component_zero_expHalfChord 0 1)
  have hl := component_mul_sub_mul
    (GradedCompletion.mul_sub_mul_mem_degreeGE (hp (finRotate 3))
      (hz (doubleStrand 1 (expHalfChord 0 1)))) h
    (component_zero_mul_eq_one (x := permuteStrands (finRotate 3) Φ)
      (component_zero_extendStrands _ hΦ₀) hD) hΨ₀
  rw [component_mul_sub_mul (hp _) (hz _) (component_zero_extendStrands _ hΦ₀) hD] at hl
  have hr := component_mul_sub_mul
    (GradedCompletion.mul_sub_mul_mem_degreeGE (hz (expHalfChord (0 : Fin 3) 2))
      (hp (Equiv.swap 0 1))) (hz (expHalfChord 0 1))
    (component_zero_mul_eq_one (component_zero_expHalfChord (R := R) (0 : Fin 3) 2)
      (y := permuteStrands (Equiv.swap 0 1) Φ) (component_zero_extendStrands _ hΦ₀))
    (component_zero_expHalfChord 0 1)
  rw [component_mul_sub_mul (hz _) (hp _) (component_zero_expHalfChord 0 2)
    (component_zero_extendStrands _ hΨ₀)] at hr
  rw [show permuteStrands (finRotate 3) Ψ * doubleStrand 1 (expHalfChord 0 1) * Ψ -
      permuteStrands (finRotate 3) Φ * doubleStrand 1 (expHalfChord 0 1) * Φ =
      expHalfChord 0 2 * permuteStrands (Equiv.swap 0 1) Ψ * expHalfChord 0 1 -
        expHalfChord 0 2 * permuteStrands (Equiv.swap 0 1) Φ * expHalfChord 0 1 from
    congrArg₂ (· - ·) hΨ hΦ, hr] at hl
  simpa only [← map_sub, sub_self, map_zero, add_zero, zero_add, permuteStrands,
    FramedChordSpace.permuteStrands, component_extendStrands] using hl.symm

/-- The difference of two associators that agree below degree `n` has vanishing cyclic sum in
degree `n`. -/
theorem cyclic_component_sub (hΦ : IsAssociator Φ) (hΨ : IsAssociator Ψ)
    (h : Ψ - Φ ∈ degreeGE n) :
    component R 3 n (Ψ - Φ) +
        FramedChordSpace.permuteStrands (finRotate 3) (component R 3 n (Ψ - Φ)) +
        FramedChordSpace.permuteStrands (finRotate 3)
          (FramedChordSpace.permuteStrands (finRotate 3) (component R 3 n (Ψ - Φ))) = 0 := by
  have hΦ₀ := component_zero_of_isStronglyInvertible hΦ.1
  have hΨ₀ := component_zero_of_isStronglyInvertible hΨ.1
  have hs := skew_component_sub hΦ.2.1 hΨ.2.1 hΦ₀ hΨ₀ h
  have hx := hexagon_component_sub hΦ.2.2.2.1 hΨ.2.2.2.1 hΦ₀ hΨ₀ h
  have e : FramedChordSpace.permuteStrands (finRotate 3) (FramedChordSpace.permuteStrands
      (finRotate 3) (FramedChordSpace.permuteStrands (Equiv.swap 0 2)
        (component R 3 n (Ψ - Φ)))) =
      FramedChordSpace.permuteStrands (Equiv.swap 0 1) (component R 3 n (Ψ - Φ)) := by
    simp only [FramedChordSpace.permuteStrands, FramedChordSpace.extendStrands_extendStrands]
    congr 2
    ext s
    fin_cases s <;> decide
  rw [hs, map_neg, map_neg, ← hx] at e
  rw [add_comm (component R 3 n (Ψ - Φ)), ← e, neg_add_cancel]

end ChordSeries

end Canon.FiniteType
