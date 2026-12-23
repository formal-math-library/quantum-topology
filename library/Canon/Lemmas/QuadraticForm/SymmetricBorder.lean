/-
The form modulo `2` of an integer matrix with a symmetric border.
-/
import Canon.Lemmas.QuadraticForm.SignedCountDeterminant

/-!
# The form modulo `2` of an integer matrix with a symmetric border

A square integer matrix `M` has the quadratic form `x ↦ xᵀ M x` over `ZMod 2`.  This file treats
the matrices whose rows and columns are indexed by a sum `κ ⊕ τ`, where every entry with an
index in `τ` equals the transposed entry and the block indexed by `κ`, antisymmetrised, has
determinant `±1`.  Such are the matrices of the Seifert form of a surface bounded by a link, in
a basis made of curves crossing in pairs (indexed by `κ`) and of boundary curves (indexed by
`τ`).

* `QuadraticForm.polar_toQuadraticForm'_map_intCast`: the polar form of the form of `M`.
* `QuadraticForm.signedCount_toQuadraticForm'_eq_zero_iff_of_symm_border`: the form takes the
  values `0` and `1` equally often, that is, it is not proper, exactly when some diagonal entry
  with index in `τ` is odd.
-/

open Matrix

namespace QuadraticForm

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {τ : Type*} [Fintype τ] [DecidableEq τ]

/-- The polar form of the form modulo `2` of an integer matrix `M` pairs the vectors `x` and `y`
to `∑ i j, x i * (M i j + M j i) * y j`. -/
theorem polar_toQuadraticForm'_map_intCast {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (x y : ι → ZMod 2) :
    QuadraticMap.polar (Matrix.toQuadraticForm' (M.map (Int.cast : ℤ → ZMod 2))) x y =
      ∑ i, ∑ j, x i * ((M i j : ZMod 2) + (M j i : ZMod 2)) * y j := by
  rw [Matrix.toQuadraticForm', LinearMap.BilinMap.polar_toQuadraticMap,
    Matrix.toLinearMap₂'_apply, Matrix.toLinearMap₂'_apply]
  rw [Finset.sum_comm (f := fun i j => y i • x j • (M.map (Int.cast : ℤ → ZMod 2)) i j),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.map_apply, smul_eq_mul]
  ring

/-- **The form modulo `2` of a matrix with a symmetric border.**  Let `M` be an integer matrix
with rows and columns indexed by `κ ⊕ τ` such that every entry with an index in `τ` equals the
transposed entry, and such that the block indexed by `κ`, antisymmetrised, has determinant `±1`.
Then the quadratic form `x ↦ xᵀ M x` modulo `2` takes the values `0` and `1` equally often
exactly when some diagonal entry with index in `τ` is odd: the radical of the polar form is
spanned by the basis vectors with index in `τ`, and the form is additive on the radical. -/
theorem signedCount_toQuadraticForm'_eq_zero_iff_of_symm_border
    (M : Matrix (κ ⊕ τ) (κ ⊕ τ) ℤ)
    (hsymm : ∀ s k, M s (Sum.inr k) = M (Sum.inr k) s)
    (J : Matrix κ κ ℤ) (hJ : IsUnit J.det)
    (hJM : ∀ s s', M (Sum.inl s) (Sum.inl s') - M (Sum.inl s') (Sum.inl s) = J s s') :
    signedCount (Matrix.toQuadraticForm' (M.map (Int.cast : ℤ → ZMod 2))) = 0 ↔
      ∃ k, Odd (M (Sum.inr k) (Sum.inr k)) := by
  classical
  set Q := Matrix.toQuadraticForm' (M.map (Int.cast : ℤ → ZMod 2)) with hQ
  have h2 : ∀ c : ZMod 2, c + c = 0 := by decide
  have hsq : ∀ c : ZMod 2, c * c = c := by decide
  -- the vectors supported on one index of `τ` lie in the radical
  have hrad : ∀ (k : τ) (c : ZMod 2) (v : κ ⊕ τ → ZMod 2),
      QuadraticMap.polar Q (Pi.single (Sum.inr k) c) v = 0 := by
    intro k c v
    rw [hQ, polar_toQuadraticForm'_map_intCast, Finset.sum_eq_single (Sum.inr k)]
    · refine Finset.sum_eq_zero fun j _ => ?_
      rw [hsymm j k, h2, mul_zero, zero_mul]
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · intro hk
      exact absurd (Finset.mem_univ _) hk
  -- the value of the form on such a vector
  have hval : ∀ (k : τ) (c : ZMod 2),
      Q (Pi.single (Sum.inr k) c) = c * (M (Sum.inr k) (Sum.inr k) : ZMod 2) := by
    intro k c
    rw [hQ, toQuadraticForm'_map_intCast_apply, Finset.sum_eq_single (Sum.inr k)]
    · rw [Finset.sum_eq_single (Sum.inr k)]
      · simp only [Pi.single_eq_same]
        rw [mul_right_comm, hsq]
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · intro hk
        exact absurd (Finset.mem_univ _) hk
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · intro hk
      exact absurd (Finset.mem_univ _) hk
  -- the form is additive on sums of such vectors
  have hadd : ∀ (r : τ → ZMod 2) (s : Finset τ),
      Q (∑ k ∈ s, Pi.single (Sum.inr k) (r k)) =
        ∑ k ∈ s, r k * (M (Sum.inr k) (Sum.inr k) : ZMod 2) := by
    intro r s
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk, ← ih, ← hval]
      have hp := hrad k (r k) (∑ k ∈ s, Pi.single (Sum.inr k) (r k))
      rw [QuadraticMap.polar] at hp
      linear_combination hp
  rw [signedCount_eq_zero_iff]
  constructor
  · rintro ⟨r, hr, hQr⟩
    -- the part of `r` with indices in `κ` vanishes
    have hκ : ∀ s, r (Sum.inl s) = 0 := by
      have hvec : (fun s => r (Sum.inl s)) ᵥ* J.map (Int.cast : ℤ → ZMod 2) = 0 := by
        funext s'
        have hp := hr (Pi.single (Sum.inl s') 1)
        rw [hQ, polar_toQuadraticForm'_map_intCast] at hp
        rw [Fintype.sum_sum_type] at hp
        have hz : ∑ k : τ, ∑ j, r (Sum.inr k) * ((M (Sum.inr k) j : ZMod 2) +
            (M j (Sum.inr k) : ZMod 2)) * (Pi.single (Sum.inl s') (1 : ZMod 2) :
              κ ⊕ τ → ZMod 2) j = 0 := by
          refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun j _ => ?_
          rw [hsymm j k, h2, mul_zero, zero_mul]
        rw [hz, add_zero] at hp
        rw [Pi.zero_apply, ← hp]
        simp only [Matrix.vecMul, dotProduct, Matrix.map_apply]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_eq_single (Sum.inl s')]
        · rw [Pi.single_eq_same, mul_one, ← hJM s s']
          push_cast
          have hsub : ∀ a b : ZMod 2, a - b = a + b := by decide
          rw [hsub]
        · intro j _ hj
          simp [Pi.single_eq_of_ne hj]
        · intro hk
          exact absurd (Finset.mem_univ _) hk
      have hJu : IsUnit (J.map (Int.cast : ℤ → ZMod 2)) := by
        rw [Matrix.isUnit_iff_isUnit_det]
        have h := hJ.map (Int.castRingHom (ZMod 2))
        rwa [RingHom.map_det] at h
      have h0 := (Matrix.vecMul_injective_iff_isUnit.2 hJu)
        (hvec.trans (Matrix.zero_vecMul _).symm)
      exact fun s => congrFun h0 s
    have hrsum : r = ∑ k : τ, Pi.single (Sum.inr k) (r (Sum.inr k)) := by
      funext i
      rcases i with s | k
      · rw [hκ, Finset.sum_apply]
        exact (Finset.sum_eq_zero fun k _ => by simp).symm
      · rw [Finset.sum_apply, Finset.sum_eq_single k]
        · simp
        · intro j _ hj
          simp [hj.symm]
        · intro hk
          exact absurd (Finset.mem_univ _) hk
    rw [hrsum, hadd (fun k => r (Sum.inr k)) Finset.univ] at hQr
    by_contra hno
    have hzero : ∑ k : τ, r (Sum.inr k) * (M (Sum.inr k) (Sum.inr k) : ZMod 2) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hev : Even (M (Sum.inr k) (Sum.inr k)) := by
        rw [← Int.not_odd_iff_even]
        exact fun ho => hno ⟨k, ho⟩
      rw [(ZMod.intCast_eq_zero_iff_even).2 hev, mul_zero]
    rw [hzero] at hQr
    exact zero_ne_one hQr
  · rintro ⟨k, hk⟩
    refine ⟨Pi.single (Sum.inr k) 1, hrad k 1, ?_⟩
    rw [hval, one_mul, ZMod.intCast_eq_one_iff_odd.2 hk]

end QuadraticForm
