import Canon.Lemmas.StatementNotions.WebsterWilliamson.GramSchmidt
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Homotopy.Contractible

/-!
# Frames in Hilbert space

The space of linearly independent `n`-tuples in the Hilbert space of square summable sequences is
contractible: the segment from such a tuple to its shift by more than `n` places consists of
independent tuples, and so does the segment from the shift to the first `n` vectors of the standard
basis. By the Gram–Schmidt process the orthonormal tuples are a retract, so they form a contractible
space too.
-/

open scoped lp ENNReal InnerProductSpace unitInterval

noncomputable section

namespace WebsterWilliamson

/-- The shift of sequences by `n` places to the right. -/
def shift (n : ℕ) : ℓ²(ℕ, ℂ) →ₗᵢ[ℂ] ℓ²(ℕ, ℂ) :=
  (((default : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ)).orthonormal.comp _
    (add_left_injective n)).orthogonalFamily).linearIsometry

theorem hasSum_shift (n : ℕ) (x : ℓ²(ℕ, ℂ)) :
    HasSum (fun i ↦ x i • (lp.single 2 (i + n) (1 : ℂ) : ℓ²(ℕ, ℂ))) (shift n x) :=
  (OrthogonalFamily.hasSum_linearIsometry
    (((default : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ)).orthonormal.comp _
      (add_left_injective n)).orthogonalFamily) x).congr_fun fun i ↦ by
  rw [LinearIsometry.toSpanSingleton_apply, Function.comp_apply, ← HilbertBasis.repr_symm_single]
  rfl

theorem shift_apply (n : ℕ) (x : ℓ²(ℕ, ℂ)) (j : ℕ) :
    shift n x j = if n ≤ j then x (j - n) else 0 := by
  have h := (hasSum_shift n x).mapL (innerSL ℂ (lp.single 2 j (1 : ℂ) : ℓ²(ℕ, ℂ)))
  simp only [innerSL_apply_apply, lp.inner_single_left, inner_smul_right] at h
  simp at h
  refine h.unique ?_
  split_ifs with hj
  · convert! hasSum_single (f := fun b ↦ x b * (Pi.single (b + n) (1 : ℂ) : ℕ → ℂ) j) (j - n)
      fun i hi ↦ ?_
    · simp [Nat.sub_add_cancel hj]
    · rw [Pi.single_eq_of_ne (by omega), mul_zero]
  · convert! hasSum_zero with i
    rw [Pi.single_eq_of_ne (by omega), mul_zero]

/-- Moving a vector linearly to its shift is injective at all times. -/
theorem eq_zero_of_shift {n : ℕ} (hn : n ≠ 0) (t : ℝ) {x : ℓ²(ℕ, ℂ)}
    (h : ((1 - t : ℝ) : ℂ) • x + (t : ℂ) • shift n x = 0) : x = 0 := by
  by_cases ht : t = 1
  · subst ht
    exact (shift n).injective (by simpa using h)
  by_contra hx
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra! h'
    exact hx (lp.ext (funext h'))
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  have h' := congrArg (fun y : ℓ²(ℕ, ℂ) ↦ y j) h
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, shift_apply,
    lp.coeFn_zero, Pi.zero_apply, smul_eq_mul] at h'
  have h0 : ((1 - t : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; exact sub_ne_zero.2 (Ne.symm ht)
  split_ifs at h' with hnj
  · by_cases hx' : x (j - n) = 0
    · rw [hx', mul_zero, add_zero] at h'
      exact (mul_ne_zero h0 hj) h'
    · exact ih _ (by omega) hx'
  · rw [mul_zero, add_zero] at h'
    exact (mul_ne_zero h0 hj) h'

variable (n : ℕ)

/-- The first steps of the standard basis. -/
def standardFrame (j : Fin n) : ℓ²(ℕ, ℂ) := lp.single 2 (j : ℕ) (1 : ℂ)

theorem orthonormal_standardFrame : Orthonormal ℂ (standardFrame n) := by
  rw [orthonormal_iff_ite]
  intro i j
  simp [standardFrame, lp.inner_single_left, Pi.single_apply, Fin.val_inj]

/-- A combination of shifted independent vectors and of the standard frame is independent. -/
theorem linearIndependent_add_standardFrame {v : Fin n → ℓ²(ℕ, ℂ)} (hv : LinearIndependent ℂ v)
    (t : ℝ) : LinearIndependent ℂ fun j ↦
      ((1 - t : ℝ) : ℂ) • shift (n + 1) (v j) + (t : ℂ) • standardFrame n j := by
  by_cases ht : t = 0
  · subst ht
    have h := hv.map' (shift (n + 1)).toLinearMap
      (LinearMap.ker_eq_bot.2 (shift (n + 1)).injective)
    simpa [Function.comp_def] using h
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h := congrArg (innerSL ℂ (lp.single 2 (i : ℕ) (1 : ℂ) : ℓ²(ℕ, ℂ))) hg
  have hi : ¬ n + 1 ≤ (i : ℕ) := by omega
  simp only [map_sum, map_smul, map_add, map_zero, innerSL_apply_apply, lp.inner_single_left,
    shift_apply, hi, if_false, standardFrame, lp.coeFn_single] at h
  simpa [Pi.single_apply, Fin.val_inj, ht] using h

/-- Moving independent vectors linearly to their shifts keeps them independent. -/
theorem linearIndependent_add_shift {v : Fin n → ℓ²(ℕ, ℂ)} (hv : LinearIndependent ℂ v) (t : ℝ) :
    LinearIndependent ℂ fun j ↦ ((1 - t : ℝ) : ℂ) • v j + (t : ℂ) • shift (n + 1) (v j) := by
  let L : ℓ²(ℕ, ℂ) →ₗ[ℂ] ℓ²(ℕ, ℂ) :=
    ((1 - t : ℝ) : ℂ) • LinearMap.id + (t : ℂ) • (shift (n + 1)).toLinearMap
  exact hv.map' L (LinearMap.ker_eq_bot'.2 fun x hx ↦ eq_zero_of_shift n.succ_ne_zero t hx)

/-- The space of linearly independent `n`-tuples in Hilbert space is contractible. -/
instance contractibleSpace_linearIndependent :
    ContractibleSpace {v : Fin n → ℓ²(ℕ, ℂ) // LinearIndependent ℂ v} := by
  rw [contractible_iff_id_nullhomotopic]
  have hv (j : Fin n) : Continuous fun p : I × {v : Fin n → ℓ²(ℕ, ℂ) // LinearIndependent ℂ v} ↦
      (p.2 : Fin n → ℓ²(ℕ, ℂ)) j :=
    (continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)
  have ht : Continuous fun p : I × {v : Fin n → ℓ²(ℕ, ℂ) // LinearIndependent ℂ v} ↦
      ((p.1 : ℝ) : ℂ) := Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
  have ht' : Continuous fun p : I × {v : Fin n → ℓ²(ℕ, ℂ) // LinearIndependent ℂ v} ↦
      ((1 - p.1 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
  have hs (j : Fin n) := (shift (n + 1)).continuous.comp (hv j)
  have hS (v : {v : Fin n → ℓ²(ℕ, ℂ) // LinearIndependent ℂ v}) :
      LinearIndependent ℂ fun j ↦ shift (n + 1) (v.1 j) := by
    simpa using linearIndependent_add_shift n v.2 1
  let S : C({v : Fin n → ℓ²(ℕ, ℂ) // LinearIndependent ℂ v},
      {v : Fin n → ℓ²(ℕ, ℂ) // LinearIndependent ℂ v}) :=
    ⟨fun v ↦ ⟨fun j ↦ shift (n + 1) (v.1 j), hS v⟩, Continuous.subtype_mk (continuous_pi fun j ↦
      (shift (n + 1)).continuous.comp ((continuous_apply j).comp continuous_subtype_val)) hS⟩
  have h₁ : (ContinuousMap.id _).Homotopic S :=
    ⟨{ toFun := fun p ↦ ⟨_, linearIndependent_add_shift n p.2.2 p.1⟩
       continuous_toFun := (continuous_pi fun j ↦
        (ht'.smul (hv j)).add (ht.smul (hs j))).subtype_mk _
       map_zero_left := fun v ↦ Subtype.ext (funext fun j ↦ by simp)
       map_one_left := fun v ↦ Subtype.ext (funext fun j ↦ by simp [S]) }⟩
  refine ⟨⟨standardFrame n, (orthonormal_standardFrame n).linearIndependent⟩, h₁.trans
    ⟨{ toFun := fun p ↦ ⟨_, linearIndependent_add_standardFrame n p.2.2 p.1⟩
       continuous_toFun := (continuous_pi fun j ↦
        (ht'.smul (hs j)).add (ht.smul continuous_const)).subtype_mk _
       map_zero_left := fun v ↦ Subtype.ext (funext fun j ↦ by simp [S])
       map_one_left := fun v ↦ Subtype.ext (funext fun j ↦ by simp) }⟩⟩

/-- The space of orthonormal `n`-tuples in Hilbert space is contractible. -/
instance contractibleSpace_orthonormal :
    ContractibleSpace {v : Fin n → ℓ²(ℕ, ℂ) // Orthonormal ℂ v} := by
  let i : C({v : Fin n → ℓ²(ℕ, ℂ) // Orthonormal ℂ v},
      {v : Fin n → ℓ²(ℕ, ℂ) // LinearIndependent ℂ v}) :=
    ⟨fun v ↦ ⟨v.1, v.2.linearIndependent⟩, continuous_subtype_val.subtype_mk _⟩
  let r : C({v : Fin n → ℓ²(ℕ, ℂ) // LinearIndependent ℂ v},
      {v : Fin n → ℓ²(ℕ, ℂ) // Orthonormal ℂ v}) :=
    ⟨fun v ↦ ⟨_, InnerProductSpace.gramSchmidtNormed_orthonormal v.2⟩,
      (continuous_pi (continuous_gramSchmidtNormed continuous_subtype_val
        fun v ↦ v.2)).subtype_mk _⟩
  have h : r.comp i = ContinuousMap.id _ := by
    ext1 v
    refine Subtype.ext (funext fun j ↦ ?_)
    change InnerProductSpace.gramSchmidtNormed ℂ v.1 j = v.1 j
    rw [InnerProductSpace.gramSchmidtNormed, InnerProductSpace.gramSchmidt_of_orthogonal,
      v.2.1 j]
    · simp
    · exact fun a b hab ↦ v.2.2 hab
  rw [contractible_iff_id_nullhomotopic, ← h]
  exact ((id_nullhomotopic _).comp_right r).comp_left i

end WebsterWilliamson
