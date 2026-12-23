/-
Unimodular changes of coordinates that keep one coordinate.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Unimodular
import Mathlib.Data.Fin.Tuple.Embedding
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Coordinates adapted to a kernel that keep one coordinate

The kernel of an integer matrix has a basis adapted to one coordinate where some vector of it is
one.

## Main result

* `RefinedNotions.OpenBookClass.exists_adapted_vector`: the change of coordinates.
-/

open Matrix FloerTheory.TorsionNonvanishing

namespace RefinedNotions.OpenBookClass

/-- **Coordinates adapted to a kernel that keep one coordinate.**  Let the vector `v₀` of the kernel
have the coordinate `m` equal to one.  Some unimodular change of the other coordinates gives the
kernel a basis with the unit matrix at `m` and some others, such that a functional vanishes on the
vectors of these others but for one. -/
theorem exists_adapted_vector {g : ℕ} {M : Matrix (Fin g) (Fin g) ℤ} {m : Fin g} {v₀ : Fin g → ℤ}
    (h₀ : M *ᵥ v₀ = 0) (h₁ : v₀ m = 1) (w : Fin g → ℤ) :
    ∃ (U : Matrix (Fin g) (Fin g) ℤ) (k : ℕ) (e : Fin (k + 1) ↪ Fin g)
      (v : Fin (k + 1) → Fin g → ℤ), IsUnit U.det ∧ U m = Pi.single m 1 ∧ (∀ j ≠ m, U j m = 0) ∧
      e (Fin.last k) = m ∧ (∀ q, (M * Uᵀ) *ᵥ v q = 0) ∧
      (∀ p q, v q (e p) = if p = q then 1 else 0) ∧
      (∀ u : Fin g → ℤ, (M * Uᵀ) *ᵥ u = 0 → (∀ q, u (e q) = 0) → u = 0) ∧
      ∀ p q : Fin k, v p.castSucc ⬝ᵥ U *ᵥ w ≠ 0 → v q.castSucc ⬝ᵥ U *ᵥ w ≠ 0 → p = q := by
  obtain _ | g := g
  · exact m.elim0
  let M' : Matrix (Fin (g + 1)) (Fin g) ℤ := M.submatrix id m.succAbove
  have hker (x : Fin g → ℤ) (h : (M'ᵀ * M') *ᵥ x = 0) : M' *ᵥ x = 0 := by
    rw [← mulVec_mulVec] at h
    refine dotProduct_self_eq_zero.1 ?_
    rw [dotProduct_mulVec, ← mulVec_transpose, h, zero_dotProduct]
  have hM (x : Fin (g + 1) → ℤ) (i) :
      (M *ᵥ x) i = M i m * x m + (M' *ᵥ (x ∘ m.succAbove)) i := by
    simp [mulVec, dotProduct, Fin.sum_univ_succAbove _ m, M']
  obtain ⟨U, k, hU, hk, hcol, hker', hone⟩ := exists_adapted_functional (M'ᵀ * M')
    (w ∘ m.succAbove)
  let V : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ := m.insertNth (α := fun _ => Fin (g + 1) → ℤ)
    (Pi.single m 1) fun i => m.insertNth (α := fun _ => ℤ) 0 (U i)
  have hVm : V m = Pi.single m 1 := Fin.insertNth_apply_same (α := fun _ => Fin (g + 1) → ℤ) ..
  have hV (i) : V (m.succAbove i) = m.insertNth (α := fun _ => ℤ) 0 (U i) :=
    Fin.insertNth_apply_succAbove (α := fun _ => Fin (g + 1) → ℤ) ..
  have hV0 (i) : V (m.succAbove i) m = 0 := by rw [hV, Fin.insertNth_apply_same]
  have hrow₀ (i) : (M * Vᵀ) i m = M i m :=
    (congrArg (fun x => (M *ᵥ x) i) hVm).trans (by simp)
  have hrow (i j) : (M * Vᵀ) i (m.succAbove j) = (M' *ᵥ U j) i :=
    (hM (V (m.succAbove j)) i).trans (by
      rw [hV0, mul_zero, zero_add, hV]
      exact congrArg (fun x => (M' *ᵥ x) i) (funext fun l => Fin.insertNth_apply_succAbove ..))
  have hmul (u : Fin (g + 1) → ℤ) (i) :
      ((M * Vᵀ) *ᵥ u) i = M i m * u m + ((M' * Uᵀ) *ᵥ (u ∘ m.succAbove)) i := by
    simp only [mulVec, dotProduct, Fin.sum_univ_succAbove _ m, hrow₀, hrow]
    rfl
  have hcol' (i) (j : Fin g) (hj : (j : ℕ) < k) : (M' *ᵥ U j) i = 0 :=
    congrFun (hker _ (funext fun i => hcol i j hj)) i
  -- the vector with the coordinate `m`
  let c : Fin g → ℤ := Uᵀ⁻¹ *ᵥ (v₀ ∘ m.succAbove)
  let v : Fin (g + 1) → ℤ := m.insertNth (α := fun _ => ℤ) 1 fun j => if (j : ℕ) < k then 0 else c j
  have hvm : v m = 1 := Fin.insertNth_apply_same (α := fun _ => ℤ) ..
  have hvj (j : Fin g) : v (m.succAbove j) = if (j : ℕ) < k then 0 else c j :=
    Fin.insertNth_apply_succAbove (α := fun _ => ℤ) ..
  have hv : (M * Vᵀ) *ᵥ v = 0 := funext fun i => by
    have h : ((M' * Uᵀ) *ᵥ (v ∘ m.succAbove)) i = ((M' * Uᵀ) *ᵥ c) i := by
      simp only [mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : (j : ℕ) < k
      · rw [show (M' * Uᵀ) i j = 0 from hcol' i j hj, zero_mul, zero_mul]
      · rw [Function.comp_apply, hvj, if_neg hj]
    rw [hmul, h, hvm, ← mulVec_mulVec, mulVec_mulVec _ Uᵀ, mul_nonsing_inv _ (by
      rwa [det_transpose]), one_mulVec, ← h₁, ← hM, h₀]
  let e₀ : Fin k ↪ Fin (g + 1) := (Fin.castLEEmb hk).trans m.succAboveEmb
  have he₀ : m ∉ Set.range e₀ := fun ⟨q, hq⟩ => Fin.succAbove_ne m _ hq
  refine ⟨V, k, Fin.Embedding.snoc e₀ he₀, Fin.snoc (α := fun _ => Fin (g + 1) → ℤ)
    (fun q => Pi.single (e₀ q) 1) v, ?_, hVm, fun j hj => ?_, Fin.Embedding.snoc_last,
    fun q => ?_, fun p q => ?_, fun u hu hu' => ?_, fun p q hp hq => ?_⟩
  · rw [det_succ_column V m, Fin.sum_univ_succAbove _ m, hVm, Pi.single_eq_same]
    simp only [hV0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, mul_one]
    rw [show V.submatrix m.succAbove m.succAbove = U from Matrix.ext fun i j => by
      rw [submatrix_apply, hV, Fin.insertNth_apply_succAbove]]
    exact (isUnit_neg_one.pow _).mul hU
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj
    exact hV0 j
  · refine Fin.lastCases ?_ (fun q => ?_) q
    · rwa [Fin.snoc_last]
    · rw [Fin.snoc_castSucc, mulVec_single_one]
      exact funext fun i => (hrow i _).trans (hcol' i _ q.isLt)
  · refine Fin.lastCases (Fin.lastCases ?_ (fun p => ?_) p)
      (fun q => Fin.lastCases ?_ (fun p => ?_) p) q
    · simp [hvm]
    · rw [Fin.snoc_last, Fin.Embedding.snoc_castSucc, if_neg (Fin.castSucc_ne_last p)]
      exact (hvj _).trans (if_pos p.isLt)
    · rw [Fin.snoc_castSucc, Fin.Embedding.snoc_last, if_neg (Fin.castSucc_ne_last q).symm]
      exact Pi.single_eq_of_ne (fun h => he₀ ⟨q, h.symm⟩) _
    · rw [Fin.snoc_castSucc, Fin.Embedding.snoc_castSucc, Pi.single_apply]
      exact if_congr (e₀.injective.eq_iff.trans Fin.castSucc_inj.symm) rfl rfl
  · have hu₀ : u m = 0 := by simpa only [Fin.Embedding.snoc_last] using hu' (Fin.last k)
    have hu₁ : (M'ᵀ * M' * Uᵀ) *ᵥ (u ∘ m.succAbove) = 0 := by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, show (M' * Uᵀ) *ᵥ (u ∘ m.succAbove) = 0 from
        funext fun i => by simpa [hu, hu₀] using (hmul u i).symm, mulVec_zero]
    refine funext (Fin.succAboveCases m hu₀ fun j => (lt_or_ge (j : ℕ) k).elim (fun hj => ?_)
      (hker' _ hu₁ j))
    have h := hu' (Fin.castSucc ⟨j, hj⟩)
    rwa [Fin.Embedding.snoc_castSucc] at h
  · have hw (q : Fin k) : (V *ᵥ w) (e₀ q) = (U *ᵥ (w ∘ m.succAbove)) (Fin.castLE hk q) := by
      change V (m.succAbove _) ⬝ᵥ w = _
      rw [hV]
      simp [mulVec, dotProduct, Fin.sum_univ_succAbove _ m]
    simp only [Fin.snoc_castSucc, single_dotProduct, one_mul, hw] at hp hq
    exact Fin.castLE_injective hk (hone _ _ p.isLt q.isLt hp hq)

end RefinedNotions.OpenBookClass
