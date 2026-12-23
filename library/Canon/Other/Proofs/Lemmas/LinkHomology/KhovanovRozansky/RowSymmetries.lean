import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.RowOperations

/-!
# Odd generators at the rows of a Koszul factorization

The odd generator `u e + v ι` at one row squares to `u v` and anticommutes with those at other
rows. Its anticommutator with a Koszul differential is the pairing of `(u, v)` with the entries of
that row, and it is homogeneous when `u` and `v` are.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open GradedFreeModule

section Generators

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The odd generator `u e + v ι` at the row `i`. -/
def rowGenerator (u v : R) (i : Fin m) : (Finset (Fin m) → R) →ₗ[R] (Finset (Fin m) → R) :=
  koszulTerm (fun _ => u) (fun _ => v) i

/-- A term of a Koszul differential is the generator with the entries of its row. -/
lemma koszulTerm_eq_rowGenerator (a b : Fin m → R) (i : Fin m) :
    koszulTerm a b i = rowGenerator (a i) (b i) i :=
  rfl

/-- The generators are additive in the two coefficients. -/
lemma rowGenerator_add (u v u' v' : R) (i : Fin m) :
    rowGenerator (u + u') (v + v') i = rowGenerator u v i + rowGenerator u' v' i := by
  refine LinearMap.ext fun f => funext fun S => ?_
  simp only [rowGenerator, koszulTerm, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
    Pi.add_apply]
  split <;> ring

/-- Generators at different rows anticommute. -/
lemma rowGenerator_anticomm (u v u' v' : R) {i j : Fin m} (hij : i ≠ j) :
    rowGenerator u v i ∘ₗ rowGenerator u' v' j = -(rowGenerator u' v' j ∘ₗ rowGenerator u v i) := by
  refine LinearMap.ext fun f => eq_neg_of_add_eq_zero_left ?_
  have h := koszulTerm_anticomm (Function.update (fun _ => u') i u)
    (Function.update (fun _ => v') i v) hij f
  simpa only [koszulTerm_eq_rowGenerator, Function.update_self,
    Function.update_of_ne (Ne.symm hij), LinearMap.comp_apply, LinearMap.neg_apply] using h

/-- The square of a generator is the product of its coefficients. -/
lemma rowGenerator_comp_self (u v : R) (i : Fin m) :
    rowGenerator u v i ∘ₗ rowGenerator u v i = (u * v) • LinearMap.id :=
  LinearMap.ext fun f => koszulTerm_comp_self (fun _ => u) (fun _ => v) i f

/-- The anticommutator of two generators at one row is their pairing. -/
lemma rowGenerator_anticommutator (u v u' v' : R) (i : Fin m) :
    rowGenerator u v i ∘ₗ rowGenerator u' v' i + rowGenerator u' v' i ∘ₗ rowGenerator u v i =
      (u * v' + u' * v) • LinearMap.id := by
  have h := rowGenerator_comp_self (u + u') (v + v') i
  rw [rowGenerator_add, LinearMap.add_comp, LinearMap.comp_add, LinearMap.comp_add,
    rowGenerator_comp_self, rowGenerator_comp_self] at h
  refine LinearMap.ext fun f => ?_
  have h' := LinearMap.congr_fun h f
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.id_apply] at h' ⊢
  linear_combination (norm := module) h'

/-- The anticommutator of a generator with a differential. -/
lemma rowGenerator_koszulDifferential (a b : Fin m → R) (u v : R) (i : Fin m) :
    rowGenerator u v i ∘ₗ koszulDifferential a b + koszulDifferential a b ∘ₗ rowGenerator u v i =
      (u * b i + a i * v) • LinearMap.id := by
  rw [koszulDifferential_eq_sum]
  refine LinearMap.ext fun f => ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply, map_sum,
    ← Finset.sum_add_distrib, koszulTerm_eq_rowGenerator]
  rw [Finset.sum_eq_single i]
  · exact LinearMap.congr_fun (rowGenerator_anticommutator u v (a i) (b i) i) f
  · intro k _ hk
    have h := LinearMap.congr_fun (rowGenerator_anticomm u v (a k) (b k) (Ne.symm hk)) f
    simp only [LinearMap.comp_apply, LinearMap.neg_apply] at h
    rw [h, neg_add_cancel]
  · simp

end Generators

/-! ### Degrees -/

section Degrees

open MvPolynomial

variable {ι σ : Type} {m : ℕ}

/-- A generator of given degree is an odd homogeneous map. -/
lemma isHomogeneousMap_rowGenerator {shift : Fin m → ℤ} (offset : ℤ)
    {u v : MvPolynomial ι (MvPolynomial σ ℚ)} {k : ℤ} {i : Fin m}
    (hu : HasTotalDegree u (k - shift i)) (hv : HasTotalDegree v (k + shift i)) :
    IsHomogeneousMap (M := koszulModule ι σ fun S => offset + ∑ r ∈ S, shift r)
      (N := koszulModule ι σ fun S => offset + ∑ r ∈ S, shift r)
      ((rowGenerator u v i).restrictScalars (MvPolynomial σ ℚ)) k 1 := by
  classical
  refine isHomogeneousMap_restrictScalars _ (fun S T h => ?_) fun S T => ?_
  · rw [rowGenerator, koszulTerm_single] at h
    split at h
    · next hS =>
      rw [← hS, card_symmDiff_singleton, add_assoc, show (1 : ZMod 2) + 1 = 0 from by decide,
        add_zero]
    · exact absurd rfl h
  · rw [rowGenerator, koszulTerm_single]
    split
    · next hS =>
      subst hS
      by_cases hi : i ∈ T
      · have h : symmDiff T {i} = T.erase i := by
          ext r
          by_cases hr : r = i <;> simp [Finset.mem_symmDiff, hr, hi]
        rw [if_pos hi, h]
        exact ((hasTotalDegree_koszulSign T i).mul hu).congr (by
          rw [← Finset.sum_erase_add _ _ hi]; ring)
      · have h : symmDiff T {i} = insert i T := by
          ext r
          by_cases hr : r = i <;> simp [Finset.mem_symmDiff, hr, hi]
        rw [if_neg hi, h]
        exact ((hasTotalDegree_koszulSign T i).mul hv).congr (by
          rw [Finset.sum_insert hi]; ring)
    · exact hasTotalDegree_zero _

end Degrees

end Canon.LinkHomology.KhovanovRozansky
