import Canon.Lemmas.PlanarAlgebra.WordCalculus
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# A matrix with one more string

A matrix between colourings of `b` and of `a` points extends to colourings with one more point
on the right, on which it does nothing.  On square matrices this is an injective homomorphism
of algebras, the inclusion of the tensor planar algebra; it is also what happens to the matrix
of an operator on words that acts on the first letters only.
-/

namespace PlanarAlgebraB.WordCalc

variable {K : Type*} [CommRing K] {I : Type*} [DecidableEq I]

/-- The matrix `M` with one more point on the right of the colourings, left untouched: the
entry vanishes unless the two colours of the new point agree. -/
def addStrandMat {a b : ℕ} (M : Matrix (Fin a → I) (Fin b → I) K) :
    Matrix (Fin (a + 1) → I) (Fin (b + 1) → I) K :=
  fun α β => if α (Fin.last a) = β (Fin.last b) then M (Fin.init α) (Fin.init β) else 0

/-- The entries of the matrix with an untouched point added on the right: the entry of `M` at
the colourings without their last point if the two last colours agree, and `0` otherwise. -/
theorem addStrandMat_apply {a b : ℕ} (M : Matrix (Fin a → I) (Fin b → I) K)
    (α : Fin (a + 1) → I) (β : Fin (b + 1) → I) :
    addStrandMat M α β =
      if α (Fin.last a) = β (Fin.last b) then M (Fin.init α) (Fin.init β) else 0 :=
  rfl

/-- The entries of the extended matrix at colourings that end with given colours. -/
theorem addStrandMat_snoc {a b : ℕ} (M : Matrix (Fin a → I) (Fin b → I) K) (α : Fin a → I)
    (β : Fin b → I) (c d : I) :
    addStrandMat M (Fin.snoc α c) (Fin.snoc β d) = if c = d then M α β else 0 := by
  rw [addStrandMat_apply, Fin.snoc_last, Fin.snoc_last, Fin.init_snoc, Fin.init_snoc]

/-- Adding an untouched point on the right is additive. -/
theorem addStrandMat_add {a b : ℕ} (M N : Matrix (Fin a → I) (Fin b → I) K) :
    addStrandMat (M + N) = addStrandMat M + addStrandMat N := by
  ext α β
  simp only [addStrandMat_apply, Matrix.add_apply]
  split_ifs <;> simp

/-- Adding an untouched point on the right commutes with multiplication by scalars. -/
theorem addStrandMat_smul {a b : ℕ} (c : K) (M : Matrix (Fin a → I) (Fin b → I) K) :
    addStrandMat (c • M) = c • addStrandMat M := by
  ext α β
  simp only [addStrandMat_apply, Matrix.smul_apply]
  split_ifs <;> simp

/-- Adding an untouched point on the right sends the identity matrix to the identity matrix. -/
theorem addStrandMat_one (a : ℕ) :
    addStrandMat (1 : Matrix (Fin a → I) (Fin a → I) K) = 1 := by
  ext α β
  rw [addStrandMat_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases h : α = β
  · subst h; simp
  · rw [if_neg h]
    split_ifs with h1 h2
    · exfalso
      apply h
      rw [← Fin.snoc_init_self α, ← Fin.snoc_init_self β, h1, h2]
    · rfl
    · rfl

/-- Extending by a string is compatible with the product of matrices. -/
theorem addStrandMat_mul [Fintype I] {a b c : ℕ} (M : Matrix (Fin a → I) (Fin b → I) K)
    (N : Matrix (Fin b → I) (Fin c → I) K) :
    addStrandMat (M * N) = addStrandMat M * addStrandMat N := by
  ext α β
  rw [Matrix.mul_apply, ← (Fin.snocEquiv fun _ => I).sum_comp, Fintype.sum_prod_type,
    Finset.sum_eq_single (α (Fin.last a))]
  · have e : ∀ γ : Fin b → I, (Fin.snocEquiv fun _ => I) (α (Fin.last a), γ) =
        Fin.snoc γ (α (Fin.last a)) := fun _ => rfl
    simp only [e, addStrandMat_apply, Fin.snoc_last, Fin.init_snoc, if_true, Matrix.mul_apply]
    split_ifs
    · rfl
    · simp
  · intro d _ hd
    refine Finset.sum_eq_zero fun γ _ => ?_
    have e : (Fin.snocEquiv fun _ => I) (d, γ) = Fin.snoc γ d := rfl
    rw [e, addStrandMat_apply, Fin.snoc_last, if_neg (Ne.symm hd), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Extending by a string loses nothing, when there is at least one colour. -/
theorem addStrandMat_injective [Nonempty I] (a b : ℕ) :
    Function.Injective (addStrandMat : Matrix (Fin a → I) (Fin b → I) K → _) := by
  intro M N h
  obtain ⟨c⟩ := ‹Nonempty I›
  ext α β
  have := congrFun (congrFun h (Fin.snoc α c)) (Fin.snoc β c)
  rwa [addStrandMat_snoc, addStrandMat_snoc, if_pos rfl, if_pos rfl] at this

variable (K I) in
/-- The inclusion of the matrices on the colourings of `k` points into those on the colourings
of `k + 1` points, which adds an untouched point on the right. -/
def inclMat [Fintype I] (k : ℕ) :
    Matrix (Fin k → I) (Fin k → I) K →ₐ[K] Matrix (Fin (k + 1) → I) (Fin (k + 1) → I) K :=
  AlgHom.ofLinearMap
    { toFun := addStrandMat
      map_add' := addStrandMat_add
      map_smul' := addStrandMat_smul }
    (addStrandMat_one k) addStrandMat_mul

/-- The inclusion of matrices sends a matrix to the matrix with an untouched point added on the
right. -/
theorem inclMat_apply [Fintype I] (k : ℕ) (M : Matrix (Fin k → I) (Fin k → I) K) :
    inclMat K I k M = addStrandMat M :=
  rfl

/-- For a nonempty set of colours the inclusion of matrices is injective. -/
theorem inclMat_injective [Fintype I] [Nonempty I] (k : ℕ) :
    Function.Injective (inclMat K I k) :=
  addStrandMat_injective k k

/-- The coefficient of a word that ends with a letter, in a combination of words times a
letter. -/
theorem cf_append_mul_wd {a : ℕ} {u : List I} (hu : u.length = a) (c d : I) {y : W K I}
    (hy : y ∈ Deg K I a) : cf (u ++ [c]) (y * wd [d]) = if c = d then cf u y else 0 := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v, hv, rfl⟩ := hy
    rw [← wd_append, cf_wd, cf_wd]
    by_cases hcd : c = d
    · subst hcd
      rw [if_pos rfl]
      by_cases hvu : v = u
      · subst hvu; simp
      · rw [if_neg hvu, if_neg]
        intro h
        exact hvu (List.append_inj' h rfl).1
    · rw [if_neg hcd, if_neg]
      intro h
      exact hcd (List.cons.inj (List.append_inj' h rfl).2).1.symm
  | zero => simp [cf_zero]
  | add y z _ _ hy hz => rw [add_mul, cf_add, cf_add, hy, hz]; split_ifs <;> simp
  | smul r y _ hy => rw [smul_mul_assoc, cf_smul, cf_smul, hy]; split_ifs <;> simp

/-- If an operator on words lets a letter on the right pass through, its matrix between words
with one more letter is its matrix extended by a string. -/
theorem toMat_succ {a b : ℕ} {F : W K I →ₗ[K] W K I} (hF : MapsDeg F b a)
    (h : ∀ x ∈ Deg K I b, ∀ c : I, F (x * wd [c]) = F x * wd [c]) :
    toMat (a + 1) (b + 1) F = addStrandMat (toMat a b F) := by
  ext α β
  rw [toMat_apply, addStrandMat_apply, toMat_apply, List.ofFn_succ_last (f := β),
    List.ofFn_succ_last (f := α), wd_append, h _ (wd_mem_Deg' (by simp)),
    cf_append_mul_wd (by simp) _ _ (hF _ (by simp))]
  rfl

end PlanarAlgebraB.WordCalc
