/-
The tensor evaluation under a permutation of the colours.
-/
import Canon.Lemmas.PlanarAlgebra.SliceOperators
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-!
# Permutations of the colours in the tensor evaluation

A permutation of the colours of the strings carries the operator of a list of slices to the
operator of the same list, as soon as it carries the matrix given to the label of every box of
the list to the matrix given to it on the other side: cups and caps treat all colours alike.

## Main statements

* `PlanarAlgebraB.WordCalc.wordOp_permW`: the operators commute with the permutation of colours.
* `PlanarAlgebraB.WordCalc.toMat_wordOp_perm`: the same for the entries of the matrices.
-/

namespace PlanarAlgebraB.WordCalc

universe u

variable {K : Type*} [CommRing K] {I : Type*} {L : ℕ → Type u}

/-- The map of noncommutative polynomials that applies `σ` to every letter. -/
noncomputable def permW (σ : I → I) : W K I →ₐ[K] W K I :=
  MonoidAlgebra.mapDomainAlgHom K K (FreeMonoid.map σ)

/-- Applying `σ` to the letters of a word. -/
theorem permW_wd (σ : I → I) (w : List I) : permW σ (wd w : W K I) = wd (w.map σ) := by
  show MonoidAlgebra.mapDomain (FreeMonoid.map σ) (MonoidAlgebra.single _ 1) = _
  rw [MonoidAlgebra.mapDomain_single]
  rfl

/-- The coefficient of a word with renamed letters in a renamed combination. -/
theorem cf_permW (σ : I ≃ I) (w : List I) (x : W K I) :
    cf (w.map σ) (permW σ x) = cf w x := by
  classical
  induction x using induction_wd with
  | zero => rw [map_zero, cf_zero, cf_zero]
  | add f g hf hg => rw [map_add, cf_add, cf_add, hf, hg]
  | smul_wd c v =>
    rw [map_smul, cf_smul, cf_smul, permW_wd, cf_wd, cf_wd]
    exact congrArg (c * ·) (if_congr ((List.map_injective_iff.2 σ.injective).eq_iff) rfl rfl)

/-- A local operator commutes with a renaming of the letters if the operator that it applies
does. -/
theorem locAt_permW (σ : I → I) (a m : ℕ) {F F' : W K I →ₗ[K] W K I}
    (h : ∀ x, F' (permW σ x) = permW σ (F x)) (x : W K I) :
    locAt a m F' (permW σ x) = permW σ (locAt a m F x) := by
  induction x using induction_wd with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | smul_wd c w =>
    simp only [map_smul, permW_wd]
    congr 1
    rw [locAt_wd, locAt_wd, List.length_map]
    split_ifs
    · rw [map_mul, map_mul, permW_wd, permW_wd, ← List.map_take, ← List.map_drop, ← List.map_take,
        ← List.map_drop, ← h, permW_wd]
    · rw [map_zero]

variable [Fintype I]

/-- Inserting a pair commutes with a permutation of the letters. -/
theorem cupOp_permW (σ : I ≃ I) (x : W K I) : cupOp (permW σ x) = permW σ (cupOp x) := by
  have e : permW σ (pairElt : W K I) = pairElt := by
    rw [pairElt, map_sum]
    simp only [permW_wd, List.map_cons, List.map_nil]
    exact σ.sum_comp fun c => (wd [c, c] : W K I)
  show permW σ x * pairElt = permW σ (x * pairElt)
  rw [map_mul, e]

variable [DecidableEq I]

omit [Fintype I] in
/-- Contracting a pair commutes with a permutation of the letters. -/
theorem capOp_permW (σ : I ≃ I) (x : W K I) : capOp (permW σ x) = permW σ (capOp x) := by
  induction x using induction_wd with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | smul_wd c w =>
    simp only [map_smul, permW_wd]
    congr 1
    rcases w with _ | ⟨p, _ | ⟨q, _ | ⟨r, w⟩⟩⟩
    · simp [capOp_wd]
    · simp [capOp_wd]
    · simp only [List.map_cons, List.map_nil, capOp_wd_pair, apply_ite (permW (K := K) σ),
        map_one, map_zero, σ.injective.eq_iff]
    · simp [capOp_wd]

omit [DecidableEq I] in
/-- The operator of a matrix commutes with a permutation of the colours that carries the matrix
to the other one. -/
theorem matOp_permW (σ : I ≃ I) {k : ℕ} {M M' : Matrix (Fin k → I) (Fin k → I) K}
    (h : ∀ α β, M' (σ ∘ α) (σ ∘ β) = M α β) (x : W K I) :
    matOp M' (permW σ x) = permW σ (matOp M x) := by
  have e : (fun α : Fin k → I => σ ∘ α) = Equiv.arrowCongr (Equiv.refl (Fin k)) σ := rfl
  have hb : Function.Bijective fun α : Fin k → I => σ ∘ α := e ▸ Equiv.bijective _
  rw [matOp_apply, matOp_apply, map_sum]
  refine (hb.sum_comp _).symm.trans (Finset.sum_congr rfl fun α _ => ?_)
  rw [map_sum]
  refine (hb.sum_comp _).symm.trans (Finset.sum_congr rfl fun β _ => ?_)
  rw [h, ← List.map_ofFn, ← List.map_ofFn, cf_permW, map_smul, permW_wd]

/-- The operator of a list of slices commutes with a permutation of the colours that carries,
for every box of the list, the matrix of its label to the other one. -/
theorem wordOp_permW (σ : I ≃ I) {τ τ' : ∀ k, L k → Matrix (Fin k → I) (Fin k → I) K} :
    ∀ (w : List (ℕ × (Bool ⊕ Sigma L))),
      (∀ (i k : ℕ) (y : L k), (i, Sum.inr ⟨k, y⟩) ∈ w →
        ∀ α β, τ' k y (σ ∘ α) (σ ∘ β) = τ k y α β) →
      ∀ x, wordOp τ' w (permW σ x) = permW σ (wordOp τ w x)
  | [], _, _ => rfl
  | (i, t) :: w, hw, x => by
    rw [wordOp_cons, wordOp_cons, LinearMap.comp_apply, LinearMap.comp_apply,
      wordOp_permW σ w (fun i' k y hy => hw i' k y (List.mem_cons_of_mem _ hy))]
    refine locAt_permW σ i _ (fun z => ?_) _
    rcases t with (_ | _) | ⟨k, y⟩
    · exact cupOp_permW σ z
    · exact capOp_permW σ z
    · exact matOp_permW σ (hw i k y List.mem_cons_self) z

/-- The entries of the matrix of a list of slices are unchanged by a permutation of the colours
that carries, for every box of the list, the matrix of its label to the other one. -/
theorem toMat_wordOp_perm (σ : I ≃ I) {τ τ' : ∀ k, L k → Matrix (Fin k → I) (Fin k → I) K}
    {a b : ℕ} (w : List (ℕ × (Bool ⊕ Sigma L)))
    (hw : ∀ (i k : ℕ) (y : L k), (i, Sum.inr ⟨k, y⟩) ∈ w →
      ∀ α β, τ' k y (σ ∘ α) (σ ∘ β) = τ k y α β)
    (α : Fin a → I) (β : Fin b → I) :
    toMat a b (wordOp τ' w) (σ ∘ α) (σ ∘ β) = toMat a b (wordOp τ w) α β := by
  rw [toMat_apply, toMat_apply, ← List.map_ofFn, ← List.map_ofFn, ← permW_wd,
    wordOp_permW σ w hw, cf_permW]

end PlanarAlgebraB.WordCalc
