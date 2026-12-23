import Canon.Lemmas.MatrixFactorization.SplittingHomology
import Canon.Lemmas.MatrixFactorization.Computations

/-!
# The homology of a split complex with one summand
-/

open CategoryTheory

namespace MatrixFactorization

namespace Splitting

section ring

variable {R : Type*} [Ring R] {X : CochainComplex (ModuleCat R) ℤ} {T : Type} [Fintype T]
  (S : Splitting X T)

/-- The term of degree `k` of a split complex of modules is zero when all summands of degree `k`
are zero. -/
theorem subsingleton_X (k : ℤ) (h : ∀ t, S.deg t = k → Subsingleton (S.obj t)) :
    Subsingleton (X.X k) := by
  have hp : Subsingleton (S.piece k) := by
    refine ⟨fun x y => Subtype.ext (funext fun t => ?_)⟩
    by_cases ht : S.deg t = k
    · have := h t ht
      exact Subsingleton.elim _ _
    · exact (x.2 t ht).trans (y.2 t ht).symm
  exact (S.pieceEquiv k).toEquiv.subsingleton

/-- When all summands of a split complex of modules but one are zero, the term in the degree of
that summand is the summand. -/
theorem nonempty_X_linearEquiv (t₀ : T) (h : ∀ t, t ≠ t₀ → Subsingleton (S.obj t)) :
    Nonempty (X.X (S.deg t₀) ≃ₗ[R] S.obj t₀) := by
  classical
  refine ⟨(S.pieceEquiv (S.deg t₀)).trans
    { toFun := fun x => x.1 t₀
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y => ⟨Pi.single t₀ y, fun t ht => ?_⟩
      left_inv := fun x => Subtype.ext (funext fun t => ?_)
      right_inv := fun y => ?_ }⟩
  · have hne : t ≠ t₀ := fun e => ht (congrArg S.deg e)
    exact Pi.single_eq_of_ne (M := fun t => ↥(S.obj t)) hne y
  · by_cases ht : t = t₀
    · subst ht
      exact Pi.single_eq_same (M := fun t => ↥(S.obj t)) _ _
    · have := h t ht
      exact Subsingleton.elim _ _
  · exact Pi.single_eq_same (M := fun t => ↥(S.obj t)) _ _

end ring

variable {X : CochainComplex (ModuleCat ℚ) ℤ} {T : Type} [Fintype T] (S : Splitting X T)

/-- When all summands of a split complex of rational vector spaces but one are zero, the homology
of the complex in the degree of that summand is the summand. -/
theorem nonempty_homology_linearEquiv_of_subsingleton (t₀ : T)
    (h : ∀ t, t ≠ t₀ → Subsingleton (S.obj t)) :
    Nonempty (X.homology (S.deg t₀) ≃ₗ[ℚ] S.obj t₀) := by
  have hz : ∀ k, k ≠ S.deg t₀ → Limits.IsZero (X.X k) := fun k hk =>
    have := S.subsingleton_X k fun t ht => h t fun e => hk (ht.symm.trans (congrArg S.deg e))
    ModuleCat.isZero_of_subsingleton _
  obtain ⟨e₁⟩ := nonempty_homology_linearEquiv_of_isZero X (S.deg t₀) (hz _ (by omega))
    (hz _ (by omega))
  obtain ⟨e₂⟩ := S.nonempty_X_linearEquiv t₀ h
  exact ⟨e₁.trans e₂⟩

/-- When all summands of a split complex of rational vector spaces but one are zero, the complex
has no homology away from the degree of that summand. -/
theorem subsingleton_homology_of_subsingleton (t₀ : T)
    (h : ∀ t, t ≠ t₀ → Subsingleton (S.obj t)) {i : ℤ} (hi : i ≠ S.deg t₀) :
    Subsingleton (X.homology i) :=
  have := S.subsingleton_X i fun t ht => h t fun e => hi (ht.symm.trans (congrArg S.deg e))
  subsingleton_homology_of_isZero X i (ModuleCat.isZero_of_subsingleton _)

end Splitting

end MatrixFactorization
