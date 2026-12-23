import Canon.AlgebraicTopology.Spectrum.Global.Basic

/-!
# Constant orthogonal spectra

The orthogonal spectrum with a given based space at every level and trivial structure maps in
positive sphere dimension: a small supply of examples with prescribed levels.
-/

open OnePoint

namespace OrthogonalSpectrum

/-- The orthogonal spectrum whose every level is the space `Z` based at `z`, with the trivial
actions of the orthogonal groups: the structure map sends `x ∧ v` to `x` for the point `v` of
`S⁰` other than `∞`, and to the base point in positive sphere dimension. -/
def const (Z : Type) [TopologicalSpace Z] (z : Z) : OrthogonalSpectrum.{0} where
  X _ := Z
  base _ := z
  act _ _ x := x
  σ _ m _ _ x v := if m = 0 then v.elim z fun _ => x else z
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  act_base _ _ := rfl
  continuous_act _ := continuous_snd
  continuous_σ n m k h := by
    by_cases hm : m = 0
    · subst hm
      simp only [↓reduceIte]
      exact continuous_prod_of_discrete_right.2 fun v => by
        induction v using OnePoint.rec <;> simp only [elim_infty, elim_some,
          continuous_const, continuous_id']
    · simp only [hm, ↓reduceIte]
      exact continuous_const
  σ_base _ m _ _ v := by
    by_cases hm : m = 0
    · simp only [hm, ↓reduceIte]
      induction v using OnePoint.rec <;> rfl
    · simp only [hm, ↓reduceIte]
  σ_infty _ m _ _ _ := by split_ifs <;> rfl
  σ_zero _ _ := rfl
  σ_assoc n m p k l h₁ h₂ x a b := by
    by_cases hm : m = 0 <;> by_cases hp : p = 0 <;> simp only [hm, hp, ↓reduceIte,
      elim_some, add_zero, zero_add, Nat.add_eq_zero_iff, and_self]
  σ_equivariant n m k h A B C hC x v := by
    by_cases hm : m = 0
    · simp only [hm, ↓reduceIte]
      induction v using OnePoint.rec <;> rfl
    · simp only [hm, ↓reduceIte]

end OrthogonalSpectrum
