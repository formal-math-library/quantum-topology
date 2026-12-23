import Canon.Lemmas.RingTheory.CentralQuotientExt.Class
import Mathlib.CategoryTheory.Abelian.Projective.Dimension

/-!
# Projective dimension over a quotient by a central regular element

Let `π : A → B` present `B` as `A/fA` with `f` central and regular. A cyclic `B`-module of finite
projective dimension has a projective dimension over `A` that is larger by at least one.

## Main results

* `IsCentralQuotient.hasProjectiveDimensionLT`
-/

universe u

open CategoryTheory Abelian

namespace IsCentralQuotient

variable {A B : Type u} [Ring A] [Ring B] {π : A →+* B} {f : A} (h : IsCentralQuotient π f)
  {X : ModuleCat.{u} B} (g : ModuleCat.of B B ⟶ X) [Epi g]

include h g in
/-- **Change of rings**: a cyclic module over the quotient that has finite projective dimension
there, and projective dimension at most `n + 1` over the ring, has projective dimension at most
`n`. -/
theorem hasProjectiveDimensionLT {m n : ℕ} (hX : HasProjectiveDimensionLT X m)
    (hA : HasProjectiveDimensionLT ((ModuleCat.restrictScalars π).obj X) (n + 2)) :
    HasProjectiveDimensionLT X (n + 1) := by
  have hAA : Projective (ModuleCat.of A A) :=
    ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of A A)
  have hBB : Projective (ModuleCat.of B B) :=
    ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of B B)
  have h₁ : HasProjectiveDimensionLT (h.coverKer g) (n + 1) :=
    (h.shortExact_cover g).hasProjectiveDimensionLT_X₁ (n + 1) inferInstance hA
  have h₂ : HasProjectiveDimensionLT (h.reduce.obj (h.coverKer g)) (n + 1) :=
    .mk fun i hi Y e => (h.reduceExt_bijective Y _ (h.coverKer_torsionFree g) i).1
      ((Ext.eq_zero_of_hasProjectiveDimensionLT _ (n + 1) hi).trans (map_zero _).symm)
  have key (j : ℕ) (hj : HasProjectiveDimensionLT X (n + 1 + j)) :
      HasProjectiveDimensionLT X (n + 1) := by
    induction j with
    | zero => exact hj
    | succ j ih =>
      have h₃ : HasProjectiveDimensionLT (h.baseKer g) (n + 1 + j + 1) :=
        (h.shortExact_base g).hasProjectiveDimensionLT_X₁ (n + 1 + j + 1) inferInstance
          (hasProjectiveDimensionLT_of_ge X _ _ (Nat.le_succ _))
      exact ih ((h.shortExact_kerSequence g).hasProjectiveDimensionLT_X₁ (n + 1 + j)
        (hasProjectiveDimensionLT_of_ge (h.reduce.obj (h.coverKer g)) (n + 1) _ (by omega)) h₃)
  exact key m (hasProjectiveDimensionLT_of_ge X m _ (by omega))

end IsCentralQuotient
