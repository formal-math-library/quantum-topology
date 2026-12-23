import Canon.Lemmas.RingTheory.RegularLocal.UniqueFactorization
import Canon.Lemmas.StatementNotions.GenusOne.CommonSequences
import Mathlib.Algebra.Module.LocalizedModule.Basic

/-!
# Sequences that are regular on local parts of several algebras

## Main result

* `StatementNotions.GenusOne.exists_forall_isWeaklyRegular_localized`
-/

open RingTheory.Sequence

namespace StatementNotions.GenusOne

/-- **One sequence in a prime ideal** that is regular on the local parts of finitely many regular
algebras. -/
theorem exists_forall_isWeaklyRegular_localized {R : Type*} [CommRing R] {ι : Type*} [Finite ι]
    {O : ι → Type*} [∀ i, CommRing (O i)] [∀ i, Algebra R (O i)] [∀ i, IsRegularRing (O i)]
    {ξ : Ideal R} [ξ.IsPrime] {n : ℕ}
    (h : ∀ i, ∀ P : Ideal (O i), P.IsPrime → P.comap (algebraMap R (O i)) = ξ → n ≤ P.height) :
    ∃ rs : List R, (∀ r ∈ rs, r ∈ ξ) ∧ rs.length = n ∧
      ∀ i, IsWeaklyRegular (LocalizedModule ξ.primeCompl (O i)) rs := by
  let M (i) : Submonoid (O i) := Algebra.algebraMapSubmonoid (O i) ξ.primeCompl
  have hreg (i) : IsRegularRing (Localization (M i)) := .of_isLocalization (M i) _
  have hht (i) (P : Ideal (Localization (M i))) (hP : P.IsPrime)
      (hJ : ξ ≤ P.comap (algebraMap R (Localization (M i)))) : n ≤ P.height := by
    rw [← IsLocalization.height_under (M i) P]
    refine h i _ inferInstance (le_antisymm (fun r hr ↦ ?_) fun r hr ↦ ?_)
    · by_contra hξ
      exact hP.ne_top (Ideal.eq_top_of_isUnit_mem _ hr
        (IsLocalization.map_units _ (⟨_, r, hξ, rfl⟩ : M i)))
    · exact hJ hr
  obtain ⟨rs, hrs, hn, hw⟩ := exists_forall_isWeaklyRegular_of_le_height
    (O := fun i ↦ Localization (M i)) (fun i P _ ↦ inferInstance) hht
  exact ⟨rs, hrs, hn, fun i ↦ ((IsLocalizedModule.iso ξ.primeCompl (IsScalarTower.toAlgHom R (O i)
    (Localization (M i))).toLinearMap).isWeaklyRegular_congr rs).2 (hw i)⟩

end StatementNotions.GenusOne
