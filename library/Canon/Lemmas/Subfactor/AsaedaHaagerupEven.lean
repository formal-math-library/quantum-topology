import Canon.Lemmas.Semisimple.AsaedaHaagerupCount
import Canon.Lemmas.Semisimple.FrobeniusClass
import Canon.Lemmas.Subfactor.AsaedaHaagerupGram
import Canon.Lemmas.Subfactor.EvenBimodule

/-!
# The nine bimodules of the Asaeda–Haagerup fusion rules are even

Let `N` be a subalgebra of a complex algebra `M`. A Frobenius class of bimodules over `N` whose
generator is the bimodule `M` contains every even bimodule, since the even bimodules are the
smallest class that contains `M` and the unit bimodule and is closed under tensor products,
finite direct sums and direct summands (`Subfactor.isEvenBimodule_le_of_isFrobeniusClass`).

Conversely, nine orthonormal members `𝟙, Y, Z, S Z, S Y, S, R, S Y S, Y S` of such a class whose
products with `M` on the right decompose by the table of the first graph of the Asaeda–Haagerup
pair are even: each of them is a direct summand of the product of an earlier one with `M`, in
the order `𝟙, Y, Z, S Z, S Y, S` and then `R, S Y S, Y S` after `Z`
(`Subfactor.isEvenBimodule_nine`).
-/

open CategoryTheory Limits Module MonoidalCategory ZeroObject

universe u

namespace Subfactor

open CategoryTheory.AsaedaHaagerupCount
open Subfactor.AsaedaHaagerupGram (rightTable)

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}

/-- A Frobenius class with generator the bimodule `M` contains the even bimodules. -/
theorem isEvenBimodule_le_of_isFrobeniusClass {K' : ObjectProperty (BimodCatB ℂ ↥N)}
    (hK' : K'.IsFrobeniusClass ℂ (inclusionBimodule N)) {X : BimodCatB ℂ ↥N}
    (hX : IsEvenBimodule N X) : K' X := by
  have h₁ : K'.IsMonoidal :=
    { prop_unit := hK'.prop_unit
      prop_tensor := fun _ _ hA hB => hK'.prop_tensor hA hB }
  have h₃ : K'.IsStableUnderRetracts := ⟨fun r hB => hK'.prop_of_retract r hB⟩
  have : K'.IsClosedUnderIsomorphisms := ⟨fun e hA => hK'.prop_of_iso e hA⟩
  have : K'.ContainsZero :=
    ⟨⟨0, isZero_zero _,
      hK'.prop_of_retract ⟨0, 0, (isZero_zero _).eq_of_src _ _⟩ hK'.prop_unit⟩⟩
  have : K'.IsClosedUnderBinaryProducts :=
    ⟨by
      rintro Y ⟨h⟩
      have ht : IsLimit ((Cone.postcompose (diagramIsoPair h.diag).hom).obj (Cone.mk Y h.π)) :=
        (IsLimit.postcomposeHomEquiv (diagramIsoPair h.diag) _).symm h.isLimit
      exact hK'.prop_of_iso
        (biprod.uniqueUpToIso _ _ (binaryBiconeIsBilimitOfLimitConeOfIsLimit ht)).symm
        (hK'.prop_biprod (h.prop_diag_obj _) (h.prop_diag_obj _))⟩
  exact hX K' h₁ ObjectProperty.IsClosedUnderFiniteProducts.mk' h₃ hK'.prop_gen

/-- The nine objects are even: each is a direct summand of the product of an earlier one with
the bimodule `M`. -/
theorem isEvenBimodule_nine {K' : ObjectProperty (BimodCatB ℂ ↥N)}
    (hK' : K'.IsFrobeniusClass ℂ (inclusionBimodule N)) {S Y Z R : BimodCatB ℂ ↥N}
    (hT : ∀ a, K' (nine S Y Z R a))
    (horth : ∀ a b, finrank ℂ (nine S Y Z R a ⟶ nine S Y Z R b) = if a = b then 1 else 0)
    (hright : ∀ a, K'.HasMultiplicity ℂ (nine S Y Z R) (fun b => rightTable b a)
      (nine S Y Z R a ⊗ inclusionBimodule N)) (a : Fin 9) :
    IsEvenBimodule N (nine S Y Z R a) := by
  -- an object that occurs in the product of an even one with `M` is even
  have step : ∀ a b, rightTable b a ≠ 0 → IsEvenBimodule N (nine S Y Z R a) →
      IsEvenBimodule N (nine S Y Z R b) := by
    intro a b hab ha
    have h1 : finrank ℂ (nine S Y Z R b ⟶ nine S Y Z R a ⊗ inclusionBimodule N) =
        rightTable b a := (hright a).finrank_hom_left hK'.toIsSchurClass hT horth b
    obtain ⟨Z', -, ⟨e⟩⟩ := hK'.exists_iso_biprod (hT b) (hright a).1
      (by rw [horth, if_pos rfl]) (by rw [h1]; exact hab)
    exact (ha.tensor (isEvenBimodule_inclusionBimodule N)).of_retract
      ⟨biprod.inl ≫ e.inv, e.hom ≫ biprod.fst, by simp⟩
  have h0 : IsEvenBimodule N (nine S Y Z R 0) := isEvenBimodule_unit N
  have h1 := step 0 1 (by decide) h0
  have h2 := step 1 2 (by decide) h1
  have h3 := step 2 3 (by decide) h2
  have h4 := step 3 4 (by decide) h3
  have h6 := step 2 6 (by decide) h2
  exact match a with
    | 0 => h0
    | 1 => h1
    | 2 => h2
    | 3 => h3
    | 4 => h4
    | 5 => step 4 5 (by decide) h4
    | 6 => h6
    | 7 => step 6 7 (by decide) h6
    | 8 => step 6 8 (by decide) h6

end Subfactor
