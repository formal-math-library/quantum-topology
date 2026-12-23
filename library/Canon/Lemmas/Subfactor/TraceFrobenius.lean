import Canon.Lemmas.Semisimple.TraceImage
import Canon.Lemmas.Subfactor.EvenFrobeniusClass

/-!
# A Frobenius class of bimodules from a functor with a trace

Let `N` be a subalgebra of a complex algebra `M` with a map `E : M → N` of bimodules over `N`
and a finite dual basis of `M` over `N`, the centre of `N` being `ℂ`. Let `Φ` be a linear
monoidal functor to the bimodules over `N`, full and faithful, from a linear monoidal category
`D` with finite-dimensional spaces of morphisms and a non-degenerate trace on its
endomorphisms, and let an object `m` of `D` go to the bimodule `M`. Then the retracts of the
finite direct sums of the bimodules `Φ d` form a Frobenius class with generator the bimodule
`M` (`Subfactor.exists_isFrobeniusClass_of_trace`): it is a Schur class because the trace
extends to it and stays non-degenerate, and Frobenius reciprocity holds because the bimodule `M`
is its own dual.

This is how a model of a subfactor (a category of connections, of sectors, of endomorphisms)
supplies the semisimplicity that the counting arguments in the bimodules over `N` need, for
bimodules that are not yet known to be even.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe v' u' u

namespace Subfactor

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}

/-- **A Frobenius class from a functor with a trace.** Let `Φ` be a linear monoidal full
faithful functor to the bimodules over `N` from a linear monoidal category `D` with
finite-dimensional spaces of morphisms and a non-degenerate trace on its endomorphisms, and let
`Φ m` be isomorphic to the bimodule `M`. Then the retracts of the finite direct sums of the
bimodules `Φ d` form a Frobenius class with generator the bimodule `M`. -/
theorem exists_isFrobeniusClass_of_trace [Nontrivial M] {E : M →ₗ[ℂ] M}
    (hEN : ∀ x, E x ∈ N) (hEl : ∀ n ∈ N, ∀ x, E (n * x) = n * E x)
    (hEr : ∀ n ∈ N, ∀ x, E (x * n) = E x * n)
    {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
    (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x)
    (hc : ∀ z : ↥N, (∀ a : ↥N, a * z = z * a) → ∃ c : ℂ, z = c • (1 : ↥N))
    {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
    (Φ : D ⥤ BimodCatB ℂ ↥N) [Φ.Monoidal] [Φ.Additive] [Φ.Linear ℂ] [Φ.Full] [Φ.Faithful]
    (hfin : ∀ X Y : D, Module.Finite ℂ (X ⟶ Y))
    (tr : ∀ X : D, (X ⟶ X) →ₗ[ℂ] ℂ)
    (htr : ∀ (X Y : D) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
    (hnd : ∀ (X Y : D) (f : X ⟶ Y), f ≠ 0 → ∃ g : Y ⟶ X, tr X (f ≫ g) ≠ 0)
    (m : D) (hm : Nonempty (Φ.obj m ≅ inclusionBimodule N)) :
    ∃ K' : ObjectProperty (BimodCatB ℂ ↥N),
      K'.IsFrobeniusClass ℂ (inclusionBimodule N) ∧ ∀ d : D, K' (Φ.obj d) := by
  have : ExactPairing (inclusionBimodule N) (inclusionBimodule N) :=
    subalgebraBimod.exactPairing N hEN hEl hEr b bs hb hbs
  have hS := Φ.isSchurClass_sumRetracts hfin tr htr hnd
  obtain ⟨e⟩ := hm
  exact ⟨Φ.sumRetracts,
    { toIsSchurClass := hS
      prop_unit := Φ.sumRetracts_unit
      prop_tensor := fun hA hB => Φ.sumRetracts_tensor hA hB
      prop_of_retract := fun r hB => Φ.sumRetracts_of_retract r hB
      prop_gen := hS.prop_of_iso e (Φ.sumRetracts_obj m)
      finrank_tensorRight := fun {A B} _ _ =>
        (Semisimple.tensorRightHomLinearEquiv (k := ℂ) A (inclusionBimodule N)
          (inclusionBimodule N) B).finrank_eq
      finrank_tensorLeft := fun {A B} _ _ =>
        (Semisimple.tensorLeftHomLinearEquiv (k := ℂ) A (inclusionBimodule N)
          (inclusionBimodule N) B).finrank_eq
      finrank_end_unit := finrank_end_unit_eq_one hc }, Φ.sumRetracts_obj⟩

end Subfactor
