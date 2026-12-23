/-
Subfactors with finitely many simple even bimodules.
-/
import Canon.Lemmas.Subfactor.EvenBimodSimple
import Canon.Lemmas.Subfactor.FiniteDepthOfCover
import Canon.Lemmas.TensorCat.SimpleClass

/-!
# Finitely many simple even bimodules

A subalgebra with the algebraic data of a subfactor of finite index whose even bimodules have
finitely many simple objects up to isomorphism has finite depth.

## Main results

* `FarTopology.Subfactor.isFiniteDepth_of_finite_simpleClass`: finite depth.
-/

open CategoryTheory MonoidalCategory TensorProduct MulOpposite TensorCat Subfactor

noncomputable section

universe u

namespace FarTopology.Subfactor

section Algebraic

variable {M : Type u} [Ring M] [Algebra ℂ M] [Nontrivial M] {N : Subalgebra ℂ M}

/-- **Finitely many simple even bimodules give finite depth.** -/
theorem isFiniteDepth_of_finite_simpleClass {E : M →ₗ[ℂ] M} (hEN : ∀ x, E x ∈ N)
    (hEl : ∀ n ∈ N, ∀ x, E (n * x) = n * E x) (hEr : ∀ n ∈ N, ∀ x, E (x * n) = E x * n)
    {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
    (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x)
    (hNN : TensorPowerSucc.IsSchurSemisimple N N N)
    (hNT : TensorPowerSucc.IsSchurSemisimple N N ⊤)
    (hc : ∀ z : ↥N, (∀ a : ↥N, a * z = z * a) → ∃ c : ℂ, z = c • (1 : ↥N))
    [Finite (SimpleClass (EvenBimod N))] : IsFiniteDepth N := by
  refine isFiniteDepth_of_finite_cover hEN hEl hEr b bs hb hbs hNN hNT hc
    (fun a : SimpleClass (EvenBimod N) => a.out.obj) fun T hT => ?_
  let Y : EvenBimod N :=
    ⟨SubBimodule.obj T, isEvenBimodule_subBimoduleObj (fun j => (hNN j).1) T⟩
  have : Simple Y := (simple_evenBimod_iff (fun j => (hNN j).1) Y).2 ((simple_bimodCatB_iff _).2 hT)
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso Y
  exact ⟨SimpleClass.mk Y, ⟨(IsEvenBimodule N).ι.mapIso e.symm⟩⟩

end Algebraic

end FarTopology.Subfactor
