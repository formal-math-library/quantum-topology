/-
Maps to free modules over local rings that are isomorphisms modulo the maximal ideal.
-/
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.OrzechProperty

/-!
# Free modules over local rings with as many generators

Over a local ring a finite module with no more generators than a free module `P` is isomorphic to `P`
as soon as a map to `P` is surjective modulo the maximal ideal.

## Main result

* `StatementNotions.GenusOne.bijective_of_residueField`: the theorem.
-/

open Module TensorProduct IsLocalRing

namespace StatementNotions.GenusOne

/-- **A map to a free module that is surjective modulo the maximal ideal** is an isomorphism if the
first module has no more generators than the second one. -/
theorem bijective_of_residueField {S F P : Type*} [CommRing S] [IsLocalRing S] [AddCommGroup F]
    [Module S F] [Module.Finite S F] [AddCommGroup P] [Module S P] [Module.Free S P]
    [Module.Finite S P] {f : F →ₗ[S] P}
    (hf : ∀ v, ∃ a, v - f a ∈ maximalIdeal S • (⊤ : Submodule S P))
    (hF : finrank (ResidueField S) (ResidueField S ⊗[S] F) ≤ finrank S P) :
    Function.Bijective f := by
  have hs : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, ← top_le_iff]
    refine Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
      (maximalIdeal_le_jacobson _) fun v _ => ?_
    obtain ⟨a, ha⟩ := hf v
    exact sub_add_cancel v (f a) ▸ add_mem (Submodule.mem_sup_right ha)
      (Submodule.mem_sup_left ⟨a, rfl⟩)
  let b := finBasis (ResidueField S) (ResidueField S ⊗[S] F)
  choose g hg using fun i => mk_surjective S F (ResidueField S) Ideal.Quotient.mk_surjective (b i)
  let h := Fintype.linearCombination S g
  have hh : Function.Surjective h := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination,
      span_eq_top_of_tmul_eq_basis g b hg]
  have hn : finrank S P = finrank (ResidueField S) (ResidueField S ⊗[S] F) := by
    refine le_antisymm ?_ hF
    simpa using LinearMap.finrank_le_finrank_of_surjective (f := f ∘ₗ h) (hs.comp hh)
  let e := (finBasisOfFinrankEq S P hn).equivFun
  have hi := OrzechProperty.injective_of_surjective_endomorphism (e.toLinearMap ∘ₗ f ∘ₗ h)
    (e.surjective.comp (hs.comp hh))
  refine ⟨fun x y hxy => ?_, hs⟩
  obtain ⟨x, rfl⟩ := hh x
  obtain ⟨y, rfl⟩ := hh y
  exact congrArg h (hi (congrArg e hxy))

end StatementNotions.GenusOne
