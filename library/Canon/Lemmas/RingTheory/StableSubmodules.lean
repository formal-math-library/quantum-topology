import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.RingTheory.Flat.Stability

/-!
# Finite submodules that are stable under operators on a base change

Operators on a module may extend to a faithfully flat base change of it and act there through the
coefficients of generators, as vertical vector fields do on a fibre product.  Then they preserve a
finitely generated submodule around every element.

## Main results

* `IsBaseChange.exists_fg_forall_mem`
-/

open TensorProduct

/-- **Stable finite submodules**: operators which act on a faithfully flat base change through the
coefficients of generators preserve a finitely generated submodule around every element. -/
theorem IsBaseChange.exists_fg_forall_mem {R S M M' : Type*} [CommRing R] [CommRing S]
    [IsNoetherianRing S] [Algebra R S] [Module.FaithfullyFlat R S] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module S M'] [Module R M'] [IsScalarTower R S M'] {f : M →ₗ[R] M'}
    (hf : IsBaseChange S f) {g : M → M'} (hg : Submodule.span S (Set.range g) = ⊤) (m : M) :
    ∃ N : Submodule R M, N.FG ∧ m ∈ N ∧ ∀ (v : M → M) (P : M' →+ M'), (∀ x, P (f x) = f (v x)) →
      (∀ (s : S) (x : M), P (s • g x) ∈ Submodule.span S {g x}) → ∀ x ∈ N, v x ∈ N := by
  classical
  obtain ⟨T, hT, hmT⟩ := Submodule.mem_span_finite_of_mem_span (hg.ge (x := f m) trivial)
  let N' := Submodule.span S (T : Set M')
  let N : Submodule R M := (N'.restrictScalars R).comap f
  let i : S ⊗[R] N →ₗ[S] M' := hf.equiv.toLinearMap ∘ₗ AlgebraTensorModule.lTensor S S N.subtype
  have hi : Function.Injective i := hf.equiv.injective.comp
    (Module.Flat.lTensor_preserves_injective_linearMap _ N.injective_subtype)
  have hi' : LinearMap.range i ≤ N' := by
    rintro _ ⟨x, rfl⟩
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact N'.zero_mem
    | add x y hx hy => rw [map_add]; exact N'.add_mem hx hy
    | tmul a x => simpa [i, IsBaseChange.equiv_tmul] using N'.smul_mem a x.2
  have : Module.Finite S N' := .span_of_finite S T.finite_toSet
  have : Module.Finite S (S ⊗[R] N) := .of_injective
    (Submodule.inclusion hi' ∘ₗ i.rangeRestrict)
    ((Submodule.inclusion_injective hi').comp ((LinearMap.injective_rangeRestrict_iff i).2 hi))
  have : Module.Finite R N := .of_finite_tensorProduct_of_faithfullyFlat S
  refine ⟨N, Module.Finite.iff_fg.1 this, hmT, fun v P hP hPg x hx => ?_⟩
  change f (v x) ∈ N'
  rw [← hP]
  have h1 : ∀ y ∈ N', ∀ a : S, P (a • y) ∈ N' := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨z, rfl⟩ : y ∈ Set.range g := hT hy
      exact fun a => Submodule.span_mono (Set.singleton_subset_iff.2 hy) (hPg a z)
    | zero => intro a; rw [smul_zero, map_zero]; exact N'.zero_mem
    | add y z _ _ hy hz => intro a; rw [smul_add, map_add]; exact N'.add_mem (hy a) (hz a)
    | smul b y _ hy => intro a; rw [smul_smul]; exact hy _
  simpa using h1 (f x) hx 1
