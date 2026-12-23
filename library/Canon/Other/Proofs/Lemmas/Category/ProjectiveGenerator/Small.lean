import Canon.Other.Proofs.Lemmas.Category.ProjectiveGenerator.Existence
import Mathlib.CategoryTheory.EssentiallySmall
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Finite categories are essentially small

Every object of a finite category is the cokernel of a morphism between finite sums of copies of
a projective generator, and spaces of morphisms are finite dimensional, so the category is
essentially small in the universe of the field. The isomorphism classes of objects are indexed by
triples of two natural numbers and a list of scalars, whatever the category.

See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Section 1.8.
-/

noncomputable section

open CategoryTheory Limits

namespace Canon

universe w v u

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
  [IsFiniteCategory k C]

include k

/-- A finite category is locally small in the universe of the field. -/
theorem IsFiniteCategory.locallySmall : LocallySmall.{w} C :=
  ⟨fun X Y ↦
    have := IsLocallyFinite.finiteDimensional_hom (k := k) X Y
    small_map (Module.finBasis k (X ⟶ Y)).equivFun.toEquiv⟩

/-- One set of indices, depending on the field alone, reaches every isomorphism class of objects
of every finite category. -/
theorem IsFiniteCategory.exists_objects :
    ∃ f : ℕ × ℕ × List k → C, ∀ X : C, ∃ i, Nonempty (f i ≅ X) := by
  classical
  obtain ⟨U, -, hU⟩ := exists_projective_generator k C
  choose n s hs using hU
  let P : ℕ → C := fun m ↦ ⨁ fun _ : Fin m ↦ U
  let e : ∀ X, P (n X) ⟶ X := fun X ↦ biproduct.desc (s X)
  have he : ∀ X, Epi (e X) := fun X ↦ ⟨fun f g h ↦ hs X f g fun i ↦ by
    simpa [e] using congrArg (biproduct.ι (fun _ : Fin (n X) ↦ U) i ≫ ·) h⟩
  let b := fun p q ↦
    have := IsLocallyFinite.finiteDimensional_hom (k := k) (P p) (P q)
    (Module.finBasis k (P p ⟶ P q)).equivFun
  refine ⟨fun i ↦ cokernel ((b i.1 i.2.1).symm fun j ↦ i.2.2.getD j 0), fun X ↦ ?_⟩
  have := he X
  have := he (kernel (e X))
  let g : P (n (kernel (e X))) ⟶ P (n X) := e (kernel (e X)) ≫ kernel.ι (e X)
  refine ⟨(n (kernel (e X)), n X, List.ofFn (b _ _ g)), ⟨?_⟩⟩
  refine eqToIso (congrArg (fun f ↦ cokernel f) (?_ : _ = g)) ≪≫
    cokernelEpiComp (e (kernel (e X))) (kernel.ι (e X)) ≪≫
    IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel (kernel.ι (e X)))
      (Abelian.epiIsCokernelOfKernel _ (limit.isLimit (parallelPair (e X) 0)))
  exact (congrArg (b _ _).symm (funext fun j ↦ by simp)).trans ((b _ _).symm_apply_apply g)

/-- A finite category is essentially small in the universe of the field. -/
theorem IsFiniteCategory.essentiallySmall : EssentiallySmall.{w} C := by
  refine (essentiallySmall_iff C).2 ⟨?_, IsFiniteCategory.locallySmall k C⟩
  obtain ⟨f, hf⟩ := IsFiniteCategory.exists_objects k C
  refine small_of_surjective (f := fun i ↦ toSkeleton (f i)) fun c ↦ ?_
  obtain ⟨X, rfl⟩ := Quotient.exists_rep c
  obtain ⟨i, ⟨e⟩⟩ := hf X
  exact ⟨i, Quotient.sound ⟨e⟩⟩

end Canon

end
