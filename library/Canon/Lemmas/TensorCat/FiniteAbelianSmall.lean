/-
A finite abelian category has a small family of objects meeting every isomorphism class.
-/
import Canon.Lemmas.TensorCat.Finite.Morita
import Canon.Lemmas.TensorCat.FiniteLength
import Canon.Lemmas.TensorCat.LocallyFinite
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.Logic.Small.Basic
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Finite abelian categories are essentially small

Let `M` be a finite abelian category over a field `k`: locally finite, with enough projectives
and finitely many simple objects. The direct sum `G` of projective objects that map onto the
simple objects is a projective object that maps onto every simple object, so every object `X`
of `M` is a quotient of a finite power of `G`, by induction on a Jordan–Hölder series of `X`;
the same holds for the kernel, and `X` is the cokernel of a morphism between two finite powers
of `G`. The morphisms between finite powers of `G` are finite dimensional vector spaces, so
they form a small family as soon as the field is small.

* `TensorCat.HasFiniteLength.exists_jointly_epi`: an object of finite length receives a jointly
  epimorphic finite family of morphisms from a projective object that maps onto every simple
  object.
* `TensorCat.exists_iso_cokernel_of_forall_hasFiniteLength`: every object is the cokernel of
  a morphism between finite powers of such a projective object.
* `TensorCat.small_of_finite_of_small`: a finite dimensional vector space is small when the
  field is.
* `TensorCat.IsFiniteAbelian.exists_small_family`: a finite abelian category has a family of
  objects, indexed by a type of any universe in which the field is small, that meets every
  isomorphism class.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe w v u u'

section Generator

variable {C : Type u} [Category.{v} C] [Abelian C]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- An object of finite length receives a jointly epimorphic finite family of morphisms from
a projective object `G` that maps onto every simple object: a morphism out of the object that
vanishes on the family is zero. -/
theorem HasFiniteLength.exists_jointly_epi {G : C} [Projective G]
    (hG : ∀ S : C, Simple S → ∃ g : G ⟶ S, Epi g) {X : C} (h : HasFiniteLength X) :
    ∃ (m : ℕ) (f : Fin m → (G ⟶ X)), ∀ ⦃W : C⦄ (t : X ⟶ W), (∀ j, f j ≫ t = 0) → t = 0 := by
  induction h with
  | zero X hX => exact ⟨0, Fin.elim0, fun W t _ => hX.eq_of_src t 0⟩
  | @step X Y Z i p w hi hp hX hZ ih =>
    obtain ⟨m, f, hf⟩ := ih
    obtain ⟨g, hg⟩ := hG Z hZ
    obtain ⟨hp⟩ := hp
    have hpe : Epi p := epi_of_isColimit_cofork hp
    refine ⟨m + 1, Fin.cons (Projective.factorThru g p) fun j => f j ≫ i, fun W t ht => ?_⟩
    have h1 : i ≫ t = 0 := hf (i ≫ t) fun j => by
      have := ht j.succ
      rwa [Fin.cons_succ, Category.assoc] at this
    have h2 : p ≫ hp.desc (CokernelCofork.ofπ t h1) = t :=
      hp.fac (CokernelCofork.ofπ t h1) WalkingParallelPair.one
    have h3 : g ≫ hp.desc (CokernelCofork.ofπ t h1) = 0 := by
      have := ht 0
      rwa [Fin.cons_zero, ← h2, Projective.factorThru_comp_assoc] at this
    rw [← h2, (cancel_epi g).1 (h3.trans comp_zero.symm), comp_zero]

/-- In an abelian category whose objects have finite length, every object is the cokernel of
a morphism between two finite powers of a projective object `G` that maps onto every simple
object. -/
theorem exists_iso_cokernel_of_forall_hasFiniteLength (hC : ∀ X : C, HasFiniteLength X) {G : C}
    [Projective G] (hG : ∀ S : C, Simple S → ∃ g : G ⟶ S, Epi g) (X : C) :
    ∃ (m m' : ℕ) (φ : (⨁ fun _ : Fin m' => G) ⟶ ⨁ fun _ : Fin m => G),
      Nonempty (X ≅ cokernel φ) := by
  have key : ∀ Y : C, ∃ (m : ℕ) (F : (⨁ fun _ : Fin m => G) ⟶ Y), Epi F := fun Y => by
    obtain ⟨m, f, hf⟩ := (hC Y).exists_jointly_epi hG
    refine ⟨m, biproduct.desc f, Preadditive.epi_of_cancel_zero _ fun t ht => hf t fun j => ?_⟩
    rw [← biproduct.ι_desc f j, Category.assoc, ht, comp_zero]
  obtain ⟨m, F, hF⟩ := key X
  obtain ⟨m', F', hF'⟩ := key (kernel F)
  exact ⟨m, m', F' ≫ kernel.ι F, ⟨((cokernelIsCokernel (kernel.ι F)).coconePointUniqueUpToIso
    (Abelian.epiIsCokernelOfKernel (KernelFork.ofι (kernel.ι F) (kernel.condition F))
      (kernelIsKernel F))).symm ≪≫ (cokernelEpiComp F' (kernel.ι F)).symm⟩⟩

end Generator

section Small

variable (k : Type w) [Field k]

/-- A finite dimensional vector space over a field that is small in a universe is small in
that universe. -/
theorem small_of_finite_of_small (V : Type v) [AddCommGroup V] [Module k V] [Module.Finite k V]
    [Small.{u'} k] : Small.{u'} V := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' k V
  exact small_of_surjective hf

variable (M : Type u) [Category.{v} M] [Preadditive M] [Linear k M]

/-- A finite abelian category over a field `k` has a family of objects that meets every
isomorphism class and is indexed by a type of any universe in which `k` is small: the
cokernels of the morphisms between finite powers of a projective object that maps onto every
simple object. -/
theorem IsFiniteAbelian.exists_small_family [IsFiniteAbelian k M] [Small.{u'} k] :
    ∃ (ι : Type u') (obj : ι → M), ∀ X : M, ∃ i, Nonempty (X ≅ obj i) := by
  let _ := IsLocallyFinite.toAbelian k M
  have hbi : HasFiniteBiproducts M := IsLocallyFinite.hasFiniteBiproducts k M
  have hep : EnoughProjectives M := IsFiniteAbelian.enoughProjectives k
  obtain ⟨n, S, hS, hall⟩ := IsFiniteAbelian.finite_simples (k := k) (C := M)
  obtain ⟨G, hGp, hG⟩ : ∃ G : M, Projective G ∧ ∀ T : M, Simple T → ∃ g : G ⟶ T, Epi g :=
    ⟨⨁ fun i : Fin n => Projective.over (S i), projective_biproduct _, fun T hT => by
      obtain ⟨i, ⟨e⟩⟩ := hall T hT
      exact ⟨biproduct.π _ i ≫ Projective.π (S i) ≫ e.inv, inferInstance⟩⟩
  have hfin : ∀ X Y : M, Small.{u'} (X ⟶ Y) := fun X Y =>
    have := IsLocallyFinite.finite_hom (k := k) X Y
    small_of_finite_of_small k (X ⟶ Y)
  let I := Σ (m : ℕ) (m' : ℕ), ((⨁ fun _ : Fin m' => G) ⟶ ⨁ fun _ : Fin m => G)
  have hI : Small.{u'} I := inferInstance
  refine ⟨Shrink.{u'} I, fun i => cokernel ((equivShrink I).symm i).2.2, fun X => ?_⟩
  obtain ⟨m, m', φ, ⟨e⟩⟩ :=
    exists_iso_cokernel_of_forall_hasFiniteLength (IsLocallyFinite.hasFiniteLength (k := k)) hG X
  refine ⟨equivShrink I ⟨m, m', φ⟩, ?_⟩
  change Nonempty (X ≅ cokernel ((equivShrink I).symm (equivShrink I ⟨m, m', φ⟩)).2.2)
  rw [Equiv.symm_apply_apply]
  exact ⟨e⟩

end Small

end TensorCat
