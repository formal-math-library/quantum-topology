/-
In an exact module category, projective objects act by injective objects.
-/
import Canon.Lemmas.TensorCat.ActionAdjunction
import Canon.Lemmas.TensorCat.DualProjective
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.TensorCat.ModuleCategory
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# Projective objects act by injective objects

Let `M` be an exact module category over a multitensor category `C`. Acting by an object of
`C` is a functor with adjoints on both sides, the actions of its duals, so it preserves
monomorphisms and epimorphisms. Acting by a projective object `Q` turns a monomorphism into a
split monomorphism, because the cokernel, being of the form `Q ⊙ₗ -`, is projective. Hence
`P ⊙ₗ m` is injective for every projective object `P`: a morphism to it is a morphism from
the action of the dual of `P`, which is projective as well.

* `TensorCat.mono_actionHomRight_of_isMultitensor`,
  `TensorCat.epi_actionHomRight_of_isMultitensor`: the action of an object preserves
  monomorphisms and epimorphisms.
* `TensorCat.exists_retraction_actionHomRight`: the action of a projective object splits
  monomorphisms.
* `TensorCat.IsExactModuleCategory.injective_actionObj`: the object `P ⊙ₗ m` is injective.
-/

universe w v₁ u₁ v₂ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

namespace TensorCat

section Action

variable (k : Type w) [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsMultitensor k C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M]

include k in
/-- Acting by an object of a multitensor category preserves monomorphisms: it is a right
adjoint. -/
theorem mono_actionHomRight_of_isMultitensor (X : C) {a b : M} (i : a ⟶ b) [Mono i] :
    Mono (X ⊴ₗ i) := by
  obtain ⟨Y, ⟨_⟩⟩ := IsMultitensor.exists_rightDual k X
  have := Functor.preservesMonomorphisms_of_adjunction (actionLeftAdjunction M X Y)
  exact (actionLeft M X).map_mono i

include k in
/-- Acting by an object of a multitensor category preserves epimorphisms: it is a left
adjoint. -/
theorem epi_actionHomRight_of_isMultitensor (X : C) {a b : M} (p : a ⟶ b) [Epi p] :
    Epi (X ⊴ₗ p) := by
  obtain ⟨Y, ⟨_⟩⟩ := IsMultitensor.exists_leftDual k X
  have := Functor.preservesEpimorphisms_of_adjunction (actionLeftAdjunction M Y X)
  exact (actionLeft M X).map_epi p

end Action

section Exact

variable (k : Type w) [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsMultitensor k C] {M : Type u₂} [Category.{v₂} M] [Preadditive M]
  [Linear k M] [MonoidalLeftAction C M] [IsExactModuleCategory k C M]

include k in
/-- In an exact module category over a multitensor category, acting by a projective object
turns a monomorphism into a split monomorphism: its cokernel is projective. -/
theorem exists_retraction_actionHomRight (Q : C) (hQ : Projective Q) {a b : M} (i : a ⟶ b)
    [Mono i] : ∃ r : Q ⊙ₗ b ⟶ Q ⊙ₗ a, Q ⊴ₗ i ≫ r = 𝟙 (Q ⊙ₗ a) := by
  let _ := IsLocallyFinite.toAbelian k M
  obtain ⟨rig⟩ := IsMultitensor.rigid (k := k) (C := C)
  have hadd : (actionLeft M Q).Additive :=
    ⟨fun {_ _ f g} => ActionLinear.actionHomRight_add (k := k) Q f g⟩
  have hcolim := preservesFiniteColimits_actionLeft M Q
  have hlim := preservesFiniteLimits_actionLeft M Q
  let S : ShortComplex M := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel i)
      mono_f := inferInstanceAs (Mono i)
      epi_g := inferInstanceAs (Epi (cokernel.π i)) }
  have hS' : (S.map (actionLeft M Q)).ShortExact := hS.map_of_exact (actionLeft M Q)
  have hproj : Projective (S.map (actionLeft M Q)).X₃ :=
    IsExactModuleCategory.projective_actionObj (k := k) Q (cokernel i) hQ
  exact ⟨(hS'.splittingOfProjective).r, (hS'.splittingOfProjective).f_r⟩

include k in
/-- **Projective objects act by injective objects.** In an exact module category over a
multitensor category, the action of a projective object `P` on any object is injective: a
morphism to `P ⊙ₗ m` is a morphism from the action of the dual of `P`, which is projective,
and acting by a projective object turns monomorphisms into split monomorphisms. -/
theorem IsExactModuleCategory.injective_actionObj (P : C) (m : M) (hP : Projective P) :
    Injective (P ⊙ₗ m) := by
  obtain ⟨Q, ⟨_⟩⟩ := IsMultitensor.exists_rightDual k P
  have hQ : Projective Q := projective_of_exactPairing P Q (IsMultitensor.exists_leftDual k P)
    (IsMultitensor.exists_rightDual k)
  refine ⟨fun {a b} g i _ => ?_⟩
  obtain ⟨r, hr⟩ := exists_retraction_actionHomRight k Q hQ i
  let g' : a ⟶ (actionLeft M P).obj m := g
  let r' : (actionLeft M Q).obj b ⟶ (actionLeft M Q).obj a := r
  have hr' : (actionLeft M Q).map i ≫ r' = 𝟙 ((actionLeft M Q).obj a) := hr
  refine ⟨(actionLeftAdjunction M P Q).homEquiv b m
    (r' ≫ ((actionLeftAdjunction M P Q).homEquiv a m).symm g'), ?_⟩
  have h := (actionLeftAdjunction M P Q).homEquiv_naturality_left i
    (r' ≫ ((actionLeftAdjunction M P Q).homEquiv a m).symm g')
  rw [reassoc_of% hr', Equiv.apply_symm_apply] at h
  exact h.symm

end Exact

end TensorCat
