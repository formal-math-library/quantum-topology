/-
The internal Hom of an exact module category is right exact and linear in each variable.
-/
import Canon.Lemmas.TensorCat.Dual.HomPairingExact
import Canon.Lemmas.TensorCat.Dual.InternalHomExact
import Canon.Lemmas.TensorCat.ModuleCategory
import Canon.TensorCat.TC.Cells

/-!
# Exactness of the internal Hom of an exact module category

Let a rigid linear abelian monoidal category `A` with enough projective objects act bilinearly
on a linear abelian category `M`, with a choice `ih` of internal Homs, and assume that `M` is an
exact module category: `P ⊙ₗ m` is projective for every projective object `P` of `A` and every
object `m` of `M`. Then the internal Hom `(m, m₁) ↦ Hom(m₁, m)` is right exact and linear in
each variable (`TensorCat.Ostrik.isRightExactBilinear_ihomFunctor_of_projective_actionObj`).
For a finite bimodule category between finite tensor categories this is
`TensorCat.FinBimodCat.isRightExactBilinear_ihomFunctor_of_projective_actionObj`.

The internal Hom is left exact in each variable because `Hom(a, Hom(m₁, m))` is
`Hom(a ⊙ₗ m₁, m)`. A morphism of `A` is an epimorphism as soon as every morphism from a
projective object to its target factors through it, and for a projective object `P`:

* a morphism `P ⊙ₗ m₁ ⟶ m'` lifts along an epimorphism `m ⟶ m'`, since `P ⊙ₗ m₁` is projective
  (`TensorCat.Ostrik.epi_ihomMap_of_projective`);
* a morphism `P ⊙ₗ m₁' ⟶ m` extends along a monomorphism `m₁' ⟶ m₁`, since the action of `P`
  turns it into a split monomorphism, its cokernel being projective
  (`TensorCat.Ostrik.epi_ihomPre_of_retraction`).
-/

universe w v u v₁ u₁ v₂ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction Opposite

namespace TensorCat.Ostrik

attribute [local instance] opLinear

section Transpose

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction A M] (ih : ∀ m₁ m : M, InternalHom A m₁ m)

/-- The representing bijections of the internal Homs are natural in the first variable: the
morphism matched with `φ` after `a ⊴ₗ h` is the morphism matched with `φ`, followed by the
morphism of internal Homs induced by `h`. -/
theorem homEquiv_actionHomRight_comp {a : A} {m₁ m₁' : M} (h : m₁' ⟶ m₁) {m : M}
    (φ : a ⊙ₗ m₁ ⟶ m) :
    (ih m₁' m).homEquiv a (a ⊴ₗ h ≫ φ) = (ih m₁ m).homEquiv a φ ≫ ihomPre ih h m := by
  apply (ih m₁' m).hom_ext_ev
  rw [InternalHom.homEquiv_actionHomLeft_comp_ev, comp_actionHomLeft, Category.assoc,
    ihomPre_ev, ← action_exchange_assoc, InternalHom.homEquiv_actionHomLeft_comp_ev]

/-- The internal Hom out of `m₁` sends an epimorphism to an epimorphism when the action of
every projective object on `m₁` is projective. -/
theorem epi_ihomMap_of_projective [EnoughProjectives A] {m₁ : M}
    (hproj : ∀ P : A, Projective P → Projective (P ⊙ₗ m₁)) {m m' : M} (e : m ⟶ m') [Epi e] :
    Epi (ihomMap (ih m₁) e) := by
  have := hproj (Projective.over (ih m₁ m').obj) inferInstance
  have h : (ih m₁ m).homEquiv _ (Projective.factorThru
      (((ih m₁ m').homEquiv _).symm (Projective.π (ih m₁ m').obj)) e) ≫ ihomMap (ih m₁) e =
        Projective.π (ih m₁ m').obj := by
    rw [← homEquiv_comp, Projective.factorThru_comp, Equiv.apply_symm_apply]
  exact epi_of_epi_fac h

/-- The internal Hom into `m` sends a morphism `i : m₁' ⟶ m₁` to an epimorphism when the
action of every projective object turns `i` into a split monomorphism. -/
theorem epi_ihomPre_of_retraction [EnoughProjectives A] {m₁ m₁' : M} (i : m₁' ⟶ m₁)
    (hi : ∀ P : A, Projective P → ∃ r : P ⊙ₗ m₁ ⟶ P ⊙ₗ m₁', P ⊴ₗ i ≫ r = 𝟙 (P ⊙ₗ m₁'))
    (m : M) : Epi (ihomPre ih i m) := by
  obtain ⟨r, hr⟩ := hi (Projective.over (ih m₁' m).obj) inferInstance
  have h : (ih m₁ m).homEquiv _
      (r ≫ ((ih m₁' m).homEquiv _).symm (Projective.π (ih m₁' m).obj)) ≫ ihomPre ih i m =
        Projective.π (ih m₁' m).obj := by
    rw [← homEquiv_actionHomRight_comp, reassoc_of% hr, Equiv.apply_symm_apply]
  exact epi_of_epi_fac h

/-- The internal Hom into `m` sends a morphism `p` to a monomorphism when the action of every
object turns `p` into an epimorphism. -/
theorem mono_ihomPre_of_epi {m₁ m₁'' : M} (p : m₁ ⟶ m₁'') (hp : ∀ a : A, Epi (a ⊴ₗ p))
    (m : M) : Mono (ihomPre ih p m) where
  right_cancellation {a} t₁ t₂ h := by
    have := hp a
    apply ((ih m₁'' m).homEquiv a).symm.injective
    rw [← cancel_epi (a ⊴ₗ p)]
    apply ((ih m₁ m).homEquiv a).injective
    rw [homEquiv_actionHomRight_comp, homEquiv_actionHomRight_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, h]

end Transpose

section Exact

variable {k : Type w} [Field k] {A M : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction A M]
  [ActionLinear k A M] (ih : ∀ m₁ m : M, InternalHom A m₁ m)

include k in
/-- Let `i : x' ⟶ x` and `p : x ⟶ x''` be morphisms such that the action of every object `a`
turns `p` into a cokernel of the action of `a` on `i`, in the weak sense that every morphism
out of `a ⊙ₗ x` that vanishes on `a ⊙ₗ x'` factors through `a ⊴ₗ p`. Then every morphism to
`Hom(x, m)` that vanishes after the morphism to `Hom(x', m)` induced by `i` factors through
the morphism `Hom(x'', m) ⟶ Hom(x, m)` induced by `p`. -/
theorem exists_comp_ihomPre_eq {x' x x'' : M} (i : x' ⟶ x) (p : x ⟶ x'') (m : M)
    (hp : ∀ (a : A) (φ : a ⊙ₗ x ⟶ m), a ⊴ₗ i ≫ φ = 0 → ∃ ψ : a ⊙ₗ x'' ⟶ m, a ⊴ₗ p ≫ ψ = φ)
    {a : A} (t : a ⟶ (ih x m).obj) (ht : t ≫ ihomPre ih i m = 0) :
    ∃ u : a ⟶ (ih x'' m).obj, u ≫ ihomPre ih p m = t := by
  have h0 : a ⊴ₗ i ≫ ((ih x m).homEquiv a).symm t = 0 := by
    apply ((ih x' m).homEquiv a).injective
    rw [homEquiv_actionHomRight_comp, Equiv.apply_symm_apply, ht]
    apply (ih x' m).hom_ext_ev
    rw [InternalHom.homEquiv_actionHomLeft_comp_ev, ActionLinear.zero_actionHomLeft k,
      zero_comp]
  obtain ⟨ψ, hψ⟩ := hp a _ h0
  exact ⟨(ih x'' m).homEquiv a ψ, by
    rw [← homEquiv_actionHomRight_comp, hψ, Equiv.apply_symm_apply]⟩

end Exact

section Retraction

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] [RigidCategory A]
  {M : Type u₂} [Category.{v₂} M] [Abelian M] [MonoidalLeftAction A M]

/-- If the action of the object `P` of a rigid monoidal category on the abelian category `M` is
additive and sends every object to a projective object, then it turns every monomorphism into
a split monomorphism: the cokernel of its image is projective. -/
theorem exists_retraction_actionHomRight_of_projective (P : A) [(actionLeft M P).Additive]
    (hP : ∀ m : M, Projective (P ⊙ₗ m)) {x' x : M} (i : x' ⟶ x) [Mono i] :
    ∃ r : P ⊙ₗ x ⟶ P ⊙ₗ x', P ⊴ₗ i ≫ r = 𝟙 (P ⊙ₗ x') := by
  have hcolim := preservesFiniteColimits_actionLeft M P
  have hlim := preservesFiniteLimits_actionLeft M P
  let S : ShortComplex M := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel i)
      mono_f := inferInstanceAs (Mono i)
      epi_g := inferInstanceAs (Epi (cokernel.π i)) }
  have hS' : (S.map (actionLeft M P)).ShortExact := hS.map_of_exact (actionLeft M P)
  have hproj : Projective (S.map (actionLeft M P)).X₃ := hP (cokernel i)
  exact ⟨(hS'.splittingOfProjective).r, (hS'.splittingOfProjective).f_r⟩

end Retraction

section Bilinear

variable {k : Type w} [Field k] {A M : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction A M]
  [ActionLinear k A M] (ih : ∀ m₁ m : M, InternalHom A m₁ m)

/-- **The internal Hom of an exact module category is exact.** Let `A` be a rigid linear
abelian monoidal category with enough projective objects that acts bilinearly on the linear
abelian category `M`, in such a way that `P ⊙ₗ m` is projective for every projective object
`P` of `A` and every object `m` of `M`. Then the internal Hom `(m, m₁) ↦ Hom(m₁, m)` is right
exact and linear in each variable. -/
theorem isRightExactBilinear_ihomFunctor_of_projective_actionObj [RigidCategory A]
    [EnoughProjectives A] (hA : ∃ a : Abelian A, a.toPreadditive = ‹Preadditive A›)
    (hM : ∃ a : Abelian M, a.toPreadditive = ‹Preadditive M›)
    (hproj : ∀ (P : A) (m : M), Projective P → Projective (P ⊙ₗ m)) :
    IsRightExactBilinear k (ihomFunctor ih) := by
  obtain ⟨a, ha⟩ := hA
  subst ha
  obtain ⟨b, hb⟩ := hM
  subst hb
  have hadd : ∀ P : A, (actionLeft M P).Additive := fun P =>
    ⟨fun {_ _ f g} => ActionLinear.actionHomRight_add (k := k) P f g⟩
  refine ⟨fun m => ?_, fun n => ?_⟩
  · have := ihomFunctor_obj_additive (k := k) ih m
    refine ⟨inferInstance, ihomFunctor_obj_linear ih m, ?_⟩
    have : PreservesFiniteLimits ((ihomFunctor ih).obj m).rightOp := by
      refine (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).2
        fun S hS => ⟨?_, ?_⟩
      · have hE : ∀ a : A, (S.map (actionLeft M a)).Exact ∧ Epi (a ⊴ₗ S.g) := fun a =>
          haveI := hadd a
          (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi (actionLeft M a)).1
            (preservesFiniteColimits_actionLeft M a) S hS
        have hp : ∀ (a : A) (φ : a ⊙ₗ S.X₂ ⟶ m), a ⊴ₗ S.f ≫ φ = 0 →
            ∃ ψ : a ⊙ₗ S.X₃ ⟶ m, a ⊴ₗ S.g ≫ ψ = φ := fun a φ hφ =>
          haveI : Epi (S.map (actionLeft M a)).g := (hE a).2
          ⟨(hE a).1.desc φ hφ, (hE a).1.g_desc φ hφ⟩
        have hmono : Mono (ihomPre ih S.g m) := mono_ihomPre_of_epi ih S.g (fun a => (hE a).2) m
        rw [← ShortComplex.exact_unop_iff]
        exact ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι' (hi := hmono) _ _
          fun t ht => ⟨_, (exists_comp_ihomPre_eq (k := k) ih S.f S.g m hp t ht).choose_spec⟩)
      · have := hS.mono_f
        have : Epi (ihomPre ih S.f m) := epi_ihomPre_of_retraction ih S.f (fun P hP =>
          haveI := hadd P
          exists_retraction_actionHomRight_of_projective P (fun x => hproj P x hP) S.f) m
        exact inferInstanceAs (Mono (ihomPre ih S.f m).op)
    exact preservesFiniteColimits_leftOp ((ihomFunctor ih).obj m).rightOp
  · have := ihomFunctor_flip_obj_additive (k := k) ih n
    refine ⟨inferInstance, ihomFunctor_flip_obj_linear ih n, ?_⟩
    have hl : PreservesFiniteLimits ((ihomFunctor ih).flip.obj n) :=
      preservesFiniteLimits_ihom (ih n.unop)
    refine (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi _).2
      fun S hS => ⟨?_, ?_⟩
    · exact ((Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).1 hl S hS).1
    · have := hS.epi_g
      exact epi_ihomMap_of_projective ih (fun P hP => hproj P n.unop hP) S.g

end Bilinear

end TensorCat.Ostrik

namespace TensorCat.FinBimodCat

attribute [local instance] opLinear

variable {k : Type w} [Field k] {A B : FinTensorCat.{w, v, u} k}

/-- **Exact module categories have exact internal Homs.** Let `M` be a finite bimodule category
from `A` to `B` that is exact as a left module category over `A`: `P ⊙ₗ m` is projective for
every projective object `P` of `A` and every object `m` of `M`. Then for every choice `ih` of
internal Homs of `M` in `A`, the internal Hom `(m, m₁) ↦ Hom(m₁, m)` is right exact and linear
in each variable. -/
theorem isRightExactBilinear_ihomFunctor_of_projective_actionObj (M : FinBimodCat k A B)
    (ih : ∀ m₁ m : M.carrier, InternalHom A.carrier m₁ m)
    (hM : ∀ (P : A.carrier) (m : M.carrier), Projective P → Projective (P ⊙ₗ m)) :
    IsRightExactBilinear k (Ostrik.ihomFunctor ih) := by
  obtain ⟨rig⟩ := A.rigid
  have := actionLinear_of_isRightExactBilinear M.leftAction_bilinear
  have : EnoughProjectives A.carrier := IsFiniteAbelian.enoughProjectives k
  exact Ostrik.isRightExactBilinear_ihomFunctor_of_projective_actionObj ih
    (IsLocallyFinite.abelian (k := k)) (IsLocallyFinite.abelian (k := k)) hM

end TensorCat.FinBimodCat
