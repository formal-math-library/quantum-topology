/-
The internal Hom functor out of a projective generator of a module category over a rigid
monoidal category is exact and faithful, and presents every object.
-/
import Canon.Lemmas.Ostrik.Lineator
import Canon.Lemmas.TensorCat.ActionAdjunction
import Canon.Lemmas.TensorCat.Finite.AdjointFunctor
import Canon.TensorCat.LinearFunctor
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Generator.Basic

/-!
# Exactness of the internal Hom functor and the canonical presentation

Let a monoidal category `B` act on a category `N` from the left and let `ih` be a choice of
internal Homs out of an object `q` of `N`, with internal Hom functor `Ψ = Ostrik.ihom ih`,
algebra `S = Ψ q` and right actions `Ostrik.ract ih n : Ψ n ⊗ S ⟶ Ψ n`.

* `TensorCat.nonempty_internalHom_of_isFiniteAbelian`: internal Homs exist when `B` is a finite
  linear abelian category and the action is right exact in the acting variable.
* `TensorCat.Ostrik.ihomAdjunction`: `Ψ` is right adjoint to `b ↦ b ⊙ₗ q`.
* `TensorCat.Ostrik.projective_actionObj`: if `B` is rigid and `q` is projective, every
  `b ⊙ₗ q` is projective.
* `TensorCat.Ostrik.preservesEpimorphisms_ihom`, `TensorCat.Ostrik.preservesFiniteColimits_ihom`:
  then `Ψ` sends epimorphisms to split epimorphisms, and it is exact.
* `TensorCat.Ostrik.faithful_ihom`: `Ψ` is faithful when `q` is a separator.
* `TensorCat.Ostrik.isColimit_presentation`: for such a `q`, every object `n` is the cokernel of
  `TensorCat.Ostrik.presentationMap ih n : (Ψ n ⊗ S) ⊙ₗ q ⟶ Ψ n ⊙ₗ q`, the difference of the
  action of `S` on `Ψ n` and of the evaluation of `S` on `q`, through the evaluation
  `Ψ n ⊙ₗ q ⟶ n`.

These are the facts behind the description of a finite module category over a finite tensor
category as the category of modules over an algebra (Douglas, Schommer-Pries and Snyder,
*Dualizable tensor categories*, Theorem 2.2.12).
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

universe w v u v₂ u₂

section Existence

variable {k : Type w} [Field k]
variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [Preadditive B] [Linear k B]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]

/-- An action that is right exact linear in each variable is bilinear on morphisms. -/
theorem actionLinear_of_isRightExactBilinear
    (hN : IsRightExactBilinear k (curriedAction B N)) : ActionLinear k B N where
  add_actionHomLeft _ _ m := (hN.2 m).1.map_add
  actionHomRight_add c _ _ _ _ := (hN.1 c).1.map_add
  smul_actionHomLeft r _ _ f m := (hN.2 m).2.1.map_smul f r
  actionHomRight_smul r c _ _ f := (hN.1 c).2.1.map_smul f r

/-- A linear category with finite colimits and finite-dimensional morphism spaces, acted on
by a finite linear abelian monoidal category through an action that is right exact linear in
each variable, has all internal Homs: the functor `b ↦ b ⊙ₗ q` has a right adjoint. -/
theorem nonempty_internalHom_of_isFiniteAbelian [IsFiniteAbelian k B] [HasFiniteColimits N]
    (hfin : ∀ X Y : N, Module.Finite k (X ⟶ Y))
    (hN : IsRightExactBilinear k (curriedAction B N)) (q n : N) :
    Nonempty (InternalHom B q n) := by
  have := (hN.2 q).isLeftAdjoint hfin
  let adj := Adjunction.ofIsLeftAdjoint ((curriedAction B N).flip.obj q)
  exact ⟨{ obj := (Functor.rightAdjoint ((curriedAction B N).flip.obj q)).obj n
           homEquiv := fun Z => adj.homEquiv Z n
           homEquiv_naturality := fun f g => adj.homEquiv_naturality_left f g }⟩

end Existence

namespace Ostrik

section Adjunction

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] {N : Type u₂} [Category.{v₂} N]
  [MonoidalLeftAction B N] {q : N} (ih : ∀ n : N, InternalHom B q n)

/-- The representing bijections of internal Homs out of `q` are natural in the target. -/
theorem homEquiv_comp {Z : B} {n n' : N} (f : Z ⊙ₗ q ⟶ n) (g : n ⟶ n') :
    (ih n').homEquiv Z (f ≫ g) = (ih n).homEquiv Z f ≫ ihomMap ih g := by
  apply (ih n').hom_ext_ev
  rw [InternalHom.homEquiv_actionHomLeft_comp_ev, comp_actionHomLeft, Category.assoc,
    ihomMap_ev, ← Category.assoc, InternalHom.homEquiv_actionHomLeft_comp_ev]

/-- The inverses of the representing bijections of internal Homs out of `q` are natural in
the source. -/
theorem homEquiv_symm_comp {Z' Z : B} {n : N} (f : Z' ⟶ Z) (g : Z ⟶ (ih n).obj) :
    ((ih n).homEquiv Z').symm (f ≫ g) = f ⊵ₗ q ≫ ((ih n).homEquiv Z).symm g := by
  rw [InternalHom.homEquiv_symm_apply, InternalHom.homEquiv_symm_apply, comp_actionHomLeft,
    Category.assoc]

/-- The internal Hom functor out of `q` is right adjoint to the functor `b ↦ b ⊙ₗ q`. -/
def ihomAdjunction : actionRight B q ⊣ ihom ih :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun Z n => (ih n).homEquiv Z
      homEquiv_naturality_left_symm := fun f g => homEquiv_symm_comp ih f g
      homEquiv_naturality_right := fun f g => homEquiv_comp ih f g }

/-- The internal Hom functor out of `q` preserves finite limits: it is a right adjoint. -/
theorem preservesFiniteLimits_ihom : PreservesFiniteLimits (ihom ih) := by
  have := (ihomAdjunction ih).rightAdjoint_preservesLimits
  exact ⟨fun _ _ _ => inferInstance⟩

/-- The internal Hom functor out of a separator is faithful. -/
theorem faithful_ihom (hq : IsSeparator q) : (ihom ih).Faithful where
  map_injective {n n'} f g h := by
    refine (isSeparator_def q).1 hq f g fun t => ?_
    have key : ∀ u : n ⟶ n', t ≫ u = (λₗ q).inv ≫
        ((ih n).homEquiv (𝟙_ B) ((λₗ q).hom ≫ t) ≫ ihomMap ih u) ⊵ₗ q ≫ (ih n').ev := by
      intro u
      rw [comp_actionHomLeft, Category.assoc, ihomMap_ev, ← Category.assoc,
        ← Category.assoc, Category.assoc _ _ (ih n).ev,
        InternalHom.homEquiv_actionHomLeft_comp_ev, Iso.inv_hom_id_assoc]
    have h' : ihomMap ih f = ihomMap ih g := h
    rw [key f, key g, h']

end Adjunction

section Projective

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [RigidCategory B]
  {N : Type u₂} [Category.{v₂} N] [MonoidalLeftAction B N] {q : N}
  (ih : ∀ n : N, InternalHom B q n)

/-- In a category acted on by a rigid monoidal category, the objects `b ⊙ₗ q` are projective
when `q` is: acting by `b` is left adjoint to acting by a dual of `b`, which preserves
epimorphisms. -/
theorem projective_actionObj [Projective q] (b : B) : Projective (b ⊙ₗ q) := by
  have := preservesFiniteColimits_actionLeft N (ᘁb)
  exact (actionLeftAdjunction N (ᘁb) b).map_projective q inferInstance

/-- The internal Hom functor out of a projective object, for a rigid acting category, sends
an epimorphism to a split epimorphism. -/
theorem exists_section_ihomMap [Projective q] {n n' : N} (e : n ⟶ n') [Epi e] :
    ∃ s : (ih n').obj ⟶ (ih n).obj, s ≫ ihomMap ih e = 𝟙 (ih n').obj := by
  have := projective_actionObj (q := q) (ih n').obj
  refine ⟨(ih n).homEquiv _ (Projective.factorThru (ih n').ev e), ?_⟩
  apply (ih n').hom_ext_ev
  rw [comp_actionHomLeft, Category.assoc, ihomMap_ev, ← Category.assoc,
    InternalHom.homEquiv_actionHomLeft_comp_ev, Projective.factorThru_comp, id_actionHomLeft,
    Category.id_comp]

/-- The internal Hom functor out of a projective object, for a rigid acting category,
preserves epimorphisms. -/
theorem preservesEpimorphisms_ihom [Projective q] : (ihom ih).PreservesEpimorphisms where
  preserves {n n'} e _ := by
    obtain ⟨s, hs⟩ := exists_section_ihomMap ih e
    have h : IsSplitEpi ((ihom ih).map e) := IsSplitEpi.mk' ⟨s, hs⟩
    infer_instance

end Projective

section Exact

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [Abelian B] [RigidCategory B]
  {N : Type u₂} [Category.{v₂} N] [Abelian N] [MonoidalLeftAction B N] {q : N}
  (ih : ∀ n : N, InternalHom B q n)

/-- The internal Hom functor out of a projective object of a category acted on by a rigid
monoidal category is exact: it preserves finite colimits as well. -/
theorem preservesFiniteColimits_ihom [Projective q] [(ihom ih).Additive] :
    PreservesFiniteColimits (ihom ih) := by
  have hl := preservesFiniteLimits_ihom ih
  have hepi := preservesEpimorphisms_ihom ih
  refine (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi (ihom ih)).2
    fun S hS => ⟨?_, ?_⟩
  · exact ((Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono (ihom ih)).1 hl S hS).1
  · have := hS.epi_g
    infer_instance

end Exact

section Presentation

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [Preadditive B]
  {N : Type u₂} [Category.{v₂} N] [Preadditive N] [MonoidalLeftAction B N] {q : N}
  (ih : ∀ n : N, InternalHom B q n)

omit [Preadditive B] [Preadditive N] in
/-- The lineator at `(Ψ n, q)` followed by the image of the evaluation of `Ψ n` is the right
action of the algebra of internal endomorphisms of `q` on `Ψ n`. -/
theorem tau_ihomMap_ev (n : N) :
    tau ih (ih n).obj q ≫ ihomMap ih (ih n).ev = ract ih n := by
  apply (ih n).hom_ext_ev
  rw [comp_actionHomLeft, Category.assoc, ihomMap_ev, ← Category.assoc, tau_ev,
    Category.assoc, ract_ev]

/-- The morphism `(Ψ n ⊗ S) ⊙ₗ q ⟶ Ψ n ⊙ₗ q` of the canonical presentation of `n`: the
difference of the right action of `S` on `Ψ n` and of the evaluation of `S` on `q`. -/
def presentationMap (n : N) : ((ih n).obj ⊗ (ih q).obj) ⊙ₗ q ⟶ (ih n).obj ⊙ₗ q :=
  ract ih n ⊵ₗ q - (αₗ (ih n).obj (ih q).obj q).hom ≫ (ih n).obj ⊴ₗ (ih q).ev

omit [Preadditive B] in
/-- The two morphisms of the canonical presentation have the same composite with the
evaluation. -/
theorem presentationMap_ev (n : N) : presentationMap ih n ≫ (ih n).ev = 0 := by
  rw [presentationMap, Preadditive.sub_comp, ract_ev, Category.assoc, sub_self]

end Presentation

section Cokernel

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [Abelian B] [RigidCategory B]
  {N : Type u₂} [Category.{v₂} N] [Abelian N] [MonoidalLeftAction B N] {q : N}
  (ih : ∀ n : N, InternalHom B q n)

/-- A short complex with a contracting homotopy at its middle object is exact. -/
theorem _root_.TensorCat.shortComplex_exact_of_homotopy {A : Type*} [Category A] [Abelian A]
    (S : ShortComplex A) (s₀ : S.X₃ ⟶ S.X₂) (s₁ : S.X₂ ⟶ S.X₁)
    (h : s₁ ≫ S.f + S.g ≫ s₀ = 𝟙 S.X₂) : S.Exact := by
  rw [S.exact_iff_kernel_ι_comp_cokernel_π_zero]
  have h' : kernel.ι S.g ≫ cokernel.π S.f =
      kernel.ι S.g ≫ (s₁ ≫ S.f + S.g ≫ s₀) ≫ cokernel.π S.f := by
    rw [h, Category.id_comp]
  rw [h']
  simp

omit [RigidCategory B] in
/-- The image under the internal Hom functor of the first morphism of the canonical
presentation, carried to `(Ψ n ⊗ S) ⊗ S ⟶ Ψ n ⊗ S` by the lineators, is the bar
differential: the difference of the action of `S` on `Ψ n` and of the multiplication of
`S`. -/
theorem tau_ihomMap_presentationMap [(ihom ih).Additive] (n : N) :
    tau ih ((ih n).obj ⊗ (ih q).obj) q ≫ ihomMap ih (presentationMap ih n) =
      (ract ih n ▷ (ih q).obj -
        (α_ (ih n).obj (ih q).obj (ih q).obj).hom ≫ (ih n).obj ◁ ract ih q) ≫
          tau ih (ih n).obj q := by
  have hsub : ihomMap ih (presentationMap ih n) =
      ihomMap ih (ract ih n ⊵ₗ q) -
        ihomMap ih ((αₗ (ih n).obj (ih q).obj q).hom ≫ (ih n).obj ⊴ₗ (ih q).ev) :=
    (ihom ih).map_sub
  have hcomp : ihomMap ih ((αₗ (ih n).obj (ih q).obj q).hom ≫ (ih n).obj ⊴ₗ (ih q).ev) =
      ihomMap ih (αₗ (ih n).obj (ih q).obj q).hom ≫ ihomMap ih ((ih n).obj ⊴ₗ (ih q).ev) :=
    ihomMap_comp ih _ _
  rw [hsub, hcomp, Preadditive.comp_sub, Preadditive.sub_comp, ← tau_naturality_left,
    ← Category.assoc (tau ih _ q), tau_associativity, Category.assoc, Category.assoc,
    Category.assoc, ← tau_naturality_right, ← MonoidalCategory.whiskerLeft_comp_assoc,
    tau_ihomMap_ev]

/-- Every object `n` is the cokernel of the first morphism of its canonical presentation,
through the evaluation `Ψ n ⊙ₗ q ⟶ n`, when `q` is a projective separator and the acting
category is rigid. -/
theorem isColimit_presentation [Projective q] [(ihom ih).Additive] (hq : IsSeparator q)
    (n : N) :
    Nonempty (IsColimit (CokernelCofork.ofπ (ih n).ev (presentationMap_ev ih n))) := by
  have hl := preservesFiniteLimits_ihom ih
  have hc := preservesFiniteColimits_ihom ih
  have hf := faithful_ihom ih hq
  have hT₁ : IsIso (tau ih (ih n).obj q) := isIso_tau ih (ih n).obj ((ih n).obj)ᘁ q
  let S : ShortComplex N := ShortComplex.mk (presentationMap ih n) (ih n).ev
    (presentationMap_ev ih n)
  -- the contracting homotopy of the bar sequence
  let h₀ : (ih n).obj ⟶ (ih n).obj ⊗ (ih q).obj :=
    (ρ_ (ih n).obj).inv ≫ (ih n).obj ◁ (ih q).unit
  let h₁ : (ih n).obj ⊗ (ih q).obj ⟶ ((ih n).obj ⊗ (ih q).obj) ⊗ (ih q).obj :=
    (ρ_ ((ih n).obj ⊗ (ih q).obj)).inv ≫ ((ih n).obj ⊗ (ih q).obj) ◁ (ih q).unit
  have H0 : h₀ ≫ ract ih n = 𝟙 _ := by
    change ((ρ_ (ih n).obj).inv ≫ (ih n).obj ◁ (ih q).unit) ≫
      InternalHom.comp (ih q) (ih n) (ih n) = 𝟙 _
    rw [Category.assoc, InternalHom.comp_unit, Iso.inv_hom_id]
  have H1 : h₁ ≫ ract ih n ▷ (ih q).obj = ract ih n ≫ h₀ := by
    change ((ρ_ ((ih n).obj ⊗ (ih q).obj)).inv ≫ ((ih n).obj ⊗ (ih q).obj) ◁ (ih q).unit) ≫
      ract ih n ▷ (ih q).obj = ract ih n ≫ (ρ_ (ih n).obj).inv ≫ (ih n).obj ◁ (ih q).unit
    rw [Category.assoc, whisker_exchange, ← Category.assoc, ← rightUnitor_inv_naturality,
      Category.assoc]
  have H2 : h₁ ≫ (α_ (ih n).obj (ih q).obj (ih q).obj).hom ≫ (ih n).obj ◁ ract ih q =
      𝟙 _ := by
    change ((ρ_ ((ih n).obj ⊗ (ih q).obj)).inv ≫ ((ih n).obj ⊗ (ih q).obj) ◁ (ih q).unit) ≫
      (α_ (ih n).obj (ih q).obj (ih q).obj).hom ≫
        (ih n).obj ◁ InternalHom.comp (ih q) (ih q) (ih q) = 𝟙 _
    have hu := InternalHom.comp_unit (ih q) (ih q)
    rw [Category.assoc, associator_naturality_right_assoc,
      ← MonoidalCategory.whiskerLeft_comp, hu]
    simp
  have hS : (S.map (ihom ih)).Exact := by
    refine shortComplex_exact_of_homotopy (S.map (ihom ih))
      (h₀ ≫ tau ih (ih n).obj q)
      (-(inv (tau ih (ih n).obj q) ≫ h₁ ≫ tau ih ((ih n).obj ⊗ (ih q).obj) q)) ?_
    change (-(inv (tau ih (ih n).obj q) ≫ h₁ ≫ tau ih ((ih n).obj ⊗ (ih q).obj) q)) ≫
        ihomMap ih (presentationMap ih n) + ihomMap ih (ih n).ev ≫ h₀ ≫ tau ih (ih n).obj q =
      𝟙 _
    have hev : ihomMap ih (ih n).ev = inv (tau ih (ih n).obj q) ≫ ract ih n := by
      rw [IsIso.eq_inv_comp, tau_ihomMap_ev]
    have key : h₁ ≫ (ract ih n ▷ (ih q).obj -
        (α_ (ih n).obj (ih q).obj (ih q).obj).hom ≫ (ih n).obj ◁ ract ih q) =
          ract ih n ≫ h₀ - 𝟙 _ := by
      rw [Preadditive.comp_sub, H1, H2]
    have e1 : (-(inv (tau ih (ih n).obj q) ≫ h₁ ≫ tau ih ((ih n).obj ⊗ (ih q).obj) q)) ≫
        ihomMap ih (presentationMap ih n) =
          -(inv (tau ih (ih n).obj q) ≫ (ract ih n ≫ h₀ - 𝟙 _) ≫ tau ih (ih n).obj q) := by
      rw [Preadditive.neg_comp, Category.assoc, Category.assoc, tau_ihomMap_presentationMap,
        ← Category.assoc h₁, key]
    rw [e1, hev]
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc, Category.id_comp,
      IsIso.inv_hom_id, neg_sub, sub_add_cancel]
  have hS' : S.Exact := (S.exact_map_iff_of_faithful (ihom ih)).1 hS
  have hepi : Epi S.g := by
    have hpe := preservesEpimorphisms_ihom ih
    have h2 : (h₀ ≫ tau ih (ih n).obj q) ≫ (ihom ih).map (ih n).ev = 𝟙 _ := by
      change (h₀ ≫ tau ih (ih n).obj q) ≫ ihomMap ih (ih n).ev = 𝟙 _
      rw [Category.assoc, tau_ihomMap_ev, H0]
    have h3 : IsSplitEpi ((ihom ih).map (ih n).ev) := IsSplitEpi.mk' ⟨_, h2⟩
    exact (ihom ih).epi_of_epi_map inferInstance
  exact ⟨hS'.gIsCokernel⟩

end Cokernel

end Ostrik

end TensorCat
