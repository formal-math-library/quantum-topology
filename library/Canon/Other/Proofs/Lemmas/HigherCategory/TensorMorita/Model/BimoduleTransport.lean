import Canon.Other.Proofs.HigherCategory.TensorMorita.Bundled
import Canon.Other.Proofs.Lemmas.Category.Action.Equivalence
import Canon.Other.Proofs.Lemmas.Category.Linear.RestrictLeftLinear
import Canon.Other.Proofs.Lemmas.Category.RightExactLinear
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Bimodule categories carried to equivalent categories

A bimodule category gives one on any category linearly equivalent to it, and one over any linear
monoidal categories mapping to the two that act; bimodule functors are carried along in both
cases, and the equivalence is an equivalence of bimodule categories. This is how a bimodule
category is moved to the coded categories.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxRightLinear
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe w v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {M : Type u₃} [Category.{v₃} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory k C D M]
  {N : Type u₄} [Category.{v₄} N] [Preadditive N] [Linear k N]

section Equivalence

variable (e : M ≌ N) [e.functor.Additive] [e.functor.Linear k]

/-- The bimodule category carried along a linear equivalence. -/
@[instance_reducible]
def BimoduleCategory.ofEquivalence :
    letI := leftActionOfEquivalence (C := C) e
    letI := rightActionOfEquivalence (C := D) e
    BimoduleCategory k C D N :=
  letI := leftActionOfEquivalence (C := C) e
  letI := rightActionOfEquivalence (C := D) e
  have hf : IsRightExactLinear k e.functor := ⟨inferInstance, inferInstance, inferInstance⟩
  have hi : IsRightExactLinear k e.inverse := ⟨inferInstance, inferInstance, inferInstance⟩
  { left_actionLeft := fun c ↦
      (hi.comp (BimoduleCategory.left_actionLeft (D := D) c)).comp hf
    left_actionRight := fun n ↦
      (BimoduleCategory.left_actionRight (D := D) (e.inverse.obj n)).comp hf
    right_actionRight := fun d ↦
      (hi.comp (BimoduleCategory.right_actionRight (C := C) d)).comp hf
    right_actionLeft := fun n ↦
      (BimoduleCategory.right_actionLeft (C := C) (e.inverse.obj n)).comp hf
    middle := fun c n d ↦ e.functor.mapIso
      { hom := e.unitInv.app (c ⊙ₗ e.inverse.obj n) ⊵ᵣ d ≫
          (BimoduleCategory.middle k c (e.inverse.obj n) d).hom ≫
            c ⊴ₗ e.unit.app (e.inverse.obj n ⊙ᵣ d)
        inv := c ⊴ₗ e.unitInv.app (e.inverse.obj n ⊙ᵣ d) ≫
          (BimoduleCategory.middle k c (e.inverse.obj n) d).inv ≫
            e.unit.app (c ⊙ₗ e.inverse.obj n) ⊵ᵣ d }
    middle_naturality_left := fun f n d ↦ by
      change e.functor.map (e.inverse.map (e.functor.map _) ⊵ᵣ d) ≫ e.functor.map _ =
        e.functor.map _ ≫ e.functor.map _
      simp [← Functor.map_comp, MonoidalRightAction.comp_actionHomLeft,
        MonoidalLeftAction.action_exchange,
        reassoc_of% BimoduleCategory.middle_naturality_left (k := k) f (e.inverse.obj n) d]
    middle_naturality := fun c _ _ g d ↦ by
      change e.functor.map (e.inverse.map (e.functor.map _) ⊵ᵣ d) ≫ e.functor.map _ =
        e.functor.map _ ≫ e.functor.map (c ⊴ₗ e.inverse.map (e.functor.map _))
      simp [← Functor.map_comp, MonoidalRightAction.comp_actionHomLeft,
        MonoidalLeftAction.actionHomRight_comp,
        reassoc_of% BimoduleCategory.middle_naturality (k := k) c (e.inverse.map g) d]
    middle_naturality_right := fun c n _ _ h ↦ by
      change e.functor.map _ ≫ e.functor.map _ =
        e.functor.map _ ≫ e.functor.map (c ⊴ₗ e.inverse.map (e.functor.map _))
      simp [← Functor.map_comp, MonoidalLeftAction.actionHomRight_comp]
      refine congrArg e.functor.map ((MonoidalRightAction.action_exchange_assoc
        (e.unitInv.app (c ⊙ₗ e.inverse.obj n)) h _).trans ?_)
      simp [reassoc_of% BimoduleCategory.middle_naturality_right (k := k) c (e.inverse.obj n) h]
    pentagon_left := fun a b n d ↦ by
      let T : M → M := fun x ↦ e.inverse.obj (e.functor.obj x)
      let m := e.inverse.obj n
      change e.functor.map (e.unitInv.app ((a ⊗ b) ⊙ₗ m) ⊵ᵣ d ≫
            (BimoduleCategory.middle k (a ⊗ b) m d).hom ≫ (a ⊗ b) ⊴ₗ e.unit.app (m ⊙ᵣ d)) ≫
          e.functor.map ((αₗ a b (T (m ⊙ᵣ d))).hom ≫ a ⊴ₗ e.unit.app (b ⊙ₗ T (m ⊙ᵣ d))) =
        e.functor.map (e.inverse.map (e.functor.map
            ((αₗ a b m).hom ≫ a ⊴ₗ e.unit.app (b ⊙ₗ m))) ⊵ᵣ d) ≫
          e.functor.map (e.unitInv.app (a ⊙ₗ T (b ⊙ₗ m)) ⊵ᵣ d ≫
            (BimoduleCategory.middle k a (T (b ⊙ₗ m)) d).hom ≫
              a ⊴ₗ e.unit.app (T (b ⊙ₗ m) ⊙ᵣ d)) ≫
            e.functor.map (a ⊴ₗ e.inverse.map (e.functor.map (e.unitInv.app (b ⊙ₗ m) ⊵ᵣ d ≫
              (BimoduleCategory.middle k b m d).hom ≫ b ⊴ₗ e.unit.app (m ⊙ᵣ d))))
      simp [T, m, ← Functor.map_comp, MonoidalRightAction.comp_actionHomLeft,
        MonoidalLeftAction.actionHomRight_comp]
      rw [reassoc_of% BimoduleCategory.middle_naturality (k := k) a
        (e.unit.app (b ⊙ₗ e.inverse.obj n)) d]
      refine congrArg e.functor.map (congrArg (_ ≫ ·) ?_)
      rw [reassoc_of% BimoduleCategory.pentagon_left (k := k) a b (e.inverse.obj n) d]
      have hc : a ⊴ₗ e.unit.app (b ⊙ₗ e.inverse.obj n) ⊵ᵣ d ≫
          a ⊴ₗ e.unitInv.app (b ⊙ₗ e.inverse.obj n) ⊵ᵣ d = 𝟙 _ := by
        rw [← MonoidalLeftAction.actionHomRight_comp, ← MonoidalRightAction.comp_actionHomLeft]
        simp
      rw [reassoc_of% hc]
    pentagon_right := fun c n a b ↦ by
      let T : M → M := fun x ↦ e.inverse.obj (e.functor.obj x)
      let m := e.inverse.obj n
      change e.functor.map (e.unitInv.app (c ⊙ₗ m) ⊵ᵣ (a ⊗ b) ≫
            (BimoduleCategory.middle k c m (a ⊗ b)).hom ≫ c ⊴ₗ e.unit.app (m ⊙ᵣ (a ⊗ b))) ≫
          e.functor.map (c ⊴ₗ e.inverse.map (e.functor.map
            ((αᵣ m a b).hom ≫ e.unit.app (m ⊙ᵣ a) ⊵ᵣ b))) =
        e.functor.map ((αᵣ (T (c ⊙ₗ m)) a b).hom ≫ e.unit.app (T (c ⊙ₗ m) ⊙ᵣ a) ⊵ᵣ b) ≫
          e.functor.map (e.inverse.map (e.functor.map (e.unitInv.app (c ⊙ₗ m) ⊵ᵣ a ≫
            (BimoduleCategory.middle k c m a).hom ≫ c ⊴ₗ e.unit.app (m ⊙ᵣ a))) ⊵ᵣ b) ≫
            e.functor.map (e.unitInv.app (c ⊙ₗ T (m ⊙ᵣ a)) ⊵ᵣ b ≫
              (BimoduleCategory.middle k c (T (m ⊙ᵣ a)) b).hom ≫
                c ⊴ₗ e.unit.app (T (m ⊙ᵣ a) ⊙ᵣ b))
      simp [T, m, ← Functor.map_comp, MonoidalRightAction.comp_actionHomLeft,
        MonoidalLeftAction.actionHomRight_comp]
      rw [reassoc_of% BimoduleCategory.middle_naturality (k := k) c
        (e.unit.app (e.inverse.obj n ⊙ᵣ a)) b]
      refine congrArg e.functor.map (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
      simp [reassoc_of% BimoduleCategory.pentagon_right (k := k) c (e.inverse.obj n) a b]
    triangle_left := fun n d ↦ by
      let m := e.inverse.obj n
      change e.functor.map (e.unitInv.app (𝟙_ C ⊙ₗ m) ⊵ᵣ d ≫
            (BimoduleCategory.middle k (𝟙_ C) m d).hom ≫ 𝟙_ C ⊴ₗ e.unit.app (m ⊙ᵣ d)) ≫
          e.functor.map (λₗ (e.inverse.obj (e.functor.obj (m ⊙ᵣ d)))).hom ≫
            e.counit.app (e.functor.obj (m ⊙ᵣ d)) =
        e.functor.map (e.inverse.map (e.functor.map (λₗ m).hom ≫ e.counit.app n) ⊵ᵣ d)
      rw [Equivalence.counit_app_functor, ← Functor.map_comp, ← Functor.map_comp]
      simp [m, MonoidalRightAction.comp_actionHomLeft,
        reassoc_of% BimoduleCategory.triangle_left (k := k) (C := C) (e.inverse.obj n) d]
    triangle_right := fun c n ↦ by
      let m := e.inverse.obj n
      change e.functor.map (e.unitInv.app (c ⊙ₗ m) ⊵ᵣ 𝟙_ D ≫
            (BimoduleCategory.middle k c m (𝟙_ D)).hom ≫ c ⊴ₗ e.unit.app (m ⊙ᵣ 𝟙_ D)) ≫
          e.functor.map (c ⊴ₗ e.inverse.map (e.functor.map (ρᵣ m).hom ≫ e.counit.app n)) =
        e.functor.map (ρᵣ (e.inverse.obj (e.functor.obj (c ⊙ₗ m)))).hom ≫
          e.counit.app (e.functor.obj (c ⊙ₗ m))
      rw [Equivalence.counit_app_functor, ← Functor.map_comp, ← Functor.map_comp]
      simp [m, MonoidalLeftAction.actionHomRight_comp,
        BimoduleCategory.triangle_right (k := k) c (e.inverse.obj n)] }

/-- The functor of a linear equivalence as a bimodule functor to the category carried along. -/
def BimoduleFunctor.ofEquivalence :
    letI := leftActionOfEquivalence (C := C) e
    letI := rightActionOfEquivalence (C := D) e
    letI := BimoduleCategory.ofEquivalence (k := k) (C := C) (D := D) e
    BimoduleFunctor k C D M N :=
  letI := leftActionOfEquivalence (C := C) e
  letI := rightActionOfEquivalence (C := D) e
  letI := BimoduleCategory.ofEquivalence (k := k) (C := C) (D := D) e
  { toFunctor := e.functor
    rightExactLinear := ⟨inferInstance, inferInstance, inferInstance⟩
    leftLinear := leftLinearFunctorOfEquivalence e
    rightLinear := rightLinearFunctorOfEquivalence e
    μ_middle := fun c m d ↦ by
      let T : M → M := fun x ↦ e.inverse.obj (e.functor.obj x)
      change e.functor.map (e.inverse.map (e.functor.map (c ⊴ₗ e.unitInv.app m)) ⊵ᵣ d) ≫
          e.functor.map (e.unitInv.app (c ⊙ₗ m) ⊵ᵣ d) ≫
            e.functor.map (BimoduleCategory.middle k c m d).hom =
        e.functor.map (e.unitInv.app (c ⊙ₗ T m) ⊵ᵣ d ≫
            (BimoduleCategory.middle k c (T m) d).hom ≫ c ⊴ₗ e.unit.app (T m ⊙ᵣ d)) ≫
          e.functor.map (c ⊴ₗ e.inverse.map (e.functor.map (e.unitInv.app m ⊵ᵣ d))) ≫
            e.functor.map (c ⊴ₗ e.unitInv.app (m ⊙ᵣ d))
      simp [T, ← Functor.map_comp, MonoidalRightAction.comp_actionHomLeft,
        MonoidalLeftAction.actionHomRight_comp]
      exact congrArg e.functor.map (congrArg (_ ≫ ·)
        (BimoduleCategory.middle_naturality (k := k) c (e.unitInv.app m) d)) }

/-- The inverse of a linear equivalence as a bimodule functor from the category carried along. -/
def BimoduleFunctor.inverseOfEquivalence :
    letI := leftActionOfEquivalence (C := C) e
    letI := rightActionOfEquivalence (C := D) e
    letI := BimoduleCategory.ofEquivalence (k := k) (C := C) (D := D) e
    BimoduleFunctor k C D N M :=
  letI := leftActionOfEquivalence (C := C) e
  letI := rightActionOfEquivalence (C := D) e
  letI := BimoduleCategory.ofEquivalence (k := k) (C := C) (D := D) e
  { toFunctor := e.inverse
    rightExactLinear := ⟨inferInstance, inferInstance, inferInstance⟩
    leftLinear := leftLinearInverseOfEquivalence e
    rightLinear := rightLinearInverseOfEquivalence e
    μ_middle := fun c n d ↦ by
      let m := e.inverse.obj n
      change e.unit.app (c ⊙ₗ m) ⊵ᵣ d ≫
          e.unit.app (e.inverse.obj (e.functor.obj (c ⊙ₗ m)) ⊙ᵣ d) ≫
            e.inverse.map (e.functor.map (e.unitInv.app (c ⊙ₗ m) ⊵ᵣ d ≫
              (BimoduleCategory.middle k c m d).hom ≫ c ⊴ₗ e.unit.app (m ⊙ᵣ d))) =
        (BimoduleCategory.middle k c m d).hom ≫ c ⊴ₗ e.unit.app (m ⊙ᵣ d) ≫
          e.unit.app (c ⊙ₗ e.inverse.obj (e.functor.obj (m ⊙ᵣ d)))
      simp [m] }

end Equivalence

/-- An isomorphism of the underlying functors compatible with both comparisons is an isomorphism
of bimodule functors. -/
def BimoduleFunctor.isoOfNatIso [MonoidalLeftAction C N] [MonoidalRightAction D N]
    [BimoduleCategory k C D N] {F G : BimoduleFunctor k C D M N} (i : F.toFunctor ≅ G.toFunctor)
    (hl : ∀ (c : C) (m : M), μₗ F.toFunctor c m ≫ i.hom.app (c ⊙ₗ m) =
      c ⊴ₗ i.hom.app m ≫ μₗ G.toFunctor c m)
    (hr : ∀ (m : M) (d : D), μᵣ F.toFunctor m d ≫ i.hom.app (m ⊙ᵣ d) =
      i.hom.app m ⊵ᵣ d ≫ μᵣ G.toFunctor m d) : F ≅ G where
  hom := { toNatTrans := i.hom, left_comm := hl, right_comm := hr }
  inv :=
    { toNatTrans := i.inv
      left_comm := fun c m ↦ by
        rw [← cancel_mono (i.hom.app _), Category.assoc, Category.assoc, hl,
          ← MonoidalLeftAction.actionHomRight_comp_assoc]
        simp
      right_comm := fun m d ↦ by
        rw [← cancel_mono (i.hom.app _), Category.assoc, Category.assoc, hr,
          ← MonoidalRightAction.comp_actionHomLeft_assoc]
        simp }
  hom_inv_id := BimoduleFunctor.hom_ext i.hom_inv_id
  inv_hom_id := BimoduleFunctor.hom_ext i.inv_hom_id

section EquivalenceAbelian

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {M : Type u₃} [Category.{v₃} M] [Abelian M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory k C D M]
  {N : Type u₄} [Category.{v₄} N] [Abelian N] [Linear k N]
  (e : M ≌ N) [e.functor.Additive] [e.functor.Linear k]

/-- The functor of a linear equivalence followed by its inverse is the identity bimodule
functor. -/
def BimoduleFunctor.ofEquivalenceCompIso :
    letI := leftActionOfEquivalence (C := C) e
    letI := rightActionOfEquivalence (C := D) e
    letI := BimoduleCategory.ofEquivalence (k := k) (C := C) (D := D) e
    (BimoduleFunctor.ofEquivalence (k := k) (C := C) (D := D) e).comp
        (BimoduleFunctor.inverseOfEquivalence e) ≅ BimoduleFunctor.id k C D M :=
  letI := leftActionOfEquivalence (C := C) e
  letI := rightActionOfEquivalence (C := D) e
  letI := BimoduleCategory.ofEquivalence (k := k) (C := C) (D := D) e
  BimoduleFunctor.isoOfNatIso e.unitIso.symm
    (fun c m ↦ by
      change (e.unit.app (c ⊙ₗ e.inverse.obj (e.functor.obj m)) ≫
          e.inverse.map (e.functor.map (c ⊴ₗ e.unitInv.app m))) ≫ e.unitInv.app (c ⊙ₗ m) =
        c ⊴ₗ e.unitInv.app m ≫ 𝟙 _
      simp)
    (fun m d ↦ by
      change (e.unit.app (e.inverse.obj (e.functor.obj m) ⊙ᵣ d) ≫
          e.inverse.map (e.functor.map (e.unitInv.app m ⊵ᵣ d))) ≫ e.unitInv.app (m ⊙ᵣ d) =
        e.unitInv.app m ⊵ᵣ d ≫ 𝟙 _
      simp)

/-- The two functors of a linear equivalence, as bimodule functors, compose to the identities. -/
theorem BimoduleFunctor.nonempty_ofEquivalence_comp_iso :
    letI := leftActionOfEquivalence (C := C) e
    letI := rightActionOfEquivalence (C := D) e
    letI := BimoduleCategory.ofEquivalence (k := k) (C := C) (D := D) e
    Nonempty ((BimoduleFunctor.ofEquivalence (k := k) (C := C) (D := D) e).comp
        (BimoduleFunctor.inverseOfEquivalence e) ≅ BimoduleFunctor.id k C D M) ∧
      Nonempty ((BimoduleFunctor.inverseOfEquivalence e).comp
        (BimoduleFunctor.ofEquivalence (k := k) (C := C) (D := D) e) ≅
          BimoduleFunctor.id k C D N) := by
  let _ := leftActionOfEquivalence (C := C) e
  let _ := rightActionOfEquivalence (C := D) e
  let _ := BimoduleCategory.ofEquivalence (k := k) (C := C) (D := D) e
  refine ⟨⟨ofEquivalenceCompIso e⟩, ⟨isoOfNatIso e.counitIso (fun c n ↦ ?_) (fun n d ↦ ?_)⟩⟩
  · change (e.functor.map (c ⊴ₗ e.unitInv.app (e.inverse.obj n)) ≫
        e.functor.map (e.unit.app (c ⊙ₗ e.inverse.obj n))) ≫
        e.counit.app (e.functor.obj (c ⊙ₗ e.inverse.obj n)) =
      e.functor.map (c ⊴ₗ e.inverse.map (e.counit.app n)) ≫ 𝟙 _
    simp [Equivalence.counit_app_functor, Equivalence.unitInv_app_inverse, ← Functor.map_comp]
  · change (e.functor.map (e.unitInv.app (e.inverse.obj n) ⊵ᵣ d) ≫
        e.functor.map (e.unit.app (e.inverse.obj n ⊙ᵣ d))) ≫
        e.counit.app (e.functor.obj (e.inverse.obj n ⊙ᵣ d)) =
      e.functor.map (e.inverse.map (e.counit.app n) ⊵ᵣ d) ≫ 𝟙 _
    simp [Equivalence.counit_app_functor, Equivalence.unitInv_app_inverse, ← Functor.map_comp]

/-- A bimodule category carried along a linear equivalence is equivalent to the original one. -/
theorem BimoduleFunctor.isBimoduleEquivalence_ofEquivalence :
    letI := leftActionOfEquivalence (C := C) e
    letI := rightActionOfEquivalence (C := D) e
    letI := BimoduleCategory.ofEquivalence (k := k) (C := C) (D := D) e
    (BimoduleFunctor.ofEquivalence (k := k) (C := C) (D := D) e).IsBimoduleEquivalence :=
  ⟨_, (nonempty_ofEquivalence_comp_iso (k := k) (C := C) (D := D) e).1,
    (nonempty_ofEquivalence_comp_iso (k := k) (C := C) (D := D) e).2⟩

/-- The inverse of a linear equivalence is an equivalence of bimodule categories. -/
theorem BimoduleFunctor.isBimoduleEquivalence_inverseOfEquivalence :
    letI := leftActionOfEquivalence (C := C) e
    letI := rightActionOfEquivalence (C := D) e
    letI := BimoduleCategory.ofEquivalence (k := k) (C := C) (D := D) e
    (BimoduleFunctor.inverseOfEquivalence (k := k) (C := C) (D := D) e).IsBimoduleEquivalence :=
  ⟨_, (nonempty_ofEquivalence_comp_iso (k := k) (C := C) (D := D) e).2,
    (nonempty_ofEquivalence_comp_iso (k := k) (C := C) (D := D) e).1⟩

end EquivalenceAbelian

end Canon
