import Canon.Other.Proofs.Category.AbelianCategory
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Small
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Yoneda
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.Faithful
import Canon.Other.Proofs.Lemmas.Category.Semisimple.Adjoint
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BalancedProduct.Existence

/-!
# Compact module functors

Over a cocomplete multifusion category let the module functors from `M` to `L` form a finite
semisimple category. A compact one sends compact objects to compact objects, as evaluation at a
compact object is right adjoint to a functor preserving compact objects, and conversely one with a
compact value at a split generator is compact.

See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Section 7.10.
-/

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction

namespace Canon.CocontinuousModuleFunctor

universe w v u

attribute [local instance] Cardinal.fact_isRegular_aleph0

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsIndMultifusionCategory k C]
  {M : Type u} [Category.{v} M] [Abelian M] [Linear k M] [IsIndFiniteSemisimple k M]
  [MonoidalLeftAction C M]
  (hMr : ∀ m : M, IsCocontinuousLinear k (MonoidalLeftAction.actionRight C m))
  (hMl : ∀ c : C, IsCocontinuousLinear k (MonoidalLeftAction.actionLeft M c))
  {L : Type u} [Category.{v} L] [Abelian L] [Linear k L] [IsIndFiniteSemisimple k L]
  [MonoidalLeftAction C L]
  (hLr : ∀ x : L, IsCocontinuousLinear k (MonoidalLeftAction.actionRight C x : C ⥤ L))
  (hLl : ∀ c : C, IsCocontinuousLinear k (MonoidalLeftAction.actionLeft L c))
  [IsBilinearAction k C L] [LocallySmall.{v} (CocontinuousModuleFunctor k C M L)]

omit [IsIndFiniteSemisimple k M] [IsIndMultifusionCategory k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] in
include hLl in
/-- Evaluation at an object is cocontinuous and linear. -/
theorem isCocontinuousLinear_evaluation (m : M) :
    IsCocontinuousLinear k ((ShrinkHoms.equivalence (CocontinuousModuleFunctor k C M L)).inverse ⋙
      forget k C M L ⋙ (evaluation M L).obj m) := by
  have := IsIndFiniteSemisimple.hasColimits k (M := L)
  have := fun c ↦ (hLl c).preservesColimits
  refine ⟨⟨fun {X Y f f'} ↦ ?_⟩, ⟨fun {X Y} f r ↦ ?_⟩, ⟨fun {J} _ ↦ ?_⟩⟩
  · exact congrArg (fun t ↦ app t m) ((ShrinkHoms.inverse _).map_add (f := f) (g := f'))
  · exact congrArg (fun t ↦ app t m) (inverse_map_smul r f)
  · have := preservesColimitsOfShape_evaluation (k := k) (C := C) (M := M) (L := L) (J := J) m
    infer_instance

variable (hP : ∃ h : IsAbelianCategory (ShrinkHoms (CocontinuousModuleFunctor k C M L)),
  letI := h.abelian
  IsIndFiniteSemisimple k (ShrinkHoms (CocontinuousModuleFunctor k C M L)))

include hMr hMl hLr hLl hP in
/-- A compact module functor sends compact objects to compact objects. -/
theorem isFinitelyPresentable_obj (X : ShrinkHoms (CocontinuousModuleFunctor k C M L))
    [hX : IsFinitelyPresentable.{v} X] (m : M) [IsFinitelyPresentable.{v} m] :
    IsFinitelyPresentable.{v} ((ShrinkHoms.fromShrinkHoms X).obj.functor.obj m) := by
  obtain ⟨iP, hP⟩ := hP
  let _ := iP.abelian
  obtain ⟨U, adj, -, hU, _⟩ := exists_internalHom hMr hMl m
  let E := ShrinkHoms.equivalence (CocontinuousModuleFunctor k C M L)
  let F := freeFunctor adj hU hLr ⋙ E.functor
  let R := E.inverse ⋙ forget k C M L ⋙ (evaluation M L).obj m
  let A : F ⊣ R := (freeAdjunction adj hU hLr).comp E.toAdjunction
  obtain ⟨_, _, _⟩ := isCocontinuousLinear_evaluation (M := M) hLl m
  have : R.IsCardinalAccessible Cardinal.aleph0.{v} := ⟨fun J _ _ ↦ inferInstance⟩
  have hF : IsCompactPreserving F := fun x hx ↦
    have : IsCardinalPresentable x Cardinal.aleph0.{v} := hx
    A.isCardinalPresentable_leftAdjoint_obj _ x
  have := A.left_adjoint_additive
  have := linear_of_leftAdjoint (k := k) A
  exact IsIndFiniteSemisimple.isCompactPreserving_rightAdjoint k F hF A X hX

variable {g : M} {U : M ⥤ C} (adj : MonoidalLeftAction.actionRight C g ⊣ U)
  (hsplit : ∀ m, ∃ s : m ⟶ U.obj m ⊙ₗ g, s ≫ InternalEnd.ev adj m = 𝟙 m)

omit [IsIndFiniteSemisimple k M] [IsIndMultifusionCategory k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] in
include hLl hP hsplit in
/-- A module functor with a compact value at a split generator is compact. -/
theorem isFinitelyPresentable_of_obj (X : ShrinkHoms (CocontinuousModuleFunctor k C M L))
    (hX : IsFinitelyPresentable.{v} ((ShrinkHoms.fromShrinkHoms X).obj.functor.obj g)) :
    IsFinitelyPresentable.{v} X := by
  obtain ⟨iP, hP⟩ := hP
  let _ := iP.abelian
  obtain ⟨_, _, _⟩ := isCocontinuousLinear_evaluation (M := M) hLl g
  have := IsIndFiniteSemisimple.hasCoproducts (k := k) (M := L)
  have := IsIndFiniteSemisimple.hasColimits k (M := L)
  have : ((ShrinkHoms.equivalence (CocontinuousModuleFunctor k C M L)).inverse ⋙
      forget k C M L ⋙ (evaluation M L).obj g).Faithful :=
    ⟨fun h ↦ (ShrinkHoms.inverse _).map_injective (hom_ext_of_split adj hsplit h)⟩
  exact IsIndFiniteSemisimple.isFinitelyPresentable_of_faithful (k := k)
    ((ShrinkHoms.equivalence (CocontinuousModuleFunctor k C M L)).inverse ⋙
      forget k C M L ⋙ (evaluation M L).obj g) hX

end Canon.CocontinuousModuleFunctor
