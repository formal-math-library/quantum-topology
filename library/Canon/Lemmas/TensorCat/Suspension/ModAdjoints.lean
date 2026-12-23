import Canon.CategoryTheory.Bicategory.Linear.PresemisimpleTwoCategory
import Canon.CategoryTheory.Monoidal.Module.SemisimpleCat
import Canon.Lemmas.Bicategory.FiniteSemisimpleCategories.Splitting
import Canon.Lemmas.TensorCat.Finite.Opposite
import Canon.Lemmas.TensorCat.ModuleAdjoint.AdjointChain
import Canon.Lemmas.TensorCat.ModuleAdjoint.RightAction
import Canon.Lemmas.TensorCat.SemisimpleExact

/-!
# Module functors between finite semisimple module categories have adjoints

For a rigid linear monoidal category the adjoints of the functor underlying a module functor
between finite semisimple module categories are module functors and the units and counits are
module transformations (Douglas–Schommer-Pries–Snyder, Lemma 2.2.13). The left adjoint is
obtained in the opposite category, which is finite abelian because a semisimple category has
enough injectives, so no assumption on the universe of the field is needed.

* `TensorCat.isRightAdjoint_of_isSemisimple`: linear functors out of a semisimple finite
  abelian category are right adjoints.
* `CategoryTheory.SemisimpleModuleCat.hasAdjoints`: the adjoints in the bicategory.
-/

universe v u w v₁ u₁

open CategoryTheory Limits

namespace TensorCat

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [IsLocallyFinite k C] [IsSemisimple C]

include k in
/-- Every object of a semisimple locally finite category is injective. -/
theorem injective_of_isSemisimple_of_isLocallyFinite (X : C) : Injective X := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  refine ⟨fun {A B} g f _ => ?_⟩
  have : Projective (cokernel f) := projective_of_isSemisimple_of_isLocallyFinite k _
  let S := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel f) }
  have s : S.Splitting := hS.splittingOfProjective
  exact ⟨s.r ≫ g, by rw [← Category.assoc]; exact (congrArg (· ≫ g) s.f_r).trans (Category.id_comp g)⟩

attribute [local instance] opLinear in
/-- An additive linear functor out of a finite semisimple abelian category into a finite abelian
category has a left adjoint. -/
theorem isRightAdjoint_of_isSemisimple {M N : Type u} [Category.{v} M] [Preadditive M]
    [Linear k M] [IsFiniteAbelian k M] [IsSemisimple M] [Category.{v} N] [Preadditive N]
    [Linear k N] [IsFiniteAbelian k N] (F : M ⥤ N) [F.Additive] [F.Linear k] :
    F.IsRightAdjoint := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := M)
  subst ha
  obtain ⟨b, hb⟩ := IsLocallyFinite.abelian (k := k) (C := N)
  subst hb
  obtain ⟨n, S, hS, hall⟩ := IsFiniteAbelian.finite_simples (k := k) (C := M)
  have hinj : EnoughInjectives M := ⟨fun X =>
    ⟨{ J := X, injective := injective_of_isSemisimple_of_isLocallyFinite (k := k) X, f := 𝟙 X }⟩⟩
  have : IsFiniteAbelian k Mᵒᵖ :=
    { abelian := ⟨inferInstance, rfl⟩
      finite_hom := fun X Y =>
        have := IsLocallyFinite.finite_hom (k := k) (Opposite.unop Y) (Opposite.unop X)
        Module.Finite.equiv (Equiv.linearEquiv k (opEquiv X Y)).symm
      hasFiniteLength := fun X =>
        (IsLocallyFinite.hasFiniteLength (k := k) (Opposite.unop X)).op
      enoughProjectives := inferInstance
      finite_simples := ⟨n, fun i => Opposite.op (S i), fun i => simple_op_of_simple (S i),
        fun X hX => by
          have := simple_unop_of_simple X
          obtain ⟨i, ⟨e⟩⟩ := hall (Opposite.unop X) this
          exact ⟨i, ⟨e.op.symm⟩⟩⟩ }
  have : PreservesFiniteLimits F := preservesFiniteLimits_of_isSemisimple k F
  have := op_linear k F
  have := preservesFiniteColimits_op F
  have h : F.op.IsLeftAdjoint :=
    IsFiniteAbelian.isLeftAdjoint_of_preservesFiniteColimits F.op fun X Y =>
      have := IsLocallyFinite.finite_hom (k := k) (Opposite.unop Y) (Opposite.unop X)
      Module.Finite.equiv (Equiv.linearEquiv k (opEquiv X Y)).symm
  exact ⟨_, ⟨(Adjunction.ofIsLeftAdjoint F.op).unop⟩⟩

end TensorCat

namespace CategoryTheory.SemisimpleModuleCat

open MonoidalCategory MonoidalRightAction Bicategory
open Functor.LaxRightLinear Functor.OplaxRightLinear Functor.RightLinear

variable {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
  {M N : SemisimpleModuleCat.{v, u} k A}

/-- An adjunction of the functors underlying two module functors, with unit and counit module
transformations, as an adjunction in the bicategory. -/
def adjunctionMk {F : M ⟶ N} {G : N ⟶ M} (adj : F.functor ⊣ G.functor)
    (hη : ∀ m (a : A), adj.unit.app m ⊵ᵣ a ≫ μᵣ G.functor (F.functor.obj m) a ≫
      G.functor.map (μᵣ F.functor m a) = adj.unit.app (m ⊙ᵣ a))
    (hε : ∀ n (a : A), μᵣ F.functor (G.functor.obj n) a ≫ F.functor.map (μᵣ G.functor n a) ≫
      adj.counit.app (n ⊙ᵣ a) = adj.counit.app n ⊵ᵣ a) : Bicategory.Adjunction F G where
  unit := (⟨adj.unit, fun m a => by
    simpa [Functor.RightLinear.comp_μᵣ] using hη m a⟩ : idHom M ⟶ compHom F G)
  counit := (⟨adj.counit, fun n a => by
    simpa [Functor.RightLinear.comp_μᵣ] using (hε n a).symm⟩ : compHom G F ⟶ idHom N)
  left_triangle := by
    rw [FinSemisimpleLinCat.leftZigzag_eq]
    refine Subtype.ext (NatTrans.ext (funext fun X => ?_))
    change F.functor.map (adj.unit.app X) ≫ 𝟙 _ ≫ adj.counit.app (F.functor.obj X) = 𝟙 _ ≫ 𝟙 _
    simp
  right_triangle := by
    rw [FinSemisimpleLinCat.rightZigzag_eq]
    refine Subtype.ext (NatTrans.ext (funext fun X => ?_))
    change adj.unit.app (G.functor.obj X) ≫ 𝟙 _ ≫ G.functor.map (adj.counit.app X) = 𝟙 _ ≫ 𝟙 _
    simp

variable [TensorCat.IsMultitensor k A]

/-- Every module functor between finite semisimple module categories has a left and a right
adjoint. -/
theorem hasAdjoints (F : M ⟶ N) : HasAdjoints F := by
  obtain ⟨rigid⟩ := TensorCat.IsMultitensor.rigid (k := k) (C := A)
  obtain ⟨hadd, hlin, hcolim⟩ := F.isRightExactLinear
  obtain ⟨G, ⟨adj⟩, hG⟩ :=
    TensorCat.IsFiniteAbelian.exists_rightAdjoint_of_isSemisimple (k := k) (F := F.functor) ⟨hadd, hlin, hcolim⟩
  have := TensorCat.isRightAdjoint_of_isSemisimple (k := k) F.functor
  let adj' := Adjunction.ofIsRightAdjoint F.functor
  let L := F.functor.leftAdjoint
  have hLadd : L.Additive := adj'.left_adjoint_additive
  have hLlin : L.Linear k := TensorCat.linear_leftAdjoint adj'
  let _ : G.RightLinear A := TensorCat.rightAdjointRightLinear adj
  let _ : L.RightLinear A := TensorCat.leftAdjointRightLinear adj'
  let G' : N ⟶ M := { functor := G, isRightExactLinear := ⟨hG.1, hG.2.1, hG.2.2⟩ }
  let L' : N ⟶ M :=
    { functor := L
      isRightExactLinear := ⟨hLadd, hLlin,
        TensorCat.preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k L⟩ }
  refine ⟨⟨G', ⟨adjunctionMk (G := G') adj (fun m a => ?_) (fun n a => ?_)⟩⟩,
    ⟨L', ⟨adjunctionMk (F := L') adj' (fun n a => ?_) (fun m a => ?_)⟩⟩⟩
  · change adj.unit.app m ⊵ᵣ a ≫ TensorCat.rightAdjointμᵣ adj (F.functor.obj m) a ≫ _ = _
    rw [← Category.assoc, ← TensorCat.unit_comp_map_δᵣ, Category.assoc, ← G.map_comp,
      δᵣ_comp_μᵣ, G.map_id]
    exact Category.comp_id _
  · change μᵣ F.functor (G.obj n) a ≫ F.functor.map (TensorCat.rightAdjointμᵣ adj n a) ≫ _ = _
    rw [TensorCat.map_rightAdjointμᵣ_comp_counit, μᵣ_comp_δᵣ_assoc]
  · change adj'.unit.app n ⊵ᵣ a ≫ μᵣ F.functor (L.obj n) a ≫ F.functor.map (μᵣ L n a) = _
    rw [← Category.assoc, ← TensorCat.unit_comp_map_leftAdjointδᵣ, Category.assoc,
      ← F.functor.map_comp, ← TensorCat.δᵣ_leftAdjointRightLinear, δᵣ_comp_μᵣ,
      F.functor.map_id]
    exact Category.comp_id _
  · change μᵣ L (F.functor.obj m) a ≫ L.map (μᵣ F.functor m a) ≫ _ = _
    rw [TensorCat.map_μᵣ_comp_counit, ← TensorCat.δᵣ_leftAdjointRightLinear,
      μᵣ_comp_δᵣ_assoc]

end CategoryTheory.SemisimpleModuleCat
