import Canon.Other.Proofs.Category.Semisimple
import Canon.Other.Proofs.Lemmas.Category.Action.OppositeRegular
import Canon.Other.Proofs.Lemmas.Category.FiniteCategory.RightExactAdjoint
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Adjunction.Opposites
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# The opposite of a finite category is finite

The dual space of the morphisms out of a projective separator of a finite category is represented
by an injective object into which every object embeds, after passing to finite sums of copies.
Hence a finite category has enough injectives and its opposite is finite. So left exact linear
functors out of finite categories have left adjoints.

See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Section 1.8.
-/

open CategoryTheory Limits Opposite

namespace Canon

universe w v₂ u u₂

variable {k : Type w} [Field k] {C : Type u} [Category.{w} C] [Abelian C] [Linear k C]

/-- The morphisms out of a projective object form a right exact functor to modules. -/
theorem preservesFiniteColimits_linearCoyoneda (Q : C) [Projective Q] :
    PreservesFiniteColimits ((linearCoyoneda k C).obj (op Q)) :=
  (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi _).2 fun S hS => by
    have := hS.epi_g
    refine ⟨(ShortComplex.moduleCat_exact_iff _).2 fun x hx => ?_,
      (ModuleCat.epi_iff_surjective _).2 fun y =>
        ⟨Projective.factorThru y S.g, Projective.factorThru_comp _ _⟩⟩
    exact ⟨hS.exact.liftFromProjective x hx, hS.exact.liftFromProjective_comp x hx⟩

variable [IsFiniteCategory k C]

variable (k C) in
include k in
/-- A finite category has an injective object that detects zero morphisms. -/
theorem exists_injective_coseparator :
    ∃ I : C, Injective I ∧ ∀ {X Y : C} (g : X ⟶ Y), (∀ h : Y ⟶ I, g ≫ h = 0) → g = 0 := by
  obtain ⟨Q, hP, hQ⟩ := exists_projective_separator k C
  let F := (linearCoyoneda k C).obj (op Q)
  have : F.Linear k :=
    ⟨fun f a => ModuleCat.hom_ext (LinearMap.ext fun g => Linear.comp_smul _ _ _ g a f)⟩
  have : PreservesFiniteColimits F := preservesFiniteColimits_linearCoyoneda Q
  have : ∀ X : C, Module.Finite k (F.obj X ⟶ ModuleCat.of k k) := fun X =>
    have : Module.Finite k (F.obj X) := inferInstanceAs (Module.Finite k (Q ⟶ X))
    Module.Finite.equiv (ModuleCat.homLinearEquiv (S := k)).symm
  obtain ⟨I, ε, hI⟩ := exists_universal_of_rightExact (k := k) F (ModuleCat.of k k)
  refine ⟨I, ⟨fun {X Y} g f hf => ?_⟩, fun {X Y} g hg => hQ g fun l => ?_⟩
  · obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective (F.map f).hom
      (LinearMap.ker_eq_bot.2 fun a b h => (cancel_mono f).1 h)
    obtain ⟨g', hg', -⟩ := hI Y (ModuleCat.ofHom r ≫ F.map g ≫ ε)
    refine ⟨g', (hI X (F.map g ≫ ε)).unique ?_ rfl⟩
    rw [F.map_comp, Category.assoc, hg']
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ F.map g ≫ ε)
      (show F.map f ≫ ModuleCat.ofHom r = 𝟙 _ from ModuleCat.hom_ext hr)).trans
      (Category.id_comp _)
  · refine (Module.forall_dual_apply_eq_zero_iff k (l ≫ g : Q ⟶ Y)).1 fun φ => ?_
    obtain ⟨h, hh, -⟩ := hI Y (ModuleCat.ofHom (X := (Q ⟶ Y)) (Y := k) φ)
    have e := congrArg (fun m : F.obj Y ⟶ ModuleCat.of k k => m.hom (l ≫ g)) hh
    refine e.symm.trans ?_
    change ε.hom ((l ≫ g) ≫ h) = 0
    rw [Category.assoc, hg, comp_zero]
    exact map_zero ε.hom

variable (k C) in
include k in
/-- A finite category has enough injective objects. -/
theorem enoughInjectives_of_isFiniteCategory : EnoughInjectives C := by
  obtain ⟨I, hI, hsep⟩ := exists_injective_coseparator k C
  have := Abelian.hasFiniteBiproducts (C := C)
  refine ⟨fun X => ⟨⟨⨁ fun _ : Fin (Module.finrank k (X ⟶ I)) => I, ?_,
    biproduct.lift fun i => Module.finBasis k (X ⟶ I) i, ?_⟩⟩⟩
  · infer_instance
  · refine Preadditive.mono_of_cancel_zero _ fun {W} m hm => hsep m fun h => ?_
    refine LinearMap.congr_fun ((Module.finBasis k (X ⟶ I)).ext
      (f₁ := Linear.leftComp k I m) (f₂ := 0) fun i => ?_) h
    simpa using congrArg (· ≫ biproduct.π _ i) hm

variable (k C) in
/-- The opposite of a finite category is finite. -/
theorem isFiniteCategory_opposite :
    letI := ModuleActions.linearOpposite k C
    IsFiniteCategory k Cᵒᵖ := by
  let := ModuleActions.linearOpposite k C
  have := ModuleActions.isLocallyFinite_opposite (k := k) (C := C)
  have := enoughInjectives_of_isFiniteCategory k C
  have := IsFiniteCategory.finite_simpleClass (k := k) (C := C)
  refine { enoughProjectives := inferInstance, finite_simpleClass := ?_ }
  have hop : ∀ X : C, Simple X → Simple (op X) := fun X hX => by
    have : IsSimpleOrder (Subobject (op X))ᵒᵈ :=
      (Abelian.subobjectIsoSubobjectOp X).isSimpleOrder_iff.1 inferInstance
    have : IsSimpleOrder (Subobject (op X)) :=
      isSimpleOrder_iff_isSimpleOrder_orderDual.2 inferInstance
    exact simple_of_isSimpleOrder_subobject _
  have hun : ∀ X : Cᵒᵖ, Simple X → Simple X.unop := fun X hX => by
    have : IsSimpleOrder (Subobject (op X.unop)) := inferInstanceAs (IsSimpleOrder (Subobject X))
    have : IsSimpleOrder (Subobject X.unop) :=
      (Abelian.subobjectIsoSubobjectOp X.unop).isSimpleOrder_iff.2 inferInstance
    exact simple_of_isSimpleOrder_subobject _
  refine Finite.of_surjective (α := SimpleClass C)
    (fun s => have := hop s.rep inferInstance; SimpleClass.mk (op s.rep)) fun t => ?_
  obtain ⟨X, hX, rfl⟩ := t.mk_surjective
  have := hun X hX
  obtain ⟨e⟩ := SimpleClass.rep_mk X.unop
  have := hop (SimpleClass.mk X.unop).rep inferInstance
  exact ⟨SimpleClass.mk X.unop, SimpleClass.mk_eq_mk_iff.2 ⟨e.op.symm⟩⟩

variable (k) in
/-- A left exact linear functor from a finite category to a category with finite-dimensional
spaces of morphisms has a left adjoint. -/
theorem isRightAdjoint_of_leftExact {E : Type u₂} [Category.{v₂} E] [Preadditive E] [Linear k E]
    [∀ X Y : E, Module.Finite k (X ⟶ Y)] (F : C ⥤ E) [F.Additive] [F.Linear k]
    [PreservesFiniteLimits F] : F.IsRightAdjoint := by
  let := ModuleActions.linearOpposite k C
  let := ModuleActions.linearOpposite k E
  have := isFiniteCategory_opposite k C
  have : ∀ X Y : Eᵒᵖ, Module.Finite k (X ⟶ Y) := fun X Y => Module.Finite.equiv
    ({ toFun := fun f => f.op
       invFun := fun f => f.unop
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : (Y.unop ⟶ X.unop) ≃ₗ[k] (X ⟶ Y))
  have : F.op.Linear k := ⟨fun f a => Quiver.Hom.unop_inj (F.map_smul a f.unop)⟩
  have := preservesFiniteColimits_op F
  have : F.op.IsLeftAdjoint := isLeftAdjoint_of_rightExact k F.op
  let a : F.op ⊣ F.op.rightAdjoint := Adjunction.ofIsLeftAdjoint F.op
  exact (Adjunction.unop a).isRightAdjoint

end Canon
