/-
The crossings of a local module past right modules in two presentations.
-/
import Canon.Lemmas.Links5.Proofs.LocalModules.RightModules
import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.CentralImage

/-!
# A local module crossing the right modules

Let `A` be a commutative algebra of a braided monoidal category `C`.  A local module `M` passes a
right module `X` by the morphism `M ⊗_A X ⟶ X ⊗_A M` induced by the braiding of `C`.  When `M` and
`X` are the images of idempotents of free modules, this is the crossing of
`Canon.LocalModules.centre` for the reverse braiding, cut down by the idempotents.
-/

universe v u

open CategoryTheory CategoryTheory.Idempotents MonoidalCategory MonObj Limits BraidedCategory

namespace Links5

open Canon Canon.CentralAlgebra TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A : C} [MonObj A] [IsCommMonObj A] [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- A pair of morphisms of `C` into two right modules, projected to their tensor product and
followed by a map on each factor. -/
theorem tensor_tensorπ_tensorHom {V W : C} {M N M' N' : RightMod A} (a : V ⟶ M.X) (b : W ⟶ N.X)
    (f : M ⟶ M') (g : N ⟶ N') :
    ((a ⊗ₘ b) ≫ RightMod.tensorπ M N) ≫ (f ⊗ₘ g).1 =
      ((a ≫ f.1) ⊗ₘ (b ≫ g.1)) ≫ RightMod.tensorπ M' N' := by
  have h : (f ⊗ₘ g).1 = (f ▷ N).1 ≫ (M' ◁ g).1 :=
    congrArg Subtype.val (MonoidalCategory.tensorHom_def f g)
  rw [h, Category.assoc, ← Category.assoc (RightMod.tensorπ M N), RightMod.tensorπ_whiskerRight,
    Category.assoc, RightMod.tensorπ_whiskerLeft, tensorHom_comp_whiskerRight_assoc,
    tensorHom_comp_whiskerLeft_assoc]

/-- A morphism induced by the braiding of `C`, on a pair of morphisms of `C` into two right
modules. -/
theorem tensor_tensorπ_crossing {V W : C} {M X : RightMod A} (a : V ⟶ M.X) (b : W ⟶ X.X)
    {c : M ⊗ X ⟶ X ⊗ M}
    (hc : RightMod.tensorπ M X ≫ c.1 = (β_ M.X X.X).hom ≫ RightMod.tensorπ X M) :
    ((a ⊗ₘ b) ≫ RightMod.tensorπ M X) ≫ c.1 =
      (β_ V W).hom ≫ (b ⊗ₘ a) ≫ RightMod.tensorπ X M := by
  rw [Category.assoc, hc, braiding_naturality_assoc]

/-- The generator of a tensor product of free modules followed by a map of modules through its
isomorphism with a free module. -/
theorem freeGen_comp_freeTensorIso {V W U : C} {K : RightMod A} (f : V ⊗ W ⟶ U ⊗ A)
    (k : RightMod.free A U ⟶ K) :
    RightMod.freeGen A V W ≫
        ((RightMod.freeTensorIso A V W).hom ≫ RightMod.freeMap f ≫ k).1 = f ≫ k.1 := by
  refine Eq.trans ?_ (congrArg (· ≫ k.1) (RightMod.unit_freeMap f))
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (RightMod.freeMap f).1 ≫ k.1) (RightMod.freeGen_freeTensorIso V W))

/-- A morphism induced by the braiding of `C` passes maps out of free modules: on the generators it
is the braiding. -/
theorem tensorHom_comp_crossing {V W : C} {M X : RightMod A} (p : RightMod.free A V ⟶ M)
    (r : RightMod.free A W ⟶ X) {c : M ⊗ X ⟶ X ⊗ M}
    (hc : RightMod.tensorπ M X ≫ c.1 = (β_ M.X X.X).hom ≫ RightMod.tensorπ X M) :
    (p ⊗ₘ r) ≫ c = (RightMod.freeTensorIso A V W).hom ≫
      RightMod.freeMap ((β_ V W).hom ≫ FreeMod.unit A (W ⊗ V)) ≫
        (RightMod.freeTensorIso A W V).inv ≫ (r ⊗ₘ p) := by
  refine RightMod.freeTensor_hom_ext ?_
  refine Eq.trans ?_ (freeGen_comp_freeTensorIso ((β_ V W).hom ≫ FreeMod.unit A (W ⊗ V))
    ((RightMod.freeTensorIso A W V).inv ≫ (r ⊗ₘ p))).symm
  have h1 : RightMod.freeGen A V W ≫ ((p ⊗ₘ r) ≫ c).1 =
      (β_ V W).hom ≫ ((FreeMod.unit A W ≫ r.1) ⊗ₘ (FreeMod.unit A V ≫ p.1)) ≫
        RightMod.tensorπ X M :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ c.1) (tensor_tensorπ_tensorHom (M := RightMod.free A V)
        (N := RightMod.free A W) (FreeMod.unit A V) (FreeMod.unit A W) p r)).trans
          (tensor_tensorπ_crossing _ _ hc))
  refine h1.trans ?_
  have h2 : FreeMod.unit A (W ⊗ V) ≫ ((RightMod.freeTensorIso A W V).inv ≫ (r ⊗ₘ p)).1 =
      ((FreeMod.unit A W ≫ r.1) ⊗ₘ (FreeMod.unit A V ≫ p.1)) ≫ RightMod.tensorπ X M :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (r ⊗ₘ p).1) (RightMod.unit_freeTensorIso_inv W V)).trans
        (tensor_tensorπ_tensorHom (M := RightMod.free A W)
          (N := RightMod.free A V) (FreeMod.unit A W) (FreeMod.unit A V) r p))
  exact (congrArg ((β_ V W).hom ≫ ·) h2).symm.trans (Category.assoc _ _ _).symm

/-- **The crossing of a local module past a right module.**  Let the right modules `M` and `X` be
the images of idempotents `P` and `U` of free modules, the first one local.  The morphism
`M ⊗_A X ⟶ X ⊗_A M` induced by the braiding of `C` is the crossing of `P` past `U` for the reverse
braiding of `C`. -/
theorem crossing_eq_centre_β (P : LocalModules (RevBraided.of A))
    (U : ModuleCompletion (centralOf (RevBraided.of A))) {M X : RightMod A}
    {i : M ⟶ (freeRight A).obj P.obj.X} {p : (freeRight A).obj P.obj.X ⟶ M}
    (hpi : p ≫ i = (freeRight A).map P.obj.p)
    {j : X ⟶ (freeRight A).obj U.X} {r : (freeRight A).obj U.X ⟶ X}
    (hrj : r ≫ j = (freeRight A).map U.p) {c : M ⊗ X ⟶ X ⊗ M}
    (hc : RightMod.tensorπ M X ≫ c.1 = (β_ M.X X.X).hom ≫ RightMod.tensorπ X M) :
    (p ⊗ₘ r) ≫ c ≫ (j ⊗ₘ i) =
      Functor.LaxMonoidal.μ (freeRight A) P.obj.X U.X ≫
        (freeRight A).map ((LocalModules.centre P).2.β U).hom.f ≫
          Functor.OplaxMonoidal.δ (freeRight A) U.X P.obj.X := by
  let V : C := P.obj.X.of
  let W : C := U.X.of
  let b : RightMod.free A (V ⊗ W) ⟶ RightMod.free A (W ⊗ V) :=
    RightMod.freeMap ((β_ V W).hom ≫ FreeMod.unit A (W ⊗ V))
  have h1 : ((LocalModules.centre P).2.β U).hom.f =
      (FreeModule.braid U.X P.obj.X).inv ≫ (U.p ⊗ₘ P.obj.p) :=
    LocalModules.braid_inv_nat P U.p
  have h2 : (freeRight A).map (FreeModule.braid U.X P.obj.X).inv = b :=
    congrArg (freeRight A).map (extendFree_map_inc (RevBraided.of A)
      (β_ (U.X.of : RevBraided C) P.obj.X.of).inv).symm
  have h3 : (freeRight A).map (U.p ⊗ₘ P.obj.p) ≫
      Functor.OplaxMonoidal.δ (freeRight A) U.X P.obj.X =
        Functor.OplaxMonoidal.δ (freeRight A) U.X P.obj.X ≫ (r ⊗ₘ p) ≫ (j ⊗ₘ i) := by
    rw [tensorHom_comp_tensorHom, hpi, hrj, Functor.OplaxMonoidal.δ_natural]
  have h4 : (freeRight A).map ((LocalModules.centre P).2.β U).hom.f ≫
      Functor.OplaxMonoidal.δ (freeRight A) U.X P.obj.X =
        b ≫ Functor.OplaxMonoidal.δ (freeRight A) U.X P.obj.X ≫ (r ⊗ₘ p) ≫ (j ⊗ₘ i) :=
    (congrArg (· ≫ _) ((congrArg (freeRight A).map h1).trans ((freeRight A).map_comp _ _))).trans
      ((Category.assoc _ _ _).trans (congrArg₂ (· ≫ ·) h2 h3))
  refine Eq.trans ?_ (congrArg (Functor.LaxMonoidal.μ (freeRight A) P.obj.X U.X ≫ ·) h4).symm
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (j ⊗ₘ i)) (tensorHom_comp_crossing (V := V) (W := W) p r hc)).trans ?_)
  simp only [Category.assoc]
  rfl

omit [IsCommMonObj A] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- An endomorphism of a free module that factors through a local module absorbs the double
braiding with the algebra. -/
theorem absorbsMonodromy_of_isLocal {M : RightMod A} (hM : RightMod.isLocal A M)
    {X : FreeModule (centralOf (RevBraided.of A))} {f : X ⟶ X} {i : M ⟶ (freeRight A).obj X}
    {p : (freeRight A).obj X ⟶ M} (hpi : p ≫ i = (freeRight A).map f) :
    FreeModule.AbsorbsMonodromy f := by
  let V : C := X.of
  have h1 : p.1 = (FreeMod.unit A V ≫ p.1) ▷ A ≫ M.act :=
    RightMod.eq_unit_comp_act (M := M) (X := V) p.1 p.2
  have h2 : (β_ A M.X).inv ≫ (β_ M.X A).inv ≫ M.act = M.act := by
    rw [Iso.inv_comp_eq, Iso.inv_comp_eq]
    exact hM.symm
  have h3 : (β_ A V).inv ≫ (β_ V A).inv ≫ p.1 = p.1 := by
    have key : ∀ a : V ⟶ M.X, (β_ A V).inv ≫ (β_ V A).inv ≫ a ▷ A ≫ M.act = a ▷ A ≫ M.act :=
      fun a => by
        rw [← braiding_inv_naturality_right_assoc, ← braiding_inv_naturality_left_assoc, h2]
    exact (congrArg (fun t => (β_ A V).inv ≫ (β_ V A).inv ≫ t) h1).trans ((key _).trans h1.symm)
  have h4 : f.map = p.1 ≫ i.1 := congrArg Subtype.val hpi.symm
  change ((β_ A V).inv ≫ (β_ V A).inv) ≫ f.map = f.map
  refine (congrArg (((β_ A V).inv ≫ (β_ V A).inv) ≫ ·) h4).trans (Eq.trans ?_ h4.symm)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (congrArg (· ≫ i.1) h3))
  exact (congrArg ((β_ A V).inv ≫ ·) (Category.assoc _ _ _).symm).trans
    (Category.assoc _ _ _).symm

omit [IsCommMonObj A] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- Over a separable algebra every right module is the image of an idempotent of a free module. -/
theorem exists_idempotent_freeRight (hA : IsSeparableAlgebra A) (M : RightMod A) :
    ∃ (U : ModuleCompletion (centralOf (RevBraided.of A))) (i : M ⟶ (freeRight A).obj U.X)
      (p : (freeRight A).obj U.X ⟶ M), i ≫ p = 𝟙 M ∧ p ≫ i = (freeRight A).map U.p := by
  obtain ⟨i, p, h⟩ := RightMod.exists_retract_free hA M
  let X : FreeModule (centralOf (RevBraided.of A)) := ⟨M.X⟩
  let e : X ⟶ X := (freeRight A).preimage (p ≫ i)
  have he : (freeRight A).map e = p ≫ i := (freeRight A).map_preimage _
  refine ⟨⟨X, e, (freeRight A).map_injective ?_⟩, i, p, h, he.symm⟩
  rw [Functor.map_comp, he]
  exact (Category.assoc _ _ _).trans (congrArg (p ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ i) h).trans (Category.id_comp i))))

omit [IsCommMonObj A] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- Over a separable algebra every local module is the image of an idempotent of a free module that
absorbs the double braiding with the algebra. -/
theorem exists_localIdempotent_freeRight (hA : IsSeparableAlgebra A) {M : RightMod A}
    (hM : RightMod.isLocal A M) :
    ∃ (P : LocalModules (RevBraided.of A)) (i : M ⟶ (freeRight A).obj P.obj.X)
      (p : (freeRight A).obj P.obj.X ⟶ M), i ≫ p = 𝟙 M ∧ p ≫ i = (freeRight A).map P.obj.p := by
  obtain ⟨U, i, p, hip, hpi⟩ := exists_idempotent_freeRight hA M
  exact ⟨⟨U, absorbsMonodromy_of_isLocal hM hpi⟩, i, p, hip, hpi⟩

end Links5
