import Canon.Other.Proofs.Lemmas.Category.LoopedAction.MarkedPointLoop
import Mathlib.CategoryTheory.Monad.Coequalizer

/-!
# Transformations of functors out of the category at a marked point

Every object at a marked point is the coequalizer of its free presentation by objects inserted. So
transformations of functors preserving coequalizers are fixed on these, and a family at all the
`G P ⊙ m` which is natural and commutes with the balancing extends.

## Main results

* `Canon.loopModule_natTrans_ext`: transformations are fixed on inserted objects.
* `Canon.exists_natTrans_loopTensor`: balanced families extend.
-/

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction MonObj

noncomputable section

namespace Canon

universe v u u' vE uE uT

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  {M : Type u'} [Category.{v} M] [MonoidalLeftAction A M] [BraidedModuleCategory A M]
  {E : Type uE} [Category.{vE} E]

attribute [local instance] endofunctorMonoidalCategory

open RightActionEnd

variable {act : A ⥤ E ⥤ E} [act.Monoidal] {O : E} {G : E ⥤ A} (adj : act.flip.obj O ⊣ G)
  (c : CoendCowedge A) (μB : c.pt ⟶ (algebra adj).X) (hA : RightDualFamily.{v} A)
  [HasColimitsOfSize.{v, v} M] [∀ X : A, PreservesColimitsOfSize.{v, v} (actionLeft M X)]

/-- The free module on the underlying object maps onto a module. -/
def freePresentation (X : (actionMonad (algebra adj) M).Algebra) :
    ((pureModuleFunctor adj M).obj O).obj X.A ⟶ X where
  f := endAct adj X
  h := X.assoc.symm

/-- The free module on the free module, by acting. -/
def freeTop (X : (actionMonad (algebra adj) M).Algebra) :
    ((pureModuleFunctor adj M).obj O).obj (G.obj O ⊙ₗ X.A) ⟶
      ((pureModuleFunctor adj M).obj O).obj X.A :=
  ((pureModuleFunctor adj M).obj O).map (endAct adj X)

variable [∀ P a, IsIso (tau adj P a)]

/-- The free module on the free module, by the balancing and evaluation. -/
def freeBottom (m : M) :
    ((pureModuleFunctor adj M).obj O).obj (G.obj O ⊙ₗ m) ⟶
      ((pureModuleFunctor adj M).obj O).obj m :=
  (pureShift adj O (G.obj O) m).hom ≫ ((pureModuleFunctor adj M).map (ev adj O)).app m

omit [BraidedCategory A] [BraidedModuleCategory A M] [HasColimitsOfSize.{v, v} M]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (actionLeft M X)] in
theorem freeBottom_f (m : M) :
    (freeBottom adj m).f = (αₗ (G.obj O) (G.obj O) m).inv ≫ actOn adj O ⊵ₗ m := by
  change ((αₗ (G.obj O) (G.obj O) m).inv ≫ tau adj O (G.obj O) ⊵ₗ m) ≫ G.map (ev adj O) ⊵ₗ m = _
  rw [Category.assoc, ← comp_actionHomLeft]
  rfl

omit [BraidedCategory A] [BraidedModuleCategory A M] [HasColimitsOfSize.{v, v} M]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (actionLeft M X)] in
theorem freePresentation_condition (X : (actionMonad (algebra adj) M).Algebra) :
    freeTop adj X ≫ freePresentation adj X = freeBottom adj X.A ≫ freePresentation adj X := by
  refine Monad.Algebra.Hom.ext ?_
  change G.obj O ⊴ₗ endAct adj X ≫ endAct adj X = (freeBottom adj X.A).f ≫ endAct adj X
  rw [freeBottom_f]
  exact X.assoc.symm

omit [BraidedCategory A] [BraidedModuleCategory A M] [HasColimitsOfSize.{v, v} M]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (actionLeft M X)] in
/-- A module is the coequalizer of its free presentation. -/
theorem nonempty_isColimit_freePresentation (X : (actionMonad (algebra adj) M).Algebra) :
    Nonempty (IsColimit (Cofork.ofπ (freePresentation adj X)
      (freePresentation_condition adj X))) := by
  have hb : (freeBottom adj X.A) =
      Monad.FreeCoequalizer.bottomMap X := Monad.Algebra.Hom.ext (freeBottom_f adj X.A)
  have hc : ∀ s : Cofork (freeTop adj X) (freeBottom adj X.A),
      Monad.FreeCoequalizer.topMap X ≫ s.π = Monad.FreeCoequalizer.bottomMap X ≫ s.π := fun s ↦
    s.condition.trans (congrArg (· ≫ s.π) hb)
  exact ⟨Cofork.IsColimit.mk _
    (fun s ↦ Cofork.IsColimit.desc (Monad.beckAlgebraCoequalizer X) s.π (hc s))
    (fun s ↦ Cofork.IsColimit.π_desc' (Monad.beckAlgebraCoequalizer X) s.π (hc s))
    fun s _ hd ↦ Cofork.IsColimit.hom_ext (Monad.beckAlgebraCoequalizer X)
      (hd.trans (Cofork.IsColimit.π_desc' (Monad.beckAlgebraCoequalizer X) s.π (hc s)).symm)⟩

/-- An inserted object maps onto an object at a marked point. -/
def loopPresentation (X : LoopModule M c μB) :
    ((loopTensor adj M c μB hA).obj O).obj X.obj.A ⟶ X :=
  (loopReflect M c μB hA).map (freePresentation adj X.obj) ≫
    (loopReflectAdjunction M c μB hA).counit.app X

omit [∀ P a, IsIso (tau adj P a)] in
@[reassoc]
theorem loopPresentation_natural {X Y : LoopModule M c μB} (f : X ⟶ Y) :
    ((loopTensor adj M c μB hA).obj O).map f.hom.f ≫ loopPresentation adj c μB hA Y =
      loopPresentation adj c μB hA X ≫ f := by
  have h : ((pureModuleFunctor adj M).obj O).map f.hom.f ≫ freePresentation adj Y.obj =
      freePresentation adj X.obj ≫ (loopModules M c μB).ι.map f :=
    Monad.Algebra.Hom.ext f.hom.h
  have hc := (loopReflectAdjunction M c μB hA).counit_naturality f
  let R := loopReflect M c μB hA
  change R.map (((pureModuleFunctor adj M).obj O).map f.hom.f) ≫
      R.map (freePresentation adj Y.obj) ≫ _ = (R.map (freePresentation adj X.obj) ≫ _) ≫ f
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((R.map_comp _ _).symm.trans
    ((congrArg (fun t ↦ R.map t) h).trans (R.map_comp _ _)))).trans ((Category.assoc _ _ _).trans
      ((congrArg (R.map (freePresentation adj X.obj) ≫ ·) hc).trans (Category.assoc _ _ _).symm)))

theorem loopPresentation_condition (X : LoopModule M c μB) :
    ((loopTensor adj M c μB hA).obj O).map (endAct adj X.obj) ≫ loopPresentation adj c μB hA X =
      ((loopShift adj c μB hA O (G.obj O) X.obj.A).hom ≫
        ((loopTensor adj M c μB hA).map (ev adj O)).app X.obj.A) ≫
          loopPresentation adj c μB hA X := by
  change (loopReflect M c μB hA).map (freeTop adj X.obj) ≫ _ =
    ((loopReflect M c μB hA).map (pureShift adj O (G.obj O) X.obj.A).hom ≫
      (loopReflect M c μB hA).map (((pureModuleFunctor adj M).map (ev adj O)).app X.obj.A)) ≫ _
  refine Eq.trans ?_ (congrArg (· ≫ _) ((loopReflect M c μB hA).map_comp _ _))
  exact ((reassoc_of% (((loopReflect M c μB hA).map_comp _ _).symm.trans
    ((congrArg (fun t ↦ (loopReflect M c μB hA).map t) (freePresentation_condition adj X.obj)).trans
      ((loopReflect M c μB hA).map_comp _ _)))) _)

/-- An object at a marked point is the coequalizer of inserted objects. -/
theorem nonempty_isColimit_loopPresentation (X : LoopModule M c μB) :
    Nonempty (IsColimit (Cofork.ofπ (loopPresentation adj c μB hA X)
      (loopPresentation_condition adj c μB hA X))) := by
  have hR := (loopReflectAdjunction M c μB hA).leftAdjoint_preservesColimits.{0, 0}
  obtain ⟨h⟩ := nonempty_isColimit_freePresentation adj X.obj
  have h' := isColimitCoforkMapOfIsColimit (loopReflect M c μB hA) _ h
  have : IsIso ((loopReflectAdjunction M c μB hA).counit.app X) := inferInstance
  refine ⟨Cofork.IsColimit.mk _
    (fun s ↦ inv ((loopReflectAdjunction M c μB hA).counit.app X) ≫
      Cofork.IsColimit.desc h' s.π ?_) (fun s ↦ ?_) (fun s d hd ↦ ?_)⟩
  · refine s.condition.trans (congrArg (· ≫ s.π) ?_)
    exact ((loopReflect M c μB hA).map_comp _ _).symm
  · change ((loopReflect M c μB hA).map (freePresentation adj X.obj) ≫ _) ≫ _ ≫ _ = _
    rw [Category.assoc, IsIso.hom_inv_id_assoc]
    exact Cofork.IsColimit.π_desc' h' _ _
  · rw [IsIso.eq_inv_comp]
    refine Cofork.IsColimit.hom_ext h' ?_
    refine Eq.trans ?_ (Cofork.IsColimit.π_desc' h' _ _).symm
    exact (Category.assoc _ _ _).symm.trans hd

omit [∀ P a, IsIso (tau adj P a)] in
/-- Inserting has the presentation as a retraction. -/
@[reassoc]
theorem loopPresentation_insert (m : M) :
    ((loopTensor adj M c μB hA).obj O).map (pureGenerator adj m ≫
        (loopModuleπ c μB hA.obj (pureModule adj M O m)).f) ≫
      loopPresentation adj c μB hA (((loopTensor adj M c μB hA).obj O).obj m) = 𝟙 _ := by
  let Y : LoopModule M c μB := ((loopTensor adj M c μB hA).obj O).obj m
  let π : ((pureModuleFunctor adj M).obj O).obj m ⟶ Y.obj :=
    loopModuleπ c μB hA.obj (pureModule adj M O m)
  change (loopReflect M c μB hA).map
      (((pureModuleFunctor adj M).obj O).map (pureGenerator adj m ≫ π.f)) ≫
    (loopReflect M c μB hA).map (freePresentation adj Y.obj) ≫ _ = 𝟙 _
  have h : ((pureModuleFunctor adj M).obj O).map (pureGenerator adj m ≫ π.f) ≫
      freePresentation adj Y.obj = π := Monad.Algebra.Hom.ext (pureModule_hom_f adj π).symm
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (((loopReflect M c μB hA).map_comp _ _).symm.trans
      (congrArg (fun t ↦ (loopReflect M c μB hA).map t) h))).trans ?_)
  have hπ : π = (loopReflectAdjunction M c μB hA).unit.app (pureModule adj M O m) :=
    (loopReflectAdjunction_unit hA _).symm
  rw [hπ]
  exact (loopReflectAdjunction M c μB hA).left_triangle_components _

variable {T : Type uT} [Category.{v} T] {Φ Φ' : LoopModule M c μB ⥤ T}

omit [HasColimitsOfSize.{v, v} M] [∀ X : A, PreservesColimitsOfSize.{v, v} (actionLeft M X)]
  [∀ P a, IsIso (tau adj P a)] in
private theorem eq_of_retraction {X Z : LoopModule M c μB} {u : X ⟶ Z} {p : Z ⟶ X}
    (hu : u ≫ p = 𝟙 X) (a : Φ.obj X ⟶ Φ'.obj X) (z : Φ.obj X ⟶ Φ'.obj X)
    {z' : Φ.obj Z ⟶ Φ'.obj Z} (hz : Φ.map u ≫ z' = z ≫ Φ'.map u)
    (hp : Φ.map p ≫ a = z' ≫ Φ'.map p) : a = z := by
  rw [← Category.id_comp a, ← Φ.map_id, ← hu, Φ.map_comp, Category.assoc, hp, ← Category.assoc, hz,
    Category.assoc, ← Φ'.map_comp, hu, Φ'.map_id, Category.comp_id]

omit [∀ P a, IsIso (tau adj P a)] in
/-- A transformation given through the presentations is the given one on inserted objects. -/
theorem app_loopTensor_eq_of_presentation (α : Φ ⟶ Φ')
    (z : (loopTensor adj M c μB hA).obj O ⋙ Φ ⟶ (loopTensor adj M c μB hA).obj O ⋙ Φ')
    (h : ∀ X : LoopModule M c μB, Φ.map (loopPresentation adj c μB hA X) ≫ α.app X =
      z.app X.obj.A ≫ Φ'.map (loopPresentation adj c μB hA X))
    (m : M) : α.app (((loopTensor adj M c μB hA).obj O).obj m) = z.app m := by
  have hu := loopPresentation_insert adj c μB hA m
  have hz := z.naturality (pureGenerator adj m ≫
    (loopModuleπ c μB hA.obj (pureModule adj M O m)).f)
  have hp := h (((loopTensor adj M c μB hA).obj O).obj m)
  exact eq_of_retraction adj c μB hu (α.app _) (z.app m) hz hp

variable [PreservesColimitsOfSize.{v, v} Φ]

/-- Transformations which agree on inserted objects are equal. -/
theorem loopModule_natTrans_ext {α β : Φ ⟶ Φ'}
    (h : ∀ m, α.app (((loopTensor adj M c μB hA).obj O).obj m) =
      β.app (((loopTensor adj M c μB hA).obj O).obj m)) : α = β := by
  ext X
  obtain ⟨hX⟩ := nonempty_isColimit_loopPresentation adj c μB hA X
  refine Cofork.IsColimit.hom_ext (isColimitCoforkMapOfIsColimit Φ _ hX) ?_
  change Φ.map (loopPresentation adj c μB hA X) ≫ _ = Φ.map (loopPresentation adj c μB hA X) ≫ _
  rw [α.naturality, β.naturality, h]

/-- A family at all the `G P ⊙ m`, natural and commuting with the balancing, extends. -/
theorem exists_natTrans_loopTensor
    (ζ : ∀ P, (loopTensor adj M c μB hA).obj P ⋙ Φ ⟶ (loopTensor adj M c μB hA).obj P ⋙ Φ')
    (hnat : ∀ {P P' : E} (g : P ⟶ P') (m : M),
      Φ.map (((loopTensor adj M c μB hA).map g).app m) ≫ (ζ P').app m =
        (ζ P).app m ≫ Φ'.map (((loopTensor adj M c μB hA).map g).app m))
    (hshift : ∀ (P : E) (a : A) (m : M),
      Φ.map (loopShift adj c μB hA P a m).hom ≫ (ζ ((act.obj a).obj P)).app m =
        (ζ P).app (a ⊙ₗ m) ≫ Φ'.map (loopShift adj c μB hA P a m).hom) :
    ∃ α : Φ ⟶ Φ', ∀ P m, α.app (((loopTensor adj M c μB hA).obj P).obj m) = (ζ P).app m := by
  let K := loopTensor adj M c μB hA
  have hcond (X : LoopModule M c μB) :
      Φ.map ((K.obj O).map (endAct adj X.obj)) ≫
          (ζ O).app X.obj.A ≫ Φ'.map (loopPresentation adj c μB hA X) =
        Φ.map ((loopShift adj c μB hA O (G.obj O) X.obj.A).hom ≫
            (K.map (ev adj O)).app X.obj.A) ≫
          (ζ O).app X.obj.A ≫ Φ'.map (loopPresentation adj c μB hA X) := by
    have hn : Φ.map ((K.obj O).map (endAct adj X.obj)) ≫ (ζ O).app X.obj.A =
        (ζ O).app (G.obj O ⊙ₗ X.obj.A) ≫ Φ'.map ((K.obj O).map (endAct adj X.obj)) :=
      (ζ O).naturality _
    have hl := congrArg (fun t ↦ Φ'.map t) (loopPresentation_condition adj c μB hA X)
    simp only [Functor.map_comp, K] at hl hn ⊢
    rw [reassoc_of% hn, hl, Category.assoc, Category.assoc, reassoc_of% (hnat (ev adj O) X.obj.A),
      ← reassoc_of% (hshift O (G.obj O) X.obj.A)]
  have hX := fun X : LoopModule M c μB ↦
    isColimitCoforkMapOfIsColimit Φ _ (nonempty_isColimit_loopPresentation adj c μB hA X).some
  let app (X : LoopModule M c μB) : Φ.obj X ⟶ Φ'.obj X :=
    Cofork.IsColimit.desc (hX X) _ (hcond X)
  have happ (X : LoopModule M c μB) : Φ.map (loopPresentation adj c μB hA X) ≫ app X =
      (ζ O).app X.obj.A ≫ Φ'.map (loopPresentation adj c μB hA X) :=
    Cofork.IsColimit.π_desc' (hX X) _ _
  let α : Φ ⟶ Φ' :=
    { app := app
      naturality := fun X Y f ↦ Cofork.IsColimit.hom_ext (hX X) (by
        change Φ.map (loopPresentation adj c μB hA X) ≫ Φ.map f ≫ app Y =
          Φ.map (loopPresentation adj c μB hA X) ≫ app X ≫ Φ'.map f
        rw [← Functor.map_comp_assoc, ← loopPresentation_natural, Functor.map_comp_assoc, happ,
          reassoc_of% (happ X), ← Functor.map_comp, ← loopPresentation_natural, Functor.map_comp]
        exact (reassoc_of% ((ζ O).naturality f.hom.f)) _) }
  have hO (m : M) : α.app ((K.obj O).obj m) = (ζ O).app m :=
    app_loopTensor_eq_of_presentation adj c μB hA α (ζ O) happ m
  refine ⟨α, fun P m ↦ ?_⟩
  have hact : α.app ((K.obj ((act.obj (G.obj P)).obj O)).obj m) =
      (ζ ((act.obj (G.obj P)).obj O)).app m := by
    rw [← cancel_epi (Φ.map (loopShift adj c μB hA O (G.obj P) m).hom), α.naturality, hO, hshift]
  have : IsSplitEpi (G.map (ev adj P)) :=
    ⟨⟨adj.unit.app (G.obj P), adj.right_triangle_components P⟩⟩
  have : Epi ((K.map (ev adj P)).app m) := by
    have h : Epi ((actionMonad (algebra adj) M).forget.map
        (((pureModuleFunctor adj M).map (ev adj P)).app m)) :=
      inferInstanceAs (Epi (((curriedAction A M).map (G.map (ev adj P))).app m))
    have := (actionMonad (algebra adj) M).forget.epi_of_epi_map h
    have := (loopReflectAdjunction M c μB hA).isLeftAdjoint
    exact inferInstanceAs (Epi ((loopReflect M c μB hA).map
      (((pureModuleFunctor adj M).map (ev adj P)).app m)))
  have := preservesSmallestColimits_of_preservesColimits Φ
  rw [← cancel_epi (Φ.map ((K.map (ev adj P)).app m)), α.naturality, hact, hnat]

end Canon

end
