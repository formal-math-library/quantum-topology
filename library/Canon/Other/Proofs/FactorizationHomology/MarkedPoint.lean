import Canon.Other.Proofs.Category.BraidedModuleCategory
import Canon.Other.Proofs.FactorizationHomology.MomentMap
import Canon.Other.Proofs.FactorizationHomology.PunctureInterval
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# Factorization homology of a surface with a marked point

A cocone on a surface with a point `x` labelled by a braided module category `M` is a cocone on the
surface without `x` whose values are functors on `M`, the objects of the disc at `x`: at no discs,
the functor inserting an object of `M` at `x`. A disc next to `x` can be fused with the disc at `x`,
where it acts on `M`, and the loop of such a disc round `x` is the loop of the braided module
category.

## Main definitions

* `Canon.MarkedPointCocone`: cocones on a surface with a marked point.
* `Canon.MarkedPointCocone.IsFactorizationHomology`: the universal one.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction hiding curriedAction actionLeft actionRight

noncomputable section

namespace Canon

universe w v u uM uE vE uS uD

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E]
  {S : Type uS} [TopologicalSpace S] [T2Space S] {o : SurfaceOrientation S}

variable (k A E)
variable (M : Type uM) [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction A M]

/-- An object of `A` acts on the functors on `M` by composition with its action on `M`. -/
abbrev precompAction : A ⥤ (M ⥤ E) ⥤ (M ⥤ E) :=
  MonoidalLeftAction.curriedAction A M ⋙ Functor.whiskeringLeft M M E

variable [BraidedModuleCategory A M]

/-- A cocone on an oriented surface with a point `x`, the centre of the disc `d`, labelled by a
braided module category `M`: a cocone on the surface without `x` with values in functors on `M`,
colimit preserving and linear in each of the `r + 1` variables, the objects in the `r` discs and
the one at `x`, in which putting a disc west of `x` next to the others is acting on `M` by its
object, compatibly with the associator and unitor of the action, and in which moving that disc
once anticlockwise round `x` is the loop of `M`.


-/
structure MarkedPointCocone (d : DiscEmbeddings o 1) where
  /-- The cocone on the surface without the point. -/
  toDiscCocone : DiscCocone k A (M ⥤ E)
    (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl)
  /-- With the object at the point fixed, each value preserves colimits in the object of each
  disc. -/
  preservesColimits_disc : ∀ {r : ℕ}
    (e : DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r)
    (X : Fin r → A) (i : Fin r) (m : M), PreservesColimitsOfSize.{v, v}
      (DiscTuple.update X i ⋙ (toDiscCocone.value r).obj ⟨e⟩ ⋙ (evaluation M E).obj m)
  /-- With the objects in the discs fixed, each value preserves colimits in the object at the
  point. -/
  preservesColimits_value : ∀ {r : ℕ}
    (e : DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r)
    (X : Fin r → A), PreservesColimitsOfSize.{v, v} (toDiscCocone.value.obj e X)
  additive_value : ∀ {r : ℕ}
    (e : DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r)
    (X : Fin r → A), (toDiscCocone.value.obj e X).Additive
  linear_value : ∀ {r : ℕ}
    (e : DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r)
    (X : Fin r → A), haveI := additive_value e X; (toDiscCocone.value.obj e X).Linear k
  /-- A disc west of the point acts on the objects at it. -/
  insertion : MarkedInterval.JoinCoconeIso d.punctureInterval toDiscCocone
    (precompAction A E M)
  insertion_assoc : ∀ {r : ℕ}
    (e : DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r)
    (a b : A) (X : Fin r → A) (m : M), (insertion.assocIso e a b X).hom.app m =
      (toDiscCocone.value.obj e X).map (αₗ a b m).inv
  insertion_unit : ∀ m : M, insertion.unitIso.hom.app m =
    toDiscCocone.distinguished.map (λₗ m).hom
  loop_eq : ∀ {r : ℕ}
    (e : DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r)
    (a : A) (X : Fin r → A) (m : M), (insertion.loopIso e a X).hom.app m =
      (toDiscCocone.value.obj e X).map (BraidedModuleCategory.loop a m).hom

namespace MarkedPointCocone

variable {k A E M} {d : DiscEmbeddings o 1}

/-- An invertible modification between two cocones on a surface with a marked point with the same
category of values, a natural isomorphism between their functors: one of the cocones off the point
which commutes with fusing a disc into the point.


-/
@[ext]
structure Hom (σ σ' : MarkedPointCocone k A E M d) where
  /-- The isomorphism off the point. -/
  hom : σ.toDiscCocone ⟶ σ'.toDiscCocone
  insertion_comm : ∀ {r : ℕ}
    (e : DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r)
    (a : A) (X : Fin r → A),
    ((precompAction A E M).obj a).map (((hom.iso r).hom.app ⟨e⟩).app X) ≫
        (σ'.insertion.comparisonAt e a X).hom =
      (σ.insertion.comparisonAt e a X).hom ≫
        ((hom.iso (r + 1)).hom.app ⟨d.punctureInterval.join r e⟩).app (Fin.cons a X)

/-- The category of cocones on a surface with a marked point, with their isomorphisms. -/
instance : Category (MarkedPointCocone k A E M d) where
  Hom := Hom
  id σ :=
    { hom := 𝟙 _
      insertion_comm := fun {r} e a X => by
        change ((precompAction A E M).obj a).map (𝟙 _) ≫ _ = _ ≫ 𝟙 _
        rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] }
  comp {σ τ υ} f g :=
    { hom := f.hom ≫ g.hom
      insertion_comm := fun {r} e a X => by
        change ((precompAction A E M).obj a).map
            (((f.hom.iso r).hom.app ⟨e⟩).app X ≫ ((g.hom.iso r).hom.app ⟨e⟩).app X) ≫ _ =
          _ ≫ ((f.hom.iso (r + 1)).hom.app _).app _ ≫ ((g.hom.iso (r + 1)).hom.app _).app _
        rw [CategoryTheory.Functor.map_comp, Category.assoc, g.insertion_comm]
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) (f.insertion_comm e a X)).trans (Category.assoc _ _ _)) }
  id_comp f := Hom.ext (Category.id_comp f.hom)
  comp_id f := Hom.ext (Category.comp_id f.hom)
  assoc f g h := Hom.ext (Category.assoc f.hom g.hom h.hom)

section Universal

variable {D : PresentableLinearCategory.{w, v, uD} k} (σ : MarkedPointCocone k A D M d)

instance whiskeringRight_additive {C C' : Type*} [Category C] [Preadditive C] [Category C']
    [Preadditive C'] (F : C ⥤ C') [F.Additive] {J : Type*} [Category J] :
    ((Functor.whiskeringRight J C C').obj F).Additive where
  map_add {_ _ _ _} := by ext; exact F.map_add

instance whiskeringRight_linear {C C' : Type*} [Category C] [Preadditive C] [Linear k C]
    [Category C'] [Preadditive C'] [Linear k C'] (F : C ⥤ C') [F.Additive] [F.Linear k]
    {J : Type*} [Category J] : ((Functor.whiskeringRight J C C').obj F).Linear k where
  map_smul _ _ := by ext; exact F.map_smul _ _

/-- A cocone on a surface with a marked point followed by a morphism of presentable linear
categories. -/
def postcomp {E : PresentableLinearCategory.{w, v, uD} k} (Φ : D ⟶ E) :
    MarkedPointCocone k A E M d :=
  haveI := Φ.linear
  haveI := Φ.preservesColimits
  haveI : HasColimitsOfSize.{v, v} D.carrier := by
    obtain ⟨κ, _, _⟩ := D.isLocallyPresentable.exists_cardinal
    exact IsCardinalLocallyPresentable.toHasColimitsOfSize κ
  { toDiscCocone := σ.toDiscCocone.postcomp ((Functor.whiskeringRight M D.carrier E.carrier).obj Φ.functor)
    preservesColimits_disc := fun e X i m =>
      haveI := σ.preservesColimits_disc e X i m
      comp_preservesColimits
        (DiscTuple.update X i ⋙ (σ.toDiscCocone.value _).obj ⟨e⟩ ⋙ (evaluation M D.carrier).obj m)
        Φ.functor
    preservesColimits_value := fun e X =>
      haveI := σ.preservesColimits_value e X
      comp_preservesColimits (σ.toDiscCocone.value.obj e X) Φ.functor
    additive_value := fun e X =>
      haveI := σ.additive_value e X
      inferInstanceAs (σ.toDiscCocone.value.obj e X ⋙ Φ.functor).Additive
    linear_value := fun e X =>
      haveI := σ.additive_value e X
      haveI := σ.linear_value e X
      inferInstanceAs ((σ.toDiscCocone.value.obj e X ⋙ Φ.functor).Linear k)
    insertion :=
      { comparison := fun r => Functor.isoWhiskerRight (σ.insertion.comparison r)
          ((Functor.whiskeringRight _ _ _).obj ((Functor.whiskeringRight _ _ _).obj
            ((Functor.whiskeringRight M D.carrier E.carrier).obj Φ.functor)))
        comparison_relabel := fun τ e a X => by
          refine Eq.trans ?_ ((congrArg
            ((Functor.whiskeringRight M D.carrier E.carrier).obj Φ.functor).mapIso
            (σ.insertion.comparison_relabel τ e a X)).trans (Eq.symm ?_))
          all_goals refine Iso.ext (NatTrans.ext (funext fun m => ?_))
          all_goals repeat' first
            | exact NatTrans.congr_app (congrArg Iso.hom (DiscCocone.postcompValue_cast _ σ.toDiscCocone.value _ _)) m
            | exact rfl
            | refine Eq.trans (congrArg₂ (· ≫ ·) ?_ ?_) (Φ.functor.map_comp _ _).symm
        comparison_fuse := fun e a b c T => by
          refine Eq.trans ?_ ((congrArg
            ((Functor.whiskeringRight M D.carrier E.carrier).obj Φ.functor).mapIso
            (σ.insertion.comparison_fuse e a b c T)).trans (Eq.symm ?_))
          all_goals refine Iso.ext (NatTrans.ext (funext fun m => ?_))
          all_goals repeat' first
            | exact NatTrans.congr_app (congrArg Iso.hom (DiscCocone.postcompValue_cast _ σ.toDiscCocone.value _ _)) m
            | exact rfl
            | refine Eq.trans (congrArg₂ (· ≫ ·) ?_ ?_) (Φ.functor.map_comp _ _).symm
        comparison_unit := fun e a X => by
          refine Eq.trans ?_ ((congrArg
            ((Functor.whiskeringRight M D.carrier E.carrier).obj Φ.functor).mapIso
            (σ.insertion.comparison_unit e a X)).trans (Eq.symm ?_))
          all_goals refine Iso.ext (NatTrans.ext (funext fun m => ?_))
          all_goals repeat' first
            | exact NatTrans.congr_app (congrArg Iso.hom (DiscCocone.postcompValue_cast _ σ.toDiscCocone.value _ _)) m
            | exact rfl
            | refine Eq.trans (congrArg₂ (· ≫ ·) ?_ ?_) (Φ.functor.map_comp _ _).symm }
    insertion_assoc := fun e a b X m => by
      refine Eq.trans ?_ (congrArg Φ.functor.map (σ.insertion_assoc e a b X m))
      repeat' first
        | exact NatTrans.congr_app (congrArg Iso.hom
            (DiscCocone.postcompValue_cast _ σ.toDiscCocone.value _ _)) _
        | exact NatTrans.congr_app (congrArg Iso.inv
            (DiscCocone.postcompValue_cast _ σ.toDiscCocone.value _ _)) _
        | exact rfl
        | refine Eq.trans (congrArg₂ (· ≫ ·) ?_ ?_) (Φ.functor.map_comp _ _).symm
    insertion_unit := fun m => by
      refine Eq.trans ?_ (congrArg Φ.functor.map (σ.insertion_unit m))
      repeat' first
        | exact NatTrans.congr_app (congrArg Iso.hom
            (DiscCocone.postcompValue_cast _ σ.toDiscCocone.value _ _)) _
        | exact NatTrans.congr_app (congrArg Iso.inv
            (DiscCocone.postcompValue_cast _ σ.toDiscCocone.value _ _)) _
        | exact rfl
        | refine Eq.trans (congrArg₂ (· ≫ ·) ?_ ?_) (Φ.functor.map_comp _ _).symm
    loop_eq := fun e a X m => by
      refine Eq.trans ?_ (congrArg Φ.functor.map (σ.loop_eq e a X m))
      repeat' first
        | exact NatTrans.congr_app (congrArg Iso.hom
            (DiscCocone.postcompValue_cast _ σ.toDiscCocone.value _ _)) _
        | exact NatTrans.congr_app (congrArg Iso.inv
            (DiscCocone.postcompValue_cast _ σ.toDiscCocone.value _ _)) _
        | exact rfl
        | refine Eq.trans (congrArg₂ (· ≫ ·) ?_ ?_) (Φ.functor.map_comp _ _).symm }

/-- Composition of a cocone on a surface with a marked point with the morphisms of presentable
linear categories out of its category of values. -/
def postcompFunctor (E : PresentableLinearCategory.{w, v, uD} k) :
    (D ⟶ E) ⥤ MarkedPointCocone k A E M d where
  obj Φ := σ.postcomp Φ
  map η :=
    { hom :=
        { iso := fun r => Functor.isoWhiskerLeft (σ.toDiscCocone.value r)
            ((Functor.whiskeringRight _ _ _).mapIso ((Functor.whiskeringRight _ _ _).mapIso η.iso))
          relabel_comm := fun τ => by ext e X m; exact η.iso.hom.naturality _
          fuse_comm := fun r => by ext e X m; exact η.iso.hom.naturality _
          unit_comm := fun r => by ext e X m; exact η.iso.hom.naturality _ }
      insertion_comm := by intros; ext m; exact (η.iso.hom.naturality _).symm }
  map_id Φ := Hom.ext (DiscCocone.Hom.ext (funext fun r => by ext; rfl))
  map_comp η θ := Hom.ext (DiscCocone.Hom.ext (funext fun r => by ext; rfl))

/-- A cocone on a surface with a marked point exhibits a presentable linear category as the
factorization homology of the surface with coefficients in `A` and in `M` at the point: composition
with it is an equivalence from the colimit preserving linear functors out of that category to the
cocones.


-/
def IsFactorizationHomology : Prop :=
  ∀ E : PresentableLinearCategory.{w, v, uD} k, (σ.postcompFunctor E).IsEquivalence

end Universal

end MarkedPointCocone

end Canon

end
