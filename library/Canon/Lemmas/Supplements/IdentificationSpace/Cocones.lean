import Canon.Lemmas.HigherCat.SigmaWeakEquivalence
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.Join
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.Zigzag
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.Equivalent
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.CoefficientBar

/-!
# Simplices with cocones to the objects of a category

Let the simplices of a simplicial set `S` have cocones to the objects of a category `W`, which are
carried along by the morphisms of `W`.  If for every object of `W` the simplices with a cocone to it
form a weakly contractible simplicial set, and if for every simplex of `S` its cocones form a
contractible category, then `S` is weakly equivalent to the nerve of `W`.

## Main results

* `Supplements.IdentificationSpace.areEquivalent_of_cocones`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
open CobordismProgram.Bisimplicial
open FurtherProofs.MultifusionClassification

namespace Supplements.IdentificationSpace

/-- Functors to a category of elements agree if their objects and their elements do. -/
theorem elements_functor_ext {J C : Type*} [Category* J] [Category* C] {F : C ⥤ Type*}
    {x y : J ⥤ F.Elements} (h : x ⋙ CategoryOfElements.π F = y ⋙ CategoryOfElements.π F)
    (h' : ∀ j, HEq (x.obj j).2 (y.obj j).2) : x = y := by
  have key {a b : J ⥤ C} {s : ∀ j, F.obj (a.obj j)} {t : ∀ j, F.obj (b.obj j)}
      (hs : ∀ {i j : J} (f : i ⟶ j), F.map (a.map f) (s i) = s j)
      (ht : ∀ {i j : J} (f : i ⟶ j), F.map (b.map f) (t i) = t j) (h : a = b)
      (h' : ∀ j, HEq (s j) (t j)) :
      ({ obj := fun j => ⟨a.obj j, s j⟩
         map := fun f => ⟨a.map f, hs f⟩
         map_id := fun j => Subtype.ext (a.map_id j)
         map_comp := fun f g => Subtype.ext (a.map_comp f g) } : J ⥤ F.Elements) =
      { obj := fun j => ⟨b.obj j, t j⟩
        map := fun f => ⟨b.map f, ht f⟩
        map_id := fun j => Subtype.ext (b.map_id j)
        map_comp := fun f g => Subtype.ext (b.map_comp f g) } := by
    subst h
    obtain rfl : s = t := funext fun j => eq_of_heq (h' j)
    rfl
  exact key (fun f => (x.map f).2) (fun f => (y.map f).2) h h'

variable {W : Type u} [SmallCategory W] (T : W ⥤ SSet.{u})

/-- The simplices of one degree with a cocone to any object. -/
abbrev Cocones (n : SimplexCategoryᵒᵖ) : Type u :=
  (T ⋙ (evaluation _ _).obj n).Elements

/-- Strings of cocones, with simplices of any degree. -/
def coconeStrings : SimplexCategoryᵒᵖ ⥤ SSet.{u} where
  obj n := nerve (Cocones T n)
  map θ := nerveMap (CategoryOfElements.map (Functor.whiskerLeft T ((evaluation _ _).map θ)))
  map_id n := by
    ext l x
    exact elements_functor_ext rfl fun j => heq_of_eq (Functor.map_id_apply (T.obj _) n _)
  map_comp θ θ' := by
    ext l x
    exact elements_functor_ext rfl fun j => heq_of_eq (Functor.map_comp_apply (T.obj _) θ θ' _)

/-- The string of objects of a string of cocones. -/
def coconeObjects : coconeStrings T ⟶ (Functor.const _).obj (nerve W) where
  app n := nerveMap (CategoryOfElements.π _)

/-- A string of objects with a simplex that has a cocone to the first one. -/
def cocoString {n l : SimplexCategoryᵒᵖ} (s : ComposableArrows W l.unop.len)
    (x : (T.obj (s.obj 0)).obj n) : ComposableArrows (Cocones T n) l.unop.len where
  obj j := ⟨s.obj j, (T.map (s.map (homOfLE (Fin.zero_le j)))).app n x⟩
  map {i j} f := ⟨s.map f, by
    have h : s.map (homOfLE (Fin.zero_le i)) ≫ s.map f = s.map (homOfLE (Fin.zero_le j)) :=
      (s.map_comp _ _).symm
    change (T.map (s.map f)).app n ((T.map (s.map (homOfLE _))).app n x) = _
    rw [← h, T.map_comp]
    rfl⟩
  map_id j := Subtype.ext (s.map_id j)
  map_comp f g := Subtype.ext (s.map_comp f g)

/-- The strings of cocones of one length, sorted by their objects. -/
def coconeSigma (l : SimplexCategoryᵒᵖ) : (coconeStrings T).flip.obj l ⟶
    sigmaSSet fun s : ComposableArrows W l.unop.len => T.obj (s.obj 0) where
  app _ := ↾fun x => ⟨x ⋙ CategoryOfElements.π _, (x.obj 0).2⟩
  naturality _ _ _ := rfl

instance (l : SimplexCategoryᵒᵖ) : IsIso (coconeSigma T l) := by
  have (n : SimplexCategoryᵒᵖ) : IsIso ((coconeSigma T l).app n) := by
    refine (isIso_iff_bijective _).2 (Function.bijective_iff_has_inverse.2
      ⟨fun z => cocoString T z.1 z.2, fun x => ?_, fun ⟨s, x⟩ => ?_⟩)
    · exact elements_functor_ext rfl fun j => heq_of_eq (x.map (homOfLE (Fin.zero_le j))).2
    · exact Sigma.ext rfl (heq_of_eq (by
        change (T.map (s.map (𝟙 _))).app n x = x
        rw [s.map_id, T.map_id]
        rfl))
  exact NatIso.isIso_of_isIso_app _

/-- If the simplices with a cocone to any object form a contractible simplicial set, the strings of
cocones are equivalent to those of objects. -/
theorem isWeakEquivalence_coconeObjects (h : ∀ Z, IsWeakEquivalence (toUnit (T.obj Z))) :
    IsWeakEquivalence (diag.map (coconeObjects T)) := by
  refine SatakeTheory.AnimatedEquivalence.isWeakEquivalence_diag_map_of_flip _ fun l => ?_
  let e : sigmaSSet (fun _ : ComposableArrows W l.unop.len => 𝟙_ SSet.{u}) ≅
      ((Functor.const SimplexCategoryᵒᵖ).obj (nerve W)).flip.obj l :=
    { hom := { app := fun _ => ↾fun z => z.1 }
      inv := { app := fun _ => ↾fun c => ⟨c, PUnit.unit⟩ } }
  exact (isWeakEquivalence_of_isIso (coconeSigma T l)).comp
    ((isWeakEquivalence_sigmaMap (fun s : ComposableArrows W l.unop.len =>
      toUnit (T.obj (s.obj 0))) fun _ => h _).comp
        (@isWeakEquivalence_of_isIso _ _ e.hom e.isIso_hom))

variable {T} {S : SSet.{u}} (p : T ⟶ (Functor.const W).obj S)

/-- The simplex of a cocone. -/
abbrev coconeSimplex {n : SimplexCategoryᵒᵖ} (x : Cocones T n) : S.obj n := (p.app x.1).app n x.2

theorem coconeSimplex_eq {n : SimplexCategoryᵒᵖ} {x y : Cocones T n} (f : x ⟶ y) :
    coconeSimplex p x = coconeSimplex p y := by
  have h : T.map f.1 ≫ p.app y.1 = p.app x.1 := (p.naturality f.1).trans (Category.comp_id _)
  have h' : (T.map f.1).app n x.2 = y.2 := f.2
  rw [coconeSimplex, coconeSimplex, ← h']
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app h n) x.2).symm

/-- The simplex of a cocone, as a functor. -/
def coconeProj (n : SimplexCategoryᵒᵖ) : Cocones T n ⥤ Discrete (S.obj n) where
  obj x := ⟨coconeSimplex p x⟩
  map f := eqToHom (congrArg Discrete.mk (coconeSimplex_eq p f))

/-- The simplex of a string of cocones. -/
def coconeSimplices : coconeStrings T ⟶ S ⋙ discrete where
  app _ :=
    { app := fun _ => ↾fun x => coconeSimplex p (x.obj 0)
      naturality := fun _ _ η => ConcreteCategory.hom_ext _ _ fun x =>
        (coconeSimplex_eq p (x.map (homOfLE (Fin.zero_le (η.unop.toOrderHom 0))))).symm }
  naturality _ _ θ := NatTrans.ext <| funext fun _ => ConcreteCategory.hom_ext _ _ fun x =>
    NatTrans.naturality_apply (p.app (x.obj 0).1) θ (x.obj 0).2

/-- **Simplices with contractible cocones.** If the simplices with a cocone to any object form a
contractible simplicial set, and the cocones of every simplex form a contractible category, the
simplices are equivalent to the nerve of the category of objects. -/
theorem areEquivalent_of_cocones (h : ∀ Z, IsWeakEquivalence (toUnit (T.obj Z)))
    (c : ∀ n, S.obj n → Cocones T n) (hc : ∀ n σ, coconeSimplex p (c n σ) = σ)
    (hz : ∀ n, Zigzag (coconeProj p n ⋙ Discrete.functor (c n)) (𝟭 _)) :
    AreEquivalent S (nerve W) := by
  have hp : IsWeakEquivalence (diag.map (coconeSimplices p)) := by
    refine isWeakEquivalence_diag_map _ fun n => ?_
    let g : discrete.obj (S.obj n) ⟶ nerve (Cocones T n) :=
      { app := fun l => ↾fun σ => (Functor.const _).obj (c n σ) }
    refine isWeakEquivalence_of_homotopyInverse _ g ?_ ?_
    · refine Eq.trans (congrArg _ ?_) (homotopyClass_nerveMap_eq_of_zigzag (hz n))
      ext l x
      have e : x ⋙ coconeProj p n = (Functor.const _).obj ⟨coconeSimplex p (x.obj 0)⟩ :=
        CategoryTheory.Functor.ext (fun j => congrArg Discrete.mk
          (coconeSimplex_eq p (x.map (homOfLE (Fin.zero_le j)))).symm)
          fun _ _ _ => Subsingleton.elim _ _
      refine Eq.trans ?_ (congrArg (· ⋙ Discrete.functor (c n)) e).symm
      exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
        ((Category.id_comp _).trans (Category.comp_id _)).symm
    · refine congrArg _ ?_
      ext l σ
      exact hc n σ
  let e' : diag.obj (S ⋙ discrete) ≅ S := NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl
  let e : diag.obj ((Functor.const _).obj (nerve W)) ≅ nerve W :=
    NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl
  exact (AreEquivalent.of_map (hp.comp (isWeakEquivalence_of_isIso e'.hom))).symm.trans
    (AreEquivalent.of_map ((isWeakEquivalence_coconeObjects T h).comp
      (isWeakEquivalence_of_isIso e.hom)))

end Supplements.IdentificationSpace
