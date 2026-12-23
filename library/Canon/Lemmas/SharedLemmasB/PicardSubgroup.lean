/-
The Picard categorical group maps to the Brauer–Picard categorical group.
-/
import Canon.Lemmas.CategoricalGroup.MonoidalOfTensorator
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.InducedClass
import Canon.Lemmas.TensorCat.Picard.Nerve.Classes
import Canon.Lemmas.TensorCat.Picard.Presentation
import Canon.TensorCat.Picard

/-!
# From the Picard to the Brauer–Picard categorical group

A 2-subgroup of the Brauer–Picard 2-group of `C` consists of invertible bimodule categories.  Its
categorical group therefore maps to the one of all invertible bimodule categories, and the functor
forgets nothing of the morphisms, which are classes of equivalences on both sides.

## Main results

* `SharedLemmasB.PicardSubgroup.isInvertible_toBimod`: the objects of a 2-subgroup are invertible.
* `SharedLemmasB.PicardSubgroup.exists_faithful_monoidal`: the functor, for any 2-subgroup.
* `SharedLemmasB.PicardSubgroup.exists_picard_faithful_monoidal`: the functor of the Picard
  categorical group of a non-degenerate braided fusion category.
-/

noncomputable section

namespace SharedLemmasB.PicardSubgroup

open CategoryTheory MonoidalCategory TensorCat FinBimodCat EquivClassCat FurtherTheory.InducedClass

universe w t v₁ u₁ v₂ u₂

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}
  {S : BimodClass.{w, w, w + 1, t} k C}

/-- The bimodule categories of a 2-subgroup are invertible. -/
theorem isInvertible_toBimod (M : S.Obj) : (S.toBimod M).IsInvertible := by
  obtain ⟨N, c, c', -, -⟩ := S.exists_inverse_obj M
  obtain ⟨F, hF⟩ := S.unit_isEquivalent
  exact ⟨S.toBimod N, ⟨c.postcomp F hF⟩, ⟨c'.postcomp F hF⟩⟩

variable {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P] (pres : S.GroupPresentation P)

/-- The functor that keeps the bimodule categories and the classes of their equivalences. -/
def toClasses : P ⥤ (invertible C).FullSubcategory :=
  (invertible C).lift
    { obj := fun X => ⟨S.toBimod (pres.obj X)⟩
      map := fun f => homMk (pres.map f) (pres.map_isEquiv f).2
      map_id := fun X => congrArg ULift.up (Quotient.sound (pres.map_id X))
      map_comp := fun f g => (congrArg ULift.up (Quotient.sound (pres.map_comp f g))).trans
        (homMk_comp (pres.map_isEquiv f).2 (pres.map_isEquiv g).2
          ((pres.map_isEquiv f).comp (pres.map_isEquiv g)).2) }
    fun X => isInvertible_toBimod (pres.obj X)

instance : (toClasses pres).Faithful where
  map_injective h := pres.map_injective (Quotient.exact (congrArg (fun f => f.hom.down) h))

/-- The functor takes the tensor product to the relative product. -/
theorem nonempty_monoidal : Nonempty (toClasses pres).Monoidal := by
  let F := toClasses pres
  let c (X Y : P) : Composite (F.obj X).obj.as (F.obj Y).obj.as (F.obj (X ⊗ Y)).obj.as :=
    pres.tensor X Y
  have hc {X X' Y Y' : P} (f : X ⟶ X') (g : Y ⟶ Y') :
      Induces (c X Y) (c X' Y') (F.map f).hom (F.map g).hom (F.map (f ⊗ₘ g)).hom :=
    Induces.of_isInduced (pres.map_isEquiv f).2 (pres.map_isEquiv g).2 (pres.map_isEquiv _).2
      (pres.map_tensor f g)
  have hα (X Y Z : P) : Composite.IsAssociator (c X Y) (c (X ⊗ Y) Z) (c Y Z) (c X (Y ⊗ Z))
      (rep (F.map (α_ X Y Z).hom).hom) := by
    obtain ⟨e⟩ := rep_homMk (M := (F.obj ((X ⊗ Y) ⊗ Z)).obj) (N := (F.obj (X ⊗ Y ⊗ Z)).obj)
      (pres.map (α_ X Y Z).hom) (pres.map_isEquiv _).2
    exact IsAssociator.of_iso e.symm (pres.map_associator X Y Z)
  have hT {X X' Y Y' : EquivClassCat C C} (f : X ⟶ X') (g : Y ⟶ Y') :
      Induces (prod X Y) (prod X' Y') f g (f ⊗ₘ g) := isInduced_rep_tensorHom f g
  choose μ hμ using fun X Y : P => exists_induces (prod (F.obj X).obj (F.obj Y).obj) (c X Y) (𝟙 _)
    (𝟙 _)
  have key {X₁ Y₁ X₂ Y₂ : P} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
      ((F.map f).hom ⊗ₘ (F.map g).hom) ≫ μ Y₁ Y₂ = μ X₁ X₂ ≫ (F.map (f ⊗ₘ g)).hom :=
    ((hT _ _).comp (hμ _ _)).unique ((hμ _ _).comp (hc f g)) (by simp) (by simp)
  have hA (X Y Z : P) : ((μ X Y ⊗ₘ 𝟙 (F.obj Z).obj) ≫ μ (X ⊗ Y) Z) ≫ (F.map (α_ X Y Z).hom).hom =
      (α_ (F.obj X).obj (F.obj Y).obj (F.obj Z).obj).hom ≫
        (𝟙 (F.obj X).obj ⊗ₘ μ Y Z) ≫ μ X (Y ⊗ Z) := by
    have hx := (hT (μ X Y) (𝟙 (F.obj Z).obj)).comp (hμ (X ⊗ Y) Z)
    have hy := (hT (𝟙 (F.obj X).obj) (μ Y Z)).comp (hμ X (Y ⊗ Z))
    rw [Category.comp_id, Category.comp_id] at hx hy
    exact comp_associator (isAssociator_rep_associator _ _ _) (hα X Y Z) (hμ X Y) hx (hμ Y Z) hy
  obtain ⟨Φ, -⟩ := IsCategoricalGroup.exists_coreMonoidal F
    (fun X Y => (invertible C).isoMk (asIso (μ X Y)))
    (fun f Z => ObjectProperty.hom_ext _ (by simpa using key f (𝟙 Z)))
    (fun Z f => ObjectProperty.hom_ext _ (by simpa using key (𝟙 Z) f))
    (fun X Y Z => ObjectProperty.hom_ext _ (by simpa using hA X Y Z))
  exact ⟨Φ.toMonoidal⟩

variable {P' : Type u₂} [Category.{v₂} P'] [MonoidalCategory P']

/-- For all invertible bimodule categories the functor is an equivalence. -/
theorem isEquivalence_toClasses (pres' : BrauerPicardPresentation k C P') :
    (toClasses pres').IsEquivalence where
  full := ⟨fun {X Y} f => by
    obtain ⟨g, hg⟩ := pres'.map_surjective (rep f.hom)
      ⟨Class.rep_isEquivalence f.hom, Class.rep_isEquivalence f.hom⟩
    exact ⟨g, ObjectProperty.hom_ext _ (hom_ext ⟨(rep_homMk _ _).some ≪≫ hg.some⟩)⟩⟩
  essSurj := ⟨fun M => by
    obtain ⟨X, F, hF⟩ := pres'.exists_obj ⟨M.obj.as, M.property⟩
    exact ⟨X, ⟨(invertible C).isoMk (asIso (homMk F hF.2))⟩⟩⟩

/-- **The categorical group of a 2-subgroup maps to that of all invertible bimodule categories** by
a faithful monoidal functor that keeps the bimodule categories. -/
theorem exists_faithful_monoidal (pres' : BrauerPicardPresentation k C P') :
    ∃ F : P ⥤ P', F.Faithful ∧ Nonempty F.Monoidal ∧
      ∀ X, (pres'.obj (F.obj X)).1.IsEquivalent (S.toBimod (pres.obj X)) := by
  have := isEquivalence_toClasses pres'
  obtain ⟨_⟩ := nonempty_monoidal pres
  obtain ⟨m⟩ := nonempty_monoidal pres'
  have : (toClasses pres').asEquivalence.functor.Monoidal := m
  have := (toClasses pres').asEquivalence.inverseMonoidal
  refine ⟨toClasses pres ⋙ (toClasses pres').asEquivalence.inverse, inferInstance,
    ⟨inferInstance⟩, fun X => ?_⟩
  let i := (invertible C).ι.mapIso
    ((toClasses pres').asEquivalence.counitIso.app ((toClasses pres).obj X))
  exact ⟨rep i.hom, Class.rep_isEquivalence i.hom⟩

/-- **The Picard categorical group of a non-degenerate braided fusion category maps to its
Brauer–Picard categorical group** by a faithful monoidal functor.  It keeps the module categories,
which are bimodule categories through the braiding. -/
theorem exists_picard_faithful_monoidal [IsAlgClosed k] [CharZero k] [BraidedCategory C.carrier]
    [IsFusion k C.carrier] {hC : HasTrivialMugerCenter C.carrier} (p : PicardPresentation k C hC P)
    (pres' : BrauerPicardPresentation k C P') :
    ∃ F : P ⥤ P', F.Faithful ∧ Nonempty F.Monoidal ∧
      ∀ X, (pres'.obj (F.obj X)).1.IsEquivalent (p.obj X).1.toBimod :=
  exists_faithful_monoidal p pres'

end SharedLemmasB.PicardSubgroup
