/-
Monoidal bimodules cut out of the identity bimodule by classes of objects.
-/
import Canon.TensorCat.CentralBimoduleIdentity
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Bimodules over subcategories

Let `B` be a linear braided category and `S` a monoidal class of its objects.

* `TensorCat.CentralBimodule.underlyingIn`: the objects of the centre that lie over objects of `S`
  and are braided with the objects of `S` by the inverse braiding, a braided category under the
  reversed braiding (`TensorCat.CentralBimodule.Over`).
* `TensorCat.CentralBimodule.forgetLeft`: `B` as a bimodule over that category and `B`, through
  the underlying objects.
* `TensorCat.CentralBimodule.restrictRight`, `TensorCat.CentralBimodule.restrictLeft`,
  `TensorCat.CentralBimodule.restrictBoth`: `B` as a bimodule over `B` and `S`, over `S` and `B`,
  and over `S` on both sides.
* `TensorCat.CentralBimodule.keepLeft`: `B` as a bimodule over that category and `S`, with the
  half-braidings of the centre kept on the first factor.
-/

noncomputable section

namespace TensorCat.CentralBimodule

open CategoryTheory CategoryTheory.Limits MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

section Restrict

variable {k : Type w} [Field k] (B : LinearMonoidalCat.{w, v, u} k) [BraidedCategory B]
  [∀ X : B, PreservesFiniteColimits (tensorLeft X)]
  (S : ObjectProperty B.carrier) [S.IsMonoidal] [PreservesFiniteColimits S.ι]

/-- `B` as a bimodule over itself and the objects of `S`. -/
def restrictRight : CentralBimodule.{w, v, u} k B.carrier S.FullSubcategory where
  carrier := B
  functor := (𝟭 B.carrier).prod S.ι ⋙ (identity B).functor
  monoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Functor.Monoidal.εIso (identity B).functor
      μIso := fun p q => Functor.Monoidal.μIso (identity B).functor
        (p.1, p.2.obj) (q.1, q.2.obj)
      μIso_hom_natural_left := fun f X => μ_natural_left (identity B).functor
        (Prod.mkHom f.1 f.2.hom) (X.1, X.2.obj)
      μIso_hom_natural_right := fun X f => μ_natural_right (identity B).functor
        (X.1, X.2.obj) (Prod.mkHom f.1 f.2.hom)
      associativity := fun p q r => Functor.LaxMonoidal.associativity (identity B).functor
        (p.1, p.2.obj) (q.1, q.2.obj) (r.1, r.2.obj)
      left_unitality := fun p => Functor.LaxMonoidal.left_unitality (identity B).functor
        (p.1, p.2.obj)
      right_unitality := fun p => Functor.LaxMonoidal.right_unitality (identity B).functor
        (p.1, p.2.obj) }
  preservesFiniteColimits_left c := (identity B).preservesFiniteColimits_left c.obj
  preservesFiniteColimits_right a :=
    haveI := (identity B).preservesFiniteColimits_right a
    (comp_preservesFiniteColimits S.ι (Prod.sectR a B.carrier ⋙ (identity B).functor) :)
  additive_left c := { map_add := fun {_ _ _ _} => ((identity B).additive_left c.obj).map_add }
  linear_left c := { map_smul := fun _ _ => ((identity B).linear_left c.obj).map_smul _ _ }
  additive_right a := { map_add := fun {_ _ _ _} => ((identity B).additive_right a).map_add }
  linear_right a := { map_smul := fun _ _ => ((identity B).linear_right a).map_smul _ _ }
  isProdBraided := fun X X' Y Y' => (identity B).isProdBraided X X' Y.obj Y'.obj

/-- `B` as a bimodule over the objects of `S` and itself. -/
def restrictLeft : CentralBimodule.{w, v, u} k S.FullSubcategory B.carrier where
  carrier := B
  functor := S.ι.prod (𝟭 B.carrier) ⋙ (identity B).functor
  monoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Functor.Monoidal.εIso (identity B).functor
      μIso := fun p q => Functor.Monoidal.μIso (identity B).functor
        (p.1.obj, p.2) (q.1.obj, q.2)
      μIso_hom_natural_left := fun f X => μ_natural_left (identity B).functor
        (Prod.mkHom f.1.hom f.2) (X.1.obj, X.2)
      μIso_hom_natural_right := fun X f => μ_natural_right (identity B).functor
        (X.1.obj, X.2) (Prod.mkHom f.1.hom f.2)
      associativity := fun p q r => Functor.LaxMonoidal.associativity (identity B).functor
        (p.1.obj, p.2) (q.1.obj, q.2) (r.1.obj, r.2)
      left_unitality := fun p => Functor.LaxMonoidal.left_unitality (identity B).functor
        (p.1.obj, p.2)
      right_unitality := fun p => Functor.LaxMonoidal.right_unitality (identity B).functor
        (p.1.obj, p.2) }
  preservesFiniteColimits_left c :=
    haveI := (identity B).preservesFiniteColimits_left c
    (comp_preservesFiniteColimits S.ι (Prod.sectL B.carrier c ⋙ (identity B).functor) :)
  preservesFiniteColimits_right a := (identity B).preservesFiniteColimits_right a.obj
  additive_left c := { map_add := fun {_ _ _ _} => ((identity B).additive_left c).map_add }
  linear_left c := { map_smul := fun _ _ => ((identity B).linear_left c).map_smul _ _ }
  additive_right a := { map_add := fun {_ _ _ _} => ((identity B).additive_right a.obj).map_add }
  linear_right a := { map_smul := fun _ _ => ((identity B).linear_right a.obj).map_smul _ _ }
  isProdBraided := fun X X' Y Y' => (identity B).isProdBraided X.obj X'.obj Y Y'

/-- `B` as a bimodule over the objects of `S` on both sides. -/
def restrictBoth : CentralBimodule.{w, v, u} k S.FullSubcategory S.FullSubcategory where
  carrier := B
  functor := S.ι.prod S.ι ⋙ (identity B).functor
  monoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Functor.Monoidal.εIso (identity B).functor
      μIso := fun p q => Functor.Monoidal.μIso (identity B).functor
        (p.1.obj, p.2.obj) (q.1.obj, q.2.obj)
      μIso_hom_natural_left := fun f X => μ_natural_left (identity B).functor
        (Prod.mkHom f.1.hom f.2.hom) (X.1.obj, X.2.obj)
      μIso_hom_natural_right := fun X f => μ_natural_right (identity B).functor
        (X.1.obj, X.2.obj) (Prod.mkHom f.1.hom f.2.hom)
      associativity := fun p q r => Functor.LaxMonoidal.associativity (identity B).functor
        (p.1.obj, p.2.obj) (q.1.obj, q.2.obj) (r.1.obj, r.2.obj)
      left_unitality := fun p => Functor.LaxMonoidal.left_unitality (identity B).functor
        (p.1.obj, p.2.obj)
      right_unitality := fun p => Functor.LaxMonoidal.right_unitality (identity B).functor
        (p.1.obj, p.2.obj) }
  preservesFiniteColimits_left c :=
    haveI := (identity B).preservesFiniteColimits_left c.obj
    (comp_preservesFiniteColimits S.ι (Prod.sectL B.carrier c.obj ⋙ (identity B).functor) :)
  preservesFiniteColimits_right a :=
    haveI := (identity B).preservesFiniteColimits_right a.obj
    (comp_preservesFiniteColimits S.ι (Prod.sectR a.obj B.carrier ⋙ (identity B).functor) :)
  additive_left c := { map_add := fun {_ _ _ _} => ((identity B).additive_left c.obj).map_add }
  linear_left c := { map_smul := fun _ _ => ((identity B).linear_left c.obj).map_smul _ _ }
  additive_right a := { map_add := fun {_ _ _ _} => ((identity B).additive_right a.obj).map_add }
  linear_right a := { map_smul := fun _ _ => ((identity B).linear_right a.obj).map_smul _ _ }
  isProdBraided := fun X X' Y Y' => (identity B).isProdBraided X.obj X'.obj Y.obj Y'.obj

end Restrict

section Centre

variable {k : Type w} [Field k] (B : LinearMonoidalCat.{w, v, max u v} k) [BraidedCategory B]
  (S : ObjectProperty B.carrier) [S.IsMonoidal]

/-- The objects of the centre over `S` whose half-braiding at objects of `S` is the inverse
braiding. -/
def underlyingIn : ObjectProperty (DrinfeldCenter B.carrier) := fun X =>
  S ((DrinfeldCenter.forget B.carrier).obj X) ∧
    ∀ W, S W → DrinfeldCenter.halfBraiding X W =
      (β_ W ((DrinfeldCenter.forget B.carrier).obj X)).symm

instance isMonoidal_underlyingIn : (underlyingIn B S).IsMonoidal where
  prop_unit := ⟨S.prop_unit, fun W _ => Iso.ext (by
    rw [DrinfeldCenter.halfBraiding_unit]
    change (λ_ W).hom ≫ (ρ_ W).inv = (β_ W (𝟙_ B.carrier)).inv
    rw [braiding_inv_tensorUnit_right])⟩
  prop_tensor X Y hX hY := ⟨ObjectProperty.prop_tensor hX.1 hY.1, fun W hW => Iso.ext (by
    erw [DrinfeldCenter.halfBraiding_tensorObj]
    simp only [hX.2 W hW, hY.2 W hW, Iso.symm_hom]
    change _ = (β_ W ((DrinfeldCenter.forget B.carrier).obj X ⊗
      (DrinfeldCenter.forget B.carrier).obj Y)).inv
    rw [BraidedCategory.braiding_tensor_right_inv])⟩

/-- The category of these objects. -/
abbrev Over : Type max u v := (underlyingIn B S).FullSubcategory

instance braidedOver : BraidedCategory (Over B S) :=
  @ObjectProperty.fullBraidedSubcategory _ _ _ (underlyingIn B S) _
    (reverseBraiding (DrinfeldCenter B.carrier))

/-- The underlying object of an object of the category. -/
abbrev forgetOver : Over B S ⥤ B.carrier :=
  (underlyingIn B S).ι ⋙ DrinfeldCenter.forget B.carrier

variable [∀ X : B, PreservesFiniteColimits (tensorLeft X)]
  [PreservesFiniteColimits (forgetOver B S)]

/-- `B` as a bimodule over the objects of the centre over `S` and `B`, through the underlying
objects. -/
def forgetLeft : CentralBimodule.{w, v, max u v} k (Over B S) B.carrier where
  carrier := B
  functor := (forgetOver B S).prod (𝟭 B.carrier) ⋙ (identity B).functor
  monoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Functor.Monoidal.εIso (identity B).functor
      μIso := fun p q => Functor.Monoidal.μIso (identity B).functor
        ((forgetOver B S).obj p.1, p.2) ((forgetOver B S).obj q.1, q.2)
      μIso_hom_natural_left := fun f X => μ_natural_left (identity B).functor
        (Prod.mkHom ((forgetOver B S).map f.1) f.2) ((forgetOver B S).obj X.1, X.2)
      μIso_hom_natural_right := fun X f => μ_natural_right (identity B).functor
        ((forgetOver B S).obj X.1, X.2) (Prod.mkHom ((forgetOver B S).map f.1) f.2)
      associativity := fun p q r => Functor.LaxMonoidal.associativity (identity B).functor
        ((forgetOver B S).obj p.1, p.2) ((forgetOver B S).obj q.1, q.2)
        ((forgetOver B S).obj r.1, r.2)
      left_unitality := fun p => Functor.LaxMonoidal.left_unitality (identity B).functor
        ((forgetOver B S).obj p.1, p.2)
      right_unitality := fun p => Functor.LaxMonoidal.right_unitality (identity B).functor
        ((forgetOver B S).obj p.1, p.2) }
  preservesFiniteColimits_left b :=
    haveI := (identity B).preservesFiniteColimits_left b
    (comp_preservesFiniteColimits (forgetOver B S) (Prod.sectL B.carrier b ⋙ (identity B).functor) :)
  preservesFiniteColimits_right a :=
    (identity B).preservesFiniteColimits_right ((forgetOver B S).obj a)
  additive_left b := { map_add := fun {_ _ _ _} => ((identity B).additive_left b).map_add }
  linear_left b := { map_smul := fun _ _ => ((identity B).linear_left b).map_smul _ _ }
  additive_right a :=
    { map_add := fun {_ _ _ _} => ((identity B).additive_right ((forgetOver B S).obj a)).map_add }
  linear_right a :=
    { map_smul := fun _ _ => ((identity B).linear_right ((forgetOver B S).obj a)).map_smul _ _ }
  isProdBraided := fun X X' Y Y' => by
    have h := (identity B).isProdBraided ((forgetOver B S).obj X) ((forgetOver B S).obj X') Y Y'
    refine Eq.trans (congrArg (μ (identity B).functor ((forgetOver B S).obj X, Y)
      ((forgetOver B S).obj X', Y') ≫ ·) (congrArg (identity B).functor.map ?_)) h
    refine Prod.ext ?_ rfl
    exact congrArg Iso.hom (X.property.2 ((forgetOver B S).obj X') X'.property.1)

variable [PreservesFiniteColimits S.ι]

/-- `B` as a bimodule over the objects of the centre over `S` and the objects of `S`, with the
half-braidings of the centre kept on the first factor. -/
def keepLeft : CentralBimodule.{w, v, max u v} k (Over B S) S.FullSubcategory where
  carrier := B
  functor := (underlyingIn B S).ι.prod (S.ι ⋙ DrinfeldCenter.ofBraided B.carrier) ⋙
    tensor (DrinfeldCenter B.carrier)
  preservesFiniteColimits_left c := by
    have : PreservesFiniteColimits (forgetOver B S ⋙ tensorRight c.obj) :=
      comp_preservesFiniteColimits _ _
    have : PreservesFiniteColimits ((Prod.sectL (Over B S) c ⋙ (underlyingIn B S).ι.prod
        (S.ι ⋙ DrinfeldCenter.ofBraided B.carrier) ⋙ tensor (DrinfeldCenter B.carrier)) ⋙
          DrinfeldCenter.forget B.carrier) :=
      preservesFiniteColimits_of_natIso (F := forgetOver B S ⋙ tensorRight c.obj)
        (NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
          change (forgetOver B S).map f ▷ c.obj ≫ 𝟙 _ =
            𝟙 _ ≫ ((forgetOver B S).map f ⊗ₘ 𝟙 c.obj)
          simp)
    exact DrinfeldCenter.preservesFiniteColimits_of_comp_forget _
  preservesFiniteColimits_right a := by
    have : PreservesFiniteColimits (S.ι ⋙ tensorLeft ((forgetOver B S).obj a)) :=
      comp_preservesFiniteColimits _ _
    have : PreservesFiniteColimits ((Prod.sectR a S.FullSubcategory ⋙ (underlyingIn B S).ι.prod
        (S.ι ⋙ DrinfeldCenter.ofBraided B.carrier) ⋙ tensor (DrinfeldCenter B.carrier)) ⋙
          DrinfeldCenter.forget B.carrier) :=
      preservesFiniteColimits_of_natIso (F := S.ι ⋙ tensorLeft ((forgetOver B S).obj a))
        (NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
          change (forgetOver B S).obj a ◁ f.hom ≫ 𝟙 _ =
            𝟙 _ ≫ (𝟙 ((forgetOver B S).obj a) ⊗ₘ f.hom)
          simp)
    exact DrinfeldCenter.preservesFiniteColimits_of_comp_forget _
  additive_left c :=
    { map_add := fun {_ _ f g} => by
        change (f.hom + g.hom) ⊗ₘ 𝟙 ((DrinfeldCenter.ofBraided B.carrier).obj c.obj) = _
        rw [MonoidalPreadditive.add_tensor]
        rfl }
  linear_left c :=
    { map_smul := fun f r => by
        change (r • f.hom) ⊗ₘ 𝟙 ((DrinfeldCenter.ofBraided B.carrier).obj c.obj) = _
        rw [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
          Linear.smul_comp, ← MonoidalCategory.tensorHom_def]
        rfl }
  additive_right a :=
    { map_add := fun {_ _ f g} => by
        change 𝟙 a.obj ⊗ₘ (DrinfeldCenter.ofBraided B.carrier).map (f.hom + g.hom) = _
        rw [Functor.map_add, MonoidalPreadditive.tensor_add]
        rfl }
  linear_right a :=
    { map_smul := fun f r => by
        change 𝟙 a.obj ⊗ₘ (DrinfeldCenter.ofBraided B.carrier).map (r • f.hom) = _
        rw [Functor.map_smul, MonoidalCategory.tensorHom_def, MonoidalLinear.whiskerLeft_smul,
          Linear.comp_smul, ← MonoidalCategory.tensorHom_def]
        rfl }
  isProdBraided := fun X X' Y Y' => by
    let hF : @Functor.Braided (Over B S) _ _ (reverseBraiding (Over B S)) _ _ _ _
        (underlyingIn B S).ι :=
      @Functor.Braided.mk (Over B S) _ _ (reverseBraiding (Over B S)) _ _ _ _ _
        (underlyingIn B S).monoidalι (fun a a' => by
          change 𝟙 _ ≫ (β_ a.obj a'.obj).hom = (β_ a.obj a'.obj).hom ≫ 𝟙 _
          simp)
    let hG : (S.ι ⋙ DrinfeldCenter.ofBraided B.carrier).Braided :=
      @Functor.Braided.mk _ _ _ _ _ _ _ _ _
        (Functor.Monoidal.instComp S.ι (DrinfeldCenter.ofBraided B.carrier)) (fun c c' => by
        refine DrinfeldCenter.hom_ext ?_
        change (𝟙 _ ≫ 𝟙 _) ≫ (β_ c.obj c'.obj).hom = (β_ c.obj c'.obj).hom ≫ 𝟙 _ ≫ 𝟙 _
        simp)
    refine @isProdBraided_prod_comp_tensor (DrinfeldCenter B.carrier) _ _ _ (Over B S) _ _
      (reverseBraiding (Over B S)) S.FullSubcategory _ _ _ (underlyingIn B S).ι
      (S.ι ⋙ DrinfeldCenter.ofBraided B.carrier) hF hG ?_ X X' Y Y'
    intro a c
    refine DrinfeldCenter.hom_ext ?_
    change (DrinfeldCenter.halfBraiding a.obj c.obj).hom ≫
      (β_ c.obj ((DrinfeldCenter.forget B.carrier).obj a.obj)).hom = 𝟙 _
    rw [a.property.2 c.obj c.property]
    exact Iso.inv_hom_id _

end Centre

section Closed

variable {k : Type w} [Field k] (B : LinearMonoidalCat.{w, v, max u v} k) [BraidedCategory B]
  [HasFiniteColimits B.carrier]

omit [BraidedCategory B] in
/-- The inclusion of a class of objects closed under finite colimits preserves them. -/
theorem preservesFiniteColimits_ι_of_isClosed (S : ObjectProperty B.carrier)
    (hS : ∀ (J : Type) [SmallCategory J] [FinCategory J], S.IsClosedUnderColimitsOfShape J) :
    PreservesFiniteColimits S.ι :=
  ⟨fun J _ _ => by
    have := hS J
    infer_instance⟩

/-- Where tensoring is right exact, the transparent objects are closed under finite colimits. -/
theorem isClosedUnderColimitsOfShape_mugerCenter
    [∀ X : B, PreservesFiniteColimits (tensorLeft X)] (J : Type) [SmallCategory J] [FinCategory J] :
    (mugerCenter B.carrier).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := fun Z ⟨p⟩ => fun Y hY => by
    refine (isColimitOfPreserves (tensorRight Y) p.isColimit).hom_ext fun j => ?_
    let g : p.diag.obj j ⟶ Z := p.ι.app j
    change g ▷ Y ≫ (β_ Z Y).hom ≫ (β_ Y Z).hom = g ▷ Y ≫ 𝟙 (Z ⊗ Y)
    rw [BraidedCategory.braiding_naturality_left_assoc,
      BraidedCategory.braiding_naturality_right, reassoc_of% (p.prop_diag_obj j Y hY),
      Category.comp_id]

/-- Where tensoring is right exact, the forgetful functor of the objects of the centre over a
class closed under finite colimits preserves them. -/
theorem preservesFiniteColimits_forgetOver (S : ObjectProperty B.carrier)
    (hS : ∀ (J : Type) [SmallCategory J] [FinCategory J], S.IsClosedUnderColimitsOfShape J)
    [∀ X : B, PreservesFiniteColimits (tensorLeft X)] :
    PreservesFiniteColimits (forgetOver B S) := by
  have := DrinfeldCenter.preservesFiniteColimits_forget (C := B.carrier)
  have hι : PreservesFiniteColimits (underlyingIn B S).ι := ⟨fun J _ _ => by
    have := hS J
    have : HasColimitsOfShape J (DrinfeldCenter B.carrier) :=
      ⟨fun K => DrinfeldCenter.hasColimit_of_forget K⟩
    have : (underlyingIn B S).IsClosedUnderColimitsOfShape J :=
      { colimitsOfShape_le := fun Z ⟨p⟩ => by
          have hp := isColimitOfPreserves (DrinfeldCenter.forget B.carrier) p.isColimit
          refine ⟨S.prop_of_isColimit hp fun j => (p.prop_diag_obj j).1, fun W hW => Iso.ext ?_⟩
          refine (isColimitOfPreserves (tensorRight W) hp).hom_ext fun j => ?_
          let f := (DrinfeldCenter.forget B.carrier).map (p.ι.app j)
          change f ▷ W ≫ (DrinfeldCenter.halfBraiding Z W).hom = f ▷ W ≫ (β_ W _).inv
          refine (DrinfeldCenter.halfBraiding_comm (p.ι.app j) W).trans ?_
          rw [(p.prop_diag_obj j).2 W hW]
          exact (BraidedCategory.braiding_inv_naturality_left f W).symm }
    infer_instance⟩
  exact comp_preservesFiniteColimits (underlyingIn B S).ι (DrinfeldCenter.forget B.carrier)

end Closed

end TensorCat.CentralBimodule
