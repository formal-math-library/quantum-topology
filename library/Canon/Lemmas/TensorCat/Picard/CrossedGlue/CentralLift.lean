/-
Extensions with a central structure and a given associated lift.
-/
import Canon.Lemmas.CategoryTheory.Monoidal.OfTensor
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.CentralExtension
import Canon.TensorCat.Picard.LiftedExtension

/-!
# The lift of an extension with a central structure

Let `L` be a monoidal functor `G → Aut^br(C)`. Isomorphisms `X ⊗ b ≅ L_g(b) ⊗ X`, for `X` of degree
`g` in an extension with a central structure, that are crossings of the objects of `C` and are
monoidal in `b` and multiplicative in `X`, identify the action of the crossed extension on `C`
with `L`.

* `TensorCat.GradedExtension.CentralStructure.LiftCompat κ L`: such isomorphisms.
* `TensorCat.GradedExtension.CentralStructure.LiftCompat.liftedExtension`: the extension with
  associated lift `L`.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w t

/-- Five composed morphisms followed by a sixth. -/
private theorem assoc₅ {A : Type*} [Category A] {P₀ P₁ P₂ P₃ P₄ P₅ P₆ : A} (f₁ : P₀ ⟶ P₁)
    (f₂ : P₁ ⟶ P₂) (f₃ : P₂ ⟶ P₃) (f₄ : P₃ ⟶ P₄) (f₅ : P₄ ⟶ P₅) (f₆ : P₅ ⟶ P₆) :
    (f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅) ≫ f₆ = f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ f₆ := by
  simp

/-- Whiskered composites absorbed one after the other. -/
private theorem whisker_chain {A : Type*} [Category A] [MonoidalCategory A] {U W P Q R S : A}
    (e : U ⟶ P ⊗ W) (p : P ⟶ Q) (q : Q ⟶ R) (r : R ⟶ S) (e₁ : U ⟶ Q ⊗ W) (e₂ : U ⟶ R ⊗ W)
    (h₁ : e ≫ p ▷ W = e₁) (h₂ : e₁ ≫ q ▷ W = e₂) :
    e ≫ (p ≫ q ≫ r) ▷ W = e₂ ≫ r ▷ W := by
  rw [← h₂, ← h₁]
  simp

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]
  {G : Type t} [Group G] {E : GradedExtension C G}

/-- The functor of an object of `Aut^br(C)` is monoidal. -/
@[implicit_reducible]
def autFunctorMonoidal (L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)) (g : G) :
    (autFunctor L g).Monoidal :=
  haveI := (L.obj ⟨g⟩).of.property.1.1
  haveI := (L.obj ⟨g⟩).of.property.1.2
  Functor.Monoidal.ofLaxMonoidal _

namespace GradedExtension.CentralStructure

open Grading Grading.Crossing

variable (κ : E.CentralStructure)

/-- The functor of `g` on the centre with its monoidal structure. -/
local instance (a : ∀ g, Anchor k E.grading g) (cr : ∀ (g : G) (A : E.grading.GCentre),
    Crossing E.grading g A) (g : G) : (Crossing.functor a cr g).Monoidal :=
  Crossing.monoidal a cr g

/-- The tensor structure of the inclusion followed by that of `L_g`. -/
abbrev inclAutμ (L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)) (g : G)
    (b b' : C.carrier) :
    E.incl.obj ((autFunctor L g).obj b) ⊗ E.incl.obj ((autFunctor L g).obj b') ⟶
      E.incl.obj ((autFunctor L g).obj (b ⊗ b')) :=
  μ E.incl _ _ ≫ E.incl.map (μ (autFunctor L g) b b')

/-- Isomorphisms `X ⊗ b ≅ L_g(b) ⊗ X` for `X` of degree `g` that identify the action on `C`
with `L`. -/
structure LiftCompat (L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)) where
  /-- The isomorphism. -/
  iso (g : G) (b : C.carrier) (X : E.total.carrier) (hX : E.grading.component g X) :
    X ⊗ E.incl.obj b ≅ E.incl.obj ((autFunctor L g).obj b) ⊗ X
  /-- It is natural in `X`. -/
  natural (g : G) (b : C.carrier) {X X' : E.total.carrier} (hX : E.grading.component g X)
      (hX' : E.grading.component g X') (f : X ⟶ X') :
    f ▷ E.incl.obj b ≫ (iso g b X' hX').hom =
      (iso g b X hX).hom ≫ E.incl.obj ((autFunctor L g).obj b) ◁ f
  /-- It is natural in `b`. -/
  natural_obj (g : G) {b b' : C.carrier} (f : b ⟶ b') (X : E.total.carrier)
      (hX : E.grading.component g X) :
    X ◁ E.incl.map f ≫ (iso g b' X hX).hom =
      (iso g b X hX).hom ≫ E.incl.map ((autFunctor L g).map f) ▷ X
  /-- At `X ⊗ U`, for `U` of degree one. -/
  tensor_right (g : G) (b : C.carrier) (X U : E.total.carrier) (hX : E.grading.component g X)
      (hU : E.grading.component 1 U) (h : E.grading.component g (X ⊗ U)) :
    (iso g b (X ⊗ U) h).hom = (α_ X U (E.incl.obj b)).hom ≫
      X ◁ ((κ.σ (E.incl.obj b)).β U hU).inv ≫ (α_ X (E.incl.obj b) U).inv ≫
        (iso g b X hX).hom ▷ U ≫ (α_ (E.incl.obj ((autFunctor L g).obj b)) X U).hom
  /-- At `U ⊗ X`, for `U` of degree one. -/
  tensor_left (g : G) (b : C.carrier) (U X : E.total.carrier) (hU : E.grading.component 1 U)
      (hX : E.grading.component g X) (h : E.grading.component g (U ⊗ X)) :
    (iso g b (U ⊗ X) h).hom = (α_ U X (E.incl.obj b)).hom ≫ U ◁ (iso g b X hX).hom ≫
      (α_ U (E.incl.obj ((autFunctor L g).obj b)) X).inv ≫
        ((κ.σ (E.incl.obj ((autFunctor L g).obj b))).β U hU).inv ▷ X ≫
          (α_ (E.incl.obj ((autFunctor L g).obj b)) U X).hom
  /-- It is monoidal in `b`. -/
  monoidal (g : G) (b b' : C.carrier) (X : E.total.carrier) (hX : E.grading.component g X) :
    (tensorE (iso g b X hX) (iso g b' X hX)).hom ≫ inclAutμ L g b b' ▷ X =
      X ◁ μ E.incl b b' ≫ (iso g (b ⊗ b') X hX).hom
  /-- It is multiplicative in `X`, through the tensorators of `L`. -/
  multiplicative (g h : G) (b : C.carrier) (X Y : E.total.carrier)
      (hX : E.grading.component g X) (hY : E.grading.component h Y)
      (hXY : E.grading.component (g * h) (X ⊗ Y)) :
    (α_ X Y (E.incl.obj b)).hom ≫ X ◁ (iso h b Y hY).hom ≫
        (α_ X (E.incl.obj ((autFunctor L h).obj b)) Y).inv ≫
          (iso g ((autFunctor L h).obj b) X hX).hom ▷ Y ≫
            (α_ (E.incl.obj ((autFunctor L g).obj ((autFunctor L h).obj b))) X Y).hom ≫
              E.incl.map (autTensorator L (rfl : g * h = g * h) b) ▷ (X ⊗ Y) =
      (iso (g * h) b (X ⊗ Y) hXY).hom

namespace LiftCompat

variable {κ} {L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)}
  (Θ : κ.LiftCompat L)

/-- The crossing of an object of `C`. -/
def crossing (g : G) (b : C.carrier) :
    Crossing E.grading g (κ.toGCentre.obj (E.incl.obj b)) where
  pt := κ.toGCentre.obj (E.incl.obj ((autFunctor L g).obj b))
  e := Θ.iso g b
  natural hX hX' f := Θ.natural g b hX hX' f
  tensor_right X U hX hU h := Θ.tensor_right g b X U hX hU h
  tensor_left U X hU hX h := Θ.tensor_left g b U X hU hX h

theorem isOver_crossing_map (g : G) {b b' : C.carrier} (f : b ⟶ b') :
    (Θ.crossing g b).IsOver (Θ.crossing g b') (κ.toGCentre.map (E.incl.map f))
      (κ.toGCentre.map (E.incl.map ((autFunctor L g).map f))) :=
  fun X hX => (Θ.natural_obj g f X hX).symm

/-- The tensor product in the relative centre of two objects of `C`. -/
def inclμ (b b' : C.carrier) :
    κ.toGCentre.obj (E.incl.obj b) ⊗ κ.toGCentre.obj (E.incl.obj b') ⟶
      κ.toGCentre.obj (E.incl.obj (b ⊗ b')) :=
  μ κ.toGCentre _ _ ≫ κ.toGCentre.map (μ E.incl b b')

theorem inclμ_f (b b' : C.carrier) : (inclμ (κ := κ) b b').f = μ E.incl b b' := by
  refine (GCentre.comp_f _ _).trans ?_
  exact Category.id_comp _

theorem isOver_crossing_tensor (g : G) (b b' : C.carrier) :
    ((Θ.crossing g b).tensor (Θ.crossing g b')).IsOver (Θ.crossing g (b ⊗ b')) (inclμ b b')
      (μ κ.toGCentre _ _ ≫ κ.toGCentre.map (inclAutμ L g b b')) := fun X hX => by
  rw [inclμ_f]
  refine Eq.trans (congrArg (fun u => _ ≫ u ▷ X) ?_) (Θ.monoidal g b b' X hX)
  exact (GCentre.comp_f _ _).trans (Category.id_comp _)

variable (a : ∀ g, Anchor k E.grading g) [IsIdempotentComplete E.total.carrier]

/-- The translation of an object of `C` is that of `L`, in the relative centre. -/
def crossingIso (g : G) (b : C.carrier) :
    (Crossing.ofAnchor (a g) (κ.toGCentre.obj (E.incl.obj b))).pt ≅
      κ.toGCentre.obj (E.incl.obj ((autFunctor L g).obj b)) :=
  Crossing.liftIso (a g) (Crossing.ofAnchor (a g) _) (Θ.crossing g b) (Iso.refl _)

theorem isOver_crossingIso (g : G) (b : C.carrier) :
    (Crossing.ofAnchor (a g) (κ.toGCentre.obj (E.incl.obj b))).IsOver (Θ.crossing g b) (𝟙 _)
      (Θ.crossingIso a g b).hom :=
  isOver_lift (a g) _ _ _

/-- The action on `C` is `L`. -/
def liftIso (g : G) :
    (κ.crossedExtension a).emb ⋙ (κ.crossedExtension a).total.crossed.translateComponent g ≅
      autFunctor L g ⋙ (κ.crossedExtension a).emb :=
  NatIso.ofComponents
    (fun b => (E.grading.component 1).isoMk
      ((GCentre.forget E.grading).mapIso (Θ.crossingIso a g b)))
    fun {b b'} f => ObjectProperty.hom_ext _ <| by
      have h₁ := (isOver_map a (fun g A => Crossing.ofAnchor (a g) A) g
        (κ.toGCentre.map (E.incl.map f))).comp (Θ.isOver_crossingIso a g b')
      have h₂ := (Θ.isOver_crossingIso a g b).comp (Θ.isOver_crossing_map g f)
      simp only [Category.id_comp, Category.comp_id] at h₁ h₂
      exact congrArg RelativeCenter.Hom.f (h₁.unique (a g) h₂)

/-- The identification with `L` respects the tensor structures. -/
theorem liftIso_tensor (g : G) (b b' : C.carrier) :
    μ ((κ.crossedExtension a).emb ⋙ (κ.crossedExtension a).total.crossed.translateComponent g)
        b b' ≫ (Θ.liftIso a g).hom.app (b ⊗ b') =
      ((Θ.liftIso a g).hom.app b ⊗ₘ (Θ.liftIso a g).hom.app b') ≫
        μ (autFunctor L g ⋙ (κ.crossedExtension a).emb) b b' := by
  let cr : ∀ (g : G) (A : E.grading.GCentre), Crossing E.grading g A :=
    fun g A => Crossing.ofAnchor (a g) A
  have h₁ := ((isOver_μIso a cr g _ _).comp (isOver_map a cr g (inclμ (κ := κ) b b'))).comp
    (Θ.isOver_crossingIso a g (b ⊗ b'))
  have h₂ := ((Θ.isOver_crossingIso a g b).tensor (Θ.isOver_crossingIso a g b')).comp
    (Θ.isOver_crossing_tensor g b b')
  simp only [Category.id_comp, Category.comp_id, id_tensorHom_id] at h₁ h₂
  have key := congrArg RelativeCenter.Hom.f (h₁.unique (a g) h₂)
  refine ObjectProperty.hom_ext _ ?_
  rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ]
  change (μ ((κ.crossed a).action.F g) (E.incl.obj b) (E.incl.obj b') ≫
      ((κ.crossed a).action.F g).map (μ E.ι b b').hom) ≫ (Θ.crossingIso a g (b ⊗ b')).hom.f =
    ((Θ.crossingIso a g b).hom.f ⊗ₘ (Θ.crossingIso a g b').hom.f) ≫
      (μ E.ι _ _).hom ≫ (E.ι.map (μ (autFunctor L g) b b')).hom
  have hι : ∀ x y : C.carrier, μ E.incl x y = (μ E.ι x y).hom := fun x y => by
    rw [Functor.LaxMonoidal.comp_μ]
    exact Category.id_comp _
  refine Eq.trans ?_ (key.trans ?_)
  · refine congrArg (· ≫ (Θ.crossingIso a g (b ⊗ b')).hom.f) ?_
    change _ = _ ≫ ((Crossing.functor a cr g).map (μ κ.toGCentre (E.incl.obj b) (E.incl.obj b') ≫
      κ.toGCentre.map (μ E.incl b b'))).f
    rw [hι]
    change μ (κ.toGCentre ⋙ Crossing.functor a cr g ⋙ GCentre.forget E.grading) _ _ ≫ _ = _
    rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ]
    refine Eq.trans ?_ (congrArg (fun u => _ ≫ RelativeCenter.Hom.f u)
      ((Crossing.functor a cr g).map_comp _ _)).symm
    refine (Category.assoc _ _ _).trans (congrArg₂ (· ≫ ·) (Category.id_comp _) ?_)
    exact (GCentre.comp_f _ _).symm
  · refine congrArg (((Θ.crossingIso a g b).hom.f ⊗ₘ (Θ.crossingIso a g b').hom.f) ≫ ·) ?_
    refine (GCentre.comp_f _ _).trans ((Category.id_comp _).trans ?_)
    rw [← hι]
    rfl

/-- The identification with `L` is monoidal. -/
theorem liftIso_isMonoidal (g : G) : NatTrans.IsMonoidal (Θ.liftIso a g).hom where
  unit :=
    letI := autFunctorMonoidal L g
    unitCompatible_of_tensor _ _ (Θ.liftIso a g) (Θ.liftIso_tensor a g)
  tensor := Θ.liftIso_tensor a g

/-- The identification with `L` carries the composition isomorphisms to the tensorators. -/
theorem liftIso_γ (g h : G) (b : C.carrier) :
    ((κ.crossed a).action.γ g h).hom.app (E.incl.obj b) ≫ (Θ.crossingIso a (g * h) b).hom.f =
      ((κ.crossed a).action.F g).map (Θ.crossingIso a h b).hom.f ≫
        (Θ.crossingIso a g ((autFunctor L h).obj b)).hom.f ≫
          E.incl.map (autTensorator L (rfl : g * h = g * h) b) := by
  let cr : ∀ (g : G) (A : E.grading.GCentre), Crossing E.grading g A :=
    fun g A => Crossing.ofAnchor (a g) A
  let ℓ := Θ.crossingIso a h b
  let t := κ.toGCentre.map (E.incl.map (autTensorator L (rfl : g * h = g * h) b))
  have key : (compObjIso a cr g h (κ.toGCentre.obj (E.incl.obj b))).hom ≫
      (Θ.crossingIso a (g * h) b).hom =
      (Crossing.functor a cr g).map ℓ.hom ≫
        (Θ.crossingIso a g ((autFunctor L h).obj b)).hom ≫ t := by
    refine (IsOver.unique (a (g * h))
      (c := comp (cr h (κ.toGCentre.obj (E.incl.obj b))) (cr g _) (a g))
      (c' := Θ.crossing (g * h) b) (f := 𝟙 _) ?_ ?_)
    · have h₀ := (isOver_compObjIso a cr g h _).comp (Θ.isOver_crossingIso a (g * h) b)
      rw [Category.id_comp] at h₀
      exact h₀
    · refine isOver_of_tensor (a g) fun W₁ W₂ h₁ h₂ h12 => ?_
      rw [comp_e_tensor _ _ _ W₁ W₂ h₁ h₂]
      have e₁ := (pairE_comp_hom (Θ.isOver_crossingIso a h b) (isOver_map a cr g ℓ.hom)
        W₁ W₂ h₁ h₂).trans
          (whiskerLeft_id_f_comp (W₁ ⊗ W₂) (κ.toGCentre.obj (E.incl.obj b)) _)
      have e₂ := (pairE_comp_hom (isOver_id (Θ.crossing h b))
        (Θ.isOver_crossingIso a g ((autFunctor L h).obj b)) W₁ W₂ h₁ h₂).trans
          (whiskerLeft_id_f_comp (W₁ ⊗ W₂) (κ.toGCentre.obj (E.incl.obj b)) _)
      refine (whisker_chain _ _ _ _ _ _ e₁ e₂).trans ?_
      refine Eq.trans ?_ ((Θ.multiplicative g h b W₁ W₂ h₁ h₂ h12).trans
        (whiskerLeft_id_f_comp (W₁ ⊗ W₂) (κ.toGCentre.obj (E.incl.obj b)) _).symm)
      exact (congrArg (· ≫ _) (pairE_hom (Θ.crossing h b)
        (Θ.crossing g ((autFunctor L h).obj b)) W₁ W₂ h₁ h₂)).trans (assoc₅ _ _ _ _ _ _)
  change ((Crossing.functor a cr g).map ((κ.sectionIso a cr h).hom.app (E.incl.obj b)) ≫
        (compObjIso a cr g h (κ.toGCentre.obj (E.incl.obj b))).hom).f ≫ _ =
      ((Crossing.functor a cr g).map (κ.toGCentre.map ℓ.hom.f)).f ≫ _
  have hz : κ.toGCentre.map ℓ.hom.f =
      (κ.sectionIso a cr h).hom.app (E.incl.obj b) ≫ ℓ.hom :=
    GCentre.hom_ext (Category.id_comp _).symm
  refine (GCentre.comp_f _ _).symm.trans (Eq.trans (congrArg RelativeCenter.Hom.f ?_)
    ((GCentre.comp_f _ _).trans (congrArg (_ ≫ ·) (GCentre.comp_f _ t))))
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) key).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  exact ((congrArg (Crossing.functor a cr g).map hz).trans
    ((Crossing.functor a cr g).map_comp _ _)).symm

/-- **The crossed extension of a compatible central structure has associated lift `L`.** -/
def liftedExtension : LiftedExtension L where
  extension := κ.crossedExtension a
  liftIso := Θ.liftIso a
  liftIso_monoidal := Θ.liftIso_isMonoidal a
  liftIso_γ := Θ.liftIso_γ a

end LiftCompat

end GradedExtension.CentralStructure

end TensorCat

end
