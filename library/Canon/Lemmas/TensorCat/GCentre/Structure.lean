import Canon.Lemmas.TensorCat.GCentre.Action
import Canon.Lemmas.TensorCat.GCentre.Grading
import Canon.TensorCat.GCentre.Structure

/-!
# The canonical braided crossed structure on the `G`-centre

* `Grading.Crossing.braiding`: the crossed braiding, the isomorphism of the crossing at a
  homogeneous object.
* `Grading.Crossing.structure'`: the braided `G`-crossed structure on the `G`-centre.
* `Grading.Crossing.isGCentreStructure`: it is the canonical one.
-/

universe w w' v u

noncomputable section

namespace TensorCat.Grading.Crossing

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  {γ : Grading G C}

/-- The isomorphism of a crossing at a homogeneous object commutes with the half-braidings. -/
theorem e_comm {g : G} {Y : γ.GCentre} (c : Crossing γ g Y) (X : γ.GCentre)
    (hX : γ.component g X.1) (U : C) (hU : γ.component 1 U) :
    (c.e X.1 hX).hom ▷ U ≫ ((c.pt ⊗ X).2.β U hU).hom =
      ((X ⊗ Y).2.β U hU).hom ≫ U ◁ (c.e X.1 hX).hom := by
  have hUX : γ.component g (U ⊗ X.1) := by simpa using γ.tensor_mem hU hX
  have hXU : γ.component g (X.1 ⊗ U) := by simpa using γ.tensor_mem hX hU
  have key : U ◁ (c.e X.1 hX).hom ≫ ((α_ U c.pt.1 X.1).inv ≫ (c.pt.2.β U hU).inv ▷ X.1 ≫
      (α_ c.pt.1 U X.1).hom ≫ c.pt.1 ◁ (X.2.β U hU).inv ≫ (α_ c.pt.1 X.1 U).inv) =
      ((α_ U X.1 Y.1).inv ≫ (X.2.β U hU).inv ▷ Y.1 ≫ (α_ X.1 U Y.1).hom ≫
        X.1 ◁ (Y.2.β U hU).inv ≫ (α_ X.1 Y.1 U).inv) ≫ (c.e X.1 hX).hom ▷ U := by
    calc
      _ = (α_ U X.1 Y.1).inv ≫ ((c.e (U ⊗ X.1) hUX).hom ≫ c.pt.1 ◁ (X.2.β U hU).inv) ≫
          (α_ c.pt.1 X.1 U).inv := by
        rw [c.tensor_left U X.1 hU hX hUX]; monoidal
      _ = (α_ U X.1 Y.1).inv ≫ ((X.2.β U hU).inv ▷ Y.1 ≫ (c.e (X.1 ⊗ U) hXU).hom) ≫
          (α_ c.pt.1 X.1 U).inv := by
        rw [c.natural hUX hXU]
      _ = _ := by
        rw [c.tensor_right X.1 U hX hU hXU]; monoidal
  have h : U ◁ (c.e X.1 hX).hom ≫ ((c.pt ⊗ X).2.β U hU).inv =
      ((X ⊗ Y).2.β U hU).inv ≫ (c.e X.1 hX).hom ▷ U := by
    rw [GCentre.tensor_inv, GCentre.tensor_inv]
    exact key
  refine (cancel_epi ((X ⊗ Y).2.β U hU).inv).1 ?_
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h.symm)).trans ?_
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Iso.inv_hom_id _))).trans ?_
  exact (Category.comp_id _).trans (((Category.id_comp _).symm.trans
    (congrArg (· ≫ _) (Iso.inv_hom_id _).symm)).trans (Category.assoc _ _ _))

/-- The crossed braiding of the `G`-centre: the isomorphism of a crossing at a homogeneous
object. -/
def braiding {g : G} {Y : γ.GCentre} (c : Crossing γ g Y) (X : γ.GCentre)
    (hX : γ.component g X.1) : X ⊗ Y ≅ c.pt ⊗ X :=
  RelativeCenter.isoMk (c.e X.1 hX) fun U hU => e_comm c X hX U hU

/-- The underlying morphism of the crossed braiding. -/
theorem braiding_hom_f {g : G} {Y : γ.GCentre} (c : Crossing γ g Y) (X : γ.GCentre)
    (hX : γ.component g X.1) : (braiding c X hX).hom.f = (c.e X.1 hX).hom :=
  rfl

/-- Whiskering the underlying morphism of an identity does nothing. -/
theorem whiskerLeft_id_f_comp (W : C) (A : γ.GCentre) {Q : C} (f : W ⊗ A.1 ⟶ Q) :
    W ◁ (𝟙 A : A ⟶ A).f ≫ f = f := by
  rw [GCentre.id_f, MonoidalCategory.whiskerLeft_id, Category.id_comp]

variable [MonoidalPreadditive C] {k : Type w} [Field k] [Linear k C] [MonoidalLinear k C]
  (a : ∀ g, Anchor k γ g) (cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A)

/-- The crossings at a tensor product, followed by the inverse tensor comparison. -/
theorem e_δ (g : G) (W : C) (hW : γ.component g W) (A B : γ.GCentre) :
    ((cr g (A ⊗ B)).e W hW).hom ≫ (μIso a cr g A B).inv.f ▷ W =
      (tensorE ((cr g A).e W hW) ((cr g B).e W hW)).hom := by
  have h := (IsOver.inv (f := Iso.refl (A ⊗ B)) (isOver_μIso a cr g A B)) W hW
  exact h.trans (whiskerLeft_id_f_comp W (A ⊗ B) _)

/-- The crossing at a tensor product, followed by the inverse composition isomorphism. -/
theorem e_compInv (g h : G) (W₁ W₂ : C) (h₁ : γ.component g W₁) (h₂ : γ.component h W₂)
    (h12 : γ.component (g * h) (W₁ ⊗ W₂)) (A : γ.GCentre) :
    ((cr (g * h) A).e (W₁ ⊗ W₂) h12).hom ≫ (compObjIso a cr g h A).inv.f ▷ (W₁ ⊗ W₂) =
      (pairE (cr h A) (cr g _) W₁ W₂ h₁ h₂).hom := by
  have H := (IsOver.inv (f := Iso.refl A) (isOver_compObjIso a cr g h A)) (W₁ ⊗ W₂) h12
  exact (H.trans (whiskerLeft_id_f_comp (W₁ ⊗ W₂) A _)).trans
    (comp_e_tensor (cr h A) (cr g _) (a g) W₁ W₂ h₁ h₂ h12)

omit [MonoidalPreadditive C] in
/-- The two ways of crossing a tensor product by an element agree. -/
theorem crossing_exchange {g h g' g'' : G} {X Y : γ.GCentre} (cX : Crossing γ g X)
    {c₁ : Crossing γ h Y} {c₂ : Crossing γ g c₁.pt} {c₁' : Crossing γ g Y}
    {c₂' : Crossing γ g' c₁'.pt} (d : Crossing γ g'' Y) (θ : c₂.pt.1 ⟶ d.pt.1)
    (θ' : c₂'.pt.1 ⟶ d.pt.1) (V : C) (hV : γ.component g V) (hX : γ.component h X.1)
    (hT : γ.component g' cX.pt.1) (hl : γ.component g'' (V ⊗ X.1))
    (hr : γ.component g'' (cX.pt.1 ⊗ V))
    (H : (pairE c₁ c₂ V X.1 hV hX).hom ≫ θ ▷ (V ⊗ X.1) = (d.e _ hl).hom)
    (H' : (pairE c₁' c₂' cX.pt.1 V hT hV).hom ≫ θ' ▷ (cX.pt.1 ⊗ V) = (d.e _ hr).hom) :
    V ◁ (c₁.e X.1 hX).hom ≫ (tensorE (c₂.e V hV) (cX.e V hV)).hom ≫ θ ▷ cX.pt.1 ▷ V =
      (tensorE (cX.e V hV) (c₁'.e V hV)).hom ≫ (c₂'.e cX.pt.1 hT).hom ▷ V ≫
        θ' ▷ cX.pt.1 ▷ V := by
  simp only [tensorE_hom]
  simp only [pairE_hom] at H H'
  calc
    _ = 𝟙 _ ⊗≫ V ◁ (c₁.e X.1 hX).hom ⊗≫ (c₂.e V hV).hom ▷ X.1 ⊗≫
        (c₂.pt.1 ◁ (cX.e V hV).hom ≫ θ ▷ (cX.pt.1 ⊗ V)) ⊗≫ 𝟙 _ := by monoidal
    _ = (α_ V X.1 Y.1).inv ≫ (((α_ V X.1 Y.1).hom ≫ V ◁ (c₁.e X.1 hX).hom ≫
          (α_ V c₁.pt.1 X.1).inv ≫ (c₂.e V hV).hom ▷ X.1 ≫ (α_ c₂.pt.1 V X.1).hom) ≫
            θ ▷ (V ⊗ X.1)) ≫ d.pt.1 ◁ (cX.e V hV).hom ≫ (α_ d.pt.1 cX.pt.1 V).inv := by
      rw [whisker_exchange θ]; monoidal
    _ = (α_ V X.1 Y.1).inv ≫ ((cX.e V hV).hom ▷ Y.1 ≫ (d.e _ hr).hom) ≫
          (α_ d.pt.1 cX.pt.1 V).inv := by
      rw [H, d.natural hl hr]; monoidal
    _ = _ := by
      rw [← H']; monoidal

/-- The canonical braided `G`-crossed structure on the `G`-centre. -/
def structure' [IsIdempotentComplete C] : BraidedGCrossed k G γ.GCentre where
  grading := GCentre.grading γ
  action := action a cr
  braiding g X hX Y := braiding (cr g Y) X hX
  map_add g {X Y} f f' :=
    (((isOver_map a cr g f).add (isOver_map a cr g f')).eq_lift (a g)).symm
  map_smul g r {X Y} f := (((isOver_map a cr g f).smul r).eq_lift (a g)).symm
  map_component g h X hX := (a g).component_of_iso hX ((cr g X).e (a g).V (a g).mem)
  braiding_naturality_left g {X X'} hX hX' f Y :=
    GCentre.hom_ext ((cr g Y).natural hX hX' f.f)
  braiding_naturality_right g X hX {Y Y'} f :=
    GCentre.hom_ext ((isOver_map a cr g f) X.1 hX).symm
  hexagon_forward g X hX Y Z := by
    refine GCentre.hom_ext ?_
    change (α_ X.1 Y.1 Z.1).hom ≫ ((cr g (Y ⊗ Z)).e X.1 hX).hom ≫
        (μIso a cr g Y Z).inv.f ▷ X.1 ≫ (α_ (cr g Y).pt.1 (cr g Z).pt.1 X.1).hom =
      ((cr g Y).e X.1 hX).hom ▷ Z.1 ≫ (α_ (cr g Y).pt.1 X.1 Z.1).hom ≫
        (cr g Y).pt.1 ◁ ((cr g Z).e X.1 hX).hom
    refine (congrArg ((α_ X.1 Y.1 Z.1).hom ≫ ·) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (α_ (cr g Y).pt.1 (cr g Z).pt.1 X.1).hom) (e_δ a cr g X.1 hX Y Z)))).trans ?_
    simp only [tensorE_hom]
    monoidal
  hexagon_reverse g h X Y hX hY Z := by
    refine GCentre.hom_ext ?_
    change (α_ X.1 Y.1 Z.1).inv ≫ ((cr (g * h) Z).e (X.1 ⊗ Y.1) _).hom ≫
        (compObjIso a cr g h Z).inv.f ▷ (X.1 ⊗ Y.1) ≫
          (α_ (cr g (cr h Z).pt).pt.1 X.1 Y.1).inv =
      X.1 ◁ ((cr h Z).e Y.1 hY).hom ≫ (α_ X.1 (cr h Z).pt.1 Y.1).inv ≫
        ((cr g (cr h Z).pt).e X.1 hX).hom ▷ Y.1
    refine (congrArg ((α_ X.1 Y.1 Z.1).inv ≫ ·) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (α_ (cr g (cr h Z).pt).pt.1 X.1 Y.1).inv)
        (e_compInv a cr g h X.1 Y.1 hX hY (γ.tensor_mem hX hY) Z)))).trans ?_
    change (α_ X.1 Y.1 Z.1).inv ≫ ((α_ X.1 Y.1 Z.1).hom ≫ X.1 ◁ ((cr h Z).e Y.1 hY).hom ≫
      (α_ X.1 (cr h Z).pt.1 Y.1).inv ≫ ((cr g (cr h Z).pt).e X.1 hX).hom ▷ Y.1 ≫
        (α_ (cr g (cr h Z).pt).pt.1 X.1 Y.1).hom) ≫
          (α_ (cr g (cr h Z).pt).pt.1 X.1 Y.1).inv = _
    monoidal
  braiding_action g h X hX Y := by
    refine GCentre.hom_ext ((a g).eq_of_whiskerRight ?_)
    have hT : γ.component (g * h * g⁻¹) (cr g X).pt.1 :=
      (a g).component_of_iso hX ((cr g X).e (a g).V (a g).mem)
    have hl : γ.component (g * h) ((a g).V ⊗ X.1) := γ.tensor_mem (a g).mem hX
    have hr' : γ.component (g * h * g⁻¹ * g) ((cr g X).pt.1 ⊗ (a g).V) :=
      γ.tensor_mem hT (a g).mem
    have hr : γ.component (g * h) ((cr g X).pt.1 ⊗ (a g).V) := by simpa using hr'
    let θ' : (cr (g * h * g⁻¹) (cr g Y).pt).pt ⟶ (cr (g * h) Y).pt :=
      (compObjIso a cr (g * h * g⁻¹) g Y).hom ≫
        eqToHom (congrArg (fun m => (cr m Y).pt) (inv_mul_cancel_right (g * h) g))
    have H : (pairE (cr h Y) (cr g _) (a g).V X.1 (a g).mem hX).hom ≫
        (compObjIso a cr g h Y).hom.f ▷ ((a g).V ⊗ X.1) = ((cr (g * h) Y).e _ hl).hom := by
      rw [← comp_e_tensor (cr h Y) (cr g _) (a g) _ _ (a g).mem hX hl]
      exact (isOver_compObjIso a cr g h Y _ hl).trans (whiskerLeft_id_f_comp _ Y _)
    have H' : (pairE (cr g Y) (cr (g * h * g⁻¹) _) (cr g X).pt.1 (a g).V hT (a g).mem).hom ≫
        θ'.f ▷ ((cr g X).pt.1 ⊗ (a g).V) = ((cr (g * h) Y).e _ hr).hom := by
      rw [← comp_e_tensor (cr g Y) (cr (g * h * g⁻¹) _) (a (g * h * g⁻¹)) _ _ hT (a g).mem hr']
      have h1 := isOver_compObjIso a cr (g * h * g⁻¹) g Y _ hr'
      have h2 := isOver_congr (inv_mul_cancel_right (g * h) g) (fun m => cr m Y) _ hr
      change _ ≫ ((compObjIso a cr (g * h * g⁻¹) g Y).hom.f ≫ (eqToHom (congrArg
        (fun m => (cr m Y).pt) (inv_mul_cancel_right (g * h) g))).f) ▷ _ = _
      refine (congrArg (_ ≫ ·) (comp_whiskerRight _ _ _)).trans ?_
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h1)).trans ?_
      refine (congrArg (· ≫ _) (whiskerLeft_id_f_comp _ Y _)).trans ?_
      exact h2.trans (whiskerLeft_id_f_comp _ Y _)
    have key := crossing_exchange (cr g X) (cr (g * h) Y) (compObjIso a cr g h Y).hom.f θ'.f
      (a g).V (a g).mem hX hT hl hr H H'
    refine (cancel_epi ((cr g (X ⊗ Y)).e (a g).V (a g).mem).hom).1 ?_
    have h1 := isOver_map a cr g (braiding (cr h Y) X hX).hom (a g).V (a g).mem
    have h2 := e_δ a cr g (a g).V (a g).mem ((cr h Y).pt) X
    have h3 := e_δ a cr g (a g).V (a g).mem X Y
    simp only [GCentre.comp_f, comp_whiskerRight]
    refine Eq.trans ?_ (Eq.trans key ?_)
    · refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h1)).trans ?_
      refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h2)
    · refine Eq.trans (congrArg (· ≫ _) h3.symm) ((Category.assoc _ _ _).trans ?_)
      refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
      exact (congrArg (· ▷ (a g).V) (comp_whiskerRight _ _ _)).trans (comp_whiskerRight _ _ _)

/-- The structure is the canonical one of the `G`-centre. -/
theorem isGCentreStructure [IsIdempotentComplete C] :
    γ.IsGCentreStructure (structure' a cr) := by
  refine ⟨fun g A => Iff.rfl, fun g V hV A => (cr g A).e V hV, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun g V V' hV hV' f A => (cr g A).natural hV hV' f
  · exact fun g V hV A B f => ((isOver_map a cr g f) V hV).symm
  · exact fun g B hB hB' A => rfl
  · intro V hV A
    exact ((isOver_unitIso a cr A) V hV).trans (whiskerLeft_id_f_comp V A _)
  · intro g V hV A B
    refine (congrArg ((α_ V A.1 B.1).hom ≫ ·) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (α_ (cr g A).pt.1 (cr g B).pt.1 V).hom) (e_δ a cr g V hV A B)))).trans ?_
    change _ = ((cr g A).e V hV).hom ▷ B.1 ≫ (α_ (cr g A).pt.1 V B.1).hom ≫
      (cr g A).pt.1 ◁ ((cr g B).e V hV).hom
    simp only [tensorE_hom]
    monoidal
  · intro g h V W hV hW A
    refine (congrArg ((α_ V W A.1).inv ≫ ·) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (α_ (cr g (cr h A).pt).pt.1 V W).inv)
        (e_compInv a cr g h V W hV hW (γ.tensor_mem hV hW) A)))).trans ?_
    change _ = V ◁ ((cr h A).e W hW).hom ≫ (α_ V (cr h A).pt.1 W).inv ≫
      ((cr g (cr h A).pt).e V hV).hom ▷ W
    simp only [pairE_hom]
    monoidal

end TensorCat.Grading.Crossing
