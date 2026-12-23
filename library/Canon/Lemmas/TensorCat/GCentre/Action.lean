import Canon.Lemmas.TensorCat.GCentre.CrossingComp
import Canon.Lemmas.TensorCat.GroupAction

/-!
# The action of the group on the `G`-centre

Given an anchor and crossings of all objects in every degree, sending an object to its crossed
object is an action of the group on the `G`-centre by monoidal autoequivalences
(`Grading.Crossing.action`).  All its isomorphisms lie over identities.
-/

universe w w' v u

noncomputable section

namespace TensorCat.Grading.Crossing

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  {γ : Grading G C}

/-- A morphism over another at a tensor product of a crossing composed with a second one. -/
theorem pairE_comp_hom {g h : G} {A B : γ.GCentre} {c : Crossing γ h A} {d : Crossing γ h B}
    {c' : Crossing γ g c.pt} {d' : Crossing γ g d.pt} {f : A ⟶ B} {m : c.pt ⟶ d.pt}
    {m' : c'.pt ⟶ d'.pt} (H : c.IsOver d f m) (H' : c'.IsOver d' m m') (W₁ W₂ : C)
    (h₁ : γ.component g W₁) (h₂ : γ.component h W₂) :
    (pairE c c' W₁ W₂ h₁ h₂).hom ≫ m'.f ▷ (W₁ ⊗ W₂) =
      (W₁ ⊗ W₂) ◁ f.f ≫ (pairE d d' W₁ W₂ h₁ h₂).hom := by
  simp only [pairE_hom]
  calc
    _ = 𝟙 _ ⊗≫ W₁ ◁ (c.e W₂ h₂).hom ⊗≫ ((c'.e W₁ h₁).hom ≫ m'.f ▷ W₁) ▷ W₂ ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ W₁ ◁ ((c.e W₂ h₂).hom ≫ m.f ▷ W₂) ⊗≫ (d'.e W₁ h₁).hom ▷ W₂ ⊗≫ 𝟙 _ := by
      rw [H' W₁ h₁]; monoidal
    _ = _ := by rw [H W₂ h₂]; monoidal

variable [MonoidalPreadditive C] {k : Type w} [Field k] [Linear k C] [MonoidalLinear k C]

/-- Composition of crossings respects morphisms that lie over morphisms. -/
theorem IsOver.map_comp {g h : G} (a : Anchor k γ g) {A B : γ.GCentre} {c : Crossing γ h A}
    {d : Crossing γ h B} {c' : Crossing γ g c.pt} {d' : Crossing γ g d.pt} {f : A ⟶ B}
    {m : c.pt ⟶ d.pt} {m' : c'.pt ⟶ d'.pt} (H : c.IsOver d f m) (H' : c'.IsOver d' m m') :
    (Crossing.comp c c' a).IsOver (Crossing.comp d d' a) f m' :=
  isOver_of_tensor a fun W₁ W₂ h₁ h₂ h12 => by
    rw [comp_e_tensor c c' a W₁ W₂ h₁ h₂, comp_e_tensor d d' a W₁ W₂ h₁ h₂]
    exact pairE_comp_hom H H' W₁ W₂ h₁ h₂

/-- A composite of tensor products is the tensor product of the composites. -/
theorem isOver_tensor_comp {g h : G} (a : Anchor k γ g) {A B : γ.GCentre} (c : Crossing γ h A)
    (d : Crossing γ h B) (c' : Crossing γ g c.pt) (d' : Crossing γ g d.pt) :
    ((comp c c' a).tensor (comp d d' a)).IsOver (comp (c.tensor d) (c'.tensor d') a) (𝟙 _) (𝟙 _) :=
  isOver_of_tensor a fun W₁ W₂ h₁ h₂ h12 => by
    rw [comp_e_tensor (c.tensor d) (c'.tensor d') a W₁ W₂ h₁ h₂]
    change (tensorE ((comp c c' a).e _ h12) ((comp d d' a).e _ h12)).hom ≫
        (𝟙 (c'.pt.1 ⊗ d'.pt.1)) ▷ (W₁ ⊗ W₂) =
      (W₁ ⊗ W₂) ◁ 𝟙 (A.1 ⊗ B.1) ≫ (α_ W₁ W₂ (A.1 ⊗ B.1)).hom ≫
        W₁ ◁ (tensorE (c.e W₂ h₂) (d.e W₂ h₂)).hom ≫ (α_ W₁ (c.pt.1 ⊗ d.pt.1) W₂).inv ≫
          (tensorE (c'.e W₁ h₁) (d'.e W₁ h₁)).hom ▷ W₂ ≫ (α_ (c'.pt.1 ⊗ d'.pt.1) W₁ W₂).hom
    simp only [tensorE_hom, id_whiskerRight, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, comp_e_tensor c c' a W₁ W₂ h₁ h₂, comp_e_tensor d d' a W₁ W₂ h₁ h₂,
      pairE_hom]
    calc
      _ = 𝟙 _ ⊗≫ W₁ ◁ (c.e W₂ h₂).hom ▷ B.1 ⊗≫
          ((c'.e W₁ h₁).hom ▷ (W₂ ⊗ B.1) ≫ (c'.pt.1 ⊗ W₁) ◁ (d.e W₂ h₂).hom) ⊗≫
            c'.pt.1 ◁ (d'.e W₁ h₁).hom ▷ W₂ ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal

/-- A composite of unit crossings is the unit crossing. -/
theorem isOver_unit_comp {g h : G} (a : Anchor k γ g) :
    (unit γ (g * h)).IsOver (comp (unit γ h) (unit γ g) a) (𝟙 _) (𝟙 _) :=
  isOver_of_tensor a fun W₁ W₂ h₁ h₂ h12 => by
    rw [comp_e_tensor (unit γ h) (unit γ g) a W₁ W₂ h₁ h₂]
    change (unitE (W₁ ⊗ W₂)).hom ≫ 𝟙 (𝟙_ C) ▷ (W₁ ⊗ W₂) =
      (W₁ ⊗ W₂) ◁ 𝟙 (𝟙_ C) ≫ (α_ W₁ W₂ (𝟙_ C)).hom ≫ W₁ ◁ (unitE W₂).hom ≫
        (α_ W₁ (𝟙_ C) W₂).inv ≫ (unitE W₁).hom ▷ W₂ ≫ (α_ (𝟙_ C) W₁ W₂).hom
    simp only [unitE, Iso.trans_hom, Iso.symm_hom]
    monoidal

/-- Composing with the crossing of degree `1` of the object does nothing. -/
theorem isOver_comp_one {g : G} (a : Anchor k γ g) (A : γ.GCentre) (c : Crossing γ g A) :
    (comp (one A) c a).IsOver (congr (mul_one g).symm c) (𝟙 A) (𝟙 c.pt) :=
  isOver_of_tensor a fun W₁ W₂ h₁ h₂ h12 => by
    rw [comp_e_tensor (one A) c a W₁ W₂ h₁ h₂]
    simp only [pairE_hom, congr, c.tensor_right W₁ W₂ h₁ h₂, one, Iso.symm_hom]
    change _ ≫ 𝟙 c.pt.1 ▷ (W₁ ⊗ W₂) = (W₁ ⊗ W₂) ◁ 𝟙 A.1 ≫ _
    simp

/-- The two composites of three crossings agree at a triple tensor product. -/
theorem comp_comp_e {g h l : G} (ag : Anchor k γ g) (ah : Anchor k γ h) (agh : Anchor k γ (g * h))
    {A : γ.GCentre} (cl : Crossing γ l A) (ch : Crossing γ h cl.pt) (cg : Crossing γ g ch.pt)
    (W₁ W₂ W₃ : C) (h₁ : γ.component g W₁) (h₂ : γ.component h W₂) (h₃ : γ.component l W₃)
    (hL : γ.component (g * h * l) ((W₁ ⊗ W₂) ⊗ W₃))
    (hR : γ.component (g * (h * l)) ((W₁ ⊗ W₂) ⊗ W₃)) :
    ((comp cl (comp ch cg ag) agh).e _ hL).hom = ((comp (comp cl ch ah) cg ag).e _ hR).hom := by
  have h12 := γ.tensor_mem h₁ h₂
  have h23 := γ.tensor_mem h₂ h₃
  have hR' := γ.tensor_mem h₁ h23
  have n := (comp (comp cl ch ah) cg ag).natural hR hR' (α_ W₁ W₂ W₃).hom
  rw [comp_e_tensor (comp cl ch ah) cg ag W₁ _ h₁ h23] at n
  change (α_ W₁ W₂ W₃).hom ▷ A.1 ≫ (α_ W₁ (W₂ ⊗ W₃) A.1).hom ≫
    W₁ ◁ ((comp cl ch ah).e (W₂ ⊗ W₃) h23).hom ≫ (α_ W₁ ch.pt.1 (W₂ ⊗ W₃)).inv ≫
      (cg.e W₁ h₁).hom ▷ (W₂ ⊗ W₃) ≫ (α_ cg.pt.1 W₁ (W₂ ⊗ W₃)).hom = _ at n
  rw [comp_e_tensor cl ch ah W₂ W₃ h₂ h₃, pairE_hom] at n
  rw [comp_e_tensor cl _ agh _ W₃ h12 h₃]
  refine (cancel_mono (cg.pt.1 ◁ (α_ W₁ W₂ W₃).hom)).1 (Eq.trans ?_ n)
  simp only [pairE_hom, comp_e_tensor ch cg ag W₁ W₂ h₁ h₂]
  calc
    _ = 𝟙 _ ⊗≫ (W₁ ⊗ W₂) ◁ (cl.e W₃ h₃).hom ⊗≫ W₁ ◁ (ch.e W₂ h₂).hom ▷ W₃ ⊗≫
        (cg.e W₁ h₁).hom ▷ W₂ ▷ W₃ ⊗≫ 𝟙 (cg.pt.1 ⊗ (W₁ ⊗ (W₂ ⊗ W₃))) := by monoidal
    _ = _ := by monoidal

variable (a : ∀ g, Anchor k γ g) (cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A)

/-- The functor by which `g` acts. -/
@[simps]
def functor (g : G) : γ.GCentre ⥤ γ.GCentre where
  obj A := (cr g A).pt
  map f := lift (a g) (cr g _) (cr g _) f
  map_id A := ((isOver_id (cr g A)).eq_lift (a g)).symm
  map_comp f f' := (((isOver_lift (a g) _ _ f).comp (isOver_lift (a g) _ _ f')).eq_lift (a g)).symm

theorem isOver_map (g : G) {A B : γ.GCentre} (f : A ⟶ B) :
    (cr g A).IsOver (cr g B) f ((functor a cr g).map f) :=
  isOver_lift (a g) _ _ f

/-- The unit comparison of the functor of `g`. -/
def εIso (g : G) : 𝟙_ γ.GCentre ≅ (functor a cr g).obj (𝟙_ γ.GCentre) :=
  liftIso (a g) (unit γ g) (cr g _) (Iso.refl _)

/-- The tensor comparison of the functor of `g`. -/
def μIso (g : G) (A B : γ.GCentre) :
    (functor a cr g).obj A ⊗ (functor a cr g).obj B ≅ (functor a cr g).obj (A ⊗ B) :=
  liftIso (a g) ((cr g A).tensor (cr g B)) (cr g (A ⊗ B)) (Iso.refl _)

theorem isOver_εIso (g : G) :
    (unit γ g).IsOver (cr g _) (𝟙 _) (εIso a cr g).hom :=
  isOver_lift (a g) _ _ _

theorem isOver_μIso (g : G) (A B : γ.GCentre) :
    ((cr g A).tensor (cr g B)).IsOver (cr g (A ⊗ B)) (𝟙 _) (μIso a cr g A B).hom :=
  isOver_lift (a g) _ _ _

theorem isOver_id_obj (g : G) (A : γ.GCentre) :
    (cr g A).IsOver (cr g A) (𝟙 A) (𝟙 ((functor a cr g).obj A)) :=
  isOver_id _

/-- The functor of `g` is monoidal. -/
def coreMonoidal (g : G) : (functor a cr g).CoreMonoidal where
  εIso := εIso a cr g
  μIso := μIso a cr g
  μIso_hom_natural_left {X Y} f X' := by
    have h1 := ((isOver_map a cr g f).tensor (isOver_id_obj a cr g X')).comp
      (isOver_μIso a cr g Y X')
    have h2 := (isOver_μIso a cr g X X').comp (isOver_map a cr g (f ▷ X'))
    simp only [tensorHom_id, Category.id_comp, Category.comp_id] at h1 h2
    rw [← tensorHom_id ((functor a cr g).map f) ((functor a cr g).obj X')]
    exact h1.unique (a g) h2
  μIso_hom_natural_right {X Y} X' f := by
    have h1 := ((isOver_id_obj a cr g X').tensor (isOver_map a cr g f)).comp
      (isOver_μIso a cr g X' Y)
    have h2 := (isOver_μIso a cr g X' X).comp (isOver_map a cr g (X' ◁ f))
    simp only [id_tensorHom, Category.id_comp, Category.comp_id] at h1 h2
    rw [← id_tensorHom ((functor a cr g).obj X') ((functor a cr g).map f)]
    exact h1.unique (a g) h2
  associativity X Y Z := by
    have h1 := (((isOver_μIso a cr g X Y).tensor (isOver_id_obj a cr g Z)).comp
      (isOver_μIso a cr g (X ⊗ Y) Z)).comp (isOver_map a cr g (α_ X Y Z).hom)
    have h2 := ((isOver_associator (cr g X) (cr g Y) (cr g Z)).comp
      ((isOver_id_obj a cr g X).tensor (isOver_μIso a cr g Y Z))).comp
        (isOver_μIso a cr g X (Y ⊗ Z))
    simp only [id_tensorHom_id, Category.id_comp, Category.comp_id] at h1 h2
    rw [← tensorHom_id (μIso a cr g X Y).hom, ← id_tensorHom ((functor a cr g).obj X),
      ← Category.assoc, ← Category.assoc (α_ _ _ _).hom]
    exact h1.unique (a g) h2
  left_unitality X := by
    have h := (((isOver_εIso a cr g).tensor (isOver_id_obj a cr g X)).comp
      (isOver_μIso a cr g (𝟙_ _) X)).comp (isOver_map a cr g (λ_ X).hom)
    simp only [id_tensorHom_id, Category.id_comp] at h
    rw [← tensorHom_id (εIso a cr g).hom, ← Category.assoc]
    exact (isOver_leftUnitor (cr g X)).unique (a g) h
  right_unitality X := by
    have h := (((isOver_id_obj a cr g X).tensor (isOver_εIso a cr g)).comp
      (isOver_μIso a cr g X (𝟙_ _))).comp (isOver_map a cr g (ρ_ X).hom)
    simp only [id_tensorHom_id, Category.id_comp] at h
    rw [← id_tensorHom ((functor a cr g).obj X), ← Category.assoc]
    exact (isOver_rightUnitor (cr g X)).unique (a g) h

/-- The monoidal structure of the functor of `g`. -/
@[reducible]
def monoidal (g : G) : (functor a cr g).Monoidal :=
  (coreMonoidal a cr g).toMonoidal

/-- The composition isomorphism at an object. -/
def compObjIso (g h : G) (A : γ.GCentre) :
    (functor a cr g).obj ((functor a cr h).obj A) ≅ (functor a cr (g * h)).obj A :=
  liftIso (a (g * h)) (comp (cr h A) (cr g _) (a g)) (cr (g * h) A) (Iso.refl A)

theorem isOver_compObjIso (g h : G) (A : γ.GCentre) :
    (comp (cr h A) (cr g _) (a g)).IsOver (cr (g * h) A) (𝟙 A) (compObjIso a cr g h A).hom :=
  isOver_lift (a (g * h)) _ _ _

/-- The composition isomorphism. -/
def compIso (g h : G) : functor a cr h ⋙ functor a cr g ≅ functor a cr (g * h) :=
  NatIso.ofComponents (compObjIso a cr g h) fun {A B} f => by
    have h1 := (IsOver.map_comp (a g) (isOver_map a cr h f)
      (isOver_map a cr g ((functor a cr h).map f))).comp (isOver_compObjIso a cr g h B)
    have h2 := (isOver_compObjIso a cr g h A).comp (isOver_map a cr (g * h) f)
    simp only [Category.id_comp, Category.comp_id] at h1 h2
    exact h1.unique (a (g * h)) h2

theorem compIso_monoidal (g h : G) :
    letI := monoidal a cr g
    letI := monoidal a cr h
    letI := monoidal a cr (g * h)
    NatTrans.IsMonoidal (compIso a cr g h).hom := by
  let _ := monoidal a cr g
  let _ := monoidal a cr h
  let _ := monoidal a cr (g * h)
  constructor
  · rw [Functor.LaxMonoidal.comp_ε]
    have h1 := (((isOver_unit_comp (a g) (h := h)).comp
      (IsOver.map_comp (a g) (isOver_id (unit γ h)) (isOver_εIso a cr g))).comp
        (IsOver.map_comp (a g) (isOver_εIso a cr h) (isOver_map a cr g (εIso a cr h).hom))).comp
          (isOver_compObjIso a cr g h _)
    simp only [Category.id_comp] at h1
    refine Eq.trans ?_ (h1.unique (a (g * h)) (isOver_εIso a cr (g * h)))
    exact congrArg (fun t => (t ≫ _) ≫ _) (Category.id_comp _).symm
  · intro A B
    rw [Functor.LaxMonoidal.comp_μ]
    have h1 := (((isOver_tensor_comp (a g) (cr h A) (cr h B) (cr g _) (cr g _)).comp
      (IsOver.map_comp (a g) (isOver_id ((cr h A).tensor (cr h B)))
        (isOver_μIso a cr g _ _))).comp
          (IsOver.map_comp (a g) (isOver_μIso a cr h A B)
            (isOver_map a cr g (μIso a cr h A B).hom))).comp (isOver_compObjIso a cr g h _)
    have h2 := ((isOver_compObjIso a cr g h A).tensor (isOver_compObjIso a cr g h B)).comp
      (isOver_μIso a cr (g * h) A B)
    simp only [Category.comp_id, id_tensorHom_id] at h1 h2
    refine Eq.trans ?_ (h1.unique (a (g * h)) h2)
    exact congrArg (fun t => (t ≫ _) ≫ _) (Category.id_comp _).symm

theorem compIso_assoc (g h l : G) (A : γ.GCentre) :
    (compIso a cr g h).hom.app ((functor a cr l).obj A) ≫ (compIso a cr (g * h) l).hom.app A =
      (functor a cr g).map ((compIso a cr h l).hom.app A) ≫ (compIso a cr g (h * l)).hom.app A ≫
        eqToHom (congrArg (fun m => (functor a cr m).obj A) (mul_assoc g h l).symm) := by
  set c₁ := comp (cr l A) (comp (cr h _) (cr g _) (a g)) (a (g * h))
  set c₂ := comp (comp (cr l A) (cr h _) (a h)) (cr g _) (a g)
  have hL := (IsOver.map_comp (a (g * h)) (isOver_id (cr l A))
    (isOver_compObjIso a cr g h _)).comp (isOver_compObjIso a cr (g * h) l A)
  have hR := (IsOver.map_comp (a g) (isOver_compObjIso a cr h l A)
    (isOver_map a cr g (compObjIso a cr h l A).hom)).comp (isOver_compObjIso a cr g (h * l) A)
  have hE := isOver_congr (mul_assoc g h l).symm (fun m => cr m A)
  simp only [Category.id_comp] at hL hR
  set W := ((a g).V ⊗ (a h).V) ⊗ (a l).V
  have m₁ : γ.component (g * h * l) W :=
    γ.tensor_mem (γ.tensor_mem (a g).mem (a h).mem) (a l).mem
  have m₂ : γ.component (g * (h * l)) W := by rw [← mul_assoc]; exact m₁
  have e₁ := hL W m₁
  have e₂ := hR W m₂
  have e₃ := hE W m₁
  have key := comp_comp_e (a g) (a h) (a (g * h)) (cr l A) (cr h _) (cr g _) _ _ _
    (a g).mem (a h).mem (a l).mem m₁ m₂
  refine GCentre.hom_ext ((a g).eq_of_whiskerRight₃ (a h) (a l) ?_)
  have goalW : ((compIso a cr g h).hom.app ((functor a cr l).obj A) ≫
        (compIso a cr (g * h) l).hom.app A).f ▷ W =
      ((functor a cr g).map ((compIso a cr h l).hom.app A) ≫ (compIso a cr g (h * l)).hom.app A ≫
        eqToHom (congrArg (fun m => (functor a cr m).obj A) (mul_assoc g h l).symm)).f ▷ W := by
    refine (cancel_epi (c₁.e W m₁).hom).1 ?_
    calc
      _ = W ◁ (𝟙 A : A ⟶ A).f ≫ ((cr (g * h * l) A).e W m₁).hom := e₁
      _ = ((cr (g * (h * l)) A).e W m₂).hom ≫ (eqToHom (congrArg (fun m => (cr m A).pt)
            (mul_assoc g h l).symm)).f ▷ W := e₃.symm
      _ = (c₁.e W m₁).hom ≫ ((functor a cr g).map ((compIso a cr h l).hom.app A) ≫
            (compIso a cr g (h * l)).hom.app A).f ▷ W ≫ (eqToHom (congrArg (fun m => (cr m A).pt)
              (mul_assoc g h l).symm)).f ▷ W := by
          rw [show (c₁.e W m₁).hom = (c₂.e W m₂).hom from key]
          refine Eq.trans ?_ (Category.assoc _ _ _)
          refine congrArg (· ≫ _) ?_
          refine Eq.trans ?_ e₂.symm
          simp
      _ = _ := by
          simp only [GCentre.comp_f, comp_whiskerRight]
          exact congrArg _ (Category.assoc _ _ _)
  exact goalW

omit [MonoidalPreadditive C] in
/-- A morphism lies over itself for the crossings of degree `1` by the half-braidings. -/
theorem isOver_one {A B : γ.GCentre} (f : A ⟶ B) : (one A).IsOver (one B) f f := fun W hW =>
  (RelativeCenter.inv_comm (D := γ.component 1) f W hW).symm

/-- The unit element acts as the identity, by the half-braidings. -/
def oneIso : functor a cr 1 ≅ 𝟭 γ.GCentre :=
  NatIso.ofComponents (fun A => liftIso (a 1) (cr 1 A) (one A) (Iso.refl A)) fun {A B} f => by
    have h1 := (isOver_map a cr 1 f).comp (isOver_lift (a 1) (cr 1 B) (one B) (𝟙 B))
    have h2 := (isOver_lift (a 1) (cr 1 A) (one A) (𝟙 A)).comp (isOver_one f)
    simp only [Category.id_comp, Category.comp_id] at h1 h2
    exact h1.unique (a 1) h2

/-- The functor of `g` is an equivalence of categories. -/
theorem isEquivalence (g : G) : (functor a cr g).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (functor a cr g) (functor a cr g⁻¹)
    (compIso a cr g⁻¹ g ≪≫ eqToIso (congrArg (functor a cr) (inv_mul_cancel g)) ≪≫
      oneIso a cr).symm
    (compIso a cr g g⁻¹ ≪≫ eqToIso (congrArg (functor a cr) (mul_inv_cancel g)) ≪≫
      oneIso a cr)).isEquivalence_functor

/-- The action of the group on the `G`-centre by the crossings. -/
def action : GroupAction G γ.GCentre where
  F := functor a cr
  monoidal := monoidal a cr
  isEquivalence := isEquivalence a cr
  γ := compIso a cr
  γ_monoidal := compIso_monoidal a cr
  assoc := compIso_assoc a cr

/-- The unit isomorphism of the action lies over identities. -/
theorem isOver_unitIso (A : γ.GCentre) :
    (cr 1 A).IsOver (one A) (𝟙 A) ((action a cr).unitIso.hom.app A) := by
  have hu : (action a cr).unitIso.hom.app A = (oneIso a cr).hom.app A := by
    have : (functor a cr 1).IsEquivalence := isEquivalence a cr 1
    apply (functor a cr 1).map_injective
    refine Eq.trans ((action a cr).map_unitIso_hom_app A) ?_
    rw [NatTrans.comp_app, GroupAction.congrIso_hom_app]
    change (compObjIso a cr 1 1 A).hom ≫
        eqToHom (congrArg (fun m => (cr m A).pt) (one_mul (1 : G))) =
      (functor a cr 1).map (lift (a 1) (cr 1 A) (one A) (𝟙 A))
    have h1 := (IsOver.map_comp (a 1) (isOver_lift (a 1) (cr 1 A) (one A) (𝟙 A))
      (isOver_map a cr 1 (lift (a 1) (cr 1 A) (one A) (𝟙 A)))).comp
        (isOver_comp_one (a 1) A (cr 1 A))
    have h2 := isOver_compObjIso a cr 1 1 A
    have h3 := isOver_congr (mul_one (1 : G)).symm (fun m => cr m A)
    have h4 := (h1.comp h3).unique (a (1 * 1)) (by simpa using h2)
    rw [← h4]
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _))).trans ?_
    exact (Category.comp_id _).trans (Category.comp_id _)
  rw [hu]
  exact isOver_lift (a 1) _ _ _

end TensorCat.Grading.Crossing
