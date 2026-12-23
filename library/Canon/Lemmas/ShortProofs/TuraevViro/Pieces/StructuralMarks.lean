/-
The diffeomorphisms and marks of sentences of structure symbols.
-/
import Canon.Bordism.BordismBicat
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Eval
import Canon.Lemmas.Bordism.Oriented.LineMarks
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.System

/-!
# The marks of structural sentences

In the bordism bicategory of surfaces a sentence of structure symbols is the cylinder of a
diffeomorphism: it carries a mark, which is the class of the mapping cylinder of an isomorphism.
The units, counits, unit comparison and modifications compare these marks.

## Main definitions

* `ShortProofs.TuraevViroExtended.Pieces.structuralTight`, `structuralMark`: the diffeomorphism and
  the mark of a sentence of structure symbols.
* `ShortProofs.TuraevViroExtended.Pieces.structuralDiffeo`: an isomorphism whose class is the mark.

## Main statements

* `ShortProofs.TuraevViroExtended.Pieces.isCanonical_evalSymbol₂`: the values of word symbols are
  canonical.
* `ShortProofs.TuraevViroExtended.Pieces.exists_evalSymbol₂_eq_ofDiffeo`: they are the classes of
  the isomorphisms comparing the marks.
-/

universe u

open CategoryTheory Bicategory BordismB Oriented.CobBicat
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

/-- The companions of the bordism bicategory of surfaces. -/
abbrev surfaceCompanions : Companions.{0, 0} (Oriented.CobBicat 1) :=
  (Oriented.CobBicat.tensorCompanions 1).toCompanions

variable {G₀ : Type u} (o : G₀ → (BordismBicat 1).carrier)
  {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  (m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b →
    ((BordismBicat 1).evalWord o a ⟶ (BordismBicat 1).evalWord o b))

/-- The diffeomorphism of a structure symbol. -/
def symbolTight : ∀ {a b : FreeMonoidalCategory G₀}, BinaryWord₁.Symbol G₀ a b →
    Tight ((BordismBicat 1).evalWord o a) ((BordismBicat 1).evalWord o b)
  | _, _, .id _ => Tight.refl _
  | _, _, .assoc _ _ _ => Tight.sumAssoc _ _ _
  | _, _, .leftUnitor _ => Tight.emptySum _
  | _, _, .rightUnitor _ => (Tight.sumEmpty _).symm
  | _, _, .braid _ _ => Tight.sumComm _ _

/-- The diffeomorphism of a sentence of structure symbols. -/
def structuralTight : ∀ {a b : FreeMonoidalCategory G₀} (s : BinarySentence G₁ a b),
    IsStructural s → Tight ((BordismBicat 1).evalWord o a) ((BordismBicat 1).evalWord o b)
  | _, _, .word (.gen _), h => False.elim h
  | _, _, .word (.sym x), _ => symbolTight o x
  | _, _, .word (.symInv x), _ => (symbolTight o x).symm
  | _, _, .comp f g, h => (structuralTight g h.2).trans (structuralTight f h.1)
  | _, _, .tensor f g, h => (structuralTight f h.1).sum (structuralTight g h.2)

/-- The mark of the value of a sentence of structure symbols. -/
def structuralMark : ∀ {a b : FreeMonoidalCategory G₀} (s : BinarySentence G₁ a b)
    (h : IsStructural s),
    (BordismBicat 1).evalSentence o m s ≅ companion (structuralTight o s h)
  | _, _, .word (.gen _), h => False.elim h
  | _, _, .word (.sym (.id _)), _ => Iso.refl _
  | _, _, .word (.sym (.assoc _ _ _)), _ => Iso.refl _
  | _, _, .word (.sym (.leftUnitor _)), _ => Iso.refl _
  | _, _, .word (.sym (.rightUnitor _)), _ => Iso.refl _
  | _, _, .word (.sym (.braid _ _)), _ => Iso.refl _
  | _, _, .word (.symInv (.id _)), _ => Iso.refl _
  | _, _, .word (.symInv (.assoc _ _ _)), _ => Iso.refl _
  | _, _, .word (.symInv (.leftUnitor _)), _ => Iso.refl _
  | _, _, .word (.symInv (.rightUnitor _)), _ => Iso.refl _
  | _, _, .word (.symInv (.braid _ _)), _ => Iso.refl _
  | _, _, .comp f g, h => markComp (structuralMark g h.2) (structuralMark f h.1)
  | _, _, .tensor f g, h => markSum (structuralMark f h.1) (structuralMark g h.2)

/-- The marking of the value of a sentence of structure symbols. -/
@[reducible] def structuralMarked {a b : FreeMonoidalCategory G₀} (s : BinarySentence G₁ a b)
    (h : IsStructural s) : surfaceCompanions.Marked ((BordismBicat 1).evalSentence o m s) :=
  ⟨structuralTight o s h, structuralMark o m s h⟩

/-- A 2-isomorphism equal to the comparison of the marks is canonical. -/
theorem isCanonical_of_compareMarks {X Y : Oriented.CobBicat 1} {F G : X ⟶ Y} {φ ψ : Tight X Y}
    (i : F ≅ companion φ) (j : G ≅ companion ψ) {η : F ⟶ G} (h : φ = ψ)
    (e : η = (compareMarks i j h).hom) :
    @Companions.IsCanonical _ _ surfaceCompanions _ _ F G ⟨φ, i⟩ ⟨ψ, j⟩ η :=
  @Companions.IsCanonical.mk _ _ surfaceCompanions _ _ F G ⟨φ, i⟩ ⟨ψ, j⟩ η ⟨h, by
    subst h e
    simp only [compareMarks, Iso.trans_hom, eqToIso_refl, Iso.refl_hom, eqToHom_refl,
      Iso.symm_hom, Category.assoc]
    exact congrArg (i.hom ≫ ·) ((Category.id_comp _).trans j.inv_hom_id)⟩

theorem compareMarks_symm {X Y : Oriented.CobBicat 1} {F G : X ⟶ Y} {φ ψ : Tight X Y}
    (i : F ≅ companion φ) (j : G ≅ companion ψ) (h : φ = ψ) :
    (compareMarks i j h).symm = compareMarks j i h.symm := by
  subst h
  ext
  simp [compareMarks]

theorem cancelMarks_eq {X Y : Oriented.CobBicat 1} {φ : Tight X Y} {ψ : Tight Y X}
    (h : φ.trans ψ = Tight.refl X) :
    cancelMarks h = compareMarks (markComp (Iso.refl _) (Iso.refl _)) (markId X) h := by
  ext
  simp [compareMarks, cancelMarks, markComp]

/-- The mate of a right 2-unitor made of canonical isomorphisms is canonical. -/
theorem isCanonical_rightMate (K : TensorCompanions.{0, 0} (Oriented.CobBicat 1))
    {A B C Q : Oriented.CobBicat 1} (f : K.tensor.obj (A, B) ⟶ Q)
    (g : Q ⟶ K.tensor.obj (A, B)) (a : Q ⟶ K.tensor.obj (A, C)) (r : C ⟶ B) (r' : B ⟶ C)
    [K.toCompanions.Marked f] [K.toCompanions.Marked g] [K.toCompanions.Marked a]
    [K.toCompanions.Marked r] [K.toCompanions.Marked r']
    (e : a ≫ K.tensor.map (𝟙 A ×ₘ r) ≅ g) (c : f ≫ g ≅ 𝟙 (K.tensor.obj (A, B)))
    (d : r ≫ r' ≅ 𝟙 C) [K.toCompanions.IsCanonical e.hom] [K.toCompanions.IsCanonical c.hom]
    [K.toCompanions.IsCanonical d.hom] :
    K.toCompanions.IsCanonical ((λ_ (K.tensor.map (𝟙 A ×ₘ r'))).symm ≪≫
      whiskerRightIso c.symm _ ≪≫ whiskerRightIso (whiskerLeftIso f e.symm) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (α_ _ _ _ ≪≫
          whiskerLeftIso _ (tensorator K.tensor (𝟙 A) (𝟙 A) r r' ≪≫
            K.tensor.map₂Iso (Iso.prod (λ_ (𝟙 A)) d :
              ((𝟙 A ≫ 𝟙 A) ×ₘ (r ≫ r') : (A, C) ⟶ (A, C)) ≅ (𝟙 A ×ₘ 𝟙 C)) ≪≫
            (K.tensor.mapId (A, C) :
              K.tensor.map (𝟙 A ×ₘ 𝟙 C) ≅ 𝟙 (K.tensor.obj (A, C)))) ≪≫
          ρ_ _)).hom :=
  inferInstance

/-- A cylinder is marked by its diffeomorphism. -/
local instance markedCylinder {X Y : Oriented.CobBicat 1} (φ : Tight X Y) :
    surfaceCompanions.Marked (companion φ) :=
  ⟨φ, Iso.refl _⟩

/-- The tensor product of the bordism bicategory of surfaces, with its companions. -/
private abbrev surfaceTensor :=
  TensorCompanions.tensor (Oriented.CobBicat.tensorCompanions 1)

theorem isCanonical_cancelMarks {X Y : Oriented.CobBicat 1} {φ : Tight X Y} {ψ : Tight Y X}
    (h : φ.trans ψ = Tight.refl X) :
    surfaceCompanions.IsCanonical (f := companion φ ≫ companion ψ) (g := 𝟙 X)
      (cancelMarks h).hom :=
  isCanonical_of_compareMarks _ _ h (congrArg Iso.hom (cancelMarks_eq h))

set_option backward.isDefEq.respectTransparency false in
theorem isCanonical_evalSymbol₂ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (x : BinaryWord₂.Symbol G₁ f g) (hx : IsWordSymbol x) (hf : IsStructural f)
    (hg : IsStructural g) :
    @Companions.IsCanonical _ _ surfaceCompanions _ _ _ _ (structuralMarked o m f hf)
      (structuralMarked o m g hg) ((BordismBicat 1).evalSymbol₂ o m x).hom := by
  cases x <;> simp only [IsWordSymbol] at hx
  case unit y =>
    cases y
    case assoc =>
      refine isCanonical_of_compareMarks _ _ (Tight.trans_symm _).symm ?_
      exact congrArg Iso.hom ((congrArg Iso.symm (cancelMarks_eq (Tight.trans_symm _))).trans
        (compareMarks_symm _ _ _))
    case leftUnitor =>
      refine isCanonical_of_compareMarks _ _ (Tight.trans_symm _).symm ?_
      exact congrArg Iso.hom ((congrArg Iso.symm (cancelMarks_eq (Tight.trans_symm _))).trans
        (compareMarks_symm _ _ _))
    case braid =>
      refine isCanonical_of_compareMarks _ _ (Tight.trans_symm _).symm ?_
      exact congrArg Iso.hom ((congrArg Iso.symm (cancelMarks_eq (Tight.trans_symm _))).trans
        (compareMarks_symm _ _ _))
    case rightUnitor =>
      refine isCanonical_of_compareMarks _ _ (Tight.symm_trans _).symm ?_
      exact congrArg Iso.hom ((congrArg Iso.symm (cancelMarks_eq (Tight.symm_trans _))).trans
        (compareMarks_symm _ _ _))
    case id =>
      let X : Oriented.CobBicat 1 := (BordismBicat 1).evalWord o a
      exact Companions.isCanonical_trans surfaceCompanions (Iso.refl (𝟙 X)) (λ_ (𝟙 X)).symm
  case counit y =>
    cases y
    case assoc =>
      exact isCanonical_of_compareMarks _ _ (Tight.symm_trans _)
        (congrArg Iso.hom (cancelMarks_eq (Tight.symm_trans _)))
    case leftUnitor =>
      exact isCanonical_of_compareMarks _ _ (Tight.symm_trans _)
        (congrArg Iso.hom (cancelMarks_eq (Tight.symm_trans _)))
    case rightUnitor =>
      exact isCanonical_of_compareMarks _ _ (Tight.trans_symm _)
        (congrArg Iso.hom (cancelMarks_eq (Tight.trans_symm _)))
    case braid =>
      exact isCanonical_of_compareMarks _ _ (Tight.symm_trans _)
        (congrArg Iso.hom (cancelMarks_eq (Tight.symm_trans _)))
    case id =>
      let X : Oriented.CobBicat 1 := (BordismBicat 1).evalWord o a
      exact Companions.isCanonical_trans surfaceCompanions (ρ_ (𝟙 X)) (Iso.refl (𝟙 X)).symm
  case tensorUnit a a' =>
    let X : Oriented.CobBicat 1 := (BordismBicat 1).evalWord o a
    let X' : Oriented.CobBicat 1 := (BordismBicat 1).evalWord o a'
    have h := TensorCompanions.isCanonical_mapId (Oriented.CobBicat.tensorCompanions 1) X X'
    exact @Companions.isCanonical_inv _ _ surfaceCompanions _ _ _ _ (structuralMarked o m _ hg)
      (structuralMarked o m _ hf) _ h
  case pentagonator =>
    refine isCanonical_of_compareMarks _ _ ((monoidalCompanions 1).pentagon_app _ _ _ _) ?_
    rfl
  case middleUnitor a b =>
    let A : Oriented.CobBicat 1 := (BordismBicat 1).evalWord o a
    let B : Oriented.CobBicat 1 := (BordismBicat 1).evalWord o b
    let E : Oriented.CobBicat 1 := emptyObj 1
    let e : companion (Tight.sumAssoc A E B) ≫
        surfaceTensor.map (𝟙 A ×ₘ companion (Tight.emptySum B)) ≅
        surfaceTensor.map (companion (Tight.sumEmpty A) ×ₘ 𝟙 B) :=
      ((twoUnitors 1).middleApp A B)
    have : surfaceCompanions.IsCanonical e.hom :=
      isCanonical_of_compareMarks _ _ ((monoidalCompanions 1).middle_triangle_app A B) rfl
    have := isCanonical_cancelMarks (Tight.symm_trans (Tight.sumEmpty A))
    exact Companions.isCanonical_trans surfaceCompanions
      (whiskerLeftIso (surfaceTensor.map (companion (Tight.sumEmpty A).symm ×ₘ 𝟙 B)) e)
      (tensorator surfaceTensor (companion (Tight.sumEmpty A).symm)
        (companion (Tight.sumEmpty A)) (𝟙 B) (𝟙 B) ≪≫
        surfaceTensor.map₂Iso
          (Iso.prod (cancelMarks (Tight.symm_trans (Tight.sumEmpty A))) (λ_ (𝟙 B)) :
          ((companion (Tight.sumEmpty A).symm ≫ companion (Tight.sumEmpty A)) ×ₘ (𝟙 B ≫ 𝟙 B) :
            (A, B) ⟶ (A, B)) ≅ (𝟙 A ×ₘ 𝟙 B)) ≪≫
        surfaceTensor.mapId (A, B))
  case leftUnitor₂ =>
    refine isCanonical_of_compareMarks _ _ ((monoidalCompanions 1).left_triangle_app _ _).symm ?_
    exact congrArg Iso.hom
      (compareMarks_symm _ _ ((monoidalCompanions 1).left_triangle_app _ _))
  case rightUnitor₂ a b =>
    let A : Oriented.CobBicat 1 := (BordismBicat 1).evalWord o a
    let B : Oriented.CobBicat 1 := (BordismBicat 1).evalWord o b
    let E : Oriented.CobBicat 1 := emptyObj 1
    exact @isCanonical_rightMate (Oriented.CobBicat.tensorCompanions 1) A B (B.sum E)
      ((A.sum B).sum E) (companion (Tight.sumEmpty (A.sum B)).symm)
      (companion (Tight.sumEmpty (A.sum B))) (companion (Tight.sumAssoc A B E))
      (companion (Tight.sumEmpty B)) (companion (Tight.sumEmpty B).symm)
      (markedCylinder _) (markedCylinder _) (markedCylinder _) (markedCylinder _)
      (markedCylinder _) ((twoUnitors 1).rightApp A B)
      (cancelMarks (Tight.symm_trans (Tight.sumEmpty (A.sum B))))
      (cancelMarks (Tight.trans_symm (Tight.sumEmpty B)))
      (isCanonical_of_compareMarks _ _ ((monoidalCompanions 1).right_triangle_app A B) rfl)
      (isCanonical_cancelMarks _) (isCanonical_cancelMarks _)

  case hexR =>
    refine isCanonical_of_compareMarks _ _ ((symMonCompanions 1).hexR_app _ _ _) ?_
    rfl
  case hexS =>
    refine isCanonical_of_compareMarks _ _ ((symMonCompanions 1).hexS_app _ _ _) ?_
    rfl
  case syllepsis a b =>
    let A : Oriented.CobBicat 1 := (BordismBicat 1).evalWord o a
    let B : Oriented.CobBicat 1 := (BordismBicat 1).evalWord o b
    let e : companion (Tight.sumComm A B) ≅ companion (Tight.sumComm B A).symm :=
      (syllepsis 1).app A B
    have : surfaceCompanions.IsCanonical e.hom :=
      isCanonical_of_compareMarks _ _ ((symMonCompanions 1).symm_app A B) rfl
    have := isCanonical_cancelMarks (Tight.symm_trans (Tight.sumComm B A))
    exact Companions.isCanonical_symm surfaceCompanions
      (whiskerRightIso e (companion (Tight.sumComm B A)) ≪≫
        cancelMarks (Tight.symm_trans (Tight.sumComm B A)))

/-- A composite of two marks which are classes of isomorphisms is one. -/
theorem exists_markComp_eq_ofDiffeo {X Y Z : Oriented.CobBicat 1} {F : X ⟶ Y} {G : Y ⟶ Z}
    {φ : Tight X Y} {ψ : Tight Y Z} {i : F ≅ companion φ} {j : G ≅ companion ψ}
    {p : CollarDiffeo F (companion φ)} {q : CollarDiffeo G (companion ψ)}
    (hp : i.hom = TwoBordism.Class.ofDiffeo p) (hq : j.hom = TwoBordism.Class.ofDiffeo q) :
    ∃ r : CollarDiffeo (F ≫ G) (companion (φ.trans ψ)),
      (markComp i j).hom = TwoBordism.Class.ofDiffeo r := by
  obtain ⟨r, hr, -⟩ := isLineMark_markComp
    (L := fun r e => productLines (S := companion φ) (p r) e)
    (L' := fun r e => productLines (S := companion ψ) (q r) e)
    ⟨p, hp, fun _ _ => Iff.rfl⟩ ⟨q, hq, fun _ _ => Iff.rfl⟩
  exact ⟨r, hr⟩

/-- A canonical 2-morphism between marks which are classes of isomorphisms is the class of their
comparison. -/
theorem eq_ofDiffeo_of_isCanonical {X Y : Oriented.CobBicat 1} {F G : X ⟶ Y} {φ ψ : Tight X Y}
    (i : F ≅ companion φ) (j : G ≅ companion ψ) {p : CollarDiffeo F (companion φ)}
    {q : CollarDiffeo G (companion ψ)} (hp : i.hom = TwoBordism.Class.ofDiffeo p)
    (hq : j.hom = TwoBordism.Class.ofDiffeo q) {η : F ⟶ G}
    (he : @Companions.IsCanonical _ _ surfaceCompanions _ _ F G ⟨φ, i⟩ ⟨ψ, j⟩ η) :
    ∃ h : φ = ψ,
      η = TwoBordism.Class.ofDiffeo (p.trans ((companionCast h).trans q.symm)) := by
  obtain ⟨h, e⟩ := he.out
  refine ⟨h, ((Iso.eq_comp_inv j).2 e).trans ?_⟩
  refine Eq.trans ?_ ((congrArg (TwoBordism.Class.vcomp (TwoBordism.Class.ofDiffeo p))
    (TwoBordism.Class.vcomp_ofDiffeo (companionCast h) q.symm)).trans
      (TwoBordism.Class.vcomp_ofDiffeo p _))
  refine (Category.assoc _ _ _).trans ?_
  exact congrArg₂ TwoBordism.Class.vcomp hp (congrArg₂ TwoBordism.Class.vcomp
    (eqToHom_companion h) (inv_eq_ofDiffeo j q hq))

/-- The mark of a sentence of structure symbols is the class of an isomorphism. -/
theorem exists_structuralMark_eq_ofDiffeo : ∀ {a b : FreeMonoidalCategory G₀}
    (s : BinarySentence G₁ a b) (h : IsStructural s),
    ∃ p : CollarDiffeo ((BordismBicat 1).evalSentence o m s) (companion (structuralTight o s h)),
      (structuralMark o m s h).hom = TwoBordism.Class.ofDiffeo p
  | _, _, .word (.gen _), h => False.elim h
  | _, _, .word (.sym x), _ => by
    cases x <;> exact ⟨CollarDiffeo.refl _, (TwoBordism.Class.ofDiffeo_refl _).symm⟩
  | _, _, .word (.symInv x), _ => by
    cases x <;> exact ⟨CollarDiffeo.refl _, (TwoBordism.Class.ofDiffeo_refl _).symm⟩
  | _, _, .comp f g, h => by
    obtain ⟨p, hp⟩ := exists_structuralMark_eq_ofDiffeo g h.2
    obtain ⟨q, hq⟩ := exists_structuralMark_eq_ofDiffeo f h.1
    obtain ⟨r, hr⟩ := exists_markComp_eq_ofDiffeo hp hq
    exact ⟨r, hr⟩
  | _, _, .tensor f g, h => by
    obtain ⟨p, hp⟩ := exists_structuralMark_eq_ofDiffeo f h.1
    obtain ⟨q, hq⟩ := exists_structuralMark_eq_ofDiffeo g h.2
    exact ⟨(p.sum q).trans (companionSumDiffeo _ _),
      (congrArg (TwoBordism.Class.vcomp _) (companionSum_hom _ _)).trans
        (sum_comp_ofDiffeo p q hp hq _)⟩

/-- An isomorphism of which the mark of a sentence of structure symbols is the class. -/
def structuralDiffeo {a b : FreeMonoidalCategory G₀} (s : BinarySentence G₁ a b)
    (h : IsStructural s) :
    CollarDiffeo ((BordismBicat 1).evalSentence o m s) (companion (structuralTight o s h)) :=
  (exists_structuralMark_eq_ofDiffeo o m s h).choose

theorem structuralMark_hom {a b : FreeMonoidalCategory G₀} (s : BinarySentence G₁ a b)
    (h : IsStructural s) :
    (structuralMark o m s h).hom = TwoBordism.Class.ofDiffeo (structuralDiffeo o m s h) :=
  (exists_structuralMark_eq_ofDiffeo o m s h).choose_spec

/-- The value of a word symbol is the class of the isomorphism which compares the marks of its
source and target. -/
theorem exists_evalSymbol₂_eq_ofDiffeo {a b : FreeMonoidalCategory G₀}
    {f g : BinarySentence G₁ a b} (x : BinaryWord₂.Symbol G₁ f g) (hx : IsWordSymbol x)
    (hf : IsStructural f) (hg : IsStructural g) :
    ∃ h : structuralTight o f hf = structuralTight o g hg,
      ((BordismBicat 1).evalSymbol₂ o m x).hom = TwoBordism.Class.ofDiffeo
        ((structuralDiffeo o m f hf).trans
          ((companionCast h).trans (structuralDiffeo o m g hg).symm)) :=
  eq_ofDiffeo_of_isCanonical _ _ (structuralMark_hom o m f hf) (structuralMark_hom o m g hg)
    (isCanonical_evalSymbol₂ o m x hx hf hg)

end ShortProofs.TuraevViroExtended.Pieces

end
