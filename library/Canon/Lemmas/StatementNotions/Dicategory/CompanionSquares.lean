/-
The squares of 1-morphisms that isomorphisms of 1-cells of a dicategory object fill.
-/
import Canon.Lemmas.StatementNotions.Dicategory.Correspondence

/-!
# Squares of companions

An isomorphism of 1-cells over isomorphisms of 0-cells fills a square of 1-morphisms, whose vertical
sides are the 1-morphisms that the isomorphisms of 0-cells give.

## Main definitions

* `StatementNotions.HomotopyTwoCategory.companionHom`: the 1-morphism that an isomorphism of 0-cells
  gives.
* `StatementNotions.HomotopyTwoCategory.companionSquare`: the 2-morphism that fills the square of an
  isomorphism of 1-cells.

## Main results

* `StatementNotions.HomotopyTwoCategory.companionSquare_naturality`: squares are natural.
* `StatementNotions.HomotopyTwoCategory.companionSquare_id`,
  `StatementNotions.HomotopyTwoCategory.companionSquare_comp`: squares of identities and composites.
-/

universe u v

noncomputable section

open CategoryTheory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory

namespace StatementNotions.HomotopyTwoCategory

open HomBicategory HomotopyOneCategory CellClasses

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K}
  {a b c a' b' c' : HomotopyTwoCategory C}

/-- The source of a composite of isomorphisms. -/
theorem source_mapH {X X' Y Y' : C.C₁.carrier} {p : X ⟶ X'} {q : Y ⟶ Y'}
    (w : IsEqUpTo (C.t₀.toFunctor.map p) (C.s₀.toFunctor.map q)) :
    IsEqUpTo (C.s₀.toFunctor.map (mapH p q w)) (C.s₀.toFunctor.map p) :=
  isEqUpTo_map (congrArg Hom.toFunctor C.hcomp_source) _

/-- The target of a composite of isomorphisms. -/
theorem target_mapH {X X' Y Y' : C.C₁.carrier} {p : X ⟶ X'} {q : Y ⟶ Y'}
    (w : IsEqUpTo (C.t₀.toFunctor.map p) (C.s₀.toFunctor.map q)) :
    IsEqUpTo (C.t₀.toFunctor.map (mapH p q w)) (C.t₀.toFunctor.map q) :=
  isEqUpTo_map (congrArg Hom.toFunctor C.hcomp_target) _

/-- Composites of equal isomorphisms are equal. -/
theorem mapH_congr {X X' Y Y' : C.C₁.carrier} {p p' : X ⟶ X'} {q q' : Y ⟶ Y'} (hp : p = p')
    (hq : q = q') (w : IsEqUpTo (C.t₀.toFunctor.map p) (C.s₀.toFunctor.map q))
    (w' : IsEqUpTo (C.t₀.toFunctor.map p') (C.s₀.toFunctor.map q')) :
    mapH p q w = mapH p' q' w' := by
  subst hp hq
  rfl

/-- The 1-morphism that an isomorphism of 0-cells gives. -/
def companionHom (φ : a.cell ⟶ a'.cell) : a ⟶ a' := ⟨companionOne φ⟩

/-- The isomorphism `i` of 1-cells is over the isomorphisms `φ` of sources and `ψ` of targets. -/
def IsOver {D : a ⟶ b} {E : a' ⟶ b'} (φ : a.cell ⟶ a'.cell) (ψ : b.cell ⟶ b'.cell)
    (i : D.as.1 ⟶ E.as.1) : Prop :=
  IsEqUpTo (C.s₀.toFunctor.map i) φ ∧ IsEqUpTo (C.t₀.toFunctor.map i) ψ

/-- The isomorphism from an identity to the 1-morphism of an isomorphism `φ` of 0-cells. -/
def companionArrow (φ : a.cell ⟶ a'.cell) : (𝟙 a : a ⟶ a).as.1 ⟶ (companionHom φ).as.1 :=
  (hasSquare_companionOne φ).choose.hom

/-- It is over an identity and `φ`. -/
theorem isOver_companionArrow (φ : a.cell ⟶ a'.cell) :
    IsOver (𝟙 a.cell) φ (companionArrow φ) :=
  (hasSquare_companionOne φ).choose_spec

/-- An identity is over identities. -/
theorem isOver_id (D : a ⟶ b) : IsOver (𝟙 a.cell) (𝟙 b.cell) (𝟙 D.as.1) :=
  ⟨(isEqUpTo_of_eq (C.s₀.toFunctor.map_id _)).trans (isEqUpTo_id D.as.2.1),
    (isEqUpTo_of_eq (C.t₀.toFunctor.map_id _)).trans (isEqUpTo_id D.as.2.2)⟩

/-- The identity of an isomorphism `φ` is over `φ` and `φ`. -/
theorem isOver_idMap (φ : a.cell ⟶ a'.cell) :
    IsOver (D := 𝟙 a) (E := 𝟙 a') φ φ (C.id₁.toFunctor.map φ) :=
  ⟨isEqUpTo_map (congrArg Hom.toFunctor C.id₁_source) _,
    isEqUpTo_map (congrArg Hom.toFunctor C.id₁_target) _⟩

section

variable {D : a ⟶ b} {E : a' ⟶ b'} {φ : a.cell ⟶ a'.cell} {ψ : b.cell ⟶ b'.cell}
  {i : D.as.1 ⟶ E.as.1}

/-- Isomorphisms over a common one are composable. -/
theorem IsOver.composable (h : IsOver φ ψ i) {D' : b ⟶ c} {E' : b' ⟶ c'} {χ : c.cell ⟶ c'.cell}
    {j : D'.as.1 ⟶ E'.as.1} (h' : IsOver ψ χ j) :
    IsEqUpTo (C.t₀.toFunctor.map i) (C.s₀.toFunctor.map j) :=
  h.2.trans h'.1.symm

/-- The composite of isomorphisms over `φ`, `ψ` and `χ`. -/
theorem IsOver.mapH (h : IsOver φ ψ i) {D' : b ⟶ c} {E' : b' ⟶ c'} {χ : c.cell ⟶ c'.cell}
    {j : D'.as.1 ⟶ E'.as.1} (h' : IsOver ψ χ j) :
    IsOver (D := D ≫ D') (E := E ≫ E') φ χ (CellClasses.mapH i j (h.composable h')) :=
  ⟨(source_mapH _).trans h.1, (target_mapH _).trans h'.2⟩

/-- The isomorphism `x` of 1-morphisms, moved along the isomorphisms `p` and `q` of 1-cells. -/
def transport {D E : a ⟶ b} {D' E' : a' ⟶ b'} {p : D.as.1 ⟶ D'.as.1} {q : E.as.1 ⟶ E'.as.1}
    (hp : IsOver φ ψ p) (hq : IsOver φ ψ q) (x : D ≅ E) : D' ≅ E' :=
  (exists_iso_corresponds p q (hp.1.trans hq.1.symm) (hp.2.trans hq.2.symm) x).choose

/-- It corresponds to `x`. -/
theorem corresponds_transport {D E : a ⟶ b} {D' E' : a' ⟶ b'} {p : D.as.1 ⟶ D'.as.1}
    {q : E.as.1 ⟶ E'.as.1} (hp : IsOver φ ψ p) (hq : IsOver φ ψ q) (x : D ≅ E) :
    Corresponds p q x.hom (transport hp hq x).hom :=
  (exists_iso_corresponds p q (hp.1.trans hq.1.symm) (hp.2.trans hq.2.symm) x).choose_spec

/-- The 2-morphism that fills the square of an isomorphism `i` of 1-cells over `φ` and `ψ`: the
exchange of identities, moved along `i` and the isomorphisms of identities with the 1-morphisms of
`φ` and `ψ`. -/
def companionSquare (h : IsOver φ ψ i) : D ≫ companionHom ψ ≅ companionHom φ ≫ E :=
  transport (D := D ≫ 𝟙 b) (D' := D ≫ companionHom ψ) (E := 𝟙 a ≫ D) (E' := companionHom φ ≫ E)
    ((isOver_id D).mapH (isOver_companionArrow ψ)) ((isOver_companionArrow φ).mapH h)
    (ρ_ D ≪≫ (λ_ D).symm)

/-- It corresponds to the exchange of identities. -/
theorem isSquare_companionSquare (h : IsOver φ ψ i) : Corresponds (D := D ≫ 𝟙 b)
    (D' := D ≫ companionHom ψ) (E := 𝟙 a ≫ D) (E' := companionHom φ ≫ E)
    (mapH (𝟙 D.as.1) (companionArrow ψ) ((isOver_id D).composable (isOver_companionArrow ψ)))
    (mapH (companionArrow φ) i ((isOver_companionArrow φ).composable h)) ((ρ_ D).hom ≫ (λ_ D).inv)
    (companionSquare h).hom :=
  corresponds_transport (D := D ≫ 𝟙 b) (D' := D ≫ companionHom ψ) (E := 𝟙 a ≫ D)
    (E' := companionHom φ ≫ E) _ _ (ρ_ D ≪≫ (λ_ D).symm)

/-- Squares are natural. -/
theorem companionSquare_naturality (h : IsOver φ ψ i) {D' : a ⟶ b} {E' : a' ⟶ b'}
    {i' : D'.as.1 ⟶ E'.as.1} (h' : IsOver φ ψ i') {x : D ⟶ D'} {y : E ⟶ E'}
    (hxy : Corresponds i i' x y) : x ▷ companionHom ψ ≫ (companionSquare h').hom =
      (companionSquare h).hom ≫ companionHom φ ◁ y := by
  refine (((corresponds_self x).whiskerRight ((isOver_id D).composable (isOver_companionArrow ψ))
    _).comp (isSquare_companionSquare h')).unique ?_
  have := (isSquare_companionSquare h).comp (hxy.whiskerLeft
    ((isOver_companionArrow φ).composable h) ((isOver_companionArrow φ).composable h'))
  convert this using 1
  simp

end

/-- The square of identities. -/
theorem companionSquare_id (φ : a.cell ⟶ a'.cell) : (companionSquare (isOver_idMap φ)).hom =
    (λ_ (companionHom φ)).hom ≫ (ρ_ (companionHom φ)).inv := by
  have h := isOver_companionArrow φ
  have h' := isOver_idMap φ
  have w := (isOver_idMap (𝟙 a.cell)).composable h
  have k := (corresponds_leftUnitor (companionArrow φ) h.1 w).comp
    ((corresponds_rightUnitor (companionArrow φ) h.2 (h.composable h')).symm
      ((h.mapH h').1.trans h.1.symm) ((h.mapH h').2.trans h.2.symm))
  have e : C.id₁.toFunctor.map (𝟙 a.cell) = 𝟙 _ := C.id₁.toFunctor.map_id _
  exact (isSquare_companionSquare h').unique
    (k.congr (mapH_congr e rfl _ _) rfl (by rw [unitors_equal, unitors_inv_equal]))

/-- Squares compose. -/
theorem companionSquare_comp {D : a ⟶ b} {E : a' ⟶ b'} {D' : b ⟶ c} {E' : b' ⟶ c'}
    {φ : a.cell ⟶ a'.cell} {ψ : b.cell ⟶ b'.cell} {χ : c.cell ⟶ c'.cell} {i : D.as.1 ⟶ E.as.1}
    {j : D'.as.1 ⟶ E'.as.1} (h : IsOver φ ψ i) (h' : IsOver ψ χ j) :
    (companionSquare (h.mapH h')).hom =
      (α_ D D' (companionHom χ)).hom ≫ D ◁ (companionSquare h').hom ≫
        (α_ D (companionHom ψ) E').inv ≫ (companionSquare h).hom ▷ E' ≫
          (α_ (companionHom φ) E E').hom := by
  have hφ := isOver_companionArrow φ
  have hψ := isOver_companionArrow ψ
  have hχ := isOver_companionArrow χ
  have hD := isOver_id D
  have hD' := isOver_id D'
  have k₁ := corresponds_associator (F := 𝟙 c) (F' := companionHom χ) (𝟙 D.as.1) (𝟙 D'.as.1)
    (companionArrow χ) (hD.composable hD') (hD'.composable hχ)
    ((hD.mapH hD').composable hχ) (hD.composable (hD'.mapH hχ))
  have k₂ := (isSquare_companionSquare h').whiskerLeft (hD.composable (hD'.mapH hχ))
    (hD.composable (hψ.mapH h'))
  have k₃ := (corresponds_associator (E := 𝟙 b) (E' := companionHom ψ) (𝟙 D.as.1)
    (companionArrow ψ) j (hD.composable hψ) (hψ.composable h') ((hD.mapH hψ).composable h')
      (hD.composable (hψ.mapH h'))).symm
        (((hD.mapH hψ).mapH h').1.trans (hD.mapH (hψ.mapH h')).1.symm)
        (((hD.mapH hψ).mapH h').2.trans (hD.mapH (hψ.mapH h')).2.symm)
  have k₄ := (isSquare_companionSquare h).whiskerRight ((hD.mapH hψ).composable h')
    ((hφ.mapH h).composable h')
  have k₅ := corresponds_associator (D := 𝟙 a) (D' := companionHom φ) (companionArrow φ) i j
    (hφ.composable h) (h.composable h') ((hφ.mapH h).composable h')
      (hφ.composable (h.mapH h'))
  have e : mapH (𝟙 D.as.1) (𝟙 D'.as.1) (hD.composable hD') = 𝟙 _ := C.hcomp.toFunctor.map_id _
  refine (isSquare_companionSquare _).unique
    ((k₁.comp (k₂.comp (k₃.comp (k₄.comp k₅)))).congr (mapH_congr e rfl _ _) rfl ?_)
  simp only [whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-- A 2-morphism to an identity passes the square. -/
theorem companionSquare_unit {D : a ⟶ a} {E : a' ⟶ a'} {φ : a.cell ⟶ a'.cell}
    {i : D.as.1 ⟶ E.as.1} (h : IsOver φ φ i) {x : D ⟶ 𝟙 a} {y : E ⟶ 𝟙 a'}
    (hxy : Corresponds i (C.id₁.toFunctor.map φ) x y) :
    (companionSquare h).hom ≫ companionHom φ ◁ y =
      x ▷ companionHom φ ≫ (λ_ (companionHom φ)).hom ≫ (ρ_ (companionHom φ)).inv :=
  (companionSquare_naturality h (isOver_idMap φ) hxy).symm.trans
    (congrArg (x ▷ companionHom φ ≫ ·) (companionSquare_id φ))

/-- A 2-morphism to a composite passes the square. -/
theorem companionSquare_split {D : a ⟶ b} {E : a' ⟶ b'} {D' : b ⟶ c} {E' : b' ⟶ c'}
    {φ : a.cell ⟶ a'.cell} {ψ : b.cell ⟶ b'.cell} {χ : c.cell ⟶ c'.cell} {i : D.as.1 ⟶ E.as.1}
    {j : D'.as.1 ⟶ E'.as.1} (h : IsOver φ ψ i) (h' : IsOver ψ χ j) {F : a ⟶ c} {F' : a' ⟶ c'}
    {k : F.as.1 ⟶ F'.as.1} (hk : IsOver φ χ k) {x : F ⟶ D ≫ D'} {y : F' ⟶ E ≫ E'}
    (hxy : Corresponds k (mapH i j (h.composable h')) x y) :
    (companionSquare hk).hom ≫ companionHom φ ◁ y = x ▷ companionHom χ ≫
      (α_ D D' (companionHom χ)).hom ≫ D ◁ (companionSquare h').hom ≫
        (α_ D (companionHom ψ) E').inv ≫ (companionSquare h).hom ▷ E' ≫
          (α_ (companionHom φ) E E').hom :=
  (companionSquare_naturality hk (h.mapH h') hxy).symm.trans
    (congrArg (x ▷ companionHom χ ≫ ·) (companionSquare_comp h h'))

end StatementNotions.HomotopyTwoCategory
