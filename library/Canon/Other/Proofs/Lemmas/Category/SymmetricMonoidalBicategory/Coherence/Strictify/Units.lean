import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Composition
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TensorAdjunction

/-!
# The units of the structure equivalences match empty moves

A square on an equivalence and the square on its inverse compose to a square with identity sides,
so the units and counits of the equivalences of associators and unitors, read in front of a list,
match identifications of empty paths.
-/

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData

universe w v u t g

namespace BicatSquare

variable {B : Type u} [Bicategory.{w, v} B] {a b m : B} {f : a ⟶ b} {g : b ⟶ a}
  (j : WeakInverse f g) {u : a ⟶ m} {v : b ⟶ m} (s : BicatSquare u v f (𝟙 m))

/-- A square and the square on the inverse compose to identity sides along the unit, by the zigzag
of the unit and the counit. -/
theorem isNatural_unit_comp_inverse
    (hj : leftZigzag j.unit.hom j.counit.hom = (λ_ f).hom ≫ (ρ_ f).inv) :
    IsNatural (idSides u) (comp s (whiskerLeftIso g ((ρ_ u).symm ≪≫ s.symm) ≪≫
      (α_ g f v).symm ≪≫ whiskerRightIso j.counit v ≪≫ λ_ v ≪≫ (ρ_ v).symm)) j.unit.hom
          (λ_ (𝟙 m)).inv := by
  dsimp [IsNatural, whiskerLeftIso, whiskerRightIso]
  calc _ = 𝟙 _ ⊗≫ (j.unit.hom ▷ u ≫ (f ≫ g) ◁ ((ρ_ u).inv ≫ s.inv)) ⊗≫
        f ◁ j.counit.hom ▷ v ⊗≫ s.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ s.inv ⊗≫ leftZigzag j.unit.hom j.counit.hom ▷ v ⊗≫ s.hom ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; dsimp [leftZigzag]; bicategory
    _ = 𝟙 _ ⊗≫ (s.inv ≫ s.hom) ⊗≫ 𝟙 _ := by rw [hj]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- The square on the inverse and the square compose to identity sides along the counit. -/
theorem isNatural_counit_comp_inverse :
    IsNatural (comp (whiskerLeftIso g ((ρ_ u).symm ≪≫ s.symm) ≪≫
      (α_ g f v).symm ≪≫ whiskerRightIso j.counit v ≪≫ λ_ v ≪≫ (ρ_ v).symm) s)
          (idSides v) j.counit.hom (λ_ (𝟙 m)).hom := by
  dsimp [IsNatural, whiskerLeftIso, whiskerRightIso]
  calc _ = 𝟙 _ ⊗≫ j.counit.hom ▷ v ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ g ◁ (s.hom ≫ s.inv) ⊗≫ j.counit.hom ▷ v ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]; bicategory
    _ = _ := by bicategory

end BicatSquare

/-- The zigzag of an equivalence tensored on the right with an identity. -/
theorem WeakInverse.leftZigzag_tensorRight {B : Type u} [Bicategory.{w, v} B]
    [SymmetricMonoidalBicategoryData B] {a b : B} (e : a ≌ b) (L : B) :
    leftZigzag ((WeakInverse.ofEquivalence e).tensorRight L).unit.hom
        ((WeakInverse.ofEquivalence e).tensorRight L).counit.hom =
      (λ_ (tensorHom e.hom (𝟙 L))).hom ≫ (ρ_ (tensorHom e.hom (𝟙 L))).inv := by
  refine Eq.trans ?_ (BicatAdjunction.tensor
    (⟨e.unit.hom, e.counit.hom, e.left_triangle_hom, e.right_triangle_hom⟩ :
      Bicategory.Adjunction e.hom e.inv) (Bicategory.Adjunction.id L)).left_triangle
  congr 1
  · simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv]
    change _ ≫ tensorHom₂ e.unit.hom (𝟙 (𝟙 L)) ≫ tensorHom₂ (𝟙 _) (λ_ (𝟙 L)).inv ≫ _ = _
    rw [← Category.assoc (tensorHom₂ _ _), ← HomFunctor.tensorHom₂_comp, Category.comp_id,
      Category.id_comp]
    simp [BicatAdjunction.tensor, BicatAdjunction.prod, Bicategory.Adjunction.id]
  · simp only [Iso.trans_hom, Category.assoc]
    change _ ≫ tensorHom₂ (𝟙 _) (λ_ (𝟙 L)).hom ≫ tensorHom₂ e.counit.hom (𝟙 (𝟙 L)) ≫ _ = _
    rw [← Category.assoc (tensorHom₂ _ _), ← HomFunctor.tensorHom₂_comp, Category.comp_id,
      Category.id_comp]
    simp [BicatAdjunction.tensor, BicatAdjunction.prod, Bicategory.Adjunction.id]

section

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryData B] {a b L M : B}

/-- The unit of an equivalence read in front of `L` matches the unit of empty composition. -/
theorem BicatSquare.isNatural_unit_inverseSquare (e : a ≌ b) {u : tensorObj a L ⟶ M}
    {v : tensorObj b L ⟶ M} (s : BicatSquare u v (tensorHom e.hom (𝟙 L)) (𝟙 M)) :
    BicatSquare.IsNatural
      (BicatSquare.changeSides (tensorId a L).symm (Iso.refl _) (BicatSquare.idSides u))
      (BicatSquare.changeSides (compTensorRight e.hom e.inv L) (λ_ (𝟙 M)).symm.symm
        (BicatSquare.comp s (inverseSquare (WeakInverse.ofEquivalence e) s)))
      (tensorHom₂ e.unit.hom (𝟙 (𝟙 L))) (𝟙 (𝟙 M)) :=
  (BicatSquare.isNatural_unit_comp_inverse _ s
    (WeakInverse.leftZigzag_tensorRight e L)).changeSides
      (by
        simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Category.assoc]
        erw [Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
        rfl) (by simp)

/-- The counit of an equivalence read in front of `L` matches the unit of empty composition. -/
theorem BicatSquare.isNatural_counit_inverseSquare (e : a ≌ b) {u : tensorObj a L ⟶ M}
    {v : tensorObj b L ⟶ M} (s : BicatSquare u v (tensorHom e.hom (𝟙 L)) (𝟙 M)) :
    BicatSquare.IsNatural
      (BicatSquare.changeSides (compTensorRight e.inv e.hom L) (λ_ (𝟙 M)).symm.symm
        (BicatSquare.comp (inverseSquare (WeakInverse.ofEquivalence e) s) s))
      (BicatSquare.changeSides (tensorId b L).symm (Iso.refl _) (BicatSquare.idSides v))
      (tensorHom₂ e.counit.hom (𝟙 (𝟙 L))) (𝟙 (𝟙 M)) :=
  (BicatSquare.isNatural_counit_comp_inverse _ s).changeSides (by simp) (by simp)

end

namespace SymmetricMonoidalComputad.LayerReading

variable {O : Type t} {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
  {obj : O → B} {H : Word O → Word O → Type t}
  {hom : ∀ {a b : Word O}, H a b → (a.eval obj ⟶ b.eval obj)} {G : List O → List O → Type g}
  {layerHom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')}
  {R : LayerReading obj hom G layerHom}

/-- The unit of an identity's equivalence matches an empty move. -/
theorem matches_idUnit (x : Word O) (l : List O) :
    R.Matches (f := .id x) (g := .comp (.id x) (.idInv x)) (λ_ (𝟙 (x.eval obj))).inv l
      (𝟙 (𝟙 (nest obj (x.flatten l)))) :=
  Matches.inv (R := R) (f := .comp (.id x) (.id x)) (g := .id x)
    (η := λ_ (𝟙 (x.eval obj))) (l := l) (m := Iso.refl (𝟙 (nest obj (x.flatten l))))
    (matches_idComp (.id x) l)

/-- The counit of an identity's equivalence matches an empty move. -/
theorem matches_idCounit (x : Word O) (l : List O) :
    R.Matches (f := .comp (.idInv x) (.id x)) (g := .id x) (λ_ (𝟙 (x.eval obj))).hom l
      (𝟙 (𝟙 (nest obj (x.flatten l)))) :=
  matches_idComp (R := R) (.id x) l

/-- The unit of an associator matches an empty move. -/
theorem matches_assocUnit (x y z : Word O) (l : List O) :
    R.Matches (f := .id _) (g := .comp (.assoc x y z) (.assocInv x y z))
      (associator (x.eval obj) (y.eval obj) (z.eval obj)).unit.hom l
      (𝟙 (𝟙 (nest obj ((Word.tensor (.tensor x y) z).flatten l)))) :=
  BicatSquare.isNatural_unit_inverseSquare _ _

/-- The counit of an associator matches an empty move. -/
theorem matches_assocCounit (x y z : Word O) (l : List O) :
    R.Matches (f := .comp (.assocInv x y z) (.assoc x y z)) (g := .id _)
      (associator (x.eval obj) (y.eval obj) (z.eval obj)).counit.hom l
      (𝟙 (𝟙 (nest obj ((Word.tensor x (.tensor y z)).flatten l)))) :=
  BicatSquare.isNatural_counit_inverseSquare _ _

/-- The unit of a left unitor matches an empty move. -/
theorem matches_leftUnitorUnit (x : Word O) (l : List O) :
    R.Matches (f := .id _) (g := .comp (.leftUnitor x) (.leftUnitorInv x))
      (leftUnitor (x.eval obj)).unit.hom l
      (𝟙 (𝟙 (nest obj ((Word.tensor .unit x).flatten l)))) :=
  BicatSquare.isNatural_unit_inverseSquare _ _

/-- The counit of a left unitor matches an empty move. -/
theorem matches_leftUnitorCounit (x : Word O) (l : List O) :
    R.Matches (f := .comp (.leftUnitorInv x) (.leftUnitor x)) (g := .id _)
      (leftUnitor (x.eval obj)).counit.hom l (𝟙 (𝟙 (nest obj (x.flatten l)))) :=
  BicatSquare.isNatural_counit_inverseSquare _ _

/-- The unit of a right unitor matches an empty move. -/
theorem matches_rightUnitorUnit (x : Word O) (l : List O) :
    R.Matches (f := .id _) (g := .comp (.rightUnitor x) (.rightUnitorInv x))
      (rightUnitor (x.eval obj)).unit.hom l (𝟙 (𝟙 (nest obj (x.flatten l)))) :=
  BicatSquare.isNatural_unit_inverseSquare _ _

/-- The counit of a right unitor matches an empty move. -/
theorem matches_rightUnitorCounit (x : Word O) (l : List O) :
    R.Matches (f := .comp (.rightUnitorInv x) (.rightUnitor x)) (g := .id _)
      (rightUnitor (x.eval obj)).counit.hom l
      (𝟙 (𝟙 (nest obj ((Word.tensor x .unit).flatten l)))) :=
  BicatSquare.isNatural_counit_inverseSquare _ _

end SymmetricMonoidalComputad.LayerReading

end Canon
