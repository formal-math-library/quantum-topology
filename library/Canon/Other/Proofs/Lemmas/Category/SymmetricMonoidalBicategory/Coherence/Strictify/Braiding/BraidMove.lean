import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.BraidTransport
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.BraidSlides
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Zigzags.Identities

/-!
# The braid move matches the naturality of a braiding at a braiding

Read in front of a list, the exchange of the first two of three letters and that of the last two
are the squares which carry exchanges of three factors past a further factor. So the braid relation
of three factors matches the braid move, and with it the naturality cell of a braiding in a
braiding of two letters.

## Main results

* `SymmetricMonoidalComputad.LayerReading.isMatched_braidTriple`.
* `SymmetricMonoidalComputad.LayerReading.isMatched_braidingNat_braiding_letters`.
-/

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData
open SymmetricMonoidalBicategory

universe w v u t g

namespace BicatSquare

variable {B : Type u} [Bicategory.{w, v} B] {p₀ p₁ p₂ p₃ q₁ q₂ n₀ n : B}

/-- A composite of squares read onto the far ends of their lower sides, the first inverted, is
their composite with the inverse of the first lower side inserted. -/
theorem changeSides_comp_invert {t₀ : p₁ ⟶ p₀} {t₀' : p₀ ⟶ p₁} (i : WeakInverse t₀ t₀')
    (e : q₁ ≌ n₀) {m₀ : p₁ ⟶ q₁} {W₀ : p₀ ⟶ n₀} (Q₀ : BicatSquare m₀ W₀ t₀ e.hom)
    {s : p₁ ⟶ p₂} {m : p₂ ⟶ q₂} {s' : q₁ ⟶ q₂} (N : BicatSquare m₀ m s s') {t : p₂ ⟶ p₃}
    {k : q₂ ⟶ n} {W : p₃ ⟶ n} (Q : BicatSquare m W t k) {F : p₁ ⟶ p₃} {F' : p₀ ⟶ p₃}
    (C : s ≫ t ≅ F) (C' : t₀' ≫ F ≅ F') :
    changeSides C' (λ_ ((e.inv ≫ s' ≫ k) ≫ 𝟙 n))
        (BicatSquare.comp
          (whiskerLeftIso t₀' ((ρ_ (m₀ ≫ e.hom)).symm ≪≫
              ((Q₀ : t₀ ≫ W₀ ≅ m₀ ≫ e.hom) ≪≫ (ρ_ _).symm).symm) ≪≫
            (α_ _ _ _).symm ≪≫ whiskerRightIso i.counit W₀ ≪≫ λ_ W₀ ≪≫ (ρ_ W₀).symm :
              BicatSquare W₀ (m₀ ≫ e.hom) t₀' (𝟙 n₀))
          (changeSides C (α_ _ _ _ ≪≫ whiskerLeftIso (e.inv ≫ s' ≫ k) (λ_ (𝟙 n)))
            (BicatSquare.comp
              (changeSides (Iso.refl s) (ρ_ (e.inv ≫ s' ≫ k)).symm
                (BicatSquare.paste N ((λ_ _).symm ≪≫ whiskerRightIso e.unit _ ≪≫ α_ _ _ _ :
                  BicatSquare e.hom k s' (e.inv ≫ s' ≫ k))))
              ((Q : t ≫ W ≅ m ≫ k) ≪≫ (ρ_ _).symm : BicatSquare (m ≫ k) W t (𝟙 n))))) =
      changeSides (Iso.refl _) (ρ_ (e.inv ≫ s' ≫ k)).symm
        (changeSides (whiskerLeftIso t₀' C ≪≫ C') (Iso.refl _)
          ((invert Q₀ i (.ofEquivalence e)).comp (BicatSquare.comp N Q))) := by
  ext
  dsimp [invert, whiskerLeftIso, whiskerRightIso]
  bicategory

/-- Three composed squares, each with the unitor put behind its lower side, are their composite
with one unitor behind the last lower side. -/
theorem changeSides_comp₃_rightUnitor {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : B} {u₀ : a₀ ⟶ b₀} {u₁ : a₁ ⟶ b₁}
    {u₂ : a₂ ⟶ b₂} {u₃ : a₃ ⟶ b₃} {f₁ : a₀ ⟶ a₁} {f₂ : a₁ ⟶ a₂} {f₃ : a₂ ⟶ a₃} {g₁ : b₀ ⟶ b₁}
    {g₂ : b₁ ⟶ b₂} {g₃ : b₂ ⟶ b₃} {F' : a₁ ⟶ a₃} {F : a₀ ⟶ a₃} (C' : f₂ ≫ f₃ ≅ F')
    (C : f₁ ≫ F' ≅ F) (s : BicatSquare u₀ u₁ f₁ g₁) (t : BicatSquare u₁ u₂ f₂ g₂)
    (r : BicatSquare u₂ u₃ f₃ g₃) :
    changeSides C
        (whiskerLeftIso g₁ (λ_ (g₂ ≫ g₃ ≫ 𝟙 b₃)).symm ≪≫ (α_ _ _ _).symm).symm
        (BicatSquare.comp (changeSides (Iso.refl f₁) (ρ_ g₁).symm s)
          (changeSides C' (whiskerLeftIso g₂ (λ_ (g₃ ≫ 𝟙 b₃)).symm ≪≫ (α_ _ _ _).symm).symm
            (BicatSquare.comp (changeSides (Iso.refl f₂) (ρ_ g₂).symm t)
              (changeSides (Iso.refl f₃) (ρ_ g₃).symm r)))) =
      changeSides (whiskerLeftIso f₁ C' ≪≫ C)
        (whiskerLeftIso g₁ (whiskerLeftIso g₂ (ρ_ g₃).symm))
        (BicatSquare.comp s (BicatSquare.comp t r)) := by
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  bicategory

end BicatSquare

namespace SymmetricMonoidalBicategoryData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryData B]

/-- A right unitor tensored on the left is a right unitor, through the comparisons of composites
and identities. -/
theorem tensorIso_rightUnitor_trans_compTensorLeft {M : Type u} [Bicategory.{w, v} M]
    [SymmetricMonoidalBicategory M] (x : M) {p q : M} (f : p ⟶ q) :
    tensorIso (Iso.refl (𝟙 x)) (ρ_ f).symm ≪≫
        (whiskerLeftIso (tensorHom (𝟙 x) f) (tensorId x q).symm ≪≫
          compTensorLeft x f (𝟙 q)).symm =
      (ρ_ (tensorHom (𝟙 x) f)).symm := by
  have h : tensorHom₂ (𝟙 (𝟙 x)) (ρ_ f).hom ≫ tensorHom₂ (𝟙 (𝟙 x)) (ρ_ f).inv = 𝟙 _ := by
    rw [← HomFunctor.tensorHom₂_comp, Category.comp_id, Iso.hom_inv_id, HomFunctor.tensorHom₂_id]
  ext
  rw [← cancel_epi (ρ_ (tensorHom (𝟙 x) f)).hom, Iso.symm_hom (ρ_ (tensorHom (𝟙 x) f)),
    Iso.hom_inv_id, ← compTensorLeft_comp_id x f]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
    Category.assoc]
  change _ ≫ _ ≫ _ ≫ _ ≫ tensorHom₂ (𝟙 (𝟙 x)) (ρ_ f).inv ≫ _ = _
  rw [reassoc_of% h]
  simp only [Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom]

/-- The naturality of the braiding at a braiding is the braid relation of three factors carried
along the splittings of the braidings with a product in the second place. -/
theorem braidingNat_eq_braidTriple (a b c : B) :
    braidingNat (𝟙 a) (braiding b c) =
      whiskerLeftIso (tensorHom (𝟙 a) (braiding b c)) (braidingSplitForward a c b) ≪≫
      whiskerLeftIso _ (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (braidTriple a b c).symm _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (α_ _ _ _) ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _)) ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _
        (α_ _ _ _ ≪≫ whiskerLeftIso _ (associator c b a).unit.symm ≪≫ ρ_ _))) ≪≫
      whiskerLeftIso _ (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (braidingSplitForward a b c).symm _ := by
  ext
  dsimp [braidTriple, braidingSplitForward, whiskerLeftIso, whiskerRightIso]
  generalize hexagonExchange a b c = X
  generalize hexagonExchange a c b = X'
  generalize braidingNat (𝟙 a) (braiding b c) = N
  symm
  calc
    _ = 𝟙 _ ⊗≫ tensorHom (𝟙 a) (braiding b c) ◁ braiding a (tensorObj c b) ◁
            (associator c b a).unit.hom ⊗≫
          tensorHom (𝟙 a) (braiding b c) ◁ (X'.inv ≫ X'.hom) ▷ (associator c b a).inv ⊗≫
          N.hom ▷ ((associator c b a).hom ≫ (associator c b a).inv) ⊗≫
          braiding a (tensorObj b c) ◁ ((associator b c a).unit.hom ▷
            (tensorHom (braiding b c) (𝟙 a) ≫ (associator c b a).hom ≫ (associator c b a).inv)) ⊗≫
          (X.inv ▷ ((associator b c a).inv ≫ tensorHom (braiding b c) (𝟙 a) ≫
              (associator c b a).hom ≫ (associator c b a).inv) ≫
            (swapHead a b c ≫ tensorHom (𝟙 b) (braiding a c)) ◁
              ((associator b c a).inv ◁ tensorHom (braiding b c) (𝟙 a) ◁
                (associator c b a).unit.inv)) ⊗≫
          X.hom ▷ ((associator b c a).inv ≫ tensorHom (braiding b c) (𝟙 a)) ⊗≫
          braiding a (tensorObj b c) ◁ (associator b c a).unit.inv ▷
            tensorHom (braiding b c) (𝟙 a) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ tensorHom (𝟙 a) (braiding b c) ◁ braiding a (tensorObj c b) ◁
            (associator c b a).unit.hom ⊗≫
          N.hom ▷ ((associator c b a).hom ≫ (associator c b a).inv) ⊗≫
          braiding a (tensorObj b c) ◁
            ((associator b c a).unit.hom ▷
                (tensorHom (braiding b c) (𝟙 a) ≫ (associator c b a).hom ≫
                  (associator c b a).inv) ≫
              ((associator b c a).hom ≫ (associator b c a).inv) ◁
                tensorHom (braiding b c) (𝟙 a) ◁ (associator c b a).unit.inv) ⊗≫
          (X.inv ≫ X.hom) ▷ ((associator b c a).inv ≫ tensorHom (braiding b c) (𝟙 a)) ⊗≫
          braiding a (tensorObj b c) ◁ (associator b c a).unit.inv ▷
            tensorHom (braiding b c) (𝟙 a) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ tensorHom (𝟙 a) (braiding b c) ◁ braiding a (tensorObj c b) ◁
            (associator c b a).unit.hom ⊗≫
          (N.hom ▷ ((associator c b a).hom ≫ (associator c b a).inv) ≫
            (braiding a (tensorObj b c) ≫ tensorHom (braiding b c) (𝟙 a)) ◁
              (associator c b a).unit.inv) ⊗≫
          braiding a (tensorObj b c) ◁
            (((associator b c a).unit.hom ≫ (associator b c a).unit.inv) ▷
              tensorHom (braiding b c) (𝟙 a)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ (tensorHom (𝟙 a) (braiding b c) ≫ braiding a (tensorObj c b)) ◁
            ((associator c b a).unit.hom ≫ (associator c b a).unit.inv) ⊗≫ N.hom ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, Iso.hom_inv_id]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

variable (a b c d : B)

/-- The reading of three letters as the bracketing of four factors, identities removed. -/
abbrev chartReadingIso :
    (associator a (tensorObj b c) d).hom ≫
        tensorHom (𝟙 a) ((associator b c d).hom ≫ tensorHom (𝟙 b) (𝟙 (tensorObj c d)) ≫ 𝟙 _) ≫
          𝟙 _ ≅ chartTriple a b c d :=
  whiskerLeftIso _ (ρ_ _ ≪≫ tensorIso (Iso.refl (𝟙 a)) (associatorReadingIso b c d))

end SymmetricMonoidalBicategoryData

namespace SymmetricMonoidalComputad.PathReading

variable {O : Type t} {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
  {obj : O → B} {G : List O → List O → Type g}
  {layerHom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')}

/-- The exchange of the first two of three letters reads as the square which carries it past a
further factor. -/
theorem isCompatible_swapHead (x y z : O) (l : List O) :
    BicatSquare.IsCompatible
      (((assocInv (G := G) (layerHom := layerHom) (.of x) (.of y) (.of z)).comp
        (((swap x y).tensor (id (.of z))).comp (assoc (.of y) (.of x) (.of z)))).square l)
      (BicatSquare.changeSides (Iso.refl _) (ρ_ _).symm
        (chartTripleHead (obj x) (obj y) (obj z) (nest obj l)))
      (chartReadingIso (obj x) (obj y) (obj z) (nest obj l))
      (chartReadingIso (obj y) (obj x) (obj z) (nest obj l)) := by
  let P : ∀ p q : O, _ := fun p q =>
    whiskerLeftIso (associator (tensorObj (obj p) (obj q)) (obj z) (nest obj l)).hom
      (whiskerRightIso (tensorId (tensorObj (obj p) (obj q)) (nest obj (z :: l))) _ ≪≫ λ_ _ ≪≫
        associatorReadingIso (obj p) (obj q) (nest obj (z :: l)))
  have hA₀ := isCompatible_inverseSquare
    (.ofEquivalence (associator (obj x) (obj y) (obj z)))
    (isCompatible_assoc (G := G) (layerHom := layerHom) x y z l)
  have hT : BicatSquare.IsCompatible
      (((swap (obj := obj) (G := G) (layerHom := layerHom) x y).tensor (id (.of z))).square l)
      (BicatSquare.changeSides (Iso.refl _) (ρ_ _).symm
        (BicatSquare.paste (associatorNatFirst (braiding (obj x) (obj y)) (obj z) (nest obj l))
          (swapHeadSquare (obj x) (obj y) (tensorObj (obj z) (nest obj l)))))
      (P x y) (P y x) := by
    have k := (isCompatible_tensor_id
        (swap (obj := obj) (G := G) (layerHom := layerHom) x y) z l).trans
      ((BicatSquare.isCompatible_changeEnds
        (associatorReadingIso (obj x) (obj y) (nest obj (z :: l))).symm
        (associatorReadingIso (obj y) (obj x) (nest obj (z :: l))).symm
        (BicatSquare.changeSides (Iso.refl _) (ρ_ _).symm
          (swapHeadSquare (obj x) (obj y) (nest obj (z :: l))))).symm.pasteLeft
            (associatorNatFirst (braiding (obj x) (obj y)) (obj z) (nest obj l)))
    have e : LayerReading.tensorPathSquare
          ((swap (obj := obj) (G := G) (layerHom := layerHom) x y).square (z :: l))
          (Layers.nil (z :: l)) =
        (swap (obj := obj) (G := G) (layerHom := layerHom) x y).square (z :: l) :=
      BicatSquare.IsNatural.eq_of_id (LayerReading.isNatural_tensorPathSquare_nil
        ((swap (obj := obj) (G := G) (layerHom := layerHom) x y).square (z :: l)))
    rw [← e] at k
    have e' : BicatSquare.paste
          (associatorNatFirst (braiding (obj x) (obj y)) (obj z) (nest obj l))
          (BicatSquare.changeSides (Iso.refl _) (ρ_ _).symm
            (swapHeadSquare (obj x) (obj y) (nest obj (z :: l)))) =
        BicatSquare.changeSides (Iso.refl _) (ρ_ _).symm
          (BicatSquare.paste (associatorNatFirst (braiding (obj x) (obj y)) (obj z) (nest obj l))
            (swapHeadSquare (obj x) (obj y) (nest obj (z :: l)))) := by
      rw [← BicatSquare.paste_changeSides (q := Iso.refl _), BicatSquare.changeSides_refl]
    rw [e'] at k
    refine (congrArg₂ (fun p q => BicatSquare.IsCompatible _ _ p q) ?_ ?_).mp k <;>
      ext <;> simp [P, readingBesideIso, whiskerLeftIso]
  have h := ((hA₀.comp
    ((hT.comp (isCompatible_assoc (G := G) (layerHom := layerHom) y x z l)).changeSides
      (compTensorRight _ _ _) (Layers.evalAppend obj layerHom
        (Layers.single (.swap x y (z :: l))) (.nil _)).symm)).changeSides
      (compTensorRight _ _ _) (Layers.evalAppend obj layerHom (.nil _)
        (Layers.single (.swap x y (z :: l)))).symm)
  exact (congrArg (fun t => BicatSquare.IsCompatible _ t _ _)
    (BicatSquare.changeSides_comp_invert
      ((WeakInverse.ofEquivalence (associator (obj x) (obj y) (obj z))).tensorRight (nest obj l))
      (associator (obj x) (obj y) (tensorObj (obj z) (nest obj l)))
      (pentagonator (obj x) (obj y) (obj z) (nest obj l))
      (associatorNatFirst (braiding (obj x) (obj y)) (obj z) (nest obj l))
      (pentagonator (obj y) (obj x) (obj z) (nest obj l))
      (compTensorRight _ _ _) (compTensorRight _ _ _))).mp h

/-- The exchange of the last two of three letters reads as the square which carries it past a
further factor. -/
theorem isCompatible_swapTail (x y z : O) (l : List O) :
    BicatSquare.IsCompatible
      (((id (G := G) (layerHom := layerHom) (.of x)).tensor (swap y z)).square l)
      (BicatSquare.changeSides (Iso.refl _) (ρ_ _).symm
        (chartTripleTail (obj x) (obj y) (obj z) (nest obj l)))
      (chartReadingIso (obj x) (obj y) (obj z) (nest obj l))
      (chartReadingIso (obj x) (obj z) (obj y) (nest obj l)) := by
  have h₁ := ((BicatSquare.isCompatible_refl (BicatSquare.id (𝟙 (obj x)))).tensor
    (BicatSquare.isCompatible_changeEnds
      (associatorReadingIso (obj y) (obj z) (nest obj l)).symm
      (associatorReadingIso (obj z) (obj y) (nest obj l)).symm
      (BicatSquare.changeSides (Iso.refl _) (ρ_ _).symm
        (swapHeadSquare (obj y) (obj z) (nest obj l)))).symm).changeSides (Iso.refl _)
    (Layers.evalLift obj layerHom x (Layers.single (.swap y z l))).symm
  rw [BicatSquare.tensor_id_changeSides, tensorIso_refl, BicatSquare.changeSides_changeSides] at h₁
  have hq : tensorIso (Iso.refl (𝟙 (obj x))) (ρ_ (swapHead (obj y) (obj z) (nest obj l))).symm ≪≫
        (Layers.evalLift obj layerHom x (Layers.single (.swap y z l))).symm =
      (ρ_ _).symm :=
    tensorIso_rightUnitor_trans_compTensorLeft (obj x) _
  rw [hq, Iso.refl_trans] at h₁
  have h := (isCompatible_id_tensor
      (swap (obj := obj) (G := G) (layerHom := layerHom) y z) x l).trans
    (h₁.pasteLeft (associatorNat (𝟙 (obj x)) (braiding (obj y) (obj z)) (𝟙 (nest obj l))))
  have e : BicatSquare.paste
        (associatorNat (𝟙 (obj x)) (braiding (obj y) (obj z)) (𝟙 (nest obj l)))
        (BicatSquare.changeSides (Iso.refl _) (ρ_ _).symm
          (BicatSquare.tensor (BicatSquare.id (𝟙 (obj x)))
            (swapHeadSquare (obj y) (obj z) (nest obj l)))) =
      BicatSquare.changeSides (Iso.refl _) (ρ_ _).symm
        (chartTripleTail (obj x) (obj y) (obj z) (nest obj l)) := by
    rw [← BicatSquare.changeSides_refl
      (associatorNat (𝟙 (obj x)) (braiding (obj y) (obj z)) (𝟙 (nest obj l)))]
    exact BicatSquare.paste_changeSides _ _ _ _ _
  erw [e] at h
  refine (congrArg₂ (fun p q => BicatSquare.IsCompatible _ _ p q) ?_ ?_).mp h <;>
    ext <;> simp [readingAfterIso, chartReadingIso, whiskerLeftIso]

/-- The two sides of the braid relation of three letters read as squares natural along it and the
braid move. -/
theorem isNatural_braidTriple (x y z : O) (l : List O) :
    BicatSquare.IsNatural
      ((((assocInv (G := G) (layerHom := layerHom) (.of x) (.of y) (.of z)).comp
          (((swap x y).tensor (id (.of z))).comp (assoc (.of y) (.of x) (.of z)))).comp
        (((id (.of y)).tensor (swap x z)).comp
          ((assocInv (.of y) (.of z) (.of x)).comp
            (((swap y z).tensor (id (.of x))).comp (assoc (.of z) (.of y) (.of x)))))).square l)
      ((((id (.of x)).tensor (swap y z)).comp
        (((assocInv (.of x) (.of z) (.of y)).comp
            (((swap x z).tensor (id (.of y))).comp (assoc (.of z) (.of x) (.of y)))).comp
          ((id (.of z)).tensor (swap x y)))).square l)
      (tensorHom₂ (braidTriple (obj x) (obj y) (obj z)).hom (𝟙 (𝟙 (nest obj l))))
      ((Move.braid x y z l).eval obj layerHom).hom := by
  have hL := (((isCompatible_swapHead (G := G) (layerHom := layerHom) x y z l).comp
    (((isCompatible_swapTail y x z l).comp
      (isCompatible_swapHead y z x l)).changeSides (compTensorRight _ _ _)
        (Layers.evalAppend obj layerHom (Layers.single (.cons y (.swap x z l)))
          (Layers.single (.swap y z (x :: l)))).symm)).changeSides (compTensorRight _ _ _)
    (Layers.evalAppend obj layerHom (Layers.single (.swap x y (z :: l)))
      (.cons (.cons y (.swap x z l)) (Layers.single (.swap y z (x :: l))))).symm)
  have hR := (((isCompatible_swapTail (G := G) (layerHom := layerHom) x y z l).comp
    (((isCompatible_swapHead x z y l).comp
      (isCompatible_swapTail z x y l)).changeSides (compTensorRight _ _ _)
        (Layers.evalAppend obj layerHom (Layers.single (.swap x z (y :: l)))
          (Layers.single (.cons z (.swap x y l)))).symm)).changeSides (compTensorRight _ _ _)
    (Layers.evalAppend obj layerHom (Layers.single (.cons x (.swap y z l)))
      (.cons (.swap x z (y :: l)) (Layers.single (.cons z (.swap x y l))))).symm)
  refine BicatSquare.IsNatural.congr hL.symm hR.symm ?_
  have ht : ∀ {d d' : B} {p q r s : d ⟶ d'} (i : p ≅ q) (j : q ≅ r) (k : s ≅ r),
      (i ≪≫ j ≪≫ k.symm).hom ≫ k.hom = i.hom ≫ j.hom := fun i j k => by simp
  have k : BicatSquare.IsNatural
      (BicatSquare.changeSides (comp₃TensorRight _ _ _ (nest obj l))
        (whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _).symm))
        ((chartTripleHead (obj x) (obj y) (obj z) (nest obj l)).comp
          ((chartTripleTail (obj y) (obj x) (obj z) (nest obj l)).comp
            (chartTripleHead (obj y) (obj z) (obj x) (nest obj l)))))
      (BicatSquare.changeSides (comp₃TensorRight _ _ _ (nest obj l))
        (whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _).symm))
        ((chartTripleTail (obj x) (obj y) (obj z) (nest obj l)).comp
          ((chartTripleHead (obj x) (obj z) (obj y) (nest obj l)).comp
            (chartTripleTail (obj z) (obj x) (obj y) (nest obj l)))))
      (tensorHom₂ (braidTriple (obj x) (obj y) (obj z)).hom (𝟙 (𝟙 (nest obj l))))
      ((Move.braid (G := G) x y z l).eval obj layerHom).hom :=
    (swapHeadBraid_transport (obj x) (obj y) (obj z) (nest obj l)).changeSides
      (ht (comp₃TensorRight _ _ _ _) (tensorIso _ (Iso.refl _)) (comp₃TensorRight _ _ _ _)).symm
      (by simp [Move.eval])
  exact (congrArg₂ (fun s t => BicatSquare.IsNatural s t _ _)
    (BicatSquare.changeSides_comp₃_rightUnitor _ _ _ _ _)
    (BicatSquare.changeSides_comp₃_rightUnitor _ _ _ _ _)).mpr k

end SymmetricMonoidalComputad.PathReading

namespace SymmetricMonoidalComputad.LayerReading

variable {O : Type t} {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
  {obj : O → B} {H : Word O → Word O → Type t}
  {hom : ∀ {a b : Word O}, H a b → (a.eval obj ⟶ b.eval obj)} {G : List O → List O → Type t}
  {layerHom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')}
  {gen : ∀ {a b : Word O}, H a b → ∀ l : List O, Layers G (a.flatten l) (b.flatten l)}
  {genSquare : ∀ {a b : Word O} (h : H a b) (l : List O),
    BicatSquare (a.reading obj l) (b.reading obj l) (tensorHom (hom h) (𝟙 (nest obj l)))
      ((gen h l).eval obj layerHom)}
  {P : ∀ {L L' : List O} {p q : Layers G L L'},
    (p.eval obj layerHom ≅ q.eval obj layerHom) → Prop}
  (h : IsLayerCongruence (obj := obj) (hom := layerHom) P)
  (hbraid : ∀ (x y z : O) (L : List O), P ((Move.braid x y z L).eval obj layerHom))

include hbraid

/-- The braid relation of three letters matches the braid move. -/
theorem isMatched_braidTriple (x y z : O) :
    (LayerReading.ofGenerators (obj := obj) gen genSquare).IsMatched P
      (f := .comp
        (.comp (.assocInv (.of x) (.of y) (.of z))
          (.comp (.tensor (.braiding (.of x) (.of y)) (.id (.of z)))
            (.assoc (.of y) (.of x) (.of z))))
        (.comp (.tensor (.id (.of y)) (.braiding (.of x) (.of z)))
          (.comp (.assocInv (.of y) (.of z) (.of x))
            (.comp (.tensor (.braiding (.of y) (.of z)) (.id (.of x)))
              (.assoc (.of z) (.of y) (.of x))))))
      (g := .comp (.tensor (.id (.of x)) (.braiding (.of y) (.of z)))
        (.comp
          (.comp (.assocInv (.of x) (.of z) (.of y))
            (.comp (.tensor (.braiding (.of x) (.of z)) (.id (.of y)))
              (.assoc (.of z) (.of x) (.of y))))
          (.tensor (.id (.of z)) (.braiding (.of x) (.of y)))))
      (braidTriple (obj x) (obj y) (obj z)) := by
  intro l
  refine ⟨(Move.braid x y z l).eval obj layerHom, hbraid x y z l, ?_⟩
  have k := PathReading.isNatural_braidTriple (obj := obj) (G := G) (layerHom := layerHom) x y z l
  simp only [PathReading.comp, PathReading.tensor, PathReading.id, PathReading.assoc,
    PathReading.assocInv] at k
  simp only [Matches, square, braidReading, letterBraidReading]
  exact k

include h

/-- The naturality cell of the braiding of a letter at a braiding of two letters is matched in a
congruence containing the braid moves. -/
theorem isMatched_braidingNat_braiding_letters (x y z : O) :
    (LayerReading.ofGenerators (obj := obj) gen genSquare).IsMatched P
      (f := .comp (.tensor (.id (.of x)) (.braiding (.of y) (.of z)))
        (.braiding (.of x) (.tensor (.of z) (.of y))))
      (g := .comp (.braiding (.of x) (.tensor (.of y) (.of z)))
        (.tensor (.braiding (.of y) (.of z)) (.id (.of x))))
      (braidingNat (𝟙 (obj x)) (braiding (obj y) (obj z))) := by
  let T₀ : Sentence H _ _ := .tensor (.id (.of x)) (.braiding (.of y) (.of z))
  let β' : Sentence H _ _ := .tensor (.braiding (.of y) (.of z)) (.id (.of x))
  let S : ∀ p q r : O, Sentence H (.tensor (.of p) (.tensor (.of q) (.of r)))
      (.tensor (.of q) (.tensor (.of p) (.of r))) := fun p q r =>
    .comp (.assocInv (.of p) (.of q) (.of r))
      (.comp (.tensor (.braiding (.of p) (.of q)) (.id (.of r))) (.assoc (.of q) (.of p) (.of r)))
  let T : ∀ p q r : O, Sentence H (.tensor (.of p) (.tensor (.of q) (.of r)))
      (.tensor (.of p) (.tensor (.of r) (.of q))) := fun p q r =>
    .tensor (.id (.of p)) (.braiding (.of q) (.of r))
  let I : ∀ p q r : O, Sentence H (.tensor (.of p) (.tensor (.of q) (.of r)))
      (.tensor (.tensor (.of p) (.of q)) (.of r)) := fun p q r =>
    .assocInv (.of p) (.of q) (.of r)
  let R := LayerReading.ofGenerators (obj := obj) (layerHom := layerHom) gen genSquare
  have m₁ := (isMatched_braidingSplitForward_letter (gen := gen) (genSquare := genSquare) h x
    (.of z) (.of y)).whiskerLeft h T₀
  have m₂ := ((isMatched_compAssoc (R := R) h (S x z y) (T z x y) (I z y x)).symm h).whiskerLeft
    h T₀
  have m₃ := (isMatched_compAssoc (R := R) h T₀ (.comp (S x z y) (T z x y)) (I z y x)).symm h
  have m₄ := ((isMatched_braidTriple (gen := gen) (genSquare := genSquare) hbraid x y z).symm
    h).whiskerRight h (I z y x)
  have m₅ := isMatched_compAssoc (R := R) h (S x y z) (.comp (T y x z) (S y z x)) (I z y x)
  have m₆ := (isMatched_compAssoc (R := R) h (T y x z) (S y z x) (I z y x)).whiskerLeft h (S x y z)
  have m₇ := ((isMatched_compAssoc (R := R) h (I y z x)
      (.comp β' (.assoc (.of z) (.of y) (.of x))) (I z y x)).whiskerLeft h (T y x z)).whiskerLeft
    h (S x y z)
  have n₁ := (isMatched_compAssoc (R := R) h β' (.assoc (.of z) (.of y) (.of x)) (I z y x)).trans h
    (((((isMatched_assocUnit (R := R) h (.of z) (.of y) (.of x)).symm h).whiskerLeft h β')).trans h
      (isMatched_compId (R := R) h β'))
  have m₈ := ((n₁.whiskerLeft h (I y z x)).whiskerLeft h (T y x z)).whiskerLeft h (S x y z)
  have m₉ := ((isMatched_compAssoc (R := R) h (T y x z) (I y z x) β').symm h).whiskerLeft
    h (S x y z)
  have m₁₀ := (isMatched_compAssoc (R := R) h (S x y z) (.comp (T y x z) (I y z x)) β').symm h
  have m₁₁ := ((isMatched_braidingSplitForward_letter (gen := gen) (genSquare := genSquare) h x
    (.of y) (.of z)).symm h).whiskerRight h β'
  have m := m₁.trans h (m₂.trans h (m₃.trans h (m₄.trans h (m₅.trans h (m₆.trans h
    (m₇.trans h (m₈.trans h (m₉.trans h (m₁₀.trans h m₁₁)))))))))
  rw [braidingNat_eq_braidTriple]
  exact m

end SymmetricMonoidalComputad.LayerReading

end Canon
