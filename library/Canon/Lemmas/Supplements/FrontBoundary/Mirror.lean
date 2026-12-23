import Canon.Lemmas.Kirby.Handlebody.Twist
import Canon.Lemmas.StatementNotions.RelativeCobordism.FrontBoundary

/-!
# Mirror images of Kirby tangles

If every crossing of a diagram is changed, 2-deformations stay 2-deformations and front boundary
equivalences stay front boundary equivalences.  So 2-handlebodies have a second functor to relative
cobordisms, which reads every crossing the wrong way.

## Main definitions

* `Supplements.FrontBoundary.mirror`: the diagram with every crossing changed.
* `Supplements.FrontBoundary.MirrorOf`: what the mirror images of the Kirby tangles of a
  2-handlebody present.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace Supplements.FrontBoundary

section Loop

open Curl ActionAlgebra

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X : C}
  [ExactPairing X X]

/-- A loop of a self-dual object on the left of `A`, through a coupon on its right strand. -/
def loopLeft {A : C} (g : X ⊗ A ⟶ X ⊗ A) : 𝟙_ C ⊗ A ⟶ 𝟙_ C ⊗ A :=
  η_ X X ▷ A ≫ (α_ X X A).hom ≫ X ◁ g ≫ (α_ X X A).inv ≫ ε_ X X ▷ A

theorem whiskerLeft_coevaluation_braiding (A : C) :
    A ◁ η_ X X ≫ (α_ A X X).inv ≫ (β_ A X).hom ▷ X ≫ (α_ X A X).hom =
      (ρ_ A).hom ≫ (λ_ A).inv ≫ η_ X X ▷ A ≫ (α_ X X A).hom ≫ X ◁ (β_ A X).inv := by
  have h := BraidedCategory.braiding_naturality_right A (η_ X X)
  rw [BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_right] at h
  rw [← cancel_mono (X ◁ (β_ A X).hom), ← cancel_mono (α_ X X A).inv]
  simp only [Category.assoc] at h ⊢
  rw [h]
  simp

theorem braiding_inv_whiskerLeft_evaluation (A : C) :
    (α_ X A X).inv ≫ (β_ A X).inv ▷ X ≫ (α_ A X X).hom ≫ A ◁ ε_ X X =
      X ◁ (β_ A X).hom ≫ (α_ X X A).inv ≫ ε_ X X ▷ A ≫ (λ_ A).hom ≫ (ρ_ A).inv := by
  have h := BraidedCategory.braiding_naturality_right A (ε_ X X)
  rw [BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_right] at h
  rw [← cancel_epi (α_ X A X).hom, ← cancel_epi ((β_ A X).hom ▷ X), ← cancel_epi (α_ A X X).inv]
  simp only [Category.assoc] at h
  have h' := h =≫ ((λ_ A).hom ≫ (ρ_ A).inv)
  simp only [Category.assoc] at h'
  simp only [Iso.hom_inv_id_assoc]
  rw [← h']
  simp

theorem coevaluation_braiding_whiskerRight (A : C) :
    η_ X X ▷ A ≫ (α_ X X A).hom ≫ X ◁ (β_ X A).hom =
      (λ_ A).hom ≫ (ρ_ A).inv ≫ A ◁ η_ X X ≫ (α_ A X X).inv ≫ (β_ X A).inv ▷ X ≫
        (α_ X A X).hom := by
  have h := BraidedCategory.braiding_naturality_left (η_ X X) A
  rw [BraidedCategory.braiding_tensor_left_hom, braiding_tensorUnit_left] at h
  rw [← cancel_mono (α_ X A X).inv, ← cancel_mono ((β_ X A).hom ▷ X), ← cancel_mono (α_ A X X).hom]
  simp only [Category.assoc] at h ⊢
  rw [h]
  simp

theorem whiskerLeft_braiding_evaluation_whiskerRight (A : C) :
    X ◁ (β_ A X).hom ≫ (α_ X X A).inv ≫ ε_ X X ▷ A =
      (α_ X A X).inv ≫ (β_ A X).inv ▷ X ≫ (α_ A X X).hom ≫ A ◁ ε_ X X ≫ (ρ_ A).hom ≫
        (λ_ A).inv := by
  have h := braiding_inv_whiskerLeft_evaluation (X := X) A =≫ ((ρ_ A).hom ≫ (λ_ A).inv)
  simpa using h.symm

/-- A loop whose right strand winds around `A` on its left, or whose left strand does it the other
way on its right. -/
theorem loopLeft_braiding_braiding (A : C) :
    loopLeft ((β_ X A).hom ≫ (β_ A X).hom) =
      (λ_ A).hom ≫ (ρ_ A).inv ≫ A ◁ η_ X X ≫ (α_ A X X).inv ≫ omega A X ▷ X ≫ (α_ A X X).hom ≫
        A ◁ ε_ X X ≫ (ρ_ A).hom ≫ (λ_ A).inv := by
  rw [loopLeft, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    whiskerLeft_braiding_evaluation_whiskerRight]
  rw [← Category.assoc (α_ X X A).hom, ← Category.assoc (η_ X X ▷ A),
    coevaluation_braiding_whiskerRight]
  simp [omega]

/-- When the two curls of a self-dual object are equal, a loop of it may be turned over. -/
theorem loopRight_omega (hX : curlRight X = curlLeft X) {K : X ⟶ X} (hK : curlRight X ≫ K = 𝟙 X)
    (hK' : K ≫ curlRight X = 𝟙 X) (A : C) :
    A ◁ η_ X X ≫ (α_ A X X).inv ≫ omega A X ▷ X ≫ (α_ A X X).hom ≫ A ◁ ε_ X X =
      A ◁ η_ X X ≫ (α_ A X X).inv ≫ omegaOuter A X X ≫ (α_ A X X).hom ≫ A ◁ ε_ X X := by
  have h₁ : η_ X X = η_ X X ≫ (β_ X X).inv ≫ K ▷ X := by
    rw [← Category.assoc, ← coevaluation_curlLeft, Category.assoc, ← comp_whiskerRight, ← hX, hK,
      id_whiskerRight, Category.comp_id]
  have h₂ : K ▷ X ≫ ε_ X X = (β_ X X).hom ≫ ε_ X X := by
    nth_rewrite 1 [← braiding_curl_evaluation hX]
    rw [curl_turn hX, ← BraidedCategory.braiding_naturality_left_assoc, ← comp_whiskerRight_assoc,
      hK', id_whiskerRight, Category.id_comp]
  have h₃ : A ◁ K ≫ omega A X = omega A X ≫ A ◁ K := by
    rw [← id_tensorHom, omega_natural]
  nth_rewrite 1 [h₁]
  calc _ = A ◁ (η_ X X ≫ (β_ X X).inv) ≫ (α_ A X X).inv ≫ (A ◁ K ≫ omega A X) ▷ X ≫
        (α_ A X X).hom ≫ A ◁ ε_ X X := by monoidal
    _ = A ◁ (η_ X X ≫ (β_ X X).inv) ≫ (α_ A X X).inv ≫ omega A X ▷ X ≫ (α_ A X X).hom ≫
        A ◁ (K ▷ X ≫ ε_ X X) := by
        rw [h₃]
        monoidal
    _ = _ := by
        rw [h₂]
        simp [omegaOuter]

/-- So a loop that winds around `A` may wind around it either way. -/
theorem loopLeft_turn (hX : curlRight X = curlLeft X) {K : X ⟶ X} (hK : curlRight X ≫ K = 𝟙 X)
    (hK' : K ≫ curlRight X = 𝟙 X) (A : C) :
    loopLeft ((β_ X A).hom ≫ (β_ A X).hom) = loopLeft ((β_ A X).inv ≫ (β_ X A).inv) := by
  have h := loopRight_omega hX hK hK' A =≫ ((ρ_ A).hom ≫ (λ_ A).inv)
  simp only [Category.assoc] at h
  rw [loopLeft_braiding_braiding, h, omegaOuter_eq]
  simp only [Category.assoc]
  rw [reassoc_of% (whiskerLeft_coevaluation_braiding (X := X) A),
    reassoc_of% (braiding_inv_whiskerLeft_evaluation (X := X) A)]
  simp [loopLeft, omega]

end Loop

section Diagrams

open Kirby KirbyDiagram KirbyTangleCat

/-- The mirror image of a diagram: every crossing is changed. -/
def mirror : {a b : ℕ} → KirbyDiagram a b → KirbyDiagram a b
  | _, _, .id a => .id a
  | _, _, .comp f g => (mirror f).comp (mirror g)
  | _, _, .tensor f g => (mirror f).tensor (mirror g)
  | _, _, .crossing a b => .crossingInv b a
  | _, _, .crossingInv a b => .crossing b a
  | _, _, .cup => .cup
  | _, _, .cap => .cap
  | _, _, .ring n => .ring n

theorem mirror_strands {a b : ℕ} (h : a = b) : mirror (strands h) = strands h := by
  subst h
  rfl

theorem mirror_bundleCrossing (b : Bool) (m n : ℕ) :
    mirror (bundleCrossing b m n) = bundleCrossing (!b) m n := by
  cases b <;> rfl

theorem mirror_nestedCap : ∀ n, mirror (nestedCap n) = nestedCap n
  | 0 => rfl
  | n + 1 => by simp only [nestedCap, mirror, mirror_strands, mirror_nestedCap n]

theorem mirror_nestedCup : ∀ n, mirror (nestedCup n) = nestedCup n
  | 0 => rfl
  | n + 1 => by simp only [nestedCup, mirror, mirror_strands, mirror_nestedCup n]

theorem mirror_bundleKink (b : Bool) (k : ℕ) : mirror (bundleKink b k) = bundleKink (!b) k := by
  simp only [bundleKink, mirror, mirror_strands, mirror_nestedCap, mirror_nestedCup,
    mirror_bundleCrossing]

/-- The mirror image of a diagram with a marked strand. -/
def mirrorStrand : {l r l' r' : ℕ} → MarkedStrand l r l' r' → MarkedStrand l r l' r'
  | _, _, _, _, .side f g => .side (mirror f) (mirror g)
  | _, _, _, _, .comp S T => (mirrorStrand S).comp (mirrorStrand T)
  | _, _, _, _, .passRight l r b => .passRight l r (!b)
  | _, _, _, _, .passLeft l r b => .passLeft l r (!b)
  | _, _, _, _, .kink l r b => .kink l r (!b)
  | _, _, _, _, .ring l i j r => .ring l i j r

theorem mirror_realize (k : ℕ) {l r l' r' : ℕ} (T : MarkedStrand l r l' r') :
    mirror (T.realize k) = (mirrorStrand T).realize k := by
  induction T with
  | side f g => rfl
  | comp S T hS hT => simp only [MarkedStrand.realize, mirror, mirrorStrand, hS, hT]
  | passRight l r b =>
    simp only [MarkedStrand.realize, mirror, mirrorStrand, mirror_strands, mirror_bundleCrossing]
  | passLeft l r b =>
    simp only [MarkedStrand.realize, mirror, mirrorStrand, mirror_strands, mirror_bundleCrossing]
  | kink l r b => simp only [MarkedStrand.realize, mirror, mirrorStrand, mirror_bundleKink]
  | ring l i j r => simp only [MarkedStrand.realize, mirror, mirrorStrand, mirror_strands]

theorem mirror_closure {l l' : ℕ} (T : MarkedStrand l 0 l' 0) :
    mirror T.closure = (mirrorStrand T).closure := by
  simp only [MarkedStrand.closure, mirror, mirror_realize]

theorem mirror_ringedClosure {l l' : ℕ} (T : MarkedStrand l 0 l' 0) :
    mirror T.ringedClosure = (mirrorStrand T).ringedClosure := by
  simp only [MarkedStrand.ringedClosure, mirror, mirror_realize]

theorem mirror_slid {l l' : ℕ} (T : MarkedStrand l 0 l' 0) :
    mirror T.slid = (mirrorStrand T).slid := by
  simp only [MarkedStrand.slid, mirror, mirror_realize, mirror_strands, mirror_nestedCap,
    mirror_nestedCup]

section Kink

attribute [local instance] strandPairing

/-- The negative curl changes sides too. -/
theorem homMk_mirror_kinkLeft : homMk (mirror (bundleKink true 1)) = homMk (mirror kinkLeft) := by
  have h : homMk (mirror kinkLeft) =
      @Curl.curlLeft _ _ _ (signedBraiding false) strand strandPairing := by
    simp only [Curl.curlLeft, monoidalComp, MonoidalCoherence.iso]
    simp [associator_eq, leftUnitor_eq]
    simp only [kinkLeft, mirror, homMk_comp]
    repeat erw [Category.id_comp]
    repeat erw [Category.comp_id]
    rfl
  have hc : homMk (mirror kinkLeft) ≫ bundleTwist true strand = 𝟙 strand := by
    refine Curl.ext_whiskerLeft ?_
    rw [bundleTwist_strand, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      @Curl.whiskerLeft_curlRight_evaluation _ _ _ (signedBraiding true)]
    refine (BraidedCategory.braiding_inv_naturality_right_assoc _ _ _).trans ?_
    rw [h, @Curl.curlLeft_whiskerRight_evaluation _ _ _ (signedBraiding false),
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
    exact Iso.inv_hom_id_assoc _ _
  rw [mirror_bundleKink]
  change bundleTwist (!true) strand = _
  rw [← Category.comp_id (homMk (mirror kinkLeft)), ← bundleTwist_strand_comp true,
    reassoc_of% hc]

end Kink

/-- **The mirror images of a 2-deformation** are a 2-deformation. -/
theorem homMk_mirror {a b : ℕ} {f g : KirbyDiagram a b} (h : TwoDeformation f g) :
    homMk (mirror f) = homMk (mirror g) := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | comp_congr _ _ ih ih' => exact congrArg₂ (· ≫ ·) ih ih'
  | tensor_congr _ _ ih ih' => exact congrArg₂ (· ⊗ₘ ·) ih ih'
  | id_comp f => exact homMk_sound (.id_comp _)
  | comp_id f => exact homMk_sound (.comp_id _)
  | assoc f g h => exact homMk_sound (.assoc _ _ _)
  | tensor_id a b => exact homMk_sound (.tensor_id _ _)
  | tensor_comp f g f' g' => exact homMk_sound (.tensor_comp _ _ _ _)
  | tensor_assoc f g h =>
    simp only [mirror, mirror_strands]
    exact homMk_sound (.tensor_assoc _ _ _)
  | zero_tensor f =>
    simp only [mirror, mirror_strands]
    exact homMk_sound (.zero_tensor _)
  | tensor_zero f => exact homMk_sound (.tensor_zero _)
  | crossing_inv a b => exact homMk_sound (.inv_crossing _ _)
  | inv_crossing a b => exact homMk_sound (.crossing_inv _ _)
  | crossing_natural f g =>
    exact BraidedCategory.braiding_inv_naturality (homMk (mirror f)) (homMk (mirror g))
  | crossing_add_right a b c =>
    have h := BraidedCategory.braiding_tensor_left_inv (KirbyTangleCat.mk b) ⟨c⟩ ⟨a⟩
    simp only [associator_eq, eqToIso.hom, eqToIso.inv] at h
    simp only [mirror, mirror_strands, homMk_comp, homMk_strands]
    exact h
  | crossing_add_left a b c =>
    have h := BraidedCategory.braiding_tensor_right_inv (KirbyTangleCat.mk c) ⟨a⟩ ⟨b⟩
    simp only [associator_eq, eqToIso.hom, eqToIso.inv] at h
    simp only [mirror, mirror_strands, homMk_comp, homMk_strands]
    exact h
  | zigzag_left => exact homMk_sound .zigzag_left
  | zigzag_right => exact homMk_sound .zigzag_right
  | kink_side => exact homMk_mirror_kinkLeft
  | ring_crossing a b =>
    let e := whiskerRightIso (whiskerLeftIso (KirbyTangleCat.mk a) (β_ strand strand))
      (KirbyTangleCat.mk b)
    have h : homMk (KirbyDiagram.ring (a + 2 + b)) ≫ e.hom =
      e.hom ≫ homMk (KirbyDiagram.ring (a + 2 + b)) := homMk_sound (.ring_crossing a b)
    exact (Iso.comp_inv_eq e).2 (by rw [Category.assoc, h, Iso.inv_hom_id_assoc])
  | ring_turn n =>
    simp only [mirror, mirror_nestedCap]
    exact homMk_sound (.ring_turn n)
  | ring_push_cap a b => exact homMk_sound (.ring_push_cap a b)
  | ring_push_cup a b => exact homMk_sound (.ring_push_cup a b)
  | cancel_pair T =>
    rw [mirror_ringedClosure, mirror_realize]
    exact homMk_sound (.cancel_pair _)
  | slide T =>
    rw [mirror, mirror_closure, mirror_slid]
    exact homMk_sound (.slide _)

section Circle

attribute [local instance] strandPairing

/-- A circle around `n` strands is a loop on their left. -/
theorem homMk_circle {n : ℕ} (g : KirbyDiagram (1 + n) (1 + n)) :
    homMk (((((strands (show n = 0 + n by omega)).comp (cup.tensor (KirbyDiagram.id n))).comp
      (strands (show 2 + n = 1 + (1 + n) by omega))).comp (((KirbyDiagram.id 1).tensor g).comp
        (strands (show 1 + (1 + n) = 2 + n by omega)))).comp
      ((cap.tensor (KirbyDiagram.id n)).comp (strands (Nat.zero_add n)))) =
      (λ_ (KirbyTangleCat.mk n)).inv ≫ loopLeft (X := strand) (A := KirbyTangleCat.mk n) (homMk g) ≫
        (λ_ (KirbyTangleCat.mk n)).hom := by
  simp only [homMk_comp, homMk_strands, loopLeft, Category.assoc, associator_eq, leftUnitor_eq,
    eqToIso.hom, eqToIso.inv]
  rfl

/-- An undotted circle may be turned over. -/
theorem homMk_mirror_meridianCircle (n : ℕ) :
    homMk (mirror (meridianCircle n)) = homMk (meridianCircle n) := by
  have h := bundleTwist_strand_comp true
  have h' := bundleTwist_strand_comp false
  rw [Bool.not_true, bundleTwist_strand true] at h
  rw [Bool.not_false, bundleTwist_strand true] at h'
  simp only [meridianCircle, mirror, mirror_strands]
  rw [homMk_circle, homMk_circle]
  exact congrArg (fun f => (λ_ _).inv ≫ f ≫ (λ_ _).hom)
    (loopLeft_turn curlRight_eq_curlLeft h h' _).symm

end Circle

/-- **The mirror images of front boundary equivalent diagrams** are front boundary equivalent. -/
theorem frontBoundaryEquiv_mirror {a b : ℕ} {f g : KirbyDiagram a b} (h : FrontBoundaryEquiv f g) :
    FrontBoundaryEquiv (mirror f) (mirror g) := by
  induction h with
  | deformation h => exact .deformation (Quotient.exact (homMk_mirror h))
  | symm _ ih => exact .symm ih
  | trans _ _ ih ih' => exact .trans ih ih'
  | comp_congr _ _ ih ih' => exact .comp_congr ih ih'
  | tensor_congr _ _ ih ih' => exact .tensor_congr ih ih'
  | trade n =>
    exact .trans (.trade n) (.deformation (Quotient.exact (homMk_mirror_meridianCircle n).symm))
  | blowUp b =>
    simp only [framedUnknot, mirror, mirror_bundleKink]
    exact .blowUp (!b)

end Diagrams

section Handlebodies

open Kirby StatementNotions FurtherTheory
open Kirby.KirbyTangleCat (homMk homMk_surjective FrontBoundaryRel)
open Kirby.HandlebodyCat (tangle ofTangle)
open StatementNotions.RelativeCobordismCat (of)
open StatementNotions.IsFrontBoundary (Of)

variable {X Y Z X' Y' : HandlebodyCat}

theorem mirror_idDiagram : ∀ s, mirror (idDiagram s) = idDiagram s
  | 0 => rfl
  | s + 1 => congrArg (fun D => D.tensor idDiagramOne) (mirror_idDiagram s)

/-- The mirror image of a class of diagrams. -/
def mirrorClass {a b : ℕ} (f : KirbyTangleCat.mk a ⟶ ⟨b⟩) : KirbyTangleCat.mk a ⟶ ⟨b⟩ :=
  Quotient.liftOn f (fun D => homMk (mirror D)) fun _ _ h => homMk_mirror h

theorem mirrorClass_comp {a b c : ℕ} (f : KirbyTangleCat.mk a ⟶ ⟨b⟩)
    (g : KirbyTangleCat.mk b ⟶ ⟨c⟩) : mirrorClass (f ≫ g) = mirrorClass f ≫ mirrorClass g := by
  obtain ⟨D, rfl⟩ := homMk_surjective f
  obtain ⟨E, rfl⟩ := homMk_surjective g
  rfl

theorem mirrorClass_eqToHom {a b : ℕ} (h : a = b) :
    mirrorClass (eqToHom (congrArg KirbyTangleCat.mk h)) = eqToHom (congrArg _ h) := by
  subst h
  rfl

theorem mirrorClass_idClass (s : ℕ) : mirrorClass (idClass s) = idClass s :=
  congrArg homMk (mirror_idDiagram s)

theorem mirrorClass_pairsTensor {s s' t t' : ℕ} (f : (KirbyTangleCat.mk (2 * s)) ⟶ ⟨2 * s'⟩)
    (g : (KirbyTangleCat.mk (2 * t)) ⟶ ⟨2 * t'⟩) :
    mirrorClass (pairsTensor f g) = pairsTensor (mirrorClass f) (mirrorClass g) := by
  obtain ⟨D, rfl⟩ := homMk_surjective f
  obtain ⟨E, rfl⟩ := homMk_surjective g
  refine (mirrorClass_comp _ (b := 2 * s + 2 * t) _).trans ?_
  refine congrArg₂ (· ≫ ·) (mirrorClass_eqToHom (Nat.mul_add 2 s t)) ?_
  refine (mirrorClass_comp _ (b := 2 * s' + 2 * t') _).trans ?_
  exact congrArg₂ (· ≫ ·) rfl (mirrorClass_eqToHom (Nat.mul_add 2 s' t').symm)

/-- The mirror image of a 2-handlebody. -/
def mirrorHom (f : X ⟶ Y) : X ⟶ Y :=
  ofTangle (mirrorClass (tangle f)) (by
    rw [← mirrorClass_idClass X.genus, ← mirrorClass_idClass Y.genus, ← mirrorClass_comp,
      ← mirrorClass_comp, HandlebodyCat.tangle_comp_idClass, HandlebodyCat.idClass_comp_tangle])

theorem tangle_mirrorHom (f : X ⟶ Y) : tangle (mirrorHom f) = mirrorClass (tangle f) :=
  rfl

theorem mirrorHom_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    mirrorHom (f ≫ g) = mirrorHom f ≫ mirrorHom g :=
  HandlebodyCat.hom_ext (mirrorClass_comp _ _)

theorem mirrorHom_id (X : HandlebodyCat) : mirrorHom (𝟙 X) = 𝟙 X :=
  HandlebodyCat.hom_ext (mirrorClass_idClass _)

theorem mirrorHom_tensorHom (f : X ⟶ Y) (g : X' ⟶ Y') :
    mirrorHom (f ⊗ₘ g) = mirrorHom f ⊗ₘ mirrorHom g :=
  HandlebodyCat.hom_ext (mirrorClass_pairsTensor _ _)

theorem mirrorHom_whiskerRight (f : X ⟶ Y) (Z : HandlebodyCat) :
    mirrorHom (f ▷ Z) = mirrorHom f ▷ Z := by
  rw [← tensorHom_id, mirrorHom_tensorHom, mirrorHom_id, tensorHom_id]

theorem mirrorHom_whiskerLeft (Z : HandlebodyCat) (f : X ⟶ Y) :
    mirrorHom (Z ◁ f) = Z ◁ mirrorHom f := by
  rw [← id_tensorHom, mirrorHom_tensorHom, mirrorHom_id, id_tensorHom]

theorem mirrorHom_braiding_inv (X Y : HandlebodyCat) : mirrorHom (β_ X Y).inv = (β_ Y X).hom := by
  refine HandlebodyCat.hom_ext ((mirrorClass_comp (idClass _) (braidClassInv _ _)).trans ?_)
  refine congrArg₂ (· ≫ ·) (mirrorClass_idClass _) ?_
  refine (mirrorClass_comp _ (b := 2 * Y.genus + 2 * X.genus) _).trans ?_
  refine congrArg₂ (· ≫ ·) (mirrorClass_eqToHom (Nat.mul_add 2 Y.genus X.genus)) ?_
  refine (mirrorClass_comp _ (b := 2 * X.genus + 2 * Y.genus) _).trans ?_
  exact congrArg₂ (· ≫ ·) rfl (mirrorClass_eqToHom (Nat.mul_add 2 X.genus Y.genus).symm)

/-- The mirror images of the Kirby tangles of a 2-handlebody present a relative cobordism. -/
def MirrorOf (f : X ⟶ Y) (x : of X.genus ⟶ of Y.genus) : Prop :=
  ∀ D, homMk D = tangle f → PresentsCobordism (mirror D) x

theorem mirrorOf_iff {f : X ⟶ Y} {x : of X.genus ⟶ of Y.genus} :
    MirrorOf f x ↔ Of (mirrorHom f) x := by
  refine ⟨fun h => ?_, fun h D hD => h _ (IsFrontBoundary.mem_representatives ?_)⟩
  · obtain ⟨D, hD⟩ := homMk_surjective (tangle f)
    exact Of.of_presents (f := mirrorHom f) (congrArg mirrorClass hD) (h D hD)
  · exact congrArg mirrorClass hD

theorem MirrorOf.unique {f : X ⟶ Y} {x y : of X.genus ⟶ of Y.genus} (hx : MirrorOf f x)
    (hy : MirrorOf f y) : x = y :=
  (mirrorOf_iff.1 hx).unique (mirrorOf_iff.1 hy)

theorem MirrorOf.comp {f : X ⟶ Y} {g : Y ⟶ Z} {x : of X.genus ⟶ of Y.genus}
    {y : of Y.genus ⟶ of Z.genus} (hx : MirrorOf f x) (hy : MirrorOf g y) :
    MirrorOf (f ≫ g) (x ≫ y) := by
  rw [mirrorOf_iff, mirrorHom_comp]
  exact (mirrorOf_iff.1 hx).comp (mirrorOf_iff.1 hy)

theorem MirrorOf.whiskerRight {f : X ⟶ Y} {x : of X.genus ⟶ of Y.genus} (h : MirrorOf f x)
    (Z : HandlebodyCat) : MirrorOf (f ▷ Z) (x ▷ of Z.genus) :=
  mirrorOf_iff.2 (mirrorHom_whiskerRight f Z ▸ (mirrorOf_iff.1 h).whiskerRight Z)

theorem MirrorOf.whiskerLeft {f : X ⟶ Y} {x : of X.genus ⟶ of Y.genus} (Z : HandlebodyCat)
    (h : MirrorOf f x) : MirrorOf (Z ◁ f) (of Z.genus ◁ x) :=
  mirrorOf_iff.2 (mirrorHom_whiskerLeft Z f ▸ (mirrorOf_iff.1 h).whiskerLeft Z)

theorem mirrorOf_eqToHom (h : X = Y) :
    MirrorOf (eqToHom h) (eqToHom (congrArg (fun Z : HandlebodyCat => of Z.genus) h)) := by
  subst h
  rw [mirrorOf_iff, eqToHom_refl, mirrorHom_id]
  exact IsFrontBoundary.of_id X

/-- The mirror images present relative cobordisms, and equal ones when the 2-handlebodies are front
boundary equivalent. -/
theorem exists_forall_mirrorOf (f : X ⟶ Y) :
    ∃ x : of X.genus ⟶ of Y.genus, ∀ g, boundaryRel f g → MirrorOf g x := by
  obtain ⟨x, hx⟩ := IsFrontBoundary.exists_forall_of (mirrorHom f)
  refine ⟨x, fun g h => mirrorOf_iff.2 (hx _ ?_)⟩
  obtain ⟨D, hD⟩ := homMk_surjective (tangle f)
  obtain ⟨E, hE⟩ := homMk_surjective (tangle g)
  rw [boundaryRel, ← hD, ← hE] at h
  rw [boundaryRel, tangle_mirrorHom, tangle_mirrorHom, ← hD, ← hE]
  exact frontBoundaryEquiv_mirror h

/-- The mirror image of an inverse crossing presents the exchange in which the first surface passes
in front. -/
theorem exists_mirrorOf_braiding (X Y : HandlebodyCat) :
    ∃ d, MirrorOf (β_ Y X).inv d ∧ IsCobordismBraiding X.genus Y.genus d := by
  obtain ⟨c, hc, h⟩ := IsFrontBoundary.exists_of_braiding X Y
  refine ⟨c, ?_, h⟩
  rwa [mirrorOf_iff, mirrorHom_braiding_inv]

end Handlebodies

end Supplements.FrontBoundary
