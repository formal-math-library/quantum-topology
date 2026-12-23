import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ElbowExchangeNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge

/-!
# Cells respecting the gauges of inserted pairs

A cell between two doubled words respects their gauges when, behind the inserted pairs, it carries
the gauge of the second word to that of the first. This is closed under the operations of moves and
holds for the moves of the laws of composition.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O} {c : unit ⟶ tensorObj (obj a) (obj b)}
  {L L₂ L₃ L₄ : List Unit}

variable (c) in
/-- A cell between doubled words respects their gauges. -/
def RespectsGauge {p q : SwapWord L L₂}
    (θ : (p.double a b).eval obj ≅ (q.double a b).eval obj) : Prop :=
  pairsHom obj c L ◁ θ.hom ≫ (pairsGauge obj c q).hom = (pairsGauge obj c p).hom

namespace RespectsGauge

/-- An identity respects the gauge. -/
theorem refl (p : SwapWord L L₂) : RespectsGauge c (p := p) (Iso.refl _) := by
  simp [RespectsGauge]

/-- Respecting gauges is symmetric. -/
theorem symm {p q : SwapWord L L₂} {θ : (p.double a b).eval obj ≅ (q.double a b).eval obj}
    (h : RespectsGauge c θ) : RespectsGauge c θ.symm := by
  simp only [RespectsGauge, Iso.symm_hom] at h ⊢
  rw [← h, whiskerLeft_inv_hom_assoc]

/-- Respecting gauges is transitive. -/
theorem trans {p q r : SwapWord L L₂} {θ : (p.double a b).eval obj ≅ (q.double a b).eval obj}
    {θ' : (q.double a b).eval obj ≅ (r.double a b).eval obj} (h : RespectsGauge c θ)
    (h' : RespectsGauge c θ') : RespectsGauge c (θ ≪≫ θ') := by
  simp only [RespectsGauge] at h h' ⊢
  simp [h', h]

/-- Respecting gauges is preserved by a word in front. -/
theorem whiskerLeft (e : SwapWord L L₂) {p q : SwapWord L₂ L₃}
    {θ : (p.double a b).eval obj ≅ (q.double a b).eval obj} (h : RespectsGauge c θ) :
    RespectsGauge c (p := .comp e p) (q := .comp e q)
      (whiskerLeftIso ((e.double a b).eval obj) θ) := by
  simp only [RespectsGauge] at h ⊢
  simp only [pairsGauge, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, h]

/-- Respecting gauges is preserved by a word behind. -/
theorem whiskerRight {p q : SwapWord L L₂}
    {θ : (p.double a b).eval obj ≅ (q.double a b).eval obj} (h : RespectsGauge c θ)
    (e : SwapWord L₂ L₃) :
    RespectsGauge c (p := .comp p e) (q := .comp q e)
      (whiskerRightIso θ ((e.double a b).eval obj)) := by
  simp only [RespectsGauge] at h ⊢
  simp only [pairsGauge, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, h]

/-- Respecting gauges is preserved by a pair in front. -/
theorem lift {p q : SwapWord L L₂}
    {θ : (p.double a b).eval obj ≅ (q.double a b).eval obj} (h : RespectsGauge c θ) :
    RespectsGauge c (p := .lift () p) (q := .lift () q)
      (tensorIso (Iso.refl (𝟙 (obj a))) (tensorIso (Iso.refl (𝟙 (obj b))) θ)) := by
  simp only [RespectsGauge] at h ⊢
  have n := coevHeadNat_natural c θ.hom
  simp only [BicatSquare.IsNatural] at n
  have n' : coevHead c (nest obj (pairList a b L)) ◁
      tensorHom₂ (𝟙 (𝟙 (obj a))) (tensorHom₂ (𝟙 (𝟙 (obj b))) θ.hom) ≫
        (coevHeadNat c ((q.double a b).eval obj)).inv =
      (coevHeadNat c ((p.double a b).eval obj)).inv ≫ θ.hom ▷ _ := by
    rw [Iso.comp_inv_eq, Category.assoc, n, Iso.inv_hom_id_assoc]
  simp only [pairsGauge, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  rw [associator_naturality_right_assoc, ← Bicategory.whiskerLeft_comp_assoc, n',
    Bicategory.whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight, h]

/-- The associativity of composition respects gauges. -/
theorem assoc (e : SwapWord L L₂) (e' : SwapWord L₂ L₃) (e'' : SwapWord L₃ L₄) :
    RespectsGauge c (p := .comp (.comp e e') e'') (q := .comp e (.comp e' e''))
      (α_ ((e.double a b).eval obj) ((e'.double a b).eval obj) ((e''.double a b).eval obj)) := by
  simp [RespectsGauge, pairsGauge]

/-- Omitting an empty word in front respects gauges. -/
theorem leftUnit (e : SwapWord L L₂) :
    RespectsGauge c (p := .comp (.id L) e) (q := e) (λ_ ((e.double a b).eval obj)) := by
  simp [RespectsGauge, pairsGauge]

/-- Omitting an empty word at the end respects gauges. -/
theorem rightUnit (e : SwapWord L L₂) :
    RespectsGauge c (p := .comp e (.id L₂)) (q := e) (ρ_ ((e.double a b).eval obj)) := by
  simp [RespectsGauge, pairsGauge]

/-- Stacking two squares behind two absorptions is stacking their composite. -/
theorem comp_changeSides_absorb {B : Type u} [Bicategory.{w, v} B] {x y₁ y₂ y₃ z₁ z₂ z₃ : B}
    {P₁ : x ⟶ y₁} {P₂ : x ⟶ y₂} {P₃ : x ⟶ y₃} {u₁ : y₁ ⟶ z₁} {u₂ : y₂ ⟶ z₂} {u₃ : y₃ ⟶ z₃}
    {f : y₁ ⟶ y₂} {f' : y₂ ⟶ y₃} {g : z₁ ⟶ z₂} {g' : z₂ ⟶ z₃} {h : z₁ ⟶ z₃}
    (s : BicatSquare u₁ u₂ f g) (t : BicatSquare u₂ u₃ f' g') (q : g ≫ g' ≅ h)
    (p : P₁ ≫ f ≅ P₂) (p' : P₂ ≫ f' ≅ P₃) :
    (P₁ ≫ u₁) ◁ q.hom ≫ (α_ _ _ _ ≪≫
        whiskerLeftIso P₁ (BicatSquare.changeSides (Iso.refl _) q (s.comp t)).symm ≪≫
        (α_ _ _ _).symm ≪≫
        whiskerRightIso ((α_ _ _ _).symm ≪≫ whiskerRightIso p f' ≪≫ p') u₃).hom =
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (α_ _ _ _ ≪≫ whiskerLeftIso P₁ s.symm ≪≫
          (α_ _ _ _).symm ≪≫ whiskerRightIso p u₂) g' ≪≫
        (α_ _ _ _ ≪≫ whiskerLeftIso P₂ t.symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso p' u₃)).hom := by
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ P₁ ◁ u₁ ◁ (q.hom ≫ q.inv) ⊗≫ P₁ ◁ s.inv ▷ g' ⊗≫
          ((P₁ ≫ f) ◁ t.inv ≫ p.hom ▷ (f' ≫ u₃)) ⊗≫ p'.hom ▷ u₃ ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [Iso.hom_inv_id, whisker_exchange]; bicategory

/-- A square with identity sides behind an absorbed identity is trivial. -/
theorem idSides_changeSides_absorb {B : Type u} [Bicategory.{w, v} B] {x y z : B} (P : x ⟶ y)
    (u : y ⟶ z) {g : z ⟶ z} (q : g ≅ 𝟙 z) :
    (P ≫ u) ◁ q.hom ≫ (ρ_ (P ≫ u)).hom =
      (α_ _ _ _ ≪≫
        whiskerLeftIso P (BicatSquare.changeSides (Iso.refl _) q.symm
          (BicatSquare.idSides u)).symm ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (ρ_ P) u).hom := by
  dsimp [whiskerLeftIso, whiskerRightIso]
  bicategory

/-- Putting a pair in front of a composite respects gauges. -/
theorem liftComp (e : SwapWord L L₂) (e' : SwapWord L₂ L₃) :
    RespectsGauge c (p := .comp (.lift () e) (.lift () e')) (q := .lift () (.comp e e'))
      (compTensorLeft (obj a) (tensorHom (𝟙 (obj b)) ((e.double a b).eval obj))
          (tensorHom (𝟙 (obj b)) ((e'.double a b).eval obj)) ≪≫
        tensorIso (Iso.refl _)
          (compTensorLeft (obj b) ((e.double a b).eval obj) ((e'.double a b).eval obj))) := by
  have e₀ : compTensorLeft (obj a) (tensorHom (𝟙 (obj b)) ((e.double a b).eval obj))
        (tensorHom (𝟙 (obj b)) ((e'.double a b).eval obj)) ≪≫
      tensorIso (Iso.refl _)
        (compTensorLeft (obj b) ((e.double a b).eval obj) ((e'.double a b).eval obj)) =
      tensorComp (𝟙 (obj a)) (tensorHom (𝟙 (obj b)) ((e.double a b).eval obj)) (𝟙 (obj a))
          (tensorHom (𝟙 (obj b)) ((e'.double a b).eval obj)) ≪≫
        tensorIso (λ_ (𝟙 (obj a)))
          (compTensorLeft (obj b) ((e.double a b).eval obj) ((e'.double a b).eval obj)) := by
    ext
    simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Category.assoc]
    erw [← HomFunctor.tensorHom₂_comp]
    simp
  rw [e₀]
  simp only [RespectsGauge, pairsGauge]
  rw [coevHeadNat_comp c ((e.double a b).eval obj) ((e'.double a b).eval obj)]
  exact comp_changeSides_absorb (coevHeadNat c ((e.double a b).eval obj))
    (coevHeadNat c ((e'.double a b).eval obj)) _ (pairsGauge obj c e) (pairsGauge obj c e')

/-- Putting a pair in front of an empty word respects gauges. -/
theorem liftId : RespectsGauge c (p := .lift () (.id L)) (q := .id (() :: L))
    (tensorIso (Iso.refl _) (tensorId (obj b) (nest obj (pairList a b L))) ≪≫
      tensorId (obj a) (tensorObj (obj b) (nest obj (pairList a b L)))) := by
  simp only [RespectsGauge, pairsGauge]
  rw [coevHeadNat_id c (nest obj (pairList a b L))]
  exact idSides_changeSides_absorb _ _ _

end RespectsGauge

end Canon.SymmetricMonoidalBicategoryData
