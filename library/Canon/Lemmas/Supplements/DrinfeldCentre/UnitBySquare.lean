/-
Cells of the Drinfeld centre and tensor products with an object equivalent to the unit.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.CentreCellClosure
import Canon.Lemmas.HigherFusion.FusionTwo.CentreTransfer.PullBraiding
import Canon.Lemmas.HigherFusion.FusionTwo.HalfBraidingNatural.TensorMonoidality
import Canon.Lemmas.Supplements.DrinfeldCentre.WhiskerBijections
import Canon.Lemmas.Supplements.FreeLinear.Laws
import Canon.Lemmas.FurtherNotions.FusionTwo.UnitUnique
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.TensorCell

/-!
# The unit of the Drinfeld centre by its square

Let `J` be a half-braided object with an equivalence `ι : 1 ⟶ J` in a monoidal bicategory.  If an
equivalence `J ⊗ J ⟶ J` is a 1-morphism of the Drinfeld centre, so is `ι`, from the unit object with
the half-braiding of the two unitors (`exists_unitCell`).  For the cells over `ι` are determined by
their tensor product with `J`, and so are the naturality squares and the monoidality cells of a
half-braiding.

* `Supplements.bijective_tensorSquare_left`, `Supplements.bijective_tensorSquare_right`: cells and
  naturality squares.
* `Supplements.tensorMonoidality_injective`: monoidality cells.
* `Supplements.exists_cellNatural`, `Supplements.exists_cellMonoidal`: the structure of a
  half-braiding along cells over an equivalence.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion FurtherProofs.EmergentFermions
open FurtherNotions.UnitUnique (isEquivalence_assocApp)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace Supplements

variable {M : Type u} [Bicategory.{w, v} M]

section Under

variable {S : TensorAssociator M} {a a' a'' : M} {h : BraidFamily S a} {h' : BraidFamily S a'}
  {h'' : BraidFamily S a''} {f : a ⟶ a'}

/-- Cells over a composite with an equivalence come from cells over the first factor. -/
theorem bijective_compCell {g : a' ⟶ a''} (hg : Bicategory.IsEquivalence g)
    (δ : CellOver S h' h'' g) (x : M) :
    Function.Bijective fun γ : S.tensorHom f (𝟙 x) ≫ h' x ≅ h x ≫ S.tensorHom (𝟙 x) f =>
      whiskerRightIso (rightComp f g x) _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (δ x) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso γ _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso _ (leftComp x f g).symm := by
  have h := (bijective_trans (whiskerRightIso (rightComp f g x) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (δ x) ≪≫ (α_ _ _ _).symm)
    (α_ _ _ _ ≪≫ whiskerLeftIso _ (leftComp x f g).symm)).comp
      (bijective_whiskerRightIso (SymBicatGeneral.isEquivalence_tensorHom S (.id x) hg)
        (S.tensorHom f (𝟙 x) ≫ h' x) (h x ≫ S.tensorHom (𝟙 x) f))
  refine (congrArg Function.Bijective (funext fun γ => ?_)).mp h
  simp

variable (hf : Bicategory.IsEquivalence f)

include hf

/-- There are naturality squares for which cells over an equivalence are natural. -/
theorem exists_cellNatural (γ : CellOver S h h' f) (n' : FamilySquares S h') :
    ∃ n : FamilySquares S h, CellNatural n n' γ := by
  have key (x x' : M) (g : x ⟶ x') :
      ∃ n : S.tensorHom (𝟙 a) g ≫ h x' ≅ h x ≫ S.tensorHom g (𝟙 a),
        pasteNat n (S.tensorInterchange g f) = (whiskerLeftIso _ (γ x')).symm ≪≫
          pasteNat (S.tensorInterchange f g).symm (n' g) ≪≫ whiskerRightIso (γ x) _ :=
    (bijective_pasteNat_right (SymBicatGeneral.isEquivalence_tensorHom S (.id x') hf) _).2 _
  choose n hn using key
  refine ⟨fun {x x'} g => n x x' g, fun {x x'} g => ?_⟩
  rw [hn]
  simp

/-- Naturality squares for which cells over an equivalence are natural are unique. -/
theorem cellNatural_unique {γ : CellOver S h h' f} {n m : FamilySquares S h}
    {n' : FamilySquares S h'} (hn : CellNatural n n' γ) (hm : CellNatural m n' γ) {x x' : M}
    (g : x ⟶ x') : n g = m g :=
  (bijective_pasteNat_right (SymBicatGeneral.isEquivalence_tensorHom S (.id x') hf)
    (S.tensorInterchange g f)).1 (Iso.ext ((cancel_epi (whiskerLeftIso _ (γ x')).hom).1
      ((hn g).trans (hm g).symm)))

/-- There are monoidality cells for which cells over an equivalence are monoidal. -/
theorem exists_cellMonoidal (γ : CellOver S h h' f) (R' : ∀ x y, MonoidalityCell S h' x y) :
    ∃ R : ∀ x y, MonoidalityCell S h x y, CellMonoidal R R' γ := by
  have key (x y : M) : ∃ R : MonoidalityCell S h x y,
      whiskerRightIso R (S.tensorHom (𝟙 x) (S.tensorHom (𝟙 y) f)) =
        (pasteNat (S.assocNat f (𝟙 x) (𝟙 y))
          (pasteNat (cellAtTensor γ x y) (S.assocNat (𝟙 x) (𝟙 y) f))).symm ≪≫
        whiskerLeftIso (S.tensorHom (S.tensorHom f (𝟙 x)) (𝟙 y)) (R' x y) ≪≫
          pasteNat (S.tensorNat (γ x) (idNat (𝟙 y)))
            (pasteNat (S.assocNat (𝟙 x) f (𝟙 y)) (S.tensorNat (idNat (𝟙 x)) (γ y))) :=
    (bijective_whiskerRightIso (SymBicatGeneral.isEquivalence_tensorHom S (.id x)
      (SymBicatGeneral.isEquivalence_tensorHom S (.id y) hf)) _ _).2 _
  choose R hR using key
  refine ⟨R, fun x y => ?_⟩
  have e := congrArg Iso.hom (hR x y)
  rw [whiskerRightIso_hom] at e
  rw [e]
  simp

/-- Monoidality cells for which cells over an equivalence are monoidal are unique. -/
theorem cellMonoidal_unique {γ : CellOver S h h' f} {R Q : ∀ x y, MonoidalityCell S h x y}
    {R' : ∀ x y, MonoidalityCell S h' x y} (hR : CellMonoidal R R' γ) (hQ : CellMonoidal Q R' γ) :
    R = Q := by
  funext x y
  refine (bijective_whiskerRightIso (SymBicatGeneral.isEquivalence_tensorHom S (.id x)
    (SymBicatGeneral.isEquivalence_tensorHom S (.id y) hf)) _ _).1 (Iso.ext ?_)
  exact (cancel_epi _).1 ((hR x y).symm.trans (hQ x y))

end Under

section Composite

variable {MC : MonoidalBicategory M}

/-- The square of a composite half-braiding determines that of the first factor, if the second one
is equivalent to the unit. -/
theorem bijective_tensorSquare_left {a b a' x x' : M} {hx : MC.tensorObj a x ⟶ MC.tensorObj x a}
    {kx : MC.tensorObj b x ⟶ MC.tensorObj x b} {hx' : MC.tensorObj a' x' ⟶ MC.tensorObj x' a'}
    {kx' : MC.tensorObj b x' ⟶ MC.tensorObj x' b} {p : a ⟶ a'} {g : x ⟶ x'}
    {z : MC.tensorUnit.unit ⟶ b} (hz : Bicategory.IsEquivalence z)
    (hk : Bicategory.IsEquivalence kx)
    (τ : MC.tensorHom (𝟙 b) g ≫ kx' ≅ kx ≫ MC.tensorHom g (𝟙 b)) :
    Function.Bijective fun σ : MC.tensorHom p g ≫ hx' ≅ hx ≫ MC.tensorHom g p =>
      tensorSquare (S := MC.toTensorAssociator) σ τ := by
  have ha : Bicategory.IsEquivalence (MC.assocInvApp a x b) :=
    ⟨_, ⟨(MC.assocCounitIso _ _ _).symm⟩, ⟨(MC.assocUnitIso _ _ _).symm⟩⟩
  exact (bijective_pasteNat_left (isEquivalence_assocApp _ _ _) _).comp <|
    (bijective_pasteNat_left (SymBicatGeneral.isEquivalence_tensorHom _ (.id a) hk) _).comp <|
    (bijective_pasteNat_left ha _).comp <|
    (bijective_pasteNat_right (isEquivalence_assocApp _ _ _) _).comp <|
    (bijective_trans _ _).comp
      (bijective_tensorHomIso_right MC.tensorUnit hz (λ_ (𝟙 b)) (idNat (𝟙 b)) _ _)

/-- The square of a composite half-braiding determines that of the second factor, if the first one
is equivalent to the unit. -/
theorem bijective_tensorSquare_right {a b b' x x' : M} {hx : MC.tensorObj a x ⟶ MC.tensorObj x a}
    {kx : MC.tensorObj b x ⟶ MC.tensorObj x b} {hx' : MC.tensorObj a x' ⟶ MC.tensorObj x' a}
    {kx' : MC.tensorObj b' x' ⟶ MC.tensorObj x' b'} {q : b ⟶ b'} {g : x ⟶ x'}
    {z : MC.tensorUnit.unit ⟶ a} (hz : Bicategory.IsEquivalence z)
    (hh : Bicategory.IsEquivalence hx')
    (σ : MC.tensorHom (𝟙 a) g ≫ hx' ≅ hx ≫ MC.tensorHom g (𝟙 a)) :
    Function.Bijective fun τ : MC.tensorHom q g ≫ kx' ≅ kx ≫ MC.tensorHom g q =>
      tensorSquare (S := MC.toTensorAssociator) σ τ := by
  have ha : Bicategory.IsEquivalence (MC.assocInvApp a x' b') :=
    ⟨_, ⟨(MC.assocCounitIso _ _ _).symm⟩, ⟨(MC.assocUnitIso _ _ _).symm⟩⟩
  exact (bijective_pasteNat_left (isEquivalence_assocApp _ _ _) _).comp <|
    (bijective_pasteNat_right (ha.comp ((SymBicatGeneral.isEquivalence_tensorHom _ hh
      (.id b')).comp (isEquivalence_assocApp _ _ _))) _).comp <|
    (bijective_trans _ _).comp
      (bijective_tensorHomIso_left MC.tensorUnit hz (λ_ (𝟙 a)) (idNat (𝟙 a)) _ _)

variable {a b : M} {h : BraidFamily MC.toTensorAssociator a}
  {k : BraidFamily MC.toTensorAssociator b} (hk : ∀ x, Bicategory.IsEquivalence (k x))
  {z : MC.tensorUnit.unit ⟶ b} (hz : Bicategory.IsEquivalence z)

include hk hz

/-- The naturality squares of a composite half-braiding determine those of the first factor, if the
second one is equivalent to the unit. -/
theorem tensorFamilySquares_injective {n n' : FamilySquares MC.toTensorAssociator h}
    {m : FamilySquares MC.toTensorAssociator k} {x x' : M} {g : x ⟶ x'}
    (e : tensorFamilySquares n m g = tensorFamilySquares n' m g) : n g = n' g :=
  ((bijective_trans _ _).comp (bijective_tensorSquare_left hz (hk x) (m g))).1 e

/-- The monoidality cells of a composite half-braiding determine those of the first factor, if the
second one is equivalent to the unit. -/
theorem tensorMonoidality_injective {R R' : ∀ x y, MonoidalityCell MC.toTensorAssociator h x y}
    {Q : ∀ x y, MonoidalityCell MC.toTensorAssociator k x y} {x y : M}
    (e : tensorMonoidality MC.pentagonator R Q x y = tensorMonoidality MC.pentagonator R' Q x y) :
    R x y = R' x y := by
  have e₁ := congrArg Iso.inv e
  simp only [tensorMonoidality, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_inv] at e₁
  repeat replace e₁ := (cancel_epi _).1 e₁
  replace e₁ := (cancel_mono _).1 e₁
  have ha (x y z : M) : Bicategory.IsEquivalence (MC.assocInvApp x y z) :=
    ⟨_, ⟨(MC.assocCounitIso _ _ _).symm⟩, ⟨(MC.assocUnitIso _ _ _).symm⟩⟩
  have e₂ := (bijective_whiskerLeftIso ((isEquivalence_assocApp _ _ _).comp
    ((isEquivalence_assocApp _ _ _).comp ((SymBicatGeneral.isEquivalence_tensorHom _ (.id a)
      (hk _)).comp ((ha _ _ _).comp (SymBicatGeneral.isEquivalence_tensorHom _ (ha _ _ _)
        (.id b)))))) _ _).1 (Iso.ext e₁)
  have e₃ := (bijective_whiskerRightIso ((isEquivalence_assocApp _ _ _).comp
    (SymBicatGeneral.isEquivalence_tensorHom _ (.id x) (isEquivalence_assocApp _ _ _))) _ _).1 e₂
  exact Iso.symm_eq_iff.1 ((bijective_tensorHomIso_right MC.tensorUnit hz (λ_ _ ≪≫ λ_ _)
    (Iso.refl _) _ _).1 (Iso.ext ((cancel_mono _).1 ((cancel_epi _).1 ((cancel_epi _).1
      (congrArg Iso.hom e₃))))))

end Composite

variable {MC : MonoidalBicategory M}

/-- **The unit of the centre by its square.** An equivalence from the unit object to a half-braided
object `J` is a 1-morphism of the centre if some equivalence `J ⊗ J ⟶ J` is. -/
theorem exists_unitCell {J : M} (h : TwoHalfBraiding MC J) {ι : MC.tensorUnit.unit ⟶ J}
    (hι : Bicategory.IsEquivalence ι) {m : MC.tensorObj J J ⟶ J} (hm : Bicategory.IsEquivalence m)
    {ε : CellOver MC.toTensorAssociator (tensorFamily h.app h.app) h.app m}
    (hε : CellNatural (tensorFamilySquares h.squares h.squares) h.squares ε)
    (hε' : CellMonoidal (tensorMonoidality MC.pentagonator h.monoidality h.monoidality)
      h.monoidality ε) (γ : MC.tensorUnit.lApp J ≅ MC.tensorHom ι (𝟙 J) ≫ m) :
    ∃ t : CellOver MC.toTensorAssociator (unitBraid MC).app h.app ι,
      CellNatural (fun g => (unitBraid MC).naturality g) h.squares t ∧
      CellMonoidal (unitMonoidality MC) h.monoidality t ∧
      CellCompatible (leftUnitorCell MC h.app)
        (HigherFusion.compCell (tensorCell t (idCell h.app)) ε) γ.hom := by
  have hk (x : M) : Bicategory.IsEquivalence (h.app x) := isEquivalence_braid h x
  have he : CellCompatible (leftUnitorCell MC h.app) (leftUnitorCell MC h.app)
      (γ.hom ≫ γ.inv) := by
    rw [γ.hom_inv_id]
    exact CellCompatible.id _
  let κ := retractCell (leftUnitorCell MC h.app) γ.inv_hom_id he
  have hκ : CellNatural (tensorFamilySquares (fun g => (unitBraid MC).naturality g) h.squares)
      h.squares κ := CellNatural.retractCell _ _ (leftUnitorCell_cellNatural MC h.squares)
  have hκ' : CellMonoidal (tensorMonoidality MC.pentagonator (unitMonoidality MC) h.monoidality)
      h.monoidality κ := CellMonoidal.retractCell _ _ ((unitLaws MC).left h)
  choose t ht using fun x => ((bijective_compCell hm ε x).comp
    (bijective_tensorSquare_left hι (hk x) (idCell h.app x))).2 (κ x)
  have ht' : HigherFusion.compCell (tensorCell t (idCell h.app)) ε = κ := funext ht
  obtain ⟨n, hn⟩ := exists_cellNatural hι t h.squares
  obtain ⟨R, hR⟩ := exists_cellMonoidal hι t h.monoidality
  have hn' : CellNatural (tensorFamilySquares n h.squares) h.squares κ := ht' ▸
    CellNatural.compCell (cellNatural_tensorCell hn (cellNatural_idCell h.squares)) hε
  have hR' : CellMonoidal (tensorMonoidality MC.pentagonator R h.monoidality) h.monoidality κ :=
    ht' ▸ CellMonoidal.compCell (CellMonoidal.tensorCell MC.pentagonator hR
      (cellMonoidal_idCell h.monoidality)) hε'
  have hιm := (SymBicatGeneral.isEquivalence_tensorHom MC.toTensorAssociator hι (.id J)).comp hm
  have en {x x' : M} (g : x ⟶ x') : n g = (unitBraid MC).naturality g :=
    tensorFamilySquares_injective hk hι (cellNatural_unique hιm hn' hκ g)
  have eR : R = unitMonoidality MC := funext₂ fun x y =>
    tensorMonoidality_injective hk hι (congrFun₂ (cellMonoidal_unique hιm hR' hκ') x y)
  exact ⟨t, fun {x x'} g => (congrArg (fun s => _ ◁ (t x').hom ≫ (pasteNat s _).hom = _) (en g)).mp
    (hn g), eR ▸ hR, ht' ▸ cellCompatible_retraction _ _⟩

end Supplements

end
