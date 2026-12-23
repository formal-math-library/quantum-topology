import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.BlockSwap
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.ShiftedPath
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ElbowMoves

/-!
# The interchange of two insertions is compatible with reduction

An inserted pair behind letters is a pair inserted at the head and slid to its place. Inserting two
pairs in the other order therefore changes a normal form by the exchange of their blocks, which is
absorbed, and a move of words.

## Main results

* `PairNormal.compatible_natCoev_coev`: the interchange of two insertions is compatible.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory SymmetricMonoidalComputad

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)} {L L' : List O}

/-- A composite behind an identity in the image of a pseudofunctor. -/
theorem map₂_leftUnitor_map₃Iso {B C : Type*} [Bicategory B] [Bicategory C] (F : B ⥤ᵖ C)
    {q r t : B} (g : q ⟶ r) (h : r ⟶ t) :
    F.map₂Iso (λ_ (g ≫ h)).symm ≪≫ (map₃Iso F (𝟙 q) g h).symm =
      F.mapComp g h ≪≫ (λ_ _).symm ≪≫ whiskerRightIso (F.mapId q).symm _ := by
  ext
  simp only [map₃Iso, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, whiskerLeftIso_inv, whiskerRightIso_hom]
  rw [← cancel_epi (F.map₂ (λ_ (g ≫ h)).hom), ← F.map₂_comp_assoc, Iso.hom_inv_id, F.map₂_id,
    Category.id_comp, F.map₂_left_unitor]
  simp
  rw [← leftUnitor_naturality_assoc, Iso.hom_inv_id_assoc, ← whisker_exchange_assoc]
  simp

/-- A 2-cell carried past a 1-morphism isomorphic to an identity. -/
theorem conj_unit {B : Type u} [Bicategory.{w, v} B] {x y z : B} {P : x ⟶ x} (τ : P ≅ 𝟙 x)
    {F F' : x ⟶ y} (s : F ≅ F') (G : y ⟶ z) :
    (λ_ (F ≫ G)).inv ≫ τ.inv ▷ (F ≫ G) ⊗≫ P ◁ s.hom ▷ G ⊗≫ τ.hom ▷ (F' ≫ G) =
      s.hom ▷ G ≫ (λ_ (F' ≫ G)).inv := by
  calc
    _ = 𝟙 _ ⊗≫ (τ.inv ▷ (F ≫ G) ≫ P ◁ (s.hom ▷ G)) ⊗≫ τ.hom ▷ (F' ≫ G) := by bicategory
    _ = 𝟙 _ ⊗≫ s.hom ▷ G ⊗≫ (τ.inv ≫ τ.hom) ▷ (F' ≫ G) := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- A 2-cell carried in front of a 1-morphism isomorphic to an identity. -/
theorem conj_unit_right {B : Type u} [Bicategory.{w, v} B] {x y z : B} {C : x ⟶ y} {S : y ⟶ z}
    {F : x ⟶ z} {T : z ⟶ z} (s : F ≅ C ≫ S) (τ : T ≅ 𝟙 z) :
    (ρ_ F).inv ≫ F ◁ τ.inv ≫ s.hom ▷ T ≫ (α_ C S T).hom ≫ (λ_ (C ≫ S ≫ T)).inv ≫
        (Iso.refl (𝟙 x)).hom ▷ (C ≫ S ≫ T) ≫ 𝟙 x ◁ C ◁ (S ◁ τ.hom ≫ (ρ_ S).hom) =
      s.hom ≫ (λ_ (C ≫ S)).inv := by
  rw [whisker_exchange_assoc]
  dsimp
  calc
    _ = 𝟙 _ ⊗≫ s.hom ⊗≫ C ◁ S ◁ (τ.inv ≫ τ.hom) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- A letter in front of a layer that inserts a pair at the head before a word. -/
theorem ShiftedEq.exists_cons_coev (x : O) {f : Layer (ElbowLayer a b) L L'}
    {W : SwapWord (a :: b :: L) L'}
    {i : f.eval obj (ElbowLayer.eval obj e c) ≅ coevHead c (nest obj L) ≫ W.eval obj}
    {ρ : f.shifted.eval obj e c ≅ (ShiftedLayer.coev (.id L) W).eval obj e c}
    (h : ShiftedEq obj e c f.shifted (.coev (.id L) W) ρ)
    (hρ : f.shiftedIso obj e c ≪≫ ρ = i ≪≫ (λ_ _).symm) :
    ∃ ρ', ShiftedEq obj e c (Layer.cons x f).shifted
        (.coev (.id (x :: L))
          (.comp (.comp (.lift a (.swap b x L)) (.swap a x (b :: L))) (.lift x W))) ρ' ∧
      (Layer.cons x f).shiftedIso obj e c ≪≫ ρ' =
        tensorIso (Iso.refl _) i ≪≫ (compTensorLeft _ _ _).symm ≪≫
          whiskerRightIso (coevHeadShift c (obj x) (nest obj L)) _ ≪≫ α_ _ _ _ ≪≫
          (λ_ _).symm := by
  refine ⟨_, (h.cons x).trans (.coev (.liftId x L) (.refl _)), ?_⟩
  have hT := congrArg
    (fun j => ((SymmetricMonoidalHomomorphism.leftTensoring (obj x)).map₂Iso j).hom) hρ
  simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp] at hT
  have hu := congrArg Iso.hom (map₂_leftUnitor_map₃Iso
    (SymmetricMonoidalHomomorphism.leftTensoring (obj x)) (coevHead c (nest obj L)) (W.eval obj))
  rw [← comp₃TensorLeft_eq_map₃Iso, leftTensoring_mapId] at hu
  simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom] at hu
  ext
  simp only [Layer.shiftedIso, ShiftedLayer.consIso, SwapMove.eval, bicategoricalIsoComp,
    Iso.trans_hom, Iso.symm_hom, SymmetricMonoidalHomomorphism.compTensorLeft_eq,
    PrelaxFunctor.map₂Iso_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
    Iso.hom_inv_id_assoc]
  erw [reassoc_of% hT, reassoc_of% hu]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  change (λ_ (tensorHom (𝟙 (obj x)) (coevHead c (nest obj L)) ≫
      tensorHom (𝟙 (obj x)) (W.eval obj))).inv ≫ (tensorId (obj x) (nest obj L)).inv ▷
        (tensorHom (𝟙 (obj x)) (coevHead c (nest obj L)) ≫
          tensorHom (𝟙 (obj x)) (W.eval obj)) ≫ _ = _
  refine (Eq.trans ?_ ((congrArg (fun j => 𝟙 _ ⊗≫ j ⊗≫ 𝟙 _)
    (conj_unit (tensorId (obj x) (nest obj L)) (coevHeadShift c (obj x) (nest obj L))
      (tensorHom (𝟙 (obj x)) (W.eval obj)))).trans ?_))
  · dsimp [bicategoricalComp, BicategoricalCoherence.iso, whiskerLeftIso, whiskerRightIso,
      SwapWord.eval, nest]
    bicategory
  · dsimp [bicategoricalComp, BicategoricalCoherence.iso, whiskerLeftIso, whiskerRightIso,
      SwapWord.eval, nest]
    bicategory

/-- An identity behind a 1-morphism in the image of a pseudofunctor. -/
theorem map₂_rightUnitor_inv_mapComp {B C : Type*} [Bicategory B] [Bicategory C] (F : B ⥤ᵖ C)
    {q r : B} (g : q ⟶ r) :
    F.map₂ (ρ_ g).inv ≫ (F.mapComp g (𝟙 r)).hom =
      (ρ_ (F.map g)).inv ≫ F.map g ◁ (F.mapId r).inv := by
  rw [← cancel_epi (F.map₂ (ρ_ g).hom), ← F.map₂_comp_assoc, Iso.hom_inv_id, F.map₂_id,
    Category.id_comp, F.map₂_right_unitor]
  simp

/-- A layer inserting a pair behind one letter inserts it at the head and slides it back. -/
theorem ShiftedEq.exists_coev_shift (x : O) (L : List O) :
    ∃ ρ, ShiftedEq obj e c (Layer.cons x (.of (.coev (a := a) (b := b) L))).shifted
        (.coev (.id (x :: L)) (.comp (.lift a (.swap b x L)) (.swap a x (b :: L)))) ρ ∧
      (Layer.cons x (.of (.coev (a := a) (b := b) L))).shiftedIso obj e c ≪≫ ρ =
        coevHeadShift c (obj x) (nest obj L) ≪≫ (λ_ _).symm := by
  obtain ⟨ρ, hρ, hi⟩ := ShiftedEq.exists_cons_coev x (e := e) (c := c)
    (f := .of (.coev (a := a) (b := b) L)) (W := .id _) (i := (ρ_ _).symm)
    (.coev (.refl _) (.refl _))
    (by ext; simp [Layer.shiftedIso, ElbowLayer.shiftedIso, SwapMove.eval]; bicategory)
  refine ⟨_, hρ.trans (.coev (.refl _) (.trans (.whiskerLeft _ (.liftId x (a :: b :: L)))
    (.rightUnit _))), ?_⟩
  rw [← Iso.trans_assoc, hi]
  have hu := map₂_rightUnitor_inv_mapComp (SymmetricMonoidalHomomorphism.leftTensoring (obj x))
    (coevHead c (nest obj L))
  rw [leftTensoring_mapId] at hu
  ext
  simp only [SymmetricMonoidalHomomorphism.compTensorLeft_eq, SwapMove.eval, Iso.trans_hom,
    Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc]
  erw [reassoc_of% hu]
  exact conj_unit_right (coevHeadShift c (obj x) (nest obj L))
    (tensorId (obj x) (nest obj (a :: b :: L)))

/-- An absorption undone by a slide, conjugated behind a common 1-morphism. -/
theorem conj_absorb {B : Type u} [Bicategory.{w, v} B] {o p m q : B} {X : o ⟶ p} {C₁ : p ⟶ m}
    {C₂ : m ⟶ q} {Y : o ⟶ q} {Z : m ⟶ q} {S W : q ⟶ q} (T : X ≫ C₁ ≫ C₂ ≅ Y)
    (G : C₁ ≫ C₂ ≫ S ≅ C₁ ≫ C₂) (σ : C₂ ≫ W ≅ Z) (Φ : C₁ ≫ C₂ ≅ C₁ ≫ Z) (k : S ≫ W ≅ 𝟙 q)
    (h : whiskerRightIso G _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso C₁ σ ≪≫ Φ.symm =
      whiskerRightIso (α_ _ _ _).symm _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ k ≪≫ ρ_ _) :
    T.inv ≫ X ◁ (Φ.hom ≫ C₁ ◁ σ.inv ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv ≫ T.hom ▷ W =
      (ρ_ Y).inv ≫ Y ◁ k.inv ≫ (α_ _ _ _).inv ≫
        (T.inv ▷ S ≫ (α_ _ _ _).hom ≫ X ◁ ((α_ _ _ _).hom ≫ G.hom) ≫ T.hom) ▷ W := by
  have h' : Φ.hom ≫ C₁ ◁ σ.inv ≫ (α_ _ _ _).inv =
      (ρ_ (C₁ ≫ C₂)).inv ≫ (C₁ ≫ C₂) ◁ k.inv ≫ (α_ _ _ _).inv ≫
        ((α_ _ _ _).hom ≫ G.hom) ▷ W := by
    have := congrArg Iso.inv h
    simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv] at this
    rw [← cancel_mono (G.inv ▷ W)]
    simpa using this
  rw [h']
  calc
    _ = 𝟙 _ ⊗≫ (T.inv ▷ 𝟙 q ≫ (X ≫ C₁ ≫ C₂) ◁ k.inv) ⊗≫ X ◁ G.hom ▷ W ⊗≫ T.hom ▷ W := by
      bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- Two reductions after an interchange of two 1-morphisms differ by its absorption. -/
theorem conj_interchange {B : Type u} [Bicategory.{w, v} B] {o l m q : B} {X : o ⟶ l} {C₁ : l ⟶ m}
    {C₂ Z : m ⟶ q} {W : q ⟶ q} {N₁ A : o ⟶ m} {N₂ M₂ A₁ A₁' D D' : o ⟶ q} (θ₁ : X ≫ C₁ ≅ N₁)
    (θ₂ : N₁ ≫ C₂ ≅ N₂) (η : N₁ ≫ Z ≅ M₂) (p : X ≫ C₁ ≅ A) (p₁ : N₁ ≫ C₂ ≅ A₁)
    (p₂ : A ≫ C₂ ≅ D) (w₁ : A₁ ≫ W ≅ A₁') (w₂ : D ≫ W ≅ D') (Φ : C₁ ≫ C₂ ≅ C₁ ≫ Z)
    (σ : C₂ ≫ W ≅ Z) :
    (((θ₂.symm ≪≫ p₁) ≪≫ (p₁.symm ≪≫ whiskerRightIso (θ₁.symm ≪≫ p) C₂ ≪≫ p₂)) ≪≫
        (((α_ X C₁ C₂).symm ≪≫ whiskerRightIso p C₂ ≪≫ p₂).symm ≪≫
          whiskerLeftIso X (Φ ≪≫ whiskerLeftIso C₁ σ.symm ≪≫ (α_ _ _ _).symm) ≪≫
          (α_ _ _ _).symm ≪≫
          whiskerRightIso ((α_ X C₁ C₂).symm ≪≫ whiskerRightIso p C₂ ≪≫ p₂) W ≪≫ w₂)) ≪≫
      ((η.symm ≪≫ whiskerLeftIso N₁ σ.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso p₁ W ≪≫ w₁) ≪≫
        (w₁.symm ≪≫ whiskerRightIso (p₁.symm ≪≫ whiskerRightIso (θ₁.symm ≪≫ p) C₂ ≪≫ p₂) W ≪≫
          w₂)).symm =
      ((α_ X C₁ (C₂ ≫ 𝟙 q)).symm ≪≫ whiskerRightIso θ₁ _ ≪≫
          ((α_ N₁ C₂ (𝟙 q)).symm ≪≫ whiskerRightIso θ₂ _ ≪≫ ρ_ _)).symm ≪≫
        whiskerLeftIso X (whiskerLeftIso C₁ (ρ_ C₂) ≪≫ Φ ≪≫ whiskerLeftIso C₁ (ρ_ Z).symm) ≪≫
        ((α_ X C₁ (Z ≫ 𝟙 q)).symm ≪≫ whiskerRightIso θ₁ _ ≪≫
          ((α_ N₁ Z (𝟙 q)).symm ≪≫ whiskerRightIso η _ ≪≫ ρ_ _)) := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc,
    Iso.hom_inv_id_assoc]
  calc
    _ = 𝟙 _ ⊗≫ θ₂.inv ⊗≫ θ₁.inv ▷ C₂ ⊗≫ (p.hom ≫ p.inv) ▷ C₂ ⊗≫
          X ◁ Φ.hom ⊗≫ X ◁ C₁ ◁ σ.inv ⊗≫ p.hom ▷ C₂ ▷ W ⊗≫ (p₂.hom ≫ p₂.inv) ▷ W ⊗≫
          p.inv ▷ C₂ ▷ W ⊗≫ θ₁.hom ▷ C₂ ▷ W ⊗≫ (p₁.hom ≫ p₁.inv) ▷ W ⊗≫
          N₁ ◁ σ.hom ⊗≫ η.hom := by bicategory
    _ = 𝟙 _ ⊗≫ θ₂.inv ⊗≫ θ₁.inv ▷ C₂ ⊗≫ X ◁ Φ.hom ⊗≫ X ◁ C₁ ◁ σ.inv ⊗≫
          p.hom ▷ C₂ ▷ W ⊗≫ p.inv ▷ C₂ ▷ W ⊗≫ θ₁.hom ▷ (C₂ ≫ W) ⊗≫ N₁ ◁ σ.hom ⊗≫
          η.hom := by simp only [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ θ₂.inv ⊗≫ θ₁.inv ▷ C₂ ⊗≫ X ◁ Φ.hom ⊗≫ X ◁ C₁ ◁ σ.inv ⊗≫
          (p.hom ≫ p.inv) ▷ C₂ ▷ W ⊗≫ (θ₁.hom ▷ (C₂ ≫ W) ≫ N₁ ◁ σ.hom) ⊗≫ η.hom := by
      bicategory
    _ = 𝟙 _ ⊗≫ θ₂.inv ⊗≫ θ₁.inv ▷ C₂ ⊗≫ X ◁ Φ.hom ⊗≫
          X ◁ C₁ ◁ (σ.inv ≫ σ.hom) ⊗≫ θ₁.hom ▷ Z ⊗≫ η.hom := by
      rw [← whisker_exchange, Iso.hom_inv_id]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

namespace PairNormal

variable {φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)}

/-- A step along a layer that inserts a pair at the head before a word inserts that pair and
appends the word. -/
theorem Steps.related_coev (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b)
    {f : Layer (ElbowLayer a b) L L'} {W : SwapWord (a :: b :: L) L'}
    {i : f.eval obj (ElbowLayer.eval obj e c) ≅ coevHead c (nest obj L) ≫ W.eval obj}
    {ρ : f.shifted.eval obj e c ≅ (ShiftedLayer.coev (.id L) W).eval obj e c}
    (h : ShiftedEq obj e c f.shifted (.coev (.id L) W) ρ)
    (hρ : f.shiftedIso obj e c ≪≫ ρ = i ≪≫ (λ_ _).symm) {N : PairNormal a b L}
    {N' : PairNormal a b L'}
    {θ : N.eval obj e c ≫ f.eval obj (ElbowLayer.eval obj e c) ≅ N'.eval obj e c}
    (hs : Steps φ N f N' θ) :
    Related obj e c N' (N.addPair.appendWord W)
      (θ.symm ≪≫ whiskerLeftIso _ i ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (N.evalAddPair obj e c) _ ≪≫ N.addPair.evalAppendWord obj e c W) := by
  obtain rfl : i = f.shiftedIso obj e c ≪≫ ρ ≪≫ λ_ _ := by
    rw [← Iso.trans_assoc, hρ]; ext; simp
  cases hs with
  | mk hA =>
    have hr : Related obj e c (N.appendWord (.id L)) N _ :=
      Related.moveWord (SwapMove.rightUnit N.word)
    convert (h.related H hφ hab hA (.coev N (.id L) W)).trans (hr.addPair.appendWord W) using 1
    ext
    simp only [evalAppendWord, SwapMove.eval]
    dsimp [whiskerLeftIso, whiskerRightIso]
    simp
    bicategory

/-- A step along an insertion at the head inserts that pair. -/
theorem Steps.related_coev_head (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b)
    {N : PairNormal a b L} {N' : PairNormal a b (a :: b :: L)}
    {θ : N.eval obj e c ≫ coevHead c (nest obj L) ≅ N'.eval obj e c}
    (hs : Steps φ N (.of (.coev L)) N' θ) :
    Related obj e c N' N.addPair (θ.symm ≪≫ N.evalAddPair obj e c) := by
  have hρ : (Layer.of (ElbowLayer.coev L)).shiftedIso obj e c ≪≫
      (whiskerRightIso ((SwapMove.refl (SwapWord.id L)).eval obj) _ ≪≫
        whiskerLeftIso _
          (whiskerLeftIso _ ((SwapMove.refl (SwapWord.id (a :: b :: L))).eval obj))) =
      (ρ_ (coevHead c (nest obj L))).symm ≪≫ (λ_ _).symm := by
    ext
    simp [Layer.shiftedIso, ElbowLayer.shiftedIso, SwapMove.eval]; bicategory
  convert (Steps.related_coev H hφ hab (.coev (.refl _) (.refl _)) hρ hs).trans
    (Related.moveWord (SwapMove.rightUnit N.addPair.word)) using 1
  ext
  simp [evalAppendWord, SwapMove.eval]

/-- Two inserted pairs absorb the slide of the second pair to its place behind the first, after
their interchange. -/
theorem Related.slideTwice (H : GaugeCoherent obj c) (N : PairNormal a b L) :
    Related obj e c N.addPair.addPair
      (N.addPair.addPair.appendWord (slideTwiceBackWord a b a b L))
      (N.evalAddPairTwice.symm ≪≫
        whiskerLeftIso _ (coevHeadNat c (coevHead c (nest obj L)) ≪≫
          whiskerLeftIso _ (coevHeadSlideTwice obj c a b L).symm ≪≫ (α_ _ _ _).symm) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso N.evalAddPairTwice _ ≪≫
        N.addPair.addPair.evalAppendWord obj e c _) := by
  obtain ⟨k, hk⟩ := exists_blockSwap_absorb_back c L
  let m : SwapMove
      (.comp (.comp N.addPair.addPair.word (SymmetricMonoidalBicategoryData.blockSwap a b L))
      (slideTwiceBackWord a b a b L)) N.addPair.addPair.word :=
    .trans (.assoc _ _ _) (.trans (.whiskerLeft _ k) (.rightUnit _))
  have h := ((Related.moveWord (obj := obj) (e := e) (c := c) (n := N.loops) m).symm H).trans
    ((Related.blockSwap (e := e) (c := c) N).appendWord (slideTwiceBackWord a b a b L))
  convert h using 1
  ext
  simp only [evalAppendWord, SwapMove.eval, m, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom]
  refine Eq.trans ?_ ((congrArg (fun j => 𝟙 _ ⊗≫ j ⊗≫ 𝟙 _)
    (conj_absorb (evalAddPairTwice (e := e) N) (coevHeadTwiceBlockSwap obj c L)
      (coevHeadSlideTwice obj c a b L) (coevHeadNat c (coevHead c (nest obj L))) (k.eval obj)
      hk)).trans ?_)
  · dsimp [bicategoricalComp, BicategoricalCoherence.iso, whiskerLeftIso, whiskerRightIso,
      SwapWord.eval, nest]
    bicategory
  · dsimp [bicategoricalComp, BicategoricalCoherence.iso, whiskerLeftIso, whiskerRightIso,
      SwapWord.eval, nest]
    bicategory

/-- The interchange of two insertions is compatible with reduction. -/
theorem compatible_natCoev_coev (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b)
    (d : ElbowIsos obj a b e c) (L : List O) :
    Compatible φ ((ElbowMove.natCoev (.of (.coev (a := a) (b := b) L))).eval d) := by
  refine compatible_of_exists H hφ fun N => ?_
  obtain ⟨N₁, θ₁, h₁⟩ := Steps.exists_of_ne (e := e) (c := c) (φ := φ) hab N (.of (.coev L))
  obtain ⟨N₂, θ₂, h₂⟩ := Steps.exists_of_ne (e := e) (c := c) (φ := φ) hab N₁
    (.of (.coev (a :: b :: L)))
  obtain ⟨M₂, η, k₂⟩ := Steps.exists_of_ne (e := e) (c := c) (φ := φ) hab N₁
    (.cons a (.cons b (.of (.coev L))))
  refine ⟨N, _, N₂, M₂, _, _, Related.refl N, .cons h₁ (.cons h₂ (.nil _)),
    .cons h₁ (.cons k₂ (.nil _)), ?_⟩
  obtain ⟨ρb, hb, hib⟩ := ShiftedEq.exists_coev_shift (e := e) (c := c) (a := a) (b := b) b L
  obtain ⟨ρa, ha, hia⟩ := hb.exists_cons_coev a hib
  have r₁ := Steps.related_coev_head H hφ hab h₁
  have r₂ := (Steps.related_coev_head H hφ hab h₂).trans r₁.addPair
  have r₃ := (Steps.related_coev (f := .cons a (.cons b (.of (.coev L))))
    (W := slideTwiceBackWord a b a b L) (i := (coevHeadSlideTwice obj c a b L).symm) H hφ hab ha
    (hia.trans (by ext; simp [coevHeadSlideTwice])) k₂).trans
    (r₁.addPair.appendWord (slideTwiceBackWord a b a b L))
  convert (r₂.trans (Related.slideTwice H N)).trans (r₃.symm H) using 1
  exact (conj_interchange θ₁ θ₂ η (N.evalAddPair obj e c) (N₁.evalAddPair obj e c)
    (N.addPair.evalAddPair obj e c) (N₁.addPair.evalAppendWord obj e c _)
    (N.addPair.addPair.evalAppendWord obj e c _) (coevHeadNat c (coevHead c (nest obj L)))
    (coevHeadSlideTwice obj c a b L)).symm

end PairNormal

end Canon.SymmetricMonoidalBicategoryData
