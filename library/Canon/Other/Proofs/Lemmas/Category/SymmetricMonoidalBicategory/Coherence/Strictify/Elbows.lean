import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Cancel
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.CancellationZigzagNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.CoevPath
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Braiding.Paths
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.StructureSlides

/-!
# The paths of elbows and their exchanges

An evaluation and a coevaluation, read in front of a list, are single elbow layers. Exchanging one
of these layers with a path further to the right is the interchange of the head elbow with that
path, so elbows slide as soon as the interchanges with single layers are in the congruence.

## Main definitions

* `SymmetricMonoidalComputad.PathReading.ev`, `PathReading.coev`: the readings of elbows.

## Main results

* `SymmetricMonoidalComputad.PathReading.mem_exchange_ev`, `mem_exchange_coev`: elbows slide.
-/

namespace Canon

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalBicategory

universe w v u t

namespace BicatSquare

variable {B : Type u} [Bicategory.{w, v} B] {a a' b b' m m' n n' : B}

/-- A composite behind an equivalence, with the inverse of the equivalence inserted. -/
def equivalenceSquare (α : a ≌ b) (F : a ⟶ m) (l : m ⟶ n) :
    BicatSquare α.hom l F (α.inv ≫ F ≫ l) :=
  (λ_ _).symm ≪≫ whiskerRightIso α.unit _ ≪≫ α_ _ _ _

/-- Inserting an inverse equivalence exchanges with squares by the pasting of the mate of the
first square with the two others. -/
theorem isNatural_equivalenceSquare {α : a ≌ b} {α' : a' ≌ b'} {F : a ⟶ m} {F' : a' ⟶ m'}
    {l : m ⟶ n} {l' : m' ⟶ n'} {X : a ⟶ a'} {Y : b ⟶ b'} {G : m ⟶ m'} {Q : n ⟶ n'}
    (N : BicatSquare α.hom α'.hom X Y) (M : BicatSquare F F' X G) (L : BicatSquare l l' G Q) :
    IsNatural (BicatSquare.comp (equivalenceSquare α F l) L)
      (BicatSquare.comp N (equivalenceSquare α' F' l'))
      M.inv (BicatSquare.paste N.mate (BicatSquare.paste M L)).inv := by
  have h := isCompatible_paste_mate N
  simp only [IsNatural]
  simp only [IsCompatible] at h
  generalize N.mate = W at h ⊢
  rw [← cancel_mono (α.hom ◁ (BicatSquare.paste W (BicatSquare.paste M L)).hom)]
  simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id]
  dsimp [equivalenceSquare, whiskerLeftIso, whiskerRightIso] at h ⊢
  have h' : 𝟙 ((X ≫ α'.hom) ≫ α'.inv) ⊗≫ N.hom ▷ α'.inv ⊗≫ α.hom ◁ W.hom ⊗≫
      𝟙 ((α.hom ≫ α.inv) ≫ X) = 𝟙 _ ⊗≫ X ◁ α'.unit.inv ⊗≫ α.unit.hom ▷ X := by
    rw [← cancel_mono (α.unit.inv ▷ X), ← cancel_mono (λ_ X).hom]
    calc _ = 𝟙 _ ⊗≫ (((α_ X α'.hom α'.inv).inv ≫ N.hom ▷ α'.inv ≫ (α_ α.hom Y α'.inv).hom ≫
          α.hom ◁ W.hom ≫ (α_ α.hom α.inv X).inv) ≫ α.unit.inv ▷ X) ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ X ◁ α'.unit.inv ⊗≫ (α.unit.hom ≫ α.unit.inv) ▷ X ⊗≫ 𝟙 _ := by
        rw [← h, Iso.hom_inv_id]; bicategory
      _ = _ := by bicategory
  calc _ = M.inv ▷ l' ⊗≫ X ◁ α'.unit.hom ▷ (F' ≫ l') ⊗≫
        (𝟙 ((X ≫ α'.hom) ≫ α'.inv) ⊗≫ N.hom ▷ α'.inv ⊗≫ α.hom ◁ W.hom ⊗≫
          𝟙 ((α.hom ≫ α.inv) ≫ X)) ▷ (F' ≫ l') ⊗≫
          α.hom ◁ α.inv ◁ (M.hom ▷ l' ⊗≫ F ◁ L.hom) ⊗≫ 𝟙 _ := by bicategory
    _ = M.inv ▷ l' ⊗≫ X ◁ (α'.unit.hom ≫ α'.unit.inv) ▷ (F' ≫ l') ⊗≫
          (α.unit.hom ▷ (X ≫ F' ≫ l') ≫
            (α.hom ≫ α.inv) ◁ (𝟙 _ ⊗≫ M.hom ▷ l' ⊗≫ F ◁ L.hom)) ⊗≫ 𝟙 _ := by
      rw [h']; bicategory
    _ = 𝟙 _ ⊗≫ (M.inv ≫ M.hom) ▷ l' ⊗≫ F ◁ L.hom ⊗≫ α.unit.hom ▷ (F ≫ l ≫ Q) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, Iso.hom_inv_id]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

end BicatSquare

namespace SymmetricMonoidalComputad

variable {O : Type t} {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {obj : O → M}

/-- A path slides through the reading of two letters by the square of the associator. -/
theorem Word.isCompatible_slide_pair {G : List O → List O → Type t}
    {hom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')} (a b : O) {l l' : List O}
    (q : Layers G l l') :
    BicatSquare.IsCompatible ((Word.tensor (.of a) (.of b)).slide obj hom q)
      (BicatSquare.changeSides
        (tensorIso (tensorId (obj a) (obj b)) (Iso.refl (q.eval obj hom)))
        ((q.lift b).evalLift obj hom a ≪≫ tensorIso (Iso.refl _) (q.evalLift obj hom b)).symm
        (associatorNat (𝟙 (obj a)) (𝟙 (obj b)) (q.eval obj hom)))
      (associatorReadingIso (obj a) (obj b) (nest obj l))
      (associatorReadingIso (obj a) (obj b) (nest obj l')) := by
  let g := tensorHom (𝟙 (obj a)) (tensorHom (𝟙 (obj b)) (q.eval obj hom))
  let p := tensorIso (Iso.refl (𝟙 (obj a))) (q.evalLift obj hom b).symm
  have e : (Word.of a).slide obj hom (q.lift b) =
      BicatSquare.changeSides p (p ≪≫ ((q.lift b).evalLift obj hom a).symm)
        (BicatSquare.id g) := by
    change BicatSquare.changeSides _ _ _ = _
    rw [← BicatSquare.changeSides_id_same p, BicatSquare.changeSides_changeSides]
    simp [g]
  have hX : BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 (obj a)))
        ((Word.of b).slide obj hom q)) ((Word.of a).slide obj hom (q.lift b)))
      (BicatSquare.changeSides (Iso.refl g) (p ≪≫ ((q.lift b).evalLift obj hom a).symm)
        (BicatSquare.id g))
      (ρ_ _ ≪≫ tensorId (obj a) (tensorObj (obj b) (nest obj l)))
      (ρ_ _ ≪≫ tensorId (obj a) (tensorObj (obj b) (nest obj l'))) := by
    rw [e]
    change BicatSquare.IsCompatible (BicatSquare.paste (BicatSquare.tensor _
      (BicatSquare.changeSides _ _ _)) _) _ _ _
    rw [BicatSquare.tensor_id_changeSides, tensorIso_refl, BicatSquare.paste_changeSides]
    exact ((BicatSquare.isCompatible_paste_id _).changeSides _ _).trans
      ((BicatSquare.isCompatible_tensor_id _ _).changeSides _ _)
  have h := (hX.pasteLeft (BicatSquare.changeSides
    (tensorIso (tensorId (obj a) (obj b)) (Iso.refl (q.eval obj hom))) (Iso.refl g)
    (associatorNat (𝟙 (obj a)) (𝟙 (obj b)) (q.eval obj hom))))
  rw [BicatSquare.paste_changeSides] at h
  refine h.trans ?_
  exact (BicatSquare.isCompatible_paste_id _).changeSides _ _

variable {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)}

namespace PathReading

variable (obj e c) in
/-- An evaluation removes the pair at the head. -/
@[reducible]
def ev : PathReading obj (ElbowLayer a b) (ElbowLayer.eval obj e c) (.tensor (.of a) (.of b))
    .unit e where
  path l := Layers.cons (.of (.ev l)) (.nil l)
  square l := BicatSquare.changeEnds (associatorReadingIso (obj a) (obj b) (nest obj l)).symm
    (Iso.refl _) (BicatSquare.changeSides (Iso.refl _) (ρ_ _).symm
      (BicatSquare.equivalenceSquare (associator (obj a) (obj b) (nest obj l))
        (tensorHom e (𝟙 (nest obj l)))
        (SymmetricMonoidalBicategoryData.leftUnitor (nest obj l)).hom))

variable (obj e c) in
/-- A coevaluation inserts the pair at the head. -/
@[reducible]
def coev : PathReading obj (ElbowLayer a b) (ElbowLayer.eval obj e c) .unit
    (.tensor (.of a) (.of b)) c where
  path l := Layers.cons (.of (.coev l)) (.nil _)
  square l := BicatSquare.changeEnds (Iso.refl _)
    (associatorReadingIso (obj a) (obj b) (nest obj l)).symm
    (BicatSquare.changeSides (Iso.refl _) (ρ_ _).symm
      (BicatSquare.equivalenceSquare (SymmetricMonoidalBicategoryData.leftUnitor (nest obj l))
        (tensorHom c (𝟙 (nest obj l))) (associator (obj a) (obj b) (nest obj l)).hom))

/-- The exchange of an evaluation is the interchange of the removed pair, undone. -/
theorem exchange_ev {l l' : List O} (q : Layers (ElbowLayer a b) l l') :
    LayerReading.exchange ((ev obj e c).square l) ((ev obj e c).square l') q =
      whiskerRightIso (ρ_ _) _ ≪≫ (evHeadNat e (q.eval obj (ElbowLayer.eval obj e c))).symm ≪≫
        whiskerRightIso ((q.lift b).evalLift obj _ a ≪≫
          tensorIso (Iso.refl _) (q.evalLift obj _ b)).symm _ ≪≫
        whiskerLeftIso _ (ρ_ _).symm := by
  refine Iso.ext (BicatSquare.IsNatural.eq_transport
    ((Word.tensor (.of a) (.of b)).readingInverse obj l) ?_).symm
  refine BicatSquare.IsNatural.congr
    (s := BicatSquare.comp (BicatSquare.changeSides (Iso.refl _) (ρ_ _).symm
      (BicatSquare.equivalenceSquare (associator (obj a) (obj b) (nest obj l)) _ _))
      (leftUnitorNat (q.eval obj (ElbowLayer.eval obj e c))))
    (t := BicatSquare.comp
      (BicatSquare.changeSides (tensorIso (tensorId (obj a) (obj b)) (Iso.refl _))
        ((q.lift b).evalLift obj _ a ≪≫ tensorIso (Iso.refl _) (q.evalLift obj _ b)).symm
        (associatorNat (𝟙 (obj a)) (𝟙 (obj b)) (q.eval obj (ElbowLayer.eval obj e c))))
      (BicatSquare.changeSides (Iso.refl _) (ρ_ _).symm
        (BicatSquare.equivalenceSquare (associator (obj a) (obj b) (nest obj l')) _ _)))
    (P := (associatorReadingIso (obj a) (obj b) (nest obj l)).symm) (Q := Iso.refl _)
    ((BicatSquare.isCompatible_changeEnds _ _ _).comp (BicatSquare.isCompatible_refl _))
    ((Word.isCompatible_slide_pair a b q).symm.comp (BicatSquare.isCompatible_changeEnds _ _ _))
    ?_
  rw [BicatSquare.comp_changeSides_left, BicatSquare.comp_changeSides]
  refine (BicatSquare.isNatural_equivalenceSquare
    (associatorNat (𝟙 (obj a)) (𝟙 (obj b)) (q.eval obj (ElbowLayer.eval obj e c)))
    (BicatSquare.tensor (evSquare e) (BicatSquare.id (q.eval obj (ElbowLayer.eval obj e c))))
    (leftUnitorNat (q.eval obj (ElbowLayer.eval obj e c)))).changeSides ?_ ?_
  · rw [evSquare_eq, ← BicatSquare.changeSides_refl
        (BicatSquare.id (q.eval obj (ElbowLayer.eval obj e c))),
      BicatSquare.tensor_changeSides, BicatSquare.tensor_idSides_id, tensorIso_refl]
    simp [whiskerLeftIso, whiskerRightIso]
    erw [← comp_whiskerRight, ← SymmetricMonoidalBicategoryData.tensor.map₂_comp]
    simp
    erw [SymmetricMonoidalBicategoryData.tensor.map₂_id]
    simp
  · simp [evHeadNat, associatorInvNat]

/-- The exchange of a coevaluation is the interchange of the inserted pair, undone. -/
theorem exchange_coev {l l' : List O} (q : Layers (ElbowLayer a b) l l') :
    LayerReading.exchange ((coev obj e c).square l) ((coev obj e c).square l') q =
      whiskerRightIso (ρ_ _) _ ≪≫
        whiskerLeftIso _ ((q.lift b).evalLift obj _ a ≪≫
          tensorIso (Iso.refl _) (q.evalLift obj _ b)) ≪≫
        (coevHeadNat c (q.eval obj (ElbowLayer.eval obj e c))).symm ≪≫
        whiskerLeftIso _ (ρ_ _).symm := by
  refine Iso.ext (BicatSquare.IsNatural.eq_transport
    ((Word.unit : Word O).readingInverse obj l) ?_).symm
  refine BicatSquare.IsNatural.congr
    (s := BicatSquare.comp (BicatSquare.changeSides (Iso.refl _) (ρ_ _).symm
      (BicatSquare.equivalenceSquare (SymmetricMonoidalBicategoryData.leftUnitor (nest obj l)) _ _))
      (BicatSquare.changeSides (tensorIso (tensorId (obj a) (obj b)) (Iso.refl _))
        ((q.lift b).evalLift obj _ a ≪≫ tensorIso (Iso.refl _) (q.evalLift obj _ b)).symm
        (associatorNat (𝟙 (obj a)) (𝟙 (obj b)) (q.eval obj (ElbowLayer.eval obj e c)))))
    (t := BicatSquare.comp (leftUnitorNat (q.eval obj (ElbowLayer.eval obj e c)))
      (BicatSquare.changeSides (Iso.refl _) (ρ_ _).symm
        (BicatSquare.equivalenceSquare (SymmetricMonoidalBicategoryData.leftUnitor (nest obj l'))
          _ _)))
    (P := Iso.refl _) (Q := (associatorReadingIso (obj a) (obj b) (nest obj l')).symm)
    ((BicatSquare.isCompatible_changeEnds _ _ _).comp (Word.isCompatible_slide_pair a b q).symm)
    ((BicatSquare.isCompatible_refl _).comp (BicatSquare.isCompatible_changeEnds _ _ _))
    ?_
  rw [BicatSquare.comp_changeSides, BicatSquare.comp_changeSides_right]
  refine (BicatSquare.isNatural_equivalenceSquare
    (leftUnitorNat (q.eval obj (ElbowLayer.eval obj e c)))
    (BicatSquare.tensor (coevSquare c) (BicatSquare.id (q.eval obj (ElbowLayer.eval obj e c))))
    (associatorNat (𝟙 (obj a)) (𝟙 (obj b))
      (q.eval obj (ElbowLayer.eval obj e c)))).changeSides ?_ ?_
  · rw [coevSquare_eq, ← BicatSquare.changeSides_refl
        (BicatSquare.id (q.eval obj (ElbowLayer.eval obj e c))),
      BicatSquare.tensor_changeSides, BicatSquare.tensor_idSides_id, tensorIso_refl]
    simp [whiskerLeftIso, whiskerRightIso]
  · change _ = (coevHeadNat c (q.eval obj (ElbowLayer.eval obj e c))).inv ≫ _
    generalize coevHeadNat c (q.eval obj (ElbowLayer.eval obj e c)) = W
    generalize (q.lift b).evalLift obj (ElbowLayer.eval obj e c) a ≪≫
      tensorIso (Iso.refl _) (q.evalLift obj (ElbowLayer.eval obj e c) b) = E
    simp [whiskerLeftIso, whiskerRightIso]

variable {P : ∀ {L L' : List O} {p q : Layers (ElbowLayer a b) L L'},
    (p.eval obj (ElbowLayer.eval obj e c) ≅ q.eval obj (ElbowLayer.eval obj e c)) → Prop}
  (h : IsLayerCongruence (obj := obj) (hom := ElbowLayer.eval obj e c) P)
  (d : ElbowIsos obj a b e c)

include h

/-- An evaluation slides in a congruence containing the interchanges of removed pairs. -/
theorem mem_exchange_ev
    (hev : ∀ {L L' : List O} (f : Layer (ElbowLayer a b) L L'),
      P ((ElbowMove.natEv (a := a) (b := b) f).eval d))
    {l l' : List O} (q : Layers (ElbowLayer a b) l l') :
    P (p := ((ev obj e c).path l).append q)
      (q := ((q.lift b).lift a).append ((ev obj e c).path l'))
      (((ev obj e c).path l).evalAppend obj _ q ≪≫
        LayerReading.exchange ((ev obj e c).square l) ((ev obj e c).square l') q ≪≫
        (((q.lift b).lift a).evalAppend obj _ ((ev obj e c).path l')).symm) := by
  have hp : ∀ {L L' : List O} (r : Layers (ElbowLayer a b) L L'),
      P (p := ((r.lift b).lift a).append (.single (.of (.ev L'))))
        (q := Layers.cons (.of (.ev L)) r) (evHeadPathIso obj e c r) := by
    intro L L' r
    induction r with
    | nil L =>
      convert h.refl (Layers.single (G := ElbowLayer a b) (.of (.ev L))) using 1
      ext
      simp only [evHeadPathIso, evHeadNat_id, Layers.evalAppend]
      rw [show ((Layers.nil (G := ElbowLayer a b) L).lift b).evalLift obj
          (ElbowLayer.eval obj e c) a ≪≫ tensorIso (Iso.refl _)
            ((Layers.nil L).evalLift obj (ElbowLayer.eval obj e c) b) =
          (tensorIso (Iso.refl _) (tensorId (obj b) (nest obj L)) ≪≫
            tensorId (obj a) (tensorObj (obj b) (nest obj L))).symm from Iso.ext rfl]
      generalize tensorIso (Iso.refl _) (tensorId (obj b) (nest obj L)) ≪≫
        tensorId (obj a) (tensorObj (obj b) (nest obj L)) = T
      simp [Layers.eval, whiskerLeftIso, whiskerRightIso]
      bicategory
    | cons f r ih =>
      rw [evHeadPathIso_cons d]
      exact h.trans (h.prepend (.cons a (.cons b f)) ih) (h.append r (hev f))
  convert h.symm (hp q) using 1
  rw [exchange_ev]
  ext
  simp only [evHeadPathIso, Layers.evalAppend]
  generalize evHeadNat e (q.eval obj (ElbowLayer.eval obj e c)) = W
  generalize (q.lift b).evalLift obj (ElbowLayer.eval obj e c) a ≪≫
    tensorIso (Iso.refl _) (q.evalLift obj (ElbowLayer.eval obj e c) b) = E
  simp [whiskerLeftIso, whiskerRightIso]

/-- A coevaluation slides in a congruence containing the interchanges of inserted pairs. -/
theorem mem_exchange_coev
    (hcoev : ∀ {L L' : List O} (f : Layer (ElbowLayer a b) L L'),
      P ((ElbowMove.natCoev (a := a) (b := b) f).eval d))
    {l l' : List O} (q : Layers (ElbowLayer a b) l l') :
    P (p := ((coev obj e c).path l).append ((q.lift b).lift a))
      (q := q.append ((coev obj e c).path l'))
      (((coev obj e c).path l).evalAppend obj _ ((q.lift b).lift a) ≪≫
        LayerReading.exchange ((coev obj e c).square l) ((coev obj e c).square l') q ≪≫
        (q.evalAppend obj _ ((coev obj e c).path l')).symm) := by
  have hp : ∀ {L L' : List O} (r : Layers (ElbowLayer a b) L L'),
      P (p := r.append (.single (.of (.coev L'))))
        (q := Layers.cons (.of (.coev L)) ((r.lift b).lift a)) (coevHeadPathIso obj e c r) := by
    intro L L' r
    induction r with
    | nil L =>
      convert h.refl (Layers.single (G := ElbowLayer a b) (.of (.coev L))) using 1
      ext
      simp only [coevHeadPathIso, coevHeadNat_id, Layers.evalAppend]
      rw [show ((Layers.nil (G := ElbowLayer a b) L).lift b).evalLift obj
          (ElbowLayer.eval obj e c) a ≪≫ tensorIso (Iso.refl _)
            ((Layers.nil L).evalLift obj (ElbowLayer.eval obj e c) b) =
          (tensorIso (Iso.refl _) (tensorId (obj b) (nest obj L)) ≪≫
            tensorId (obj a) (tensorObj (obj b) (nest obj L))).symm from Iso.ext rfl]
      generalize tensorIso (Iso.refl _) (tensorId (obj b) (nest obj L)) ≪≫
        tensorId (obj a) (tensorObj (obj b) (nest obj L)) = T
      simp [Layers.eval, whiskerLeftIso, whiskerRightIso]
      bicategory
    | cons f r ih =>
      rw [coevHeadPathIso_cons d]
      exact h.trans (h.prepend f ih) (h.append ((r.lift b).lift a) (hcoev f))
  convert h.symm (hp q) using 1
  rw [exchange_coev]
  ext
  simp only [coevHeadPathIso, Layers.evalAppend]
  generalize coevHeadNat c (q.eval obj (ElbowLayer.eval obj e c)) = W
  generalize (q.lift b).evalLift obj (ElbowLayer.eval obj e c) a ≪≫
    tensorIso (Iso.refl _) (q.evalLift obj (ElbowLayer.eval obj e c) b) = E
  simp [whiskerLeftIso, whiskerRightIso]

end PathReading

end SymmetricMonoidalComputad

end Canon
