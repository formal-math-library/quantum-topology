/-
The vertices of all 2-cells of the tube with two edges, from those of two discs.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.WindingVertices

/-!
# States of the tube with two edges

A vertex for each of the two 2-cells of the tube, and the vertices of a labelling of the old
decomposition away from the two discs, are the vertices of a state of the tube with two edges.
Turning and erasing act on the two vertices of the tube only.

## Main definitions

* `windFamily`: the vertices.
* `tubeFamily`: the vertices on the tube, read from other first sides.

## Main results

* `discWordTurn_windFamily`, `discWordTurn_tubeFamily`: other first sides.
* `discEraseVertex_windFamily_first`, `discEraseVertex_windFamily_second`: the two erasures.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous StringNet TensorCat
open TuraevViro.Excision (discEraseVertex discWordTurn)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  (base : {b : F → D // ∀ f, M.face (b f) = f}) {f g : F} (h : f ≠ g)
  (o : StringNet.Orientation M) (X : (E ⊕ PUnit.{t + 1}) ⊕ PUnit.{t + 1} → C)

/-- The word of a 2-cell away from the tube with two edges is the old word. -/
theorem discWord_windMap_of_ne {Y Yc : F → Option (Center C)}
    (hYc : ∀ a, Yc a = windColours f g Y a)
    (bs : {b : F → (D ⊕ Bool) ⊕ Bool // ∀ a, (windMap M base h).face (b a) = a})
    (hbs : ∀ a, a ≠ f → a ≠ g → bs.1 a = Sum.inl (Sum.inl (base.1 a)))
    (a : F) (hf : a ≠ f) (hg : a ≠ g) :
    discWord (Y a) (boundaryWord M o base.1 (fun e => X (Sum.inl (Sum.inl e))) a) =
      discWord (Yc a) (boundaryWord (windMap M base h) (windOrientation base h o) bs.1 X a) := by
  classical
  refine congrArg₂ discWord ((hYc a).trans (if_neg (not_or.2 ⟨hf, hg⟩))).symm ?_
  refine (boundaryWord_eq_windWord base h o X a).trans ?_
  show listObj _ _ = listObj _ (walk (windMap M base h) (bs.1 a))
  rw [hbs a hf hg, walk_windMap_of_ne M base h hf hg]

omit [RightRigidCategory C] in
/-- The word of a 2-cell of the tube with two edges. -/
theorem discWord_windMap_of_mem {Y Yc : F → Option (Center C)}
    (hYc : ∀ a, Yc a = windColours f g Y a) (a : F) (ha : a = f ∨ a = g) (W : C) :
    discWord (Yc a) W = W := by
  classical
  rw [hYc a, windColours, if_pos ha]
  rfl

/-- The vertices `χf`, `χg` at the tube with two edges and `ψ` at the other 2-cells. -/
def windFamily {Y Yc : F → Option (Center C)} (hYc : ∀ a, Yc a = windColours f g Y a)
    (bs : {b : F → (D ⊕ Bool) ⊕ Bool // ∀ a, (windMap M base h).face (b a) = a})
    (hbs : ∀ a, a ≠ f → a ≠ g → bs.1 a = Sum.inl (Sum.inl (base.1 a)))
    (ψ : ∀ a : F, 𝟙_ C ⟶ discWord (Y a)
      (boundaryWord M o base.1 (fun e => X (Sum.inl (Sum.inl e))) a))
    (χf : 𝟙_ C ⟶ boundaryWord (windMap M base h) (windOrientation base h o) bs.1 X f)
    (χg : 𝟙_ C ⟶ boundaryWord (windMap M base h) (windOrientation base h o) bs.1 X g) (a : F) :
    𝟙_ C ⟶ discWord (Yc a) (boundaryWord (windMap M base h) (windOrientation base h o) bs.1 X a) :=
  open Classical in
  if hf : a = f then χf ≫ eqToHom (by rw [discWord_windMap_of_mem hYc a (Or.inl hf), hf])
  else if hg : a = g then χg ≫ eqToHom (by rw [discWord_windMap_of_mem hYc a (Or.inr hg), hg])
  else ψ a ≫ eqToHom (discWord_windMap_of_ne base h o X hYc bs hbs a hf hg)

variable {Y Yc : F → Option (Center C)} (hYc : ∀ a, Yc a = windColours f g Y a)
  (bs : {b : F → (D ⊕ Bool) ⊕ Bool // ∀ a, (windMap M base h).face (b a) = a})
  (hbs : ∀ a, a ≠ f → a ≠ g → bs.1 a = Sum.inl (Sum.inl (base.1 a)))
  (ψ : ∀ a : F, 𝟙_ C ⟶ discWord (Y a)
    (boundaryWord M o base.1 (fun e => X (Sum.inl (Sum.inl e))) a))
  (χf : 𝟙_ C ⟶ boundaryWord (windMap M base h) (windOrientation base h o) bs.1 X f)
  (χg : 𝟙_ C ⟶ boundaryWord (windMap M base h) (windOrientation base h o) bs.1 X g)

/-- The vertex of the first 2-cell. -/
theorem windFamily_left :
    windFamily base h o X hYc bs hbs ψ χf χg f =
      χf ≫ eqToHom (discWord_windMap_of_mem hYc f (Or.inl rfl) _).symm := by
  classical
  exact dif_pos rfl

/-- The vertex of the second 2-cell. -/
theorem windFamily_right :
    windFamily base h o X hYc bs hbs ψ χf χg g =
      χg ≫ eqToHom (discWord_windMap_of_mem hYc g (Or.inr rfl) _).symm := by
  classical
  exact (dif_neg h.symm).trans (dif_pos rfl)

/-- The vertices of the other 2-cells. -/
theorem windFamily_of_ne (a : F) (hf : a ≠ f) (hg : a ≠ g) :
    windFamily base h o X hYc bs hbs ψ χf χg a =
      ψ a ≫ eqToHom (discWord_windMap_of_ne base h o X hYc bs hbs a hf hg) := by
  classical
  exact (dif_neg hf).trans (dif_neg hg)

/-- The word of a 2-cell away from the tube is the old word. -/
theorem discWord_tubeMap_eq (T : E ⊕ PUnit.{t + 1} → C)
    (tb : {b : {a : F // a ≠ g} → D ⊕ Bool // ∀ a, (tubeMap M base h).face (b a) = a})
    (htb : ∀ a : {a : F // a ≠ g}, a.1 ≠ f → tb.1 a = Sum.inl (base.1 a.1))
    (a : {a : F // a ≠ g}) (ha : a.1 ≠ f) :
    discWord (Y a.1) (boundaryWord M o base.1 (fun e => T (Sum.inl e)) a.1) =
      discWord (tubeColours f g Y a)
        (boundaryWord (tubeMap M base h) (tubeOrientation base o h) tb.1 T a) :=
  (discWord_tubeMap_of_ne o h Y T a ha).trans
    (congrArg (fun d => discWord (tubeColours f g Y a)
      (listObj (leg (tubeMap M base h) (tubeOrientation base o h) T) (walk (tubeMap M base h) d)))
      (htb a ha).symm)

/-- The vertex `χ` at the tube and the vertices `ψ` at the other 2-cells. -/
def tubeFamily (T : E ⊕ PUnit.{t + 1} → C)
    (tb : {b : {a : F // a ≠ g} → D ⊕ Bool // ∀ a, (tubeMap M base h).face (b a) = a})
    (htb : ∀ a : {a : F // a ≠ g}, a.1 ≠ f → tb.1 a = Sum.inl (base.1 a.1))
    (ψ : ∀ a : F, 𝟙_ C ⟶ discWord (Y a) (boundaryWord M o base.1 (fun e => T (Sum.inl e)) a))
    (χ : 𝟙_ C ⟶ boundaryWord (tubeMap M base h) (tubeOrientation base o h) tb.1 T ⟨f, h⟩)
    (a : {a : F // a ≠ g}) :
    𝟙_ C ⟶ discWord (tubeColours f g Y a)
      (boundaryWord (tubeMap M base h) (tubeOrientation base o h) tb.1 T a) :=
  open Classical in
  if ha : a.1 = f then χ ≫ eqToHom (by
    obtain rfl : a = ⟨f, h⟩ := Subtype.ext ha
    exact (discWord_tubeColours h Y _).symm)
  else ψ a.1 ≫ eqToHom (discWord_tubeMap_eq base h o T tb htb a ha)

variable (T : E ⊕ PUnit.{t + 1} → C)
  (tb : {b : {a : F // a ≠ g} → D ⊕ Bool // ∀ a, (tubeMap M base h).face (b a) = a})
  (htb : ∀ a : {a : F // a ≠ g}, a.1 ≠ f → tb.1 a = Sum.inl (base.1 a.1))
  (φ : ∀ a : F, 𝟙_ C ⟶ discWord (Y a) (boundaryWord M o base.1 (fun e => T (Sum.inl e)) a))
  (χ : 𝟙_ C ⟶ boundaryWord (tubeMap M base h) (tubeOrientation base o h) tb.1 T ⟨f, h⟩)

/-- The vertex of the tube. -/
theorem tubeFamily_tube :
    tubeFamily base h o T tb htb φ χ ⟨f, h⟩ = χ ≫ eqToHom (discWord_tubeColours h Y _).symm := by
  classical
  exact dif_pos rfl

/-- The vertices away from the tube. -/
theorem tubeFamily_of_ne (a : {a : F // a ≠ g}) (ha : a.1 ≠ f) :
    tubeFamily base h o T tb htb φ χ a =
      φ a.1 ≫ eqToHom (discWord_tubeMap_eq base h o T tb htb a ha) := by
  classical
  exact dif_neg ha

open Classical in
/-- The vertices on the tube with the vertex of the tube replaced. -/
theorem tubeFamily_eq_update (χ₀ : 𝟙_ C ⟶
      boundaryWord (tubeMap M base h) (tubeOrientation base o h) tb.1 T ⟨f, h⟩) :
    tubeFamily base h o T tb htb φ χ =
      Function.update (tubeFamily base h o T tb htb φ χ₀) ⟨f, h⟩
        (χ ≫ eqToHom (discWord_tubeColours h Y _).symm) := by
  funext a
  by_cases ha : a = ⟨f, h⟩
  · subst ha
    rw [Function.update_self, tubeFamily_tube]
  · have ha' : a.1 ≠ f := fun e => ha (Subtype.ext e)
    rw [Function.update_of_ne ha, tubeFamily_of_ne _ _ _ _ _ _ _ _ a ha',
      tubeFamily_of_ne _ _ _ _ _ _ _ _ a ha']

section Turn

variable [PivotalCategoryB C]

/-- Turning an ordinary 2-cell through a transport. -/
theorem discWordTurn_eqToHom {D₁ V₁ E₁ F₁ : Type t} [Finite D₁]
    {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} (A : D₁ → C) {d d' : D₁} (hd : M₁.face d = M₁.face d')
    {y : Option (Center C)} (hy : y ≠ none → d = d') (hn : y = none)
    (χ₁ : 𝟙_ C ⟶ listObj A (walk M₁ d)) (e : listObj A (walk M₁ d) = discWord y _)
    (e' : listObj A (walk M₁ d') = discWord y _) :
    discWordTurn A hd y hy (χ₁ ≫ eqToHom e) = turnWalk M₁ A hd χ₁ ≫ eqToHom e' := by
  subst hn
  exact (congrArg (turnWalk M₁ A hd) (Category.comp_id χ₁)).trans (Category.comp_id _).symm

/-- A 2-cell with the same first side keeps its vertex through transports. -/
theorem discWordTurn_eqToHom_of_eq {D₁ V₁ E₁ F₁ : Type t} [Finite D₁]
    {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} (A : D₁ → C) {d d' : D₁} (hd : M₁.face d = M₁.face d')
    (hdd : d = d') {y : Option (Center C)} (hy : y ≠ none → d = d') {W : C} (χ₁ : 𝟙_ C ⟶ W)
    (e : W = discWord y (listObj A (walk M₁ d))) (e' : W = discWord y (listObj A (walk M₁ d'))) :
    discWordTurn A hd y hy (χ₁ ≫ eqToHom e) = χ₁ ≫ eqToHom e' := by
  subst hdd
  exact TuraevViro.Excision.discWordTurn_of_eq A y hy _

/-- The vertices read from other first sides. -/
theorem discWordTurn_windFamily
    (bs' : {b : F → (D ⊕ Bool) ⊕ Bool // ∀ a, (windMap M base h).face (b a) = a})
    (hbs' : ∀ a, a ≠ f → a ≠ g → bs'.1 a = Sum.inl (Sum.inl (base.1 a)))
    (hy : ∀ a, Yc a ≠ none → bs.1 a = bs'.1 a)
    {χf' : 𝟙_ C ⟶ boundaryWord (windMap M base h) (windOrientation base h o) bs'.1 X f}
    {χg' : 𝟙_ C ⟶ boundaryWord (windMap M base h) (windOrientation base h o) bs'.1 X g}
    (hf' : turnWalk (windMap M base h) (leg (windMap M base h) (windOrientation base h o) X)
      ((bs.2 f).trans (bs'.2 f).symm) χf = χf')
    (hg' : turnWalk (windMap M base h) (leg (windMap M base h) (windOrientation base h o) X)
      ((bs.2 g).trans (bs'.2 g).symm) χg = χg') (a : F) :
    discWordTurn (leg (windMap M base h) (windOrientation base h o) X)
        ((bs.2 a).trans (bs'.2 a).symm) (Yc a) (hy a)
        (windFamily base h o X hYc bs hbs ψ χf χg a) =
      windFamily base h o X hYc bs' hbs' ψ χf' χg' a := by
  classical
  by_cases hf : a = f
  · subst hf
    rw [windFamily_left, windFamily_left, ← hf']
    exact discWordTurn_eqToHom _ _ _ ((hYc _).trans (if_pos (Or.inl rfl))) _ _ _
  · by_cases hg : a = g
    · subst hg
      rw [windFamily_right base h, windFamily_right base h, ← hg']
      exact discWordTurn_eqToHom _ _ _ ((hYc _).trans (if_pos (Or.inr rfl))) _ _ _
    · rw [windFamily_of_ne _ _ _ _ _ _ _ _ _ _ a hf hg,
        windFamily_of_ne _ _ _ _ _ _ _ _ _ _ a hf hg]
      exact discWordTurn_eqToHom_of_eq _ _ ((hbs a hf hg).trans (hbs' a hf hg).symm) _ _ _ _

/-- The vertices on the tube read from other first sides. -/
theorem discWordTurn_tubeFamily
    (tb' : {b : {a : F // a ≠ g} → D ⊕ Bool // ∀ a, (tubeMap M base h).face (b a) = a})
    (htb' : ∀ a : {a : F // a ≠ g}, a.1 ≠ f → tb'.1 a = Sum.inl (base.1 a.1))
    (hy : ∀ a, tubeColours f g Y a ≠ none → tb.1 a = tb'.1 a)
    {χ' : 𝟙_ C ⟶ boundaryWord (tubeMap M base h) (tubeOrientation base o h) tb'.1 T ⟨f, h⟩}
    (hχ : turnWalk (tubeMap M base h) (leg (tubeMap M base h) (tubeOrientation base o h) T)
      ((tb.2 ⟨f, h⟩).trans (tb'.2 ⟨f, h⟩).symm) χ = χ') (a : {a : F // a ≠ g}) :
    discWordTurn (leg (tubeMap M base h) (tubeOrientation base o h) T)
        ((tb.2 a).trans (tb'.2 a).symm) (tubeColours f g Y a) (hy a)
        (tubeFamily base h o T tb htb φ χ a) =
      tubeFamily base h o T tb' htb' φ χ' a := by
  classical
  by_cases ha : a.1 = f
  · obtain rfl : a = ⟨f, h⟩ := Subtype.ext ha
    rw [tubeFamily_tube, tubeFamily_tube, ← hχ]
    exact discWordTurn_eqToHom _ _ _ (if_pos rfl) _ _ _
  · rw [tubeFamily_of_ne _ _ _ _ _ _ _ _ a ha, tubeFamily_of_ne _ _ _ _ _ _ _ _ a ha]
    exact discWordTurn_eqToHom_of_eq _ _ ((htb a ha).trans (htb' a ha).symm) _ _ _ _

end Turn

section Erase

variable [PivotalCategoryB C] [Preadditive C] (hv : M.vert (base.1 f) ≠ M.vert (base.1 g))

omit [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] in
/-- The old vertices reindexed along an equality of 2-cells. -/
theorem eqToHom_reindex {W : F → C} (ψ₁ : ∀ a, 𝟙_ C ⟶ W a) {a a' : F} (e : a = a') {Z : C}
    (e₁ : W a = Z) (e₂ : W a' = Z) : ψ₁ a ≫ eqToHom e₁ = ψ₁ a' ≫ eqToHom e₂ := by
  subst e
  rfl

/-- **The vertices with the first edge erased.** -/
theorem discEraseVertex_windFamily_first
    (hYc₂ : ∀ a, tubeColours f g Y ((windMap_isEdgeErasure_inclusion M base h hv).faceMap a) =
      windColours f g Y a)
    (hbs₂ : ∀ a, a ≠ f → a ≠ g → (windBase₂ M base h).1 a = Sum.inl (Sum.inl (base.1 a)))
    (htb₀ : ∀ a : {a : F // a ≠ g}, a.1 ≠ f → (tubeBase M base h).1 a = Sum.inl (base.1 a.1))
    (gK : X (Sum.inl (Sum.inr PUnit.unit)) ⟶ windWord base h o X f ⊗ X (Sum.inr PUnit.unit))
    (b' : X (Sum.inr PUnit.unit) ⟶ X (Sum.inl (Sum.inr PUnit.unit)) ⊗ windWord base h o X g)
    (eF : listObj (leg (windMap M base h) (windOrientation base h o) X)
        (walk (windMap M base h) (Sum.inl (Sum.inr true))) =
      boundaryWord (windMap M base h) (windOrientation base h o) (windBase₂ M base h).1 X f)
    (eG : listObj (leg (windMap M base h) (windOrientation base h o) X)
        (walk (windMap M base h) (Sum.inl (Sum.inr false))) =
      boundaryWord (windMap M base h) (windOrientation base h o) (windBase₂ M base h).1 X g)
    (e₀ : windWord base h o X f ⊗ (X (Sum.inr PUnit.unit) ⊗
        (windWord base h o X g ⊗ ((X (Sum.inr PUnit.unit))ᘁ : C))) =
      listObj (leg (tubeMap M base h) (tubeOrientation base o h)
          (fun e => X (Sum.map Sum.inl id e))) ((walk M (base.1 f)).map Sum.inl) ⊗
        (X (Sum.inr PUnit.unit) ⊗ (listObj (leg (tubeMap M base h) (tubeOrientation base o h)
            (fun e => X (Sum.map Sum.inl id e))) ((walk M (base.1 g)).map Sum.inl) ⊗
          ((X (Sum.inr PUnit.unit))ᘁ : C))))
    (a : {a : F // a ≠ g})
    (e : discWord (tubeColours f g Y a)
        (boundaryWord (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h).1
          (fun e => X (Sum.map Sum.inl id e)) a) =
      discWord (tubeColours f g Y a) (listObj (fun x => signed ((tubeOrientation base o h).1 x)
          (X ((windMap_isEdgeErasure_inclusion M base h hv).edgeMap
            ((tubeMap M base h).edge x))))
        (walk (tubeMap M base h) ((tubeBase M base h).1 a)))) :
    discEraseVertex (eraseCompatible_windMap_inclusion base h o hv)
        (tubeColours_faceMap_inclusion_face base h hv Y) (fun b e => signed b (X e))
        (legPairing (windOrientation base h o) X (Sum.inl (Sum.inr true)))
        (windFamily base h o X hYc₂ (windBase₂ M base h) hbs₂ ψ
          (windVertexLeft base h o X gK ≫ eqToHom eF) (windVertexRight base h o X b' ≫ eqToHom eG))
        a =
      tubeFamily base h o (fun e => X (Sum.map Sum.inl id e)) (tubeBase M base h) htb₀ ψ
          ((η_ (X (Sum.inr PUnit.unit)) ((X (Sum.inr PUnit.unit))ᘁ : C) ≫
              (b' ≫ gK ▷ windWord base h o X g ≫ (α_ _ _ _).hom) ▷
                ((X (Sum.inr PUnit.unit))ᘁ : C) ≫
              (α_ _ _ _).hom ≫ windWord base h o X f ◁ (α_ _ _ _).hom) ≫
            eqToHom e₀ ≫ (tubeListIso (leg (tubeMap M base h) (tubeOrientation base o h)
              (fun e => X (Sum.map Sum.inl id e))) (walk_tubeMap M base h)).hom) a ≫
        eqToHom e := by
  classical
  by_cases ha : a.1 = f
  · obtain rfl : a = ⟨f, h⟩ := Subtype.ext ha
    refine (discEraseVertex_windVertex_first base h o X hv Y _ gK b'
      (eF.trans (discWord_windMap_of_mem hYc₂ f (Or.inl rfl) _).symm)
      ((windFamily_left base h o X hYc₂ _ hbs₂ ψ _ _).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _))))
      (eG.trans (discWord_windMap_of_mem hYc₂ g (Or.inr rfl) _).symm)
      ((windFamily_right base h o X hYc₂ _ hbs₂ ψ _ _).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _))))
      e₀ ((discWord_tubeColours h Y _).symm.trans e)).trans ?_
    refine Eq.trans ?_ (congrArg (· ≫ eqToHom e)
      (tubeFamily_tube base h o _ (tubeBase M base h) htb₀ ψ _)).symm
    refine Eq.trans ?_ ((congrArg (· ≫ eqToHom e) (Category.assoc _ _ _)).trans
      (Category.assoc _ _ _)).symm
    refine congrArg (_ ≫ ·) ?_
    refine Eq.trans ?_ ((congrArg (· ≫ eqToHom e) (Category.assoc _ _ _)).trans
      (Category.assoc _ _ _)).symm
    refine congrArg (_ ≫ ·) ?_
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _))).symm
  · have hne : windInclusion ((tubeBase M base h).1 a) ≠
        ((windMap M base h).rot⁻¹ * (windMap M base h).flip) (Sum.inl (Sum.inr true)) := by
      rw [windMap_step, windStep_inl_inr_true]
      intro e'
      exact ha ((base.2 a.1).symm.trans ((congrArg M.face
        (Sum.inl_injective (Sum.inl_injective e'))).trans (base.2 f)))
    have hface : (windMap M base h).face (windInclusion ((tubeBase M base h).1 a)) = a.1 :=
      base.2 a.1
    refine (dif_neg hne).trans ?_
    refine (eqToHom_reindex _ hface _ ((discWord_windMap_of_ne base h o X hYc₂
      (windBase₂ M base h) hbs₂ a.1 ha a.2).symm.trans
        ((discWord_tubeMap_eq base h o _ (tubeBase M base h) htb₀ a ha).trans e))).trans ?_
    rw [windFamily_of_ne _ _ _ _ _ _ _ _ _ _ a.1 ha a.2]
    refine Eq.trans ?_ (congrArg (· ≫ eqToHom e)
      (tubeFamily_of_ne base h o _ (tubeBase M base h) htb₀ ψ _ a ha)).symm
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _))).trans ?_
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _))).symm

/-- **The vertices with the second edge erased.** -/
theorem discEraseVertex_windFamily_second
    (hYc₁ : ∀ a, tubeColours f g Y ((windMap_isEdgeErasure M base h hv).faceMap a) =
      windColours f g Y a)
    (hbs₁ : ∀ a, a ≠ f → a ≠ g → (windBase₁ M base h).1 a = Sum.inl (Sum.inl (base.1 a)))
    (htb₁ : ∀ a : {a : F // a ≠ g}, a.1 ≠ f → (tubeBase' M base h).1 a = Sum.inl (base.1 a.1))
    (s : X (Sum.inl (Sum.inr PUnit.unit)) ⟶
      windWord base h o X f ⊗ (X (Sum.inl (Sum.inr PUnit.unit)) ⊗ windWord base h o X g))
    (b : X (Sum.inl (Sum.inr PUnit.unit)) ⊗ windWord base h o X g ⟶ X (Sum.inr PUnit.unit))
    (b' : X (Sum.inr PUnit.unit) ⟶ X (Sum.inl (Sum.inr PUnit.unit)) ⊗ windWord base h o X g)
    (eF : listObj (leg (windMap M base h) (windOrientation base h o) X)
        (walk (windMap M base h) (Sum.inr false)) =
      boundaryWord (windMap M base h) (windOrientation base h o) (windBase₁ M base h).1 X f)
    (eG : listObj (leg (windMap M base h) (windOrientation base h o) X)
        (walk (windMap M base h) (Sum.inr true)) =
      boundaryWord (windMap M base h) (windOrientation base h o) (windBase₁ M base h).1 X g)
    (e₀ : windWord base h o X f ⊗
        (X (Sum.inl (Sum.inr PUnit.unit)) ⊗ windWord base h o X g) =
      listObj (leg (tubeMap M base h) (tubeOrientation base o h) (fun e => X (Sum.inl e)))
          ((walk M (base.1 f)).map Sum.inl) ⊗
        (X (Sum.inl (Sum.inr PUnit.unit)) ⊗ listObj (leg (tubeMap M base h)
          (tubeOrientation base o h) (fun e => X (Sum.inl e))) ((walk M (base.1 g)).map Sum.inl)))
    (e₂ : listObj (leg (tubeMap M base h) (tubeOrientation base o h) (fun e => X (Sum.inl e)))
        (walk (tubeMap M base h) (Sum.inr true)) =
      boundaryWord (tubeMap M base h) (tubeOrientation base o h) (tubeBase' M base h).1
        (fun e => X (Sum.inl e)) ⟨f, h⟩)
    (a : {a : F // a ≠ g})
    (e : discWord (tubeColours f g Y a)
        (boundaryWord (tubeMap M base h) (tubeOrientation base o h) (tubeBase' M base h).1
          (fun e => X (Sum.inl e)) a) =
      discWord (tubeColours f g Y a) (listObj (fun x => signed ((tubeOrientation base o h).1 x)
          (X ((windMap_isEdgeErasure M base h hv).edgeMap ((tubeMap M base h).edge x))))
        (walk (tubeMap M base h) ((tubeBase' M base h).1 a)))) :
    discEraseVertex (eraseCompatible_windMap base h o hv)
        (tubeColours_faceMap_face base h hv Y) (fun b e => signed b (X e))
        (legPairing (windOrientation base h o) X (Sum.inr false))
        (windFamily base h o X hYc₁ (windBase₁ M base h) hbs₁ ψ
          (windVertexLeftTurned base h o X (s ≫ windWord base h o X f ◁ b) ≫ eqToHom eF)
          (windVertexRightTurned base h o X b' ≫ eqToHom eG)) a =
      tubeFamily base h o (fun e => X (Sum.inl e)) (tubeBase' M base h) htb₁ ψ
          (tubeVertexTurned base h o (fun e => X (Sum.inl e))
              ((s ≫ windWord base h o X f ◁ (b ≫ b')) ≫ eqToHom e₀) ≫ eqToHom e₂) a ≫
        eqToHom e := by
  classical
  by_cases ha : a.1 = f
  · obtain rfl : a = ⟨f, h⟩ := Subtype.ext ha
    refine (discEraseVertex_windVertex_second base h o X hv Y _ s b b'
      (eF.trans (discWord_windMap_of_mem hYc₁ f (Or.inl rfl) _).symm)
      ((windFamily_left base h o X hYc₁ _ hbs₁ ψ _ _).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _))))
      (eG.trans (discWord_windMap_of_mem hYc₁ g (Or.inr rfl) _).symm)
      ((windFamily_right base h o X hYc₁ _ hbs₁ ψ _ _).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _))))
      e₀ (e₂.trans ((discWord_tubeColours h Y _).symm.trans e))).trans ?_
    rw [tubeFamily_tube]
    simp only [Category.assoc, eqToHom_trans]
  · have hne : (Sum.inl ((tubeBase' M base h).1 a) : (D ⊕ Bool) ⊕ Bool) ≠
        ((windMap M base h).rot⁻¹ * (windMap M base h).flip) (Sum.inr false) := by
      rw [windMap_step, windStep_inr_false, htb₁ a ha]
      simp
    have hface : (windMap M base h).face (Sum.inl ((tubeBase' M base h).1 a)) = a.1 := by
      rw [htb₁ a ha]
      exact base.2 a.1
    refine (dif_neg hne).trans ?_
    refine (eqToHom_reindex _ hface _ ((discWord_windMap_of_ne base h o X hYc₁
      (windBase₁ M base h) hbs₁ a.1 ha a.2).symm.trans
        ((discWord_tubeMap_eq base h o _ (tubeBase' M base h) htb₁ a ha).trans e))).trans ?_
    rw [windFamily_of_ne _ _ _ _ _ _ _ _ _ _ a.1 ha a.2, tubeFamily_of_ne _ _ _ _ _ _ _ _ a ha]
    simp only [Category.assoc, eqToHom_trans]

end Erase

end ShortProofs.TuraevViroExtended
