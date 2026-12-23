import Canon.Lemmas.MainEquivalence.Hecke.Proofs.FurtherValues

/-!
# The colour of a word with a further label

The colour of a word with a further label in front is the product of the colour of that label and
that of the word, at different labels.  Where all labels are equal, it is the product of the colours
of two labels at one point.

## Main results

* `SatakeTheory.SheafColours.joinAlong`: the product of two colours at different labels.
* `MainEquivalence.LabelWord.exists_toCons`: the colour of a word with a further label.
* `MainEquivalence.LabelWord.exists_toConsWith`: the same with factors from the point.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory Opposite SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.MainEquivalence InfinityCat Functor.LaxMonoidal Functor.OplaxMonoidal

open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.Tori (entryValue spreadDiagonal_entryValue)
open NewLabels (forgetMarks joinMarks withFirst keepLabels keepFurther allMarked union)

namespace SatakeTheory.SheafColours

variable {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {S : Type*} [Category* S]
  {𝒜 : S → Type*} [∀ A, Category* (𝒜 A)] [∀ A, MonoidalCategory (𝒜 A)]
  [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜} {Y : (NewLabels.{u + 1} 0)ᵒᵖ ⥤ S}
  {first : NewLabels.union.op ⋙ Y ⟶ (CategoryTheory.Prod.fst _ _).op ⋙ Y}
  {second : NewLabels.union.op ⋙ Y ⟶ (CategoryTheory.Prod.snd _ _).op ⋙ Y}
  (K : SheafColours P F Y first second)

/-- Squares of labels give squares of colours. -/
theorem arrow_comp_arrow_comm (hF : F.IsStrict) {Q R Q' R' : NewLabels.{u + 1} 0} {s : Q ⟶ R}
    {t : R ⟶ R'} {r : Q ⟶ Q'} {s' : Q' ⟶ R'} (w : s ≫ t = r ≫ s')
    {φ : Y.obj (op R) ⟶ Y.obj (op Q)} {τ : Y.obj (op R') ⟶ Y.obj (op R)}
    {ρ : Y.obj (op Q') ⟶ Y.obj (op Q)} {φ' : Y.obj (op R') ⟶ Y.obj (op Q')}
    (hφ : Y.map s.op = φ) (hτ : Y.map t.op = τ) (hρ : Y.map r.op = ρ) (hφ' : Y.map s'.op = φ')
    {A : 𝒜 (Y.obj (op Q))} {C : 𝒜 (Y.obj (op R))} {A' : 𝒜 (Y.obj (op Q'))}
    {C' : 𝒜 (Y.obj (op R'))} {e : (F.map φ).obj A ⟶ C} {g : (F.map τ).obj C ⟶ C'}
    {x : (F.map ρ).obj A ⟶ A'} {e' : (F.map φ').obj A' ⟶ C'} {p}
    (h : (F.map τ).map e ≫ g = eqToHom p ≫ (F.map φ').map x ≫ e') :
    K.arrow s hφ e ≫ K.arrow t hτ g = K.arrow r hρ x ≫ K.arrow s' hφ' e' := by
  have hw : φ' ≫ ρ = τ ≫ φ := by
    subst hφ hτ hρ hφ'
    exact (Y.map_comp _ _).symm.trans ((congrArg (fun i => Y.map (Quiver.Hom.op i)) w.symm).trans
      (Y.map_comp _ _))
  have hψ : Y.map (s ≫ t).op = τ ≫ φ := by
    subst hφ hτ
    exact Y.map_comp _ _
  have e₃ := K.arrow_comp hφ hτ hψ rfl e g
  have e₄ := K.arrow_comp hρ hφ' (w ▸ hψ) hw x e'
  rw [h, K.arrow_congr w hψ (w ▸ hψ), ← (hF.exists_square hw A).choose_spec, Category.assoc,
    Iso.inv_hom_id_app_assoc] at e₃
  exact e₃.trans e₄.symm

section

variable {Q : NewLabels.{u + 1} 1} {R : NewLabels.{u + 1} 0}
  (s : union.obj ((withFirst 0).obj Q) ⟶ R) {A : 𝒜 (Y.obj (op ⟨0, Fin.elim0⟩))}
  {B : 𝒜 (Y.obj (op ((forgetMarks 1).obj Q)))} {C : 𝒜 (Y.obj (op R))}
  (e : (F.map (Y.map s.op)).obj ((F.map (second.app (op ((withFirst 0).obj Q)))).obj B ⊗
    (F.map (first.app (op ((withFirst 0).obj Q)))).obj A) ≅ C) {T : 𝒳}
  {a : T ⟶ (K.colour ⟨0, Fin.elim0⟩).obj A} {b : T ⟶ (K.colour ((forgetMarks 1).obj Q)).obj B}
  (ha : P.IsStronglyCocartesian (keepLabels.app ((withFirst 0).obj Q)) a)
  (hb : P.IsStronglyCocartesian (keepFurther.app ((withFirst 0).obj Q)) b)

/-- **The product of two colours**, where their labels go to others. -/
def joinAlong : T ⟶ (K.colour R).obj C :=
  K.fuse ha hb ≫ K.arrow s rfl e.hom

theorem isStronglyCocartesian_joinAlong :
    P.IsStronglyCocartesian (NewLabels.convolve.app ((withFirst 0).obj Q) ≫ NewLabels.colour.map s)
      (K.joinAlong s e ha hb) := by
  have h₁ := K.isStronglyCocartesian_fuse ha hb
  have h₂ := K.isStronglyCocartesian_arrow (s := s) rfl e.isIso_hom
  exact @Functor.IsStronglyCocartesian.comp _ _ _ _ P _ _ _ _ _ _ _ _ _ _ h₁ h₂

/-- **The product of two colours**, where all labels come together. -/
theorem joinAlong_comp_arrow (hF : F.IsStrict) {Q' : NewLabels.{u + 1} 1} (t : Q ⟶ Q')
    {s' : R ⟶ (forgetMarks 1).obj Q'}
    (hs : s ≫ s' = union.map ((withFirst 0).map t) ≫ (joinMarks 0).app Q')
    {φ : Y.obj (op ((forgetMarks 1).obj Q')) ⟶ Y.obj (op R)} (hφ : Y.map s'.op = φ)
    {B' C' : 𝒜 (Y.obj (op ((forgetMarks 1).obj Q')))} {T' : 𝒳}
    {a' : T' ⟶ (K.colour ⟨0, Fin.elim0⟩).obj A}
    {b' : T' ⟶ (K.colour ((forgetMarks 1).obj Q')).obj B'}
    (ha' : P.IsStronglyCocartesian (keepLabels.app ((withFirst 0).obj Q')) a')
    (hb' : P.IsStronglyCocartesian (keepFurther.app ((withFirst 0).obj Q')) b')
    (e' : (F.map (Y.map ((joinMarks 0).app Q').op)).obj
      ((F.map (second.app (op ((withFirst 0).obj Q')))).obj B' ⊗
        (F.map (first.app (op ((withFirst 0).obj Q')))).obj A) ≅ C')
    {f : (F.map (Y.map ((forgetMarks 1).map t).op)).obj B ⟶ B'} (hf : IsIso f)
    {g : (F.map φ).obj C ⟶ C'}
    (w : Y.map (union.map ((withFirst 0).map t)).op ≫ first.app (op ((withFirst 0).obj Q)) =
      first.app (op ((withFirst 0).obj Q')))
    (h : ∀ {p p' p''}, (F.map φ).map e.hom ≫ g =
      (eqToHom p ≫ (F.map (Y.map ((joinMarks 0).app Q').op)).map
        (δ (F.map (Y.map (union.map ((withFirst 0).map t)).op))
          ((F.map (second.app (op ((withFirst 0).obj Q)))).obj B)
          ((F.map (first.app (op ((withFirst 0).obj Q)))).obj A) ≫
            (eqToHom p' ≫ (F.map (second.app (op ((withFirst 0).obj Q')))).map f ⊗ₘ
              eqToHom p''))) ≫ e'.hom) {l : T ⟶ T'}
    (h₁ : l ≫ a' = a) (h₂ : l ≫ b' = b ≫ K.arrow ((forgetMarks 1).map t) rfl f) :
    K.joinAlong s e ha hb ≫ K.arrow s' hφ g = l ≫ K.join e' ha' hb' := by
  have w₁ : Y.map (union.map ((withFirst 0).map t)).op ≫ second.app (op ((withFirst 0).obj Q)) =
      second.app (op ((withFirst 0).obj Q')) ≫ Y.map ((forgetMarks 1).map t).op :=
    second.naturality ((withFirst 0).map t).op
  have w₂ : Y.map ((joinMarks 0).app Q').op ≫ Y.map (union.map ((withFirst 0).map t)).op =
      φ ≫ Y.map s.op := by
    subst hφ
    exact (Y.map_comp _ _).symm.trans ((congrArg (fun i => Y.map (Quiver.Hom.op i)) hs.symm).trans
      (Y.map_comp _ _))
  have e₁ {V W W' Z : S} {i : V ⟶ W} {j : W ⟶ Z} {i' : V ⟶ W'} {j' : W' ⟶ Z}
      (w : i' ≫ j' = i ≫ j) (c : 𝒜 Z) : (F.map i).obj ((F.map j).obj c) =
        (F.map i').obj ((F.map j').obj c) := (hF rfl c).choose.trans (hF w c).choose.symm
  have h₃ := K.arrow_comp_arrow_comm hF hs rfl hφ rfl rfl
    ((h (p := e₁ w₂ _) (p' := (e₁ w₁ B).symm) (p'' := (hF w A).choose)).trans
      (Category.assoc _ _ _))
  have h₄ := K.fuse_comp_arrow hF ((forgetMarks 1).map t) hf ha hb ha' hb' h₁ h₂ w (e₁ w₁ B).symm
    (hF w A).choose
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₃).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h₄).trans (Category.assoc _ _ _))))

end

end SatakeTheory.SheafColours

namespace MainEquivalence.LabelWord

/-- A further label comes before those of a word. -/
def furtherLabels (n : ℕ) : union.obj ((withFirst 0).obj (⟨n, fun _ => 0⟩ : NewLabels.{u + 1} 1)) ⟶
    (forgetMarks 1).obj (⟨n + 1, fun _ => 0⟩ : NewLabels.{u + 1} 1) where
  label := Sum.elim (fun _ => 0) Fin.succ ∘ (unionLabels 0 n).symm
  surjective := .comp (g := Sum.elim (fun _ : Fin 1 => (0 : Fin (n + 2))) Fin.succ)
    (Fin.cases ⟨.inl 0, rfl⟩ fun j => ⟨.inr j, rfl⟩) (Equiv.surjective _)
  comm i := i.elim0

variable {k : Type u} [Field k]

section

variable (X : Over (Spec (CommRingCat.of k))) (B : Prestack k)

/-- The diagonal of the further label. -/
abbrev apartSpread (n : ℕ) := (labelledSpreads X B).map (furtherLabels.{u} n).op

theorem furtherLabels_secondLabels {n : ℕ} (j : Fin (n + 1)) :
    (apartSpread X B n ≫ otherSpread X B (⟨n, fun _ => 0⟩ : NewLabels.{u + 1} 1)) ≫
      entryValue X B (⟨j⟩ : Labels.{u} n) = entryValue X B (⟨j.succ⟩ : Labels.{u} (n + 1)) := by
  have h : Sum.elim (fun _ : Fin 1 => (0 : Fin (n + 2))) Fin.succ ((unionLabels 0 n).symm
      (unionLabels 0 n (.inr j))) = j.succ := by
    rw [Equiv.symm_apply_apply]
    rfl
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (spreadDiagonal_entryValue X B _ _)).trans
    ((spreadDiagonal_entryValue X B _ _).trans (congrArg (entryValue X B) ?_)))
  exact congrArg ULift.up h

theorem furtherLabels_firstLabels (n : ℕ) :
    (apartSpread X B n ≫ furtherSpread X B (⟨n, fun _ => 0⟩ : NewLabels.{u + 1} 1)) ≫
      entryValue X B (⟨0⟩ : Labels.{u} 0) = entryValue X B (⟨0⟩ : Labels.{u} (n + 1)) := by
  have h : Sum.elim (fun _ : Fin 1 => (0 : Fin (n + 2))) Fin.succ ((unionLabels 0 n).symm
      (unionLabels 0 n (.inl 0))) = 0 := by
    rw [Equiv.symm_apply_apply]
    rfl
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (spreadDiagonal_entryValue X B _ _)).trans
    ((spreadDiagonal_entryValue X B _ _).trans (congrArg (entryValue X B) ?_)))
  exact congrArg ULift.up h

end

variable [CharZero k] {X : Over (Spec (CommRingCat.of k))} {x : point k ⟶ schemeDeRham X}
  {𝒱 : Type*} {B : Prestack k}

/-- All labels come together, in two steps. -/
theorem furtherLabels_comp_allMarks (U : 𝒱) (a : LabelWord x 𝒱)
    (D : sheafColours (pointTuples X (a.length + 1))) :
    furtherLabels.{u} a.length ≫ (forgetMarks 1).map (cons U a D).allMarks =
      union.map ((withFirst 0).map a.allMarks) ≫ (joinMarks 0).app (allMarked 0) :=
  NewLabels.Hom.ext (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)

/-- All points are equal, in two steps. -/
theorem spreadOf_apartSpread (U : 𝒱) (a : LabelWord x 𝒱)
    (D : sheafColours (pointTuples X (a.length + 1))) :
    spreadOf X B (cons U a D).allMarks ≫ apartSpread X B a.length =
      joinSpread X B (allMarked 0) ≫ spreadBeside X B a.allMarks := by
  have h := congrArg (fun f => (labelledSpreads X B).map f.op) (furtherLabels_comp_allMarks U a D)
  exact ((labelledSpreads X B).map_comp _ _).symm.trans
    (h.trans ((labelledSpreads X B).map_comp _ _))

variable [Category* 𝒱] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {𝒳 : Type*} [Category* 𝒳]
  {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} (V : 𝒱ᵒᵖ ⥤ sheafColours B)
  (K : SheafColours P (colourPullbacks hm) (labelledSpreads X B) (firstLabels X B)
    (secondLabels X B))

private theorem pointColoursWith_obj (E : sheafColours (point k)) (U : 𝒱ᵒᵖ) :
    (pointColoursWith V K E).obj U =
      (K.colour ⟨0, Fin.elim0⟩).obj (withFactor E (pointValue V U.unop)) :=
  rfl

variable [MonoidalCategory 𝒱] [BraidedCategory 𝒱] [V.Braided]

private theorem coloursWith_obj (E : sheafColours (point k)) (a : LabelWord x 𝒱) :
    (coloursWith V K E).obj (op (a : Paths (LabelWord x 𝒱))) =
      (K.colour ((forgetMarks 0).obj (a.labelSet 0))).obj (withFactor E (a.colour V)) :=
  rfl

/-- **The colour of a word with a further label** beside that of the label. -/
def apartColour (U : 𝒱) (a : LabelWord x 𝒱) (D : sheafColours (pointTuples X (a.length + 1))) :
    ((colourPullbacks hm).map ((labelledSpreads X B).map (furtherLabels a.length).op)).obj
      (((colourPullbacks hm).map
          ((secondLabels X B).app (op ((withFirst 0).obj (a.labelSet 1))))).obj (a.colour V) ⊗
        ((colourPullbacks hm).map
          ((firstLabels X B).app (op ((withFirst 0).obj (a.labelSet 1))))).obj (pointValue V U)) ≅
      (cons U a D).colour V :=
  @asIso _ _ _ _ (besideValues V U a D (furtherLabels_secondLabels X B)
    (furtherLabels_firstLabels X B a.length)) (isIso_besideValues V U a D _ _)

set_option maxHeartbeats 1000000 in -- pullbacks of sheaves are compared
/-- The product of a further label and a word, at different labels, where all labels are equal. -/
theorem joinAlong_comp_toTotal (U : 𝒱) (a : LabelWord x 𝒱)
    (D : sheafColours (pointTuples X (a.length + 1))) {T T' : 𝒳}
    {a₀ : T ⟶ (K.colour ⟨0, Fin.elim0⟩).obj (pointValue V U)}
    {b₀ : T ⟶ (K.colour ((forgetMarks 0).obj (a.labelSet 0))).obj (a.colour V)}
    (ha₀ : P.IsStronglyCocartesian (keepLabels.app ((withFirst 0).obj (a.labelSet 1))) a₀)
    (hb₀ : P.IsStronglyCocartesian (keepFurther.app ((withFirst 0).obj (a.labelSet 1))) b₀)
    {a₁ : T' ⟶ (K.colour ⟨0, Fin.elim0⟩).obj (pointValue V U)}
    {b₁ : T' ⟶ (K.colour ⟨0, Fin.elim0⟩).obj (pointValue V a.total.unop)}
    (ha₁ : P.IsStronglyCocartesian (keepLabels.app ((withFirst 0).obj (allMarked 0))) a₁)
    (hb₁ : P.IsStronglyCocartesian (keepFurther.app ((withFirst 0).obj (allMarked 0))) b₁)
    {l : T ⟶ T'} (h₁ : l ≫ a₁ = a₀) (h₂ : l ≫ b₁ = b₀ ≫ a.toTotal V K) :
    K.joinAlong (furtherLabels a.length) (apartColour V U a D) ha₀ hb₀ ≫ (cons U a D).toTotal V K =
      l ≫ K.join (joinedPoint V U a.total.unop) ha₁ hb₁ := by
  refine K.joinAlong_comp_arrow _ _ ha₀ hb₀ (isStrict_colourPullbacks hm) a.allMarks
    (furtherLabels_comp_allMarks U a D) rfl ha₁ hb₁ (joinedPoint V U a.total.unop)
      (a.isIso_pullTotal V a.spreadOf_allMarks) (spreadBeside_furtherSpread a.allMarks)
        (fun {p p' p''} => ?_) h₁ h₂
  have h := a.map_besideValues_comp_diagonal (hm := hm) (φ := joinSpread X B (allMarked 0))
    (φ' := apartSpread X B a.length) (s := otherSpread X B (allMarked 0))
    (s' := otherSpread X B (a.labelSet 1)) (f := furtherSpread X B (allMarked 0))
    (f' := furtherSpread X B (a.labelSet 1)) (r := spreadOf X B (cons U a D).allMarks)
    (t := spreadBeside X B a.allMarks) (r₁ := spreadOf X B a.allMarks) V
    (spreadOf_apartSpread U a D) (spreadBeside_otherSpread _) (spreadBeside_furtherSpread _)
    (joinMarks_firstLabels X B 0) (joinMarks_secondLabels X B 0) U D
    (furtherLabels_secondLabels X B) (furtherLabels_firstLabels X B a.length)
    (cons U a D).spreadOf_allMarks a.spreadOf_allMarks
  have e {Y Z : Prestack k} (f : Y ⟶ Z) : (colourPullbacks hm).map f = colourPullback f := rfl
  unfold apartColour joinedPoint pointProduct
  dsimp +instances only [Functor.comp_obj, Functor.op_obj, CategoryTheory.Prod.fst_obj,
    CategoryTheory.Prod.snd_obj, CategoryTheory.Prod.sectR, CategoryTheory.uniformProd,
    NewLabels.withFirst, Nat.reduceAdd, besideFurther, asIso_hom, Iso.trans_hom, e,
    NewLabels.forgetMarks, NewLabels.allMarked, pointValue, colour, joinSpread, otherSpread,
    furtherSpread, spreadOf, spreadBeside, sheafColours, RankOne.ColoursQCoh, Labels,
    labelledSpreads, apartSpread] at h ⊢
  exact h

/-- The colour of a word with a further label, with factors from the point. -/
def apartColourWith (U : 𝒱) (a : LabelWord x 𝒱) (D : sheafColours (pointTuples X (a.length + 1)))
    {E E' E'' : sheafColours (point k)} (m : E' ⊗ E ≅ E'') :
    ((colourPullbacks hm).map ((labelledSpreads X B).map (furtherLabels a.length).op)).obj
      (((colourPullbacks hm).map
          ((secondLabels X B).app (op ((withFirst 0).obj (a.labelSet 1))))).obj
            (withFactor E' (a.colour V)) ⊗
        ((colourPullbacks hm).map
          ((firstLabels X B).app (op ((withFirst 0).obj (a.labelSet 1))))).obj
            (withFactor E (pointValue V U))) ≅ withFactor E'' ((cons U a D).colour V) :=
  @asIso _ _ _ _ (joinWithFactors m.hom ((labelledSpreads X B).map (furtherLabels a.length).op)
      ((secondLabels X B).app (op ((withFirst 0).obj (a.labelSet 1))))
      ((firstLabels X B).app (op ((withFirst 0).obj (a.labelSet 1)))) (a.colour V)
        (pointValue V U)) (isIso_joinWithFactors m.hom _ _ _ _ _) ≪≫
    whiskerRightIso (apartColour V U a D) _

set_option maxHeartbeats 1000000 in -- pullbacks of sheaves are compared
/-- The same with factors from the point. -/
theorem joinAlong_comp_toTotalWith (U : 𝒱) (a : LabelWord x 𝒱)
    (D : sheafColours (pointTuples X (a.length + 1))) {E E' E'' : sheafColours (point k)}
    (m : E' ⊗ E ≅ E'') {T T' : 𝒳}
    {a₀ : T ⟶ (K.colour ⟨0, Fin.elim0⟩).obj (withFactor E (pointValue V U))}
    {b₀ : T ⟶ (K.colour ((forgetMarks 0).obj (a.labelSet 0))).obj (withFactor E' (a.colour V))}
    (ha₀ : P.IsStronglyCocartesian (keepLabels.app ((withFirst 0).obj (a.labelSet 1))) a₀)
    (hb₀ : P.IsStronglyCocartesian (keepFurther.app ((withFirst 0).obj (a.labelSet 1))) b₀)
    {a₁ : T' ⟶ (K.colour ⟨0, Fin.elim0⟩).obj (withFactor E (pointValue V U))}
    {b₁ : T' ⟶ (K.colour ⟨0, Fin.elim0⟩).obj (withFactor E' (pointValue V a.total.unop))}
    (ha₁ : P.IsStronglyCocartesian (keepLabels.app ((withFirst 0).obj (allMarked 0))) a₁)
    (hb₁ : P.IsStronglyCocartesian (keepFurther.app ((withFirst 0).obj (allMarked 0))) b₁)
    {l : T ⟶ T'} (h₁ : l ≫ a₁ = a₀) (h₂ : l ≫ b₁ = b₀ ≫ a.toTotalWith V K E') :
    K.joinAlong (furtherLabels a.length) (apartColourWith V U a D m) ha₀ hb₀ ≫
        (cons U a D).toTotalWith V K E'' =
      l ≫ K.join (joinedPointWith V U a.total.unop m) ha₁ hb₁ := by
  refine K.joinAlong_comp_arrow _ _ ha₀ hb₀ (isStrict_colourPullbacks hm) a.allMarks
    (furtherLabels_comp_allMarks U a D) rfl ha₁ hb₁ (joinedPointWith V U a.total.unop m)
        (@isIso_mapWithFactor _ _ _ _ E' _ _ _ _ _ (a.isIso_pullTotal V a.spreadOf_allMarks))
          (spreadBeside_furtherSpread a.allMarks) (fun {p p' p''} => ?_) h₁ h₂
  have h := a.map_besideValuesWith_comp_diagonal (hm := hm) (φ := joinSpread X B (allMarked 0))
    (φ' := apartSpread X B a.length) (s := otherSpread X B (allMarked 0))
    (s' := otherSpread X B (a.labelSet 1)) (f := furtherSpread X B (allMarked 0))
    (f' := furtherSpread X B (a.labelSet 1)) (r := spreadOf X B (cons U a D).allMarks)
    (t := spreadBeside X B a.allMarks) (r₁ := spreadOf X B a.allMarks) V
    (spreadOf_apartSpread U a D) (spreadBeside_otherSpread _) (spreadBeside_furtherSpread _)
    (joinMarks_firstLabels X B 0) (joinMarks_secondLabels X B 0) U D m.hom
    (furtherLabels_secondLabels X B) (furtherLabels_firstLabels X B a.length)
    (cons U a D).spreadOf_allMarks a.spreadOf_allMarks
  have e {Y Z : Prestack k} (f : Y ⟶ Z) : (colourPullbacks hm).map f = colourPullback f := rfl
  unfold apartColourWith apartColour joinedPointWith joinedPoint pointProduct
  dsimp +instances only [Functor.comp_obj, Functor.op_obj, CategoryTheory.Prod.fst_obj,
    CategoryTheory.Prod.snd_obj, CategoryTheory.Prod.sectR, CategoryTheory.uniformProd,
    NewLabels.withFirst, Nat.reduceAdd, besideFurther, asIso_hom, Iso.trans_hom, e,
    NewLabels.forgetMarks, NewLabels.allMarked, pointValue, colour, joinSpread, otherSpread,
    furtherSpread, spreadOf, spreadBeside, sheafColours, RankOne.ColoursQCoh, Labels,
    labelledSpreads, apartSpread, whiskerRightIso_hom] at h ⊢
  exact h

set_option maxHeartbeats 400000 in -- pullbacks of sheaves are compared
/-- **The colour of a word with a further label** is the product of the colours of both. -/
theorem exists_toCons (U : 𝒱) (a : LabelWord x 𝒱)
    (D : sheafColours (pointTuples X (a.length + 1))) {T : 𝒳}
    {a₀ : T ⟶ (pointColours V K).obj (op U)}
    {b₀ : T ⟶ (colours K V).obj (op (a : Paths (LabelWord x 𝒱)))}
    (ha₀ : P.IsStronglyCocartesian (keepLabels.app ((withFirst 0).obj (a.labelSet 1))) a₀)
    (hb₀ : P.IsStronglyCocartesian (keepFurther.app ((withFirst 0).obj (a.labelSet 1))) b₀) :
    ∃ m : T ⟶ (colours K V).obj (op (cons U a D : Paths (LabelWord x 𝒱))),
      P.IsStronglyCocartesian (NewLabels.convolve.app ((withFirst 0).obj (a.labelSet 1)) ≫
        NewLabels.colour.map (furtherLabels a.length)) m ∧
      ∀ {T'} {a₁ : T' ⟶ (pointColours V K).obj (op U)} {b₁ : T' ⟶ (pointColours V K).obj a.total}
        (ha₁ : P.IsStronglyCocartesian (keepLabels.app ((withFirst 0).obj (allMarked 0))) a₁)
        (hb₁ : P.IsStronglyCocartesian (keepFurther.app ((withFirst 0).obj (allMarked 0))) b₁)
        {l : T ⟶ T'} (_ : l ≫ a₁ = a₀) (_ : l ≫ b₁ = b₀ ≫ a.toTotal V K),
        m ≫ (cons U a D).toTotal V K = l ≫ K.join (joinedPoint V U a.total.unop) ha₁ hb₁ := by
  exact ⟨K.joinAlong (furtherLabels a.length) (apartColour V U a D) ha₀ hb₀,
    K.isStronglyCocartesian_joinAlong _ _ ha₀ hb₀,
    fun ha₁ hb₁ _ h₁ h₂ => joinAlong_comp_toTotal V K U a D ha₀ hb₀ ha₁ hb₁ h₁ h₂⟩

set_option maxHeartbeats 400000 in -- pullbacks of sheaves are compared
/-- The same with factors from the point. -/
theorem exists_toConsWith (U : 𝒱) (a : LabelWord x 𝒱)
    (D : sheafColours (pointTuples X (a.length + 1))) {E E' E'' : sheafColours (point k)}
    (m : E' ⊗ E ≅ E'') {T : 𝒳} {a₀ : T ⟶ (pointColoursWith V K E).obj (op U)}
    {b₀ : T ⟶ (coloursWith V K E').obj (op (a : Paths (LabelWord x 𝒱)))}
    (ha₀ : P.IsStronglyCocartesian (keepLabels.app ((withFirst 0).obj (a.labelSet 1))) a₀)
    (hb₀ : P.IsStronglyCocartesian (keepFurther.app ((withFirst 0).obj (a.labelSet 1))) b₀) :
    ∃ j : T ⟶ (coloursWith V K E'').obj (op (cons U a D : Paths (LabelWord x 𝒱))),
      P.IsStronglyCocartesian (NewLabels.convolve.app ((withFirst 0).obj (a.labelSet 1)) ≫
        NewLabels.colour.map (furtherLabels a.length)) j ∧
      ∀ {T'} {a₁ : T' ⟶ (pointColoursWith V K E).obj (op U)}
        {b₁ : T' ⟶ (pointColoursWith V K E').obj a.total}
        (ha₁ : P.IsStronglyCocartesian (keepLabels.app ((withFirst 0).obj (allMarked 0))) a₁)
        (hb₁ : P.IsStronglyCocartesian (keepFurther.app ((withFirst 0).obj (allMarked 0))) b₁)
        {l : T ⟶ T'} (_ : l ≫ a₁ = a₀) (_ : l ≫ b₁ = b₀ ≫ a.toTotalWith V K E'),
        j ≫ (cons U a D).toTotalWith V K E'' =
          l ≫ K.join (joinedPointWith V U a.total.unop m) ha₁ hb₁ := by
  dsimp only [pointColoursWith_obj, coloursWith_obj] at a₀ b₀ ha₀ hb₀ ⊢
  exact ⟨K.joinAlong (furtherLabels a.length) (apartColourWith V U a D m) ha₀ hb₀,
    K.isStronglyCocartesian_joinAlong _ _ ha₀ hb₀,
    fun ha₁ hb₁ _ h₁ h₂ => joinAlong_comp_toTotalWith V K U a D m ha₀ hb₀ ha₁ hb₁ h₁ h₂⟩

end MainEquivalence.LabelWord

end
