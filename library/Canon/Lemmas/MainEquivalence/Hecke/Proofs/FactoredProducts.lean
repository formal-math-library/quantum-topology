import Canon.Lemmas.CategoryTheory.TensorBraided
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.FactoredValues
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.GraphFactors

/-!
# Products of values with factors from the point

The values of two labels at one point have factors from the point.  Their product, as a colour, is
that of the sheaves, where the factors come together.  It is natural for maps of labels.

## Main results

* `CategoryTheory.TensorPullback.joinFactors_comp_diagonalProduct`: factors from an object on the
  diagonal.
* `MainEquivalence.LabelWord.commSq_toFactored`: maps of labels and products of their values.
* `MainEquivalence.LabelWord.join_joinedPoint`, `MainEquivalence.LabelWord.join_joinedPointWith`:
  products of two labels, as colours.
-/

universe v₁ v₂ u₁ u₂ u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  MonoidalCategory Opposite SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
  InfinityCat Functor.LaxMonoidal Functor.OplaxMonoidal
open LanglandsSpectral (sheafColours)

noncomputable section

namespace CategoryTheory

section Squares

variable {𝒜 : Type*} [Category* 𝒜] [MonoidalCategory 𝒜] [BraidedCategory 𝒜]

/-- Squares of two factors give one of their products. -/
theorem CommSq.tensorμ {A A' A'' B B' B'' C C' C'' D D' D'' : 𝒜} {a : A ⟶ C} {a' : A' ⟶ C'}
    {a'' : A'' ⟶ C''} {b : B ⟶ D} {b' : B' ⟶ D'} {b'' : B'' ⟶ D''} {x : A ⊗ A' ⟶ A''}
    {z : C ⊗ C' ⟶ C''} {y : B ⊗ B' ⟶ B''} {w : D ⊗ D' ⟶ D''} (h : CommSq (a ⊗ₘ a') x z a'')
    (h' : CommSq (b ⊗ₘ b') y w b'') :
    CommSq ((a ⊗ₘ b) ⊗ₘ (a' ⊗ₘ b')) (MonoidalCategory.tensorμ _ _ _ _ ≫ (x ⊗ₘ y))
      (MonoidalCategory.tensorμ _ _ _ _ ≫ (z ⊗ₘ w)) (a'' ⊗ₘ b'') :=
  ⟨by rw [tensorμ_natural_assoc, tensorHom_comp_tensorHom, h.w, h'.w, Category.assoc,
    tensorHom_comp_tensorHom]⟩

/-- The products of a product of two monoidal functors. -/
theorem μ_prod'_tensor {C : Type*} [Category* C] [MonoidalCategory C] (F G : C ⥤ 𝒜)
    [F.LaxMonoidal] [G.LaxMonoidal] (X Y : C) : μ (F.prod' G ⋙ tensor 𝒜) X Y =
      MonoidalCategory.tensorμ _ _ _ _ ≫ (μ F X Y ⊗ₘ μ G X Y) := by
  simp only [Functor.comp_obj, Functor.prod'_obj, tensor_obj, comp_μ, tensor_μ, tensor_map,
    Functor.prod'_μ_fst, Functor.prod'_μ_snd]

end Squares

/-- **Factors from `T`** on the diagonal. -/
theorem TensorPullback.joinFactors_comp_diagonalProduct {S : Type u₁} [Category.{v₁} S]
    {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)] [∀ A, MonoidalCategory (𝒜 A)]
    [∀ A, SymmetricCategory (𝒜 A)] (F : TensorPullback 𝒜) {Y Z T : S} {t : ∀ Y, Y ⟶ T}
    (ht : ∀ {Y Z} (g : Y ⟶ Z), g ≫ t Z = t Y) {E E' E'' : 𝒜 T} (m : E' ⊗ E ⟶ E'') {φ : Y ⟶ Z}
    {f s : Z ⟶ Y} (hf : φ ≫ f = 𝟙 Y) (hs : φ ≫ s = 𝟙 Y) (A A' : 𝒜 Y) :
    F.joinFactors ht m φ s f A A' ≫ (F.diagonalProduct hf hs A' A).hom ▷ _ =
      (F.diagonalProduct hf hs _ _).hom ≫ tensorμ _ _ _ _ ≫
        _ ◁ (μ (F.map (t Y)) E E' ≫ (F.map (t Y)).map ((β_ E E').hom ≫ m)) := by
  have hd (A A' : 𝒜 Y) : (F.diagonalProduct hf hs A' A).hom = (δ (F.map φ) _ _ ≫
    (((F.comp hs).hom.app A ≫ (F.idIso A).inv) ⊗ₘ ((F.comp hf).hom.app A' ≫
      (F.idIso A').inv))) ≫ (β_ A A').hom := (Category.assoc _ _ _).symm
  have h₁ : tensorμ A ((F.map (t Y)).obj E') A' ((F.map (t Y)).obj E) ≫ (β_ A A').hom ▷ _ =
      (β_ _ _).hom ≫ tensorμ _ _ _ _ ≫ _ ◁ (β_ _ _).hom := by
    rw [← tensorμ_braiding_assoc, tensorHom_comp_whiskerLeft, SymmetricCategory.symmetry,
      tensorHom_id]
  rw [hd, comp_whiskerRight, ← Category.assoc, F.joinFactors_comp, F.map_pullFactor_section,
    F.map_pullFactor_section, hd, Functor.map_comp, Functor.LaxBraided.braided_assoc,
    MonoidalCategory.whiskerLeft_comp _ (β_ _ _).hom]
  simp only [Category.assoc]
  rw [whisker_exchange, reassoc_of% h₁]

end CategoryTheory

/-- Products of sheaves, as colours, and maps of their values. -/
theorem SatakeTheory.SheafColours.join_eq {𝒳 : Type*} [Category* 𝒳]
    {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂}
    [∀ A, Category.{v₂} (𝒜 A)] [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)]
    {F : TensorPullback 𝒜} {Y : (NewLabels.{u + 1} 0)ᵒᵖ ⥤ S}
    {first : NewLabels.union.op ⋙ Y ⟶ (CategoryTheory.Prod.fst _ _).op ⋙ Y}
    {second : NewLabels.union.op ⋙ Y ⟶ (CategoryTheory.Prod.snd _ _).op ⋙ Y}
    (K : SheafColours P F Y first second) {r : ℕ} {Q : NewLabels.{u + 1} (r + 1)}
    {A : 𝒜 (Y.obj (op ⟨r, Fin.elim0⟩))}
    {B C D : 𝒜 (Y.obj (op ((NewLabels.forgetMarks (r + 1)).obj Q)))}
    {e : (F.map (Y.map ((NewLabels.joinMarks r).app Q).op)).obj
      ((F.map (second.app (op ((NewLabels.withFirst r).obj Q)))).obj B ⊗
        (F.map (first.app (op ((NewLabels.withFirst r).obj Q)))).obj A) ≅ C}
    {d : (F.map (Y.map ((NewLabels.joinMarks r).app Q).op)).obj
      ((F.map (second.app (op ((NewLabels.withFirst r).obj Q)))).obj B ⊗
        (F.map (first.app (op ((NewLabels.withFirst r).obj Q)))).obj A) ≅ D} {g : C ⟶ D}
    (h : d.hom = e.hom ≫ g) {T : 𝒳} {a : T ⟶ (K.colour ⟨r, Fin.elim0⟩).obj A}
    {b : T ⟶ (K.colour ((NewLabels.forgetMarks (r + 1)).obj Q)).obj B}
    (ha : P.IsStronglyCocartesian (NewLabels.keepLabels.app
      (⟨r, Fin.elim0⟩, (NewLabels.forgetMarks (r + 1)).obj Q)) a)
    (hb : P.IsStronglyCocartesian (NewLabels.keepFurther.app
      (⟨r, Fin.elim0⟩, (NewLabels.forgetMarks (r + 1)).obj Q)) b) :
    K.join d ha hb = K.join e ha hb ≫ (K.colour _).map g := by
  rw [SheafColours.join, SheafColours.join, h]
  exact (congrArg (K.fuse ha hb ≫ ·) ((congrArg (_ ≫ ·) ((K.colour _).map_comp e.hom g)).trans
    (Category.assoc _ _ _).symm)).trans (Category.assoc _ _ _).symm

namespace MainEquivalence

/-- Products of the values of a contravariant functor at images under a monoidal functor. -/
theorem values_comp_μ {𝒱 𝒬 𝒜 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱] [Category* 𝒬]
    [MonoidalCategory 𝒬] [Category* 𝒜] [MonoidalCategory 𝒜] {E : 𝒬 ⥤ 𝒱} [E.Monoidal] (W : 𝒱ᵒᵖ ⥤ 𝒜)
    [W.LaxMonoidal] {q q' : 𝒬} {U p : 𝒱} (i : E.obj q ⟶ U) (i' : E.obj q' ⟶ p) :
    let := Functor.monoidalOp E
    (W.map i.op ⊗ₘ W.map i'.op) ≫ μ (E.op ⋙ W) (op q) (op q') =
      μ W (op U) (op p) ≫ W.map (δ E q q' ≫ (i ⊗ₘ i')).op := by
  intro _
  rw [comp_μ]
  exact (μ_natural_assoc W i.op i'.op _).trans (congrArg (_ ≫ ·) (W.map_comp _ _).symm)

section Factors

variable {𝒜 ℬ : Type*} [Category* 𝒜] [MonoidalCategory 𝒜] [BraidedCategory 𝒜] [Category* ℬ]
  [MonoidalCategory ℬ] (J : Discrete ℕ ⥤ 𝒜) [J.Monoidal] (P : 𝒜 ⥤ ℬ) [P.LaxMonoidal] {m w : ℕ}

/-- Products of factors of two degrees. -/
theorem factors_comp {r r' s : Discrete ℕ} (e : ⟨m⟩ ⟶ r) (e' : ⟨w⟩ ⟶ r') (e'' : ⟨w + m⟩ ⟶ s)
    (g : r' ⊗ r ⟶ s) : (P.map (J.map e) ⊗ₘ P.map (J.map e')) ≫ μ P _ _ ≫
      P.map ((β_ _ _).hom ≫ μ J r' r ≫ J.map g) =
        (μ P _ _ ≫ P.map ((β_ _ _).hom ≫ μ J ⟨w⟩ ⟨m⟩)) ≫ P.map (J.map e'') := by
  have h : (e' ⊗ₘ e) ≫ g = e'' := Subsingleton.elim _ _
  rw [μ_natural_assoc, ← P.map_comp, BraidedCategory.braiding_naturality_assoc, μ_natural_assoc,
    ← J.map_comp, h, Category.assoc, ← P.map_comp, Category.assoc]

/-- Products of the factors of two objects with degrees. -/
theorem factors_comp_μ {𝒬 : Type*} [Category* 𝒬] [MonoidalCategory 𝒬] {d : 𝒬 ⥤ Discrete ℕ}
    [d.Monoidal] {q q' : 𝒬} (e : ⟨m⟩ ⟶ d.obj q) (e' : ⟨w⟩ ⟶ d.obj q')
    (e'' : ⟨w + m⟩ ⟶ d.obj (q ⊗ q')) :
    let := Functor.monoidalOp d
    (P.map (J.map e) ⊗ₘ P.map (J.map e')) ≫ μ (d.op ⋙ reverseFactors J ⋙ P) (op q) (op q') =
      (μ P _ _ ≫ P.map ((β_ _ _).hom ≫ μ J ⟨w⟩ ⟨m⟩)) ≫ P.map (J.map e'') := by
  intro _
  let g : d.obj q' ⊗ d.obj q ⟶ d.obj (q ⊗ q') := Discrete.eqToHom (add_comm _ _) ≫
    (Discrete.opposite ℕ).functor.map (μ d.op (op q) (op q'))
  have h₁ : μ (d.op ⋙ reverseFactors J ⋙ P) (op q) (op q') = (μ P _ _ ≫
    P.map (μ (reverseFactors J) (op (d.obj q)) (op (d.obj q')))) ≫
      P.map ((reverseFactors J).map (μ d.op (op q) (op q'))) := rfl
  have h₂ : μ (reverseFactors J) (op (d.obj q)) (op (d.obj q')) ≫
    (reverseFactors J).map (μ d.op (op q) (op q')) =
      (β_ _ _).hom ≫ μ J (d.obj q') (d.obj q) ≫ J.map g :=
    (congrArg (· ≫ _) (μ_reverseFactors J _ _)).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (J.map_comp _ _).symm))))
  exact (congrArg (_ ≫ ·) (h₁.trans ((Category.assoc _ _ _).trans (congrArg (μ P _ _ ≫ ·)
    ((P.map_comp _ _).symm.trans (congrArg P.map h₂)))))).trans (factors_comp J P e e' e'' g)

end Factors

namespace LabelWord

open NewLabels (joinMarks withFirst keepLabels keepFurther allMarked)
open LanglandsTheory.RanTuples (Labels)
open LanglandsSpectral (colourPullback)
open SatakeTheory.Tori (entryValue)

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {B : Prestack k}
  {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱] (V : 𝒱ᵒᵖ ⥤ sheafColours B) [V.Monoidal]

/-- **Maps of labels** give maps of the products of their values with factors. -/
theorem commSq_toFactored {𝒬 : Type*} [Category* 𝒬] [MonoidalCategory 𝒬] {E : 𝒬 ⥤ 𝒱}
    {d : 𝒬 ⥤ Discrete ℕ} {J : Discrete ℕ ⥤ sheafColours (point k)} [E.Monoidal] [d.Monoidal]
    [J.Monoidal] {m w : ℕ} {U p : 𝒱} {q q' : 𝒬} (i : E.obj q ⟶ U) (i' : E.obj q' ⟶ p)
    (e : ⟨m⟩ ⟶ d.obj q) (e' : ⟨w⟩ ⟶ d.obj q') (e'' : ⟨w + m⟩ ⟶ d.obj (q ⊗ q')) :
    CommSq (toFactored X V d J i e ⊗ₘ toFactored X V d J i' e')
      (factoredProduct (X := X) V (E := J.obj ⟨m⟩) (E' := J.obj ⟨w⟩) (E'' := J.obj ⟨w + m⟩)
        (μ J ⟨w⟩ ⟨m⟩) U p) (μ (factoredValues X E d V J) (op q) (op q'))
      (toFactored X V d J (δ E q q' ≫ (i ⊗ₘ i')) e'') := by
  let := Functor.monoidalOp E
  let := Functor.monoidalOp d
  let v := colourPullback (entryValue X B (⟨0⟩ : Labels.{u} 0))
  let c := colourPullback (toPoint (spreadPrestack X B (Labels.{u} 0)))
  have h : μ (factoredValues X E d V J) (op q) (op q') = tensorμ _ _ _ _ ≫
    (μ (E.op ⋙ V ⋙ v) (op q) (op q') ⊗ₘ μ (d.op ⋙ reverseFactors J ⋙ c) (op q) (op q')) :=
    μ_prod'_tensor _ _ _ _
  rw [h]
  exact CommSq.tensorμ ⟨values_comp_μ (V ⋙ v) i i'⟩ ⟨factors_comp_μ J c e e' e''⟩

variable [SSet.Quasicategory (DGAlgebra k)]

/-- Products of sheaves with factors from the point, on the diagonal. -/
theorem joinWithFactors_comp_diagonalProduct (hm : IsCoCartesianFamily (moduleFamilyProj k))
    {Y Z : Prestack k} {E E' E'' : sheafColours (point k)} (m : E' ⊗ E ⟶ E'') {φ : Y ⟶ Z}
    {f s : Z ⟶ Y} (hf : φ ≫ f = 𝟙 Y) (hs : φ ≫ s = 𝟙 Y) (A A' : sheafColours Y)
    {C : sheafColours Y} (i : A' ⊗ A ⟶ C) :
    joinWithFactors m φ s f A A' ≫ (((colourPullbacks hm).diagonalProduct hf hs A' A).hom ≫ i) ▷ _ =
      ((colourPullbacks hm).diagonalProduct hf hs (withFactor E A') (withFactor E' A)).hom ≫
        tensorμ _ _ _ _ ≫ (i ⊗ₘ μ (colourPullback (toPoint Y)) E E' ≫
          (colourPullback (toPoint Y)).map ((β_ E E').hom ≫ m)) := by
  have e {A B A₁ B₁ E F G : sheafColours Y} {j : A ⟶ B ⊗ G} {d : B ⟶ B₁} {i : B₁ ⟶ E} {d' : A ⟶ A₁}
      {t : A₁ ⟶ B₁ ⊗ F} {n : F ⟶ G} (h : j ≫ d ▷ G = d' ≫ t ≫ B₁ ◁ n) :
      j ≫ (d ≫ i) ▷ G = d' ≫ t ≫ (i ⊗ₘ n) := by
    rw [comp_whiskerRight, reassoc_of% h, ← MonoidalCategory.tensorHom_def']
  exact (congrArg (· ≫ _) (joinWithFactors_eq hm m φ s f A A')).trans (e
    ((colourPullbacks hm).joinFactors_comp_diagonalProduct (fun g => comp_toPoint g) m hf hs A A'))

variable {hm : IsCoCartesianFamily (moduleFamilyProj k)} {𝒳 : Type*} [Category* 𝒳]
  {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} (K : SheafColours P (colourPullbacks hm)
    (labelledSpreads X B) (firstLabels X B) (secondLabels X B)) (U p : 𝒱)
  {E E' E'' : sheafColours (point k)} (m : E' ⊗ E ≅ E'')

theorem joinedPointWith_hom : (joinedPointWith (hm := hm) (X := X) V U p m).hom =
    joinWithFactors m.hom ((labelledSpreads X B).map ((joinMarks 0).app (allMarked 0)).op)
      ((secondLabels X B).app (op ((withFirst 0).obj (allMarked 0))))
      ((firstLabels X B).app (op ((withFirst 0).obj (allMarked 0)))) (pointValue V p)
        (pointValue V U) ≫ (((colourPullbacks hm).diagonalProduct (joinMarks_firstLabels X B 0)
          (joinMarks_secondLabels X B 0) (pointValue V U) (pointValue V p)).hom ≫
            (pointProduct V U p).hom) ▷ _ :=
  rfl

theorem joinWithFactors_comp_pointProduct :
    joinWithFactors m.hom ((labelledSpreads X B).map ((joinMarks 0).app (allMarked 0)).op)
        ((secondLabels X B).app (op ((withFirst 0).obj (allMarked 0))))
        ((firstLabels X B).app (op ((withFirst 0).obj (allMarked 0)))) (pointValue (X := X) V p)
          (pointValue V U) ≫ (((colourPullbacks hm).diagonalProduct (joinMarks_firstLabels X B 0)
            (joinMarks_secondLabels X B 0) (pointValue V U) (pointValue V p)).hom ≫
              (pointProduct V U p).hom) ▷ _ =
      ((colourPullbacks hm).diagonalProduct (joinMarks_firstLabels X B 0)
        (joinMarks_secondLabels X B 0) (withFactor E (pointValue V U))
          (withFactor E' (pointValue V p))).hom ≫ factoredProduct V m.hom U p :=
  joinWithFactors_comp_diagonalProduct hm m.hom (joinMarks_firstLabels X B 0)
    (joinMarks_secondLabels X B 0) (pointValue (X := X) V p) (pointValue V U)
      (pointProduct V U p).hom

variable {T : 𝒳}

/-- **The product of two labels**, as a colour, is the product of their values at one point. -/
theorem join_joinedPoint {a : T ⟶ (K.colour ⟨0, Fin.elim0⟩).obj (pointValue V U)}
    {b : T ⟶ (K.colour ⟨0, Fin.elim0⟩).obj (pointValue V p)}
    (ha : P.IsStronglyCocartesian (keepLabels.app ((withFirst 0).obj (allMarked 0))) a)
    (hb : P.IsStronglyCocartesian (keepFurther.app ((withFirst 0).obj (allMarked 0))) b) :
    K.join (joinedPoint V U p) ha hb =
      K.inTurn (n := 0) ha hb ≫ (K.colour ⟨0, Fin.elim0⟩).map (pointProduct V U p).hom :=
  K.join_eq rfl ha hb

/-- The same with factors from the point. -/
theorem join_joinedPointWith
    {a : T ⟶ (K.colour ⟨0, Fin.elim0⟩).obj (withFactor E (pointValue V U))}
    {b : T ⟶ (K.colour ⟨0, Fin.elim0⟩).obj (withFactor E' (pointValue V p))}
    (ha : P.IsStronglyCocartesian (keepLabels.app ((withFirst 0).obj (allMarked 0))) a)
    (hb : P.IsStronglyCocartesian (keepFurther.app ((withFirst 0).obj (allMarked 0))) b) :
    K.join (joinedPointWith V U p m) ha hb =
      K.inTurn (n := 0) ha hb ≫ (K.colour ⟨0, Fin.elim0⟩).map (factoredProduct V m.hom U p) :=
  K.join_eq ((joinedPointWith_hom V U p m).trans (joinWithFactors_comp_pointProduct V U p m)) ha hb

end LabelWord

end MainEquivalence

end
