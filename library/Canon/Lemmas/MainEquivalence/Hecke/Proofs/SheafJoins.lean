import Canon.Lemmas.MainEquivalence.Commutators.PairsInTurn
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.SameLabels
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.GraphColours
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ReadProducts

/-!
# Products of sheaves as joins of colours

The product of a sheaf with one at its marked labels is defined by an exterior product and its
restriction to a diagonal.  It is the join of the colours of the two sheaves in their order.

## Main results

* `SatakeTheory.MainEquivalence.fuseHom_comp_restrictHom`: restrictions of exterior products.
* `SatakeTheory.MainEquivalence.exists_graphColour_eq`: a sheaf at all labels, with one at the marked
  ones.
* `SatakeTheory.MainEquivalence.exists_inTurn_eq`: sheaves with the same labels.
-/

universe v₁ v₂ u₁ u₂ u

open CategoryTheory Opposite MonoidalCategory AlgebraicGeometry DerivedGeometry LanglandsStatement
  SatakeTheory.CoarseFunctor InfinityCat InfinityCat.Operators LanglandsSpectral.RankOne
  DerivedGeometry.Prestack
open CategoryTheory.Functor (BaseChange)
open CategoryTheory.Functor.LaxMonoidal (μ)
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.CoarseFunctor.SheafReading (sheafRelabel)
open LanglandsStatement.HeckeActionOperad (leftLabel rightLabel)

noncomputable section

namespace CategoryTheory.TensorPullback

variable {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜}
  (hF : F.IsStrict) {Y Y₀ Z : S} {p : Y ⟶ Z} {s f : Z ⟶ Y} (hs : p ≫ s = 𝟙 Y) (hf : p ≫ f = 𝟙 Y)
  (g : Z ⟶ Y₀)

include hF

/-- For strict pullbacks, restrictions of exterior products to a graph are identifications. -/
theorem IsStrict.comp_graphProduct {A : 𝒜 Y₀} {B b a : 𝒜 Y} (hB : (F.map (𝟙 Y)).obj B = B)
    {e e' d d'} : (eqToHom e ⊗ₘ eqToHom e' : b ⊗ a ⟶ _) ≫ μ (F.map p) ((F.map s).obj B)
      ((F.map g).obj A) ≫ (F.graphProduct hs g A B).hom = eqToHom d ⊗ₘ eqToHom d' := by
  obtain ⟨i, hi⟩ := hF.exists_comp_idIso hs hB
  obtain ⟨j, hj⟩ := hF (rfl : p ≫ g = _) A
  rw [graphProduct, Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv,
    Functor.Monoidal.μ_δ_assoc, tensorIso_hom, hi, Iso.app_hom, hj, tensorHom_comp_tensorHom]
  exact congrArg₂ (· ⊗ₘ ·) (eqToHom_trans _ _) (eqToHom_trans _ _)

/-- For strict pullbacks, restrictions of exterior products to the diagonal are identifications,
up to the order. -/
theorem IsStrict.comp_diagonalProduct {A B b a : 𝒜 Y} (hA : (F.map (𝟙 Y)).obj A = A)
    (hB : (F.map (𝟙 Y)).obj B = B) {e e' d d'} :
    (eqToHom e ⊗ₘ eqToHom e' : b ⊗ a ⟶ _) ≫ μ (F.map p) ((F.map s).obj B) ((F.map f).obj A) ≫
      (F.diagonalProduct hf hs A B).hom = (eqToHom d ⊗ₘ eqToHom d') ≫ (β_ B A).hom := by
  obtain ⟨i, j, h⟩ := hF.exists_diagonalProduct hf hs hA hB
  rw [h, Functor.Monoidal.μ_δ_assoc, tensorHom_comp_tensorHom_assoc]
  exact congrArg (· ≫ _) (congrArg₂ (· ⊗ₘ ·) (eqToHom_trans _ _) (eqToHom_trans _ _))

end CategoryTheory.TensorPullback

namespace SatakeTheory.MainEquivalence

open NewLabels FactorisationOperad

private theorem comp_map_comp_map {C D : Type*} [Category* C] [Category* D] (G : C ⥤ D) {x y : D}
    {a b c d : C} (t : x ⟶ y) (j : y ⟶ G.obj a) (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (t ≫ j ≫ G.map (f ≫ g)) ≫ G.map h = t ≫ j ≫ G.map (f ≫ g ≫ h) := by
  simp

/-- The labels of a module, among its own and further ones. -/
theorem label_joinMarks_leftLabel {r : ℕ} (Q : NewLabels.{u} (r + 1)) (i : Fin (r + 1)) :
    Hom.label ((joinMarks r).app Q) (leftLabel r Q.card i) = Q.label i :=
  congrArg (Sum.elim Q.label id) (Equiv.symm_apply_apply (unionLabels r Q.card) (.inl i))

/-- The further labels, among those of a module and all. -/
theorem label_joinMarks_rightLabel {r : ℕ} (Q : NewLabels.{u} (r + 1)) (i : Fin (Q.card + 1)) :
    Hom.label ((joinMarks r).app Q) (rightLabel r Q.card i) = id i :=
  congrArg (Sum.elim Q.label id) (Equiv.symm_apply_apply (unionLabels r Q.card) (.inr i))

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {𝒞 : ℕ → Type*}
  [∀ n, Category* (𝒞 n)] {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}} {R : SheafReading hm X W P O}

section Readings

variable {Z : NewLabels.{u + 1} 0 × NewLabels.{u + 1} 0} {Q : NewLabels.{u + 1} 0}
  (s : NewLabels.union.obj Z ⟶ Q) {φ : Fin (Z.1.card + 1) → Fin (Q.card + 1)}
  {ψ : Fin (Z.2.card + 1) → Fin (Q.card + 1)}
  (hφ : ∀ i, Hom.label s (leftLabel Z.1.card Z.2.card i) = φ i)
  (hψ : ∀ i, Hom.label s (rightLabel Z.1.card Z.2.card i) = ψ i)
  {A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} Z.1.card))}
  {B : ColoursQCoh hm (spreadPrestack X W (Labels.{u} Z.2.card))}
  {T : 𝒳} (hT : P.obj T = (besideColour ⋙ LabelledOperator.colours).obj Z)
  {a : T ⟶ (R.colour Z.1.card).obj A} (ha : P.IsHomLift (keepLabels.app Z) a)
  {b : T ⟶ (R.colour Z.2.card).obj B} (hb : P.IsHomLift (keepFurther.app Z) b)

/-- The first one of a pair of colours. -/
abbrev firstHom : SheafReading.pairObject hT ⟶
    (relabelObjects (leftLabel Z.1.card Z.2.card)).obj ((R.point Z.1.card).obj A) :=
  ⟨CommonLabels.first Z, a, ha⟩

/-- The further one of a pair of colours. -/
abbrev furtherHom : SheafReading.pairObject hT ⟶
    (relabelObjects (rightLabel Z.1.card Z.2.card)).obj ((R.point Z.2.card).obj B) :=
  ⟨CommonLabels.second Z, b, hb⟩

/-- The reading of an exterior product. -/
theorem ofHom_fuseHom : SheafOp.ofHom R (R.fuseHom hT ha hb) =
    (SheafOp.ofPart R _ (furtherHom hT hb)).tensor (SheafOp.ofPart R _ (firstHom hT ha))
      (R.disjoint_read hT ha hb) := by
  have h := (R.existsUnique_fuse hT ha hb).choose_spec.1.2
  refine (congrArg (· ≫ eqToHom (R.read_point _)) h).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((eqToHom_trans _ _).trans
    (eqToHom_refl _ _))).trans (Category.comp_id _))

/-- The reading of a restriction. -/
theorem ofHom_comp_restrictHom {Q Q' : NewLabels.{u + 1} 0} (s : Q ⟶ Q')
    {A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} Q.card))}
    {x : BaseChange (CommonLabels.forget (Fin (Q'.card + 1))) P}
    (f : x ⟶ (relabelObjects (Hom.label s)).obj ((R.point Q.card).obj A)) :
    SheafOp.ofHom R (f ≫ R.restrictHom s A) = SheafOp.ofPart R (Hom.label s) f := by
  have h := (R.existsUnique_restrict s A).choose_spec.1.2
  refine (congrArg (· ≫ eqToHom (R.read_point _)) (((R.read _).map_comp _ _).trans
    (congrArg (_ ≫ ·) h))).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _))

/-- **The exterior product, restricted to a diagonal**, is the join of the two colours. -/
theorem fuseHom_comp_restrictHom (h : AreJointlySurjective φ ψ) (E : SheafPair R A B)
    {τ : T ⟶ E.tuple} (hτ : P.IsHomLift (actingPair Z.1.card Z.2.card) τ) (h₁ : τ ≫ E.fst = a)
    (h₂ : τ ≫ E.snd = b) : (R.fuseHom hT ha hb).total ≫ (R.restrictHom s _).total =
      τ ≫ (E.join h (Equiv.refl _)).total ≫
        (R.colour Q.card).map (relabelTensor hφ hψ B A).hom := by
  let p : (relabelObjects (Hom.label s)).obj (SheafReading.pairObject hT) ⟶ E.labelled φ ψ :=
    ⟨⟨actingPair Z.1.card Z.2.card, fun (a : Fin 2) (b : Fin 2) h i => match a, b, h with
      | 0, 0, _ => (hφ i).symm
      | 1, 1, _ => (hψ i).symm⟩, τ, hτ⟩
  have e₁ : (relabelObjects (Hom.label s)).map (firstHom hT ha) ≫
      eqToHom (relabelObjects_comp hφ _) = p ≫ E.fstHom φ ψ :=
    hom_relabel_ext hφ actingPair_positionMap_zero.symm h₁.symm
  have e₂ : (relabelObjects (Hom.label s)).map (furtherHom hT hb) ≫
      eqToHom (relabelObjects_comp hψ _) = p ≫ E.sndHom φ ψ :=
    hom_relabel_ext hψ actingPair_positionMap_one.symm h₂.symm
  have H : Operators.Disjoint (SheafOp.ofPart R ψ (p ≫ E.sndHom φ ψ)).positions
      (SheafOp.ofPart R φ (p ≫ E.fstHom φ ψ)).positions := by
    rw [SheafOp.ofPart_comp, SheafOp.ofPart_comp]
    exact OpTo.disjoint_comp _ (E.disjoint φ ψ)
  refine (congrArg BaseChange.Hom.total (SheafOp.hom_ext R
    (f := (relabelObjects (Hom.label s)).map (R.fuseHom hT ha hb) ≫ R.restrictHom s _)
    (g := (p ≫ E.join h (Equiv.refl _)) ≫ (R.point Q.card).map (relabelTensor hφ hψ B A).hom)
      (Subtype.ext ?_) ?_)).trans (Category.assoc _ _ _)
  · refine (congrArg₂ (fun f g => f.1 ≫ g.1) (R.existsUnique_fuse hT ha hb).choose_spec.1.1
      (R.existsUnique_restrict s _).choose_spec.1.1).trans ?_
    refine Eq.trans ?_ (Category.comp_id _).symm
    refine Eq.trans ?_ (congrArg (fun f => actingPair _ _ ≫ f.1) (E.base_join h _)).symm
    exact (actingPair_joinPair (Hom.surjective s) (funext hφ) (funext hψ) h).symm
  · refine Eq.trans ?_ ((congrArg (OpTo.map · _)
      (E.ofHom_comp_join h (Equiv.refl _) p rfl rfl H)).symm.trans (SheafOp.ofHom_map R _ _).symm)
    refine (ofHom_comp_restrictHom s _).trans ((SheafOp.relabel_ofHom R _ _).symm.trans
      ((congrArg (SheafOp.relabel R _) (ofHom_fuseHom hT ha hb)).trans
        ((SheafOp.relabel_tensor R _ _).trans ?_)))
    refine Eq.trans ?_ (OpTo.map_comp _ _ _).symm
    refine congrArg (OpTo.map · _) ?_
    exact (OpTo.tensor_congr ((SheafOp.relabel_ofPart R hψ _).trans
      (congrArg (fun f => OpTo.map (SheafOp.ofPart R ψ f) _) e₂))
        ((SheafOp.relabel_ofPart R hφ _).trans
          (congrArg (fun f => OpTo.map (SheafOp.ofPart R φ f) _) e₁)) _).trans
            (OpTo.tensor_map H _ _).symm

variable {F : TensorPullback (ColoursQCoh hm)} (hF : F = colourPullbacks hm)
  {l : spreadPrestack X W (Labels.{u} (NewLabels.union.obj Z).card) ⟶
    spreadPrestack X W (Labels.{u} Z.1.card)}
  {r : spreadPrestack X W (Labels.{u} (NewLabels.union.obj Z).card) ⟶
    spreadPrestack X W (Labels.{u} Z.2.card)}
  {d : spreadPrestack X W (Labels.{u} Q.card) ⟶
    spreadPrestack X W (Labels.{u} (NewLabels.union.obj Z).card)}
  (hl : l = spreadDiagonal X W fun i => ⟨leftLabel Z.1.card Z.2.card i.down⟩)
  (hr : r = spreadDiagonal X W fun i => ⟨rightLabel Z.1.card Z.2.card i.down⟩)
  (hd : d = spreadDiagonal X W fun i => ⟨Hom.label s i.down⟩)

include hT hφ hψ in
private theorem fuseAlong_comp_restrictAlong (h : AreJointlySurjective φ ψ) (E : SheafPair R A B)
    {τ : T ⟶ E.tuple} (hτ : P.IsHomLift (actingPair Z.1.card Z.2.card) τ) (h₁ : τ ≫ E.fst = a)
    (h₂ : τ ≫ E.snd = b) (e : (sheafRelabel φ).obj A = (F.map d).obj ((F.map l).obj A))
    (e' : (sheafRelabel ψ).obj B = (F.map d).obj ((F.map r).obj B)) :
    R.fuseAlong hF ha hb hl hr ≫ (R.restrictAlong hF s hd).app _ =
      τ ≫ (E.join h (Equiv.refl _)).total ≫
        (R.colour Q.card).map ((eqToHom e' ⊗ₘ eqToHom e) ≫ μ (F.map d) _ _) := by
  subst hF hl hr hd
  exact (fuseHom_comp_restrictHom s hφ hψ hT ha hb h E hτ h₁ h₂).trans
    (congrArg (fun t => τ ≫ _ ≫ (R.colour Q.card).map (t ≫ _))
      (congrArg₂ (· ⊗ₘ ·) (SheafOp.relabelIso_hom hψ B) (SheafOp.relabelIso_hom hφ A)))

end Readings

section Joins

variable {F : TensorPullback (ColoursQCoh hm)} (hF : F = colourPullbacks hm) {r : ℕ}
  {Q : NewLabels.{u + 1} (r + 1)}
  {A : ColoursQCoh hm ((labelledSpreads X W).obj (op ⟨r, Fin.elim0⟩))}
  {B C : ColoursQCoh hm ((labelledSpreads X W).obj (op ((forgetMarks (r + 1)).obj Q)))} {T : 𝒳}

include hF in
private theorem obj_map_id {n : ℕ} (B : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n))) :
    (F.map (𝟙 _)).obj B = B := by
  subst hF
  exact (congrArg (fun f => (pullbackColourMap hm f).obj B) (spreadDiagonal_id X W).symm).trans
    (obj_sheafRelabel_id B)

section

variable {a : T ⟶ ((R.sheafColours hF).colour ⟨r, Fin.elim0⟩).obj A}
  {b : T ⟶ ((R.sheafColours hF).colour ((forgetMarks (r + 1)).obj Q)).obj B}
  (ha : P.IsStronglyCocartesian (keepLabels.app ((withFirst r).obj Q)) a)
  (hb : P.IsStronglyCocartesian (keepFurther.app ((withFirst r).obj Q)) b)

private theorem join_eq (e : (F.map ((labelledSpreads X W).map ((joinMarks r).app Q).op)).obj
      ((F.map ((secondLabels X W).app (op ((withFirst r).obj Q)))).obj B ⊗
        (F.map ((firstLabels X W).app (op ((withFirst r).obj Q)))).obj A) ≅ C)
    (h : AreJointlySurjective Q.label id) (E : SheafPair R (r := r) (s := Q.card) A B)
    {τ : T ⟶ E.tuple} (hτ : P.IsHomLift (actingPair r Q.card) τ) (h₁ : τ ≫ E.fst = a)
    (h₂ : τ ≫ E.snd = b) {p q} : (R.sheafColours hF).join e ha hb =
      τ ≫ (E.join h (Equiv.refl _)).total ≫ (R.colour Q.card).map ((eqToHom q ⊗ₘ eqToHom p) ≫
        μ (F.map ((labelledSpreads X W).map ((joinMarks r).app Q).op)) _ _ ≫ e.hom) := by
  have hT := @IsHomLift.domain_eq _ _ _ _ P _ _ _ _ _ _ ha.toIsHomLift
  have key := fuseAlong_comp_restrictAlong (R := R) (Z := (withFirst r).obj Q)
    (Q := (forgetMarks (r + 1)).obj Q) ((joinMarks r).app Q) (label_joinMarks_leftLabel Q)
      (label_joinMarks_rightLabel Q) hT ha.toIsHomLift hb.toIsHomLift hF rfl rfl rfl h E hτ h₁ h₂
        p q
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (R.colour Q.card).map e.hom) key).trans
    (comp_map_comp_map (R.colour Q.card) τ _ _ _ e.hom))

/-- **The product of a sheaf with one at its marked labels** is a join. -/
theorem exists_graphColour_eq (hP : HasTuples P)
    (E : SheafPair R (r := r) (s := Q.card) A B) : ∃ τ : T ⟶ E.tuple, τ ≫ E.fst = a ∧
      τ ≫ E.snd = b ∧ ∀ {C} (e : B ⊗ (F.map (graphSpread X W Q)).obj A ≅ C)
        (h : AreJointlySurjective Q.label id) {p q},
          (R.sheafColours hF).join (graphColour F A B ≪≫ e) ha hb =
            τ ≫ (E.join h (Equiv.refl _)).total ≫
              (R.colour Q.card).map ((eqToHom q ⊗ₘ eqToHom p) ≫ e.hom) := by
  have hs : F.IsStrict := hF ▸ isStrict_colourPullbacks hm
  obtain ⟨τ, hτ, h₁, h₂⟩ := E.exists_hom hP (actingPair r Q.card)
    ((congrArg (P.IsStronglyCocartesian · a) actingPair_positionMap_zero).mpr ha)
    ((congrArg (P.IsStronglyCocartesian · b) actingPair_positionMap_one).mpr hb)
  refine ⟨τ, h₁, h₂, fun {_} e h {p q} => ?_⟩
  have hB := obj_map_id hF B
  obtain ⟨i, -⟩ := hs (joinMarks_allLabels X W Q) B
  obtain ⟨j, -⟩ := hs (rfl : _ = graphSpread X W Q) A
  refine (join_eq hF ha hb (graphColour F A B ≪≫ e) h E hτ.toIsHomLift h₁ h₂ (p := p.trans j.symm)
    (q := (q.trans hB.symm).trans i.symm)).trans ?_
  refine congrArg (fun t => τ ≫ _ ≫ (R.colour Q.card).map t) ?_
  refine Eq.trans ?_ (congrArg (· ≫ e.hom) (hs.comp_graphProduct (joinMarks_allLabels X W Q)
    ((firstLabels X W).app (op ((withFirst r).obj Q))) hB (e := (q.trans hB.symm).trans i.symm)
      (e' := p.trans j.symm)))
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

end

/-- **The product of two sheaves with the same labels** is a join. -/
theorem exists_inTurn_eq (hP : HasTuples P)
    {B : ColoursQCoh hm ((labelledSpreads X W).obj (op ⟨r, Fin.elim0⟩))}
    {a : T ⟶ ((R.sheafColours hF).colour ⟨r, Fin.elim0⟩).obj A}
    {b : T ⟶ ((R.sheafColours hF).colour ⟨r, Fin.elim0⟩).obj B}
    (ha : P.IsStronglyCocartesian (keepLabels.app ((withFirst r).obj (allMarked r))) a)
    (hb : P.IsStronglyCocartesian (keepFurther.app ((withFirst r).obj (allMarked r))) b)
    (E : SheafPair R (r := r) (s := r) A B) : ∃ τ : T ⟶ E.tuple, τ ≫ E.fst = a ∧ τ ≫ E.snd = b ∧
      ∀ (h : AreJointlySurjective id id) {p q}, (R.sheafColours hF).inTurn ha hb =
        τ ≫ (E.join h (Equiv.refl _)).total ≫
          (R.colour r).map ((eqToHom q ⊗ₘ eqToHom p) ≫ (β_ B A).hom) := by
  have hs : F.IsStrict := hF ▸ isStrict_colourPullbacks hm
  obtain ⟨τ, hτ, h₁, h₂⟩ := E.exists_hom hP (actingPair r r)
    ((congrArg (P.IsStronglyCocartesian · a) actingPair_positionMap_zero).mpr ha)
    ((congrArg (P.IsStronglyCocartesian · b) actingPair_positionMap_one).mpr hb)
  refine ⟨τ, h₁, h₂, fun h {p q} => ?_⟩
  have hA := obj_map_id hF A
  have hB := obj_map_id hF B
  obtain ⟨i, -⟩ := hs (joinMarks_secondLabels X W r) B
  obtain ⟨j, -⟩ := hs (joinMarks_firstLabels X W r) A
  refine (join_eq hF (Q := allMarked r) ha hb _ h E hτ.toIsHomLift h₁ h₂
    (p := (p.trans hA.symm).trans j.symm) (q := (q.trans hB.symm).trans i.symm)).trans ?_
  exact congrArg (fun t => τ ≫ _ ≫ (R.colour r).map t) (hs.comp_diagonalProduct
    (joinMarks_secondLabels X W r) (joinMarks_firstLabels X W r) hA hB)

end Joins

end SatakeTheory.MainEquivalence
