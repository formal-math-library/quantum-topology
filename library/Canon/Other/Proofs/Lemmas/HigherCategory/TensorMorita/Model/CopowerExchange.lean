import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CopowerCoherence
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.UnitProduct

/-!
# Comparisons of copowers and composition of collages

The comparisons of copowers of the categories of a collage commute with the exchange of copowers
and composition, which on the trivial collage is the exchange of middle factors.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon

universe w v u

/-- A family corresponding to a spanning one under an isomorphism spans. -/
theorem IsSpanningFamily.of_iso {C : Type u} [Category.{v} C] [Preadditive C]
    {I : Type*} {X Z Z' : C}
    {j : I → (X ⟶ Z)} (e : Z ≅ Z') (h : IsSpanningFamily fun i ↦ j i ≫ e.hom) :
        IsSpanningFamily j := by
  obtain ⟨n, i, p, hp⟩ := h
  refine ⟨n, i, fun s ↦ e.hom ≫ p s, ?_⟩
  rw [← cancel_mono e.hom, Preadditive.sum_comp, Category.id_comp]
  simp only [Category.assoc]
  rw [← Preadditive.comp_sum, hp, Category.comp_id]

namespace UnitVect

open Copower

variable {k : Type w} [Field k]

/-- Morphisms out of a product of two products are known on products of elements. -/
theorem tensor_hom_ext₄ {A B C D Z : (code k).Obj} {f g : (A ⊗ B) ⊗ (C ⊗ D) ⟶ Z}
    (h : ∀ (a : Elem A) (b : Elem B) (c : Elem C) (d : Elem D),
      pair (pair a b) (pair c d) ≫ f = pair (pair a b) (pair c d) ≫ g) : f = g := by
  refine tensor_hom_ext fun s t ↦ ?_
  obtain ⟨x, rfl⟩ := (bijective_pair A B).2 s
  obtain ⟨y, rfl⟩ := (bijective_pair C D).2 t
  induction x using TensorProduct.induction_on with
  | zero => simp [← pair_eq]
  | add x x' hx hx' => simp [hx, hx']
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp [← pair_eq]
    | add y y' hy hy' =>
      rw [pair_eq] at hy hy' ⊢
      simp [hy, hy']
    | tmul c d => exact h a b c d

/-- Exchange of middle factors commutes with braidings. -/
theorem bimap_braiding_tensorμ (A B C D : (code k).Obj) :
    tensorμ A B C D ≫ (β_ (A ⊗ C) (B ⊗ D)).hom =
      bimap (curriedTensor (code k).Obj) (β_ A B).hom (β_ C D).hom ≫ tensorμ B A D C :=
  tensor_hom_ext₄ fun a b c d ↦ by
    simp only [curriedTensor_obj_obj, pair_tensorμ_assoc, pair_braiding,
      pair_bimap_curriedTensor_assoc, pair_tensorμ]

variable {P : Type} [Preorder P]

/-- On the trivial collage the exchange of copowers and composition exchanges middle factors. -/
theorem copowerInterchange_trivial {i j l : P} (h : i ≤ j) (h' : j ≤ l) (V W V' W' : (code k).Obj) :
    (copowerInterchange (trivialCollage k P) (fun _ _ _ ↦ tensorCopower) h h' V W V' W').hom =
      tensorμ V W V' W' := by
  refine (isSpanning_mulHom (trivialCollage k P) (fun _ _ _ ↦ tensorCopower) h h' V V' W W').hom_ext
    fun ⟨v, v'⟩ ↦ ?_
  refine (mulHom_ι_copowerInterchange (trivialCollage k P) (fun _ _ _ ↦ tensorCopower) h h'
    v v').trans ?_
  refine tensor_hom_ext fun x x' ↦ ?_
  change pair x x' ≫ leftElem (V ⊗ V') (W ⊗ W') (pair v v') =
    pair x x' ≫ bimap (curriedTensor (code k).Obj) (leftElem V W v) (leftElem V' W' v') ≫
      tensorμ V W V' W'
  rw [comp_leftElem, pair_bimap_curriedTensor_assoc, comp_leftElem, comp_leftElem, pair_tensorμ]

variable (B : Collage k P) (c d : ∀ (i j : P) (h : i ≤ j), Copower k (B.Cell i j h))

namespace Copower

/-- The members of a copower by a tensor product on products of elements span it. -/
theorem isSpanning_pair {C : Type w} [Category.{w} C] [Abelian C] [Linear k C] (e : Copower k C)
    (V W : (code k).Obj) (X : C) :
    IsSpanningFamily fun t : Elem W × Elem V ↦ e.ι (V ⊗ W) X (pair t.2 t.1) := by
  refine .of_iso (assocIso e e e V W X) ?_
  simp only [ι_assocIso_hom]
  exact (e.isSpanning W X).comp (e.isSpanning V _)

/-- The identity of the unit spans the copower by it. -/
theorem isSpanning_one {C : Type w} [Category.{w} C] [Abelian C] [Linear k C] (e : Copower k C)
    (X : C) : IsSpanningFamily fun _ : Unit ↦ e.ι (𝟙_ (code k).Obj) X (𝟙 _) := by
  refine .of_iso (e.unitIso X) ?_
  simp only [ι_unitIso_hom]
  exact .id X

end Copower

/-- Associativity of copowers commutes with composition. -/
theorem assocIso_comp {i j l : P} (h : i ≤ j) (h' : j ≤ l) (V W V' W' : (code k).Obj)
    (X : B.Cell i j h) (X' : B.Cell j l h') {a : (V ⊗ W) ⊗ (V' ⊗ W') ⟶ (V ⊗ V') ⊗ (W ⊗ W')}
    (ha : a = tensorμ V W V' W') :
    (copowerInterchange B c h h' (V ⊗ W) X (V' ⊗ W') X').hom ≫
        bimap (c i l (h.trans h')).act a (𝟙 _) ≫ (assocIso (c i l (h.trans h')) (c i l (h.trans h'))
          (c i l (h.trans h')) (V ⊗ V') (W ⊗ W') (B.mul h h' X X')).hom =
      B.mulHom h h' (assocIso (c i j h) (c i j h) (c i j h) V W X).hom
          (assocIso (c j l h') (c j l h') (c j l h') V' W' X').hom ≫
        (copowerInterchange B c h h' V ((c i j h).obj W X) V' ((c j l h').obj W' X')).hom ≫
          bimap (c i l (h.trans h')).act (𝟙 _) (copowerInterchange B c h h' W X W' X').hom := by
  subst ha
  refine (((c i j h).isSpanning_pair V W X).bimap (B.comp h h')
    (fun X ↦ (B.rightExactLinear_left h h' X).additive)
    (fun Y ↦ (B.rightExactLinear_right h h' Y).additive)
    ((c j l h').isSpanning_pair V' W' X')).hom_ext fun ⟨⟨w, v⟩, ⟨w', v'⟩⟩ ↦ ?_
  change B.mulHom h h' _ _ ≫ _ = B.mulHom h h' _ _ ≫ _
  rw [mulHom_ι_copowerInterchange_assoc, ι_bimap_assoc, pair_tensorμ, Category.id_comp,
    ι_assocIso_hom, B.mulHom_comp_assoc, ι_assocIso_hom, ι_assocIso_hom, ← B.mulHom_comp_assoc,
    mulHom_ι_copowerInterchange_assoc, ι_bimap, Category.comp_id,
    mulHom_ι_copowerInterchange_assoc]

/-- Commutation of copowers commutes with composition. -/
theorem commIso_comp {i j l : P} (h : i ≤ j) (h' : j ≤ l) (V W V' W' : (code k).Obj)
    (X : B.Cell i j h) (X' : B.Cell j l h') :
    (copowerInterchange B d h h' W ((c i j h).obj V X) W' ((c j l h').obj V' X')).hom ≫
        bimap (d i l (h.trans h')).act.flip (copowerInterchange B c h h' V X V' X').hom (𝟙 _) ≫
          (commIso (c i l (h.trans h')) (d i l (h.trans h')) (c i l (h.trans h'))
            (d i l (h.trans h')) (V ⊗ V') (W ⊗ W') (B.mul h h' X X')).hom =
      B.mulHom h h' (commIso (c i j h) (d i j h) (c i j h) (d i j h) V W X).hom
          (commIso (c j l h') (d j l h') (c j l h') (d j l h') V' W' X').hom ≫
        (copowerInterchange B c h h' V ((d i j h).obj W X) V' ((d j l h').obj W' X')).hom ≫
          bimap (c i l (h.trans h')).act (𝟙 _) (copowerInterchange B d h h' W X W' X').hom := by
  rw [bimap_flip]
  refine ((((c i j h).isSpanning V X).comp ((d i j h).isSpanning W _)).bimap (B.comp h h')
    (fun X ↦ (B.rightExactLinear_left h h' X).additive)
    (fun Y ↦ (B.rightExactLinear_right h h' Y).additive)
    (((c j l h').isSpanning V' X').comp ((d j l h').isSpanning W' _))).hom_ext
      fun ⟨⟨v, w⟩, ⟨v', w'⟩⟩ ↦ ?_
  change B.mulHom h h' _ _ ≫ _ = B.mulHom h h' _ _ ≫ _
  rw [← B.mulHom_comp_assoc, mulHom_ι_copowerInterchange_assoc, ι_bimap_assoc, Category.comp_id,
    mulHom_ι_copowerInterchange_assoc, ι_commIso_hom, B.mulHom_comp_assoc]
  simp only [Category.assoc, ι_commIso_hom]
  rw [← B.mulHom_comp_assoc, mulHom_ι_copowerInterchange_assoc, ι_bimap, Category.comp_id,
    mulHom_ι_copowerInterchange_assoc]

/-- Reversed associativity of copowers commutes with composition. -/
theorem revAssocIso_comp {i j l : P} (h : i ≤ j) (h' : j ≤ l) (V W V' W' : (code k).Obj)
    (X : B.Cell i j h) (X' : B.Cell j l h') {a : (V ⊗ W) ⊗ (V' ⊗ W') ⟶ (V ⊗ V') ⊗ (W ⊗ W')}
    (ha : a = tensorμ V W V' W') :
    (copowerInterchange B d h h' W ((d i j h).obj V X) W' ((d j l h').obj V' X')).hom ≫
        bimap (d i l (h.trans h')).act.flip (copowerInterchange B d h h' V X V' X').hom (𝟙 _) ≫
          (revAssocIso (d i l (h.trans h')) (d i l (h.trans h')) (d i l (h.trans h'))
            (V ⊗ V') (W ⊗ W') (B.mul h h' X X')).hom =
      B.mulHom h h' (revAssocIso (d i j h) (d i j h) (d i j h) V W X).hom
          (revAssocIso (d j l h') (d j l h') (d j l h') V' W' X').hom ≫
        (copowerInterchange B d h h' (V ⊗ W) X (V' ⊗ W') X').hom ≫
          bimap (d i l (h.trans h')).act.flip (𝟙 _) a := by
  subst ha
  rw [bimap_flip, bimap_flip]
  refine ((((d i j h).isSpanning V X).comp ((d i j h).isSpanning W _)).bimap (B.comp h h')
    (fun X ↦ (B.rightExactLinear_left h h' X).additive)
    (fun Y ↦ (B.rightExactLinear_right h h' Y).additive)
    (((d j l h').isSpanning V' X').comp ((d j l h').isSpanning W' _))).hom_ext
      fun ⟨⟨v, w⟩, ⟨v', w'⟩⟩ ↦ ?_
  change B.mulHom h h' _ _ ≫ _ = B.mulHom h h' _ _ ≫ _
  rw [← B.mulHom_comp_assoc, mulHom_ι_copowerInterchange_assoc, ι_bimap_assoc, Category.comp_id,
    mulHom_ι_copowerInterchange_assoc, ι_revAssocIso_hom, B.mulHom_comp_assoc]
  simp only [Category.assoc, ι_revAssocIso_hom]
  rw [mulHom_ι_copowerInterchange_assoc, ι_bimap, Category.id_comp, pair_tensorμ]

/-- Comparison of copowers commutes with composition. -/
theorem compareIso_comp {i j l : P} (h : i ≤ j) (h' : j ≤ l) (V V' : (code k).Obj)
    (X : B.Cell i j h) (X' : B.Cell j l h') :
    (copowerInterchange B c h h' V X V' X').hom ≫
        (compareIso (c i l (h.trans h')) (d i l (h.trans h')) (V ⊗ V') (B.mul h h' X X')).hom =
      B.mulHom h h' (compareIso (c i j h) (d i j h) V X).hom
          (compareIso (c j l h') (d j l h') V' X').hom ≫
        (copowerInterchange B d h h' V X V' X').hom := by
  refine (isSpanning_mulHom B c h h' V V' X X').hom_ext fun ⟨v, v'⟩ ↦ ?_
  rw [mulHom_ι_copowerInterchange_assoc, ι_compareIso_hom, B.mulHom_comp_assoc, ι_compareIso_hom,
    ι_compareIso_hom, mulHom_ι_copowerInterchange]

/-- The unit comparison commutes with composition. -/
theorem unitIso_comp {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : B.Cell i j h)
    (X' : B.Cell j l h') :
    (copowerInterchange B c h h' (𝟙_ (code k).Obj) X (𝟙_ (code k).Obj) X').hom ≫
        bimap (c i l (h.trans h')).act (λ_ (𝟙_ (code k).Obj)).hom (𝟙 _) ≫
          ((c i l (h.trans h')).unitIso (B.mul h h' X X')).hom =
      B.mulHom h h' ((c i j h).unitIso X).hom ((c j l h').unitIso X').hom := by
  refine (((c i j h).isSpanning_one X).bimap (B.comp h h')
    (fun X ↦ (B.rightExactLinear_left h h' X).additive)
    (fun Y ↦ (B.rightExactLinear_right h h' Y).additive)
    ((c j l h').isSpanning_one X')).hom_ext fun _ ↦ ?_
  change B.mulHom h h' _ _ ≫ _ = B.mulHom h h' _ _ ≫ _
  rw [mulHom_ι_copowerInterchange_assoc, ι_bimap_assoc, pair_leftUnitor, Category.id_comp,
    ι_unitIso_hom, B.mulHom_comp, ι_unitIso_hom, ι_unitIso_hom, B.mulHom_id]

end UnitVect

end Canon

end
