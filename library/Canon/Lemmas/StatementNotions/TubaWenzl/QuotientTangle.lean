/-
Values of tangle diagrams in the quotient by a tensor ideal.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.TangleValue
import Canon.TensorCat.QuotientBraided

/-!
# Tangle diagrams in a quotient category

* `StatementNotions.quotientPowIso`: the tensor powers of the class of an object are the classes of
  its tensor powers.
* `StatementNotions.isTangleValue_quotient`: the class of the value of a tangle diagram is the value
  of the diagram in the quotient.
-/

namespace StatementNotions

open CategoryTheory MonoidalCategory TubaWenzl

universe w v u

section Naturality

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {V A B : C} (φ : A ≅ B)

/-- A cup on the first two strands commutes with an isomorphism of the other strands. -/
theorem conj_leftCup (η : 𝟙_ C ⟶ V ⊗ V) :
    φ.hom ≫ ((λ_ B).inv ≫ η ▷ B ≫ (α_ V V B).hom) ≫ V ◁ V ◁ φ.inv =
      (λ_ A).inv ≫ η ▷ A ≫ (α_ V V A).hom := by
  simp only [Category.assoc]
  rw [← associator_naturality_right, ← whisker_exchange_assoc, leftUnitor_inv_naturality_assoc,
    ← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp]

/-- A cap on the first two strands commutes with an isomorphism of the other strands. -/
theorem conj_leftCap (ε : V ⊗ V ⟶ 𝟙_ C) :
    V ◁ V ◁ φ.hom ≫ ((α_ V V B).inv ≫ ε ▷ B ≫ (λ_ B).hom) ≫ φ.inv =
      (α_ V V A).inv ≫ ε ▷ A ≫ (λ_ A).hom := by
  simp only [Category.assoc]
  rw [← leftUnitor_naturality, associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    ← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp]

/-- A morphism of the first two strands commutes with an isomorphism of the other strands. -/
theorem conj_leftTwo (σ : V ⊗ V ⟶ V ⊗ V) :
    V ◁ V ◁ φ.hom ≫ ((α_ V V B).inv ≫ σ ▷ B ≫ (α_ V V B).hom) ≫ V ◁ V ◁ φ.inv =
      (α_ V V A).inv ≫ σ ▷ A ≫ (α_ V V A).hom := by
  simp only [Category.assoc]
  rw [← associator_naturality_right, associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    ← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp]

end Naturality

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] (I : TensorIdeal k C)

/-- The tensor powers of the class of an object are the classes of its tensor powers. -/
def quotientPowIso (V : C) : ∀ n, BraidRep.tensorPow (I.quotientFunctor.obj V) n ≅
    I.quotientFunctor.obj (BraidRep.tensorPow V n)
  | 0 => Iso.refl _
  | n + 1 => whiskerLeftIso (I.quotientFunctor.obj V) (quotientPowIso V n)

variable [BraidedCategory C] {I} {V : C} {p : ExactPairing V V}
  {p' : ExactPairing (I.quotientFunctor.obj V) (I.quotientFunctor.obj V)}

/-- The class of the value of a tangle diagram is the value of the diagram in the quotient. -/
theorem isTangleValue_quotient
    (hη : p'.coevaluation' = I.quotientFunctor.map p.coevaluation')
    (hε : p'.evaluation' = I.quotientFunctor.map p.evaluation') {n m : ℕ}
    {f : BraidRep.tensorPow V n ⟶ BraidRep.tensorPow V m} (hf : IsTangleValue p n m f) :
    IsTangleValue p' n m ((quotientPowIso I V n).hom ≫ I.quotientFunctor.map f ≫
      (quotientPowIso I V m).inv) := by
  induction hf with
  | id n =>
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id]
    exact .id n
  | comp _ _ hf hg => simpa using hf.comp hg
  | strand _ hf =>
    have h := hf.strand
    simp only [MonoidalCategory.whiskerLeft_comp] at h
    exact h
  | cup n =>
    refine Eq.mp (congrArg _ ?_) (IsTangleValue.cup (p := p') n)
    rw [hη]
    exact (conj_leftCup (quotientPowIso I V n) (I.quotientFunctor.map p.coevaluation')).symm
  | cap n =>
    refine Eq.mp (congrArg _ ?_) (IsTangleValue.cap (p := p') n)
    rw [hε]
    exact (conj_leftCap (quotientPowIso I V n) (I.quotientFunctor.map p.evaluation')).symm
  | crossing n =>
    exact Eq.mp (congrArg _ (conj_leftTwo (quotientPowIso I V n)
      (I.quotientFunctor.map (β_ V V).hom)).symm) (IsTangleValue.crossing (p := p') n)
  | crossingInv n =>
    refine Eq.mp (congrArg _ ?_) (IsTangleValue.crossingInv (p := p') n)
    have h : ∀ {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D] (X Y : D),
        (BraidRep.braidFirst X Y).inv = (α_ X X Y).inv ≫ (β_ X X).inv ▷ Y ≫ (α_ X X Y).hom :=
      fun X Y => by simp [BraidRep.braidFirst]
    rw [h, h]
    exact (conj_leftTwo (quotientPowIso I V n) (I.quotientFunctor.map (β_ V V).inv)).symm

end StatementNotions
