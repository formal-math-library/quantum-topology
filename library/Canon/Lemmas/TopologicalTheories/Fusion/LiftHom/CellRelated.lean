/-
Pairs of 2-morphisms related by two half-braiding cells at one object.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.HalfBraidingNatural.TensorMonoidality

/-!
# Related 2-morphisms at an object

For cells `γ`, `δ` over `f`, `g` between two half-braiding families, a pair `(η, η')` of
2-morphisms `f ⟶ g` is related at `x` when the cells at `x` carry `η ⊗ 1` to `1 ⊗ η'`: `η'` is the
conjugate of `η` by `x`.  A 2-morphism is compatible with the cells when it is related to itself
everywhere, and the relation passes to composites, whiskerings and tensor products.

* `FarTopology.Fusion.Related`: the relation.
* `FarTopology.Fusion.Related.whiskerRight`, `FarTopology.Fusion.Related.whiskerLeft`: whiskerings.
* `FarTopology.Fusion.Related.tensor`: tensor products.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M}

/-- A pair of 2-morphisms is related at `x` by the cells `γ`, `δ`. -/
def Related {a a' : M} {h : BraidFamily S a} {h' : BraidFamily S a'} {f g : a ⟶ a'}
    (γ : CellOver S h h' f) (δ : CellOver S h h' g) (x : M) (η η' : f ⟶ g) : Prop :=
  LegsComm (γ x) (δ x) (rightMap₂ η x) (leftMap₂ x η')

section

variable {a a' a'' : M} {h : BraidFamily S a} {h' : BraidFamily S a'} {h'' : BraidFamily S a''}
  {f g k : a ⟶ a'} {γ : CellOver S h h' f} {δ : CellOver S h h' g} {ε : CellOver S h h' k}
  {x : M}

/-- A compatible 2-morphism is related to itself. -/
theorem Related.of_compatible {η : f ⟶ g} (hη : CellCompatible γ δ η) (x : M) :
    Related γ δ x η η :=
  hη x

/-- Related pairs compose. -/
theorem Related.comp {η η' : f ⟶ g} {θ θ' : g ⟶ k} (hη : Related γ δ x η η')
    (hθ : Related δ ε x θ θ') : Related γ ε x (η ≫ θ) (η' ≫ θ') := by
  unfold Related rightMap₂ leftMap₂ at *
  rw [PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp]
  exact LegsComm.comp hη hθ

/-- The cell over a composite is the pasting of the cells, up to the comparisons of composites. -/
theorem legsComm_compCell {g : a' ⟶ a''} (γ : CellOver S h h' f) (δ : CellOver S h' h'' g)
    (x : M) :
    LegsComm (compCell γ δ x) (sqVPaste (γ x) (δ x)) (rightComp f g x).hom
      (leftComp x f g).hom := by
  simp [LegsComm, compCell, sqVPaste]

/-- A related pair whiskered on the right by a 1-morphism with a cell. -/
theorem Related.whiskerRight {η η' : f ⟶ g} (hη : Related γ δ x η η') {l : a' ⟶ a''}
    (ε : CellOver S h' h'' l) :
    Related (compCell γ ε) (compCell δ ε) x (η ▷ l) (η' ▷ l) := by
  have h₀ := (LegsComm.sqVPaste hη (LegsComm.refl (ε x)))
  rw [whiskerLeft_id, whiskerLeft_id, Category.comp_id, Category.comp_id] at h₀
  have h₁ := ((legsComm_compCell γ ε x).comp h₀).comp
    (LegsComm.inv (rightComp g l x) (leftComp x g l) (legsComm_compCell δ ε x))
  unfold Related rightMap₂ leftMap₂ at *
  rw [Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_whisker_right]
  simp only [Category.assoc] at h₁
  exact h₁

/-- A related pair whiskered on the left by a 1-morphism with a cell. -/
theorem Related.whiskerLeft {b : M} {l : b ⟶ a} {h₀ : BraidFamily S b} (ε : CellOver S h₀ h l)
    {η η' : f ⟶ g} (hη : Related γ δ x η η') :
    Related (compCell ε γ) (compCell ε δ) x (l ◁ η) (l ◁ η') := by
  have h₁ := (LegsComm.sqVPaste (LegsComm.refl (ε x)) hη)
  rw [id_whiskerRight, id_whiskerRight, Category.id_comp, Category.id_comp] at h₁
  have h₂ := ((legsComm_compCell ε γ x).comp h₁).comp
    (LegsComm.inv (rightComp l g x) (leftComp x l g) (legsComm_compCell ε δ x))
  unfold Related rightMap₂ leftMap₂ at *
  rw [Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_left]
  simp only [Category.assoc] at h₂
  exact h₂

end

section Tensor

variable {a a' b b' : M} {h : BraidFamily S a} {h' : BraidFamily S a'} {k : BraidFamily S b}
  {k' : BraidFamily S b'} {f g : a ⟶ a'} {p q : b ⟶ b'}
  {γ : CellOver S h h' f} {δ : CellOver S h h' g} {γ' : CellOver S k k' p}
  {δ' : CellOver S k k' q} {x : M}

/-- Related pairs tensor. -/
theorem Related.tensor {s s' : f ⟶ g} {t t' : p ⟶ q}
    (hs : Related γ δ x s s') (ht : Related γ' δ' x t t') :
    Related (tensorCell γ γ') (tensorCell δ δ') x (S.tensor.map₂ (s ×ₘ t))
      (S.tensor.map₂ (s' ×ₘ t')) :=
  LegsComm.pasteNat (S.assocNat_legsComm s t (𝟙 (𝟙 x))) <|
    LegsComm.pasteNat (S.tensorNat_legs (LegsComm.idNat s) ht) <|
    LegsComm.pasteNat (S.assocInvNat_legsComm s (𝟙 (𝟙 x)) t') <|
    LegsComm.pasteNat (S.tensorNat_legs hs (LegsComm.idNat t'))
      (S.assocNat_legsComm (𝟙 (𝟙 x)) s' t')

end Tensor

end FarTopology.Fusion

end
