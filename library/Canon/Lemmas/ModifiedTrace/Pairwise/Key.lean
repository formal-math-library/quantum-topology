/-
The consequence of pairwise ambidexterity for morphisms through an arbitrary object.
-/
import Canon.Lemmas.ModifiedTrace.Pairwise.Bending
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.ModifiedTrace

/-!
# Pairwise ambidextrous families of simple objects in a pivotal category

A family `A` of simple objects of a linear pivotal category, closed under duals, with scalars `d`
invariant under duality, is pairwise ambidextrous when `d(V)⟨tr_r^W f⟩ = d(W)⟨tr_l^V f⟩` for all
`V`, `W` in `A` and all endomorphisms `f` of `V ⊗ W`. For such a family and morphisms
`a : V ⊗ W ⟶ S`, `b : S ⟶ V ⊗ W` with `V`, `S` in `A` and `W` any object,
`d(V)⟨tr_r^W (a ≫ b)⟩ = d(S)⟨b ≫ a⟩` (`IsPairwiseAmbidextrous.key_right`), and the same on the
other side (`IsPairwiseAmbidextrous.key_left`). No braiding and no sphericity is used.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace ModifiedTrace

open PivotalCategoryB TensorCat

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]

attribute [local instance] leftDualPairing

variable (k) in
/-- A family `A` of simple objects closed under duals, with scalars `d` invariant under duality,
such that `d(V)⟨tr_r^W f⟩ = d(W)⟨tr_l^V f⟩` for the endomorphisms `f` of the tensor products of
two members. -/
structure IsPairwiseAmbidextrous (A : ObjectProperty C) (d : C → k) : Prop where
  /-- The members are simple. -/
  simple : ∀ {V : C}, A V → IsSimple k V
  /-- The family is closed under duals. -/
  dual_mem : ∀ {V : C}, A V → A Vᘁ
  /-- The scalar of the dual is that of the object. -/
  apply_dual : ∀ {V : C}, A V → d Vᘁ = d V
  /-- Ambidexterity of every pair of members. -/
  ambidextrous : ∀ {V W : C}, A V → A W → ∀ f : V ⊗ W ⟶ V ⊗ W,
    d V * endScalar k (Pivotal.rightPartialTrace W Wᘁ f) =
      d W * endScalar k (Pivotal.leftPartialTrace V Vᘁ f)

omit [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- The endomorphisms of a simple object are the scalars, as an algebra. -/
theorem IsSimple.bijective_algebraMap {V : C} (hV : IsSimple k V) :
    Function.Bijective (algebraMap k (End V)) := by
  have h : (algebraMap k (End V) : k → End V) = fun a => a • 𝟙 V :=
    funext (algebraMap_end_apply V)
  rw [h]
  exact hV

omit [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- An endomorphism of a simple object is its scalar times the identity. -/
theorem IsSimple.endScalar_smul_id_eq {V : C} (hV : IsSimple k V) (f : V ⟶ V) :
    endScalar k f • 𝟙 V = f :=
  TensorCat.endScalar_smul_id_eq hV.bijective_algebraMap f

omit [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- The identity of a simple object is not zero. -/
theorem IsSimple.id_ne_zero {V : C} (hV : IsSimple k V) : 𝟙 V ≠ 0 :=
  id_ne_zero_of_bijective_algebraMap hV.bijective_algebraMap

omit [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- The scalar of an endomorphism of a simple object that is a given multiple of the identity. -/
theorem IsSimple.endScalar_eq {V : C} (hV : IsSimple k V) {f : V ⟶ V} {a : k} (h : f = a • 𝟙 V) :
    endScalar k f = a := by
  rw [h, endScalar_smul_id k hV.id_ne_zero]

variable [MonoidalPreadditive C] [MonoidalLinear k C] {A : ObjectProperty C} {d : C → k}

/-- For `V`, `S` in the family, any `W`, and `a : V ⊗ W ⟶ S`, `b : S ⟶ V ⊗ W`:
`d(V)⟨tr_r^W (a ≫ b)⟩ = d(S)⟨b ≫ a⟩`. -/
theorem IsPairwiseAmbidextrous.key_right (h : IsPairwiseAmbidextrous k A d) {V S : C} (hV : A V)
    (hS : A S) {W : C} (a : V ⊗ W ⟶ S) (b : S ⟶ V ⊗ W) :
    d V * endScalar k (Pivotal.rightPartialTrace W Wᘁ (a ≫ b)) = d S * endScalar k (b ≫ a) := by
  have hamb := h.ambidextrous (h.dual_mem hS) hV (Pivotal.bendPairRight (Wᘁ : C) (Sᘁ : C) a b)
  have hl : Pivotal.leftPartialTrace (Sᘁ : C) ((Sᘁ : C)ᘁ : C)
      (Pivotal.bendPairRight (Wᘁ : C) (Sᘁ : C) a b) = Pivotal.rightPartialTrace W Wᘁ (a ≫ b) := by
    rw [← Pivotal.leftPartialTrace_eq_of_matesAgree (Sᘁ : C) S ((Sᘁ : C)ᘁ : C)
      (matesAgree_id_rightDual S), Pivotal.leftPartialTrace_bendPairRight]
  have hr : Pivotal.rightPartialTrace V Vᘁ (Pivotal.bendPairRight (Wᘁ : C) (Sᘁ : C) a b) =
      endScalar k (b ≫ a) • 𝟙 (Sᘁ : C) := by
    rw [Pivotal.rightPartialTrace_bendPairRight]
    have hb := matesAgree_of_matesAgree_id (A := S) (A' := (Sᘁ : C)) (B := V ⊗ W)
      (B' := (Wᘁ : C) ⊗ (Vᘁ : C)) (CenterInduction.matesAgree_id _ _)
      (matesAgree_id_tensor_rightDual V W) b
    dsimp only [Pivotal.MatesAgree] at hb
    rw [← hb, ← CenterInduction.rightMate_comp]
    conv_lhs => rw [← (h.simple hS).endScalar_smul_id_eq (b ≫ a)]
    rw [CenterInduction.rightMate_smul, CenterInduction.rightMate_id]
  rw [hl, (h.simple (h.dual_mem hS)).endScalar_eq hr, h.apply_dual hS] at hamb
  exact hamb.symm

/-- For `V`, `S` in the family, any `W`, and `a : W ⊗ V ⟶ S`, `b : S ⟶ W ⊗ V`:
`d(V)⟨tr_l^W (a ≫ b)⟩ = d(S)⟨b ≫ a⟩`. -/
theorem IsPairwiseAmbidextrous.key_left (h : IsPairwiseAmbidextrous k A d) {V S : C} (hV : A V)
    (hS : A S) {W : C} (a : W ⊗ V ⟶ S) (b : S ⟶ W ⊗ V) :
    d V * endScalar k (Pivotal.leftPartialTrace W Wᘁ (a ≫ b)) = d S * endScalar k (b ≫ a) := by
  have hamb := h.ambidextrous hV (h.dual_mem hS) (Pivotal.bendPairLeft (Wᘁ : C) (Sᘁ : C) a b)
  have hr : Pivotal.rightPartialTrace (Sᘁ : C) ((Sᘁ : C)ᘁ : C)
      (Pivotal.bendPairLeft (Wᘁ : C) (Sᘁ : C) a b) = Pivotal.leftPartialTrace W Wᘁ (a ≫ b) := by
    rw [← Pivotal.rightPartialTrace_eq_of_matesAgree (Sᘁ : C) S ((Sᘁ : C)ᘁ : C)
      (matesAgree_id_rightDual S), Pivotal.rightPartialTrace_bendPairLeft]
  have hl : Pivotal.leftPartialTrace V Vᘁ (Pivotal.bendPairLeft (Wᘁ : C) (Sᘁ : C) a b) =
      endScalar k (b ≫ a) • 𝟙 (Sᘁ : C) := by
    rw [Pivotal.leftPartialTrace_bendPairLeft]
    have ha := matesAgree_of_matesAgree_id (A := W ⊗ V) (A' := (Vᘁ : C) ⊗ (Wᘁ : C)) (B := S)
      (B' := (Sᘁ : C)) (matesAgree_id_tensor_rightDual W V) (CenterInduction.matesAgree_id _ _) a
    dsimp only [Pivotal.MatesAgree] at ha
    rw [← ha, ← CenterInduction.rightMate_comp]
    conv_lhs => rw [← (h.simple hS).endScalar_smul_id_eq (b ≫ a)]
    rw [CenterInduction.rightMate_smul, CenterInduction.rightMate_id]
  rw [hr, (h.simple (h.dual_mem hS)).endScalar_eq hl, h.apply_dual hS] at hamb
  exact hamb

end ModifiedTrace
