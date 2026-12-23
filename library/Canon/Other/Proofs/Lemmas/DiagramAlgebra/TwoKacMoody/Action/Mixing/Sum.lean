import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Mixing.Blocks
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# The sum of two mixed actions

In a category with binary biproducts two mixed actions have a sum. Its functors are the sums of
theirs, its dots, units and counits are diagonal and its crossings are the matrices made of the
crossings of the two actions and the mixed ones.

## Main definitions

* `Canon.TwoKacMoody.Action.sum`: the sum.
* `Canon.TwoKacMoody.Action.sumBlocks`: it is a sum in the sense of `Blocks`.
-/

noncomputable section

open CategoryTheory Limits

namespace Canon.TwoKacMoody.Action

open SignedIndex

universe u v w z

variable {k : Type z} [CommRing k] {D : Type v} [Category.{w} D] [Preadditive D] [Linear k D]

variable [HasBinaryBiproducts D]

/-- The sum of two endofunctors. -/
abbrev sumFunctor (F G : D ⥤ D) : D ⥤ D where
  obj M := F.obj M ⊞ G.obj M
  map f := biprod.map (F.map f) (G.map f)
  map_id M := by apply biprod.hom_ext <;> simp
  map_comp f g := by apply biprod.hom_ext <;> simp

instance (F G : D ⥤ D) [F.Additive] [G.Additive] : (sumFunctor F G).Additive where
  map_add {X Y f g} := by apply biprod.hom_ext <;> simp

instance (F G : D ⥤ D) [F.Additive] [G.Additive] [F.Linear k] [G.Linear k] :
    (sumFunctor F G).Linear k where
  map_smul f r := by apply biprod.hom_ext <;> simp [Functor.map_smul]

/-- The inclusion of the first summand. -/
@[simps]
def sumInl (F G : D ⥤ D) : F ⟶ sumFunctor F G where
  app _ := biprod.inl
  naturality _ _ f := by simp

/-- The inclusion of the second summand. -/
@[simps]
def sumInr (F G : D ⥤ D) : G ⟶ sumFunctor F G where
  app _ := biprod.inr
  naturality _ _ f := by simp

/-- The projection to the first summand. -/
@[simps]
def sumFst (F G : D ⥤ D) : sumFunctor F G ⟶ F where
  app _ := biprod.fst
  naturality _ _ f := by simp

/-- The projection to the second summand. -/
@[simps]
def sumSnd (F G : D ⥤ D) : sumFunctor F G ⟶ G where
  app _ := biprod.snd
  naturality _ _ f := by simp

variable {I : Type u} {A B : Action k D I} (X : MixedCrossings A B)

/-- The crossing that keeps a strand of each action in its place, for equal colours. -/
def stayPart (i j : I) :
    sumFunctor (A.G (pos j)) (B.G (pos j)) ⋙ sumFunctor (A.G (pos i)) (B.G (pos i)) ⟶
      sumFunctor (A.G (pos i)) (B.G (pos i)) ⋙ sumFunctor (A.G (pos j)) (B.G (pos j)) :=
  open scoped Classical in
  if h : i = j then by
    subst h
    exact (sumSnd _ _ ◫ sumFst _ _) ≫ X.stay₁₂ i ≫ (sumInr _ _ ◫ sumInl _ _) +
      (sumFst _ _ ◫ sumSnd _ _) ≫ X.stay₂₁ i ≫ (sumInl _ _ ◫ sumInr _ _)
  else 0

lemma stayPart_self (i : I) :
    stayPart X i i = (sumSnd _ _ ◫ sumFst _ _) ≫ X.stay₁₂ i ≫ (sumInr _ _ ◫ sumInl _ _) +
      (sumFst _ _ ◫ sumSnd _ _) ≫ X.stay₂₁ i ≫ (sumInl _ _ ◫ sumInr _ _) := by
  simp [stayPart]

lemma stayPart_of_ne {i j : I} (h : i ≠ j) : stayPart X i j = 0 := by
  rw [stayPart, dif_neg h]

/-- The sum of two mixed actions. -/
def sum : Action k D I where
  G s := sumFunctor (A.G s) (B.G s)
  additive _ := inferInstance
  linear _ := inferInstance
  dot i := sumFst _ _ ≫ A.dot i ≫ sumInl _ _ + sumSnd _ _ ≫ B.dot i ≫ sumInr _ _
  cross i j := (sumFst _ _ ◫ sumFst _ _) ≫ A.cross i j ≫ (sumInl _ _ ◫ sumInl _ _) +
    (sumSnd _ _ ◫ sumSnd _ _) ≫ B.cross i j ≫ (sumInr _ _ ◫ sumInr _ _) +
    (sumSnd _ _ ◫ sumFst _ _) ≫ X.swap₁₂ i j ≫ (sumInl _ _ ◫ sumInr _ _) +
    (sumFst _ _ ◫ sumSnd _ _) ≫ X.swap₂₁ i j ≫ (sumInr _ _ ◫ sumInl _ _) + stayPart X i j
  unit i := A.unit i ≫ (sumInl _ _ ◫ sumInl _ _) + B.unit i ≫ (sumInr _ _ ◫ sumInr _ _)
  counit i := (sumFst _ _ ◫ sumFst _ _) ≫ A.counit i + (sumSnd _ _ ◫ sumSnd _ _) ≫ B.counit i

section blocks

variable (s t : SignedIndex I) (M : D)

/-- Inclusions of blocks followed by projections. -/
lemma block_cases :
    blockIn₂ (sumInl (A.G s) (B.G s)) (sumInl (A.G t) (B.G t)) M ≫
        blockIn₂ (sumFst (A.G s) (B.G s)) (sumFst (A.G t) (B.G t)) M = 𝟙 _ ∧
    blockIn₂ (sumInr (A.G s) (B.G s)) (sumInr (A.G t) (B.G t)) M ≫
        blockIn₂ (sumSnd (A.G s) (B.G s)) (sumSnd (A.G t) (B.G t)) M = 𝟙 _ ∧
    blockIn₂ (sumInl (A.G s) (B.G s)) (sumInr (A.G t) (B.G t)) M ≫
        blockIn₂ (sumFst (A.G s) (B.G s)) (sumSnd (A.G t) (B.G t)) M = 𝟙 _ ∧
    blockIn₂ (sumInr (A.G s) (B.G s)) (sumInl (A.G t) (B.G t)) M ≫
        blockIn₂ (sumSnd (A.G s) (B.G s)) (sumFst (A.G t) (B.G t)) M = 𝟙 _ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [blockIn₂_comp] <;> simp [blockIn₂]

@[reassoc]
lemma inl_fst_block {G' G'' : D ⥤ D} (b : G' ⟶ sumFunctor (A.G t) (B.G t))
    (b' : sumFunctor (A.G t) (B.G t) ⟶ G'') :
    blockIn₂ (sumInl (A.G s) (B.G s)) b M ≫ blockIn₂ (sumSnd (A.G s) (B.G s)) b' M = 0 := by
  rw [blockIn₂_comp]
  exact blockIn₂_eq_zero_left (fun N => biprod.inl_snd) _ M

@[reassoc]
lemma inr_fst_block {G' G'' : D ⥤ D} (b : G' ⟶ sumFunctor (A.G t) (B.G t))
    (b' : sumFunctor (A.G t) (B.G t) ⟶ G'') :
    blockIn₂ (sumInr (A.G s) (B.G s)) b M ≫ blockIn₂ (sumFst (A.G s) (B.G s)) b' M = 0 := by
  rw [blockIn₂_comp]
  exact blockIn₂_eq_zero_left (fun N => biprod.inr_fst) _ M

@[reassoc]
lemma inl_block_inl_snd :
    blockIn₂ (sumInl (A.G s) (B.G s)) (sumInl (A.G t) (B.G t)) M ≫
      blockIn₂ (sumFst (A.G s) (B.G s)) (sumSnd (A.G t) (B.G t)) M = 0 := by
  rw [blockIn₂_comp, sumInl, sumFst]
  exact blockIn₂_eq_zero_right _ biprod.inl_snd

@[reassoc]
lemma inl_block_inr_fst :
    blockIn₂ (sumInl (A.G s) (B.G s)) (sumInr (A.G t) (B.G t)) M ≫
      blockIn₂ (sumFst (A.G s) (B.G s)) (sumFst (A.G t) (B.G t)) M = 0 := by
  rw [blockIn₂_comp]
  exact blockIn₂_eq_zero_right _ biprod.inr_fst

@[reassoc]
lemma inr_block_inl_snd :
    blockIn₂ (sumInr (A.G s) (B.G s)) (sumInl (A.G t) (B.G t)) M ≫
      blockIn₂ (sumSnd (A.G s) (B.G s)) (sumSnd (A.G t) (B.G t)) M = 0 := by
  rw [blockIn₂_comp]
  exact blockIn₂_eq_zero_right _ biprod.inl_snd

@[reassoc]
lemma inr_block_inr_fst :
    blockIn₂ (sumInr (A.G s) (B.G s)) (sumInr (A.G t) (B.G t)) M ≫
      blockIn₂ (sumSnd (A.G s) (B.G s)) (sumFst (A.G t) (B.G t)) M = 0 := by
  rw [blockIn₂_comp]
  exact blockIn₂_eq_zero_right _ biprod.inr_fst

end blocks

/-- The sum is a sum of the two actions in blocks. -/
def sumBlocks : Blocks X (sum X) where
  incl₁ _ := sumInl _ _
  incl₂ _ := sumInr _ _
  proj₁ _ := sumFst _ _
  proj₂ _ := sumSnd _ _
  incl_proj₁₁ _ := by ext M; exact biprod.inl_fst
  incl_proj₂₂ _ := by ext M; exact biprod.inr_snd
  incl_proj₁₂ _ _ := biprod.inl_snd
  incl_proj₂₁ _ _ := biprod.inr_fst
  total _ _ := biprod.total
  dot₁ i M := by simp [sum]
  dot₂ i M := by simp [sum]
  cross₁₁ i j M := by
    have hstay : blockIn₂ (sumInl (A.G (pos i)) (B.G (pos i))) (sumInl (A.G (pos j)) (B.G (pos j)))
        M ≫ (stayPart X i j).app M = 0 := by
      rcases eq_or_ne i j with rfl | h
      · simp only [stayPart_self, NatTrans.app_add, NatTrans.comp_app, hcomp_app_eq_blockIn₂,
          Preadditive.comp_add, inl_fst_block_assoc, inl_block_inl_snd_assoc, zero_comp, add_zero]
      · simp [stayPart_of_ne X h]
    simp only [sum, crossApp, NatTrans.app_add, NatTrans.comp_app, hcomp_app_eq_blockIn₂,
      Preadditive.comp_add, hstay, inl_fst_block_assoc, inl_block_inl_snd_assoc, zero_comp,
      add_zero, reassoc_of% (block_cases (A := A) (B := B) (pos i) (pos j) M).1]
  cross₂₂ i j M := by
    have hstay : blockIn₂ (sumInr (A.G (pos i)) (B.G (pos i))) (sumInr (A.G (pos j)) (B.G (pos j)))
        M ≫ (stayPart X i j).app M = 0 := by
      rcases eq_or_ne i j with rfl | h
      · simp only [stayPart_self, NatTrans.app_add, NatTrans.comp_app, hcomp_app_eq_blockIn₂,
          Preadditive.comp_add, inr_fst_block_assoc, inr_block_inr_fst_assoc, zero_comp, add_zero]
      · simp [stayPart_of_ne X h]
    simp only [sum, crossApp, NatTrans.app_add, NatTrans.comp_app, hcomp_app_eq_blockIn₂,
      Preadditive.comp_add, hstay, inr_fst_block_assoc, inr_block_inr_fst_assoc, zero_comp,
      add_zero, zero_add, reassoc_of% (block_cases (A := A) (B := B) (pos i) (pos j) M).2.1]
  cross₁₂_of_ne i j h M := by
    simp only [sum, crossApp, stayPart_of_ne X h, NatTrans.app_add, NatTrans.comp_app,
      hcomp_app_eq_blockIn₂, Preadditive.comp_add, inl_fst_block_assoc,
      inl_block_inr_fst_assoc, zero_comp, add_zero, zero_add,
      reassoc_of% (block_cases (A := A) (B := B) (pos i) (pos j) M).2.2.1]
  cross₂₁_of_ne i j h M := by
    simp only [sum, crossApp, stayPart_of_ne X h, NatTrans.app_add, NatTrans.comp_app,
      hcomp_app_eq_blockIn₂, Preadditive.comp_add, inr_fst_block_assoc,
      inr_block_inl_snd_assoc, zero_comp, add_zero, zero_add,
      reassoc_of% (block_cases (A := A) (B := B) (pos i) (pos j) M).2.2.2]
  cross₁₂_self i M := by
    simp only [sum, crossApp, stayPart_self, NatTrans.app_add, NatTrans.comp_app,
      hcomp_app_eq_blockIn₂, Preadditive.comp_add, inl_fst_block_assoc, inl_block_inr_fst_assoc,
      zero_comp, add_zero, zero_add,
      reassoc_of% (block_cases (A := A) (B := B) (pos i) (pos i) M).2.2.1]
    exact add_comm _ _
  cross₂₁_self i M := by
    simp only [sum, crossApp, stayPart_self, NatTrans.app_add, NatTrans.comp_app,
      hcomp_app_eq_blockIn₂, Preadditive.comp_add, inr_fst_block_assoc, inr_block_inl_snd_assoc,
      zero_comp, add_zero, zero_add,
      reassoc_of% (block_cases (A := A) (B := B) (pos i) (pos i) M).2.2.2]
    exact add_comm _ _
  unit_eq i M := by
    simp only [sum, unitApp, NatTrans.app_add, NatTrans.comp_app, hcomp_app_eq_blockIn₂]
    rfl
  counit₁₁ i M := by
    simp only [sum, counitApp, NatTrans.app_add, NatTrans.comp_app, hcomp_app_eq_blockIn₂,
      Preadditive.comp_add, inl_fst_block_assoc, zero_comp, add_zero,
      reassoc_of% (block_cases (A := A) (B := B) (pos i) (neg i) M).1]
  counit₂₂ i M := by
    simp only [sum, counitApp, NatTrans.app_add, NatTrans.comp_app, hcomp_app_eq_blockIn₂,
      Preadditive.comp_add, inr_fst_block_assoc, zero_comp, zero_add,
      reassoc_of% (block_cases (A := A) (B := B) (pos i) (neg i) M).2.1]
  counit₁₂ i M := by
    simp only [sum, counitApp, NatTrans.app_add, NatTrans.comp_app, hcomp_app_eq_blockIn₂,
      Preadditive.comp_add, inl_fst_block_assoc, inl_block_inr_fst_assoc, zero_comp, add_zero]
  counit₂₁ i M := by
    simp only [sum, counitApp, NatTrans.app_add, NatTrans.comp_app, hcomp_app_eq_blockIn₂,
      Preadditive.comp_add, inr_fst_block_assoc, inr_block_inl_snd_assoc, zero_comp, add_zero]

end Canon.TwoKacMoody.Action

end
