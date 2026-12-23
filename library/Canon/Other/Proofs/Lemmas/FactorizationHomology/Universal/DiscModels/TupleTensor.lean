import Canon.Other.Proofs.FactorizationHomology.Balanced
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PermInduction
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DiscModels.CompactTuples
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The tensor product of a tuple

In a braided category the tensor product of finitely many objects, bracketed to the right, is a
functor of the tuple which is carried to itself by merging the first two entries, by putting the
unit first and by renumbering.

## Main definitions

* `Canon.DiscTuple.tensor`: the tensor product of a tuple;
* `Canon.DiscTuple.tensorMergeIso`, `Canon.DiscTuple.tensorAddUnitIso`,
  `Canon.DiscTuple.tensorRelabelIso`: the comparisons.

## Main results

* `Canon.DiscTuple.isFinitelyPresentable_tensor`: tensor products of compact objects are compact;
* `Canon.DiscTuple.isMulticocontinuous_tensor`: the tensor product preserves colimits in each
  variable.
-/

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace Canon.DiscTuple

universe v u

variable (A : Type u) [Category.{v} A] [MonoidalCategory A]

/-- The tensor product of a tuple, bracketed to the right. -/
def tensor : ∀ r, (Fin r → A) ⥤ A
  | 0 => (Functor.const _).obj (𝟙_ A)
  | r + 1 =>
    { obj := fun X => X 0 ⊗ (tensor r).obj (Fin.tail X)
      map := fun f => f 0 ⊗ₘ (Pi.comap (fun _ => A) Fin.succ ⋙ tensor r).map f
      map_id := fun X => by
        show 𝟙 (X 0) ⊗ₘ (Pi.comap (fun _ => A) Fin.succ ⋙ tensor r).map (𝟙 X) = _
        rw [CategoryTheory.Functor.map_id, MonoidalCategory.id_tensorHom_id]
        rfl
      map_comp := fun f g => by
        show (f 0 ≫ g 0) ⊗ₘ (Pi.comap (fun _ => A) Fin.succ ⋙ tensor r).map (f ≫ g) = _
        rw [Functor.map_comp]
        exact (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).symm }

variable {A}

/-- Merging the first two entries keeps the tensor product. -/
def tensorMergeIso (r : ℕ) : merge A r ⋙ tensor A (r + 1) ≅ tensor A (r + 2) :=
  NatIso.ofComponents (fun _ => α_ _ _ _) fun _ => associator_naturality _ _ _

/-- Putting the unit first keeps the tensor product. -/
def tensorAddUnitIso (r : ℕ) : addUnit A r ⋙ tensor A (r + 1) ≅ tensor A r :=
  NatIso.ofComponents (fun _ => λ_ _) fun f =>
    show (𝟙 (𝟙_ A) ⊗ₘ (tensor A r).map f) ≫ _ = _ by
      rw [id_tensorHom]; exact leftUnitor_naturality _

variable [BraidedCategory A]

/-- Exchanging the first two entries keeps the tensor product. -/
def tensorSwapIso (r : ℕ) : relabel A (swapFirst r) ⋙ tensor A (r + 2) ≅ tensor A (r + 2) :=
  NatIso.ofComponents
    (fun X => (α_ (X (Fin.succ 0)) (X 0) ((tensor A r).obj fun i => X i.succ.succ)).symm ≪≫
      whiskerRightIso (β_ _ _) _ ≪≫ α_ _ _ _)
    fun {X Y} f => by
      show (f (Fin.succ 0) ⊗ₘ f 0 ⊗ₘ (tensor A r).map fun i => f i.succ.succ) ≫
          ((α_ _ _ _).inv ≫ (β_ _ _).hom ▷ _ ≫ (α_ _ _ _).hom) =
        ((α_ _ _ _).inv ≫ (β_ _ _).hom ▷ _ ≫ (α_ _ _ _).hom) ≫
          (f 0 ⊗ₘ f (Fin.succ 0) ⊗ₘ (tensor A r).map fun i => f i.succ.succ)
      rw [associator_inv_naturality_assoc, ← MonoidalCategory.tensorHom_id,
        MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.comp_id,
        BraidedCategory.braiding_naturality]
      simp only [Category.assoc, ← associator_naturality, ← MonoidalCategory.tensorHom_id,
        MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.id_comp]

theorem nonempty_tensor_relabel (r : ℕ) (τ : Equiv.Perm (Fin r)) :
    Nonempty (relabel A τ ⋙ tensor A r ≅ tensor A r) := by
  refine perm_induction_fixFirst (P := fun r τ => Nonempty (relabel A τ ⋙ tensor A r ≅ tensor A r))
    (fun r => ⟨Iso.refl _⟩) (fun r a b ⟨φ⟩ ⟨ψ⟩ => ⟨?_⟩) (fun r a ⟨φ⟩ => ⟨?_⟩)
    (fun r => ⟨tensorSwapIso r⟩) r τ
  · exact (show relabel A (a * b) ⋙ tensor A r ≅ relabel A a ⋙ relabel A b ⋙ tensor A r from
      Iso.refl _) ≪≫ Functor.isoWhiskerLeft _ ψ ≪≫ φ
  · exact NatIso.ofComponents (fun X => whiskerLeftIso (X 0) (φ.app (Fin.tail X))) fun {X Y} f => by
      show (f 0 ⊗ₘ (tensor A r).map ((relabel A a).map fun i => f i.succ)) ≫ Y 0 ◁ φ.hom.app _ =
        X 0 ◁ φ.hom.app _ ≫ (f 0 ⊗ₘ (tensor A r).map fun i => f i.succ)
      simp only [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
        Category.id_comp, Category.comp_id]
      exact congrArg (fun g => f 0 ⊗ₘ g)
        (φ.hom.naturality (show Fin.tail X ⟶ Fin.tail Y from fun i => f i.succ))

/-- Renumbering keeps the tensor product. With no entries the comparison is the identity. -/
def tensorRelabelIso : ∀ (r : ℕ) (τ : Equiv.Perm (Fin r)), relabel A τ ⋙ tensor A r ≅ tensor A r
  | 0, _ => NatIso.ofComponents (fun _ => Iso.refl (𝟙_ A)) fun _ => rfl
  | r + 1, τ => (nonempty_tensor_relabel (r + 1) τ).some

section Compact

variable (hunit : IsFinitelyPresentable.{v} (𝟙_ A))
  (hcompact : ∀ X Y : A, IsFinitelyPresentable.{v} X → IsFinitelyPresentable.{v} Y →
    IsFinitelyPresentable.{v} (X ⊗ Y))

omit [BraidedCategory A] in
include hunit hcompact in
/-- Tensor products of compact objects are compact. -/
theorem isFinitelyPresentable_tensor :
    ∀ {r : ℕ} (X : Fin r → A), IsCompact X → IsFinitelyPresentable.{v} ((tensor A r).obj X)
  | 0, _, _ => hunit
  | _ + 1, _, hX => hcompact _ _ (hX 0) (isFinitelyPresentable_tensor _ fun i => hX i.succ)

end Compact

/-- The first entry varying, before a fixed tuple. -/
@[simps]
def consFunctor {r : ℕ} (P : Fin r → A) : A ⥤ (Fin (r + 1) → A) where
  obj a := Fin.cons a P
  map f := fun i => Fin.cases f (fun j => 𝟙 (P j)) i
  map_id a := by funext i; induction i using Fin.cases <;> rfl
  map_comp f g := by
    funext i
    induction i using Fin.cases with
    | zero => rfl
    | succ i => exact (Category.comp_id _).symm

omit [BraidedCategory A] in
/-- Tensoring after a varying first entry is tensoring on the right. -/
def consFunctorTensorIso {r : ℕ} (P : Fin r → A) :
    consFunctor P ⋙ tensor A (r + 1) ≅ tensorRight ((tensor A r).obj P) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    show f ⊗ₘ (tensor A r).map (𝟙 P) = _
    rw [CategoryTheory.Functor.map_id, tensorHom_id]
    rfl

/-- A fixed first entry, before a varying tuple. -/
@[simps]
def consTail (a : A) (r : ℕ) : (Fin r → A) ⥤ (Fin (r + 1) → A) where
  obj P := Fin.cons a P
  map f := fun i => Fin.cases (𝟙 a) f i
  map_id P := by funext i; induction i using Fin.cases <;> rfl
  map_comp f g := by
    funext i
    induction i using Fin.cases with
    | zero => exact (Category.comp_id _).symm
    | succ i => rfl

omit [BraidedCategory A] in
/-- Tensoring before a varying tuple is tensoring on the left. -/
def consTailTensorIso (a : A) (r : ℕ) :
    consTail a r ⋙ tensor A (r + 1) ≅ tensor A r ⋙ tensorLeft a :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact MonoidalCategory.id_tensorHom _ _

section Variable

variable {r : ℕ} (X : Fin (r + 1) → A)

omit [BraidedCategory A] in
/-- The first entry varying. -/
def updateZeroTensorIso :
    update X 0 ⋙ tensor A (r + 1) ≅ tensorRight ((tensor A r).obj (Fin.tail X)) :=
  Functor.isoWhiskerRight (NatIso.ofComponents
    (F := update X 0) (G := consFunctor (Fin.tail X))
    (fun a => Pi.isoMk fun i => eqToIso (by
      induction i using Fin.cases <;> simp [update, Fin.tail]))
    fun {a b} f => by
      funext i
      induction i using Fin.cases with
      | zero =>
        change _ = _ ≫ f
        simp [update]
        erw [eqToHom_trans, eqToHom_refl, Category.comp_id]
        · rfl
        · simp
      | succ i =>
        change _ = _ ≫ 𝟙 (Fin.tail X i)
        simp [update]
        erw [eqToHom_trans]
        rfl) _ ≪≫
    consFunctorTensorIso _

omit [BraidedCategory A] in
/-- A later entry varying. -/
def updateSuccTensorIso (i : Fin r) :
    update X i.succ ⋙ tensor A (r + 1) ≅
      (update (Fin.tail X) i ⋙ tensor A r) ⋙ tensorLeft (X 0) :=
  Functor.isoWhiskerRight (NatIso.ofComponents
    (F := update X i.succ) (G := update (Fin.tail X) i ⋙ consTail (X 0) r)
    (fun a => Pi.isoMk fun j => eqToIso (by
      induction j using Fin.cases with
      | zero => simp [update, (Fin.succ_ne_zero i).symm]
      | succ j =>
        rcases eq_or_ne j i with rfl | h
        · simp [update]
        · simp [update, h, Fin.tail]))
    fun {a b} f => by
      funext j
      induction j using Fin.cases with
      | zero =>
        change _ = _ ≫ 𝟙 (X 0)
        simp [update, (Fin.succ_ne_zero i).symm]
        erw [eqToHom_trans]
        rfl
      | succ j =>
        change _ = _ ≫ (update (Fin.tail X) i).map f j
        rcases eq_or_ne j i with rfl | h
        · simp [update]
          erw [eqToHom_trans, eqToHom_trans_assoc]
          all_goals first | rfl | simp
        · simp [update, h]
          erw [eqToHom_trans, eqToHom_trans]
          all_goals first | rfl | simp [h, Fin.tail]) _ ≪≫
    Functor.isoWhiskerLeft (update (Fin.tail X) i) (consTailTensorIso (X 0) r)

end Variable

variable [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)]

/-- The tensor product preserves colimits in each variable. -/
theorem isMulticocontinuous_tensor : ∀ r, IsMulticocontinuous (tensor A r)
  | 0, _, i => i.elim0
  | r + 1, X, i => by
    induction i using Fin.cases with
    | zero =>
      have : PreservesColimitsOfSize.{v, v} (tensorRight ((tensor A r).obj (Fin.tail X))) :=
        preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight _)
      exact preservesColimits_of_natIso (updateZeroTensorIso X).symm
    | succ i =>
      have := isMulticocontinuous_tensor r (Fin.tail X) i
      exact preservesColimits_of_natIso (updateSuccTensorIso X i).symm

section Linear

universe w

variable (k : Type w) [CommRing k] [Preadditive A] [Linear k A] [MonoidalPreadditive A]
  [MonoidalLinear k A]

omit [BraidedCategory A] [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)] in
/-- The tensor product is additive in each variable. -/
theorem additive_tensor : ∀ {r} (X : Fin r → A) (i : Fin r), (update X i ⋙ tensor A r).Additive
  | 0, _, i => i.elim0
  | r + 1, X, i => by
    induction i using Fin.cases with
    | zero => exact Functor.additive_of_iso (updateZeroTensorIso X).symm
    | succ i =>
      have := additive_tensor (Fin.tail X) i
      exact Functor.additive_of_iso (updateSuccTensorIso X i).symm

omit [BraidedCategory A] [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)] in
/-- The tensor product is linear in each variable. -/
theorem linear_tensor : ∀ {r} (X : Fin r → A) (i : Fin r),
    haveI := additive_tensor X i
    (update X i ⋙ tensor A r).Linear k
  | 0, _, i => i.elim0
  | r + 1, X, i => by
    induction i using Fin.cases with
    | zero => exact Functor.linear_of_iso k (updateZeroTensorIso X).symm
    | succ i =>
      have := additive_tensor (Fin.tail X) i
      have := linear_tensor (Fin.tail X) i
      exact Functor.linear_of_iso k (updateSuccTensorIso X i).symm

end Linear

end Canon.DiscTuple

end
