import Canon.Other.Proofs.Lemmas.Category.Mat.Linear
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# The additive completion of a monoidal category

Formal direct sums in a preadditive monoidal category are tensored summand by summand, and
matrices by their Kronecker product. The structure maps are the matrices of those of the category,
placed along the bijections of index sets.
-/

noncomputable section

universe v u

namespace CategoryTheory.Mat_

open Limits MonoidalCategory

variable {C : Type u} [Category.{v} C] [Preadditive C]

section Reindex

variable {M N K : Mat_ C}

open scoped Classical in
/-- The matrix with one entry `φ i` in row `i`, in the column `e i`. -/
def reindex (e : M.ι ≃ N.ι) (φ : ∀ i, M.X i ⟶ N.X (e i)) : M ⟶ N :=
  fun i j => if h : e i = j then φ i ≫ eqToHom (congrArg N.X h) else 0

theorem reindex_self (e : M.ι ≃ N.ι) (φ : ∀ i, M.X i ⟶ N.X (e i)) (i : M.ι) :
    reindex e φ i (e i) = φ i := by
  simp [reindex]

theorem reindex_of_ne (e : M.ι ≃ N.ι) (φ : ∀ i, M.X i ⟶ N.X (e i)) {i : M.ι} {j : N.ι}
    (h : e i ≠ j) : reindex e φ i j = 0 :=
  dif_neg h

theorem reindex_comp_apply (e : M.ι ≃ N.ι) (φ : ∀ i, M.X i ⟶ N.X (e i)) (f : N ⟶ K)
    (i : M.ι) (k : K.ι) : (reindex e φ ≫ f) i k = φ i ≫ f (e i) k :=
  (comp_apply _ f i k).trans <| (Finset.sum_eq_single (e i)
    (fun z _ hz => by rw [reindex_of_ne e φ (Ne.symm hz), zero_comp])
    fun h => absurd (Finset.mem_univ _) h).trans (by rw [reindex_self])

theorem comp_reindex_apply (e : M.ι ≃ N.ι) (φ : ∀ i, M.X i ⟶ N.X (e i)) (f : K ⟶ M)
    (k : K.ι) (i : M.ι) : (f ≫ reindex e φ) k (e i) = f k i ≫ φ i :=
  (comp_apply f _ k (e i)).trans <| (Finset.sum_eq_single i
    (fun z _ hz => by rw [reindex_of_ne e φ (e.injective.ne hz), comp_zero])
    fun h => absurd (Finset.mem_univ _) h).trans (by rw [reindex_self])

theorem reindex_congr {e e' : M.ι ≃ N.ι} {φ : ∀ i, M.X i ⟶ N.X (e i)}
    {φ' : ∀ i, M.X i ⟶ N.X (e' i)} (he : ∀ i, e i = e' i)
    (hφ : ∀ i, φ i ≫ eqToHom (congrArg N.X (he i)) = φ' i) : reindex e φ = reindex e' φ' := by
  obtain rfl : e = e' := Equiv.ext he
  exact congrArg (reindex e) (funext fun i => by simpa using hφ i)

theorem reindex_refl (M : Mat_ C) :
    reindex (Equiv.refl M.ι) (fun i => 𝟙 (M.X i)) = 𝟙 M := by
  refine hom_ext _ _ fun i j => ?_
  by_cases h : i = j
  · subst h
    exact (reindex_self (Equiv.refl M.ι) _ i).trans (id_apply_self M i).symm
  · exact (reindex_of_ne (Equiv.refl M.ι) _ h).trans (id_apply_of_ne M i j h).symm

theorem reindex_trans (e : M.ι ≃ N.ι) (φ : ∀ i, M.X i ⟶ N.X (e i)) (e' : N.ι ≃ K.ι)
    (ψ : ∀ j, N.X j ⟶ K.X (e' j)) :
    reindex e φ ≫ reindex e' ψ = reindex (e.trans e') fun i => φ i ≫ ψ (e i) := by
  refine hom_ext _ _ fun i k => ?_
  obtain ⟨j, rfl⟩ := e'.surjective k
  rw [comp_reindex_apply]
  by_cases h : e i = j
  · subst h
    exact (congrArg (· ≫ ψ (e i)) (reindex_self e φ i)).trans
      (reindex_self (e.trans e') (fun i => φ i ≫ ψ (e i)) i).symm
  · rw [reindex_of_ne e φ h, zero_comp, reindex_of_ne (e.trans e') _ fun h' => h (e'.injective h')]

/-- A bijection of the index sets and isomorphisms of the summands give an isomorphism. -/
def reindexIso (e : M.ι ≃ N.ι) (φ : ∀ i, M.X i ≅ N.X (e i)) : M ≅ N where
  hom := reindex e fun i => (φ i).hom
  inv := reindex e.symm fun j =>
    eqToHom (congrArg N.X (e.apply_symm_apply j).symm) ≫ (φ (e.symm j)).inv
  hom_inv_id := by
    rw [reindex_trans, ← reindex_refl]
    refine reindex_congr (fun i => e.symm_apply_apply i) fun i => ?_
    have key : ∀ k (h : k = i), ((φ i).hom ≫ eqToHom (congrArg N.X (congrArg e h).symm) ≫
        (φ k).inv) ≫ eqToHom (congrArg M.X h) = 𝟙 (M.X i) := by
      rintro k rfl; simp
    exact key _ (e.symm_apply_apply i)
  inv_hom_id := by
    rw [reindex_trans, ← reindex_refl]
    refine reindex_congr (fun j => e.apply_symm_apply j) fun j => ?_
    have key : ∀ k (h : e k = j), ((eqToHom (congrArg N.X h.symm) ≫ (φ k).inv) ≫ (φ k).hom) ≫
        eqToHom (congrArg N.X h) = 𝟙 (N.X j) := fun k h => by simp
    exact key _ (e.apply_symm_apply j)

end Reindex

variable [MonoidalCategory C] [MonoidalPreadditive C]

/-- The formal direct sum of the tensor products of the summands. -/
abbrev tensor (M N : Mat_ C) : Mat_ C :=
  { ι := M.ι × N.ι, X := fun p => M.X p.1 ⊗ N.X p.2 }

/-- The tensor unit, as one summand. -/
abbrev tensorUnit : Mat_ C :=
  { ι := PUnit, X := fun _ => 𝟙_ C }

/-- The Kronecker product of two matrices. -/
def kronecker {M M' N N' : Mat_ C} (f : M ⟶ M') (g : N ⟶ N') : tensor M N ⟶ tensor M' N' :=
  fun p q => f p.1 q.1 ⊗ₘ g p.2 q.2

theorem kronecker_reindex {M M' N N' : Mat_ C} (e : M.ι ≃ M'.ι) (φ : ∀ i, M.X i ⟶ M'.X (e i))
    (e' : N.ι ≃ N'.ι) (ψ : ∀ i, N.X i ⟶ N'.X (e' i)) :
    kronecker (reindex e φ) (reindex e' ψ) =
      reindex (M := tensor M N) (N := tensor M' N') (e.prodCongr e') fun p => φ p.1 ⊗ₘ ψ p.2 := by
  refine hom_ext _ _ fun p q => ?_
  obtain ⟨r, rfl⟩ := (e.prodCongr e').surjective q
  show reindex e φ p.1 (e r.1) ⊗ₘ reindex e' ψ p.2 (e' r.2) = _
  by_cases h : p = r
  · subst h
    exact (congrArg₂ (· ⊗ₘ ·) (reindex_self e φ p.1) (reindex_self e' ψ p.2)).trans
      (reindex_self (M := tensor M N) (N := tensor M' N') (e.prodCongr e')
        (fun p => φ p.1 ⊗ₘ ψ p.2) p).symm
  · refine Eq.trans ?_ (reindex_of_ne (M := tensor M N) (N := tensor M' N') (e.prodCongr e')
      (fun p => φ p.1 ⊗ₘ ψ p.2) fun h' => h ((e.prodCongr e').injective h')).symm
    by_cases h1 : p.1 = r.1
    · rw [reindex_of_ne e' ψ (e'.injective.ne fun h2 => h (Prod.ext h1 h2))]
      exact MonoidalPreadditive.tensor_zero _
    · rw [reindex_of_ne e φ (e.injective.ne h1)]
      exact MonoidalPreadditive.zero_tensor _

theorem kronecker_id (M N : Mat_ C) : kronecker (𝟙 M) (𝟙 N) = 𝟙 (tensor M N) := by
  refine (congrArg₂ kronecker (reindex_refl M).symm (reindex_refl N).symm).trans
    ((kronecker_reindex (Equiv.refl M.ι) _ (Equiv.refl N.ι) _).trans
      (Eq.trans ?_ (reindex_refl (tensor M N))))
  exact reindex_congr (fun _ => rfl) fun p => (Category.comp_id _).trans (id_tensorHom_id _ _)

theorem kronecker_reindex_id {M M' : Mat_ C} (e : M.ι ≃ M'.ι) (φ : ∀ i, M.X i ⟶ M'.X (e i))
    (N : Mat_ C) : kronecker (reindex e φ) (𝟙 N) =
      reindex (M := tensor M N) (N := tensor M' N) (e.prodCongr (Equiv.refl N.ι))
        fun p => φ p.1 ⊗ₘ 𝟙 (N.X p.2) :=
  (congrArg (kronecker _) (reindex_refl N).symm).trans
    (kronecker_reindex e φ (Equiv.refl N.ι) fun i => 𝟙 (N.X i))

theorem kronecker_id_reindex (M : Mat_ C) {N N' : Mat_ C} (e : N.ι ≃ N'.ι)
    (ψ : ∀ i, N.X i ⟶ N'.X (e i)) : kronecker (𝟙 M) (reindex e ψ) =
      reindex (M := tensor M N) (N := tensor M N') ((Equiv.refl M.ι).prodCongr e)
        fun p => 𝟙 (M.X p.1) ⊗ₘ ψ p.2 :=
  (congrArg (fun f => kronecker f _) (reindex_refl M).symm).trans
    (kronecker_reindex (Equiv.refl M.ι) (fun i => 𝟙 (M.X i)) e ψ)

theorem kronecker_comp {M M' M'' N N' N'' : Mat_ C} (f : M ⟶ M') (f' : M' ⟶ M'') (g : N ⟶ N')
    (g' : N' ⟶ N'') : kronecker (f ≫ f') (g ≫ g') = kronecker f g ≫ kronecker f' g' := by
  refine hom_ext _ _ fun p q => ?_
  show (f ≫ f') p.1 q.1 ⊗ₘ (g ≫ g') p.2 q.2 = _
  rw [comp_apply, comp_apply, sum_tensor]
  refine ((Finset.sum_congr rfl fun j _ => tensor_sum _ _ _).trans ?_).trans
    ((Fintype.sum_prod_type _).symm.trans
      (comp_apply (kronecker f g) (kronecker f' g') p q).symm)
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    (tensorHom_comp_tensorHom _ _ _ _).symm

/-- Re-bracketing of formal direct sums: re-bracketing of the index pairs and of the summands. -/
def associatorIso (M N K : Mat_ C) : tensor (tensor M N) K ≅ tensor M (tensor N K) :=
  reindexIso (M := tensor (tensor M N) K) (N := tensor M (tensor N K))
    (Equiv.prodAssoc M.ι N.ι K.ι) fun p => α_ (M.X p.1.1) (N.X p.1.2) (K.X p.2)

/-- The left unit law of formal direct sums. -/
def leftUnitorIso (M : Mat_ C) : tensor tensorUnit M ≅ M :=
  reindexIso (M := tensor tensorUnit M) (Equiv.punitProd M.ι) fun p => λ_ (M.X p.2)

/-- The right unit law of formal direct sums. -/
def rightUnitorIso (M : Mat_ C) : tensor M tensorUnit ≅ M :=
  reindexIso (M := tensor M tensorUnit) (Equiv.prodPUnit M.ι) fun p => ρ_ (M.X p.1)

theorem pentagon' (W X Y Z : Mat_ C) :
    kronecker (associatorIso W X Y).hom (𝟙 Z) ≫ (associatorIso W (tensor X Y) Z).hom ≫
        kronecker (𝟙 W) (associatorIso X Y Z).hom =
      (associatorIso (tensor W X) Y Z).hom ≫ (associatorIso W X (tensor Y Z)).hom := by
  dsimp only [associatorIso, reindexIso]
  rw [kronecker_reindex_id, kronecker_id_reindex]
  erw [reindex_trans, reindex_trans, reindex_trans]
  refine reindex_congr (fun _ => rfl) fun p => (Category.comp_id _).trans ?_
  exact (by simp : ((α_ (W.X p.1.1.1) (X.X p.1.1.2) (Y.X p.1.2)).hom ⊗ₘ 𝟙 (Z.X p.2)) ≫
    (α_ _ _ _).hom ≫ (𝟙 _ ⊗ₘ (α_ _ _ _).hom) = (α_ _ _ _).hom ≫ (α_ _ _ _).hom)

theorem triangle' (X Y : Mat_ C) :
    (associatorIso X tensorUnit Y).hom ≫ kronecker (𝟙 X) (leftUnitorIso Y).hom =
      kronecker (rightUnitorIso X).hom (𝟙 Y) := by
  dsimp only [associatorIso, leftUnitorIso, rightUnitorIso, reindexIso]
  rw [kronecker_reindex_id, kronecker_id_reindex]
  erw [reindex_trans]
  refine reindex_congr (fun _ => rfl) fun p => (Category.comp_id _).trans ?_
  exact (by simp : (α_ (X.X p.1.1) (𝟙_ C) (Y.X p.2)).hom ≫ (𝟙 _ ⊗ₘ (λ_ _).hom) =
    (ρ_ _).hom ⊗ₘ 𝟙 _)

/-- The monoidal structure on the additive completion: summands are tensored pairwise. -/
@[instance_reducible]
def monoidalStruct : MonoidalCategoryStruct (Mat_ C) where
  tensorObj := tensor
  whiskerLeft M _ _ g := kronecker (𝟙 M) g
  whiskerRight f N := kronecker f (𝟙 N)
  tensorHom f g := kronecker f g
  tensorUnit := tensorUnit
  associator := associatorIso
  leftUnitor := leftUnitorIso
  rightUnitor := rightUnitorIso

/-- The monoidal structure on the additive completion of a monoidal preadditive category; use it
as a local instance. -/
@[instance_reducible]
def monoidal : MonoidalCategory (Mat_ C) :=
  letI := monoidalStruct (C := C)
  .ofTensorHom
    (id_tensorHom_id := kronecker_id)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => (kronecker_comp f₁ g₁ f₂ g₂).symm)
    (associator_naturality := fun {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ => hom_ext _ _ fun p q => by
      obtain ⟨r, rfl⟩ := (Equiv.prodAssoc Y₁.ι Y₂.ι Y₃.ι).surjective q
      refine (comp_reindex_apply (M := tensor (tensor Y₁ Y₂) Y₃) (N := tensor Y₁ (tensor Y₂ Y₃))
        (Equiv.prodAssoc Y₁.ι Y₂.ι Y₃.ι) _ (kronecker (kronecker f₁ f₂) f₃) p r).trans ?_
      refine Eq.trans ?_ (reindex_comp_apply (M := tensor (tensor X₁ X₂) X₃)
        (N := tensor X₁ (tensor X₂ X₃)) (Equiv.prodAssoc X₁.ι X₂.ι X₃.ι) _
        (kronecker f₁ (kronecker f₂ f₃)) p (Equiv.prodAssoc Y₁.ι Y₂.ι Y₃.ι r)).symm
      exact associator_naturality _ _ _)
    (leftUnitor_naturality := fun {X Y} f => hom_ext _ _ fun p k => by
      obtain ⟨r, rfl⟩ := (Equiv.punitProd Y.ι).surjective k
      refine (comp_reindex_apply (M := tensor tensorUnit Y) (Equiv.punitProd Y.ι) _
        (kronecker (𝟙 tensorUnit) f) p r).trans ?_
      refine Eq.trans ?_ (reindex_comp_apply (M := tensor tensorUnit X) (Equiv.punitProd X.ι) _
        f p (Equiv.punitProd Y.ι r)).symm
      exact (congrArg (fun z => (z ⊗ₘ f p.2 r.2) ≫ (λ_ (Y.X r.2)).hom)
        (id_apply_self (tensorUnit (C := C)) PUnit.unit)).trans
          ((congrArg (· ≫ _) (id_tensorHom _ _)).trans (leftUnitor_naturality _)))
    (rightUnitor_naturality := fun {X Y} f => hom_ext _ _ fun p k => by
      obtain ⟨r, rfl⟩ := (Equiv.prodPUnit Y.ι).surjective k
      refine (comp_reindex_apply (M := tensor Y tensorUnit) (Equiv.prodPUnit Y.ι) _
        (kronecker f (𝟙 tensorUnit)) p r).trans ?_
      refine Eq.trans ?_ (reindex_comp_apply (M := tensor X tensorUnit) (Equiv.prodPUnit X.ι) _
        f p (Equiv.prodPUnit Y.ι r)).symm
      exact (congrArg (fun z => (f p.1 r.1 ⊗ₘ z) ≫ (ρ_ (Y.X r.1)).hom)
        (id_apply_self (tensorUnit (C := C)) PUnit.unit)).trans
          ((congrArg (· ≫ _) (tensorHom_id _ _)).trans (rightUnitor_naturality _)))
    (pentagon := pentagon')
    (triangle := triangle')

end CategoryTheory.Mat_

end
