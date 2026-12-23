import Canon.Lemmas.Checks.Proofs.FactorizationHomology.FactorizationUnions
import Canon.Lemmas.PointedMorita.Proofs.CopiesSegal
import Canon.Lemmas.PointedMorita.Proofs.FactorizationCategories

/-!
# Factorization algebras on several copies of Euclidean space are tuples

A factorization algebra on `r` copies of `ℝⁿ` consists of one on each copy.  So Segal's maps are
equivalences for the infinity-categories of constructible factorization algebras, in every row of
the category of values.

## Main results

* `FactorizationHomology.Stratification.isCopies`: several copies of `ℝⁿ` are a disjoint union.
* `FactorizationHomology.isEquivalence_factorizationCategories`: Segal's maps are equivalences.
-/

universe u

open CategoryTheory HigherCat SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  TopologicalSpace InfinityCat

noncomputable section

namespace FactorizationHomology

namespace Stratification

variable {n m : ℕ}

/-- The map that keeps one copy alone. -/
theorem ofGamma_map_segalMorphism (r : ℕ) (i j : Fin r) (k : Fin 1) :
    (FinPtd.ofGamma.{u}.map (SegalGamma.segalMorphism r i) : Fin r → Option (Fin 1)) j = some k ↔
      j = i := by
  change (if h : (if (Fin.succ j).val = i.succ.val then 1 else 0 : Fin (1 + 1)) = 0 then none
    else some ((if (Fin.succ j).val = i.succ.val then 1 else 0 : Fin (1 + 1)).pred h)) = some k ↔ _
  by_cases hj : j = i
  · subst hj
    have h₁ : ¬ (if (Fin.succ j).val = (Fin.succ j).val then 1 else 0 : Fin (1 + 1)) = 0 := by
      rw [if_pos rfl]
      exact one_ne_zero
    rw [dif_neg h₁]
    exact iff_of_true (congrArg some (Subsingleton.elim _ _)) rfl
  · have h' : ¬ (Fin.succ j).val = i.succ.val := fun h => hj (Fin.succ_injective _ (Fin.ext h))
    rw [dif_pos (if_neg h')]
    exact iff_of_false (Option.some_ne_none k).symm hj

/-- The part of an open subset of `r` copies of `ℝⁿ` in the copy `i`. -/
def sheetPart (r : ℕ) (i : Fin r) : Opens (Copies.{u} n r) →o Opens (Copies.{u} n (1 : ℕ)) where
  toFun W := ⟨{x | (i, x.2) ∈ W}, W.isOpen.preimage (Continuous.prodMk continuous_const
    continuous_snd)⟩
  monotone' _ _ h _ := fun hx => h hx

/-- Several copies of `ℝⁿ` are a disjoint union. -/
theorem isCopies (r : ℕ) (X : Stratification n m) :
    IsCopies (X := Copies.{u} n r) (Z := Copies.{u} n (1 : ℕ)) (fun i x => (i, x.2))
      (fun i => preimage (SegalGamma.segalMorphism r i) (𝟙 X)) (sheetPart r) where
  mem_trace := Iff.rfl
  mem_image {i U y} := by
    constructor
    · rintro ⟨x, hx, h₁, h₂⟩
      exact ⟨x, hx, Prod.ext ((ofGamma_map_segalMorphism.{u} r i y.1 x.1).1 h₁).symm
        (sends_id_iff.1 h₂).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (ofGamma_map_segalMorphism.{u} r i i x.1).2 rfl, sends_id_iff.2 rfl⟩
  injective {i j x y} h := ⟨congrArg Prod.fst h,
    Prod.ext (Subsingleton.elim (α := Fin 1) _ _) (Prod.ext_iff.1 h).2⟩
  surjective y := ⟨y.1, (0, y.2), rfl⟩

end Stratification

open Stratification

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}

/-- **The infinity-category of constructible factorization algebras on several copies of `ℝⁿ`** is
the product of those on the copies, if every tuple of constructible factorization algebras on `ℝⁿ`
comes from one on the copies. -/
theorem isEquivalence_factorizationCategories (𝒯 : Set (Set (Fin n)))
    (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))
    (hdeg : ∀ l e, IsCoCartesianEdge (π.app (op (zeroIndex m))) e →
      IsCoCartesianEdge (π.app (op l)) ((𝒱.map (toZero l).op).app _ e)) (r : ℕ)
    (X : Stratification n m)
    (hex : ∀ B : Fin r → (nerve (OpenFam (Copies.{u} n (1 : ℕ))) ⟶ 𝒱.obj (op (zeroIndex m))),
      (∀ i, X.IsConstructible 𝒯 ⟨_, _, hπ _⟩ (B i)) → ∃ A, X.IsConstructible 𝒯 ⟨_, _, hπ _⟩ A ∧
        ∀ i, AreNaturallyEquivalentOver (π.app (op (zeroIndex m)))
          (nerveMap ((isCopies r X).images i) ≫ A) (B i)) :
    IsEquivalence (Limits.Pi.lift fun i : Fin r =>
      (factorizationCategories π 𝒯 (hπ _)).map (X := ((r : ℕ), X)) (Y := ((1 : ℕ), X))
        (SegalGamma.segalMorphism r i, 𝟙 X)) := by
  let l := (rowIndex n m).obj ((r : ℕ), X)
  let g := 𝒱.map (toZero l.unop).op
  have hg : g ≫ π.app l = π.app (op (zeroIndex m)) :=
    (π.naturality _).trans (Category.comp_id _)
  let A (r : ℕ) : Set (nerve (OpenFam (Copies.{u} n r)) ⟶ 𝒱.obj l) :=
    {a | ∃ A, X.IsConstructible 𝒯 ⟨_, _, hπ (op (zeroIndex m))⟩ A ∧ A ≫ g = a}
  have hA (r : ℕ) : A r ⊆ unionMaps (π.app l) := by
    rintro _ ⟨A, hA, rfl⟩ U W f hf
    exact hdeg l.unop _ (Checks.FactorizationUnions.isCoCartesianEdge_app_of_unions hA.1 f hf)
  have hmap (i : Fin r) : (rowIndex n m ⋙ 𝒱).map (X := ((r : ℕ), X)) (Y := ((1 : ℕ), X))
      (SegalGamma.segalMorphism r i, 𝟙 X) = 𝟙 (𝒱.obj l) :=
    (congrArg (fun k => 𝒱.map k) (congrArg (dropFunctor (n + 1) m).op.map
      ((toIndex n m).map_id X))).trans ((rowIndex n m ⋙ 𝒱).map_id ((r : ℕ), X))
  have hR (i : Fin r) : ∀ a ∈ A r, nerveMap ((isCopies r X).images i) ≫ a ≫ 𝟙 _ ∈ A (1 : ℕ) := by
    rintro _ ⟨A, hA, rfl⟩
    exact ⟨_, hA.comp_mapOpens (SegalGamma.segalMorphism r i) (𝟙 X), rfl⟩
  have hE := (isCopies r X).isEquivalence_images (q := π.app l) (hA r) (fun _ => hA (1 : ℕ)) hR
    fun a' ha' => by
      choose B hB hBa using ha'
      obtain ⟨A, hA, hAB⟩ := hex B hB
      refine ⟨_, ⟨A, hA, rfl⟩,
        (Category.assoc _ _ _).trans ((congrArg (A ≫ ·) hg).trans hA.1.1.1), fun i => ?_⟩
      have hin : InnerFibration (show 𝒱.obj l ⟶ nerve FinPtd.{u} from π.app l) :=
        (hπ l).isCoCartesianFibration.1
      rw [← hBa i]
      exact CatTransfer.areNaturallyEquivalentOver_comp_right
        (r := show 𝒱.obj l ⟶ nerve FinPtd.{u} from π.app l) g hg (hAB i)
  refine cast (congrArg IsEquivalence ?_) hE
  refine congrArg Limits.Pi.lift (funext fun i => ?_)
  refine (cancel_mono (Subcomplex.ι _)).1 ?_
  exact congrArg (fun g => Subcomplex.ι _ ≫ ihomMap (nerveMap ((isCopies r X).images i)) g)
    (hmap i).symm

end FactorizationHomology
