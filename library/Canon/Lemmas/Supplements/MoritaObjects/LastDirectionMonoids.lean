import Canon.Lemmas.HigherCat.OneFoldSegal
import Canon.Lemmas.HigherCat.PrependIndex
import Canon.Lemmas.HigherCat.UnderlyingSegalNUple
import Canon.Lemmas.Supplements.MoritaObjects.LastDirectionSlices

/-!
# Monoids and the last direction

Monoids in two directions in (∞,1)-categories, and monoids in three directions in spaces, are
monoids in two directions of simplicial spaces, by their last direction.

## Main results

* `Supplements.isIteratedMonoid_two_joinThird_iff`
* `Supplements.isIteratedMonoid_three_joinThird_iff`
-/

universe u

open CategoryTheory Simplicial Opposite CartesianMonoidalCategory HigherCat
open HigherCat.NUpleSimplicialSpace

namespace Supplements

/-- Monoids in spaces, in several directions. -/
theorem isIteratedMonoid_zero_iff {n : ℕ} {Z : NUpleSimplicialSpace.{u} (n + 1)} :
    IsIteratedMonoid (n + 1) (k := 0) Z ↔
      (∀ i x, x i = ⦋0⦌ → IsWeakEquivalence (toUnit (Z.obj (op x)))) ∧ IsNUpleSegal Z :=
  ⟨fun h => h.2, fun h => ⟨fun _ => ⟨⟨fun i => i.elim0, fun i => i.elim0⟩,
    fun _ => h.2.kanComplex_obj 0 _, fun i => i.elim0⟩, h⟩⟩

/-- A multi-index of length three is one of length two and a simplex. -/
theorem forall_last_iff {P : SimplexCategory → (Fin 2 → SimplexCategory) → Prop} :
    (∀ x : Fin 3 → SimplexCategory, P (x 2) ((initFunctor 2).obj x)) ↔ ∀ c κ, P c κ := by
  refine ⟨fun h c κ => ?_, fun h x => h _ _⟩
  have h' := h (appendEntry.obj (c, κ))
  rwa [initFunctor_obj_appendEntry] at h'

variable (W : SimplicialObject (NUpleSimplicialSpace.{u} 2))

/-- The rows as 1-uple simplicial spaces. -/
theorem prependIndexFunctor_op_comp_joinThird_obj (a : Fin 2 → SimplexCategory) :
    (prependIndexFunctor a 1).op ⋙ joinThird.obj W =
      ofSimplicial.obj (W ⋙ (evaluation _ _).obj (op a)) := by
  have h : prependIndexFunctor a 1 ⋙ lastEntry =
      (Pi.eval (fun _ => SimplexCategory) 0).prod' ((Functor.const _).obj a) := by
    have h' : prependIndexFunctor a 1 ⋙ initFunctor 2 = (Functor.const _).obj a :=
      Functor.pi_ext _ _ fun j => prependIndexFunctor_comp_eval_castAdd a 1 j
    change (prependIndexFunctor a 1 ⋙ Pi.eval (fun _ : Fin (2 + 1) => SimplexCategory)
      (Fin.natAdd 2 0)).prod' (prependIndexFunctor a 1 ⋙ initFunctor 2) = _
    rw [prependIndexFunctor_comp_eval_natAdd, h']
  refine (congrArg (fun F : (Fin 1 → SimplexCategory) ⥤ SimplexCategory × (Fin 2 →
    SimplexCategory) => F.op ⋙ (prodOpEquiv SimplexCategory).functor ⋙ Functor.uncurry.obj W)
      h).trans ?_
  exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => by simp [ofSimplicial]

variable {W}

/-- Contractible values, in terms of the last direction. -/
theorem isWeakEquivalence_toUnit_joinThird_iff : (∀ (i : Fin 2) (x : Fin 3 → SimplexCategory),
      x i.castSucc = ⦋0⦌ → IsWeakEquivalence (toUnit ((joinThird.obj W).obj (op x)))) ↔
    ∀ (c) (i : Fin 2) (κ : Fin 2 → SimplexCategory), κ i = ⦋0⦌ →
      IsWeakEquivalence (toUnit ((W.obj c).obj (op κ))) := by
  refine Iff.trans (forall_congr' fun i => forall_last_iff (P := fun c κ => κ i = ⦋0⦌ →
    IsWeakEquivalence (toUnit ((W.obj (op c)).obj (op κ))))) ?_
  exact ⟨fun h c i κ => h i c.unop κ, fun h i c κ => h (op c) i κ⟩

/-- **Monoids in two directions in (∞,1)-categories** are the simplicial objects in monoids in two
directions in spaces whose rows are complete Segal spaces. -/
theorem isIteratedMonoid_two_joinThird_iff : IsIteratedMonoid 2 (k := 1) (joinThird.obj W) ↔
    (∀ c, IsIteratedMonoid 2 (k := 0) (W.obj c)) ∧
      ∀ κ, IsCompleteSegalSpace (W ⋙ (evaluation _ _).obj κ) := by
  refine ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨fun c => isIteratedMonoid_zero_iff.2
    ⟨isWeakEquivalence_toUnit_joinThird_iff.1 h₂ c, fun i κ => ?_⟩, fun κ => ?_⟩,
    fun ⟨h₁, h₂⟩ => ⟨fun a => ?_, isWeakEquivalence_toUnit_joinThird_iff.2 fun c =>
      (isIteratedMonoid_zero_iff.1 (h₁ c)).1, fun i x => ?_⟩⟩
  · have h := (h₃ i (appendEntry.obj (c.unop, κ))).of_iso (sliceCastSuccIso W i _)
    rwa [initFunctor_obj_appendEntry] at h
  · rw [← isCompleteNFoldSegal_ofSimplicial_iff]
    exact prependIndexFunctor_op_comp_joinThird_obj W κ.unop ▸ h₁ κ.unop
  · rw [prependIndexFunctor_op_comp_joinThird_obj]
    exact (isCompleteNFoldSegal_ofSimplicial_iff _).2 (h₂ _)
  · exact ((isIteratedMonoid_zero_iff.1 (h₁ _)).2 i _).of_iso (sliceCastSuccIso W i x).symm

/-- **Monoids in three directions in spaces** are the simplicial objects in monoids in two
directions whose rows are Segal spaces with one object. -/
theorem isIteratedMonoid_three_joinThird_iff : IsIteratedMonoid 3 (k := 0) (joinThird.obj W) ↔
    (∀ c, IsIteratedMonoid 2 (k := 0) (W.obj c)) ∧
      (∀ κ, IsSegalSpace (W ⋙ (evaluation _ _).obj κ)) ∧
      ∀ κ, IsWeakEquivalence (toUnit ((W _⦋0⦌).obj κ)) := by
  simp only [isIteratedMonoid_zero_iff]
  refine ⟨fun ⟨h₁, h₂⟩ => ⟨fun c => ⟨isWeakEquivalence_toUnit_joinThird_iff.1
      (fun i x hx => h₁ _ x hx) c, fun i κ => ?_⟩, fun κ => ?_, fun κ => ?_⟩,
    fun ⟨h₁, h₂, h₃⟩ => ⟨fun i x hx => ?_, isNUpleSegal_joinThird (fun κ => h₂ _)
      fun a => (h₁ (op a)).2⟩⟩
  · have h := (h₂ i.castSucc (appendEntry.obj (c.unop, κ))).of_iso (sliceCastSuccIso W i _)
    rwa [initFunctor_obj_appendEntry] at h
  · have h := (h₂ (Fin.last 2) (appendEntry.obj (⦋0⦌, κ.unop))).of_iso (sliceLastIso W _)
    rwa [initFunctor_obj_appendEntry] at h
  · have h := h₁ (Fin.last 2) (appendEntry.obj (⦋0⦌, κ.unop)) rfl
    change IsWeakEquivalence (toUnit ((W _⦋0⦌).obj (op ((initFunctor 2).obj
      (appendEntry.obj (⦋0⦌, κ.unop)))))) at h
    rwa [initFunctor_obj_appendEntry] at h
  · induction i using Fin.lastCases with
    | last =>
      change IsWeakEquivalence (toUnit ((W.obj (op (x 2))).obj _))
      rw [show x 2 = ⦋0⦌ from hx]
      exact h₃ _
    | cast i => exact isWeakEquivalence_toUnit_joinThird_iff.2 (fun c => (h₁ c).1) i x hx

end Supplements
