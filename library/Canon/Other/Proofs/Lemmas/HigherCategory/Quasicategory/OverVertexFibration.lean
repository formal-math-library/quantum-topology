import Canon.Other.Proofs.HigherCategory.Quasicategory.OverVertex
import Canon.Other.Proofs.HigherCategory.Quasicategory.Sifted
import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# The projection of a slice over a vertex is a right fibration

For a quasicategory, a horn of positive index in the slice over a vertex with a filler of its
projection is an inner horn of one dimension more.

## Main results

* `SSet.isRightFibration_overVertex_forget`
-/

open CategoryTheory Simplicial Opposite

universe u

namespace SSet

namespace overVertex

/-- Extending a face by a last vertex gives the face of the same index. -/
theorem extendLast_δ {n : ℕ} (j : Fin (n + 2)) :
    extendLast (SimplexCategory.δ j) = SimplexCategory.δ j.castSucc := by
  ext k : 3
  induction k using Fin.lastCases with
  | last =>
    exact (extendLast_last _).trans
      (Fin.succAbove_ne_last_last (Fin.castSucc_lt_last j).ne).symm
  | cast k =>
    exact (extendLast_castSucc _ k).trans (Fin.castSucc_succAbove_castSucc (i := j) (j := k)).symm

/-- The projection forgetting the last vertex is the last face. -/
theorem initialFace_eq_δ (n : ℕ) :
    initialFace ⦋n⦌ = SimplexCategory.δ (Fin.last (n + 1)) := by
  ext k : 3
  exact (congrFun Fin.succAbove_last k).symm

end overVertex

open overVertex

variable {X : SSet.{u}}

/-- Restricting a simplex of a slice along a face restricts along the face of the same index. -/
theorem overVertex.δ_val {x : X _⦋0⦌} {n : ℕ} (j : Fin (n + 2)) (σ : (overVertex x) _⦋n + 1⦌) :
    ((overVertex x).δ j σ).1 = X.δ j.castSucc σ.1 := by
  show X.map (extendLast (SimplexCategory.δ j)).op σ.1 = _
  rw [extendLast_δ]
  rfl

/-- The projection of a simplex of a slice is its last face. -/
theorem overVertex.forget_app_eq_δ {x : X _⦋0⦌} {n : ℕ} (σ : (overVertex x) _⦋n⦌) :
    (forget x).app (op ⦋n⦌) σ = X.δ (Fin.last (n + 1)) σ.1 := by
  show X.map (initialFace ⦋n⦌).op σ.1 = _
  rw [initialFace_eq_δ]
  rfl

/-- In a quasicategory, the projection of the slice over a vertex is a right fibration. -/
theorem isRightFibration_overVertex_forget [Quasicategory X] (x : X _⦋0⦌) :
    IsRightFibration_o (overVertex.forget x) := by
  intro n i hi
  refine ⟨fun {f g} sq ↦ ?_⟩
  let face := fun (j : Fin (n + 2)) (hj : j ≠ i) ↦ f.app _ (horn.face i j hj)
  have hface : ∀ j hj, (forget x).app _ (face j hj) = X.δ j (yonedaEquiv g) := fun j hj ↦ by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op ⦋n⦌))
      (horn.face i j hj)).trans ?_
    show g.app _ (Λ[n + 1, i].ι.app _ (horn.face i j hj)) = _
    rw [show Λ[n + 1, i].ι.app _ (horn.face i j hj) = yonedaEquiv (stdSimplex.δ j) from rfl,
      ← yonedaEquiv_comp, stdSimplex.yonedaEquiv_δ_comp]
  -- the faces of the inner horn
  let F : ∀ j : Fin (n + 3), j ≠ i.castSucc → (Δ[n + 1] ⟶ X) := fun j hj ↦
    if h : j = Fin.last (n + 2) then g
    else yonedaEquiv.symm (face (j.castPred h) fun e ↦ hj (by rw [← e, Fin.castSucc_castPred])).1
  have hF : horn.IsCompatible F := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    have hjl : j ≠ Fin.last (n + 2) := Fin.ne_last_of_lt hjk
    obtain ⟨j, rfl⟩ := j.eq_castSucc_of_ne_last hjl
    have hj' : j ≠ i := fun e ↦ hj (congrArg Fin.castSucc e)
    refine yonedaEquiv.injective ?_
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp]
    simp only [F, dif_neg hjl, Fin.castPred_castSucc, Equiv.apply_symm_apply]
    by_cases hkl : k = Fin.last (n + 2)
    · subst hkl
      rw [dif_pos rfl]
      refine Eq.trans ?_ (hface j hj')
      rw [overVertex.forget_app_eq_δ]
      rfl
    obtain ⟨k, rfl⟩ := k.eq_castSucc_of_ne_last hkl
    have hk' : k ≠ i := fun e ↦ hk (congrArg Fin.castSucc e)
    simp only [dif_neg hkl, Fin.castPred_castSucc, Equiv.apply_symm_apply]
    obtain _ | n := n
    · exfalso
      have h₀ : (j : ℕ) ≠ i := fun e ↦ hj' (Fin.ext e)
      have h₁ : (k : ℕ) ≠ i := fun e ↦ hk' (Fin.ext e)
      have : (j : ℕ) < k := hjk
      omega
    have hk₀ : k ≠ 0 := Fin.ne_zero_of_lt (show j < k from hjk)
    have hjl' : j ≠ Fin.last (n + 2) := Fin.ne_last_of_lt (show j < k from hjk)
    have key : (overVertex x).δ (k.pred hk₀) (face j hj') =
        (overVertex x).δ (j.castPred hjl') (face k hk') := by
      simp only [face, ← δ_naturality_apply]
      refine congrArg (f.app _) (Subtype.ext ?_)
      show (Δ[n + 2] : SSet.{u}).δ (k.pred hk₀) (yonedaEquiv (stdSimplex.δ j)) =
        (Δ[n + 2] : SSet.{u}).δ (j.castPred hjl') (yonedaEquiv (stdSimplex.δ k))
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp]
      refine congrArg yonedaEquiv ?_
      obtain ⟨j, rfl⟩ := j.eq_castSucc_of_ne_last hjl'
      obtain ⟨k, rfl⟩ := k.eq_succ_of_ne_zero hk₀
      rw [Fin.pred_succ, Fin.castPred_castSucc]
      exact (stdSimplex.δ_comp_δ (Fin.castSucc_lt_succ_iff.1
          (show j.castSucc < k.succ from hjk))).symm
    have h := congrArg Subtype.val key
    rw [overVertex.δ_val, overVertex.δ_val] at h
    refine Eq.trans ?_ (h.trans ?_) <;> exact congrArg (fun a ↦ X.δ a _) (Fin.ext rfl)
  obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling (i := i.castSucc)
    (Fin.castSucc_pos_iff.2 hi) (Fin.castSucc_lt_last i) hF.desc
  let s := yonedaEquiv σ
  have hs : ∀ j hj, X.δ j s = yonedaEquiv (F j hj) := fun j hj ↦ by
    rw [← hF.ι_desc j hj, hσ, ← Category.assoc, horn.ι_ι]
    exact (stdSimplex.yonedaEquiv_δ_comp σ j).symm
  -- some face fixes the last vertex
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (n + 2), j₀ ≠ i := exists_ne i
  have hj₀' : j₀.castSucc ≠ i.castSucc := fun e ↦ hj₀ (Fin.castSucc_injective _ e)
  have hlast : X.map (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ (Fin.last _)).op s = x := by
    have e : SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ (Fin.last _) =
        SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last _) ≫ SimplexCategory.δ j₀.castSucc := by
      ext k : 3
      exact (Fin.succAbove_ne_last_last (Fin.castSucc_lt_last j₀).ne).symm
    rw [e, op_comp, Functor.map_comp_apply]
    refine (congrArg _ (hs j₀.castSucc hj₀')).trans ?_
    simp only [F, dif_neg (Fin.castSucc_lt_last j₀).ne, Fin.castPred_castSucc,
      Equiv.apply_symm_apply]
    exact (face j₀ hj₀).2
  refine ⟨⟨⟨yonedaEquiv.symm (⟨s, hlast⟩ : (overVertex x) _⦋n + 1⦌), ?_, ?_⟩⟩⟩
  · refine horn.hom_ext _ _ fun j hj ↦ ?_
    refine Eq.trans (b := (overVertex x).δ j ⟨s, hlast⟩) ?_ ?_
    · rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
      rw [show Λ[n + 1, i].ι.app _ (horn.face i j hj) = yonedaEquiv (stdSimplex.δ j) from rfl,
        ← yonedaEquiv_comp, stdSimplex.yonedaEquiv_δ_comp]
      exact congrArg _ (Equiv.apply_symm_apply _ _)
    refine Subtype.ext ((overVertex.δ_val j _).trans ?_)
    have hj' : j.castSucc ≠ i.castSucc := fun e ↦ hj (Fin.castSucc_injective _ e)
    refine (hs j.castSucc hj').trans ?_
    simp only [F, dif_neg (Fin.castSucc_lt_last j).ne, Fin.castPred_castSucc,
      Equiv.apply_symm_apply]
    rfl
  · refine yonedaEquiv.injective ((yonedaEquiv_comp _ _).trans ?_)
    refine (congrArg _ (Equiv.apply_symm_apply _ _)).trans ((overVertex.forget_app_eq_δ _).trans ?_)
    refine (hs (Fin.last _) (Fin.castSucc_lt_last i).ne').trans ?_
    simp only [F, dif_pos]

end SSet
