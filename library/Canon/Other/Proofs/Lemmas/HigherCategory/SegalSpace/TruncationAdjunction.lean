import Canon.Other.Proofs.HigherCategory.SegalSpace.Truncation
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.IsoInvariance

/-!
# Extension and truncation

Extension is left adjoint to truncation and preserves monomorphisms and levelwise weak
equivalences, so truncation preserves injective fibrancy. Extension keeps essential constancy
above vanishing indices and truncation keeps complete Segal spaces.

## Main results

* `Canon.GammaSpace.bijective_intoAmbient`
* `Canon.GammaSpace.isWeakEquivalence_extend_map_toZeroAbove`
* `Canon.GammaSpace.isCompleteNFoldSegalSpace_truncate_level`
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon

open MultiSimplex MultiSimplicialSpace

namespace MultiSimplex

variable {n : ℕ}

/-- Appending and then forgetting the last index is the identity. -/
def snocZeroFirstIndicesIso (n : ℕ) : snocZero n ⋙ firstIndices n ≅ 𝟭 (MultiSimplex n) :=
  NatIso.pi' fun i ↦ eqToIso (show snocZero n ⋙ Pi.eval (fun _ : Fin (n + 1) ↦ SimplexCategory)
      i.castSucc =
      Pi.eval (fun _ : Fin n ↦ SimplexCategory) i by
    rw [snocZero, Functor.pi'_eval, Fin.lastCases_castSucc])

/-- Maps to a point agree. -/
theorem hom_eq_of_len_zero {a b : SimplexCategory} (h : b.len = 0) (f g : a ⟶ b) : f = g :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ Fin.ext (by omega)))

/-- The first indices of the projection to an appended `[0]` are an identification. -/
theorem firstIndices_map_toSnocZero_eq (v : MultiSimplex (n + 1)) :
    (firstIndices n).map (toSnocZero v) =
      (snocZeroFirstIndicesIso n).inv.app ((firstIndices n).obj v) := by
  funext i
  simp [snocZeroFirstIndicesIso, NatIso.pi', NatTrans.pi', firstIndices, toSnocZero]
  have key : ∀ {F G : MultiSimplex n ⥤ SimplexCategory} (e : F = G) (x : MultiSimplex n),
      (eqToIso e).inv.app x = eqToHom (Functor.congr_obj e.symm x) := by
    rintro F G rfl x
    rfl
  erw [key]
  rfl

/-- Appending `[0]` is an isomorphism where the last index is `[0]`. -/
theorem isIso_toSnocZero_of_last {v : MultiSimplex (n + 1)} (hv : v (Fin.last n) = ⦋0⦌) :
    IsIso (toSnocZero v) := by
  refine (isIso_pi_iff _).2 fun j ↦ ?_
  induction j using Fin.lastCases with
  | last =>
    rw [toSnocZero, Fin.lastCases_last]
    have : ∀ (a : SimplexCategory), a = ⦋0⦌ → IsIso (SimplexCategory.const a ⦋0⦌ 0) := by
      rintro a rfl
      rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _)]
      infer_instance
    have := this _ hv
    infer_instance
  | cast i =>
    rw [toSnocZero, Fin.lastCases_castSucc]
    exact instIsIsoEqToHom _

/-- Setting the indices above the last one to `[0]` changes nothing. -/
theorem isIso_toZeroAbove_last (k : MultiSimplex (n + 1)) :
    IsIso (toZeroAbove (Fin.last n) k) :=
  (isIso_pi_iff _).2 fun j ↦ by
    rw [toZeroAbove, dif_neg (Fin.le_last j).not_gt]
    exact instIsIsoEqToHom _

/-- Setting the indices above one of the first to `[0]` commutes with forgetting the last. -/
theorem firstIndices_map_toZeroAbove (i : Fin n) (k : MultiSimplex (n + 1)) :
    ∃ e : (firstIndices n).obj (zeroAbove i.castSucc k) = zeroAbove i ((firstIndices n).obj k),
      (firstIndices n).map (toZeroAbove i.castSucc k) ≫ eqToHom e =
        toZeroAbove i ((firstIndices n).obj k) := by
  refine ⟨funext fun j ↦ by simp [firstIndices, zeroAbove], funext fun j ↦ ?_⟩
  rw [Pi.comp_apply, Functor.eqToHom_proj]
  by_cases h : i < j
  · have hl : (zeroAbove i ((firstIndices n).obj k) j).len = 0 := by simp [zeroAbove, h]
    exact hom_eq_of_len_zero hl _ _
  · simp only [firstIndices, toZeroAbove, Fin.castSucc_lt_castSucc_iff, dif_neg h]
    exact eqToHom_trans _ _

/-- Varying one of the first indices commutes with appending `[0]`. -/
def directionSnocZeroIso (i : Fin n) (k : MultiSimplex n) :
    (Functor.pi' fun j ↦ if j = i then 𝟭 SimplexCategory
        else (Functor.const SimplexCategory).obj (k j)) ⋙ snocZero n ≅
      Functor.pi' fun j ↦ if j = i.castSucc then 𝟭 SimplexCategory
        else (Functor.const SimplexCategory).obj ((snocZero n).obj k j) :=
  NatIso.pi' fun j ↦ eqToIso (by
    rw [Functor.pi'_eval, Functor.assoc, snocZero, Functor.pi'_eval]
    induction j using Fin.lastCases with
    | last =>
      rw [if_neg (Fin.castSucc_lt_last i).ne', Fin.lastCases_last]
      simp [Functor.pi']
      rfl
    | cast j =>
      rw [Fin.lastCases_castSucc, Functor.pi'_eval]
      simp [Functor.pi'])

end MultiSimplex

namespace GammaSpace

variable {n : ℕ}

/-- Extension is left adjoint to truncation. -/
theorem bijective_intoAmbient (B : GammaSpace.{u} n) (A : GammaSpace.{u} (n + 1)) :
    Function.Bijective (intoAmbient : (B ⟶ A.truncate) → (B.extend ⟶ A)) := by
  have iso : ∀ (m : SegalGamma) (k : MultiSimplex n),
      IsIso (A.map (Prod.mkHom (𝟙 m) (toSnocZero ((snocZero n).obj k)).op)) := fun m k ↦ by
    have := isIso_toSnocZero_of_last (snocZero_obj_last k)
    have : IsIso (Prod.mkHom (𝟙 m) (toSnocZero ((snocZero n).obj k)).op) :=
      (isIso_prod_iff _ _).2 ⟨inferInstance, inferInstance⟩
    infer_instance
  refine ⟨fun F G h ↦ NatTrans.ext (funext fun ⟨m, ⟨k⟩⟩ ↦ ?_), fun G ↦ ?_⟩
  · obtain ⟨v, hv, hk⟩ : ∃ v, v = (snocZero n).obj k ∧ (firstIndices n).obj v = k :=
      ⟨_, rfl, funext fun i ↦ snocZero_obj_castSucc k i⟩
    subst hk
    have : IsIso (A.map (Prod.mkHom (𝟙 m) (toSnocZero v).op)) := by
      rw [hv]; exact iso m _
    exact (cancel_mono (A.map (Prod.mkHom (𝟙 m) (toSnocZero v).op))).1
      (congr_app h (m, op v))
  · let τ := snocZeroFirstIndicesIso n
    let ι : B ⟶ B.extend.truncate :=
      { app := fun p ↦ B.map (Prod.mkHom (𝟙 p.1) (τ.hom.app p.2.unop).op)
        naturality := fun p q g ↦ by
          change B.map g ≫ B.map _ = B.map _ ≫ B.map _
          rw [← B.map_comp, ← B.map_comp]
          exact congrArg B.map (Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
            (congrArg Quiver.Hom.op (τ.hom.naturality g.2.unop)).symm) }
    refine ⟨ι ≫ Functor.whiskerLeft _ G, NatTrans.ext (funext fun ⟨m, ⟨v⟩⟩ ↦ ?_)⟩
    have e := G.naturality (Prod.mkHom (𝟙 m) (toSnocZero v).op)
    change (B.map (Prod.mkHom (𝟙 m) (τ.hom.app ((firstIndices n).obj v)).op) ≫
      G.app (m, op ((snocZero n).obj ((firstIndices n).obj v)))) ≫ A.map _ = _
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e.symm).trans ?_)
    change B.map _ ≫ B.map (Prod.mkHom (𝟙 m) ((firstIndices n).map (toSnocZero v)).op) ≫ _ = _
    rw [firstIndices_map_toSnocZero_eq]
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (B.map_comp _ _).symm)).trans ?_
    refine (congrArg (· ≫ _) ((congrArg B.map (?_ : _ = 𝟙 _)).trans (B.map_id _))).trans
      (Category.id_comp _)
    exact Prod.ext (Category.comp_id _)
      (congrArg Quiver.Hom.op (τ.inv_hom_id_app ((firstIndices n).obj v)))

/-- Truncation keeps injective fibrancy. -/
theorem isInjectivelyFibrant_truncate {A : GammaSpace.{u} (n + 1)} (hA : IsInjectivelyFibrant A) :
    IsInjectivelyFibrant A.truncate := fun P Q i hi hw u ↦ by
  have : Mono (extendMap i) := by
    have : ∀ x, Mono ((extendMap i).app x) := fun x ↦ inferInstanceAs (Mono (i.app _))
    exact NatTrans.mono_of_mono_app _
  obtain ⟨v, hv⟩ := hA (extendMap i) this (fun _ ↦ hw _) (intoAmbient u)
  obtain ⟨w, rfl⟩ := (bijective_intoAmbient Q A).2 v
  exact ⟨w, (bijective_intoAmbient P A).1 
    (Eq.trans (NatTrans.ext (funext fun _ ↦ Category.assoc _ _ _)) hv)⟩

/-- Extension keeps essential constancy above vanishing indices. -/
theorem isWeakEquivalence_extend_map_toZeroAbove {A : GammaSpace.{u} n} {m : ℕ}
    (hA : ∀ (i : Fin n) (k : MultiSimplex n), k i = ⦋0⦌ →
      IsWeakEquivalence ((A.level m).map (toZeroAbove i k).op))
    (i : Fin (n + 1)) (k : MultiSimplex (n + 1)) (hk : k i = ⦋0⦌) :
    IsWeakEquivalence ((A.extend.level m).map (toZeroAbove i k).op) := by
  induction i using Fin.lastCases with
  | last =>
    have := isIso_toZeroAbove_last k
    have := Functor.map_isIso (A.extend.level m) (toZeroAbove (Fin.last n) k).op
    exact IsWeakEquivalence.of_isIso _
  | cast i =>
    obtain ⟨e, he⟩ := firstIndices_map_toZeroAbove i k
    have h := hA i ((firstIndices n).obj k) hk
    rw [← he, op_comp, Functor.map_comp] at h
    exact (IsWeakEquivalence.comp_iff_right
      (IsWeakEquivalence.of_isIso ((A.level m).mapIso (eqToIso e).op).hom)).1 h

/-- Truncation keeps levels which are complete Segal spaces. -/
theorem isCompleteNFoldSegalSpace_truncate_level {A : GammaSpace.{u} (n + 1)}
    (hA : ∀ m, (A.level m).IsCompleteNFoldSegalSpace) (m : ℕ) :
    (A.truncate.level m).IsCompleteNFoldSegalSpace := by
  have dir : ∀ (i : Fin n) (k : MultiSimplex n),
      Nonempty ((A.level m).direction i.castSucc ((snocZero n).obj k) ≅
        (A.truncate.level m).direction i k) := fun i k ↦ by
    refine ⟨?_⟩
    exact (Functor.isoWhiskerRight (NatIso.op (directionSnocZeroIso i k)) (A.level m) :)
  refine { isKan := fun k ↦ (hA m).isKan _, isSegal := fun i k ↦ ?_,
           essentiallyConstant := fun i k hk ↦ ?_, isComplete := fun i k hk ↦ ?_ }
  · obtain ⟨e⟩ := dir i k
    exact ((hA m).isSegal _ _).of_levelwise (F := e.hom)
      (fun a ↦ IsWeakEquivalence.of_isIso (e.hom.app a)) fun _ ↦ (hA m).isKan _
  · have h := (hA m).essentiallyConstant i.castSucc ((snocZero n).obj k)
      ((snocZero_obj_castSucc k i).trans hk)
    obtain ⟨e, he⟩ : ∃ e : (snocZero n).obj (zeroAbove i k) =
        zeroAbove i.castSucc ((snocZero n).obj k),
        (snocZero n).map (toZeroAbove i k) ≫ eqToHom e =
          toZeroAbove i.castSucc ((snocZero n).obj k) := by
      refine ⟨funext fun j ↦ ?_, funext fun j ↦ ?_⟩
      · induction j using Fin.lastCases with
        | last => simp [zeroAbove, snocZero_obj_last, Fin.castSucc_lt_last]
        | cast j => simp [zeroAbove, snocZero_obj_castSucc]
      · rw [Pi.comp_apply, Functor.eqToHom_proj]
        induction j using Fin.lastCases with
        | last =>
          exact hom_eq_of_len_zero (by simp [zeroAbove, Fin.castSucc_lt_last]) _ _
        | cast j =>
          have hm := Functor.congr_hom (show snocZero n ⋙ Pi.eval _ j.castSucc =
              Pi.eval (fun _ : Fin n ↦ SimplexCategory) j by
            rw [snocZero, Functor.pi'_eval, Fin.lastCases_castSucc]) (toZeroAbove i k)
          simp only [Functor.comp_map, Pi.eval_map] at hm
          by_cases hij : i < j
          · exact hom_eq_of_len_zero (by simp [zeroAbove, hij]) _ _
          · simp only [hm, toZeroAbove, Fin.castSucc_lt_castSucc_iff, dif_neg hij]
            erw [eqToHom_trans, eqToHom_trans, eqToHom_trans]
    rw [← he, op_comp, Functor.map_comp] at h
    exact (IsWeakEquivalence.comp_iff_right
      (IsWeakEquivalence.of_isIso ((A.level m).mapIso (eqToIso e).op).hom)).1 h
  · obtain ⟨e⟩ := dir i k
    refine ((hA m).isComplete i.castSucc ((snocZero n).obj k) fun j hj ↦ ?_).of_levelwise
      (F := e.hom) (fun a ↦ IsWeakEquivalence.of_isIso (e.hom.app a)) fun _ ↦ (hA m).isKan _
    induction j using Fin.lastCases with
    | last => exact snocZero_obj_last k
    | cast j => exact (snocZero_obj_castSucc k j).trans (hk j (by simpa using hj))

end GammaSpace

end Canon
