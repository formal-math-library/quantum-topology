/-
Indecomposable bimodule categories that are decomposable for the left action alone.
-/
import Canon.Lemmas.FusionFieldTheory.Converse.UniversalUnit
import Canon.Lemmas.TensorCat.Vec
import Canon.Lemmas.TensorCat.VecG.CenterSemisimple
import Canon.Lemmas.TensorCat.VecG.Grading
import Canon.TensorCat.StrongFrobenius
import Canon.TensorCat.TC.Cells

/-!
# A module category over `Vect` which is decomposable

* `FusionFieldTheory.not_isIndecomposableAction_vectRegular`: the vector spaces graded by a group
  with more than one element are decomposable for the action of `Vect` alone.
-/

noncomputable section

namespace FusionFieldTheory

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.FinBimodCat

open scoped MonoidalLeftAction MonoidalRightAction

universe w

variable {k : Type} [Field k] {G : Type} [Group G] [Finite G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

omit [Finite G] in
/-- An object on which the identity is a sum of maps factoring through `m` has only degrees of
`m`. -/
theorem exists_deg_eq_of_sum_eq_id {m n : VecG k ω} {J : Type*} [Fintype J] (a : J → (n ⟶ m))
    (b : J → (m ⟶ n)) (h : ∑ t, a t ≫ b t = 𝟙 n) (i : n.ι) : ∃ j, m.deg j = n.deg i := by
  by_contra hne
  have h₁ := congrArg (fun f => VecG.mat f i i) h
  simp only [VecG.mat_id_apply_self] at h₁
  rw [VecG.mat_sum_apply] at h₁
  refine one_ne_zero (h₁.symm.trans (Finset.sum_eq_zero fun t _ => ?_))
  rw [VecG.mat_comp_apply]
  exact Finset.sum_eq_zero fun j _ => by
    rw [VecG.mat_eq_zero (a t) (fun e => hne ⟨j, e.symm⟩), zero_mul]

omit [Finite G] in
/-- A morphism between objects with no common degree is zero. -/
theorem eq_zero_of_deg_ne {X Y : VecG k ω} (f : X ⟶ Y) (h : ∀ i j, X.deg i ≠ Y.deg j) : f = 0 :=
  VecG.hom_ext fun i j => VecG.mat_eq_zero f (h i j)

variable [Nontrivial G] (ω)

/-- The vector spaces graded by a group with more than one element are decomposable as a left
module category over `Vect` alone. -/
theorem not_isIndecomposableAction_vectRegular :
    ¬ IsIndecomposableAction (FinTensorCat.vect k).carrier
      (vectRegular (FinTensorCat.vecG k ω)).carrier := by
  classical
  intro hM
  let M := vectRegular (FinTensorCat.vecG k ω)
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  let P : ObjectProperty M.carrier := fun (m : VecG k ω) => ∀ i, m.deg i = 1
  let Q : ObjectProperty M.carrier := fun (m : VecG k ω) => ∀ i, m.deg i ≠ 1
  let dg : M.carrier → Set G := fun (m : VecG k ω) => Set.range m.deg
  have degrees : ∀ (V : (FinTensorCat.vect k).carrier) (m : M.carrier),
      dg (V ⊙ₗ m) ⊆ dg m := by
    intro V m
    rintro _ ⟨i, rfl⟩
    let u : Fin _ → (V ⟶ 𝟙_ (FinTensorCat.vect k).carrier) := (fgModuleCatBasisBicone V).π
    let v : Fin _ → (𝟙_ (FinTensorCat.vect k).carrier ⟶ V) := (fgModuleCatBasisBicone V).ι
    have huv : ∑ t, u t ≫ v t = 𝟙 V := fgModuleCatBasisBicone_total V
    let L := (MonoidalLeftAction.curriedAction (FinTensorCat.vect k).carrier M.carrier).flip.obj m
    have : L.Additive := (M.leftAction_bilinear.2 m).1
    have h : ∑ t, L.map (u t) ≫ L.map (v t) = 𝟙 (L.obj V) := by
      simp_rw [← L.map_comp, ← L.map_sum, huv, L.map_id]
    exact exists_deg_eq_of_sum_eq_id (m := m) (n := (L.obj V : M.carrier))
      (fun t => L.map (u t) ≫ (MonoidalLeftActionStruct.actionUnitIso m).hom)
      (fun t => (MonoidalLeftActionStruct.actionUnitIso m).inv ≫ L.map (v t))
      ((Finset.sum_congr rfl fun t _ => (Category.assoc _ _ _).trans
        (congrArg (L.map (u t) ≫ ·) (Iso.hom_inv_id_assoc _ _))).trans h) i
  have hdec : ∀ m : M.carrier, ∃ (p q : M.carrier) (b : BinaryBicone p q),
      P p ∧ Q q ∧ Nonempty b.IsBilimit ∧ Nonempty (m ≅ b.pt) := by
    intro (m : VecG k ω)
    let p : VecG k ω := VecG.Obj.of k ω {i : m.ι // m.deg i = 1} fun i => m.deg i.1
    let q : VecG k ω := VecG.Obj.of k ω {i : m.ι // ¬ m.deg i = 1} fun i => m.deg i.1
    let inP : p ⟶ m := VecG.ofMat (Matrix.of fun i j => if i.1 = j then (1 : k) else 0)
      (fun i j h => if_neg fun e => h (congrArg m.deg e))
    let inQ : q ⟶ m := VecG.ofMat (Matrix.of fun i j => if i.1 = j then (1 : k) else 0)
      (fun i j h => if_neg fun e => h (congrArg m.deg e))
    let toP : m ⟶ p := VecG.ofMat (Matrix.of fun j i => if j = i.1 then (1 : k) else 0)
      (fun j i h => if_neg fun e => h (congrArg m.deg e))
    let toQ : m ⟶ q := VecG.ofMat (Matrix.of fun j i => if j = i.1 then (1 : k) else 0)
      (fun j i h => if_neg fun e => h (congrArg m.deg e))
    let b : BinaryBicone p q :=
      { pt := m, fst := toP, snd := toQ, inl := inP, inr := inQ
        inl_fst := VecG.hom_ext fun i i' => by
          rw [VecG.mat_comp_apply, VecG.mat_id_apply]
          change ∑ x : m.ι, (if i.1 = x then (1 : k) else 0) * (if x = i'.1 then 1 else 0) = _
          refine (Finset.sum_eq_single i.1 (fun l _ hl => by simp [Ne.symm hl]) (by simp)).trans ?_
          rw [if_pos rfl, one_mul]
          exact if_congr Subtype.ext_iff.symm rfl rfl
        inl_snd := eq_zero_of_deg_ne _ fun i i' h => i'.2 (h.symm.trans i.2)
        inr_fst := eq_zero_of_deg_ne _ fun i i' h => i.2 (h.trans i'.2)
        inr_snd := VecG.hom_ext fun i i' => by
          rw [VecG.mat_comp_apply, VecG.mat_id_apply]
          change ∑ x : m.ι, (if i.1 = x then (1 : k) else 0) * (if x = i'.1 then 1 else 0) = _
          refine (Finset.sum_eq_single i.1 (fun l _ hl => by simp [Ne.symm hl]) (by simp)).trans ?_
          rw [if_pos rfl, one_mul]
          exact if_congr Subtype.ext_iff.symm rfl rfl }
    refine ⟨p, q, b, fun i => i.2, fun i => i.2, ⟨isBinaryBilimitOfTotal b ?_⟩, ⟨Iso.refl _⟩⟩
    refine VecG.hom_ext fun i j => ?_
    rw [VecG.mat_add_apply, VecG.mat_comp_apply, VecG.mat_comp_apply, VecG.mat_id_apply]
    change (∑ l : {i : m.ι // m.deg i = 1},
          (if i = l.1 then (1 : k) else 0) * (if l.1 = j then 1 else 0)) +
        ∑ l : {i : m.ι // ¬ m.deg i = 1},
          (if i = l.1 then (1 : k) else 0) * (if l.1 = j then 1 else 0) = _
    refine (Fintype.sum_subtype_add_sum_subtype (fun l : m.ι => m.deg l = 1)
      (fun l => (if i = l then (1 : k) else 0) * (if l = j then 1 else 0))).trans ?_
    simp
  rcases hM.2 P Q
      (fun V m hm i => (degrees V m ⟨i, rfl⟩).elim fun j e => e ▸ hm j)
      (fun V m hm i => (degrees V m ⟨i, rfl⟩).elim fun j e => e ▸ hm j) hdec
      (fun p q hp hq f => eq_zero_of_deg_ne f fun i j e => hq j (e.symm.trans (hp i)))
      (fun p q hp hq f => eq_zero_of_deg_ne f fun j i e => hq j (e.trans (hp i)))
    with h | h
  · exact VecG.not_isZero_single (k := k) (ω := ω) (1 : G) (h _ fun _ => rfl)
  · exact VecG.not_isZero_single (k := k) (ω := ω) g (h _ fun _ => hg)

end FusionFieldTheory

end
