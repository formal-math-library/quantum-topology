import Canon.Other.Proofs.Lemmas.Category.LocalModulo
import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# Factoring through a class, entry by entry

A map between formal summands of formal sums is a sum of maps through a class of objects if each
entry of some matrix that induces it is one.

## Main statements

* `Canon.factorsThrough_of_entries`
-/

noncomputable section

namespace Canon

open CategoryTheory CategoryTheory.Idempotents

variable {C : Type*} [Category C] [Preadditive C]

/-- An additive functor takes sums of maps through a class to sums of maps through its image. -/
lemma map_mem_factorsThrough {D : Type*} [Category D] [Preadditive D] (F : C ⥤ D) [F.Additive]
    {s : C → Prop} {t : D → Prop} (h : ∀ Y, s Y → t (F.obj Y)) {M N : C} {f : M ⟶ N}
    (hf : f ∈ factorsThrough s M N) : F.map f ∈ factorsThrough t (F.obj M) (F.obj N) := by
  induction hf using AddSubgroup.closure_induction with
  | mem f hf =>
    obtain ⟨Y, u, v, hY, rfl⟩ := hf
    exact AddSubgroup.subset_closure ⟨F.obj Y, F.map u, F.map v, h Y hY, (F.map_comp u v).symm⟩
  | zero => simp
  | add f g _ _ hf hg => rw [F.map_add]; exact add_mem hf hg
  | neg f _ hf => rw [F.map_neg]; exact neg_mem hf

/-- The class of the summands of one term from a class. -/
def embeddedClass (s : C → Prop) (Y : Karoubi (Mat_ C)) : Prop :=
  ∃ Z, s Z ∧ Y = (toKaroubi _).obj ((Mat_.embedding C).obj Z)

/-- A map of formal summands is a sum of maps through a class if it is induced by a matrix each
of whose entries is one. -/
theorem factorsThrough_of_entries {s : C → Prop} {F G : Karoubi (Mat_ C)} (f : F ⟶ G)
    (m : F.X ⟶ G.X) (hm : ∀ i j, m i j ∈ factorsThrough s (F.X.X i) (G.X.X j))
    (h : F.p ≫ m ≫ G.p = f.f) : f ∈ factorsThrough (embeddedClass s) F G := by
  classical
  let pr : ∀ i, F.X ⟶ (Mat_.embedding C).obj (F.X.X i) := fun i a _ =>
    if h : a = i then eqToHom (h ▸ rfl) else 0
  let inc : ∀ j, (Mat_.embedding C).obj (G.X.X j) ⟶ G.X := fun j _ b =>
    if h : j = b then eqToHom (h ▸ rfl) else 0
  let u : ∀ i, F ⟶ (toKaroubi _).obj ((Mat_.embedding C).obj (F.X.X i)) := fun i =>
    ⟨F.p ≫ pr i, by simp⟩
  let v : ∀ j, (toKaroubi _).obj ((Mat_.embedding C).obj (G.X.X j)) ⟶ G := fun j =>
    ⟨inc j ≫ G.p, by simp⟩
  have hm' : ∑ i, ∑ j, pr i ≫ (Mat_.embedding C).map (m i j) ≫ inc j = m := by
    funext a b
    let ev : (F.X ⟶ G.X) →+ (F.X.X a ⟶ G.X.X b) :=
      { toFun := fun g => g a b, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hc : ∀ i j, ev (pr i ≫ (Mat_.embedding C).map (m i j) ≫ inc j) =
        pr i a PUnit.unit ≫ m i j ≫ inc j PUnit.unit b := fun i j =>
      (Mat_.comp_apply (pr i) ((Mat_.embedding C).map (m i j) ≫ inc j) a b).trans
        ((Fintype.sum_eq_single PUnit.unit fun x hx => absurd rfl hx).trans
          (congrArg (pr i a PUnit.unit ≫ ·)
            ((Mat_.comp_apply ((Mat_.embedding C).map (m i j)) (inc j) PUnit.unit b).trans
              (Fintype.sum_eq_single PUnit.unit fun x hx => absurd rfl hx))))
    show ev (∑ i, ∑ j, pr i ≫ (Mat_.embedding C).map (m i j) ≫ inc j) = m a b
    simp only [map_sum, hc]
    rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
    · simp only [pr, inc, dite_true]
      exact (Category.id_comp _).trans (Category.comp_id _)
    · intro j _ hj
      simp only [inc, dif_neg hj]
      exact (congrArg (_ ≫ ·) Limits.comp_zero).trans Limits.comp_zero
    · simp
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      simp only [pr, dif_neg (Ne.symm hi)]
      exact Limits.zero_comp
    · simp
  have e : f = ∑ i, ∑ j, u i ≫ (toKaroubi _).map ((Mat_.embedding C).map (m i j)) ≫ v j := by
    refine Karoubi.hom_ext _ _ ?_
    let ev : (F ⟶ G) →+ (F.X ⟶ G.X) :=
      { toFun := fun g => g.f, map_zero' := rfl, map_add' := fun _ _ => rfl }
    show f.f = ev (∑ i, ∑ j, u i ≫ (toKaroubi _).map ((Mat_.embedding C).map (m i j)) ≫ v j)
    rw [← h]
    conv_lhs => rw [← hm']
    simp only [Preadditive.comp_sum, Preadditive.sum_comp, map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    show F.p ≫ (pr i ≫ (Mat_.embedding C).map (m i j) ≫ inc j) ≫ G.p =
      (F.p ≫ pr i) ≫ (Mat_.embedding C).map (m i j) ≫ inc j ≫ G.p
    simp only [Category.assoc]
  rw [e]
  refine sum_mem fun i _ => sum_mem fun j _ => comp_mem_factorsThrough _ _ ?_
  exact map_mem_factorsThrough (Mat_.embedding C ⋙ toKaroubi _)
    (fun Y hY => ⟨Y, hY, rfl⟩) (hm i j)

end Canon

end
