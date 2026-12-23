import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.TelescopeHomology

/-!
# The telescope of an endomorphism

On the telescope of an endomorphism of an object a homological functor that keeps countable
coproducts and makes the endomorphism idempotent has the image as value.

## Main results

* `CategoryTheory.Triangulated.exists_endomorphismImage`
-/

noncomputable section

universe w v u t

open CategoryTheory Limits Pretriangulated Triangulated.CompactThick SatakeTheory.CoarseFunctor

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **The telescope of an endomorphism**: on it every homological functor that keeps coproducts and
makes the endomorphism idempotent takes the image as value. -/
theorem exists_endomorphismImage {X : C} (T : X ⟶ X) : ∃ (E : C) (i : X ⟶ E),
    ∀ (F : C ⥤ AddCommGrpCat.{t}) [F.IsHomological]
      [PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) F],
        F.map T ≫ F.map T = F.map T → Function.Surjective (F.map i) ∧
          ∀ x, F.map i x = 0 ↔ F.map T x = 0 := by
  let W : ℕ → C := fun _ => X
  let s (n : ℕ) : W n ⟶ W (n + 1) := T
  obtain ⟨E, a, b, hT⟩ := distinguished_cocone_triangle (telescopeMap W s)
  let j (n : ℕ) : X ⟶ E := Sigma.ι (fun n : ULift.{w} ℕ => W n.down) ⟨n⟩ ≫ a
  have ha {n m : ℕ} (h : n ≤ m) : stepTo W s n m ≫ j m = j n :=
    stepTo_ι_comp (comp_distTriang_mor_zero₁₂ _ hT) h
  refine ⟨E, j 0, fun F _ _ h => ?_⟩
  have hF (m : ℕ) : F.map (stepTo W s 0 (m + 1)) = F.map T := by
    induction m with
    | zero => rw [← stepTo_comp W s le_rfl, stepTo_self, Category.id_comp]
    | succ m ih => rw [← stepTo_comp W s (Nat.zero_le _), F.map_comp, ih, h]
  have hj (m : ℕ) (x : F.obj X) : F.map (j (m + 1)) (F.map T x) = F.map (j 0) x := by
    rw [← hF m, ← ConcreteCategory.comp_apply, ← F.map_comp, ha (Nat.zero_le _)]
  refine ⟨fun z => ?_, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · obtain ⟨n, y, rfl⟩ := exists_map_telescope_eq hT F z
    have h₁ := ha (Nat.le_succ n)
    rw [← stepTo_comp W s le_rfl, stepTo_self, Category.id_comp] at h₁
    refine ⟨y, (hj n y).symm.trans ?_⟩
    rw [← ConcreteCategory.comp_apply, ← F.map_comp]
    exact congrArg (fun f => F.map f y) h₁
  · obtain ⟨m, -, hm⟩ := exists_map_step_eq_zero hT F hx
    cases m with
    | zero =>
      rw [stepTo_self, F.map_id] at hm
      exact (congrArg (F.map T) hm).trans (map_zero _)
    | succ m => rwa [hF] at hm
  · rw [← hj 0, hx, map_zero]

end CategoryTheory.Triangulated

end
