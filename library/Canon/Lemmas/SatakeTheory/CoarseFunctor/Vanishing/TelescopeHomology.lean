import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Nilpotence

/-!
# Homology of a telescope

A homological functor that keeps countable coproducts turns the telescope of a sequence into the
colimit of its values: each element comes from a term of the sequence, and an element of a term that
is zero in the telescope becomes zero after finitely many steps.

* `SatakeTheory.CoarseFunctor.exists_map_telescope_eq`: elements come from the terms.
* `SatakeTheory.CoarseFunctor.exists_map_step_eq_zero`: relations come from the terms.
-/

universe w v u t

open CategoryTheory Limits Pretriangulated Triangulated.CompactThick

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] {W : ℕ → C}
  {s : ∀ n, W n ⟶ W (n + 1)} {Z : C} {a : (∐ fun n : ULift.{w} ℕ => W n.down) ⟶ Z}

/-- The maps from the terms of a sequence to its telescope are compatible. -/
theorem stepTo_ι_comp (ha : telescopeMap W s ≫ a = 0) {n m : ℕ} (h : n ≤ m) :
    stepTo W s n m ≫ Sigma.ι (fun n : ULift.{w} ℕ => W n.down) ⟨m⟩ ≫ a =
      Sigma.ι (fun n : ULift.{w} ℕ => W n.down) ⟨n⟩ ≫ a := by
  induction h with
  | refl => rw [stepTo_self, Category.id_comp]
  | @step m h ih =>
    have h₁ := congrArg (Sigma.ι (fun n : ULift.{w} ℕ => W n.down) ⟨m⟩ ≫ ·) ha
    rw [telescopeMap, Sigma.ι_desc_assoc, Preadditive.sub_comp, comp_zero, sub_eq_zero,
      Category.assoc] at h₁
    rw [← stepTo_comp W s h, Category.assoc, ← h₁, ih]

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] {b : Z ⟶ (∐ fun n : ULift.{w} ℕ => W n.down)⟦(1 : ℤ)⟧}
  (hT : Triangle.mk (telescopeMap W s) a b ∈ distTriang C) (F : C ⥤ AddCommGrpCat.{t})
  [F.IsHomological] [PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) F]

include hT

/-- Elements of the value on a telescope come from the terms of the sequence. -/
theorem exists_map_telescope_eq (z : F.obj Z) :
    ∃ n y, F.map (Sigma.ι (fun n : ULift.{w} ℕ => W n.down) ⟨n⟩ ≫ a) y = z := by
  let Y := fun n : ULift.{w} ℕ => W n.down
  have hb : F.map b z = 0 := by
    refine eq_zero_of_map_sigmaProj (shiftFunctor C (1 : ℤ) ⋙ F) Y fun N => ?_
    rw [← telescopeMap_telescopeTo W s N.down, Functor.map_comp, ConcreteCategory.comp_apply]
    refine (congrArg _ ?_).trans (map_zero _)
    change F.map ((shiftFunctor C (1 : ℤ)).map (telescopeMap W s)) (F.map b z) = 0
    rw [← ConcreteCategory.comp_apply, ← F.map_comp]
    exact ConcreteCategory.congr_hom ((congrArg F.map
      (comp_distTriang_mor_zero₃₁ _ hT)).trans (F.map_zero _ _)) z
  obtain ⟨x, rfl⟩ : ∃ x : F.obj (∐ Y), F.map a x = z := (ShortComplex.ab_exact_iff _).1
    (F.map_distinguished_exact _ (rot_of_distTriang _ hT)) z hb
  have h {n m : ℕ} (hnm : n ≤ m) (y : F.obj (W n)) :
      F.map (Sigma.ι Y ⟨m⟩ ≫ a) (F.map (stepTo W s n m) y) = F.map (Sigma.ι Y ⟨n⟩ ≫ a) y := by
    rw [← ConcreteCategory.comp_apply, ← F.map_comp]
    exact congr(F.map $(stepTo_ι_comp (comp_distTriang_mor_zero₁₂ _ hT) hnm) y)
  let G : AddSubgroup (F.obj (∐ Y)) :=
    { carrier := {x | ∃ n y, F.map (Sigma.ι Y ⟨n⟩ ≫ a) y = F.map a x}
      zero_mem' := ⟨0, 0, by rw [map_zero, map_zero]⟩
      add_mem' := by
        rintro x x' ⟨n, y, hy⟩ ⟨n', y', hy'⟩
        exact ⟨max n n', F.map (stepTo W s n _) y + F.map (stepTo W s n' _) y', by
          rw [map_add, map_add, h (le_max_left n n'), h (le_max_right n n'), hy, hy']⟩
      neg_mem' := by
        rintro x ⟨n, y, hy⟩
        exact ⟨n, -y, by rw [map_neg, map_neg, hy]⟩ }
  have hG : G = ⊤ := eq_top_of_map_ι_mem F Y G fun j y => ⟨j.down, y, by
    rw [F.map_comp, ConcreteCategory.comp_apply]⟩
  exact (AddSubgroup.eq_top_iff' G).1 hG x

/-- An element of a term that is zero in the telescope becomes zero after finitely many steps. -/
theorem exists_map_step_eq_zero {n : ℕ} {y : F.obj (W n)}
    (hy : F.map (Sigma.ι (fun n : ULift.{w} ℕ => W n.down) ⟨n⟩ ≫ a) y = 0) :
    ∃ m, n ≤ m ∧ F.map (stepTo W s n m) y = 0 := by
  let Y := fun n : ULift.{w} ℕ => W n.down
  rw [F.map_comp, ConcreteCategory.comp_apply] at hy
  obtain ⟨x, hx⟩ : ∃ x : F.obj (∐ Y), F.map (telescopeMap W s) x = F.map (Sigma.ι Y ⟨n⟩) y :=
    (ShortComplex.ab_exact_iff _).1 (F.map_distinguished_exact _ hT) _ hy
  let G : AddSubgroup (F.obj (∐ Y)) :=
    { carrier := {x | ∃ N : ℕ, ∀ m, N ≤ m → F.map (sigmaProj Y ⟨m⟩) x = 0}
      zero_mem' := ⟨0, fun _ _ => map_zero _⟩
      add_mem' := by
        rintro x x' ⟨N, h⟩ ⟨N', h'⟩
        exact ⟨max N N', fun m hm => by
          rw [map_add, h m (le_of_max_le_left hm), h' m (le_of_max_le_right hm), add_zero]⟩
      neg_mem' := by
        rintro x ⟨N, h⟩
        exact ⟨N, fun m hm => by rw [map_neg, h m hm, neg_zero]⟩ }
  have hG : G = ⊤ := eq_top_of_map_ι_mem F Y G fun j z => ⟨j.down + 1, fun m hm => by
    rw [← ConcreteCategory.comp_apply, ← F.map_comp, ι_sigmaProj_of_ne, F.map_zero]
    · rfl
    · rintro rfl
      exact hm.not_gt (Nat.lt_succ_self _)⟩
  obtain ⟨N, hN⟩ : x ∈ G := (AddSubgroup.eq_top_iff' G).1 hG x
  refine ⟨max n N, le_max_left _ _, ?_⟩
  have h : Sigma.ι Y ⟨n⟩ ≫ telescopeTo W s (max n N) = stepTo W s n (max n N) := Sigma.ι_desc _ _
  rw [← h, F.map_comp, ConcreteCategory.comp_apply, ← hx, ← ConcreteCategory.comp_apply,
    ← F.map_comp, telescopeMap_telescopeTo, hN _ (le_max_right n N)]

end SatakeTheory.CoarseFunctor
