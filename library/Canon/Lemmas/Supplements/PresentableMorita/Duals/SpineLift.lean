import Canon.Lemmas.Supplements.PresentableMorita.Duals.SegalFamily

/-!
# Simplices extend along their spines

In a simplicial infinity-category with the Segal condition a family of simplices over a simplicial
subset extends as soon as its spine does.

## Main results

* `Supplements.IsSegalFamily.exists_lift`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

noncomputable section

namespace Supplements

variable (Φ : SimplicialObject SSet.{u})

/-- A vertex of the simplices. -/
abbrev vertexOf (n : ℕ) (j : Fin (n + 1)) : Φ _⦋n⦌ ⟶ Φ _⦋0⦌ :=
  Φ.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op

/-- An edge of the spine of the simplices. -/
abbrev spineOf (n : ℕ) (j : Fin n) : Φ _⦋n⦌ ⟶ Φ _⦋1⦌ :=
  Φ.map (SimplexCategory.mkOfLe j.castSucc j.succ j.castSucc_le_succ).op

/-- The vertex of an object is the object. -/
theorem vertexOf_zero : vertexOf Φ 0 0 = 𝟙 _ := by
  rw [vertexOf, SimplexCategory.const_eq_id, op_id, Φ.map_id]

/-- The first vertex of an arrow. -/
theorem vertexOf_one_zero : vertexOf Φ 1 0 = Φ.δ 1 :=
  congrArg (fun θ => Φ.map (Quiver.Hom.op θ))
    (by decide : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1)

/-- The last vertex of an arrow. -/
theorem vertexOf_one_one : vertexOf Φ 1 1 = Φ.δ 0 :=
  congrArg (fun θ => Φ.map (Quiver.Hom.op θ))
    (by decide : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0)

/-- The spine of an arrow is the arrow. -/
theorem spineOf_one : spineOf Φ 1 0 = 𝟙 _ := by
  refine (congrArg (fun θ => Φ.map (Quiver.Hom.op θ)) ?_).trans (Φ.map_id _)
  ext i
  fin_cases i <;> rfl

variable {Φ}

/-- A vertex of a simplex of its last face. -/
theorem δ_zero_vertexOf (n : ℕ) (j : Fin (n + 1)) :
    Φ.δ (0 : Fin (n + 2)) ≫ vertexOf Φ n j = vertexOf Φ (n + 1) j.succ := by
  refine (Φ.map_comp _ _).symm.trans (congrArg (fun θ => Φ.map (Quiver.Hom.op θ)) ?_)
  exact SimplexCategory.const_comp _ _ _

/-- The spine of the last face. -/
theorem δ_zero_spineOf (n : ℕ) (j : Fin n) :
    Φ.δ (0 : Fin (n + 2)) ≫ spineOf Φ n j = spineOf Φ (n + 1) j.succ := by
  refine (Φ.map_comp _ _).symm.trans (congrArg (fun θ => Φ.map (Quiver.Hom.op θ)) ?_)
  ext i
  fin_cases i <;> rfl

/-- The first vertex of an edge of the spine. -/
theorem spineOf_δ_one (n : ℕ) (j : Fin n) :
    spineOf Φ n j ≫ Φ.δ 1 = vertexOf Φ n j.castSucc := by
  refine (Φ.map_comp _ _).symm.trans (congrArg (fun θ => Φ.map (Quiver.Hom.op θ)) ?_)
  ext i
  fin_cases i
  rfl

/-- The second vertex of an edge of the spine. -/
theorem spineOf_δ_zero (n : ℕ) (j : Fin n) :
    spineOf Φ n j ≫ Φ.δ 0 = vertexOf Φ n j.succ := by
  refine (Φ.map_comp _ _).symm.trans (congrArg (fun θ => Φ.map (Quiver.Hom.op θ)) ?_)
  ext i
  fin_cases i
  rfl

/-- Simplices extend along their spines. -/
theorem IsSegalFamily.exists_lift (hΦ : IsSegalFamily Φ) {K L : SSet.{u}} (i : K ⟶ L) [Mono i]
    (n : ℕ) : ∀ (u : K ⟶ Φ _⦋n⦌) (p : Fin (n + 1) → (L ⟶ Φ _⦋0⦌)) (v : Fin n → (L ⟶ Φ _⦋1⦌)),
      (∀ j, i ≫ p j = u ≫ vertexOf Φ n j) → (∀ j, i ≫ v j = u ≫ spineOf Φ n j) →
      (∀ j, v j ≫ Φ.δ 1 = p j.castSucc) → (∀ j, v j ≫ Φ.δ 0 = p j.succ) →
      ∃ w : L ⟶ Φ _⦋n⦌, i ≫ w = u ∧ (∀ j, w ≫ vertexOf Φ n j = p j) ∧
        ∀ j, w ≫ spineOf Φ n j = v j := by
  induction n with
  | zero =>
    intro u p v hp hv h₁ h₀
    refine ⟨p 0, ?_, fun j => ?_, fun j => j.elim0⟩
    · rw [hp, vertexOf_zero, Category.comp_id]
    · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      rw [vertexOf_zero, Category.comp_id]
  | succ n ih =>
    intro u p v hp hv h₁ h₀
    rcases n with _ | n
    · refine ⟨v 0, ?_, fun j => ?_, fun j => ?_⟩
      · rw [hv, spineOf_one, Category.comp_id]
      · fin_cases j
        · exact (congrArg (v 0 ≫ ·) (vertexOf_one_zero Φ)).trans (h₁ 0)
        · exact (congrArg (v 0 ≫ ·) (vertexOf_one_one Φ)).trans (h₀ 0)
      · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
        rw [spineOf_one, Category.comp_id]
    · obtain ⟨w, hw, hwp, hwv⟩ := ih (u ≫ Φ.δ 0) (fun j => p j.succ) (fun j => v j.succ)
        (fun j => by rw [hp, Category.assoc, δ_zero_vertexOf])
        (fun j => by rw [hv, Category.assoc, δ_zero_spineOf]) (fun j => h₁ j.succ)
        (fun j => h₀ j.succ)
      have := hΦ.rlp_lift n i inferInstance
      have hs : v 0 ≫ Φ.δ (0 : Fin 2) = w ≫ vertexOf Φ (n + 1) 0 := (h₀ 0).trans (hwp 0).symm
      have sq : CommSq u i (pullback.lift _ _ (firstEdge_lastFace Φ n))
          (pullback.lift (v 0) w hs) := ⟨by
        refine pullback.hom_ext ?_ ?_ <;> rw [Category.assoc, Category.assoc]
        · exact (congrArg (u ≫ ·) (pullback.lift_fst _ _ _)).trans
            ((hv 0).symm.trans (congrArg (i ≫ ·) (pullback.lift_fst _ _ hs).symm))
        · exact (congrArg (u ≫ ·) (pullback.lift_snd _ _ _)).trans
            (hw.symm.trans (congrArg (i ≫ ·) (pullback.lift_snd _ _ hs).symm))⟩
      have e₁ : sq.lift ≫ spineOf Φ (n + 2) 0 = v 0 :=
        (congrArg (sq.lift ≫ ·) (pullback.lift_fst _ _ (firstEdge_lastFace Φ n)).symm).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst _ _) sq.fac_right).trans
            (pullback.lift_fst _ _ _)))
      have e₀ : sq.lift ≫ Φ.δ (0 : Fin (n + 3)) = w :=
        (congrArg (sq.lift ≫ ·) (pullback.lift_snd _ _ (firstEdge_lastFace Φ n)).symm).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.snd _ _) sq.fac_right).trans
            (pullback.lift_snd _ _ _)))
      refine ⟨sq.lift, sq.fac_left, Fin.cases ?_ fun j => ?_, Fin.cases e₁ fun j => ?_⟩
      · exact (congrArg (sq.lift ≫ ·) (spineOf_δ_one (n + 2) 0).symm).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Φ.δ 1) e₁).trans (h₁ 0)))
      · rw [← δ_zero_vertexOf, ← Category.assoc, e₀, hwp]
      · rw [← δ_zero_spineOf, ← Category.assoc, e₀, hwv]

end Supplements

end
