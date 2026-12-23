import Canon.Lemmas.Supplements.CobordismAction.Proofs.SnakeSlabs

/-!
# The half turn of a framed strip is a coevaluation

A strip of the framed bordism category that comes in and turns back is a morphism from the unit to
two objects, and the two ways to continue it to a strip that turns twice are two configurations with
this corner.  So every theory with values in a target with duals sends it to a coevaluation.

## Main results

* `Supplements.isUnitSquare_roundPlane`
* `Supplements.isIdle_roundHalves`: the two strips do nothing in the first direction.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherFusion HigherCat
open HigherCat.Bridge CobordismLow CobordismSingularities

noncomputable section

namespace Supplements

variable {κ : Fin 3 → SimplexCategory} {n m a : ℕ}

section Corner

variable {δ : ℝ} {g₁ : κ 1 ⟶ ⦋2⦌} {g₂ : κ 2 ⟶ ⦋n⦌} {φ : ⦋a⦌ ⟶ ⦋2⦌} (hδ : |δ| = 1)
  (hg : g₁.toOrderHom 0 ≠ 0)
  {g : ∀ i, Fin (((sliceFunctor 0 κ).obj ⦋a⦌ i).len + 1) →o Fin (roundLength n i + 1)}

/-- Up to the second interval the intervals of the round plane are those of the strip. -/
theorem reindex_planeSelection_eq (h₀ : ∀ j, (g 0 j : ℕ) = φ.toOrderHom j)
    (hφ : φ.toOrderHom (Fin.last a) ≤ 1) (h₁ : g 1 = g₁.toOrderHom) (h₂ : g 2 = g₂.toOrderHom) :
    (fun i => (snakeIntervals n 0 i).reindex (planeSelection φ g₁ g₂ i)) =
      fun i => (roundIntervals n 0 i).reindex (g i) := by
  funext i
  match i with
  | 0 =>
    have h : ∀ j, (![-2, -11 / 32, 4] : Fin 3 → ℝ) (φ.toOrderHom j) =
        (![-2, -11 / 32, -1 / 8, 1] : Fin 4 → ℝ) (g 0 j) ∧
      (![-1, -5 / 16, 5] : Fin 3 → ℝ) (φ.toOrderHom j) =
        (![-1, -5 / 16, 1 / 8, 2] : Fin 4 → ℝ) (g 0 j) := fun j => by
      have h₁ := (φ.toOrderHom.monotone (Fin.le_last j)).trans hφ
      have h₂ := h₀ j
      generalize φ.toOrderHom j = x at h₁ h₂
      generalize (g 0 j : Fin 4) = y at h₂
      obtain rfl : y = Fin.castSucc x := Fin.ext h₂
      change Fin 3 at x
      fin_cases x
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact absurd h₁ (by decide)
    exact IntSimplex.ext (funext fun j => funext fun _ => (h j).1)
      (funext fun j => funext fun _ => (h j).2)
  | 1 => exact congrArg (levelIntervals 0).reindex h₁.symm
  | 2 => exact congrArg (HigherTangle.standardIntervals n 0).reindex h₂.symm

/-- A part of the strip up to the second interval that leaves out the first strand is a part of the
round plane. -/
theorem cutSnake_eq_round (h₀ : ∀ j, (g 0 j : ℕ) = φ.toOrderHom j)
    (hφ : φ.toOrderHom (Fin.last a) ≤ 1) (h₁ : g 1 = g₁.toOrderHom) (h₂ : g 2 = g₂.toOrderHom)
    (hr : IsRoundSelection g) {b b' : Fin (m + 1) → EReal} (h : IsCutting δ g₁ g₂ φ b)
    (hb : Monotone b')
    (hmiss : MissesPlanes (fun i => (roundIntervals n 0 i).reindex (g i)) roundTime b')
    (hbb : ∀ β : Fin m, ∀ s : ℝ, |s| < 2 → ((s : EReal) ∈ Set.Ioo (b β.castSucc) (b β.succ) ↔
      (s : EReal) ∈ Set.Ioo (b' β.castSucc) (b' β.succ)))
    (hbδ : ∀ β : Fin m, ∀ s : ℝ, (s : EReal) ∈ Set.Ioo (b β.castSucc) (b β.succ) → δ * s < 3) :
    cutSnake hδ hg h = (slabTuple (isTimeMap_round_univ hr) hb hmiss).framed :=
  framed_slabTuple_eq_round (g := planeSelection φ g₁ g₂) hδ hg hφ
    (reindex_planeSelection_eq h₀ hφ h₁ h₂) hbb hbδ _ _ _ _ _ _

end Corner

/-- A square and the triangle on its end form a corner that is joined to itself. -/
theorem areCornersJoined_refl {X : SimplicialObject (SimplicialObject SSet.{0})}
    {U : ((X _⦋1⦌) _⦋1⦌) _⦋0⦌} {z : levelPoint X 2}
    (h : ((X _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) U =
      ((X.map (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋0⦌)).app (op ⦋0⦌) z) :
    AreCornersJoined U U z z := by
  refine ⟨SSet.Edge.id U, SSet.Edge.id z, ?_⟩
  have key : ∀ {A B : SSet.{0}} (f : A ⟶ B) (x : A _⦋0⦌),
      f.app (op ⦋1⦌) (SSet.Edge.id x).edge = (SSet.Edge.id (f.app (op ⦋0⦌) x)).edge :=
    fun f x => congrArg SSet.Edge.edge (SSet.Edge.map_id x f)
  rw [key, key, h]

section Target

variable {g : ∀ i, Fin (((sliceFunctor 0 κ).obj ⦋1⦌ i).len + 1) →o Fin (roundLength n i + 1)}
  {g' : ∀ i, Fin (((sliceFunctor 0 κ).obj ⦋0⦌ i).len + 1) →o Fin (roundLength n i + 1)}

/-- **The two sides of the annulus are idle** in the first direction, and so is each of them. -/
theorem isIdle_roundHalves (hg : IsInnerSelection g) :
    CobordismSingularities.IsIdle (bordPlane κ _⦋2⦌) (roundHalves 0 hg) :=
  (isIdle_roundHalfTuple hg).isIdle

/-- **The half turn is a coevaluation.**  Every theory of framed bordisms with values in a target
with duals sends the left arcs of the round plane, with the two strips at their end, to the unit of
an adjunction between two objects. -/
theorem isUnitSquare_roundPlane {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    (f : PBordFrGamma 3 3 ⟶ Functor.curry.obj (Local.model C)) (hr : IsRoundSelection g)
    (hr' : IsInnerSelection g') (hg : g 1 0 ≠ (0 : Fin 3)) (h₀ : ∀ j, (g 0 j : ℕ) = j)
    (h₀' : (g' 0 0 : ℕ) = 1) (h₁ : g' 1 = g 1) (h₂ : g' 2 = g 2) :
    CobordismLow.DimensionTwo.DualPart.IsUnitSquare
      (fun a => (isCompleteSegalSpace_tensorPlane_row κ
        (Local.isSymmetricMonoidalComplete_curry_model hC) a).1)
      (isSegalSpace_tensorPlane_column κ (Local.isSymmetricMonoidalComplete_curry_model hC))
      (((((tensorPlane κ).map f).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) (roundPlane 0 hr))
      (mapPoint ((tensorPlane κ).map f) (roundHalves 0 hr')) := by
  let g₁ : κ 1 ⟶ ⦋2⦌ := SimplexCategory.Hom.mk (g 1)
  let g₂ : κ 2 ⟶ ⦋n⦌ := SimplexCategory.Hom.mk (g 2)
  have hg₁ : g₁.toOrderHom 0 ≠ 0 := hg
  have hz : IsCutting (-1) g₁ g₂ (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)
      ![⊥, ((-3 : ℝ) : EReal), ((0 : ℝ) : EReal), ⊤] := by
    refine isCutting_of hg₁ (Fin.monotone_iff_le_succ.2 fun i => ?_) fun j => ?_
    · fin_cases i
      exacts [bot_le, EReal.coe_le_coe_iff.2 (by norm_num), le_top]
    · fin_cases j
      exacts [.inl rfl, .inr (.inr (.inl ⟨-3, rfl, by norm_num, le_rfl⟩)),
        .inr (.inr (.inr ⟨rfl, le_rfl⟩)), .inr (.inl rfl)]
  have hz' : IsCutting 1 g₁ g₂ (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)
      ![⊥, ((0 : ℝ) : EReal), ((3 : ℝ) : EReal), ⊤] := by
    refine isCutting_of hg₁ (Fin.monotone_iff_le_succ.2 fun i => ?_) fun j => ?_
    · fin_cases i
      exacts [bot_le, EReal.coe_le_coe_iff.2 (by norm_num), le_top]
    · fin_cases j
      exacts [.inl rfl, .inr (.inr (.inr ⟨rfl, le_rfl⟩)),
        .inr (.inr (.inl ⟨3, rfl, by norm_num, le_rfl⟩)), .inr (.inl rfl)]
  have h := isConfiguration_cutSnake (p := 1) (q := 2) (i := 2) (j := 0) (t := -3) (by simp) hg₁
    (by norm_num) hz rfl rfl (fun s h => by linarith [EReal.coe_lt_coe_iff.1 h.2])
      (fun s h => by linarith [EReal.coe_lt_coe_iff.1 h.2])
      (fun s h => by linarith [EReal.coe_lt_coe_iff.1 h.1])
      fun s h => by linarith [EReal.coe_lt_coe_iff.1 h.1]
  have h' := isConfiguration_cutSnake (p := 2) (q := 1) (i := 0) (j := 2) (t := 3) (by simp) hg₁
    (by norm_num) hz' rfl rfl (fun s h => by linarith [EReal.coe_lt_coe_iff.1 h.1])
      (fun s h => by linarith [EReal.coe_lt_coe_iff.1 h.1])
      (fun s h => by linarith [EReal.coe_lt_coe_iff.1 h.2])
      fun s h => by linarith [EReal.coe_lt_coe_iff.1 h.2]
  -- the common corner
  have hφ : ∀ j, (g 0 j : ℕ) = (SimplexCategory.δ (2 : Fin 3)).toOrderHom j := fun j =>
    (h₀ j).trans (by
      change Fin 2 at j
      fin_cases j <;> rfl)
  have hφ' : ∀ j, (g' 0 j : ℕ) = (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).toOrderHom j := fun j => by
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) j 0
    exact h₀'
  have hU := isCutting_lower (g₂ := g₂) (δ := -1) (t := -3) (φ := SimplexCategory.δ (2 : Fin 3)) hg₁
    (by norm_num) le_rfl
  have hU' := isCutting_lower (g₂ := g₂) (δ := 1) (t := 3) (φ := SimplexCategory.δ (2 : Fin 3)) hg₁
    (by norm_num) le_rfl
  have e : ((((bordPlane κ).δ (0 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌)
      (cutSnake (by simp) hg₁ hU)) = roundPlane 0 hr := by
    refine (cutSnake_labels _ _ hU _ (hU.comp (SimplexCategory.δ 0)) rfl).trans
      ((cutSnake_eq_round _ _ hφ le_rfl rfl rfl hr _ monotone_bot_top missesPlanes_bot_top
        (fun β s hs => ?_) fun β s hs => ?_).trans (framed_slabTuple_eq_roundPlane hr))
    all_goals obtain rfl := Subsingleton.elim β 0
    · exact iff_of_true ⟨EReal.coe_lt_coe_iff.2 (by linarith [(abs_lt.1 hs).1]), EReal.coe_lt_top _⟩
        ⟨EReal.bot_lt_coe _, EReal.coe_lt_top _⟩
    · linarith [EReal.coe_lt_coe_iff.1 hs.1]
  have e' : ((((bordPlane κ).δ (2 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌)
      (cutSnake (by simp) hg₁ hU')) = roundPlane 0 hr := by
    refine (cutSnake_labels _ _ hU' _ (hU'.comp (SimplexCategory.δ 2)) rfl).trans
      ((cutSnake_eq_round _ _ hφ le_rfl rfl rfl hr _ monotone_bot_top missesPlanes_bot_top
        (fun β s hs => ?_) fun β s hs => ?_).trans (framed_slabTuple_eq_roundPlane hr))
    all_goals obtain rfl := Subsingleton.elim β 0
    · exact iff_of_true ⟨EReal.bot_lt_coe _, EReal.coe_lt_coe_iff.2 (by linarith [(abs_lt.1 hs).2])⟩
        ⟨EReal.bot_lt_coe _, EReal.coe_lt_top _⟩
    · linarith [EReal.coe_lt_coe_iff.1 hs.2]
  have t : triangleOf (bordPlane κ) (cutSnake (by simp) hg₁ hz) 1 2 3 = roundHalves 0 hr' := by
    refine (cutSnake_labels _ _ hz _ (hz.comp _) rfl).trans
      (cutSnake_eq_round (g₁ := g₁) (g₂ := g₂) _ _ hφ' le_rfl h₁ h₂ hr'.isRoundSelection _
        monotone_bot_zero_top hr'.missesPlanes (fun β s hs => ?_) fun β s hs => ?_)
    · match β with
      | 0 => exact ⟨fun h => ⟨EReal.bot_lt_coe _, h.2⟩, fun h =>
          ⟨EReal.coe_lt_coe_iff.2 (by linarith [(abs_lt.1 hs).1]), h.2⟩⟩
      | 1 => exact Iff.rfl
    · match β with
      | 0 => linarith [EReal.coe_lt_coe_iff.1 hs.1]
      | 1 => linarith [EReal.coe_lt_coe_iff.1 hs.1]
  have t' : triangleOf (bordPlane κ) (cutSnake (by simp) hg₁ hz') 0 1 2 = roundHalves 0 hr' := by
    refine (cutSnake_labels _ _ hz' _ (hz'.comp _) rfl).trans
      (cutSnake_eq_round (g₁ := g₁) (g₂ := g₂) _ _ hφ' le_rfl h₁ h₂ hr'.isRoundSelection _
        monotone_bot_zero_top hr'.missesPlanes (fun β s hs => ?_) fun β s hs => ?_)
    · match β with
      | 0 => exact Iff.rfl
      | 1 => exact ⟨fun h => ⟨h.1, EReal.coe_lt_top _⟩, fun h =>
          ⟨h.1, EReal.coe_lt_coe_iff.2 (by linarith [(abs_lt.1 hs).2])⟩⟩
    · match β with
      | 0 => linarith [EReal.coe_lt_coe_iff.1 hs.2]
      | 1 => linarith [EReal.coe_lt_coe_iff.1 hs.2]
  have hend : ((bordPlane κ _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌)
      (roundPlane 0 hr) = (((bordPlane κ).map (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋0⦌)).app
        (op ⦋0⦌) (roundHalves 0 hr') := by
    have hφ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ SimplexCategory.δ (2 : Fin 3) =
      SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 := by decide
    have hc := hφ ▸ (hU.comp (SimplexCategory.δ 0)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
    rw [← e, ← t]
    exact (congrArg _ (cutSnake_labels _ _ hU _ (hU.comp (SimplexCategory.δ 0)) rfl)).trans
      ((cutSnake_map _ _ _ _ hc hφ).trans ((congrArg _ (cutSnake_labels _ _ hz _ (hz.comp _)
        rfl)).trans (cutSnake_labels _ _ _ (SimplexCategory.δ 1) hc (by
          funext x
          fin_cases x <;> rfl))).symm)
  have hj := areCornersJoined_refl hend
  have key := isUnitSquare_tensorPlane κ hC hD f h h' (by
    rw [t, t']
    exact (congrArg₂ (fun U U' => AreCornersJoined (X := bordPlane κ) U U' (roundHalves 0 hr')
      (roundHalves 0 hr')) e' e).mpr hj)
  rw [t] at key
  exact (congrArg (fun U => CobordismLow.DimensionTwo.DualPart.IsUnitSquare _ _
    (((((tensorPlane κ).map f).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) U) _) e).mp key

end Target

end Supplements
