import Canon.Lemmas.Supplements.CobordismAction.Proofs.Bending.CubicCells
import Canon.Lemmas.Supplements.CobordismAction.RoundSides

/-!
# The bowl is the unit of an adjunction

A disc whose circle is cut into the arcs on its left and those on its right cancels a saddle on
either side.  These are two configurations of framed bordisms whose common corner is the disc.  So
every theory with values in a target with duals sends the disc to the unit of an adjunction between
the arcs.

## Main results

* `Supplements.CubicPlane.areCornersJoined_bowl`: the corners of the configurations are joined.
* `Supplements.isUnitSquare_roundBowl`: **the disc in the round plane is a unit.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherBord HigherFusion
open CobordismLow CobordismSingularities
open SimplexCategory (δ)
open scoped ContDiff

noncomputable section

namespace Supplements

variable {q : SimplexCategory} {k m n : ℕ}

/-- The round plane is the plane with the round times. -/
theorem flatPlane_round {l : ℕ} {k : Fin 3 → ℕ}
    {g : ∀ i, Fin (k i + 1) →o Fin (roundLength n i + 1)} (hg : IsRoundSelection g) :
    flatPlane (isTimeMap_round_univ (l := l) hg) = roundPlane l hg :=
  Subtype.ext (Prod.ext rfl (funext fun β =>
    (graph_flatPlane _ β).trans (StrSimplex.graphInf_flat _ _).symm))

namespace CubicPlane

variable {γ : Fin (q.len + 1) →o Fin (k + 1)}

/-- The cuts around a minimum and a maximum on its left. -/
abbrev leftCuts : Fin (3 + 1) →o Fin 5 := cuts ![0, 1, 2, 3]

/-- The cuts around a minimum and a maximum on its right. -/
abbrev rightCuts : Fin (3 + 1) →o Fin 5 := cuts ![1, 2, 3, 4]

/-- A growing linear term cancels the maximum on the left. -/
theorem areSelections_left : AreSelections (2 / 9) 0 (2 / 9) 2 (leftCuts.comp outer.toOrderHom)
    (cuts ![0, 2]) := fun t ht => by
  have e : (2 / 9 : ℝ) + t * (2 / 9 - 2 / 9) = 2 / 9 ∧ (0 : ℝ) + t * (2 - 0) = t * 2 := by
    constructor <;> ring
  rw [e.1, e.2]
  exact .outer (mul_nonneg ht.1 zero_le_two) (by linarith [ht.2]) (by decide) (by decide)

/-- A falling linear term cancels the maximum on the right. -/
theorem areSelections_right : AreSelections (-(2 / 9)) (-0) (-(2 / 9)) (-2)
    (rightCuts.comp outer.toOrderHom) (cuts ![0, 2]) := fun t ht => by
  have e : -(2 / 9 : ℝ) + t * (-(2 / 9) - -(2 / 9)) = -(2 / 9) ∧
      -(0 : ℝ) + t * (-2 - -0) = -(t * 2) := by
    constructor <;> ring
  rw [e.1, e.2]
  exact .neg (.outer (mul_nonneg ht.1 zero_le_two) (by linarith [ht.2]) (by decide) (by decide))

section Corner

variable {c b c' b' : ℝ}

/-- **The bowls over all functions with small coefficient are joined.** -/
theorem areCornersJoined_bowl (hc : |c| ≤ 2 / 9) (hc' : |c'| ≤ 2 / 9) (hb : b = 0) (hb' : b' = 0)
    (hU : IsSelection c b (cuts ![1, 3]) (cuts ![0, 1]))
    (hU' : IsSelection c' b' (cuts ![1, 3]) (cuts ![0, 1]))
    (hz : IsSelection c b (cuts ![1, 2, 3]) (cuts ![1]))
    (hz' : IsSelection c' b' (cuts ![1, 2, 3]) (cuts ![1])) :
    AreCornersJoined (point hU γ) (point hU' γ) (point hz γ) (point hz' γ) := by
  subst hb hb'
  have h : ∀ t ∈ Set.Icc (0 : ℝ) 1, |c + t * (c' - c)| ≤ 2 / 9 := fun t ht => by
    have h₀ := abs_le.1 hc
    have h₁ := abs_le.1 hc'
    exact abs_le.2 ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  have key : ∀ {m n : ℕ} {α : Fin (m + 1) →o Fin 5} {β : Fin (n + 1) →o Fin 3},
      (∀ c : ℝ, |c| ≤ 2 / 9 → IsSelection c 0 α β) → AreSelections c 0 c' 0 α β := fun hs t ht => by
    rw [sub_self, mul_zero, add_zero]
    exact hs _ (h t ht)
  have hU := key (α := cuts ![1, 3]) (β := cuts ![0, 1]) fun c hc =>
    .corner hc (by decide) (by decide)
  have hz := key (α := cuts ![1, 2, 3]) (β := cuts ![1]) fun c hc =>
    .corner hc (by decide) (by decide)
  have hV := key (α := cuts ![1, 3]) (β := cuts ![1]) fun c hc =>
    .corner hc (by decide) (by decide)
  exact ⟨path hU _ _ γ, path hz _ _ γ,
    (cell_second (contDiff_between _ _) (contDiff_between _ _) hU.between _ hV.between
      (by decide)).trans (cell_first (contDiff_between _ _) (contDiff_between _ _) hz.between _
        hV.between (by decide)).symm⟩

end Corner

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- **The disc is the unit of an adjunction** in every theory. -/
theorem isUnitSquare_bowl (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    (f : PBordFrGamma 3 3 ⟶ Functor.curry.obj (Local.model C))
    (hU : IsSelection 0 0 (cuts ![1, 3]) (cuts ![0, 1]))
    (hz : IsSelection 0 0 (cuts ![1, 2, 3]) (cuts ![1])) :
    CobordismLow.DimensionTwo.DualPart.IsUnitSquare (isPlane_chainPlane hC q).isSegalSpace_row
      (isPlane_chainPlane hC q).isSegalSpace_column
      ((((labelPlaneMap q f).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) (point hU γ))
      (mapPoint (labelPlaneMap q f) (point hz γ)) := by
  have h₀ : IsSelection (2 / 9) 0 leftCuts (cuts ![1]) := .pair (by decide)
  have h₁ : IsSelection (2 / 9) 0 (leftCuts.comp (three 1).toOrderHom) (cuts ![0, 1]) :=
    .pair (by decide)
  have h₂ : IsSelection (-(2 / 9)) (-0) rightCuts (cuts ![1]) := .neg (.pair (by decide))
  have h₃ : IsSelection (-(2 / 9)) (-0) (rightCuts.comp (three 2).toOrderHom) (cuts ![0, 1]) :=
    .neg (.pair (by decide))
  have left := isConfiguration (γ := γ) (i := 2) (j := 0) (p := 1) (r := 2) h₀ h₁
    (.pair (by decide)) (.pair (by decide)) areSelections_left
    (.outer zero_le_two le_rfl (by decide) (by decide)) misses_critical_two misses_critical_left
      misses_critical_right misses_crossing_bottom misses_crossing_top
  have right := isConfiguration (γ := γ) (i := 0) (j := 2) (p := 2) (r := 1) h₂ h₃
    (.neg (.pair (by decide))) (.neg (.pair (by decide))) areSelections_right
    (.neg (.outer zero_le_two le_rfl (by decide) (by decide)))
      (misses_critical_two.neg.mono (fun _ => neg_mem_critical) le_rfl le_rfl)
      misses_critical_left.neg_critical
      misses_critical_right.neg_critical misses_crossing_bottom.neg_crossing
      misses_crossing_top.neg_crossing
  have hc : |(2 / 9 : ℝ)| ≤ 2 / 9 := by norm_num [abs_of_pos]
  have hc' : |(-(2 / 9) : ℝ)| ≤ 2 / 9 := (abs_neg _).trans_le hc
  have U : IsSelection (2 / 9) 0 (cuts ![1, 3]) (cuts ![0, 1]) :=
    .corner hc (by decide) (by decide)
  have z : IsSelection (2 / 9) 0 (cuts ![1, 2, 3]) (cuts ![1]) :=
    .corner hc (by decide) (by decide)
  have U' : IsSelection (-(2 / 9)) (-0) (cuts ![1, 3]) (cuts ![0, 1]) := .neg (.pair (by decide))
  have z' : IsSelection (-(2 / 9)) (-0) (cuts ![1, 2, 3]) (cuts ![1]) := .neg (.pair (by decide))
  have eU := point_first (q := q) (γ := γ) h₁ (δ 0) U (by decide)
  have ez := point_first (q := q) (γ := γ) h₀ (SimplexCategory.mkOfLeComp (n := 3) 1 2 3
    (by decide) (by decide)) z (by decide)
  have eU' := point_first (q := q) (γ := γ) h₃ (δ 2) U' (by decide)
  have ez' := point_first (q := q) (γ := γ) h₂ (SimplexCategory.mkOfLeComp (n := 3) 0 1 2
    (by decide) (by decide)) z' (by decide)
  have hj := areCornersJoined_bowl (γ := γ) hc' hc neg_zero rfl U' U z' z
  have key := isUnitSquare_chainPlane hC hD q f left right (by
    have e := congr (congr (congr (congrArg AreCornersJoined eU') eU) ez') ez
    exact e.mpr hj)
  have hj' := (areCornersJoined_bowl (γ := γ) hc (by norm_num) rfl rfl U hU z hz).map
    (labelPlaneMap q f)
  refine isUnitSquare_of_areCornersJoined hj' ?_
  exact (congrArg₂ (fun u v => CobordismLow.DimensionTwo.DualPart.IsUnitSquare
    (isPlane_chainPlane hC q).isSegalSpace_row (isPlane_chainPlane hC q).isSegalSpace_column
      ((((labelPlaneMap q f).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) u)
      (mapPoint (labelPlaneMap q f) v)) eU ez).mp key


section Round

variable {α : Fin (m + 1) →o Fin 5} {β : Fin (n + 1) →o Fin 3}
  {g : ∀ i, Fin (labelLength q m n i + 1) →o Fin (roundLength k i + 1)}

/-- Without cubic and linear term the surface is the round plane. -/
theorem point_eq_roundPlane (h : IsSelection 0 0 α β) (hg : IsRoundSelection g)
    (h₀ : ∀ j, α j = 1 ∧ g 0 j = (0 : Fin 4) ∨ α j = 2 ∧ g 0 j = (2 : Fin 4) ∨
      α j = 3 ∧ g 0 j = (3 : Fin 4))
    (h₁ : ∀ j, β j = g 1 j) (h₁' : ∀ j, β j ≠ 2) (h₂ : g 2 = γ) :
    point h γ = roundPlane 0 hg := by
  have hI : (fun i => (intervals k 0 i).reindex (selection α β γ i)) =
      fun i => (roundIntervals k 0 i).reindex (g i) := by
    funext i
    match i with
    | 0 =>
      have e : ∀ j, crossLeft (α j) = (![-2, -11 / 32, -1 / 8, 1] : Fin 4 → ℝ) (g 0 j) ∧
          crossRight (α j) = (![-1, -5 / 16, 1 / 8, 2] : Fin 4 → ℝ) (g 0 j) := fun j => by
        rcases h₀ j with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
        all_goals
          rw [h]
          exact ⟨(congrArg (![-2, -11 / 32, -1 / 8, 1] : Fin 4 → ℝ) h').symm,
            (congrArg (![-1, -5 / 16, 1 / 8, 2] : Fin 4 → ℝ) h').symm⟩
      exact IntSimplex.ext (funext fun j => funext fun _ => (e j).1)
        (funext fun j => funext fun _ => (e j).2)
    | 1 =>
      have e : ∀ j, levelLeft (β j) = (![-3, -1 / 2, 2] : Fin 3 → ℝ) (g 1 j) ∧
          levelRight (β j) = (![-2, 1 / 2, 3] : Fin 3 → ℝ) (g 1 j) := fun j => by
        have h := h₁' j
        rw [← h₁ j]
        generalize β j = x at h
        fin_cases x
        exacts [⟨rfl, rfl⟩, ⟨rfl, rfl⟩, absurd rfl h]
      exact IntSimplex.ext (funext fun j => funext fun _ => (e j).1)
        (funext fun j => funext fun _ => (e j).2)
    | 2 => exact congrArg (HigherTangle.standardIntervals k 0).reindex h₂.symm
  refine (flatPlane_congr _ (isTimeMap_round_univ hg) hI fun u s => ?_).trans
    (flatPlane_round hg)
  refine congrArg (fun t => ![u 0 / 2, t, u 2]) ?_
  change u 1 ^ 2 + (u 0 ^ 2 + 0 * u 0 ^ 3 + 0 * u 0 - 1) = u 0 ^ 2 + u 1 ^ 2 - 1
  ring

end Round

end CubicPlane

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- **The bowl is the unit of an adjunction.**  Every theory of framed bordisms with values in a
target with duals sends the disc in the round plane, with its circle cut into the arcs on the left
and those on the right, to the unit of an adjunction between 1-morphisms. -/
theorem isUnitSquare_roundBowl (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    (f : PBordFrGamma 3 3 ⟶ Functor.curry.obj (Local.model C))
    {g : ∀ i, Fin (labelLength q 1 1 i + 1) →o Fin (roundLength k i + 1)}
    {g' : ∀ i, Fin (labelLength q 2 0 i + 1) →o Fin (roundLength k i + 1)}
    (hg : IsRoundSelection g) (hg' : IsRoundSelection g')
    (h₀ : ∀ j, g 0 j = (![0, 3] : Fin 2 → Fin 4) j) (h₁ : ∀ j, g 1 j = (![0, 1] : Fin 2 → Fin 3) j)
    (h₀' : ∀ j, g' 0 j = (![0, 2, 3] : Fin 3 → Fin 4) j) (h₁' : g' 1 0 = (1 : Fin 3))
    (h₂ : g' 2 = g 2) :
    CobordismLow.DimensionTwo.DualPart.IsUnitSquare (isPlane_chainPlane hC q).isSegalSpace_row
      (isPlane_chainPlane hC q).isSegalSpace_column
      ((((labelPlaneMap q f).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) (roundPlane 0 hg))
      (mapPoint (labelPlaneMap q f) (roundPlane 0 hg')) := by
  have hU : CubicPlane.IsSelection 0 0 (CubicPlane.cuts ![1, 3]) (CubicPlane.cuts ![0, 1]) :=
    .corner (by norm_num) (by decide) (by decide)
  have hz : CubicPlane.IsSelection 0 0 (CubicPlane.cuts ![1, 2, 3]) (CubicPlane.cuts ![1]) :=
    .corner (by norm_num) (by decide) (by decide)
  have eU : CubicPlane.point hU (g 2) = roundPlane 0 hg :=
    CubicPlane.point_eq_roundPlane hU hg (fun j => match j with
      | 0 => .inl ⟨rfl, h₀ 0⟩
      | 1 => .inr (.inr ⟨rfl, h₀ 1⟩)) (fun j => (h₁ j).symm) (by decide) rfl
  have ez : CubicPlane.point hz (g 2) = roundPlane 0 hg' :=
    CubicPlane.point_eq_roundPlane hz hg' (fun j => match j with
      | 0 => .inl ⟨rfl, h₀' 0⟩
      | 1 => .inr (.inl ⟨rfl, h₀' 1⟩)
      | 2 => .inr (.inr ⟨rfl, h₀' 2⟩)) (fun j => by
        obtain rfl := Subsingleton.elim (α := Fin 1) j 0
        exact h₁'.symm) (by decide) h₂
  exact eU ▸ ez ▸ CubicPlane.isUnitSquare_bowl hC hD f hU hz

end Supplements
