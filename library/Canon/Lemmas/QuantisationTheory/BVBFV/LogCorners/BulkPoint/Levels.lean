/-
A new point in the units of a level of a tree.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.BulkPoint.ChangeOfVariables
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.BulkPoint.Pullback
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.BulkPoint.Weights

/-!
# A new point in the units of a level

A new point at `v` in units of a level of a tree is the centre of the level plus its scale times
`v`.  Away from the children of the level the configurations with it are given by the tree with
the point as one more child, and, where the point approaches the hyperplane, by that with the
cluster of the point alone bound to it.

## Main definitions

* `QuantisationTheory.BVBFV.ModelTree.levelPoint`: the new point.
* `QuantisationTheory.BVBFV.ModelTree.levelDomain`: the vectors above the hyperplane.
* `QuantisationTheory.BVBFV.ModelTree.levelConfiguration`: the configurations with the point.

## Main results

* `QuantisationTheory.BVBFV.ModelTree.exists_isLogSmoothOn_levelConfiguration`: they pull forms
  with logarithmic corners back to forms smooth up to logarithms.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {P : Type} [DecidableEq P] [Fintype P] {wall : Finset P} {n q : ℕ}
  {U : Set (EuclideanSpace ℝ (Fin (n + 1)))}
  {Ω : (Option P → EuclideanSpace ℝ (Fin (n + 1))) →
    (Option P → EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin q]→L[ℝ] ℝ}

namespace ModelTree

variable (𝒯 : ModelTree P wall)

/-- The scale of a level, one for the whole space. -/
def levelScale (E : WithTop (PointCluster P)) (c : TreeCoords P n) : ℝ :=
  E.recTopCoe 1 fun Q => 𝒯.ratio Q ⊤ c

/-- The centre of a level, zero for the whole space. -/
def levelCentre (E : WithTop (PointCluster P)) (c : TreeCoords P n) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  E.recTopCoe 0 fun Q => 𝒯.offset Q ⊤ c

/-- The point at `v` in units of a level. -/
def levelPoint (E : WithTop (PointCluster P)) (c : TreeCoords P n)
    (v : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  𝒯.levelCentre E c + 𝒯.levelScale E c • v

/-- The configuration with the new point at `z.2` in units of a level. -/
def levelConfiguration (E : WithTop (PointCluster P))
    (z : TreeCoords P n × EuclideanSpace ℝ (Fin (n + 1))) :
    Option P → EuclideanSpace ℝ (Fin (n + 1)) :=
  insertPoint (𝒯.levelPoint E z.1 z.2) (𝒯.position z.1)

/-- The vectors giving points above the hyperplane when the level is bound to it. -/
def levelDomain (E : WithTop (PointCluster P)) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {v | (∀ Q : PointCluster P, E = Q → Q.2 = true) → 0 < v 0}

theorem contDiff_levelScale (E : WithTop (PointCluster P)) :
    ContDiff ℝ ∞ (𝒯.levelScale (n := n) E) := by
  cases E
  exacts [contDiff_const, 𝒯.contDiff_ratio _ _]

theorem contDiff_levelCentre (E : WithTop (PointCluster P)) :
    ContDiff ℝ ∞ (𝒯.levelCentre (n := n) E) := by
  cases E
  exacts [contDiff_const, 𝒯.contDiff_offset _ _]

theorem contDiff_levelPoint (E : WithTop (PointCluster P)) :
    ContDiff ℝ ∞ fun z : TreeCoords P n × EuclideanSpace ℝ (Fin (n + 1)) =>
      𝒯.levelPoint E z.1 z.2 :=
  ((𝒯.contDiff_levelCentre E).comp contDiff_fst).add
    (((𝒯.contDiff_levelScale E).comp contDiff_fst).smul contDiff_snd)

theorem contDiff_levelConfiguration (E : WithTop (PointCluster P)) :
    ContDiff ℝ ∞ (𝒯.levelConfiguration (n := n) E) := by
  refine contDiff_pi.2 fun o => ?_
  cases o
  exacts [𝒯.contDiff_levelPoint E, (𝒯.contDiff_position _).comp contDiff_fst]

omit [Fintype P] in
theorem levelScale_pos {c : TreeCoords P n} (hc : ∀ B ∈ 𝒯.nodes, 0 < c.1 B)
    (E : WithTop (PointCluster P)) : 0 < 𝒯.levelScale E c := by
  cases E
  exacts [one_pos, 𝒯.ratio_pos hc]

variable {E : WithTop (PointCluster P)} (hE : 𝒯.IsTreeLevel E)

/-- The coordinates of the tree with one more child give the configuration. -/
theorem position_childCoords (z : TreeCoords P n × EuclideanSpace ℝ (Fin (n + 1))) :
    (𝒯.insertChild E hE).position (childCoords wall z) = 𝒯.levelConfiguration E z := by
  obtain ⟨c, v⟩ := z
  funext o
  cases o with
  | none =>
    rw [𝒯.position_childCoords_none hE]
    rcases eq_or_ne_top E with rfl | ⟨Q, rfl⟩
    · exact ((zero_add _).trans (one_smul ℝ v)).symm
    · rfl
  | some i => exact 𝒯.position_childCoords_some hE i

include hE in
/-- At vanishing scales the new point is at the level. -/
theorem levelPoint_of_eq_zero {c : TreeCoords P n} (hc : ∀ B ∈ 𝒯.nodes, c.1 B = 0)
    {Q : PointCluster P} (hQ : E = Q) (v : EuclideanSpace ℝ (Fin (n + 1))) {i : P} (hi : i ∈ Q.1) :
    𝒯.levelPoint E c v = 𝒯.position c i := by
  subst hQ
  have h0 : 𝒯.ratio Q ⊤ c = 0 := Finset.prod_eq_zero
    (Finset.mem_filter.2 ⟨hE Q rfl, le_rfl, fun h => WithTop.coe_ne_top (top_le_iff.1 h)⟩)
    (hc Q (hE Q rfl))
  rw [𝒯.position_eq (𝒯.leafCluster_le_of_mem (𝒯.node_mem_items (hE Q rfl)) hi)]
  change 𝒯.offset Q ⊤ c + 𝒯.ratio Q ⊤ c • v = _
  rw [h0, zero_smul, zero_smul]

include hE in
/-- **The configurations with a new child of a level**, near a vector away from its children. -/
theorem exists_isLogSmoothOn_levelConfiguration
    (hΩ : IsHalfSpaceLogForm (wall.map Embedding.some) U Ω) {c₀ : TreeCoords P n}
    (hc₀ : 𝒯.IsAdmissible c₀) (hzero : ∀ B ∈ 𝒯.nodes, c₀.1 B = 0)
    (hU : ∀ i, 𝒯.position c₀ i ∈ U) {v₀ : EuclideanSpace ℝ (Fin (n + 1))}
    (hv₀ : 𝒯.levelPoint E c₀ v₀ ∈ U)
    (hdiff : ∀ A ∈ 𝒯.items, 𝒯.upperLevel A = E → placedPosition c₀ A ≠ v₀)
    (hclosure : (∀ Q : PointCluster P, E = Q → Q.2 = true) → 0 ≤ v₀ 0) :
    ∃ O : Set (TreeCoords P n × EuclideanSpace ℝ (Fin (n + 1))), IsOpen O ∧ (c₀, v₀) ∈ O ∧
      IsLogSmoothOn (coordinateLogs 𝒯.scaleLog (n + 1)) O
          (O ∩ 𝒯.positiveCoords n ×ˢ levelDomain E)
          (configurationPullback Ω (𝒯.levelConfiguration E)) ∧
        ∀ z ∈ O ∩ 𝒯.positiveCoords n ×ˢ levelDomain E, 0 < 𝒯.levelPoint E z.1 z.2 0 := by
  set T := 𝒯.insertChild E hE
  have hUg : ∀ o, 𝒯.levelConfiguration E (c₀, v₀) o ∈ U := fun o => by
    cases o
    exacts [hv₀, hU _]
  have hpos : ∀ z ∈ 𝒯.positiveCoords n ×ˢ levelDomain (n := n) E,
      ∀ B ∈ T.nodes, 0 < (childCoords wall z).1 B := fun z hz B hB => by
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hB
    rw [childCoords_fst_liftCluster]
    exact hz.1.2 A hA
  have hlog : ∀ B ∈ T.nodes, IsLogSmoothOn (coordinateLogs 𝒯.scaleLog (n + 1)) univ
      (𝒯.positiveCoords n ×ˢ levelDomain E) fun z => Real.log ((childCoords wall z).1 B) :=
    fun B hB => by
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hB
      exact (isLogSmoothOn_apply (ℓ := coordinateLogs 𝒯.scaleLog (n + 1))
        (Sum.inl ⟨A, hA⟩)).congr fun z _ => by
          rw [childCoords_fst_liftCluster]; rfl
  by_cases hcase : (∀ Q : PointCluster P, E = Q → Q.2 = true) ∧ v₀ 0 = 0
  · -- the point reaches the hyperplane
    obtain ⟨hflat, hv0⟩ := hcase
    have hi : (none : Option P) ∉ wall.map Embedding.some := none_notMem_map_some wall
    have hflag : ∀ B ∈ T.nodes, (none : Option P) ∈ B.1 → B.2 = true := fun B hB hnone => by
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hB
      rw [liftCluster_snd]
      have hle := none_mem_liftCluster.1 hnone
      rcases eq_or_ne_top E with rfl | ⟨Q, rfl⟩
      · exact absurd (top_le_iff.1 hle) WithTop.coe_ne_top
      · exact Bool.eq_true_of_true_le (hflat Q rfl ▸ (WithTop.coe_le_coe.1 hle).2)
    have hnot : (({none}, true) : PointCluster (Option P)) ∉ T.nodes := fun h => by
      obtain ⟨A, hA, hAe⟩ := Finset.mem_image.1 h
      obtain ⟨i, hiA⟩ := 𝒯.nonempty_fst A hA
      have := hAe ▸ (some_mem_liftCluster (E := E)).2 hiA
      simp at this
    have hheight : (childCoords wall (c₀, v₀)).2
        (leafCluster (wall.map Embedding.some) none) = v₀ := by simp [childCoords]
    have hzero' : ∀ B ∈ T.nodes, (childCoords wall (c₀, v₀)).1 B = 0 := fun B hB => by
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hB
      rw [childCoords_fst_liftCluster, hzero A hA]
    -- a height which avoids the children
    obtain ⟨h, hh, hhv⟩ : ∃ h : ℝ, 0 < h ∧ ∀ A ∈ 𝒯.items, placedPosition c₀ A 0 ≠ h := by
      refine ⟨1 + ∑ A ∈ 𝒯.items, |placedPosition c₀ A 0|, by positivity, fun A hA he => ?_⟩
      have := Finset.single_le_sum (fun B _ => abs_nonneg (placedPosition c₀ B 0)) hA
      linarith [le_abs_self (placedPosition c₀ A 0)]
    have hraised : T.IsAdmissible ((childCoords wall (c₀, v₀)).1,
        update (childCoords wall (c₀, v₀)).2 (leafCluster (wall.map Embedding.some) none)
          ((childCoords wall (c₀, v₀)).2 (leafCluster (wall.map Embedding.some) none) +
            EuclideanSpace.single 0 h)) := by
      convert (𝒯.isAdmissible_childCoords hE (v := v₀ + EuclideanSpace.single 0 h) hzero hc₀
        (fun A hA _ he => hhv A hA (by simp [he, hv0])) fun _ => by simpa [hv0] using hh).1 using 1
      refine Prod.ext rfl (funext fun X => ?_)
      by_cases hX : X = leafCluster (wall.map Embedding.some) none <;> simp [childCoords, hX]
    obtain ⟨O, hO, hzO, hF, hp⟩ :=
      T.exists_isLogSmoothOn_configurationPullback_wallLift hi hflag hnot hΩ
        (ℓ := coordinateLogs 𝒯.scaleLog (n + 1)) (s₀ := 𝒯.positiveCoords n ×ˢ levelDomain E)
        (g := 𝒯.levelConfiguration E) contDiff_childCoords hzero' (by rw [hheight]; exact hv0)
        ⟨h, hraised⟩ (fun X hX hne hup => by
          rcases (𝒯.mem_items_insertChild hE).1 hX with ⟨A, hA, rfl⟩ | rfl
          swap
          · exact absurd rfl hne
          rw [𝒯.upperLevel_liftCluster hE hA, 𝒯.upperLevel_none hE] at hup
          rw [hheight, 𝒯.placedPosition_childCoords_liftCluster hA]
          exact hdiff A hA (WithTop.map_injective (liftCluster_injective E) hup))
        hUg (𝒯.position_childCoords hE)
        (fun z hz => ⟨hpos z hz, by simpa [childCoords] using hz.2 hflat⟩) hlog
        ((isLogSmoothOn_apply (ℓ := coordinateLogs 𝒯.scaleLog (n + 1))
          (Sum.inr 0)).congr fun z _ => by simp [childCoords, coordinateLogs])
    exact ⟨O, hO, hzO, hF, fun z hz => hp z hz none hi⟩
  · obtain ⟨O, hO, hzO, hF, hp⟩ := T.exists_isLogSmoothOn_configurationPullback hΩ
      (ℓ := coordinateLogs 𝒯.scaleLog (n + 1)) (s₀ := 𝒯.positiveCoords n ×ˢ levelDomain E)
      (g := 𝒯.levelConfiguration E) (z₀ := (c₀, v₀)) contDiff_childCoords
      (𝒯.isAdmissible_childCoords hE hzero hc₀ hdiff fun h =>
        (hclosure h).lt_of_ne' fun h0 => hcase ⟨h, h0⟩).1
      hUg (𝒯.position_childCoords hE) hpos hlog
    exact ⟨O, hO, hzO, hF, fun z hz => hp z hz none (none_notMem_map_some wall)⟩

end ModelTree

end QuantisationTheory.BVBFV

end
