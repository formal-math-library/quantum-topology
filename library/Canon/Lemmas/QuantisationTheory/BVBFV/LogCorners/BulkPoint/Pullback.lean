/-
Forms read in configurations depending on parameters.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.HalfSpaceFibre
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.ModelTreeInsert

/-!
# Forms read in configurations depending on parameters

A form with logarithmic corners, read in configurations which depend on parameters through the
coordinates of a tree, is smooth up to logarithms of the parameters when the scales are.  A free
point at height zero of its level is covered by the tree with one more cluster, that of the point
alone bound to the hyperplane, whose scale is the height.

## Main definitions

* `QuantisationTheory.BVBFV.configurationPullback`: the form read in the parameters.
* `QuantisationTheory.BVBFV.ModelTree.wallLift`: the tree with the cluster of one point bound to the
  hyperplane.

## Main results

* `QuantisationTheory.BVBFV.ModelTree.exists_isLogSmoothOn_configurationPullback`
* `QuantisationTheory.BVBFV.ModelTree.exists_isLogSmoothOn_configurationPullback_wallLift`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {P : Type} [DecidableEq P] [Fintype P] {wall : Finset P} {n q : ℕ}
  {U : Set (EuclideanSpace ℝ (Fin (n + 1)))}
  {Ω : (P → EuclideanSpace ℝ (Fin (n + 1))) →
    (P → EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin q]→L[ℝ] ℝ}
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {κ : Type*} [Fintype κ]

/-- The form read in parameters of configurations. -/
def configurationPullback
    (Ω : (P → EuclideanSpace ℝ (Fin (n + 1))) →
      (P → EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin q]→L[ℝ] ℝ)
    (g : Z → P → EuclideanSpace ℝ (Fin (n + 1))) (z : Z) : Z [⋀^Fin q]→L[ℝ] ℝ :=
  (Ω (g z)).compContinuousLinearMap (fderiv ℝ g z)

omit [DecidableEq P] in
/-- Pull-backs compose. -/
theorem configurationPullback_comp {Z' : Type} [NormedAddCommGroup Z'] [NormedSpace ℝ Z']
    {g : Z → P → EuclideanSpace ℝ (Fin (n + 1))} {φ : Z' → Z} {z : Z'}
    (hg : DifferentiableAt ℝ g (φ z)) (hφ : DifferentiableAt ℝ φ z) :
    configurationPullback Ω (g ∘ φ) z =
      (configurationPullback Ω g (φ z)).compContinuousLinearMap (fderiv ℝ φ z) := by
  simp only [configurationPullback, fderiv_comp z hg hφ]
  rfl

namespace ModelTree

variable (𝒯 : ModelTree P wall) {ℓ : κ → Z → ℝ} {s₀ : Set Z} {Φ : Z → TreeCoords P n}
  {g : Z → P → EuclideanSpace ℝ (Fin (n + 1))} {z₀ : Z}

/-- **Configurations through the coordinates of a tree.** -/
theorem exists_isLogSmoothOn_configurationPullback (hΩ : IsHalfSpaceLogForm wall U Ω)
    (hΦ : ContDiff ℝ ∞ Φ) (hadm : 𝒯.IsAdmissible (Φ z₀)) (hU : ∀ i, g z₀ i ∈ U)
    (hg : ∀ z, 𝒯.position (Φ z) = g z) (hpos : ∀ z ∈ s₀, ∀ B ∈ 𝒯.nodes, 0 < (Φ z).1 B)
    (hlog : ∀ B ∈ 𝒯.nodes, IsLogSmoothOn ℓ univ s₀ fun z => Real.log ((Φ z).1 B)) :
    ∃ O : Set Z, IsOpen O ∧ z₀ ∈ O ∧
      IsLogSmoothOn ℓ O (O ∩ s₀) (configurationPullback Ω g) ∧
        ∀ z ∈ O ∩ s₀, ∀ i ∉ wall, 0 < g z i 0 := by
  obtain ⟨V, hV, hzV, hF⟩ := hΩ 𝒯 (Φ z₀) hadm fun i => by rw [hg]; exact hU i
  obtain ⟨A, hA, hzA, hAadm⟩ := 𝒯.exists_isOpen_isAdmissible hadm
  have hmaps : MapsTo Φ (Φ ⁻¹' (V ∩ A) ∩ s₀) (V ∩ 𝒯.positiveCoords n) := fun z hz =>
    ⟨hz.1.1, hAadm _ hz.1.2 fun B hB => (hpos z hz.2 B hB).le, hpos z hz.2⟩
  refine ⟨Φ ⁻¹' (V ∩ A), (hV.inter hA).preimage hΦ.continuous, ⟨hzV, hzA⟩, ?_, fun z hz i hi => ?_⟩
  · obtain ⟨J, p, G, hG, hFG⟩ := hF.comp (ℓ' := ℓ) (t := Φ ⁻¹' (V ∩ A)) hΦ.contDiffOn
      (fun z hz => hz.1) hmaps fun B => (hlog B.1 B.2).mono (subset_univ _) fun z hz => hz.2
    refine ⟨J, p, fun j z => (G j z).compContinuousLinearMap (fderiv ℝ Φ z), fun j =>
      Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
        ((hG j).prodMk (hΦ.fderiv_right (m := ∞) (by simp)).contDiffOn), fun z hz => ?_⟩
    have hpd : Differentiable ℝ (𝒯.position (n := n)) :=
      (contDiff_pi.2 𝒯.contDiff_position).differentiable (by simp)
    have e := hFG z hz
    dsimp only at e
    rw [show g = 𝒯.position ∘ Φ from funext fun z => (hg z).symm,
      configurationPullback_comp (hpd _) (hΦ.differentiable (by simp) z),
      show configurationPullback Ω 𝒯.position (Φ z) = 𝒯.pullbackForm Ω (Φ z) from rfl, e]
    ext v
    simp
  · rw [← hg]
    exact 𝒯.position_apply_zero_pos (hmaps hz).2.1 (hmaps hz).2.2 hi

variable {i : P}

omit [Fintype P] in
theorem isProperCluster_singleton_true (hi : i ∉ wall) :
    IsProperCluster wall (({i}, true) : PointCluster P) := by
  refine ⟨Finset.singleton_nonempty i, fun h => absurd h (by simp), fun j hj => ?_⟩
  obtain rfl : j = i := by simpa [leafCluster] using congrArg Prod.fst hj
  simp [leafCluster, hi] at hj

variable (hi : i ∉ wall) (hflag : ∀ B ∈ 𝒯.nodes, i ∈ B.1 → B.2 = true)
  (hnot : (({i}, true) : PointCluster P) ∉ 𝒯.nodes)

/-- The tree with the cluster of the point `i` alone bound to the hyperplane. -/
def wallLift : ModelTree P wall :=
  𝒯.addNode ({i}, true) (isProperCluster_singleton_true hi) fun B hB => by
    by_cases h : i ∈ B.1
    · exact Or.inl ⟨by simpa using h, (hflag B hB h).ge⟩
    · exact Or.inr (Or.inr (by simpa using h))

/-- Its coordinates: the height of the point is the new scale. -/
def wallLiftCoords (wall : Finset P) (i : P) (c : TreeCoords P n) : TreeCoords P n :=
  (update c.1 ({i}, true) (c.2 (leafCluster wall i) 0),
    update (update c.2 ({i}, true) (c.2 (leafCluster wall i))) (leafCluster wall i)
      (EuclideanSpace.single 0 1))

theorem contDiff_wallLiftCoords : ContDiff ℝ ∞ (wallLiftCoords (n := n) wall i) := by
  refine (contDiff_pi.2 fun X => ?_).prodMk (contDiff_pi.2 fun X => ?_)
  · simp only [update_apply]
    split_ifs
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).contDiff.comp
        ((contDiff_apply ℝ _ _).comp contDiff_snd)
    · exact (contDiff_apply ℝ ℝ X).comp contDiff_fst
  · simp only [update_apply]
    split_ifs
    exacts [contDiff_const, (contDiff_apply ℝ _ _).comp contDiff_snd,
      (contDiff_apply ℝ _ _).comp contDiff_snd]

include hflag hnot in
theorem isSlot_wallLift :
    𝒯.IsSlot (𝒯.upperLevel (leafCluster wall i)) (({i}, true) : PointCluster P) where
  isTreeLevel := 𝒯.isTreeLevel_upperLevel (𝒯.leafCluster_mem_items i)
  le := by
    rcases 𝒯.upperLevel_spec (𝒯.leafCluster_mem_items i) with ⟨h, -⟩ | ⟨Q, hQ, hQp, h, -⟩ <;>
      rw [h]
    · exact le_top
    · have hiQ : i ∈ Q.1 := hQp.1.1 (Finset.mem_singleton_self i)
      exact WithTop.coe_le_coe.2 ⟨by simpa using hiQ, (hflag Q hQ hiQ).ge⟩
  ne h := hnot (𝒯.isTreeLevel_upperLevel (𝒯.leafCluster_mem_items i) _ h.symm)
  notMem := hnot
  least B hB hle := 𝒯.leastNode_le hB
    ⟨(leafCluster_le_wallCluster i).trans hle, fun h => 𝒯.ne_leaf i (h ▸ hB)⟩

theorem eq_leafCluster_of_le_singleton_true {A : PointCluster P} (hA : A ∈ 𝒯.items)
    (h : A ≤ (({i}, true) : PointCluster P)) (hi : i ∉ wall)
    (hnot : (({i}, true) : PointCluster P) ∉ 𝒯.nodes) : A = leafCluster wall i := by
  obtain ⟨j, hj⟩ := 𝒯.items_nonempty_fst hA
  obtain rfl : j = i := by simpa using h.1 hj
  have h1 : A.1 = {j} := Finset.eq_singleton_iff_unique_mem.2
    ⟨hj, fun k hk => by simpa using h.1 hk⟩
  refine Prod.ext h1 ?_
  cases hA2 : A.2
  · simp [leafCluster, hi]
  · exfalso
    rcases 𝒯.mem_items.1 hA with hn | ⟨k, rfl⟩
    · exact hnot ((show A = (({j}, true) : PointCluster P) from Prod.ext h1 hA2) ▸ hn)
    · obtain rfl : k = j := by simpa [leafCluster] using h1
      simp [leafCluster, hi] at hA2

include hi hnot in
theorem splits_wallLift (c : TreeCoords P n) :
    𝒯.Splits (𝒯.upperLevel (leafCluster wall i)) (({i}, true) : PointCluster P)
      (wallLiftCoords wall i c) c := by
  have hne : (({i}, true) : PointCluster P) ≠ leafCluster wall i := by simp [leafCluster, hi]
  intro A hA
  constructor
  · rintro ⟨hle, -⟩
    obtain rfl := 𝒯.eq_leafCluster_of_le_singleton_true hA hle hi hnot
    refine ⟨fun h => absurd h (𝒯.ne_leaf i), ?_⟩
    simp [wallLiftCoords, placedPosition, leafCluster, hi, hyperplaneProjection]
  · intro h
    have h1 : A ≠ leafCluster wall i := by
      rintro rfl
      exact h ⟨leafCluster_le_wallCluster i, rfl⟩
    have h2 : A ≠ (({i}, true) : PointCluster P) := by
      rintro rfl
      rcases 𝒯.mem_items.1 hA with hn | ⟨k, hk⟩
      · exact hnot hn
      · obtain rfl : k = i := by simpa [leafCluster] using congrArg Prod.fst hk
        exact h1 hk.symm
    exact ⟨fun _ => by simp [wallLiftCoords, h2],
      by simp [wallLiftCoords, placedPosition, h1, h2]⟩

include hi hflag hnot in
theorem position_wallLiftCoords (c : TreeCoords P n) :
    (𝒯.wallLift hi hflag).position (wallLiftCoords wall i c) = 𝒯.position c :=
  position_addNode _ _ (𝒯.isSlot_wallLift hflag hnot) (𝒯.splits_wallLift hi hnot c)

include hi hflag hnot in
/-- **A point at height zero.**  It is enough that the coordinates are admissible with the point
raised and that it differs from the other children of its level. -/
theorem exists_isLogSmoothOn_configurationPullback_wallLift (hΩ : IsHalfSpaceLogForm wall U Ω)
    (hΦ : ContDiff ℝ ∞ Φ) (hzero : ∀ B ∈ 𝒯.nodes, (Φ z₀).1 B = 0)
    (hheight : (Φ z₀).2 (leafCluster wall i) 0 = 0)
    (hraised : ∃ h : ℝ, 𝒯.IsAdmissible ((Φ z₀).1, update (Φ z₀).2 (leafCluster wall i)
      ((Φ z₀).2 (leafCluster wall i) + EuclideanSpace.single 0 h)))
    (hdiff : ∀ A ∈ 𝒯.items, A ≠ leafCluster wall i →
      𝒯.upperLevel A = 𝒯.upperLevel (leafCluster wall i) →
        placedPosition (Φ z₀) A ≠ (Φ z₀).2 (leafCluster wall i))
    (hU : ∀ j, g z₀ j ∈ U) (hg : ∀ z, 𝒯.position (Φ z) = g z)
    (hpos : ∀ z ∈ s₀, (∀ B ∈ 𝒯.nodes, 0 < (Φ z).1 B) ∧ 0 < (Φ z).2 (leafCluster wall i) 0)
    (hlog : ∀ B ∈ 𝒯.nodes, IsLogSmoothOn ℓ univ s₀ fun z => Real.log ((Φ z).1 B))
    (hlog' : IsLogSmoothOn ℓ univ s₀ fun z => Real.log ((Φ z).2 (leafCluster wall i) 0)) :
    ∃ O : Set Z, IsOpen O ∧ z₀ ∈ O ∧
      IsLogSmoothOn ℓ O (O ∩ s₀) (configurationPullback Ω g) ∧
        ∀ z ∈ O ∩ s₀, ∀ j ∉ wall, 0 < g z j 0 := by
  obtain ⟨h, hh⟩ := hraised
  have hne : (({i}, true) : PointCluster P) ≠ leafCluster wall i := by simp [leafCluster, hi]
  have hnodes : ∀ B ∈ (𝒯.wallLift hi hflag).nodes, B = ({i}, true) ∨ B ∈ 𝒯.nodes :=
    fun B hB => Finset.mem_insert.1 hB
  have hsame : ∀ B ∈ 𝒯.nodes, ∀ c : TreeCoords P n, (wallLiftCoords wall i c).1 B = c.1 B :=
    fun B hB c => update_of_ne (fun he : B = ({i}, true) => hnot (he ▸ hB)) _ _
  have hnew : ∀ c : TreeCoords P n,
      (wallLiftCoords wall i c).1 ({i}, true) = c.2 (leafCluster wall i) 0 :=
    fun c => update_self _ _ _
  refine (𝒯.wallLift hi hflag).exists_isLogSmoothOn_configurationPullback hΩ
    (Φ := fun z => wallLiftCoords wall i (Φ z)) (contDiff_wallLiftCoords.comp hΦ) ?_ hU
    (fun z => (𝒯.position_wallLiftCoords hi hflag hnot _).trans (hg z)) (fun z hz B hB => ?_)
    fun B hB => ?_
  · refine isAdmissible_addNode _ _ (𝒯.isSlot_wallLift hflag hnot)
      (c := ((Φ z₀).1, update (Φ z₀).2 (leafCluster wall i)
        ((Φ z₀).2 (leafCluster wall i) + EuclideanSpace.single 0 h))) hzero ?_ hh ?_ ?_ ?_ ?_ ?_
    · intro B hB
      rcases Finset.mem_insert.1 hB with rfl | hB'
      · rw [hnew, hheight]
      · rw [hsame B hB', hzero B hB']
    · intro A hA hcase
      have h1 : A ≠ leafCluster wall i := by
        rintro rfl
        exact hcase ⟨leafCluster_le_wallCluster i, rfl⟩
      have h2 : A ≠ (({i}, true) : PointCluster P) := fun h' => hne <| h'.symm.trans
        (𝒯.eq_leafCluster_of_le_singleton_true hA (h'.le) hi hnot)
      simp [wallLiftCoords, placedPosition, h1, h2]
    · intro A hA hup hle
      have h1 : A ≠ leafCluster wall i := fun h' => hle (h' ▸ leafCluster_le_wallCluster i)
      have h2 : A ≠ (({i}, true) : PointCluster P) := fun h' => hle h'.le
      have hproj : placedPosition (wallLiftCoords wall i (Φ z₀)) (({i}, true) : PointCluster P) =
          (Φ z₀).2 (leafCluster wall i) := by
        simp [wallLiftCoords, placedPosition, hne, hyperplaneProjection_eq_self hheight]
      rw [hproj]
      simpa [wallLiftCoords, placedPosition, h1, h2] using (hdiff A hA h1 hup).symm
    · intro A hA B hB hAB hleA hleB _ _
      exact absurd ((𝒯.eq_leafCluster_of_le_singleton_true hA hleA hi hnot).trans
        (𝒯.eq_leafCluster_of_le_singleton_true hB hleB hi hnot).symm) hAB
    · intro h2 _
      exact absurd h2 (by simp)
    · intro _ A hA _ hle _
      obtain rfl := 𝒯.eq_leafCluster_of_le_singleton_true hA hle hi hnot
      simp [wallLiftCoords, placedPosition, leafCluster, hi]
  · rcases hnodes B hB with rfl | hB'
    · rw [hnew]; exact (hpos z hz).2
    · rw [hsame B hB']; exact (hpos z hz).1 B hB'
  · rcases hnodes B hB with rfl | hB'
    · simpa only [hnew] using hlog'
    · simpa only [hsame B hB'] using hlog B hB'

end ModelTree

end QuantisationTheory.BVBFV

end
