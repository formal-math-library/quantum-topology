/-
Forms on configurations in a half space under renumbering of the points.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.HalfSpaceForms

/-!
# Renumbered points

Renumbering the points takes model trees to model trees with the same positions, so forms with
logarithmic corners to forms of this kind.

## Main definitions

* `QuantisationTheory.BVBFV.clusterRelabel`: clusters renumbered.
* `QuantisationTheory.BVBFV.ModelTree.relabel`: a tree renumbered.

## Main results

* `QuantisationTheory.BVBFV.IsHalfSpaceLogForm.relabel`

This file contains lemmas and auxiliary definitions only.
-/

open Set
open scoped ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {P P' : Type} [DecidableEq P] [Fintype P] [DecidableEq P'] [Fintype P']
  {wall : Finset P} {wall' : Finset P'} {n q : ℕ}

/-- Clusters renumbered. -/
def clusterRelabel (σ : P ≃ P') : PointCluster P ≃ PointCluster P' :=
  σ.finsetCongr.prodCongr (Equiv.refl Bool)

omit [DecidableEq P] [Fintype P] [DecidableEq P'] [Fintype P'] in
theorem clusterRelabel_le (σ : P ≃ P') {A B : PointCluster P} :
    clusterRelabel σ A ≤ clusterRelabel σ B ↔ A ≤ B := by
  simp [clusterRelabel, Prod.le_def]

omit [Fintype P] [Fintype P'] in
theorem clusterRelabel_leafCluster (σ : P ≃ P') (h : ∀ i, σ i ∈ wall' ↔ i ∈ wall) (i : P) :
    clusterRelabel σ (leafCluster wall i) = leafCluster wall' (σ i) := by
  simp [clusterRelabel, leafCluster, h]

omit [Fintype P] [Fintype P'] in
theorem clusterRelabel_joinCluster (σ : P ≃ P') (h : ∀ i, σ i ∈ wall' ↔ i ∈ wall) (i j : P) :
    clusterRelabel σ (joinCluster wall i j) = joinCluster wall' (σ i) (σ j) := by
  simp [clusterRelabel, joinCluster, h]

/-- The coordinates of a tree of renumbered clusters. -/
def coordsRelabel (σ : P ≃ P') (n : ℕ) : TreeCoords P' n →L[ℝ] TreeCoords P n :=
  ((ContinuousLinearMap.pi fun B => ContinuousLinearMap.proj (clusterRelabel σ B)).comp
    (ContinuousLinearMap.fst ℝ _ _)).prod
  ((ContinuousLinearMap.pi fun B => ContinuousLinearMap.proj (clusterRelabel σ B)).comp
    (ContinuousLinearMap.snd ℝ _ _))

omit [DecidableEq P] [Fintype P] [DecidableEq P'] [Fintype P'] in
theorem placedPosition_coordsRelabel (σ : P ≃ P') (c : TreeCoords P' n) (A : PointCluster P) :
    placedPosition (coordsRelabel σ n c) A = placedPosition c (clusterRelabel σ A) :=
  rfl

namespace ModelTree

/-- The tree with renumbered clusters. -/
def relabel (𝒯 : ModelTree P' wall') (σ : P ≃ P') (h : ∀ i, σ i ∈ wall' ↔ i ∈ wall) :
    ModelTree P wall where
  nodes := 𝒯.nodes.map (clusterRelabel σ).symm.toEmbedding
  nonempty_fst B hB := by
    rw [Finset.mem_map_equiv, Equiv.symm_symm] at hB
    simpa [clusterRelabel] using 𝒯.nonempty_fst _ hB
  nested B hB C hC := by
    rw [Finset.mem_map_equiv, Equiv.symm_symm] at hB hC
    refine (𝒯.nested _ hB _ hC).imp (clusterRelabel_le σ).1
      (Or.imp (clusterRelabel_le σ).1 fun hd => ?_)
    simpa [clusterRelabel] using hd
  free_disjoint_wall B hB hf := by
    rw [Finset.mem_map_equiv, Equiv.symm_symm] at hB
    refine Finset.disjoint_left.2 fun a ha hw => ?_
    exact Finset.disjoint_left.1 (𝒯.free_disjoint_wall _ hB (by simpa [clusterRelabel] using hf))
      (by simpa [clusterRelabel] using ha) ((h a).2 hw)
  ne_leaf i hi := by
    rw [Finset.mem_map_equiv, Equiv.symm_symm, clusterRelabel_leafCluster σ h] at hi
    exact 𝒯.ne_leaf _ hi

variable (𝒯 : ModelTree P' wall') (σ : P ≃ P') (h : ∀ i, σ i ∈ wall' ↔ i ∈ wall)

omit [Fintype P] [Fintype P'] in
theorem mem_nodes_relabel {B : PointCluster P} :
    B ∈ (𝒯.relabel σ h).nodes ↔ clusterRelabel σ B ∈ 𝒯.nodes := by
  simp [relabel, Finset.mem_map_equiv]

theorem mem_items_relabel {A : PointCluster P} :
    A ∈ (𝒯.relabel σ h).items ↔ clusterRelabel σ A ∈ 𝒯.items := by
  rw [mem_items, mem_items, mem_nodes_relabel]
  refine or_congr Iff.rfl (σ.exists_congr fun i => ?_)
  rw [← clusterRelabel_leafCluster σ h, (clusterRelabel σ).apply_eq_iff_eq]

omit [DecidableEq P] [Fintype P] [DecidableEq P'] [Fintype P'] in
theorem not_map_le_coe {C : WithTop (PointCluster P)} {B : PointCluster P} :
    (¬C.map (clusterRelabel σ) ≤ (clusterRelabel σ B : WithTop (PointCluster P'))) ↔
      ¬C ≤ (B : WithTop (PointCluster P)) := by
  induction C using WithTop.recTopCoe with
  | top => simp
  | coe C => simp [clusterRelabel_le]

theorem offset_relabel (C : PointCluster P) (C' : WithTop (PointCluster P)) (c : TreeCoords P' n) :
    (𝒯.relabel σ h).offset C C' (coordsRelabel σ n c) =
      𝒯.offset (clusterRelabel σ C) (C'.map (clusterRelabel σ)) c :=
  Finset.sum_equiv (clusterRelabel σ)
    (fun A => by simp [mem_items_relabel, clusterRelabel_le, not_map_le_coe]) fun A _ => by
      rw [placedPosition_coordsRelabel]
      congr 1
      exact Finset.prod_equiv (clusterRelabel σ)
        (fun B => by simp [mem_nodes_relabel, clusterRelabel_le, not_map_le_coe]) fun _ _ => rfl

theorem position_relabel (i : P) (c : TreeCoords P' n) :
    (𝒯.relabel σ h).position (coordsRelabel σ n c) i = 𝒯.position c (σ i) := by
  rw [position, offset_relabel, clusterRelabel_leafCluster σ h]
  rfl

theorem isAdmissible_relabel {c : TreeCoords P' n} (hc : 𝒯.IsAdmissible c) :
    (𝒯.relabel σ h).IsAdmissible (coordsRelabel σ n c) := by
  refine ⟨fun B hB => hc.1 _ ((𝒯.mem_nodes_relabel σ h).1 hB), fun i hi => ?_, fun i j hij => ?_⟩
  · have := hc.2.1 (σ i) (mt (h i).1 hi)
    rw [heightOffset, offset_relabel, clusterRelabel_leafCluster σ h, WithTop.map_coe]
    rwa [show clusterRelabel σ ({i}, true) = ({σ i}, true) by simp [clusterRelabel]]
  · have := hc.2.2 (σ i) (σ j) (σ.injective.ne hij)
    rwa [pairOffset, offset_relabel, offset_relabel, clusterRelabel_leafCluster σ h,
      clusterRelabel_leafCluster σ h, WithTop.map_coe, clusterRelabel_joinCluster σ h]

end ModelTree

/-- **Renumbering the points keeps logarithmic corners.** -/
theorem IsHalfSpaceLogForm.relabel {U : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {Ω : (P → EuclideanSpace ℝ (Fin (n + 1))) →
      (P → EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin q]→L[ℝ] ℝ}
    (hΩ : IsHalfSpaceLogForm wall U Ω) (σ : P ≃ P') (h : ∀ i, σ i ∈ wall' ↔ i ∈ wall) :
    IsHalfSpaceLogForm wall' U fun X => (Ω (X ∘ σ)).compContinuousLinearMap
      (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (σ i)) := by
  intro 𝒯 c₀ hc₀ hU
  set 𝒯₁ := 𝒯.relabel σ h
  set Φ := coordsRelabel σ n
  obtain ⟨V, hV, hcV, hF⟩ := hΩ 𝒯₁ (Φ c₀) (𝒯.isAdmissible_relabel σ h hc₀) fun i => by
    rw [𝒯.position_relabel σ h]
    exact hU _
  refine ⟨Φ ⁻¹' V, hV.preimage Φ.continuous, hcV, ?_⟩
  have hmap : MapsTo Φ (Φ ⁻¹' V ∩ 𝒯.positiveCoords n) (V ∩ 𝒯₁.positiveCoords n) := fun c hc =>
    ⟨hc.1, 𝒯.isAdmissible_relabel σ h hc.2.1,
      fun B hB => hc.2.2 _ ((𝒯.mem_nodes_relabel σ h).1 hB)⟩
  obtain ⟨B, hB⟩ : ∃ B : (TreeCoords P n [⋀^Fin q]→L[ℝ] ℝ) →L[ℝ]
      TreeCoords P' n [⋀^Fin q]→L[ℝ] ℝ, ∀ a, B a = a.compContinuousLinearMap Φ :=
    ⟨ContinuousAlternatingMap.compContinuousLinearMapCLM Φ, fun _ => rfl⟩
  obtain ⟨J, p, G, hG, he⟩ := hF.comp Φ.contDiff.contDiffOn (mapsTo_preimage Φ V) hmap
    (ℓ' := 𝒯.scaleLog) fun a => (isLogSmoothOn_apply
      (⟨clusterRelabel σ a.1, (𝒯.mem_nodes_relabel σ h).1 a.2⟩ : {B // B ∈ 𝒯.nodes})).congr
        fun c _ => rfl
  refine ⟨J, p, fun j => B ∘ G j, fun j => B.contDiff.comp_contDiffOn (hG j), fun c hc => ?_⟩
  have hpos : (fun c => 𝒯.position c ∘ σ) = 𝒯₁.position ∘ Φ := by
    funext c i
    exact (𝒯.position_relabel σ h i c).symm
  have hd : (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (σ i) :
      (P' → EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ] P → EuclideanSpace ℝ (Fin (n + 1))).comp
        (fderiv ℝ 𝒯.position c) = (fderiv ℝ 𝒯₁.position (Φ c)).comp Φ := by
    have hp : DifferentiableAt ℝ 𝒯.position c :=
      (contDiff_pi.2 𝒯.contDiff_position).differentiable (by simp) c
    have hp₁ : DifferentiableAt ℝ 𝒯₁.position (Φ c) :=
      (contDiff_pi.2 𝒯₁.contDiff_position).differentiable (by simp) _
    rw [← (((ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (σ i) :
      (P' → EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ] P → EuclideanSpace ℝ (Fin (n + 1)))).hasFDerivAt.comp
        c hp.hasFDerivAt).fderiv, ← (hp₁.hasFDerivAt.comp c Φ.hasFDerivAt).fderiv]
    exact congrArg (fun F => fderiv ℝ F c) hpos
  refine Eq.trans ?_ ((congrArg B (he c hc)).trans
    ((map_sum B _ _).trans (Finset.sum_congr rfl fun x _ => map_smul B _ _)))
  rw [hB]
  refine ContinuousAlternatingMap.ext fun w => ?_
  simp only [ModelTree.pullbackForm, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rw [congrFun hpos c]
  exact congrArg (Ω (𝒯₁.position (Φ c))) (funext fun i => DFunLike.congr_fun hd (w i))

end QuantisationTheory.BVBFV

end
