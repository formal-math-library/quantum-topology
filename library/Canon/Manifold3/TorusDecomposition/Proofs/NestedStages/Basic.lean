import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscPieces.EdgeSurface
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.Position
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.StageGaps

/-!
# Nested stages

Nested stages in an open set `O` of a 3-manifold are connected compact sides, each inside the one
before, whose edges are π₁-injective in `O` and have no sphere.  Each of them alone is a stage
chain of length zero, so what is known of a single stage of a chain holds for each; what relates
several stages is shown here.

## Main definitions

* `Canon.Chartwise.IsNestedStages`
* `NormalSurfaces.TorusFiniteness.EdgesCarried`: the groups of the next edge are carried into
  those of the edge by paths in the stage.

## Main results

* `Canon.Chartwise.IsNestedStages.single`: one stage is a chain of length zero.
* `Canon.Chartwise.IsNestedStages.comp`: diffeomorphisms keeping `O` carry nested stages along.
* `Canon.Chartwise.IsNestedStages.exists_isMeshed`: general position with a mesh.
* `Canon.Chartwise.IsNestedStages.apply_gap_ne_zero`: a gap is crossed by no stage.
-/

noncomputable section

open Set Metric Filter Topology Geometry
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The functions `h 0, …, h n` are nested stages in `O`: connected compact sides, each in the
interior of the one before; a loop of an edge that bounds a disc in `O` bounds one in the edge, and
no component of an edge is a sphere. -/
structure IsNestedStages (O : Set N) (h : ℕ → N → ℝ) (n : ℕ) : Prop where
  isCompactSide : ∀ j ≤ n, IsCompactSide (h j)
  isConnected : ∀ j ≤ n, IsConnected {x | 0 ≤ h j x}
  zero_subset : {x | 0 ≤ h 0 x} ⊆ O
  nested : ∀ j < n, {x | 0 ≤ h (j + 1) x} ⊆ {x | 0 < h j x}
  exists_disc_in_edge : ∀ j ≤ n, ∀ f : ℂ → N,
    ContinuousOn f (closedBall 0 1) → MapsTo f (closedBall 0 1) O →
    MapsTo f (sphere 0 1) {x | h j x = 0} →
    ∃ f' : ℂ → N, ContinuousOn f' (closedBall 0 1) ∧
      MapsTo f' (closedBall 0 1) {x | h j x = 0} ∧ (sphere 0 1).EqOn f' f
  not_sphere : ∀ j ≤ n, ∀ x, h j x = 0 →
    IsEmpty (connectedComponentIn {y | h j y = 0} x ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

namespace IsNestedStages

variable {O : Set N} {h : ℕ → N → ℝ} {n i j : ℕ}

/-- The stages decrease. -/
theorem subset_of_le (hc : IsNestedStages O h n) (hij : i ≤ j) (hj : j ≤ n) :
    {x | 0 ≤ h j x} ⊆ {x | 0 ≤ h i x} := by
  induction j, hij using Nat.le_induction with
  | base => exact subset_rfl
  | succ j _ ih =>
    intro x hx
    exact ih (by omega) (show 0 < h j x from hc.nested j (by omega) hx).le

/-- An earlier stage is positive on a later one. -/
theorem pos_of_lt (hc : IsNestedStages O h n) (hij : i < j) (hj : j ≤ n) {x : N}
    (hx : 0 ≤ h j x) : 0 < h i x :=
  hc.nested i (by omega) (hc.subset_of_le (Nat.succ_le_of_lt hij) hj hx)

/-- All stages lie in `O`. -/
theorem subset (hc : IsNestedStages O h n) (hj : j ≤ n) : {x | 0 ≤ h j x} ⊆ O :=
  (hc.subset_of_le (Nat.zero_le j) hj).trans hc.zero_subset

/-- The edges of different stages have no common point. -/
theorem index_eq (hc : IsNestedStages O h n) (hi : i ≤ n) (hj : j ≤ n) {x : N} (hxi : h i x = 0)
    (hxj : h j x = 0) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hl | hl
  · exact (hc.pos_of_lt hl hj hxj.ge).ne' hxi
  · exact (hc.pos_of_lt hl hi hxi.ge).ne' hxj

/-- The edges of different stages are disjoint. -/
theorem disjoint_edge (hc : IsNestedStages O h n) (hij : i ≠ j) (hi : i ≤ n) (hj : j ≤ n) :
    Disjoint {x | h i x = 0} {x | h j x = 0} :=
  disjoint_left.2 fun _ hxi hxj => hij (hc.index_eq hi hj hxi hxj)

/-- One stage of nested stages is a stage chain of length zero. -/
theorem single (hc : IsNestedStages O h n) (hj : j ≤ n) :
    IsStageChain O (fun _ => h j) (fun _ _ => 1) 0 where
  isCompactSide _ _ := hc.isCompactSide j hj
  isConnected _ _ := hc.isConnected j hj
  zero_subset := hc.subset hj
  nested k hk := absurd hk k.not_lt_zero
  exists_disc_in_edge _ _ := hc.exists_disc_in_edge j hj
  not_sphere _ _ := hc.not_sphere j hj
  continuousOn k hk := absurd hk k.not_lt_zero
  exists_lift_rim k hk := absurd hk k.not_lt_zero
  exists_lift_succ k hk := absurd hk k.not_lt_zero
  not_exists_lift_edge k hk := absurd hk k.not_lt_zero

/-- Stages which are chains of length zero and nested are nested stages. -/
theorem of_single (hs : ∀ j ≤ n, ∃ g, IsStageChain O (fun _ => h j) g 0)
    (hnest : ∀ j < n, {x | 0 ≤ h (j + 1) x} ⊆ {x | 0 < h j x}) : IsNestedStages O h n where
  isCompactSide j hj := (hs j hj).choose_spec.isCompactSide 0 le_rfl
  isConnected j hj := (hs j hj).choose_spec.isConnected 0 le_rfl
  zero_subset := (hs 0 n.zero_le).choose_spec.zero_subset
  nested := hnest
  exists_disc_in_edge j hj := (hs j hj).choose_spec.exists_disc_in_edge 0 le_rfl
  not_sphere j hj := (hs j hj).choose_spec.not_sphere 0 le_rfl

/-- A diffeomorphism of the manifold that carries `O` onto itself carries nested stages to nested
stages. -/
theorem comp (hc : IsNestedStages O h n) {Φ : N ≃ N}
    (hΦ : ContMDiff (𝓡 3) (𝓡 3) ∞ Φ) (hΦ' : ContMDiff (𝓡 3) (𝓡 3) ∞ Φ.symm)
    (hO : ∀ x, Φ x ∈ O ↔ x ∈ O) : IsNestedStages O (fun j => h j ∘ Φ) n :=
  of_single (fun _ hj => ⟨_, (hc.single hj).comp hΦ hΦ' hO⟩) fun _ hk _ hx => hc.nested _ hk hx

/-- No component of an edge lies in a convex cell of `O`. -/
theorem not_component_subset_cell [T2Space N] [IsManifold (𝓡 3) ∞ N]
    (hc : IsNestedStages O h n) (hj : j ≤ n) {x : N} (hx : h j x = 0) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {e : V → N} {C : Set V} (hC : IsCompact C)
    (hCc : Convex ℝ C) (he : ContinuousOn e C) (hei : InjOn e C) (heO : MapsTo e C O) :
    ¬ connectedComponentIn {y | h j y = 0} x ⊆ e '' C :=
  (hc.single hj).not_component_subset_cell le_rfl hx hC hCc he hei heO

section Mesh

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : SimplicialComplex ℝ E}
  {φ : E → N}

/-- The stages lie inside the mesh of the first. -/
theorem subset_interior (hc : IsNestedStages O h n) (hm : IsMeshed K φ h n) (hj : j ≤ n) :
    {x | 0 ≤ h j x} ⊆ interior (φ '' K.space) :=
  (hc.subset_of_le (Nat.zero_le j) hj).trans hm.zero_subset

/-- A stage read on the complex is smooth near its space. -/
theorem isSmoothNear (hc : IsNestedStages O h n) (hm : IsMeshed K φ h n) (hj : j ≤ n) :
    IsSmoothNear K (h j ∘ φ) :=
  hm.isMesh.isSmoothNear (hc.isCompactSide j hj).contMDiff

/-- Nested stages inside a mesh in `O` become meshed, the first too transverse to the complex, by
a diffeomorphism keeping `O`, which does not raise the weight where the edges already cross the
segments of the complex transversally. -/
theorem exists_isMeshed [FiniteDimensional ℝ E] [T2Space N] [IsManifold (𝓡 3) ∞ N] (hO : IsOpen O)
    (hc : IsNestedStages O h n) (hK : IsMesh K φ) (hKO : φ '' K.space ⊆ O)
    (hz : {x | 0 ≤ h 0 x} ⊆ interior (φ '' K.space)) :
    ∃ Φ : N ≃ N, ContMDiff (𝓡 3) (𝓡 3) ∞ Φ ∧ ContMDiff (𝓡 3) (𝓡 3) ∞ Φ.symm ∧
      (∀ x, Φ x ∈ O ↔ x ∈ O) ∧ IsMeshed K φ (fun j => h j ∘ Φ) n ∧
      IsTransverseTo K (h 0 ∘ Φ ∘ φ) ∧
      ((∀ j ∈ Finset.Icc 1 n, ∀ s ∈ K.faces, s.card ≤ 2 → ∀ x ∈ convexHull ℝ (s : Set E),
          h j (φ x) = 0 → ∃ w ∈ vectorSpan ℝ (s : Set E), fderiv ℝ (h j ∘ φ) x w ≠ 0) →
        stageWeight K (fun j => h j ∘ Φ ∘ φ) n ≤ stageWeight K (fun j => h j ∘ φ) n) := by
  obtain ⟨U, hU, hKU, hφ⟩ := hK.contMDiffOn
  have hside := fun k : Fin (n + 1) => hc.isCompactSide k (Nat.le_of_lt_succ k.2)
  obtain ⟨Φ, hout, hkeep, hΦ⟩ := exists_diffeomorph_transverse hK.finite hU hKU hφ hO hKO
    (fun k => (hside k).contMDiff) (fun k => (hside k).regular)
    (hc.isCompactSide 0 (Nat.zero_le n)).isCompact isOpen_interior hz
  refine ⟨Φ.toEquiv, Φ.contMDiff, Φ.symm.contMDiff, fun x => ⟨fun h1 => ?_, fun h1 => ?_⟩,
    ⟨hK, hkeep, fun k hk => (hΦ ⟨k, Nat.lt_succ_of_le (Finset.mem_Icc.1 hk).2⟩).1⟩,
    (hΦ 0).1, fun hw => ?_⟩
  · by_contra h'
    exact h' (hout x h' ▸ h1)
  · by_contra h'
    exact h' (by rwa [show Φ.toEquiv x = x from Φ.injective (hout _ h')])
  · exact Finset.sum_le_sum fun k hk =>
      (hΦ ⟨k, Nat.lt_succ_of_le (Finset.mem_Icc.1 hk).2⟩).2 (hw k hk)

variable [DecidableEq E] {a b : E}

/-- No edge of a stage crosses a gap. -/
theorem apply_gap_ne_zero (hc : IsNestedStages O h n)
    (hg : IsStageGap K (fun m => h m ∘ φ) j a b) (hj : j < n) (hi : i ≤ n) {x : E}
    (hx : x ∈ openSegment ℝ a b) : h i (φ x) ≠ 0 := by
  intro h0
  obtain ⟨hpos, hneg⟩ : 0 < h j (φ x) ∧ h (j + 1) (φ x) < 0 := hg.2.2.2.2 x hx
  rcases Nat.lt_trichotomy i j with hij | rfl | hij
  · exact (hc.pos_of_lt hij hj.le hpos.le).ne' h0
  · exact hpos.ne' h0
  · exact (show 0 ≤ h (j + 1) (φ x) from
      hc.subset_of_le (Nat.succ_le_of_lt hij) hi h0.ge).not_gt hneg

/-- The closed gap lies in the stage. -/
theorem segment_gap_subset (hc : IsNestedStages O h n)
    (hg : IsStageGap K (fun m => h m ∘ φ) j a b) (hj : j < n) :
    segment ℝ a b ⊆ {z | 0 ≤ h j (φ z)} := by
  have hend : ∀ z, (h j (φ z) = 0 ∨ h (j + 1) (φ z) = 0) → 0 ≤ h j (φ z) := fun z hz =>
    hz.elim Eq.ge fun h0 => (hc.pos_of_lt (Nat.lt_succ_self j) hj h0.ge).le
  rw [← insert_endpoints_openSegment]
  rintro z (rfl | rfl | hz)
  exacts [hend _ hg.2.2.1, hend _ hg.2.2.2.1, (hg.2.2.2.2 z hz).1.le]

end Mesh

end IsNestedStages

end Canon.Chartwise

namespace NormalSurfaces.TorusFiniteness

variable {N : Type*} [TopologicalSpace N]

/-- Every loop of the next edge at `x` is carried into the edge of the stage `j` by a path in the
stage, up to homotopy in the manifold. -/
def EdgesCarried (h : ℕ → N → ℝ) (j : ℕ) : Prop :=
  ∀ x, h (j + 1) x = 0 → ∃ y, h j y = 0 ∧ ∃ p : Path x y, (∀ t, 0 ≤ h j (p t)) ∧
    ∀ γ : Path x x, (∀ t, h (j + 1) (γ t) = 0) →
      ∃ δ : Path y y, (∀ t, h j (δ t) = 0) ∧ γ.Homotopic (p.trans (δ.trans p.symm))

/-- A homeomorphism of the manifold carries carried edges to carried edges. -/
theorem EdgesCarried.of_comp {h : ℕ → N → ℝ} {j : ℕ} {Φ : N ≃ N} (hΦ : Continuous Φ)
    (hΦ' : Continuous Φ.symm) (hcar : EdgesCarried (fun i => h i ∘ Φ) j) : EdgesCarried h j := by
  intro x hx
  obtain ⟨y, hy, p, hp, hδ⟩ := hcar (Φ.symm x) (by simpa using hx)
  refine ⟨Φ y, hy, (p.map hΦ).cast (Φ.apply_symm_apply x).symm rfl, fun t => hp t, fun γ hγ => ?_⟩
  obtain ⟨δ, hδz, hhom⟩ := hδ (γ.map hΦ') fun t => by simpa using hγ t
  refine ⟨δ.map hΦ, hδz, ?_⟩
  obtain ⟨F⟩ := hhom
  refine ⟨((F.map ⟨Φ, hΦ⟩).pathCast (Φ.apply_symm_apply x).symm
    (Φ.apply_symm_apply x).symm).cast ?_ ?_⟩ <;> ext t
  · simp [Path.map_coe]
  · simp only [Path.trans_apply, Path.cast_coe, Path.map_coe, Function.comp_apply,
      ContinuousMap.coe_mk]
    split_ifs <;> rfl

end NormalSurfaces.TorusFiniteness
