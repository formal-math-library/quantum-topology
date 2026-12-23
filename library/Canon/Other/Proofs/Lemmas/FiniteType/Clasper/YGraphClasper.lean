import Canon.Other.Proofs.FiniteType.HomologySphere.YGraph
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Star
import Canon.Other.Proofs.Lemmas.FiniteType.ClasperClasp.Placement
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.ChartOrientation

/-!
# A Y-graph as a graph clasper

Scaled by `7/60` and squeezed into cubes, the clasper with a node and three leaves lies in the
standard handlebody of genus three, the axes of its leaves going to the three lines left out. An
embedding of the handlebody therefore carries it to a graph clasper.

## Main definitions

* `Canon.IsYGraph.toGraphClasper`
-/

noncomputable section

open Set Topology Module Function
open scoped Manifold ContDiff

namespace Canon.ClasperModels

open Canon.Clasper
open Canon.ClaspModel (clamp clamp_props contDiff_clamp exists_hasDerivAt_clamp injective_clamp)
open Canon.ClasperCharts (Space3)

/-- The squeeze of space into the cube `(-7, 7)³` that is the identity on `[-6, 6]³`. -/
def cube (p : Space3) : Space3 := WithLp.toLp 2 fun i => clamp 6 7 (p i)

/-- The cube map fixes `[-6, 6]³` and takes values in `(-7, 7)³`. -/
theorem cube_props (p : Space3) :
    ((∀ i, |p i| ≤ 6) → cube p = p) ∧ ∀ i, |cube p i| < 7 :=
  ⟨fun h => by
    ext i
    simpa [cube] using (clamp_props (by norm_num) (by norm_num) (p i)).1 (h i),
    fun i => by simpa [cube] using (clamp_props (by norm_num) (by norm_num) (p i)).2⟩

/-- The cube map keeps the domain of every constituent. -/
theorem cube_mem_domain {k : Constituent} {p : Space3} (hp : p ∈ k.domain) : cube p ∈ k.domain := by
  have h0 : clamp 6 7 0 = 0 := (clamp_props (by norm_num) (by norm_num) 0).1 (by simp)
  have hne : ∀ x, x ≠ 0 → clamp 6 7 x ≠ 0 := fun x hx e =>
    hx (injective_clamp (b := 6) (B := 7) (by norm_num) (by norm_num) (e.trans h0.symm))
  cases k with
  | leaf =>
    exact Or.imp (fun h => (by simpa [cube] using hne _ h : cube p 0 ≠ 0))
      (fun h => (by simpa [cube] using hne _ h : cube p 1 ≠ 0)) hp
  | node => exact mem_univ _
  | diskLeaf => exact mem_univ _

/-- The cube map is a positive embedding of every open set. -/
theorem isPositiveEmbeddingOn_cube {U : Set Space3} (hU : IsOpen U) :
    IsPositiveEmbeddingOn (standardOrientation 3) U cube := by
  have hs : ContDiff ℝ ∞ cube := by
    rw [contDiff_euclidean]
    intro i
    exact (contDiff_clamp (b := 6) (B := 7)).comp (UnknotTube.contDiff_coord i)
  have hinj : Injective cube := fun p q h => by
    ext i
    exact injective_clamp (b := 6) (B := 7) (by norm_num) (by norm_num)
      (by simpa [cube] using congrArg (fun r : Space3 => r i) h)
  have hd : ∀ p : Space3, ∃ L : Space3 →L[ℝ] Space3,
      HasFDerivAt cube L p ∧ 0 < LinearMap.det L.toLinearMap := fun p => by
    choose d hd hder using fun i => exists_hasDerivAt_clamp (b := 6) (B := 7) (by norm_num)
      (by norm_num) (p i)
    let L : Space3 →L[ℝ] Space3 := LinearMap.toContinuousLinearMap
      { toFun := fun v => WithLp.toLp 2 fun i => d i * v i
        map_add' := fun v w => by ext i; simp [mul_add]
        map_smul' := fun c v => by ext i; simp; ring }
    refine ⟨L, ?_, ?_⟩
    · rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
      intro i
      rw [hasFDerivWithinAt_univ]
      simp only [cube]
      have := (hder i).comp_hasFDerivAt p (UnknotTube.coord i).hasFDerivAt
      refine this.congr_fderiv ?_
      ext v; simp [L]
    · rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
        Matrix.det_fin_three]
      simp [L, LinearMap.toMatrix_apply]
      exact mul_pos (mul_pos (hd 0) (hd 1)) (hd 2)
  have hl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ cube := fun p =>
    isLocalDiffeomorphAt_of_injOn isOpen_univ hs.contMDiff.contMDiffOn hinj.injOn (fun q _ => by
      obtain ⟨L, hL, hdet⟩ := hd q
      rw [mfderiv_eq_fderiv, hL.fderiv]
      exact (LinearMap.equivOfDetNeZero _ hdet.ne').bijective) (mem_univ p)
  refine ⟨(IsLocalHomeomorph.isOpenEmbedding_of_injective hl.isLocalHomeomorph hinj).comp
    hU.isOpenEmbedding_subtypeVal, hs.contMDiff.contMDiffOn, finrank_euclideanSpace_fin,
    fun p _ => ?_⟩
  obtain ⟨L, hL, hdet⟩ := hd p
  exact isPositiveFrame_differential_single (preservesOrientationAt_affine hL hdet)

end Canon.ClasperModels

namespace Canon

open Clasper ClasperModels
open ClasperCharts (Space3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- A positive embedding followed, on its image, by one more is one. -/
theorem Clasper.IsPositiveEmbeddingOn.comp_on {H : Type*} [TopologicalSpace H]
    {J : ModelWithCorners ℝ Space3 H} [ChartedSpace H M] [IsManifold J ∞ M]
    {o : ManifoldOrientation J M} {U W : Set Space3} {g : Space3 → Space3}
    {f : Space3 → M} (hg : IsPositiveEmbeddingOn (standardOrientation 3) U g) (hU : IsOpen U)
    (hW : IsOpen W) (hmap : ∀ p ∈ U, g p ∈ W) (hf : IsPositiveEmbeddingOn o W f) :
    IsPositiveEmbeddingOn o U (f ∘ g) := by
  refine ⟨?_, hf.2.1.comp hg.2.1 hmap, finrank_euclideanSpace_fin, fun p hp => ?_⟩
  · have : IsOpenEmbedding fun p : U => (⟨g p, hmap p p.2⟩ : W) :=
      IsOpenEmbedding.of_comp _ hW.isOpenEmbedding_subtypeVal hg.1
    exact hf.1.comp this
  · exact isPositiveFrame_differential_single
      (((hf.preservesOrientationAt (hmap p hp)).comp (hg.preservesOrientationAt hp)
        ((hf.contMDiffAt hW (hmap p hp)).mdifferentiableAt (by simp))
        ((hg.contMDiffAt hU hp).mdifferentiableAt (by simp))))

namespace IsYGraph

variable {e : Space3 → M}

/-- The scaled handlebody. -/
def scaledDomain : Set Space3 := {p | (7 / 60 : ℝ) • p ∈ yGraphDomain}

/-- A Y-graph read on the scaled handlebody is a positive embedding of it. -/
theorem isPositiveEmbeddingOn_scaled (h : IsYGraph o e) :
    IsOpen scaledDomain ∧
      IsPositiveEmbeddingOn o scaledDomain fun p => e ((7 / 60 : ℝ) • p) := by
  have hdo : IsOpen yGraphDomain := by
    simp only [yGraphDomain, ofPred_forall]
    exact isOpen_iInter_of_finite fun j => (((isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const)).isOpen_compl :
        IsOpen {p : Space3 | p j = 7 / 3 ∧ p (j + 2) = 0}ᶜ)
  let A : Space3 ≃L[ℝ] Space3 :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 (7 / 60 : ℝ) (by norm_num))
  have hA : ∀ p, A p = (7 / 60 : ℝ) • p := fun p => by simp [A, Units.smul_def]
  have hWo : IsOpen scaledDomain := hdo.preimage (continuous_const_smul _)
  refine ⟨hWo, ?_, ?_, finrank_euclideanSpace_fin, fun p hp => ?_⟩
  · have hi : IsOpenEmbedding fun p : scaledDomain => (⟨A p, by rw [hA]; exact p.2⟩ : yGraphDomain) :=
      IsOpenEmbedding.of_comp _ hdo.isOpenEmbedding_subtypeVal
        (A.toHomeomorph.isOpenEmbedding.comp hWo.isOpenEmbedding_subtypeVal)
    simpa [Function.comp_def, hA, Set.domRestrict_def] using h.isOpenEmbedding.comp hi
  · exact fun p hp => ((h.isLocalDiffeomorphAt _ hp).contMDiffAt.comp p
      (contDiff_const_smul (7 / 60 : ℝ)).contMDiff.contMDiffAt).contMDiffWithinAt
  · refine isPositiveFrame_differential_single (PreservesOrientationAt.comp (f := fun p : Space3 =>
      (7 / 60 : ℝ) • p) (h.orientation _ hp) ?_ ((h.isLocalDiffeomorphAt _ hp).mdifferentiableAt
        (by simp)) ((contDiff_const_smul (7 / 60 : ℝ)).contMDiff.contMDiffAt.mdifferentiableAt
          (n := ∞) (by simp)))
    refine preservesOrientationAt_affine (L := (7 / 60 : ℝ) • ContinuousLinearMap.id ℝ Space3)
      ((hasFDerivAt_id p).const_smul (7 / 60 : ℝ)) ?_
    simp [LinearMap.det_smul]

/-- Where a cube about a piece of the star sits in the scaled handlebody. -/
theorem star_mem_scaledDomain :
    (∀ v, ∀ p ∈ (threeLeaves.kind v).domain, threeLeaves.constituentChart v (cube p) ∈
      scaledDomain) ∧ ∀ e p, threeLeaves.edgeChart e (cube p) ∈ scaledDomain := by
  constructor
  · intro (v : Fin 4) p hp
    have hc := fun i => abs_lt.1 ((cube_props p).2 i)
    show starChart v (cube p) ∈ scaledDomain
    intro j ⟨h1, h2⟩
    simp only [PiLp.smul_apply, smul_eq_mul] at h1 h2
    have h1' : starChart v (cube p) j = 20 := by linarith
    have h2' : starChart v (cube p) (j + 2) = 0 := by linarith
    cases v using Fin.cases with
    | zero => rw [starChart_zero] at h1'; linarith [(hc j).2]
    | succ i =>
      have hd : cube p 0 ≠ 0 ∨ cube p 1 ≠ 0 := cube_mem_domain (k := .leaf) hp
      rw [starChart_succ] at h1' h2'
      have := hc 0
      have := hc 1
      have := hc 2
      fin_cases i <;> fin_cases j <;>
        simp [nodeTurn_zero, nodeTurn_one, nodeTurn_two] at h1' h2' <;>
        first
          | linarith
          | (rcases hd with hd | hd <;> exact hd (by linarith))
  · intro (i : Fin 3) p j ⟨h1, h2⟩
    have hc := fun i => abs_lt.1 ((cube_props p).2 i)
    change (((7 / 60 : ℝ) • starEdge i (cube p)) j) = _ at h1
    simp only [PiLp.smul_apply, smul_eq_mul] at h1
    have h1' : starEdge i (cube p) j = 20 := by linarith
    rw [starEdge_apply] at h1'
    have := hc 0
    have := hc 1
    have := hc 2
    fin_cases i <;> fin_cases j <;>
      simp [nodeTurn_zero, nodeTurn_one, nodeTurn_two] at h1' <;> linarith

/-- The regions of the models and the turned joints lie in `[-6, 6]³`. -/
theorem abs_le_six :
    (∀ (k : Constituent), ∀ p ∈ k.region, ∀ i, |p i| ≤ 6) ∧
      (∀ p ∈ edgeRegion, ∀ i, |p i| ≤ 6) ∧
      (∀ (k : Constituent) (j : Fin k.numEnds), ∀ p ∈ joint, k.turn j p ∈ k.region) ∧
      ∀ (b s : Bool), ∀ p ∈ joint, edgeTurn b (joinMap s p) ∈ edgeRegion := by
  have hslab : ∀ p ∈ slab, ∀ i, |p i| ≤ 6 := by
    rintro p ⟨⟨a, a'⟩, ⟨b, b'⟩, c, c'⟩ i
    fin_cases i <;> simp [abs_le] <;> constructor <;> linarith
  refine ⟨fun k p hp i => ?_, fun p hp i => ?_, fun k j p hp => ?_, fun b s p hp => ?_⟩
  · cases k with
    | node =>
      obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hp
      exact hslab q hq (i - j)
    | leaf => exact hslab p hp.1 i
    | diskLeaf => exact hslab p hp i
  · obtain ⟨⟨a, a'⟩, ⟨b, b'⟩, c, c'⟩ := mem_edgeRegion.1 hp
    fin_cases i <;> simp [abs_le] <;> constructor <;> linarith
  · obtain ⟨⟨a, a'⟩, hb, hc⟩ := hp
    exact (k.turn_mem j ⟨⟨by linarith, a'⟩, hb, hc⟩ (by nlinarith [sq_nonneg (p 1)])).1
  · obtain ⟨⟨a, a'⟩, ⟨b1, b1'⟩, c1, c1'⟩ := hp
    refine mem_iUnion.2 ⟨b, joinMap s p, ⟨?_, ?_, ?_⟩, rfl⟩ <;>
      cases s <;> simp [joinMap] <;> constructor <;> linarith

/-- The graph clasper with a node and three leaves in a Y-graph's neighbourhood. -/
def toGraphClasper (h : IsYGraph o e) : GraphClasper o where
  numConstituents := threeLeaves.numConstituents
  numEdges := threeLeaves.numEdges
  kind := threeLeaves.kind
  endEquiv := threeLeaves.endEquiv
  constituentChart v := fun p => e ((7 / 60 : ℝ) • threeLeaves.constituentChart v (cube p))
  edgeChart i := fun p => e ((7 / 60 : ℝ) • threeLeaves.edgeChart i (cube p))
  constituentChart_isPositiveEmbeddingOn v :=
    let ⟨hWo, hf⟩ := h.isPositiveEmbeddingOn_scaled
    ((isPositiveEmbeddingOn_cube (Constituent.isOpen_chartDomain _)).comp_on
      (Constituent.isOpen_chartDomain _) (Constituent.isOpen_chartDomain _)
      (fun _ => cube_mem_domain) (threeLeaves.constituentChart_isPositiveEmbeddingOn v)).comp_on
      (Constituent.isOpen_chartDomain _) hWo (star_mem_scaledDomain.1 v) hf
  edgeChart_isPositiveEmbeddingOn i :=
    let ⟨hWo, hf⟩ := h.isPositiveEmbeddingOn_scaled
    ((isPositiveEmbeddingOn_cube isOpen_univ).comp_on isOpen_univ isOpen_univ
      (fun _ _ => mem_univ _) (threeLeaves.edgeChart_isPositiveEmbeddingOn i)).comp_on
      isOpen_univ hWo (fun p _ => star_mem_scaledDomain.2 i p) hf
  constituents_disjoint v w hvw := Set.disjoint_left.2 <| by
    obtain ⟨-, hf⟩ := h.isPositiveEmbeddingOn_scaled
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
    have e' := hf.injOn
      (star_mem_scaledDomain.1 w q (Constituent.region_subset_domain _ hq))
      (star_mem_scaledDomain.1 v p (Constituent.region_subset_domain _ hp)) e
    rw [(cube_props q).1 (abs_le_six.1 _ q hq), (cube_props p).1 (abs_le_six.1 _ p hp)] at e'
    exact Set.disjoint_left.1 (threeLeaves.constituents_disjoint hvw) ⟨p, hp, rfl⟩ ⟨q, hq, e'⟩
  edges_disjoint i j hij := Set.disjoint_left.2 <| by
    obtain ⟨-, hf⟩ := h.isPositiveEmbeddingOn_scaled
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
    have e' := hf.injOn (star_mem_scaledDomain.2 j q) (star_mem_scaledDomain.2 i p) e
    rw [(cube_props q).1 (abs_le_six.2.1 q hq), (cube_props p).1 (abs_le_six.2.1 p hp)] at e'
    exact Set.disjoint_left.1 (threeLeaves.edges_disjoint hij) ⟨p, hp, rfl⟩ ⟨q, hq, e'⟩
  joined x := by
    obtain ⟨s, hs⟩ := threeLeaves.joined x
    refine ⟨s, fun p hp => ?_⟩
    simp only [(cube_props _).1 (abs_le_six.1 _ _ (abs_le_six.2.2.1 _ x.2 p hp)),
      (cube_props _).1 (abs_le_six.2.1 _ (abs_le_six.2.2.2 _ s p hp)), hs p hp]
  inter_subset v i := by
    obtain ⟨-, hf⟩ := h.isPositiveEmbeddingOn_scaled
    rintro _ ⟨⟨p, hp, rfl⟩, q, hq, e⟩
    have e' := hf.injOn (star_mem_scaledDomain.2 i q)
      (star_mem_scaledDomain.1 v p (Constituent.region_subset_domain _ hp)) e
    rw [(cube_props q).1 (abs_le_six.2.1 q hq), (cube_props p).1 (abs_le_six.1 _ p hp)] at e'
    obtain ⟨j, hj, r, ⟨u, hu, rfl⟩, er⟩ :=
      mem_iUnion₂.1 (threeLeaves.inter_subset v i ⟨⟨p, hp, rfl⟩, q, hq, e'⟩)
    refine mem_iUnion₂.2 ⟨j, hj, _, ⟨u, hu, rfl⟩, ?_⟩
    simp only [(cube_props p).1 (abs_le_six.1 _ p hp),
      (cube_props _).1 (abs_le_six.1 _ _ (abs_le_six.2.2.1 _ j u hu)), er]

end IsYGraph

end Canon

end
