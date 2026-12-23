/-
The Mayer–Vietoris sequence of a glued manifold, in terms of the two manifolds and the seam.
-/
import Canon.Lemmas.TopologicalTheories.Rho.Glue.Glued
import Canon.Lemmas.SingularHomology.GluedSpace

/-!
# The homology of a glued manifold

The thickened pieces of a glued manifold deform to the two manifolds and their intersection to
the seam, so the Mayer–Vietoris sequence of the thickenings is one of the manifolds and the seam.

## Main results

* `FarTopology.Rank.map_eA_eq_map_eB_iff`: exactness at the two manifolds.
* `FarTopology.Rank.exists_map_sub_map_eq_succ`: where the seam injects, the manifolds carry the
  next degree.
-/

open CategoryTheory AlgebraicTopology Function Set Topology SingularHomology FarTopology.Rho
open scoped unitInterval

noncomputable section

namespace FarTopology.Rank

variable {M V W Y : Type} [TopologicalSpace M] [TopologicalSpace V] [TopologicalSpace W]
  [TopologicalSpace Y] {iV : C(M, V)} {iW : C(M, W)} (G : Glued iV iW Y)
  {R : Type} [CommRing R] (C : ModuleCat.{0} R)

/-- The band around the seam, open of width one on either side. -/
theorem nhdA_inter_nhdB (S : Seam Y M) :
    S.nhdA ∩ S.nhdB = S.collar '' (Ioo (-1) 1 ×ˢ univ) := by
  refine subset_antisymm ?_ fun _ ⟨q, hq, h⟩ =>
    ⟨Or.inr ⟨q, ⟨hq.1.1, hq.2⟩, h⟩, Or.inr ⟨q, ⟨hq.1.2, hq.2⟩, h⟩⟩
  intro x hx
  obtain ⟨⟨s, y⟩, -, rfl⟩ := S.nhdA_inter_nhdB_subset hx
  refine ⟨(s, y), ⟨⟨?_, ?_⟩, trivial⟩, rfl⟩
  · rcases hx.1 with h | ⟨q, ⟨hq, -⟩, he⟩
    · linarith [(S.mem_A s y).1 h]
    · rwa [S.isOpenEmbedding.injective he] at hq
  · rcases hx.2 with h | ⟨q, ⟨hq, -⟩, he⟩
    · linarith [(S.mem_B s y).1 h]
    · rwa [S.isOpenEmbedding.injective he] at hq

/-- The first manifold in the thickened first piece. -/
def inNhdA : C(V, G.seam.nhdA) :=
  ⟨fun p => ⟨G.eA p, Or.inl (G.range_eA.subset (mem_range_self p))⟩, by fun_prop⟩

/-- The second manifold in the thickened second piece. -/
def inNhdB : C(W, G.seam.nhdB) :=
  ⟨fun p => ⟨G.eB p, Or.inl (G.range_eB.subset (mem_range_self p))⟩, by fun_prop⟩

/-- The seam in the band. -/
def inBand : C(M, ↥(G.seam.nhdA ∩ G.seam.nhdB)) :=
  ⟨fun y => ⟨G.seam.mid y, Or.inl ((G.seam.mem_A 0 y).2 le_rfl),
    Or.inl ((G.seam.mem_B 0 y).2 le_rfl)⟩, by fun_prop⟩

variable [T2Space Y] [CompactSpace M]

/-- The thickened first piece has the homology of the first manifold. -/
theorem bijective_map_inNhdA (k : ℕ) :
    Bijective (((singularHomologyFunctor (ModuleCat.{0} R) k).obj C).map
      (TopCat.ofHom (inNhdA G))) := by
  set S := G.seam
  have hst : ∀ s : ℝ, 2 ≤ |s| → Seam.stepA s = s := fun s hs => (le_abs.1 hs).elim
    (fun h => Seam.stepA_of_nonneg (by linarith)) fun h => Seam.stepA_of_le (by linarith)
  have hmem : ∀ (t : ℝ) (x : Y), x ∈ S.nhdA →
      S.push Seam.stepA Seam.continuous_stepA hst (t, x) ∈ S.nhdA := by
    rintro t x (hx | ⟨⟨s, y⟩, ⟨hs, -⟩, rfl⟩)
    · exact Or.inl (S.push_mem_A _ _ (fun s h => by rwa [Seam.stepA_of_nonneg h]) t hx)
    · refine Or.inr ⟨(s + max 0 (min t 1) * (Seam.stepA s - s), y), ⟨?_, trivial⟩,
        (S.pushFun_collar _ t s y).symm⟩
      have h : s ≤ Seam.stepA s := le_max_left _ _
      show -1 < s + _
      nlinarith [show -1 < s from hs, le_max_left 0 (min t 1), h]
  refine bijective_map_of_deformation C (show IsEmbedding (inNhdA G) from
    G.isEmbedding_eA.codRestrict _ fun p => (inNhdA G p).2)
    ⟨fun q : ↥S.nhdA × I =>
      ⟨S.push Seam.stepA Seam.continuous_stepA hst ((q.2 : ℝ), (q.1 : Y)), hmem _ _ q.1.2⟩,
      by fun_prop⟩
    (fun x => Subtype.ext (S.push_zero _ _ _)) (fun x => ?_)
    (fun p t => Subtype.ext (S.push_of_mem_A _ _ (fun _ => Seam.stepA_of_nonneg) _
      (G.range_eA.subset (mem_range_self p)))) k
  obtain ⟨p, hp⟩ := G.range_eA.symm.subset (S.collapseA.mapsU x.1 x.2)
  exact ⟨p, Subtype.ext hp⟩

/-- The thickened second piece has the homology of the second manifold. -/
theorem bijective_map_inNhdB (k : ℕ) :
    Bijective (((singularHomologyFunctor (ModuleCat.{0} R) k).obj C).map
      (TopCat.ofHom (inNhdB G))) := by
  set S := G.seam
  have hst : ∀ s : ℝ, 2 ≤ |s| → Seam.stepB s = s := fun s hs => (le_abs.1 hs).elim
    (fun h => Seam.stepB_of_le h) fun h => Seam.stepB_of_nonpos (by linarith)
  have hmem : ∀ (t : ℝ) (x : Y), x ∈ S.nhdB →
      S.push Seam.stepB Seam.continuous_stepB hst (t, x) ∈ S.nhdB := by
    rintro t x (hx | ⟨⟨s, y⟩, ⟨hs, -⟩, rfl⟩)
    · exact Or.inl (S.push_mem_B _ _ (fun s h => by rwa [Seam.stepB_of_nonpos h]) t hx)
    · refine Or.inr ⟨(s + max 0 (min t 1) * (Seam.stepB s - s), y), ⟨?_, trivial⟩,
        (S.pushFun_collar _ t s y).symm⟩
      have h : Seam.stepB s ≤ s := neg_le.1 (le_max_left _ _)
      show s + _ < 1
      nlinarith [show s < 1 from hs, le_max_left 0 (min t 1), h]
  refine bijective_map_of_deformation C (show IsEmbedding (inNhdB G) from
    G.isEmbedding_eB.codRestrict _ fun p => (inNhdB G p).2)
    ⟨fun q : ↥S.nhdB × I =>
      ⟨S.push Seam.stepB Seam.continuous_stepB hst ((q.2 : ℝ), (q.1 : Y)), hmem _ _ q.1.2⟩,
      by fun_prop⟩
    (fun x => Subtype.ext (S.push_zero _ _ _)) (fun x => ?_)
    (fun p t => Subtype.ext (S.push_of_mem_B _ _ (fun _ => Seam.stepB_of_nonpos) _
      (G.range_eB.subset (mem_range_self p)))) k
  obtain ⟨p, hp⟩ := G.range_eB.symm.subset (S.collapseB.mapsU x.1 x.2)
  exact ⟨p, Subtype.ext hp⟩

/-- The band has the homology of the seam. -/
theorem bijective_map_inBand (k : ℕ) :
    Bijective (((singularHomologyFunctor (ModuleCat.{0} R) k).obj C).map
      (TopCat.ofHom (inBand G))) := by
  set S := G.seam
  have hmem : ∀ (t : I) (x : Y), x ∈ S.nhdA ∩ S.nhdB →
      S.flatten ((t : ℝ), x) ∈ S.nhdA ∩ S.nhdB := by
    rw [nhdA_inter_nhdB]
    rintro t _ ⟨⟨s, y⟩, ⟨⟨h₁, h₂⟩, -⟩, rfl⟩
    refine ⟨(s + max 0 (min (t : ℝ) 1) * ((Seam.stepA ∘ Seam.stepB) s - s), y), ⟨?_, trivial⟩,
      (S.pushFun_collar _ _ s y).symm⟩
    have h0 : (Seam.stepA ∘ Seam.stepB) s = 0 := by
      rcases le_total 0 s with h | h
      · rw [comp_apply, Seam.stepB_of_mem h h₂.le, Seam.stepA_of_nonneg le_rfl]
      · rw [comp_apply, Seam.stepB_of_nonpos h, Seam.stepA_of_mem h₁.le h]
    rw [h0, min_eq_left t.2.2, max_eq_right t.2.1]
    constructor <;> nlinarith [t.2.1, t.2.2]
  refine bijective_map_of_deformation C (show IsEmbedding (inBand G) from
    S.isEmbedding_mid.codRestrict _ fun p => (inBand G p).2)
    ⟨fun q : ↥(S.nhdA ∩ S.nhdB) × I =>
      ⟨S.flatten ((q.2 : ℝ), (q.1 : Y)), hmem q.2 _ q.1.2⟩, by fun_prop⟩
    (fun x => Subtype.ext (S.flatten_zero _)) (fun x => ?_)
    (fun p t => Subtype.ext (S.flatten_mid _ p)) k
  obtain ⟨⟨s, y⟩, ⟨hs, -⟩, h⟩ := (nhdA_inter_nhdB S).subset x.2
  refine ⟨y, Subtype.ext ?_⟩
  show S.mid y = S.flatten (1, x.1)
  rw [← h, S.flatten_one_collar hs.1.le hs.2.le]

omit [T2Space Y] [CompactSpace M] in
/-- The thickenings cover the glued manifold by two open sets. -/
theorem isCoverSquare_nhd :
    IsCoverSquare (G.seam.nhdA ∩ G.seam.nhdB) G.seam.nhdA G.seam.nhdB univ :=
  ⟨G.seam.isOpen_nhdA, G.seam.isOpen_nhdB, rfl, G.seam.nhdA_union_nhdB⟩

omit [T2Space Y] [CompactSpace M] in
/-- The first manifold in the glued one, through the thickened first piece. -/
theorem map_eA_apply (k : ℕ)
    (u : ((singularHomologyFunctor (ModuleCat.{0} R) k).obj C).obj (TopCat.of V)) :
    (((singularHomologyFunctor (ModuleCat.{0} R) k).obj C).map (TopCat.ofHom G.eA)).hom u =
      univHomologyEquiv C k (subspaceHomologyIncl C (isCoverSquare_nhd G).left_subset k
        ((((singularHomologyFunctor (ModuleCat.{0} R) k).obj C).map
          (TopCat.ofHom (inNhdA G))).hom u)) := by
  have e : TopCat.ofHom G.eA = TopCat.ofHom (inNhdA G) ≫
      subspaceInclusion (isCoverSquare_nhd G).left_subset ≫
        (TopCat.isoOfHomeo (Homeomorph.Set.univ Y)).hom := rfl
  rw [e, Functor.map_comp, Functor.map_comp]
  rfl

omit [T2Space Y] [CompactSpace M] in
/-- The second manifold in the glued one, through the thickened second piece. -/
theorem map_eB_apply (k : ℕ)
    (v : ((singularHomologyFunctor (ModuleCat.{0} R) k).obj C).obj (TopCat.of W)) :
    (((singularHomologyFunctor (ModuleCat.{0} R) k).obj C).map (TopCat.ofHom G.eB)).hom v =
      univHomologyEquiv C k (subspaceHomologyIncl C (isCoverSquare_nhd G).right_subset k
        ((((singularHomologyFunctor (ModuleCat.{0} R) k).obj C).map
          (TopCat.ofHom (inNhdB G))).hom v)) := by
  have e : TopCat.ofHom G.eB = TopCat.ofHom (inNhdB G) ≫
      subspaceInclusion (isCoverSquare_nhd G).right_subset ≫
        (TopCat.isoOfHomeo (Homeomorph.Set.univ Y)).hom := rfl
  rw [e, Functor.map_comp, Functor.map_comp]
  rfl

omit [T2Space Y] [CompactSpace M] in
/-- The seam in the band and in the first manifold. -/
theorem incl_left_inBand (k : ℕ)
    (y : ((singularHomologyFunctor (ModuleCat.{0} R) k).obj C).obj (TopCat.of M)) :
    subspaceHomologyIncl C (isCoverSquare_nhd G).subset_left k
        ((((singularHomologyFunctor (ModuleCat.{0} R) k).obj C).map
          (TopCat.ofHom (inBand G))).hom y) =
      (((singularHomologyFunctor (ModuleCat.{0} R) k).obj C).map (TopCat.ofHom (inNhdA G))).hom
        ((((singularHomologyFunctor (ModuleCat.{0} R) k).obj C).map (TopCat.ofHom iV)).hom y) := by
  have e : TopCat.ofHom (inBand G) ≫ subspaceInclusion (isCoverSquare_nhd G).subset_left =
      TopCat.ofHom iV ≫ TopCat.ofHom (inNhdA G) := by
    ext p
    exact (ContinuousMap.congr_fun G.eA_comp p).symm
  have h := congrArg
    (fun f => (((singularHomologyFunctor (ModuleCat.{0} R) k).obj C).map f).hom y) e
  simpa only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
    subspaceHomologyIncl_eq] using h

omit [T2Space Y] [CompactSpace M] in
/-- The seam in the band and in the second manifold. -/
theorem incl_right_inBand (k : ℕ)
    (y : ((singularHomologyFunctor (ModuleCat.{0} R) k).obj C).obj (TopCat.of M)) :
    subspaceHomologyIncl C (isCoverSquare_nhd G).subset_right k
        ((((singularHomologyFunctor (ModuleCat.{0} R) k).obj C).map
          (TopCat.ofHom (inBand G))).hom y) =
      (((singularHomologyFunctor (ModuleCat.{0} R) k).obj C).map (TopCat.ofHom (inNhdB G))).hom
        ((((singularHomologyFunctor (ModuleCat.{0} R) k).obj C).map (TopCat.ofHom iW)).hom y) := by
  have e : TopCat.ofHom (inBand G) ≫ subspaceInclusion (isCoverSquare_nhd G).subset_right =
      TopCat.ofHom iW ≫ TopCat.ofHom (inNhdB G) := by
    ext p
    exact (ContinuousMap.congr_fun G.eB_comp p).symm
  have h := congrArg
    (fun f => (((singularHomologyFunctor (ModuleCat.{0} R) k).obj C).map f).hom y) e
  simpa only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
    subspaceHomologyIncl_eq] using h

/-- **Exactness at the two manifolds.** Classes of the two manifolds have one image in the glued
manifold exactly when they come from one class of the seam. -/
theorem map_eA_eq_map_eB_iff (k : ℕ)
    (u : ((singularHomologyFunctor (ModuleCat.{0} R) k).obj C).obj (TopCat.of V))
    (v : ((singularHomologyFunctor (ModuleCat.{0} R) k).obj C).obj (TopCat.of W)) :
    (((singularHomologyFunctor (ModuleCat.{0} R) k).obj C).map (TopCat.ofHom G.eA)).hom u =
        (((singularHomologyFunctor (ModuleCat.{0} R) k).obj C).map (TopCat.ofHom G.eB)).hom v ↔
      ∃ y,
        (((singularHomologyFunctor (ModuleCat.{0} R) k).obj C).map (TopCat.ofHom iV)).hom y = u ∧
        (((singularHomologyFunctor (ModuleCat.{0} R) k).obj C).map (TopCat.ofHom iW)).hom y = v :=
    by
  rw [map_eA_apply, map_eB_apply, (univHomologyEquiv C k).injective.eq_iff,
    (isCoverSquare_nhd G).incl_eq_incl_iff C k]
  constructor
  · rintro ⟨q, hqA, hqB⟩
    obtain ⟨y, rfl⟩ := (bijective_map_inBand G C k).2 q
    rw [incl_left_inBand] at hqA
    rw [incl_right_inBand] at hqB
    exact ⟨y, (bijective_map_inNhdA G C k).1 hqA, (bijective_map_inNhdB G C k).1 hqB⟩
  · rintro ⟨y, rfl, rfl⟩
    exact ⟨_, incl_left_inBand G C k y, incl_right_inBand G C k y⟩

/-- **Generation by the two manifolds.** If the seam injects into the first manifold in degree
`k`, every class of degree `k + 1` of the glued manifold is a difference of classes of the two. -/
theorem exists_map_sub_map_eq_succ (k : ℕ)
    (hinj : Injective (((singularHomologyFunctor (ModuleCat.{0} R) k).obj C).map
      (TopCat.ofHom iV)))
    (x : ((singularHomologyFunctor (ModuleCat.{0} R) (k + 1)).obj C).obj (TopCat.of Y)) :
    ∃ u v, (((singularHomologyFunctor (ModuleCat.{0} R) (k + 1)).obj C).map
        (TopCat.ofHom G.eA)).hom u -
      (((singularHomologyFunctor (ModuleCat.{0} R) (k + 1)).obj C).map
        (TopCat.ofHom G.eB)).hom v = x := by
  have h := isCoverSquare_nhd G
  obtain ⟨x', rfl⟩ := (univHomologyEquiv C (k + 1)).surjective x
  have hb : h.bd C k x' = 0 := by
    obtain ⟨y, hy⟩ := (bijective_map_inBand G C k).2 (h.bd C k x')
    have h1 := h.incl_left_bd C k x'
    rw [← hy, incl_left_inBand] at h1
    rw [← hy, hinj ((bijective_map_inNhdA G C k).1 (h1.trans (map_zero _).symm) |>.trans
      (map_zero _).symm), map_zero]
  obtain ⟨u', v', rfl⟩ := (h.bd_eq_zero_iff C k x').1 hb
  obtain ⟨u, rfl⟩ := (bijective_map_inNhdA G C (k + 1)).2 u'
  obtain ⟨v, rfl⟩ := (bijective_map_inNhdB G C (k + 1)).2 v'
  exact ⟨u, v, by rw [map_sub, ← map_eA_apply, ← map_eB_apply]⟩

end FarTopology.Rank

end
