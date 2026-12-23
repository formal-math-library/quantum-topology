/-
Uniqueness of smooth structures on three-manifolds with boundary.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.Manifold.InteriorManifold
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.Manifold.OpenBoundaryCollar
import Canon.Lemmas.Surface.OpenSmoothing
import Canon.Lemmas.Topology.ClosedCollar
import Canon.Topology.ThreeManifold.SmoothUniqueness.Proofs

/-!
# Uniqueness of smooth structures on three-manifolds with boundary

Homeomorphic smooth three-manifolds with boundary, compact or not, are diffeomorphic.  A
homeomorphism is straightened in collars of the boundaries to a product with its boundary map, which
is moved to a diffeomorphism of surfaces, and then the interior is smoothed relative to a closed
neighbourhood of the boundary.

Route: the smoothing of homeomorphisms of surfaces and of three-manifolds without boundary.

## Main results

* `Manifold3.exists_homeomorph_regular_boundary`
* `Manifold3.nonempty_diffeomorph_of_homeomorph`
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Manifold3

variable {M N : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]

/-- Homeomorphic three-manifolds with boundary are homeomorphic by a map that is a local
diffeomorphism on a closed neighbourhood of the boundary. -/
theorem exists_homeomorph_regular_boundary (e : M ≃ₜ N) :
    ∃ (e₁ : M ≃ₜ N) (P : Set M), IsClosed P ∧ (∀ x ∈ (𝓡∂ 3).boundary M, P ∈ 𝓝 x) ∧
      ∀ x ∈ P, IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ e₁ x := by
  have : SigmaCompactSpace N := e.symm.isClosedEmbedding.sigmaCompactSpace
  let BM := (𝓡∂ 3).boundary M
  let BN := (𝓡∂ 3).boundary N
  let csM : ChartedSpace (EuclideanSpace ℝ (Fin 2)) BM :=
    Manifold.BoundaryChart.boundaryChartedSpace 3 M
  let csN : ChartedSpace (EuclideanSpace ℝ (Fin 2)) BN :=
    Manifold.BoundaryChart.boundaryChartedSpace 3 N
  have : IsManifold (𝓡 2) ∞ BM := Manifold.BoundaryChart.isManifold_boundary 3 M
  have : IsManifold (𝓡 2) ∞ BN := Manifold.BoundaryChart.isManifold_boundary 3 N
  have : SigmaCompactSpace BM := (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (M := M) (n := ∞)
    (by simp)).isClosedEmbedding_subtypeVal.sigmaCompactSpace
  obtain ⟨cM, hcM, hcMe, hcM0, hcMc⟩ := Manifold.exists_closedCollar_boundary (m := 2) (W := M)
  obtain ⟨cN, hcN, hcNe, hcN0, hcNc⟩ := Manifold.exists_closedCollar_boundary (m := 2) (W := N)
  let b : BM ≃ₜ BN := e.subtype (p := (· ∈ (𝓡∂ 3).boundary M)) (q := (· ∈ (𝓡∂ 3).boundary N))
    fun x => (Brouwer.isBoundaryPoint_iff_of_isOpenEmbedding (𝓡∂ 3) (𝓡∂ 3) e.isOpenEmbedding x).symm
  -- a motion of the boundary that ends where `b` is a diffeomorphism
  obtain ⟨d, hd, hbd⟩ := Surface.exists_isotopicB_isLocalDiffeomorph b
  obtain ⟨⟨F, hF⟩⟩ := hd.symm
  -- the straightened homeomorphism
  obtain ⟨E, hE, hEc⟩ := Manifold.exists_equiv_collarPush hcMe hcMc hcNe hcNc e b
    fun x => by rw [hcM0, hcN0]; rfl
  obtain ⟨G, hG, hGc⟩ := Manifold.exists_equiv_collarShift hcMe hcMc (H := fun s x => F (s, x))
    F.continuous (fun s => (hF s).bijective) fun x => F.apply_zero x
  let T : M ≃ N := G.trans E
  have hT : Continuous T := hE.comp hG
  have hTc : ∀ r x, Manifold.halfLineCoord r ≤ 1 → T (cM (r, x)) = cN (r, b (d x)) :=
    fun r x hr => by
      show E (G _) = _
      rw [hGc r x hr, hEc r _ hr]
      exact congrArg (fun y => cN (r, b y)) (F.apply_one x)
  have hreg : ∀ p, Manifold.halfLineCoord p.1 < 1 →
      IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ T (cM p) := fun p hp => by
    have hB : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ (cN ∘ Prod.map id (b ∘ d)) p :=
      (((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph p.1).prodMap
        (hbd p.2)).comp (K := 𝓡∂ 3) (P := N) (hcN _)
    refine (hcM p).of_comp_right (hB.congr_of_eventuallyEq ?_)
    filter_upwards [(isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst)
      continuous_const).mem_nhds hp] with q hq
    exact hTc q.1 q.2 (le_of_lt hq)
  have hopen : IsOpenMap T := IsOpenMap.of_nhds_le fun x => by
    by_cases hx : x ∈ (𝓡∂ 3).boundary M
    · have := (hreg (Manifold.halfLineMk 0, ⟨x, hx⟩) (by simp)).map_nhds_eq'
      rw [hcM0] at this
      exact this.ge
    · obtain ⟨X, _, _, _, _, ι, hι, hιe, hιr⟩ := Manifold.exists_interiorManifold (𝓡∂ 3) M
      obtain ⟨u, rfl⟩ : x ∈ range ι := by rwa [hιr, ← ModelWithCorners.compl_boundary]
      rw [← hιe.map_nhds_eq, map_map]
      exact (Brouwer.isOpenMap_of_continuous_of_injective rfl (𝓡∂ 3).continuous (𝓡∂ 3).injective
        (fun p => ⟨chartAt (EuclideanSpace ℝ (Fin 3)) p, mem_chart_source _ p⟩)
        (fun q => ⟨chartAt (EuclideanHalfSpace 3) q, mem_chart_source _ q⟩)
        (hT.comp hιe.continuous) (T.injective.comp hιe.injective)).nhds_le u
  refine ⟨T.toHomeomorphOfContinuousOpen hT hopen, _, hcMc (1 / 2), fun x hx => ?_, ?_⟩
  · have := hcMe.isOpenMap.image_mem_nhds (x := (Manifold.halfLineMk 0, ⟨x, hx⟩))
      (mem_of_superset ((isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst)
        continuous_const).mem_nhds (by simp)) fun p (hp : Manifold.halfLineCoord p.1 < 1 / 2) =>
          le_of_lt hp)
    rwa [hcM0] at this
  · rintro _ ⟨p, hp, rfl⟩
    exact hreg p (lt_of_le_of_lt hp (by norm_num))

/-- **Uniqueness of smooth structures on three-manifolds with boundary**, compact or not. -/
theorem nonempty_diffeomorph_of_homeomorph (e : M ≃ₜ N) :
    Nonempty (M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ N) := by
  obtain ⟨f, P, hP, hbP, hreg⟩ := exists_homeomorph_regular_boundary e
  have := (𝓡∂ 3).secondCountableTopology
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  obtain ⟨X, _, _, _, _, ι, hι, hιe, hιr⟩ := Manifold.exists_interiorManifold (𝓡∂ 3) M
  obtain ⟨Y, _, _, _, _, j, hj, hje, hjr⟩ := Manifold.exists_interiorManifold (𝓡∂ 3) N
  have : SecondCountableTopology X := hιe.isEmbedding.secondCountableTopology
  have hfr : ∀ x, f x ∈ range j ↔ x ∈ range ι := fun x => by
    rw [hιr, hjr]
    exact Brouwer.isInteriorPoint_iff_of_isOpenEmbedding (𝓡∂ 3) (𝓡∂ 3) f.isOpenEmbedding x
  have hrange : range (f ∘ ι) = range j := ext fun y => by
    obtain ⟨x, rfl⟩ := f.surjective y
    rw [range_comp, f.injective.mem_set_image, hfr]
  let g : X ≃ₜ Y := (f.isOpenEmbedding.comp hιe).isEmbedding.toHomeomorph.trans
    ((Homeomorph.setCongr hrange).trans hje.isEmbedding.toHomeomorph.symm)
  have hg : ∀ u, j (g u) = f (ι u) := fun u =>
    congrArg Subtype.val (hje.isEmbedding.toHomeomorph.apply_symm_apply _)
  obtain ⟨Φ, hΦ⟩ := SmoothUniqueness.exists_diffeomorph_eqOn g (hP.preimage hιe.continuous)
    fun u hu => (hj (g u)).of_comp g.continuous.continuousAt
      (((hι u).comp (K := 𝓡∂ 3) (P := N) (hreg _ hu)).congr_of_eventuallyEq
        (Eventually.of_forall hg))
  -- the diffeomorphism of the interiors and the homeomorphism near the boundary
  let D : M → N := extend ι (j ∘ Φ) f
  have hD : ∀ u, D (ι u) = j (Φ u) := fun u => hιe.injective.extend_apply _ _ u
  have hD' : ∀ x ∉ range ι, D x = f x := fun x hx => extend_apply' _ _ _ hx
  have hDP : ∀ x ∈ P, D x = f x := fun x hx => by
    by_cases h : x ∈ range ι
    · obtain ⟨u, rfl⟩ := h
      rw [hD, hΦ hx, hg]
    · exact hD' x h
  have hloc : IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ D := fun x => by
    by_cases h : x ∈ range ι
    · obtain ⟨u, rfl⟩ := h
      exact (hι u).of_comp_right (((Φ.isLocalDiffeomorph u).comp (K := 𝓡∂ 3) (P := N)
        (hj _)).congr_of_eventuallyEq (Eventually.of_forall hD))
    · have hx := hbP x (by rwa [hιr, ← ModelWithCorners.compl_boundary, notMem_compl_iff] at h)
      exact (hreg x (mem_of_mem_nhds hx)).congr_of_eventuallyEq (eventually_of_mem hx hDP)
  have hDr : ∀ x, D x ∈ range j ↔ x ∈ range ι := fun x => by
    by_cases h : x ∈ range ι
    · obtain ⟨u, rfl⟩ := h
      exact iff_of_true ⟨Φ u, (hD u).symm⟩ ⟨u, rfl⟩
    · rw [hD' x h, hfr]
  refine ⟨hloc.diffeomorphOfBijective ⟨fun x y h => ?_, fun z => ?_⟩⟩
  · by_cases hx : x ∈ range ι
    · obtain ⟨v, rfl⟩ := (hDr y).1 (h ▸ (hDr x).2 hx)
      obtain ⟨u, rfl⟩ := hx
      rw [hD, hD] at h
      rw [Φ.injective (hje.injective h)]
    · have hy : y ∉ range ι := fun hy => hx ((hDr x).1 (h ▸ (hDr y).2 hy))
      rw [hD' x hx, hD' y hy] at h
      exact f.injective h
  · by_cases hz : z ∈ range j
    · obtain ⟨v, rfl⟩ := hz
      exact ⟨ι (Φ.symm v), by rw [hD, Φ.apply_symm_apply]⟩
    · have hx : f.symm z ∉ range ι := fun h => hz (f.apply_symm_apply z ▸ (hfr _).2 h)
      exact ⟨f.symm z, (hD' _ hx).trans (f.apply_symm_apply z)⟩

end Manifold3
