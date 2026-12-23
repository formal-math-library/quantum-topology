import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldIndices
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldInvariantTubes
import Canon.Other.Proofs.Lemmas.Topology.PuncturedStarRegion

/-!
# Chains and fields of a surgery read in space

The part of a surgery that comes from space is everything but the new cores and the image of the
added point. A chain there is read in space with its boundary, and so are the indices of a field
whose zeros lie there and the regions there that are pictured as points.

## Main definitions

* `Canon.Link.IsSurgeryGluing.spaceChain`

## Main results

* `Canon.Link.IsSurgeryGluing.range_spatial`
* `Canon.Link.IsSurgeryGluing.exists_spaceChain_indices`
-/

noncomputable section

open Set Metric Topology Function
open scoped Manifold ContDiff

namespace Canon.Link.IsSurgeryGluing

open FieldDegree

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {ψ : SphereThree → M} {L : Link}
  {τ : Fin L.numComponents → ℝ × ℂ → (EuclideanSpace ℝ (Fin 3))}
      {σ : Fin L.numComponents → ℝ × ℂ → M}
  (g : L.IsSurgeryGluing o τ ψ σ)

/-- A chain of a surgery read in space, the simplices that leave the part from space forgotten. -/
def spaceChain (n : ℕ) : singularChains M n →+ singularChains (EuclideanSpace ℝ (Fin 3)) n :=
  (pushChain (subtypeInclusion L.complement) n).comp
    ((pushChain (g.isOpenEmbedding_spatial.isEmbedding.toHomeomorph.symm :
        C(range g.spatial, ↥L.complement)) n).comp (chainRestriction (range g.spatial) n))

theorem spatial_apply (x : ↥L.complement) : g.spatial x = ψ (toSphereThree x) := rfl

include g

/-- The part of a surgery from space is everything but the cores and the added point. -/
theorem range_spatial :
    range g.spatial = {x | x ∉ tubeCores σ ∧ x ≠ ψ SphereThree.northPole} := by
  have hN : SphereThree.northPole ∉ L.sphereImage := fun ⟨x, _, hx⟩ =>
    toSphereThree_ne_northPole x hx
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨fun h => ?_, fun h => toSphereThree_ne_northPole x.1
      (g.exterior_injective (L.complementMap x).2 hN h)⟩
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 h
    exact g.core_notMem i t ⟨_, (L.complementMap x).2, ht.symm⟩
  · rintro ⟨hc, hp⟩
    obtain ⟨q, hq, rfl⟩ | ⟨i, t, rfl⟩ := g.cover p
    · have hqN : q ≠ SphereThree.northPole := fun h => hp (h ▸ rfl)
      have e := toSphereThree_ofSphereThree hqN
      exact ⟨⟨ofSphereThree q, fun h => hq (show q ∈ L.sphereImage from ⟨_, h, e⟩)⟩, congrArg ψ e⟩
    · exact (hc (mem_iUnion.2 ⟨i, t, rfl⟩)).elim

/-- A field read in space vanishes where the field does. -/
theorem pullVector_eq_zero_iff (X : ∀ x : M, TangentSpace (𝓡 3) x) {x : (EuclideanSpace ℝ (Fin 3))}
    (hx : x ∈ L.complement) :
    pullVector (ψ ∘ toSphereThree) X x = 0 ↔ X (ψ (toSphereThree x)) = 0 := by
  have h := differential_pullVector (s := X) (g.isLocalDiffeomorphAt_exterior hx)
  constructor
  · intro h0
    rw [h0, map_zero] at h
    exact h.symm
  · intro h0
    exact (bijective_differential (g.isLocalDiffeomorphAt_exterior hx) (by simp)).1
      (h.trans (h0.trans (map_zero _).symm))

theorem continuousOn_pullVector {X : ∀ x : M, TangentSpace (𝓡 3) x}
    (hX : Continuous fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M)) :
    ContinuousOn (pullVector (ψ ∘ toSphereThree) X) L.complement := fun _ hx =>
  (continuousAt_pullVector (g.isLocalDiffeomorphAt_exterior hx) hX).continuousWithinAt

/-- The punctured tubes lie, placed in the surgery, in the new solid tori of the same radius. -/
theorem exists_solid_eq_of_mem_thinCollar {R : ℝ} {x : (EuclideanSpace ℝ (Fin 3))}
    (hx : x ∈ thinCollar τ R) :
    ∃ i p, ‖p.2‖ < R ∧ σ i p = ψ (toSphereThree x) := by
  obtain ⟨i, ⟨u, z⟩, hz, hzR, rfl⟩ := hx
  obtain ⟨p, hp, e, -, -⟩ := g.differential_tube i u hz
  exact ⟨i, p, hp.trans_lt hzR, e.symm⟩

/-- A set without points of the new solid tori misses the punctured tubes in space. -/
theorem disjoint_spaceDomain_thinCollar {C : Set M} {R : ℝ}
    (hC : ∀ i (p : ℝ × ℂ), ‖p.2‖ < R → σ i p ∉ C) :
    Disjoint (g.spaceDomain C) (thinCollar τ R) :=
  Set.disjoint_left.2 fun x hx hxR => by
    obtain ⟨i, p, hp, e⟩ := g.exists_solid_eq_of_mem_thinCollar hxR
    exact hC i p hp (e ▸ hx.2)

theorem spaceChain_mem {C : Set M} {n : ℕ} {c : singularChains M n} (hc : c ∈ chainsWithin C n) :
    g.spaceChain n c ∈ chainsWithin (g.spaceDomain C) n := by
  refine map_mem_of_mem_chainsOf _ (fun s hs => ?_) hc
  rw [spaceChain, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, chainRestriction,
    evalChain_toChain]
  split_ifs with h
  · rw [pushChain_toChain, pushChain_toChain]
    refine toChain_mem_chainsOf ?_
    rintro _ ⟨t, rfl⟩
    set e := g.isOpenEmbedding_spatial.isEmbedding.toHomeomorph
    refine ⟨(e.symm ⟨s t, h ⟨t, rfl⟩⟩).2, ?_⟩
    show ψ (toSphereThree ((e.symm ⟨s t, h ⟨t, rfl⟩⟩).1)) ∈ C
    rw [← g.spatial_apply,
      show g.spatial (e.symm ⟨s t, h ⟨t, rfl⟩⟩) = s t from
        congrArg Subtype.val (e.apply_symm_apply ⟨s t, h ⟨t, rfl⟩⟩)]
    exact hs ⟨t, rfl⟩
  · rw [map_zero, map_zero]
    exact zero_mem _

/-- A chain of the complement placed in the surgery is read back. -/
theorem spaceChain_pushChain {n : ℕ} (c : singularChains ↥L.complement n) :
    g.spaceChain n (pushChain g.spatial n c) = pushChain (subtypeInclusion L.complement) n c := by
  set e := g.isOpenEmbedding_spatial.isEmbedding.toHomeomorph
  have h : g.spatial = (subtypeInclusion (range g.spatial)).comp
      (e : C(↥L.complement, range g.spatial)) :=
    ContinuousMap.ext fun _ => rfl
  rw [spaceChain, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    show pushChain g.spatial n c = pushChain (subtypeInclusion (range g.spatial)) n
        (pushChain (e : C(↥L.complement, range g.spatial)) n c) by rw [← pushChain_comp, ← h],
    chainRestriction_pushChain]
  refine congrArg (pushChain (subtypeInclusion L.complement) n) ?_
  rw [← pushChain_comp]
  exact (congrArg (fun f => pushChain f n c) (ContinuousMap.ext e.symm_apply_apply :
    (e.symm : C(range g.spatial, ↥L.complement)).comp
      (e : C(↥L.complement, range g.spatial)) = ContinuousMap.id _)).trans (pushChain_id c)

/-- A chain of the part from space is placed there by a chain of the complement. -/
theorem exists_pushChain_spatial_eq {n : ℕ} {c : singularChains M n}
    (hc : c ∈ chainsWithin (range g.spatial) n) : ∃ c', pushChain g.spatial n c' = c := by
  set e := g.isOpenEmbedding_spatial.isEmbedding.toHomeomorph
  refine ⟨pushChain (e.symm : C(range g.spatial, ↥L.complement)) n
    (chainRestriction (range g.spatial) n c), ?_⟩
  rw [← pushChain_comp,
    show g.spatial.comp (e.symm : C(range g.spatial, ↥L.complement)) =
        subtypeInclusion (range g.spatial) from
      ContinuousMap.ext fun x => congrArg Subtype.val (e.apply_symm_apply x),
    pushChain_chainRestriction hc]

theorem singularBoundary_spaceChain {n : ℕ} {c : singularChains M (n + 1)}
    (hc : c ∈ chainsWithin (range g.spatial) (n + 1)) :
    singularBoundary (EuclideanSpace ℝ (Fin 3)) n (g.spaceChain (n + 1) c) = g.spaceChain n
        (singularBoundary M n c) := by
  obtain ⟨c', rfl⟩ := g.exists_pushChain_spatial_eq hc
  rw [g.spaceChain_pushChain, ← pushChain_singularBoundary, ← pushChain_singularBoundary,
    g.spaceChain_pushChain]

theorem spaceChain_pointChain (x : ↥L.complement) :
    g.spaceChain 0 (Hurewicz.pointChain (g.spatial x)) = pointChain
        (x : (EuclideanSpace ℝ (Fin 3))) := by
  have h : Hurewicz.pointChain (g.spatial x) =
      pushChain g.spatial 0 (SingularSimplex.toChain (ContinuousMap.const _ x)) :=
    (pushChain_toChain (X := ↥L.complement) g.spatial (ContinuousMap.const _ x)).symm
  rw [h, g.spaceChain_pushChain, pushChain_toChain]
  rfl

/-- The chain of the indices of a field with zeros in the part from space is read as the chain of
the indices of the field read in space. -/
theorem exists_spaceChain_indices {X : ∀ x : M, TangentSpace (𝓡 3) x}
    (hX : Continuous fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M))
    (h0 : ∀ x, X x = 0 → x ∈ range g.spatial) {d : singularChains M 0}
    (hd : HasFieldIndices X d) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin 3)), (∀ x, x ∈ P ↔ x ∈ L.complement ∧ X
        (ψ (toSphereThree x)) = 0) ∧
      IsSingularField L.complement (pullVector (ψ ∘ toSphereThree) X) P ∧
      g.spaceChain 0 d =
        ∑ p ∈ P, fieldIndex (pullVector (ψ ∘ toSphereThree) X) p • pointChain p := by
  classical
  obtain ⟨Q, m, hQ, rfl, hm⟩ := hd
  choose q hq using fun p : {p // p ∈ Q} => h0 p ((hQ p).2 p.2)
  let P : Finset (EuclideanSpace ℝ (Fin 3)) := Q.attach.image fun p =>
      (q p : (EuclideanSpace ℝ (Fin 3)))
  have hP : ∀ x, x ∈ P ↔ x ∈ L.complement ∧ X (ψ (toSphereThree x)) = 0 := fun x => by
    constructor
    · intro hx
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨(q p).2, by rw [← g.spatial_apply, hq, hQ]; exact p.2⟩
    · rintro ⟨hx, hx0⟩
      refine Finset.mem_image.2 ⟨⟨_, (hQ _).1 hx0⟩, Finset.mem_attach _ _, ?_⟩
      exact congrArg Subtype.val (g.isOpenEmbedding_spatial.injective (a₁ := q ⟨_, (hQ _).1 hx0⟩)
        (a₂ := ⟨x, hx⟩) (hq _))
  refine ⟨P, hP, ⟨L.isCompact_image.isClosed.isOpen_compl, g.continuousOn_pullVector hX,
    fun x hx => ((hP x).1 hx).1, fun x hx hxP h => hxP ((hP x).2
      ⟨hx, (g.pullVector_eq_zero_iff X hx).1 h⟩)⟩, ?_⟩
  have hinj : InjOn (fun p => (q p : (EuclideanSpace ℝ (Fin 3)))) ↑Q.attach := fun a _ b _ h =>
    Subtype.ext (by rw [← hq a, ← hq b, show q a = q b from Subtype.ext h])
  rw [map_sum, ← Finset.sum_attach, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_zsmul, ← hm p p.2 (ψ ∘ toSphereThree) _ (g.isLocalDiffeomorphAt_exterior (q p).2) (hq p),
    ← hq p, g.spaceChain_pointChain]

/-- A region of the part from space that is pictured as a point is one in space. -/
theorem isPuncturedRegion_spaceDomain {R K : Set M} (h : IsPuncturedRegion R K)
    (hR : R ⊆ range g.spatial) : IsPuncturedRegion (g.spaceDomain R) (g.spaceDomain K) := by
  have e : ∀ C : Set M, g.spaceDomain C = Subtype.val '' (g.spatial ⁻¹' C) := fun C => by
    ext x
    exact ⟨fun hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩, fun ⟨y, hy, hyx⟩ => hyx ▸ ⟨y.2, hy⟩⟩
  rw [e, e]
  exact (h.preimage g.isOpenEmbedding_spatial hR).image
    L.isCompact_image.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal

/-- The closed new solid tori of a radius, over a period. -/
theorem solid_mem_iUnion {R : ℝ} (i : Fin L.numComponents) (p : ℝ × ℂ) (hp : ‖p.2‖ ≤ R) :
    σ i p ∈ ⋃ j, σ j '' (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) R) := by
  refine mem_iUnion.2 ⟨i, (Int.fract p.1, p.2),
    ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, mem_closedBall_zero_iff.2 hp⟩, ?_⟩
  have hP : Function.Periodic (fun s => σ i (s, p.2)) 1 := fun s => g.solid_periodic i s p.2
  simpa [Int.self_sub_floor] using hP.sub_int_mul_eq ⌊p.1⌋ (x := p.1)

theorem isCompact_iUnion_solid (R : ℝ) :
    IsCompact (⋃ j, σ j '' (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) R)) :=
  isCompact_iUnion fun j => (isCompact_Icc.prod (isCompact_closedBall _ _)).image
    (continuous_iff_continuousAt.2 fun p =>
      (g.solid_localDiffeomorph j p).contMDiffAt.continuousAt)

/-- The closed new solid tori of a small radius lie in a given neighbourhood of the cores. -/
theorem exists_solid_subset {O : Set M} (hO : IsOpen O) (hσ : tubeCores σ ⊆ O) :
    ∃ R > 0, ∀ j, σ j '' (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) R) ⊆ O := by
  have h : ∀ j, ∃ R > 0, σ j '' (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) R) ⊆ O := fun j => by
    have hc : Continuous (σ j) := continuous_iff_continuousAt.2 fun p =>
      (g.solid_localDiffeomorph j p).contMDiffAt.continuousAt
    obtain ⟨R, hR, hsub⟩ := (isCompact_Icc.prod isCompact_singleton).exists_cthickening_subset_open
      (hO.preimage hc) (s := Icc (0 : ℝ) 1 ×ˢ {(0 : ℂ)}) fun p hp =>
        hσ (mem_iUnion.2 ⟨j, p.1, by rw [show p = (p.1, 0) from Prod.ext rfl hp.2]⟩)
    refine ⟨R, hR, image_subset_iff.2 fun p hp => hsub ?_⟩
    refine mem_cthickening_of_dist_le p (p.1, 0) R _ ⟨hp.1, rfl⟩ ?_
    simpa [Prod.dist_eq, hR.le] using mem_closedBall.1 hp.2
  choose R hR hsub using h
  refine ⟨(insert 1 (Finset.univ.image R)).min' (by simp), ?_, fun j =>
    (image_mono (prod_mono subset_rfl (closedBall_subset_closedBall
      (Finset.min'_le _ _ (by simp))))).trans (hsub j)⟩
  simp [Finset.lt_min'_iff, hR]

end Canon.Link.IsSurgeryGluing

end
