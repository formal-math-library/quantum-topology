/-
Planes of the boundary are moved onto planes of the same components.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.TopManifold.FinProd
import Canon.Manifold3.Hierarchy.Proofs.First.CutPieces
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.DiscExistence
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.Reassembly.BuiltPlanes
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.Reassembly.EndMove

/-!
# Placing discs, and the boundary of a core

Finitely many disjoint planes of the boundary are moved, by a homeomorphism that keeps the
components of the boundary, onto given ones in their components, up to the reflection of the
disc.  The core of a disc system is an orientable manifold, and an injective boundary is injective
on fundamental groups.

## Main results

* `LowDimensionalTopology.exists_homeomorph_planes`.
* `LowDimensionalTopology.DiscSystem.isOrientableManifold_core`.
* `LowDimensionalTopology.HasInjectiveBoundary.isPi1Injective`.
-/

open Set Metric Topology Function AlgebraicTopology
open Canon (manifoldBoundary manifoldInterior IsTopologicalManifoldWithBoundary)
open scoped ComplexConjugate

noncomputable section

namespace LowDimensionalTopology

open CylinderPush (Disc)

/-- **Planes are moved onto planes of the same components, up to the reflection.** -/
theorem exists_homeomorph_planes {K : Type} [TopologicalSpace K] [CompactSpace K]
    (hK : IsTopologicalManifoldWithBoundary 3 K)
    {O : singularChain (manifoldInterior 3 K) 3 → manifoldInterior 3 K → Prop}
    (hO : IsOrientation O) {κ : Type} [Fintype κ] {p q : κ → ℂ → manifoldBoundary 3 K}
    (hp : ∀ k, IsOpenEmbedding (p k)) (hq : ∀ k, IsOpenEmbedding (q k))
    (hpdisj : ∀ k l, (range (p k) ∩ range (p l)).Nonempty → k = l)
    (hqdisj : ∀ k l, (range (q k) ∩ range (q l)).Nonempty → k = l)
    (hsame : ∀ k, q k 0 ∈ connectedComponent (p k 0)) :
    ∃ h : K ≃ₜ K, ∀ k, ∃ r : ℂ → ℂ, (r = id ∨ r = conj) ∧
      ∀ z, ‖z‖ ≤ 1 → h (p k z) = q k (r z) := by
  classical
  have := hK.t2Space
  have hb : IsTopologicalManifoldWithBoundary 2 (manifoldBoundary 3 K) := by
    have hm := TopManifold.IsTopologicalManifold.ofOther hK
    exact hm.boundary_eq_other ▸ hm.isTopologicalManifold_boundary.toOther
  have := hb.locallyPathConnectedSpace
  have hin : ∀ (g : ℂ → manifoldBoundary 3 K), Continuous g → ∀ w,
      g w ∈ connectedComponent (g 0) := fun g hg w =>
    (isPreconnected_range hg).subset_connectedComponent (mem_range_self _) (mem_range_self w)
  have hall : ∀ T : Finset κ, ∃ h : K ≃ₜ K,
      (∀ x : manifoldBoundary 3 K, boundaryMap h x ∈ connectedComponent x) ∧
      ∀ k ∈ T, ∃ r : ℂ → ℂ, (r = id ∨ r = conj) ∧ ∀ z, ‖z‖ ≤ 1 → h (p k z) = q k (r z) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      exact ⟨Homeomorph.refl K, fun x => by
        rw [show boundaryMap (Homeomorph.refl K) x = x from Subtype.ext rfl]
        exact mem_connectedComponent, by simp⟩
    | insert k T hk ih =>
      obtain ⟨h, hcomp, hT⟩ := ih
      set U : Set (manifoldBoundary 3 K) :=
        connectedComponent (p k 0) \ ⋃ l ∈ T, q l '' closedBall 0 1 with hU
      have hUo : IsOpen U := isOpen_connectedComponent.sdiff (isClosed_biUnion_finset fun l _ =>
        ((isCompact_closedBall 0 1).image (hq l).continuous).isClosed)
      have hUc : IsPreconnected U := isPreconnected_diff_discs isPreconnected_connectedComponent T
        hq hqdisj fun l _ => by
          by_cases hl : q l 0 ∈ connectedComponent (p k 0)
          · exact Or.inl (range_subset_iff.2 fun w =>
              connectedComponent_eq hl ▸ hin _ (hq l).continuous w)
          · refine Or.inr (disjoint_left.2 ?_)
            rintro _ ⟨w, rfl⟩ hw
            refine hl ?_
            rw [connectedComponent_eq hw, ← connectedComponent_eq (hin _ (hq l).continuous w)]
            exact mem_connectedComponent
      have hf : range (boundaryMap h ∘ p k) ⊆ U := by
        rintro _ ⟨w, rfl⟩
        refine ⟨connectedComponent_eq (hin _ (hp k).continuous w) ▸ hcomp _, fun hmem => ?_⟩
        simp only [mem_iUnion] at hmem
        obtain ⟨l, hl, z, hz, hze⟩ := hmem
        obtain ⟨r, hr, hre⟩ := hT l hl
        have hrz : ‖r z‖ ≤ 1 := by
          rcases hr with rfl | rfl <;> simpa using mem_closedBall_zero_iff.1 hz
        have hrr : r (r z) = z := by rcases hr with rfl | rfl <;> simp
        have h1 : h (p k w) = h (p l (r z)) := by
          rw [hre (r z) hrz, hrr]
          exact (congrArg Subtype.val hze).symm
        exact hk (hpdisj k l ⟨_, mem_range_self w, r z,
          (Subtype.ext (h.injective h1)).symm⟩ ▸ hl)
      have hg : range (q k) ⊆ U := by
        rintro _ ⟨w, rfl⟩
        refine ⟨connectedComponent_eq (hsame k) ▸ hin _ (hq k).continuous w, fun hmem => ?_⟩
        simp only [mem_iUnion] at hmem
        obtain ⟨l, hl, hxl⟩ := hmem
        exact hk (hqdisj k l ⟨_, mem_range_self w, image_subset_range _ _ hxl⟩ ▸ hl)
      obtain ⟨ψ, r, hr, hψ, hfix, hkeep, -⟩ := exists_homeomorph_disc_move hK hO hUo hUc
        ((boundaryMap h).isOpenEmbedding.comp (hp k)) (hq k) hf hg
      refine ⟨h.trans ψ, fun x => ?_, fun l hl => ?_⟩
      · have hy := hcomp x
        by_cases hxU : boundaryMap h x ∈ U
        · obtain ⟨y, hyU, hye⟩ := hkeep _ hxU
          have hsub : boundaryMap (h.trans ψ) x = y := Subtype.ext hye
          rw [hsub, connectedComponent_eq hy, ← connectedComponent_eq hxU.1]
          exact hyU.1
        · have hsub : boundaryMap (h.trans ψ) x = boundaryMap h x := Subtype.ext (hfix _ hxU)
          rwa [hsub]
      · rcases Finset.mem_insert.1 hl with rfl | hl
        · exact ⟨r, hr, hψ⟩
        · obtain ⟨r', hr', hre⟩ := hT l hl
          refine ⟨r', hr', fun z hz => ?_⟩
          have hrz : ‖r' z‖ ≤ 1 := by rcases hr' with rfl | rfl <;> simpa using hz
          show ψ (h (p l z)) = _
          rw [hre z hz]
          exact hfix _ fun hmem => hmem.2 (mem_biUnion (Finset.mem_coe.2 hl)
            ⟨r' z, mem_closedBall_zero_iff.2 hrz, rfl⟩)
  obtain ⟨h, -, hT⟩ := hall Finset.univ
  exact ⟨h, fun k => hT k (Finset.mem_univ k)⟩

/-- **The core of a disc system is an orientable manifold.** -/
theorem DiscSystem.isOrientableManifold_core {X : Type} [TopologicalSpace X] [CompactSpace X]
    (hX : Canon.IsOrientableManifold 3 X) (D : DiscSystem X) :
    Canon.IsOrientableManifold 3 D.core := by
  have := hX.1.t2Space
  have hS : TopManifold.IsTopologicalManifold 2 D.toTwoSidedCut.surface := by
    refine TopManifold.IsTopologicalManifold.ofOther
      ((TopManifold.IsTopologicalManifold.toOther ?_).of_homeomorph
        D.isEmbedding_discs.toHomeomorph)
    exact TopManifold.isTopologicalManifold_fin_prod
      TopManifold.isTopologicalManifold_complexClosedBall D.num
  have hset : ∀ I : Set ℝ, {p : D.toTwoSidedCut.surface × ℝ | p.2 ∈ I} = univ ×ˢ I :=
    fun I => by ext; simp
  have hcut : Manifold3.IsCutAlong D.toTwoSidedCut.surface D.core := by
    have h := NormalSurfaces.isCutAlong_of_collar D.toTwoSidedCut.isOpenEmbedding
      D.toTwoSidedCut.collar_zero (by
        rw [hset, D.toTwoSidedCut_collar_image]
        exact (D.isCompact_band_image isCompact_Icc).isClosed)
    rwa [hset, D.toTwoSidedCut_collar_image,
      show D.band '' {p | p.2.2 ∈ Ioo (-1 : ℝ) 1} = D.band '' {p | |p.2.2| < 1} by
        simp [abs_lt]] at h
  exact NormalSurfaces.Haken.Hierarchy.isOrientableManifold_of_isCutAlong hX hS hcut

/-- **An injective boundary is injective on fundamental groups.** -/
theorem HasInjectiveBoundary.isPi1Injective {X : Type} [TopologicalSpace X]
    (h : HasInjectiveBoundary X) : Canon.IsPi1Injective (manifoldBoundary 3 X) := fun x => by
  rw [injective_iff_map_eq_one]
  intro g hg
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
  obtain ⟨ℓ, hℓ⟩ := FundamentalGroup.exists_circleMap p
  have hx : x = ℓ 1 := by simpa using (hℓ 0).symm
  subst hx
  have hrep : FundamentalGroup.RepresentsLoop g ℓ := by
    have hg' : g = FundamentalGroup.circleClass ℓ := by
      have hpe : p = FundamentalGroup.circleLoop ℓ := Path.ext (funext fun t => (hℓ t).symm)
      subst hpe
      exact hp.symm
    rw [hg']
    exact FundamentalGroup.representsLoop_circleClass ℓ
  exact hrep.eq_one_iff_nullhomotopic.2
    (h ℓ ((hrep.map ⟨Subtype.val, continuous_subtype_val⟩).eq_one_iff_nullhomotopic.1 hg))

end LowDimensionalTopology
