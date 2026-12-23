import Canon.Other.Proofs.Lemmas.Manifold.Compressing.SurfaceAtlas
import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.SmoothOrientation
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.SmoothBalls
import Canon.Other.Proofs.Lemmas.Manifold.IncompressibleTransport
import Canon.Other.Proofs.Lemmas.Manifold.Irreducible.Transport
import Canon.Other.Proofs.Lemmas.Manifold.Open.EuclideanSubset
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold
import Canon.Other.Proofs.Lemmas.Manifold.Surface.ComponentInheritance
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarRegion
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Transport
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.RimNullhomotopic
import Canon.Other.Proofs.Lemmas.Topology.CoveringSecondCountable
import Canon.Other.Proofs.Manifold.ThreeManifold.Haken

/-!
# Smooth models of Haken manifolds

A closed orientable irreducible 3-manifold is homeomorphic to a smooth one in which smooth spheres
bound smooth balls. If the manifold is Haken, the smooth structure may be started from a bicollar
of a component of its incompressible surface, and that component becomes a smooth π₁-injective
surface, no sphere, with a smooth collar.

## Main results

* `Canon.IsIrreducible.exists_smoothModel`
* `Canon.IsHaken.exists_smoothModel`
-/

noncomputable section

open Set Metric Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A manifold with boundary is homeomorphic to one in the lowest universe. -/
theorem IsTopologicalManifoldWithBoundary.exists_homeomorph_type {n : ℕ} [NeZero n] {M : Type*}
    [TopologicalSpace M] (hM : IsTopologicalManifoldWithBoundary n M) :
    ∃ (X : Type) (_ : TopologicalSpace X), Nonempty (M ≃ₜ X) := by
  have := hM.t2Space
  have := hM.secondCountable
  have := small_of_secondCountableTopology (X := M)
  let e := (equivShrink.{0} M).symm
  let t : TopologicalSpace (Shrink.{0} M) := .induced e inferInstance
  exact ⟨Shrink.{0} M, t, ⟨(e.toHomeomorphOfIsInducing ⟨rfl⟩).symm⟩⟩

/-- A closed orientable topological 3-manifold has a homeomorphism onto a closed oriented smooth
manifold which is smooth near a given compact set of an open embedded smooth manifold. -/
theorem exists_closedOrientedManifold_extending {M : Type} [TopologicalSpace M] [CompactSpace M]
    (hor : IsOrientableManifold 3 M) (hb : manifoldBoundary 3 M = ∅) {P : Type*}
    [TopologicalSpace P] [ChartedSpace E3 P] [IsManifold (𝓡 3) ∞ P] {j : P → M}
    (hj : IsOpenEmbedding j) {K : Set P} (hK : IsCompact K) :
    ∃ (N : ClosedOrientedManifold 3) (h : M ≃ₜ N.carrier) (V : Opens P) (g : V → N.carrier),
      K ⊆ V ∧ (∀ x, g x = h (j x)) ∧ IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ g := by
  have := hor.1.t2Space
  have hi : ∀ x : M, x ∈ manifoldInterior 3 M := fun x =>
    (manifoldBoundary_eq_empty_iff.1 hb).symm ▸ mem_univ x
  obtain ⟨W, cs, hW, hCW, V, g, hKV, hgj, hg⟩ :=
    Smoothing.exists_smoothNeighbourhood Smoothing.handleStraightens hj hK
      (isCompact_univ (X := M)) fun x _ => hi x
  obtain rfl : W = ⊤ := eq_top_iff.2 fun x _ => hCW (mem_univ x)
  let h : M ≃ₜ (⊤ : Opens M) := (Homeomorph.Set.univ M).symm
  obtain ⟨o⟩ := (hor.of_homeomorph h).isSmoothlyOrientable
  have := h.compactSpace
  exact ⟨{ carrier := (⊤ : Opens M), orientation := o }, h, V, g, hKV,
    fun x => Subtype.ext (hgj x), hg⟩

/-- A closed orientable irreducible 3-manifold is homeomorphic to a closed oriented smooth one in
which smooth spheres bound smooth balls. -/
theorem IsIrreducible.exists_smoothModel {M : Type*} [TopologicalSpace M] [CompactSpace M]
    [ConnectedSpace M] (hirr : IsIrreducible M) (hor : IsOrientableManifold 3 M)
    (hb : manifoldBoundary 3 M = ∅) :
    ∃ N : ClosedOrientedManifold 3, ConnectedSpace N.carrier ∧ Nonempty (M ≃ₜ N.carrier) ∧
      Chartwise.SpheresBoundBalls (univ : Set N.carrier) := by
  obtain ⟨X, _, ⟨e⟩⟩ := hirr.1.exists_homeomorph_type
  have := e.compactSpace
  let j : (⊥ : Opens E3) → X := fun x => absurd x.2 (notMem_empty _)
  have : IsEmpty (⊥ : Opens E3) := ⟨fun x => absurd x.2 (notMem_empty _)⟩
  obtain ⟨N, h, -⟩ := exists_closedOrientedManifold_extending (hor.of_homeomorph e)
    (by rw [← image_manifoldBoundary e, hb, image_empty]) (j := j)
    (.of_continuous_injective_isOpenMap (continuous_iff_continuousAt.2 isEmptyElim) isEmptyElim
      fun s _ => by rw [eq_empty_of_isEmpty s]; simp) isCompact_empty
  exact ⟨N, (e.trans h).surjective.connectedSpace (e.trans h).continuous, ⟨e.trans h⟩,
    Chartwise.spheresBoundBalls_univ_of_isIrreducible N.orientation
      (hirr.of_homeomorph (e.trans h))⟩

/-- The smoothing is started from the bicollar of a connected closed surface, which becomes a
smooth surface with a smooth collar. -/
theorem IsTwoSided.exists_smoothModel {M : Type} [TopologicalSpace M] [CompactSpace M]
    (hor : IsOrientableManifold 3 M) (hb : manifoldBoundary 3 M = ∅) {C : Set M}
    (hC : IsTwoSided C) (hCc : IsCompact C) (hCi : manifoldInterior 2 C = univ) :
    ∃ (N : ClosedOrientedManifold 3) (h : M ≃ₜ N.carrier) (S : ClosedOrientedManifold 2)
      (c : S.carrier × ℝ → N.carrier), IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ c ∧
      Injective c ∧ range (fun p => c (p, 0)) = h '' C := by
  obtain ⟨c, hc, hc0⟩ := hC
  have := hor.1.t2Space
  have := isCompact_iff_compactSpace.1 hCc
  let τ : M → ℝ := Function.extend c (fun q => (q.2 : ℝ)) 0
  have hτ : ∀ q, τ (c q) = q.2 := fun q => hc.injective.extend_apply _ _ q
  obtain ⟨P, _, _, hP, hPc, hτs, hτr⟩ :=
    exists_smooth_product (hasPlaneCharts_of_manifoldInterior_eq_univ hCi) hc hτ
      (isCompact_univ (X := C))
  let T : Set (Ioo (-1 : ℝ) 1) := Subtype.val ⁻¹' Icc (-(1 / 2)) (1 / 2)
  have hT : IsCompact T := IsInducing.subtypeVal.isCompact_preimage' isCompact_Icc (by
    rw [Subtype.range_coe]
    exact Icc_subset_Ioo (by norm_num) (by norm_num))
  let K : Set P := Subtype.val ⁻¹' (c '' (univ ×ˢ T))
  have hK : IsCompact K := IsInducing.subtypeVal.isCompact_preimage'
    ((isCompact_univ.prod hT).image hc.continuous) (by
      rw [Subtype.range_coe]
      exact (image_mono (prod_mono_right (subset_univ T))).trans hP)
  obtain ⟨N, h, V, g, hKV, hgj, hg⟩ := exists_closedOrientedManifold_extending hor hb
    P.isOpen.isOpenEmbedding_subtypeVal hK
  rcases isEmpty_or_nonempty V with hV | hV
  · have hC0 : C = ∅ := eq_empty_of_forall_notMem fun x hx => hV.false ⟨⟨x, hP ⟨(⟨x, hx⟩,
        ⟨0, by simp⟩), ⟨mem_univ _, mem_univ _⟩, hc0 ⟨x, hx⟩⟩⟩,
      hKV ⟨(⟨x, hx⟩, ⟨0, by simp⟩), ⟨mem_univ _, by norm_num [T]⟩, hc0 ⟨x, hx⟩⟩⟩
    obtain ⟨S, d, hd, hdi, hd0⟩ := Chartwise.exists_collar_setOf_eq_zero N.orientation
      (f := fun _ => (1 : ℝ)) isOpen_empty contMDiffOn_const
        (fun x hx => absurd hx (notMem_empty x))
      (by simp)
    exact ⟨N, h, S, d, hd, hdi, by simp [hd0, hC0]⟩
  have hgi : Injective g := fun a b hab => Subtype.ext (Subtype.ext
    (h.injective ((hgj a).symm.trans (hab.trans (hgj b)))))
  let Φ := hg.toPartialDiffeomorphOfInjective hgi
  have hgs : ∀ y ∈ range g, ((Φ.invFun y : P) : M) = h.symm y := fun y hy => by
    exact h.injective
      ((hgj _).symm.trans ((Φ.right_inv' hy).trans (h.apply_symm_apply y).symm))
  let f : N.carrier → ℝ := fun y => τ (h.symm y)
  let u : V → ℝ := fun z => τ ((z : P) : M)
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u := hτs.comp contMDiff_subtype_val
  have hfu : EqOn f (u ∘ Φ.invFun) (range g) := fun y hy => congrArg τ (hgs y hy).symm
  have hU : IsOpen (range g) := hg.isOpen_range
  have hf : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ f (range g) :=
    (hu.comp_contMDiffOn Φ.contMDiffOn_invFun).congr hfu
  have hfr : ∀ y ∈ range g, f y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y ≠ 0 := fun y hy _ =>
    mfderiv_comp_ne_zero (e := Φ.toOpenPartialHomeomorph.symm) Φ.contMDiffOn_invFun
      Φ.contMDiffOn_toFun hy (hfu.eventuallyEq_of_mem (hU.mem_nhds hy))
      (hu.mdifferentiableAt (by simp))
      (Chartwise.mfderiv_comp_val_ne_zero (hτs.mdifferentiableAt (by simp)) (hτr _))
  have hZ : {y | y ∈ range g ∧ f y = 0} = h '' C := by
    ext y
    constructor
    · rintro ⟨⟨z, rfl⟩, hz⟩
      obtain ⟨q, hq⟩ := hPc (z : P).2
      have hz' : (q.2 : ℝ) = 0 := by
        rw [← hτ, hq]
        simpa [f, hgj] using hz
      refine ⟨q.1, q.1.2, ?_⟩
      rw [hgj, ← hq, show q = (q.1, ⟨0, by simp⟩) from Prod.ext rfl (Subtype.ext hz'), hc0]
    · rintro ⟨x, hx, rfl⟩
      have hxP : x ∈ P := hP ⟨(⟨x, hx⟩, ⟨0, by simp⟩), ⟨mem_univ _, mem_univ _⟩, hc0 ⟨x, hx⟩⟩
      refine ⟨⟨⟨⟨x, hxP⟩, hKV ⟨(⟨x, hx⟩, ⟨0, by simp⟩),
        ⟨mem_univ _, by norm_num [T]⟩, hc0 ⟨x, hx⟩⟩⟩, hgj _⟩, ?_⟩
      simpa [f, hc0] using hτ (⟨x, hx⟩, ⟨0, by simp⟩)
  obtain ⟨S, d, hd, hdi, hd0⟩ := Chartwise.exists_collar_setOf_eq_zero N.orientation hU hf hfr
    (hZ ▸ hCc.image h.continuous)
  exact ⟨N, h, S, d, hd, hdi, hd0.trans hZ⟩

/-- A closed Haken manifold is homeomorphic to a closed oriented smooth manifold in which smooth
spheres bound smooth balls, with a smoothly collared connected π₁-injective surface that is no
sphere. -/
theorem IsHaken.exists_smoothModel {M : Type*} [TopologicalSpace M] (hM : IsHaken M)
    (hb : manifoldBoundary 3 M = ∅) :
    ∃ (N : ClosedOrientedManifold 3) (S : ClosedOrientedManifold 2)
      (c : S.carrier × ℝ → N.carrier), ConnectedSpace N.carrier ∧ Nonempty (M ≃ₜ N.carrier) ∧
      Chartwise.SpheresBoundBalls (univ : Set N.carrier) ∧ ConnectedSpace S.carrier ∧
      IsEmpty (S.carrier ≃ₜ sphere (0 : E3) 1) ∧
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ c ∧ Injective c ∧
      IsPi1Injective (range fun p => c (p, 0)) := by
  have := hM.compactSpace
  have := hM.connectedSpace
  obtain ⟨X, _, ⟨e⟩⟩ := hM.isIrreducible.1.exists_homeomorph_type
  have := e.compactSpace
  have hbX : manifoldBoundary 3 X = ∅ := by rw [← image_manifoldBoundary e, hb, image_empty]
  obtain ⟨-, S₀, ⟨x₀, hx₀⟩, hS₀c, hS₀t, hS₀i, -⟩ := hM.isSufficientlyLarge
  have hS := hS₀i.image e
  have hx : e x₀ ∈ e '' S₀ := mem_image_of_mem e hx₀
  set C := _root_.connectedComponentIn (e '' S₀) (e x₀)
  have hS2 := hS.properlyEmbedded.isSurface
  have := (hM.isIrreducible.1.of_homeomorph e).t2Space
  have hCcl : IsClosed C :=
    TwoSidedLift.isClosed_connectedComponentIn_of_isClosed hS.properlyEmbedded.isClosed _
  have hCi : manifoldInterior 2 C = univ := eq_univ_of_forall fun y => by
    have hy : inclusion (connectedComponentIn_subset _ _) y ∉ manifoldBoundary 2 (e '' S₀) :=
      fun h => by
        simpa [hbX] using
          (hS.properlyEmbedded.boundary_eq.subset (mem_image_of_mem Subtype.val h)).2
    rw [mem_manifoldBoundary_iff_of_isOpenEmbedding
      (hS2.isOpenEmbedding_inclusion_component hx)] at hy
    simpa [manifoldBoundary] using hy
  obtain ⟨N, h, S, c, hc, hci, hc0⟩ :=
    ((hS₀t.image e).connectedComponentIn hS2 hx).exists_smoothModel
    (hM.isOrientable.of_homeomorph e) hbX hCcl.isCompact hCi
  have hco : IsOpenEmbedding c :=
    .of_continuous_injective_isOpenMap hc.contMDiff.continuous hci hc.isOpenMap
  let φ : S.carrier ≃ₜ C := ((hco.isEmbedding.comp (isEmbedding_prodMkLeft 0)).toHomeomorph.trans
    (Homeomorph.setCongr hc0)).trans (h.image C).symm
  have := isConnected_iff_connectedSpace.1 (isConnected_connectedComponentIn_iff.2 hx)
  refine ⟨N, S, c, (e.trans h).surjective.connectedSpace (e.trans h).continuous, ⟨e.trans h⟩,
    Chartwise.spheresBoundBalls_univ_of_isIrreducible N.orientation
      (hM.isIrreducible.of_homeomorph (e.trans h)),
    φ.symm.surjective.connectedSpace φ.symm.continuous,
    ⟨fun ψ => (hS.not_sphere _ hx).false (φ.symm.trans ψ)⟩, hc, hci, ?_⟩
  rw [hc0]
  exact (hS.isPi1Injective.of_components_subset (connectedComponentIn_subset _ _)
    fun y hy => (connectedComponentIn_eq hy).ge).image h

end Canon
