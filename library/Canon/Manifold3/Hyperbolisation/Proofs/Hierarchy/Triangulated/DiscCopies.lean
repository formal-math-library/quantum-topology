/-
Polyhedral discs of a level are copies of meridian discs.
-/
import Canon.Bridge.Proofs.Manifold3.Hyperbolisation.DiscSmoothing
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.Copies

/-!
# Polyhedral discs are copies of meridian discs

A banded disc in the polyhedron of a level datum of a compact side, the rim bounding no disc in
the boundary, is a copy of the disc of a meridian chart with essential rim. So a least copy of a
disc that is least among those of meridian charts with essential rims is no heavier than any such
banded disc.

## Main results

* `Manifold3.Hyperbolisation.exists_meridianChart_isCopy`
* `Manifold3.Hyperbolisation.cutWeight_le_of_polyhedralDisc`
-/

noncomputable section

open Set Function Topology Metric
open scoped Manifold ContDiff

namespace Manifold3.Hyperbolisation

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {Inv : LevelProperty}

/-- A banded disc in the polyhedron of a datum with rim bounding no disc in the boundary is a copy
of the disc of a meridian chart with essential rim. -/
theorem exists_meridianChart_isCopy (oN : Canon.ManifoldOrientation (𝓡 3) N) {k : N → ℝ}
    (hk : Canon.Chartwise.IsCompactSide k)
    (hbd : TopManifold.boundary 3 {x // 0 ≤ k x} = {x : {x // 0 ≤ k x} | k x = 0})
    (d : LevelDatum Inv {x // 0 ≤ k x}) {S H : Set d.E} (hb : IsPolyhedralBand d.carrier S H)
    (ht : IsTransverseBand S H d.graph)
    (hQ : IsTransverseBand S H (d.cusp ∩ outerBoundary d.carrier d.cusp))
    (hL : IsTransverseBand S H d.sides)
    (hdisc : Nonempty (S ≃ₜ closedBall (0 : ℂ) 1))
    (hrim : ¬ Canon.BoundsDiscIn (setBoundary d.carrier) (S ∩ setBoundary d.carrier)) :
    ∃ e : OpenPartialHomeomorph (ℂ × ℝ) N, Canon.Chartwise.IsMeridianChart k e ∧
      ¬ Canon.BoundsDiscIn {x | k x = 0} ((fun z : ℂ => e (z, (0 : ℝ))) '' sphere 0 1) ∧
      IsCopy d (Subtype.val ⁻¹' ((fun z : ℂ => e (z, (0 : ℝ))) '' closedBall 0 1)) S H := by
  have : LocallyPathConnectedSpace {x // 0 ≤ k x} := hk.locallyPathConnectedSpace
  set U := connectedComponent d.point
  have hU : IsOpen U := isClopen_connectedComponent.2
  obtain ⟨c, hc, hc0, -⟩ := hb.exists_collar
  obtain ⟨θ⟩ := hdisc
  -- the parametrised disc
  have hSA : S ⊆ d.carrier := hb.surface_subset.trans hb.subset
  let θ' : closedBall (0 : ℂ) 1 ≃ₜ (Subtype.val ⁻¹' S : Set d.carrier) :=
    θ.symm.trans
      { toFun := fun x => ⟨⟨x, hSA x.2⟩, x.2⟩
        invFun := fun y => ⟨y.1.1, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
        continuous_invFun :=
          (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let ρ : closedBall (0 : ℂ) 1 × ℝ ≃ₜ (Subtype.val ⁻¹' S : Set d.carrier) × ℝ :=
    θ'.prodCongr (Homeomorph.refl ℝ)
  let q : closedBall (0 : ℂ) 1 × ℝ → {x // 0 ≤ k x} := fun p => d.model.symm (c (ρ p))
  have hq : IsOpenEmbedding q := hU.isOpenEmbedding_subtypeVal.comp
    (d.model.symm.isOpenEmbedding.comp (hc.comp ρ.isOpenEmbedding))
  have hbdU : ∀ u : U, d.model u ∈ TopManifold.boundary 3 d.carrier ↔
      k ((u : {x // 0 ≤ k x}) : N) = 0 := fun u => by
    rw [TopManifold.mem_boundary_iff_of_isOpenEmbedding d.model.isOpenEmbedding,
      ← TopManifold.mem_boundary_iff_of_isOpenEmbedding hU.isOpenEmbedding_subtypeVal, hbd]
    rfl
  have hqrim : ∀ p, k (q p : N) = 0 ↔ ‖(p.1 : ℂ)‖ = 1 := fun p => by
    have h1 : q p ∈ TopManifold.boundary 3 {x // 0 ≤ k x} ↔ ‖(p.1 : ℂ)‖ = 1 := by
      rw [TopManifold.mem_boundary_iff_of_isOpenEmbedding hq]
      have h := TopManifold.mem_boundary_prod_iff (k := 2) (m := 1) (y := p.1) (x := p.2)
        (Manifold3.exists_complexClosedBall_chart p.1) (Real.exists_chart_euclideanSpace p.2)
      change p ∈ TopManifold.boundary 3 (closedBall (0 : ℂ) 1 × ℝ) ↔ _ at h
      rw [h, TopManifold.boundary_complexClosedBall]
      rfl
    rwa [hbd] at h1
  obtain ⟨Φ, e, he, hΦc, hΦe⟩ := exists_meridianChart_of_band oN hk hq hqrim
  -- the component is kept
  let z₁ : closedBall (0 : ℂ) 1 := ⟨1, by simp⟩
  have hΦU : Φ '' U = U := by
    have h0 : q (z₁, 0) ∈ U := (d.model.symm (c (ρ (z₁, 0)))).2
    have h1 : Φ (q (z₁, 0)) ∈ connectedComponent (q (z₁, 0)) :=
      hΦc _ ((hqrim (z₁, 0)).2 norm_one)
    show Φ '' connectedComponent d.point = connectedComponent d.point
    rw [connectedComponent_eq h0]
    refine Eq.trans ?_ (connectedComponent_eq h1).symm
    refine (Φ.continuous.image_connectedComponent_subset _).antisymm fun y hy =>
      ⟨Φ.symm y, ?_, Φ.apply_symm_apply y⟩
    rw [← Φ.symm_apply_apply (q (z₁, 0))]
    exact Φ.symm.continuous.image_connectedComponent_subset _ (mem_image_of_mem _ hy)
  let Φ' : U ≃ₜ U := (Φ.image U).trans (Homeomorph.setCongr hΦU)
  let g : U ≃ₜ d.carrier := Φ'.symm.trans d.model
  have hg : ∀ z : closedBall (0 : ℂ) 1, ∃ u : U,
      ((u : {x // 0 ≤ k x}) : N) = e ((z : ℂ), (0 : ℝ)) ∧ (g u : d.E) = (θ.symm z : d.E) := fun z => by
    refine ⟨Φ' ⟨q (z, 0), (d.model.symm (c (ρ (z, 0)))).2⟩, hΦe z, ?_⟩
    show (d.model (Φ'.symm (Φ' _)) : d.E) = _
    rw [Φ'.symm_apply_apply]
    show (d.model (d.model.symm (c (θ' z, 0))) : d.E) = _
    rw [d.model.apply_symm_apply, hc0]
    rfl
  refine ⟨e, he, fun hbound => hrim ?_, hb, ht, hQ, hL, g, ?_⟩
  · -- a disc in the edge bounded by the rim lies in the component
    obtain ⟨f, hf, hfk, hfS⟩ := hbound
    have hfs : ∀ p, 0 ≤ k (f p) := fun p => (hfk (mem_range_self p) : k (f p) = 0).ge
    have hf' : Continuous fun p => (⟨f p, hfs p⟩ : {x // 0 ≤ k x}) :=
      hf.continuous.subtype_mk _
    have hfU : ∀ p, (⟨f p, hfs p⟩ : {x // 0 ≤ k x}) ∈ U := fun p => by
      obtain ⟨u, hu, -⟩ := hg z₁
      obtain ⟨p₁, -, hp₁⟩ := hfS.superset
        (show e ((z₁ : ℂ), (0 : ℝ)) ∈ _ from ⟨(z₁ : ℂ), by simp [z₁], rfl⟩)
      have hpu : (⟨f p₁, hfs p₁⟩ : {x // 0 ≤ k x}) = u := Subtype.ext (hp₁.trans hu.symm)
      have : PreconnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
        Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
      rw [show U = connectedComponent (u : {x // 0 ≤ k x}) from connectedComponent_eq u.2]
      exact (isPreconnected_range hf').subset_connectedComponent ⟨p₁, hpu⟩ ⟨p, rfl⟩
    let F : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → d.E := fun p => g ⟨⟨f p, hfs p⟩, hfU p⟩
    have hbdg : ∀ u : U, g u ∈ TopManifold.boundary 3 d.carrier ↔
        k ((u : {x // 0 ≤ k x}) : N) = 0 := fun u => by
      rw [TopManifold.mem_boundary_iff_of_isOpenEmbedding g.isOpenEmbedding,
        ← TopManifold.mem_boundary_iff_of_isOpenEmbedding hU.isOpenEmbedding_subtypeVal, hbd]
      rfl
    refine ⟨F, IsEmbedding.subtypeVal.comp (g.isEmbedding.comp
      ((hf.codRestrict {x | 0 ≤ k x} hfs).codRestrict U hfU)), ?_, ?_⟩
    · rintro _ ⟨p, rfl⟩
      exact mem_image_of_mem _ ((hbdg _).2 (hfk (mem_range_self p)))
    · ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨z, hz, hzp⟩ := hfS.subset (mem_image_of_mem f hp)
        obtain ⟨u, hu, hgu⟩ := hg ⟨z, sphere_subset_closedBall hz⟩
        have hup : (⟨⟨f p, hfs p⟩, hfU p⟩ : U) = u :=
          Subtype.ext (Subtype.ext (hzp.symm.trans hu.symm))
        refine ⟨?_, mem_image_of_mem _ ((hbdg _).2 (hfk (mem_range_self p)))⟩
        show (g _ : d.E) ∈ S
        rw [hup, hgu]
        exact (θ.symm _).2
      · rintro ⟨hyS, w, hw, hwy⟩
        obtain ⟨u, hu, hgu⟩ := hg (θ ⟨y, hyS⟩)
        rw [θ.symm_apply_apply] at hgu
        have hgw : g u = w := Subtype.ext (hgu.trans hwy.symm)
        have hk0 : k (e ((θ ⟨y, hyS⟩ : ℂ), (0 : ℝ))) = 0 := hu ▸ (hbdg u).1 (hgw ▸ hw)
        have hsrc : ((θ ⟨y, hyS⟩ : ℂ), (0 : ℝ)) ∈ e.source :=
          he.disc_subset ⟨(θ ⟨y, hyS⟩).2, rfl⟩
        obtain ⟨p, hp, hpe⟩ := hfS.superset (mem_image_of_mem (fun z : ℂ => e (z, (0 : ℝ)))
          (mem_sphere_zero_iff_norm.2 ((he.eq_zero_iff _ hsrc).1 hk0)))
        refine ⟨p, hp, ?_⟩
        show (g _ : d.E) = y
        rw [show (⟨⟨f p, hfs p⟩, hfU p⟩ : U) = u from Subtype.ext (Subtype.ext (hpe.trans hu.symm))]
        exact hgu
  · ext w
    constructor
    · rintro ⟨u, ⟨z, hz, hzu⟩, rfl⟩
      obtain ⟨u', hu', hgu⟩ := hg ⟨z, hz⟩
      obtain rfl : u' = u := Subtype.ext (Subtype.ext (hu'.trans hzu))
      show (g u' : d.E) ∈ S
      rw [hgu]
      exact (θ.symm _).2
    · intro hw
      obtain ⟨u, hu, hgu⟩ := hg (θ ⟨w, hw⟩)
      rw [θ.symm_apply_apply] at hgu
      exact ⟨u, ⟨_, (θ ⟨w, hw⟩).2, hu.symm⟩, Subtype.ext hgu⟩

/-- A least copy of a disc that is least among the meridian discs with essential rims is no heavier
than a banded disc whose rim bounds no disc in the boundary. -/
theorem cutWeight_le_of_polyhedralDisc (oN : Canon.ManifoldOrientation (𝓡 3) N) {k : N → ℝ}
    (hk : Canon.Chartwise.IsCompactSide k)
    (hbd : TopManifold.boundary 3 {x // 0 ≤ k x} = {x : {x // 0 ≤ k x} | k x = 0})
    {d : LevelDatum Inv {x // 0 ≤ k x}} {S₀ : Set {x // 0 ≤ k x}} {S : Set d.E}
    (hmin : copyComplexity d S₀ = (cutWeight d.carrier d.cusp d.sides S : WithTop (ℕ ×ₗ ℕ)))
    (hleast : ∀ e : OpenPartialHomeomorph (ℂ × ℝ) N, Canon.Chartwise.IsMeridianChart k e →
      ¬ Canon.BoundsDiscIn {x | k x = 0} ((fun z : ℂ => e (z, (0 : ℝ))) '' sphere 0 1) →
      copyComplexity d S₀ ≤
        copyComplexity d (Subtype.val ⁻¹' ((fun z : ℂ => e (z, (0 : ℝ))) '' closedBall 0 1)))
    {S' H' : Set d.E} (hb : IsPolyhedralBand d.carrier S' H')
    (ht : IsTransverseBand S' H' d.graph)
    (hQ : IsTransverseBand S' H' (d.cusp ∩ outerBoundary d.carrier d.cusp))
    (hL : IsTransverseBand S' H' d.sides)
    (hdisc : Nonempty (S' ≃ₜ closedBall (0 : ℂ) 1))
    (hrim : ¬ Canon.BoundsDiscIn (setBoundary d.carrier) (S' ∩ setBoundary d.carrier)) :
    cutWeight d.carrier d.cusp d.sides S ≤ cutWeight d.carrier d.cusp d.sides S' :=
  let ⟨e, he, hne, hcopy⟩ := exists_meridianChart_isCopy oN hk hbd d hb ht hQ hL hdisc hrim
  cutWeight_le_of_minimal_disc hmin (hleast e he hne) hcopy

end Manifold3.Hyperbolisation

end
