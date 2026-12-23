/-
A smooth manifold has Seifert blocks exactly when it has a presentation as a Seifert manifold.
-/
import Canon.Bridge.Proofs.Heegaard.SmallModel
import Canon.Lemmas.Checks.Proofs.HomologySphereClass
import Canon.Lemmas.FurtherTheory.LocalSign
import Canon.Lemmas.FurtherTheory.SolidTorusSign
import Canon.Lemmas.Links3.Proofs.Seifert.BlocksPresentation
import Canon.Lemmas.Links3.Seifert.LinearGluing
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.HomeomorphInterior
import Canon.Lemmas.Manifold3.DehnFillingUnique
import Canon.Lemmas.Manifold3.SeifertBlocks.KeyChain

/-!
# Seifert blocks and presentations

The official presentations of Seifert manifolds are continuous and the Seifert blocks of the proofs
are smooth, yet a smooth manifold has the ones exactly when it has the others, with the same
integers.  There is a manifold with the given blocks; a manifold with the given presentation is
homeomorphic to it, preserving orientation, and so it is diffeomorphic to it.

## Main results

* `Published3.Links.SeifertBlocks.nonempty_iff`: blocks and presentations.
-/

open Set Metric Topology Manifold3
open Manifold3.SeifertBlocks (domain ring)
open scoped Manifold ContDiff

namespace Published3.Links.SeifertBlocks

/-- A manifold with Seifert blocks is connected. -/
private theorem connectedSpace {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
    (B : Manifold3.SeifertBlocks o α β a b) : ConnectedSpace M := by
  have hD : IsPreconnected domain := Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ))
    (by simp) isOpen_ball (convex_ball _ _).isPreconnected
    (fun x _ => BoundarylessManifold.isInteriorPoint) ((finite_singleton _).insert _)
  have hP : IsPreconnected (B.pants '' univ ×ˢ domain) :=
    (isPreconnected_univ.prod hD).image _ B.contMDiffOn_pants.continuousOn
  have hx : B.pants (0, ring 0 0 0) ∈ B.pants '' univ ×ˢ domain :=
    mem_image_of_mem _ ⟨mem_univ _, Manifold3.SeifertBlocks.ring_mem_domain _ _ _⟩
  have : PreconnectedSpace M := by
    refine ⟨isPreconnected_of_forall (B.pants (0, ring 0 0 0)) fun y _ => ?_⟩
    rcases B.cover y with ⟨φ, z, hz, rfl⟩ | ⟨i, t, rfl⟩
    · exact ⟨_, subset_univ _, hx, mem_image_of_mem _ ⟨mem_univ _, hz⟩, hP⟩
    · refine ⟨_, subset_univ _, Or.inl hx, Or.inr (mem_range_self (t, (0 : ℂ))),
        hP.union (B.torus i (0, Complex.exp ((0 : ℝ) + (0 : ℝ) * Complex.I))) ?_
          (mem_range_self _) (isPreconnected_range (B.contMDiff_torus i).continuous)⟩
      rw [B.torus_exp]
      exact mem_image_of_mem _ ⟨mem_univ _, Manifold3.SeifertBlocks.ring_mem_domain _ _ _⟩
  exact { toNonempty := ⟨B.pants (0, ring 0 0 0)⟩ }

/-- A homeomorphism that carries the circle bundle of one presentation to that of another one
preserves orientation. -/
private theorem homeomorphPreserves {M N : Type*} [TopologicalSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) 1 N]
    {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) N} {α β α' β' : Fin 3 → ℤ}
    (P : SeifertPresentation (n := 1) o α β) (P' : SeifertPresentation (n := 1) o' α' β')
    (e : M ≃ₜ N) (he : ∀ x, e (P.bundle x) = P'.bundle x) : o.HomeomorphPreserves o' e := by
  have h := Canon.isTopologicallyOrientationPreserving_homeomorph_or_neg (n := 3) (by norm_num)
    o.toOther o'.toOther e
  refine (o.homeomorphPreserves_toOther_iff o' e).1 (h.resolve_right fun h => ?_)
  obtain ⟨f, hf, hs⟩ := P.isPositive
  obtain ⟨f', hf', hs'⟩ := P'.isPositive
  have hW : IsOpen {y : EuclideanSpace ℝ (Fin 3) | (⟨y 0, y 1⟩ : ℂ) ∈ interior (holedAnnulus 1)} :=
    isOpen_interior.preimage continuous_complex_mk
  have hy : (!₂[3 / 2, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈
      {y : EuclideanSpace ℝ (Fin 3) | (⟨y 0, y 1⟩ : ℂ) ∈ interior (holedAnnulus 1)} := by
    have h2 : ‖((3 / 2 : ℝ) : ℂ)‖ = 3 / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    show (⟨3 / 2, 0⟩ : ℂ) ∈ interior (holedAnnulus 1)
    rw [show (⟨3 / 2, 0⟩ : ℂ) = ((3 / 2 : ℝ) : ℂ) from rfl, mem_interior_holedAnnulus_iff, h2]
    refine ⟨by norm_num, fun j => ?_⟩
    have h3 := norm_sub_norm_le ((3 / 2 : ℝ) : ℂ) (holeCentre 1 j)
    rw [h2] at h3
    linarith [(norm_holeCentre_bounds 1 j).2, HoledAnnulus.radius_le j]
  have hfc : ContinuousOn f
      {y : EuclideanSpace ℝ (Fin 3) | (⟨y 0, y 1⟩ : ℂ) ∈ interior (holedAnnulus 1)} := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (P.isDehnFillingGluing.1.continuous.comp (f := fun y : {y : EuclideanSpace ℝ (Fin 3) |
      (⟨y 0, y 1⟩ : ℂ) ∈ interior (holedAnnulus 1)} => ((⟨⟨y.1 0, y.1 1⟩, interior_subset y.2⟩,
        Circle.exp (y.1 2)) : holedAnnulus 1 × Circle)) ?_).congr
      fun y => (hf y (interior_subset y.2)).symm
    exact ((continuous_complex_mk.comp continuous_subtype_val).subtype_mk _).prodMk
      (Circle.exp.continuous.comp (by fun_prop))
  have h1 : (-o').HasLocalSign f' !₂[3 / 2, 0, 0] 1 := by
    refine ((hs _ hy).comp_homeomorphPreserves (hfc.continuousAt (hW.mem_nhds hy))
      BoundarylessManifold.isInteriorPoint
      ((o.homeomorphPreserves_toOther_iff (-o') e).1 h)).congr ?_
    filter_upwards [hW.mem_nhds hy] with y hy
    rw [Function.comp_apply, hf y (interior_subset hy), he, hf' y (interior_subset hy)]
  have h2 := FurtherTheory.hasLocalSign_unique
    (FurtherTheory.SolidTorus.hasLocalSign_neg_iff.1 h1) (hs' _ hy)
  norm_num at h2

/-- **Blocks and presentations.**  A smooth Hausdorff 3-manifold has Seifert blocks exactly when it
has a presentation with the same integers. -/
theorem nonempty_iff {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ} :
    Nonempty (Manifold3.SeifertBlocks o α β a b) ↔
      ∃ P : SeifertPresentation (n := 1) o α β, P.a = a ∧ P.b = b := by
  refine ⟨fun ⟨B⟩ => ⟨toPresentation B, rfl, rfl⟩, ?_⟩
  rintro ⟨P, rfl, rfl⟩
  obtain ⟨M₀, _, _, _, _, _, o₀, ⟨B⟩⟩ := KeyChain.exists_seifertBlocks α β P.a P.b P.det_eq_one
  obtain ⟨e, he, -⟩ :=
    (toPresentation B).isDehnFillingGluing.exists_homeomorph P.isDehnFillingGluing
  have := connectedSpace B
  have := P.compactSpace
  -- a copy of the manifold in the lowest universe
  obtain ⟨N, ⟨ψ⟩⟩ := Bridge.exists_closedOrientedManifold_diffeomorph o
  obtain ⟨o', ho', -⟩ := o.existsUnique_preserves_of_isLocalDiffeomorph (n := ∞) (by simp)
    ψ.symm.isLocalDiffeomorph ψ.symm.surjective fun x y h =>
      ⟨id, ψ.symm.injective h, Filter.Eventually.of_forall fun _ => rfl, mdifferentiableAt_id,
        o.preservesAt_id x⟩
  obtain ⟨Φ, hΦ⟩ := (Checks.HomologySphereClass.diffeomorphic_iff
    (M := { carrier := M₀, orientation := o₀ })
    (N := { carrier := N.carrier, orientation := o' })).2
      ⟨e.trans ψ.symm.toHomeomorph, (homeomorphPreserves (toPresentation B) P e he)
        |>.trans_of_isInteriorPoint (Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt
          (fun x _ => ψ.symm.contMDiff.mdifferentiableAt (by simp)) fun x _ => ho' x)
          fun _ _ => BoundarylessManifold.isInteriorPoint⟩
  exact ⟨B.map (Φ.trans ψ) (hΦ.diffeomorph_trans ho'.diffeomorph_symm)⟩

end Published3.Links.SeifertBlocks
