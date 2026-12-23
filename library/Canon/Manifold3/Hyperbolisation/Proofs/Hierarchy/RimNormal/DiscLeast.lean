/-
A least copy of a least disc has fewest crossings.
-/
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.RimNormal.LevelStage
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.DiscCopies
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.NormalDisc

/-!
# Least discs have fewest crossings

The rim of a banded disc that bounds no disc in the boundary is one circle and leaves the cusp
part, so the weight of such a disc is decided by its crossings with the frontier, which contains
the sides.  So a least copy of a least disc with essential rim crosses the frontier no more often
than any such banded disc.

## Main results

* `Manifold3.Hyperbolisation.boundsDiscIn_boundary_iff`
* `Manifold3.Hyperbolisation.rimsOutside_disc`
* `Manifold3.Hyperbolisation.IsCopy.ncard_frontier_le`
-/

noncomputable section

open Set Function Metric Topology TopManifold
open NormalSurfaces.Haken.Hierarchy
open scoped Manifold ContDiff

namespace Manifold3.Hyperbolisation

variable {E : Type} [NormedAddCommGroup E] {A C S : Set E}

/-- Bounding a disc in the boundary, in the manifold and in the vector space. -/
theorem boundsDiscIn_boundary_iff :
    Canon.BoundsDiscIn (boundary 3 A) ((Subtype.val ⁻¹' S : Set A) ∩ boundary 3 A) ↔
      Canon.BoundsDiscIn (setBoundary A) (S ∩ setBoundary A) := by
  constructor
  · rintro ⟨f, hf, hfA, hfr⟩
    refine ⟨Subtype.val ∘ f, IsEmbedding.subtypeVal.comp hf, ?_, ?_⟩
    · rw [range_comp]
      exact image_mono hfA
    · rw [image_comp, hfr, image_preimage_inter]
      rfl
  · rintro ⟨f, hf, hfA, hfr⟩
    have hmem : ∀ p, f p ∈ A := fun p => setBoundary_subset A (hfA (mem_range_self p))
    have hval : ∀ p, (⟨f p, hmem p⟩ : A) ∈ boundary 3 A := fun p => by
      obtain ⟨y, hy, hyp⟩ := hfA (mem_range_self p)
      exact (Subtype.ext hyp : y = ⟨f p, hmem p⟩) ▸ hy
    refine ⟨fun p => ⟨f p, hmem p⟩, hf.codRestrict A hmem, range_subset_iff.2 hval,
      Subtype.val_injective.image_injective ?_⟩
    rw [image_preimage_inter, ← image_comp]
    exact hfr

/-- A disc witness whose rim leaves the cusp part has one rim outside it. -/
theorem rimsOutside_disc (hM : IsTopologicalManifold 3 A)
    (hw : IsTopologicalHaken.IsWitness (Subtype.val ⁻¹' S : Set A))
    (ψ : (Subtype.val ⁻¹' S : Set A) ≃ₜ closedBall (0 : ℂ) 1)
    (hnot : ¬ S ∩ setBoundary A ⊆ C) :
    rimsOutside (Subtype.val ⁻¹' C : Set A) (Subtype.val ⁻¹' S) = 1 := by
  set R : Set A := (Subtype.val ⁻¹' S : Set A) ∩ boundary 3 A
  have hrim : ∀ w : closedBall (0 : ℂ) 1, (ψ.symm w : A) ∈ boundary 3 A ↔ ‖(w : ℂ)‖ = 1 := by
    intro w
    rw [← hw.1.mem_boundary_subtype_iff (ψ.symm w), ← TopManifold.image_boundary ψ.symm,
      ψ.symm.injective.mem_set_image, boundary_complexClosedBall]
    rfl
  have hR : R = range fun u : Circle =>
      (ψ.symm ⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩ : A) := by
    refine Subset.antisymm ?_ (range_subset_iff.2 fun u =>
      ⟨(ψ.symm _).2, (hrim _).2 (Circle.norm_coe u)⟩)
    rintro y ⟨hyS, hyb⟩
    have hy : ‖(ψ ⟨y, hyS⟩ : ℂ)‖ = 1 := (hrim _).1 (by rwa [ψ.symm_apply_apply])
    exact ⟨⟨ψ ⟨y, hyS⟩, mem_sphere_zero_iff_norm.2 hy⟩,
      congrArg Subtype.val (ψ.symm_apply_apply ⟨y, hyS⟩)⟩
  have hconn : IsPreconnected R := hR ▸ isPreconnected_range (by fun_prop)
  have hrims : rims (Subtype.val ⁻¹' S : Set A) = {R} := by
    rw [rims, ← hM.boundary_eq_other]
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ?_)
    · rintro _ ⟨x, hx, rfl⟩
      exact hconn.connectedComponentIn hx
    · obtain ⟨x, hx⟩ : R.Nonempty := by rw [hR]; exact range_nonempty _
      exact ⟨x, hx, hconn.connectedComponentIn hx⟩
  rw [rimsOutside, hrims, show {R' ∈ ({R} : Set (Set A)) | ¬ R' ⊆ Subtype.val ⁻¹' C} = {R} from
    Subset.antisymm (fun _ h => h.1) (singleton_subset_iff.2 ⟨rfl, fun hC => hnot ?_⟩),
    ncard_singleton]
  rintro _ ⟨hS, y, hy, rfl⟩
  exact hC ⟨hS, hy⟩

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- **A least copy of a least disc has fewest crossings.** -/
theorem IsCopy.ncard_frontier_le (oN : Canon.ManifoldOrientation (𝓡 3) N) {k : N → ℝ}
    [ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ k x}] (hk : Canon.Chartwise.IsCompactSide k)
    (hbd : TopManifold.boundary 3 {x // 0 ≤ k x} = {x : {x // 0 ≤ k x} | k x = 0})
    {d : LevelDatum towerInvariant {x // 0 ≤ k x}} {S₀ : Set {x // 0 ≤ k x}} {S H : Set d.E}
    (h : IsCopy d S₀ S H) (hsub : S₀ ⊆ connectedComponent d.point)
    (hdisc : Nonempty (S₀ ≃ₜ closedBall (0 : ℂ) 1))
    (hess : ¬ Canon.BoundsDiscIn (TopManifold.boundary 3 {x // 0 ≤ k x})
      (S₀ ∩ TopManifold.boundary 3 {x // 0 ≤ k x}))
    (hmin : copyComplexity d S₀ = (cutWeight d.carrier d.cusp d.sides S : WithTop (ℕ ×ₗ ℕ)))
    (hleast : ∀ e : OpenPartialHomeomorph (ℂ × ℝ) N, Canon.Chartwise.IsMeridianChart k e →
      ¬ Canon.BoundsDiscIn {x | k x = 0} ((fun z : ℂ => e (z, (0 : ℝ))) '' sphere 0 1) →
      copyComplexity d S₀ ≤
        copyComplexity d (Subtype.val ⁻¹' ((fun z : ℂ => e (z, (0 : ℝ))) '' closedBall 0 1)))
    {S' H' : Set d.E} (hb : IsPolyhedralBand d.carrier S' H')
    (ht : IsTransverseBand S' H' d.graph)
    (hQ : IsTransverseBand S' H' (d.cusp ∩ outerBoundary d.carrier d.cusp))
    (hL' : IsTransverseBand S' H' d.sides)
    (hdisc' : Nonempty (S' ≃ₜ closedBall (0 : ℂ) 1))
    (hrim : ¬ Canon.BoundsDiscIn (setBoundary d.carrier) (S' ∩ setBoundary d.carrier)) :
    ((d.cusp ∩ outerBoundary d.carrier d.cusp) ∩ S).ncard ≤
      ((d.cusp ∩ outerBoundary d.carrier d.cusp) ∩ S').ncard := by
  have hw := cutWeight_le_of_polyhedralDisc oN hk hbd hmin hleast hb ht hQ hL' hdisc' hrim
  obtain ⟨ψ⟩ := h.nonempty_disc hsub hdisc
  obtain ⟨θ⟩ := hdisc'
  have hSA : S' ⊆ d.carrier := hb.surface_subset.trans hb.subset
  let ψ' : (Subtype.val ⁻¹' S' : Set d.carrier) ≃ₜ closedBall (0 : ℂ) 1 := Homeomorph.trans
    { toFun := fun y => (⟨y.1.1, y.2⟩ : S')
      invFun := fun x => ⟨⟨x, hSA x.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop } θ
  have h1 := rimsOutside_disc d.level.isManifold h.band.witness ψ
    (h.disc_not_rim_subset hsub hdisc hess)
  have h2 := rimsOutside_disc (C := d.cusp) d.level.isManifold hb.witness ψ' fun hc =>
    hrim (boundsDiscIn_boundary_iff.1 (boundsDiscIn_of_rim_subset d.level.isManifold hb.witness ψ'
      d.level.cusp_subset d.property.1.injective hc))
  have hL : d.cusp ∩ outerBoundary d.carrier d.cusp ∪ d.sides =
      d.cusp ∩ outerBoundary d.carrier d.cusp :=
    union_eq_left.2 (d.property.1.sides_subset_frontier d.level.sides_subset)
  rcases Prod.Lex.le_iff.1 hw with hlt | ⟨-, hle⟩
  · simp only [cutWeight, ofLex_toLex, h1, h2, lt_irrefl] at hlt
  · simpa only [cutWeight, ofLex_toLex, hL] using hle

end Manifold3.Hyperbolisation

end
