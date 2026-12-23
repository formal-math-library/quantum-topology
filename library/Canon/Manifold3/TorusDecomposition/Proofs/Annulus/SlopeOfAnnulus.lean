/-
Fibring an atoroidal piece along an essential annulus.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.Annulus.Components
import Canon.Manifold3.TorusDecomposition.Proofs.Annulus.FibredBand
import Canon.Manifold3.TorusDecomposition.Proofs.Annulus.Models
import Canon.Manifold3.TorusDecomposition.Proofs.Annulus.SideTorus

/-!
# An atoroidal piece with an essential annulus is fibred with the slope of the annulus

The piece is cut along the annulus.  Each component of what is left lies beside one torus made of
sides of the band and of annuli of the boundary, and is a solid torus or the product of that
torus with an interval; both carry fibrations in which the circles of the band are fibres, and
these extend over the band.

Route: the classical cut-and-fibre argument; that a component is one of the two models comes from
the loop theorem and irreducibility, or from atoroidality.

## Main results

* `NormalSurfaces.TorusUniqueness.IsBorderedPiece.exists_hasSlope_of_isGeomAtoroidal`
* `NormalSurfaces.TorusUniqueness.exists_hasSlope_of_isGeomAtoroidal`
-/

noncomputable section

open Set Function Topology
open scoped unitInterval

namespace NormalSurfaces.TorusUniqueness

open Manifold3 AnnulusCut

variable {X : Type} [TopologicalSpace X]

/-- An essential annulus of an atoroidal piece whose rims lie in boundary tori gives it a
fibration with the rims as fibres; the other boundary components may be of any genus. -/
theorem IsBorderedPiece.exists_hasSlope_of_isGeomAtoroidal (hX : IsBorderedPiece X)
    (hXo : Manifold3.IsOrientableManifold X) (hg : IsGeomAtoroidal X)
    (a : C(Circle × I, X)) (ha : IsEssentialAnnulus a)
    (htori : ∀ i : I, i = 0 ∨ i = 1 →
      Nonempty (connectedComponentIn (Canon.manifoldBoundary 3 X) (a (1, i)) ≃ₜ
        Circle × Circle)) :
    ∃ S : SeifertFibration X, HasSlope S (fun z => a (z, 0)) ∧ HasSlope S fun z => a (z, 1) := by
  have := hX.compactSpace
  have := hX.connectedSpace
  have hM := hX.isOrientableManifold.1
  have := hM.t2Space
  obtain ⟨c₀, hc₀, hca₀⟩ := ha.exists_collar
  have hband : IsBand c₀ := IsBand.of_collar hc₀ fun p => by rw [hca₀]; exact ha.mem_boundary_iff p
  have hn : ∀ i : I, i = 0 ∨ i = 1 → ¬ ContinuousMap.Nullhomotopic
      (⟨fun z => c₀ ((z, i), 0), hband.isOpenEmbedding.continuous.comp (by fun_prop)⟩ :
        C(Circle, X)) := fun i hi => by
    rw [show (⟨fun z => c₀ ((z, i), 0), _⟩ : C(Circle, X)) = rim a i from
      ContinuousMap.ext fun z => hca₀ (z, i)]
    exact ha.not_nullhomotopic_rim hi
  obtain ⟨c, hc, hcc, G, H, hG, hH, hGH, hU, hG0, hends⟩ :=
    exists_outerAnnuli hband (fun i hi => (hca₀ (1, i)).symm ▸ htori i hi) hn
  have hca : ∀ p, c (p, 0) = a p := fun p => (hcc p).trans (hca₀ p)
  obtain ⟨S, hS⟩ := exists_seifertFibration_attachBand hc hXo hM (by
    rintro Z ⟨x, hx, rfl⟩
    obtain ⟨s, hs, y, hys, hyZ⟩ := exists_side_inter_component hc hM hx
    obtain ⟨Φ, hΦ, hsub, hside, hcomp, hcorner⟩ :=
      exists_sideTori hc hXo hM hG hH hGH hU hG0 hends hs
    rw [connectedComponentIn_eq hyZ]
    obtain ⟨hother, hmodel⟩ := exists_model_of_sideTorus hX hg ha hc hca Φ hΦ hsub hs hside
      (fun x hx => hcomp x hx) (hside hys)
    have h0 : (corner c 0 s ∩ range Φ).Nonempty :=
      ⟨c (((1 : Circle), 0), s), ⟨1, rfl⟩, hside ⟨(1, 0), rfl⟩⟩
    obtain ⟨u₀, hu₀⟩ := hcorner 0 s hs h0
    have hconn : range Φ ⊆ connectedComponentIn (cut c) y :=
      (isPreconnected_range Φ.continuous).subset_connectedComponentIn (hside hys) hsub
    obtain ⟨S, hS⟩ := exists_seifertFibration_of_model Φ hΦ hconn
      (not_nullhomotopic_sideTorus_circle ha hc hca hΦ hu₀) hmodel
    refine ⟨S, fun t s' hs' hcz => ?_⟩
    have hmem : c (((1 : Circle), t), s') ∈ range Φ :=
      hother s' hs' ⟨hcz ⟨1, rfl⟩, (1, t), rfl⟩
    obtain ⟨u, hu⟩ := hcorner t s' hs' ⟨_, ⟨1, rfl⟩, hmem⟩
    change (Subtype.val ⁻¹' corner c t s' : Set _) ∈ S.fibres.classes
    rw [← hu]
    exact hS u)
  have key : ∀ e : I, e = 0 ∨ e = 1 → HasSlope S fun z => a (z, e) := fun e he => by
    let f : C(Circle, Canon.manifoldBoundary 3 X) :=
      ⟨fun z => ⟨a (z, e), (ha.mem_boundary_iff (z, e)).2 he⟩, by fun_prop⟩
    refine ⟨f, f, fun z => rfl, .refl f, fun z w h => ?_, ?_⟩
    · have h' : c ((z, e), 0) = c ((w, e), 0) := by
        rw [hca, hca]; exact congrArg Subtype.val h
      exact congrArg (fun q => q.1.1) (hc.isOpenEmbedding.injective h')
    · have h1 := hS e 0 (by simp)
      simp only [hca] at h1
      exact h1
  exact ⟨S, key 0 (.inl rfl), key 1 (.inr rfl)⟩

/-- An essential annulus of an atoroidal piece gives it a fibration with the rims as fibres. -/
theorem exists_hasSlope_of_isGeomAtoroidal (hX : IsToralPiece X)
    (hXo : Manifold3.IsOrientableManifold X) (hg : IsGeomAtoroidal X)
    (a : C(Circle × I, X)) (ha : IsEssentialAnnulus a) :
    ∃ S : SeifertFibration X, HasSlope S (fun z => a (z, 0)) ∧ HasSlope S fun z => a (z, 1) :=
  hX.isBorderedPiece.exists_hasSlope_of_isGeomAtoroidal hXo hg a ha fun _ hi =>
    hX.nonempty_torus _ ((ha.mem_boundary_iff _).2 hi)

end NormalSurfaces.TorusUniqueness
