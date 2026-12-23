import Canon.Other.Proofs.Lemmas.Manifold.Irreducible.Transport
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.GeneralPosition.SmoothModel
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.GeneralPosition.SmoothSphere
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.GeneralPosition.Transverse
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.MinimalSphere.Squeeze
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ThinGluing

/-!
# Reducing spheres in reducible zero surgery

If zero surgery on a smooth knot is reducible then so is a smooth model of it, which then holds a
smoothly collared sphere bounding no ball. In general position it meets thin tori about the new core
in meridian discs, and squeezing both tubes makes it a reducing sphere.

## Main results

* `Canon.IsZeroSurgery.exists_smoothModel_sphere`
* `Canon.PropertyR.exists_isReducing_of_thin`
* `Canon.PropertyR.exists_isReducing`
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon

/-- Reducible zero surgery on a smooth knot has a smooth model with a smoothly collared sphere that
bounds no ball. -/
theorem IsZeroSurgery.exists_smoothModel_sphere {K : Knot} {N : Type} [TopologicalSpace N]
    (hN : IsZeroSurgery K.1.sphereImage N) (hred : ¬ IsIrreducible N) :
    ∃ (f : Circle × ℂ → SphereThree) (N₀ : ClosedOrientedManifold 3)
      (σ : Circle × ℂ → N₀.carrier) (ψ : SphereThree → N₀.carrier)
      (c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → N₀.carrier),
      IsSeifertFramedTube (ManifoldOrientation.sphere 3) K.1.sphereImage f ∧
      IsFramedSurgeryGluing (ManifoldOrientation.sphere 3) N₀.orientation (fun _ : Unit => f)
        (fun _ => σ) ψ ∧
      IsOpenEmbedding c ∧ IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c ∧
      ¬ BoundsBall (range fun x => c (x, 0)) := by
  obtain ⟨f, N₀, σ, ψ, hf, hg, ⟨e⟩⟩ := hN.exists_smoothModel
  obtain ⟨c, hc, hd, hb⟩ := exists_smooth_sphere_of_not_isIrreducible (N := N₀)
    fun h => hred (h.of_homeomorph e.symm)
  exact ⟨f, N₀, σ, ψ, c, hf, hg, hc, hd, hb⟩

namespace PropertyR

/-- A smoothly collared sphere bounding no ball that meets thin tori about the new core in the
meridian discs over finitely many points gives a reducing sphere, both tubes being squeezed. -/
theorem exists_isReducing_of_thin {K : Knot} {f : Circle × ℂ → SphereThree}
    {N₀ : ClosedOrientedManifold 3} {σ : Circle × ℂ → N₀.carrier} {ψ : SphereThree → N₀.carrier}
    (hf : IsSeifertFramedTube (ManifoldOrientation.sphere 3) K.1.sphereImage f)
    (hg : IsFramedSurgeryGluing (ManifoldOrientation.sphere 3) N₀.orientation
      (fun _ : Unit => f) (fun _ => σ) ψ)
    {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → N₀.carrier} (hc : IsOpenEmbedding c)
    (hd : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c)
    (hb : ¬ BoundsBall (range fun x => c (x, 0))) (Z : Finset Circle) {ε : ℝ} (hε : 0 < ε)
    (hZ : ∀ z w, ‖w‖ < ε → (σ (z, w) ∈ range (fun x => c (x, 0)) ↔ z ∈ Z)) :
    ∃ S : SurgerySphere K, S.IsReducing :=
  ⟨{ surgered := N₀
     tube := f ∘ fun q => (q.1, BorromeanTubes.squeeze ε q.2)
     newTube := σ ∘ fun q => (q.1, BorromeanTubes.squeeze ε q.2)
     map := ψ
     seifert := hf.comp_squeeze hε
     gluing := hg.comp_squeeze (ε := fun _ : Unit => ε) (fun _ => hε)
      { tube := fun _ => by
          obtain ⟨h, -⟩ := hf.comp_squeeze hε
          rwa [← h.range_core] at h
        disjoint := fun i j hij => absurd (Subsingleton.elim i j) hij
        finite := inferInstance }
     collar := c
     collar_isOpenEmbedding := hc
     collar_isLocalDiffeomorph := hd
     marks := Z
     newTube_mem_iff := fun z w => hZ z _ (BorromeanTubes.norm_squeeze_lt hε w) }, hb⟩

/-- Reducible zero surgery on a smooth knot has a reducing sphere. -/
theorem exists_isReducing {K : Knot} {N : Type} [TopologicalSpace N]
    (hN : IsZeroSurgery K.1.sphereImage N) (hred : ¬ IsIrreducible N) :
    ∃ S : SurgerySphere K, S.IsReducing := by
  obtain ⟨f, N₀, σ, ψ, c, hf, hg, hc, hd, hb⟩ := hN.exists_smoothModel_sphere hred
  obtain ⟨c', Z, ε, hc', hd', hb', hε, hZ⟩ := exists_sphere_meeting_tube_in_discs
    (hg.newTube_isOpenEmbedding ()) (hg.newTube_isLocalDiffeomorph ()) hc hd hb
  exact exists_isReducing_of_thin hf hg hc' hd' hb' Z hε hZ

end PropertyR

end Canon

end
