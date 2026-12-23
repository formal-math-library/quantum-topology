import Canon.Other.Proofs.Lemmas.Manifold.Curve.Complement
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ChargeParity
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpincPhase.FieldTransfer
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.GluingCores

/-!
# Gluings moved by isotopies

A surgery gluing followed by a diffeomorphism isotopic to the identity is one along the same tubes
and has every charge of the given one. So the point over the point at infinity is carried into a
given open set inside a connected open set, for instance off the images of the new cores under a
homeomorphism, whose complement is connected.

## Main results

* `Canon.Link.IsSurgeryGluing.comp_isIsotopicToIdIn`
* `Canon.Link.HasCharge.comp_isIsotopicToIdIn`
* `Canon.IsTubeSystem.isPreconnected_compl_image_cores`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M]

/-- The complement of the image of the cores of finitely many tubes under a homeomorphism is
preconnected, and the image is closed. -/
theorem IsTubeSystem.isPreconnected_compl_image_cores [ConnectedSpace M] {n : ℕ}
    {σ : Fin n → ℝ × ℂ → M} (h : IsTubeSystem σ) (e : M ≃ₜ M) :
    IsClosed (⋃ i, range fun t => e (σ i (t, 0))) ∧
      IsPreconnected (⋃ i, range fun t => e (σ i (t, 0)))ᶜ := by
  have hγ : ∀ i, ContMDiff 𝓘(ℝ) (𝓡 3) 1 fun t => σ i (t, 0) := fun i =>
    ((h.isLocalDiffeomorph i).contMDiff.comp
      (contDiff_id.prodMk contDiff_const).contMDiff).of_le (by simp)
  have hK : IsClosed (⋃ i, range fun t => σ i (t, 0)) := isClosed_iUnion_of_finite fun i => by
    have hp : Periodic (fun t => σ i (t, (0 : ℂ))) 1 := fun t => h.periodic i t 0
    exact (hp.compact_of_continuous one_ne_zero (hγ i).continuous).isClosed
  have hc := isPathConnected_compl_of_subset_curves (I := 𝓡 3)
    (by rw [finrank_euclideanSpace_fin]; norm_num) (s := fun _ : Fin n => univ)
    (γ := fun i t => σ i (t, 0)) (fun i t _ => hγ i t) hK (by simp [image_univ])
  have he : (⋃ i, range fun t => e (σ i (t, 0))) = e '' ⋃ i, range fun t => σ i (t, 0) := by
    simp only [image_iUnion, ← range_comp]
    rfl
  rw [he, ← e.image_compl]
  exact ⟨e.isClosedMap _ hK, hc.isConnected.isPreconnected.image _ e.continuous.continuousOn⟩

namespace Link

open SphereThree

variable {o : ManifoldOrientation (𝓡 3) M} {L : Link}
  {τ : Fin L.numComponents → ℝ × ℂ → (EuclideanSpace ℝ (Fin 3))} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M} {U : Set M} {φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}

omit [T2Space M] in
/-- A gluing followed by a map isotopic to the identity is a gluing along the same tubes. -/
theorem IsSurgeryGluing.comp_isIsotopicToIdIn (g : L.IsSurgeryGluing o τ ψ σ)
    (hφ : IsIsotopicToIdIn (𝓡 3) U φ) :
    L.IsSurgeryGluing o τ (φ ∘ ψ) fun i => φ ∘ σ i :=
  g.postcomp_diffeomorph φ hφ.isCompactlyIsotopicToId.isOrientationPreserving

omit [T2Space M] in
/-- Every charge of a presentation is a charge of it followed by a map isotopic to the
identity. -/
theorem HasCharge.comp_isIsotopicToIdIn [ConnectedSpace M] {u : NonsingularVectorField 3 M}
    {k : Fin L.numComponents → ℤ} (h : L.HasCharge o τ ψ σ u k)
    (hφ : IsIsotopicToIdIn (𝓡 3) U φ) :
    L.HasCharge o τ (φ ∘ ψ) (fun i => φ ∘ σ i) u k := by
  obtain ⟨g, v, w, C, hl, ⟨p, hp⟩, hch, hk⟩ := h
  exact ⟨g.comp_isIsotopicToIdIn hφ, v.map φ, pushforwardField φ w, C, hl,
    ⟨p, hp.trans ((areHomotopicOn_map hφ v).mono (subset_univ _))⟩,
    hch.map g φ, hk⟩

end Link

end Canon

end
