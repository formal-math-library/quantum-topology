import Canon.Other.Proofs.Knot.Genus
import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.CurveReparam
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.IsotopicDiffeomorph
import Canon.Other.Proofs.Lemmas.Knot.Seifert.SurfaceIsotopy
import Canon.Other.Proofs.Lemmas.Knot.Seifert.SurfaceReverse
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.SphereMap
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Surgeries

/-!
# The genus of smooth knots that are topologically isotopic

Smooth knots whose images in the sphere are ambient isotopic differ by a diffeomorphism of the
sphere that keeps orientation, so they are smoothly isotopic up to reversal and have the same
genus.

## Main results

* `Canon.Knot.isIsotopic_or_reverse_of_areAmbientIsotopic`
* `Canon.Knot.hasSeifertGenus_of_areAmbientIsotopic`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon

/-- Knots with ambient isotopic images in the sphere are isotopic up to reversal. -/
theorem Knot.isIsotopic_or_reverse_of_areAmbientIsotopic {K K' : Knot}
    (h : AreAmbientIsotopic K.1.sphereImage K'.1.sphereImage) :
    K.1.IsIsotopic K'.1 ∨ K.1.reverse.IsIsotopic K'.1 := by
  obtain ⟨T, hT⟩ : ∃ T, IsSeifertFramedTube (ManifoldOrientation.sphere 3) K.1.sphereImage T :=
    Knot.exists_isSeifertFramedTube K
  obtain ⟨T', hT'⟩ : ∃ T, IsSeifertFramedTube (ManifoldOrientation.sphere 3) K'.1.sphereImage T :=
    Knot.exists_isSeifertFramedTube K'
  obtain ⟨D, hD, hDK⟩ := hT.exists_diffeomorph_of_areAmbientIsotopic hT' h
  obtain ⟨ψ, hψ⟩ := AmbientIsotopy.exists_eventuallyEq_sphereHomeomorph D.toHomeomorph
    finite_empty K.1.isCompact_image (isPathConnected_iff_pathConnectedSpace.2
      K.1.pathConnectedSpace_compl_sphereImage).isConnected.isPreconnected (empty_disjoint _)
    (fun x hx he => by
      have : D (toSphereThree x) ∈ K'.1.sphereImage := hDK ▸ mem_image_of_mem D ⟨x, hx, rfl⟩
      obtain ⟨y, -, hy⟩ := this
      exact toSphereThree_ne_northPole y (hy.trans he))
    fun x _ => ⟨D.isLocalDiffeomorph x, hD x⟩
  have hK : K.1.numComponents = 1 := K.2
  have hK' : K'.1.numComponents = 1 := K'.2
  let i : Fin K.1.numComponents := ⟨0, by omega⟩
  let j : Fin K'.1.numComponents := ⟨0, by omega⟩
  let e : Fin K.1.numComponents ≃ Fin K'.1.numComponents := finCongr (hK.trans hK'.symm)
  have hi : ∀ a : Fin K.1.numComponents, a = i := fun a => Fin.ext (by simp [i]; omega)
  have hj : ∀ a : Fin K'.1.numComponents, a = j := fun a => Fin.ext (by simp [j]; omega)
  have hψd : ContDiff ℝ ∞ (ψ.toFun 1) := ψ.smooth.comp (contDiff_prodMk_right 1)
  have hψi : ContDiff ℝ ∞ (ψ.invFun 1) := ψ.smooth_inv.comp (contDiff_prodMk_right 1)
  set γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => ψ.toFun 1 (K.1.curve i t)
  have hγ : ContDiff ℝ ∞ γ := hψd.comp (K.1.smooth i)
  have hrange : range γ ⊆ range (K'.1.curve j) := by
    rintro _ ⟨t, rfl⟩
    have hmem : K.1.curve i t ∈ K.1.image := mem_iUnion.2 ⟨i, t, rfl⟩
    obtain ⟨y, hy, hy'⟩ : D (toSphereThree (K.1.curve i t)) ∈ K'.1.sphereImage :=
      hDK ▸ mem_image_of_mem D ⟨_, hmem, rfl⟩
    obtain ⟨a, s, rfl⟩ := mem_iUnion.1 hy
    refine ⟨s, ?_⟩
    show _ = ψ.toFun 1 (K.1.curve i t)
    rw [(hψ _ hmem).self_of_nhds]
    show _ = ofSphereThree (D.toHomeomorph (toSphereThree (K.1.curve i t)))
    rw [Diffeomorph.coe_toHomeomorph, ← hy', ofSphereThree_toSphereThree, hj a]
  obtain ⟨r, g, hg⟩ := exists_circleReparam hγ (K'.1.smooth j)
    (fun t => congrArg (ψ.toFun 1) (K.1.periodic i t)) (K'.1.periodic j)
    (fun t ht => K.1.deriv_ne_zero i t <| by
      have h1 : (fun s => ψ.invFun 1 (γ s)) = K.1.curve i := funext fun s => ψ.left_inv 1 _
      rw [← h1, show (fun s => ψ.invFun 1 (γ s)) = ψ.invFun 1 ∘ γ from rfl,
        fderiv_comp_deriv t (hψi.differentiable (by simp) _) (hγ.differentiable (by simp) t), ht,
        map_zero])
    (K'.1.deriv_ne_zero j)
    (fun s t hst => (K.1.eq_imp i i s t (by
      simpa [γ, ψ.left_inv] using congrArg (ψ.invFun 1) hst)).2)
    (fun s t hst => (K'.1.eq_imp j j s t hst).2) hrange
  cases r
  · exact Or.inl ⟨e, ψ, fun _ => g, fun a t => by
      rw [hi a, hj (e i)]; exact hg t⟩
  · refine Or.inr ⟨e, ψ, fun _ => g, fun a t => ?_⟩
    have : K.1.reverse.curve a t = K.1.curve i (-t) := by
      rw [← hi a]; simp [Link.reverse, Link.reverseComponents]
    rw [this]
    exact (hg t).trans (congrArg (fun q => K'.1.curve q _) (hj (e a)).symm)

/-- Reversing a link keeps its Seifert genus. -/
theorem Link.HasSeifertGenus.reverse {L : Link} {g : ℕ} (h : L.HasSeifertGenus g) :
    L.reverse.HasSeifertGenus g := by
  have hrr : L.reverse.reverse = L := by
    obtain ⟨n, c, h₁, h₂, h₃, h₄⟩ := L
    simp [Link.reverse, Link.reverseComponents]
  obtain ⟨⟨F, hF⟩, hle⟩ := h
  obtain ⟨G, hG, -⟩ := F.exists_reverse
  refine ⟨⟨G, ?_⟩, fun k ⟨G', hG'⟩ => hle ?_⟩
  · rw [SeifertSurface.HasGenus, hG]
    exact hF
  · obtain ⟨G'', hG'', -⟩ := G'.exists_reverse
    rw [← hrr]
    refine ⟨G'', ?_⟩
    rw [SeifertSurface.HasGenus, hG'']
    exact hG'

/-- Knots with ambient isotopic images in the sphere have the same genus. -/
theorem Knot.hasSeifertGenus_of_areAmbientIsotopic {K K' : Knot} {g : ℕ}
    (h : AreAmbientIsotopic K.1.sphereImage K'.1.sphereImage) (hg : K.1.HasSeifertGenus g) :
    K'.1.HasSeifertGenus g := by
  rcases K.isIsotopic_or_reverse_of_areAmbientIsotopic h with h' | h'
  · exact h'.hasSeifertGenus hg
  · exact h'.hasSeifertGenus hg.reverse

end Canon

end
