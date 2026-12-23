import Canon.Other.Proofs.Lemmas.Knot.GenusRank.Existence
import Canon.Other.Proofs.Lemmas.Knot.Seifert.SurfaceManifold
import Canon.Other.Proofs.Lemmas.Knot.Seifert.SurfaceOfLevel
import Canon.Other.Proofs.Lemmas.Knot.ExteriorGroup.SphereComplementConnected
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.SphereMap
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BorderedEuler
import Canon.Other.Proofs.Lemmas.Topology.EmbeddingComponents

/-!
# The genus bound for level surfaces in the sphere

A compact part of a regular level in the three-sphere whose transversal edge is a knot can be
moved off the north pole by a diffeomorphism fixing the knot. So its component at the knot is a
Seifert surface, of genus at least that of the knot.

## Main results

* `Canon.SeifertSurface.hasEulerChar_carrier`
* `Canon.Knot.hasEulerChar_le_of_level`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A Seifert surface of genus `g` of a knot has Euler characteristic `1 - 2g`. -/
theorem SeifertSurface.hasEulerChar_carrier {K : Knot} {F : SeifertSurface K.1} {g : ℕ}
    (hg : F.HasGenus g) : HasEulerChar F.carrier (1 - 2 * (g : ℤ)) := by
  have h := (F.isSurfaceOfType_carrier K.2 hg).hasEulerChar one_pos
  rwa [show surfaceEulerChar g 1 = 1 - 2 * (g : ℤ) by simp [surfaceEulerChar]; ring] at h

/-- The component at a knot of genus `n` of a level surface in the sphere with that knot as edge
has Euler characteristic at most `1 - 2n`. -/
theorem Knot.hasEulerChar_le_of_level {J : Knot} {n : ℕ}
    (hn : J.1.HasSeifertGenus n) {h g : SphereThree → ℝ}
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hreg : ∀ x, 0 ≤ h x → g x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0)
    (htr : ∀ x, h x = 0 → g x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, g y)) x))
    (hJ : J.1.sphereImage = {x | h x = 0 ∧ g x = 0}) {p : SphereThree} (hp : h p < 0)
    {x : SphereThree} (hx : x ∈ J.1.sphereImage) :
    ∃ χ, HasEulerChar (connectedComponentIn {y | 0 ≤ h y ∧ g y = 0} x) χ ∧
      χ ≤ 1 - 2 * (n : ℤ) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (3 + 1))) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  set T := {y | 0 ≤ h y ∧ g y = 0}
  have := J.1.pathConnectedSpace_compl_sphereImage
  obtain ⟨D, hD, hDp⟩ := exists_isIsotopicToIdIn_apply_eq (n := 3)
    J.1.isClosed_sphereImage.isOpen_compl
    (isPathConnected_iff_pathConnectedSpace.2 this).isConnected.isPreconnected
    J.1.northPole_notMem_sphereImage
    (show p ∈ J.1.sphereImageᶜ from fun hm => hp.ne (hJ.le hm).1)
  obtain ⟨Φ, rfl⟩ := hD.exists_diffeomorph
  set ψ : E3 → SphereThree := Φ ∘ toSphereThree with hψdef
  have hψs : ContMDiff (𝓡 3) (𝓡 3) ∞ ψ := Φ.contMDiff.comp contMDiff_toSphereThree
  have hψe : IsEmbedding ψ :=
    Φ.toHomeomorph.isEmbedding.comp isOpenEmbedding_toSphereThree.isEmbedding
  have hrange : ∀ y, y ≠ p → y ∈ range ψ := fun y hy => by
    refine ⟨ofSphereThree (Φ.symm y), ?_⟩
    rw [hψdef, comp_apply, toSphereThree_ofSphereThree fun e => hy ?_, Φ.apply_symm_apply]
    rw [← Φ.apply_symm_apply y, e, hDp]
  have hfixJ : ∀ v, ψ v ∈ J.1.sphereImage ↔ v ∈ J.1.image := fun v => by
    refine ⟨fun hv => ?_, fun hv => ?_⟩
    · obtain ⟨w, hw, hw'⟩ := hv
      have e : Φ (toSphereThree w) = toSphereThree w :=
        hD.apply_of_notMem fun hc => hc (mem_image_of_mem _ hw)
      rw [show v = w from toSphereThree_injective (Φ.injective (e.trans hw').symm)]
      exact hw
    · rw [hψdef, comp_apply, hD.apply_of_notMem fun hc => hc (mem_image_of_mem _ hv)]
      exact mem_image_of_mem _ hv
  have hdh : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (q : SphereThree → V) v,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) q (ψ v) →
      fderiv ℝ (q ∘ ψ) v = (mfderiv (𝓡 3) 𝓘(ℝ, V) q (ψ v)).comp (mfderiv (𝓡 3) (𝓡 3) ψ v) :=
    fun V _ _ q v hq => by
      rw [← mfderiv_eq_fderiv]
      exact mfderiv_comp v hq (hψs.mdifferentiableAt (by simp))
  have hsurj : ∀ v, Surjective (mfderiv (𝓡 3) (𝓡 3) ψ v) := fun v => by
    rw [hψdef, mfderiv_comp v (Φ.contMDiff.mdifferentiableAt (by simp))
      (contMDiff_toSphereThree.mdifferentiableAt (by simp))]
    refine ((Φ.mfderivToContinuousLinearEquiv (by simp) _).surjective).comp ?_
    exact LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := ℝ) (V := E3) (V₂ := E3)
      (f := (show E3 →L[ℝ] E3 from mfderiv (𝓡 3) (𝓡 3) toSphereThree v).toLinearMap) rfl |>.1
      (mfderiv_toSphereThree_injective v)
  have hG : ContDiff ℝ ∞ (g ∘ ψ) := contMDiff_iff_contDiff.1 (hg.comp hψs)
  have hH : ContDiff ℝ ∞ (h ∘ ψ) := contMDiff_iff_contDiff.1 (hh.comp hψs)
  have hS : IsCompact {v | 0 ≤ h (ψ v) ∧ g (ψ v) = 0} :=
    hψe.isCompact_iff.2 (by
      rw [show {v | 0 ≤ h (ψ v) ∧ g (ψ v) = 0} = ψ ⁻¹' T from rfl,
        image_preimage_eq_of_subset fun y hy => hrange y fun e => hp.not_ge (e ▸ hy.1)]
      exact ((isClosed_le continuous_const hh.continuous).inter
        (isClosed_eq hg.continuous continuous_const)).isCompact)
  obtain ⟨t₀, rfl⟩ : ∃ t, ψ (J.curve t) = x := by
    obtain ⟨w, hw, rfl⟩ := hx
    have hwr : w ∈ range J.curve := Knot.image_eq_range J ▸ hw
    obtain ⟨t, rfl⟩ := hwr
    exact ⟨t, hD.apply_of_notMem fun hc => hc (mem_image_of_mem _ hw)⟩
  obtain ⟨F, hF⟩ := SeifertSurface.exists_of_level hG hH hS
    (Set.ext fun v => (hfixJ v).symm.trans (Set.ext_iff.1 hJ (ψ v)))
    (fun v hv hv' e => hreg _ hv hv' (ContinuousLinearMap.ext fun w => by
      obtain ⟨u, rfl⟩ := hsurj v w
      exact congr($(hdh ℝ g v (hg.mdifferentiableAt (by simp))) u).symm.trans congr($e u)))
    (fun v hv hv' q => by
      obtain ⟨w, hw⟩ := htr _ hv hv' q
      obtain ⟨u, rfl⟩ := hsurj v w
      refine ⟨u, ?_⟩
      have hd := (hh.prodMk_space hg).mdifferentiableAt (x := ψ v) (by simp)
      have e := hdh (ℝ × ℝ) (fun y => (h y, g y)) v hd
      have e' : fderiv ℝ ((fun y => (h y, g y)) ∘ ψ) v =
          (fderiv ℝ (h ∘ ψ) v).prod (fderiv ℝ (g ∘ ψ) v) :=
        (hH.differentiable (by simp) v).fderiv_prodMk (hG.differentiable (by simp) v)
      exact (congr($(e'.symm.trans e) u)).trans hw) t₀
  obtain ⟨k, hk⟩ := F.exists_hasGenus
  have hT : T ⊆ range ψ := fun y hy => hrange y fun e => hp.not_ge (e ▸ hy.1)
  refine ⟨1 - 2 * (k : ℤ), (SeifertSurface.hasEulerChar_carrier hk).of_homeomorph ?_,
    by have := hn.2 ⟨F, hk⟩; omega⟩
  refine ((hψe.homeomorphImage _).trans (Homeomorph.setCongr ?_))
  rw [hF]
  obtain ⟨h1, h2⟩ := hJ.le hx
  exact (hψe.image_connectedComponentIn
    (show J.curve t₀ ∈ ψ ⁻¹' T from ⟨h1.ge, h2⟩)).trans
    (congrArg (connectedComponentIn · _) (image_preimage_eq_of_subset hT))

end Canon

end
