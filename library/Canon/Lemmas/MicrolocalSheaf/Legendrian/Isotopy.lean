/-
A moving Legendrian torus is moved by a homogeneous Hamiltonian isotopy.
-/
import Canon.Lemmas.MicrolocalSheaf.Assembly.ChartPullBack
import Canon.Lemmas.MicrolocalSheaf.Legendrian.Hamiltonian
import Canon.Lemmas.MicrolocalSheaf.Legendrian.Invariance

/-!
# Moving Legendrian tori and homogeneous Hamiltonian isotopies

A Legendrian isotopy of a torus in the unit cotangent bundle of a Euclidean space extends to a
homogeneous Hamiltonian isotopy of the non-zero covectors, equal to the identity over the complement
of a compact set.

## Main results

* `MicrolocalSheaf.IsLegendrianFamily.exists_isotopy`.
-/

open Module Set
open scoped Manifold

noncomputable section

namespace MicrolocalSheaf

variable {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ψ : ℝ × A → E × E}

/-- **A moving Legendrian is moved by a homogeneous Hamiltonian isotopy**, which is the identity
over the complement of a compact set. -/
theorem IsLegendrianFamily.exists_isotopy (h : IsLegendrianFamily ψ)
    (hdim : finrank ℝ A + 1 = finrank ℝ E) :
    ∃ (Φ : ℝ → Manifold.CotangentBundle 𝓘(ℝ, E) E → Manifold.CotangentBundle 𝓘(ℝ, E) E)
      (C : Set E), IsHomogeneousHamiltonianIsotopy 𝓘(ℝ, E) univ Φ ∧ IsCompact C ∧
        (∀ t, ∀ q ∈ puncturedCotangent 𝓘(ℝ, E), q.proj ∉ C → Φ t q = q) ∧
        Φ 1 '' (cotangentCoord (.refl E) ⁻¹' legendrianCone ψ 0) =
          cotangentCoord (.refl E) ⁻¹' legendrianCone ψ 1 := by
  obtain ⟨H, S, hH, hS, hsupp, hval⟩ :=
    h.exists_hamiltonian (isCompact_Icc (a := (-1 : ℝ)) (b := 2))
  obtain ⟨F, G, hF, hG, hFG, hF0, hFd, hFS⟩ := exists_hamiltonianFlow hH.smooth hH.map_smul hS hsupp
  have he : IsChartOntoModel (OpenPartialHomeomorph.refl E) := isChartOntoModel_refl
  have hFC : ∀ t x, x ∉ Prod.snd '' S → ∀ ξ : E, ξ ≠ 0 → F (t, x, ξ) = (x, ξ) :=
    fun t x hx ξ hξ => hFS (t, x, ξ) hξ fun s hs => hx ⟨_, hs, rfl⟩
  have hGC : ∀ t x, x ∉ Prod.snd '' S → ∀ ξ : E, ξ ≠ 0 → G (t, x, ξ) = (x, ξ) :=
    fun t x hx ξ hξ => by simpa only [hFC t x hx ξ hξ] using (hFG (t, x, ξ) hξ).1
  have hA := he.isCotangentFamily_chartMap hF (hS.image continuous_snd) hFC
  have hB := he.isCotangentFamily_chartMap hG (hS.image continuous_snd) hGC
  have hcoord : ∀ t, ∀ q : Manifold.CotangentBundle 𝓘(ℝ, E) E,
      cotangentCoord (.refl E) (chartMap (.refl E) F (t, q)) =
        F (t, cotangentCoord (.refl E) q) := fun t q => by
    rw [chartMap_of_mem (z := (t, q)) (mem_univ _), he.cotangentCoord_cotangentCoordInv]
  refine ⟨fun t q => chartMap (.refl E) F (t, q), Prod.snd '' S, ⟨mem_univ _, ordConnected_univ,
    hA.smooth, fun q hq => he.chartMap_eq_self fun _ => hF0 _
      (he.cotangentCoord_snd_ne_zero (mem_univ _) hq), fun t _ => hA.mapsTo t (mem_univ _),
      fun t _ => ⟨fun q => chartMap (.refl E) G (t, q), hB.mapsTo t (mem_univ _),
        ⟨fun q hq => he.chartMap_chartMap (fun z hz => (hFG z hz).1) hq,
          fun q hq => he.chartMap_chartMap (fun z hz => (hFG z hz).2) hq⟩,
        hB.smooth.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
          fun q hq => ⟨mem_univ _, hq⟩⟩,
      fun t _ => hA.homogeneous t (mem_univ _), fun t _ => hA.preservesLiouville t (mem_univ _)⟩,
    hS.image continuous_snd, fun t q hq hqC => he.chartMap_eq_self fun _ => hFC t _ hqC _
      (he.cotangentCoord_snd_ne_zero (mem_univ _) hq), ?_⟩
  refine Subset.antisymm ?_ fun q hq => ?_
  · rintro _ ⟨q, hq, rfl⟩
    rw [mem_preimage, hcoord]
    set v := cotangentCoord (.refl E) q with hv
    have hv0 : ∀ t : ℝ, (t, v) ∈ nonzeroSet ℝ E := fun t => hq.1
    simpa using h.mem_legendrianCone hdim hH hval (z := fun t => F (t, v)) (τ := 0) (ε := 1)
      (fun t ht => by simpa using ht) (fun t => hF.ne_zero _ (hv0 t))
      (fun t => by simpa using hFd (t, v) (hv0 t))
      (show F (0, v) ∈ legendrianCone ψ 0 from (hF0 v hq.1).symm ▸ hq)
  · set w := cotangentCoord (.refl E) q with hw
    have hw0 : ((1 : ℝ), w) ∈ nonzeroSet ℝ E := hq.1
    set v := G (1, w) with hv
    have hv0 : ∀ t : ℝ, (t, v) ∈ nonzeroSet ℝ E := fun t => hG.ne_zero _ hw0
    have hFv : F (1, v) = w := (hFG _ hw0).2
    have key := h.mem_legendrianCone hdim hH hval (z := fun t => F (1 - t, v)) (τ := 1)
      (ε := -1) (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      (fun t => hF.ne_zero _ (hv0 _))
      (fun t => by
        have h1 := (hFd (1 - t, v) (hv0 _)).scomp t ((hasDerivAt_id t).const_sub 1)
        have h2 : 1 + -1 * t = 1 - t := by ring
        rw [h2]
        exact h1)
      (show F (1 - 0, v) ∈ legendrianCone ψ 1 by rw [sub_zero, hFv]; exact hq)
    refine ⟨cotangentCoordInv (.refl E) v, ?_, ?_⟩
    · rw [mem_preimage, he.cotangentCoord_cotangentCoordInv]
      simpa [hF0 v (hv0 0)] using key
    · change chartMap (.refl E) F (1, _) = q
      rw [chartMap_of_mem (z := (1, cotangentCoordInv (.refl E) v)) (mem_univ _),
        he.cotangentCoord_cotangentCoordInv, hFv, he.cotangentCoordInv_cotangentCoord (mem_univ _)]

end MicrolocalSheaf
