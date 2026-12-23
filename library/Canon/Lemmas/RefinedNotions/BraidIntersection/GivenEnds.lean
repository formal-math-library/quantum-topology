/-
Surfaces in a symplectisation of a given class with given ends.
-/
import Canon.Lemmas.EmbeddedContact.EndHomotopy
import Canon.Lemmas.EmbeddedContact.Index.SameClass
import Mathlib.Topology.UniformSpace.OfCompactT2

/-!
# Surfaces with given ends

The class of a framed surface contains surfaces with any ends that tend to those of the surface.

## Main results

* `RefinedNotions.exists_haveSameClass`
-/

open EmbeddedContact Filter Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace RefinedNotions

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {o : Manifold.Orientation (𝓡 3) M}
  {ψ : (x : M) → TangentSpace (𝓡 3) x} {u : Parametrisation M} {p : u.Domain} {σ : ℤˣ} {C : Set M}
  {m : ℕ}

/-- Surfaces that tend to each other have the same ends. -/
theorem isEnd_of_near (h : u.IsEnd α p σ C m) {f : u.Domain → ℝ × M}
    (hf : Tendsto (fun z => ((σ : ℤ) : ℝ) * (f z).1) (𝓝[≠] p) atTop)
    (hW : Tendsto (fun z => ((u.map z).2, (f z).2)) (𝓝[≠] p) (𝓝ˢ (diagonal M))) :
    (u.withMap f).IsEnd α p σ C m := by
  obtain ⟨hm, γ, T, c, hγ, hC, -, h1⟩ := h
  refine ⟨hm, γ, T, c, hγ, hC, tendsto_atTop.2 fun R => ?_, fun W hW' => ?_⟩
  · rw [← principal_univ, eventually_prod_principal_iff]
    exact (Parametrisation.eventually_endPoint (u := u) σ (hf.eventually_ge_atTop R)).mono
      fun r hr t _ => hr t
  · let := uniformSpaceOfCompactR1 (γ := M)
    rw [nhdsSet_diagonal_eq_uniformity] at hW'
    obtain ⟨V, hV, hVs, hVW⟩ := comp_symm_mem_uniformity_sets hW'
    rw [← nhdsSet_diagonal_eq_uniformity] at hV
    filter_upwards [h1 V hV, Parametrisation.eventually_endPoint (u := u) σ (hW hV)] with r h2 h3 t
    exact hVW ⟨_, hVs.symm _ _ (h3 t), h2 t⟩

/-- **Surfaces with given ends**: the class of a framed surface contains one that equals given
surfaces near the punctures, if these tend to the ends of the first one. -/
theorem exists_haveSameClass (hα : IsContactForm o α) (hu : IsFramedSurface α ψ u)
    {n : u.Domain → u.Domain → ℝ × M}
    (hs : ∀ p ∈ u.punctures, ∀ᶠ z in 𝓝[≠] p,
      ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (n p) z)
    (hh : ∀ p ∈ u.punctures, ∀ σ C m, u.IsEnd α p σ C m →
      Tendsto (fun z => ((σ : ℤ) : ℝ) * (n p z).1) (𝓝[≠] p) atTop)
    (hn : ∀ p ∈ u.punctures,
      Tendsto (fun z => ((u.map z).2, (n p z).2)) (𝓝[≠] p) (𝓝ˢ (diagonal M))) :
    ∃ f : u.Domain → ℝ × M, IsFramedSurface α ψ (u.withMap f) ∧ HaveSameClass α u (u.withMap f) ∧
      ∀ p ∈ u.punctures, (∀ᶠ z in 𝓝[≠] p, f z = n p z) ∧
        ∀ σ C m, u.IsEnd α p σ C m → (u.withMap f).IsEnd α p σ C m := by
  obtain ⟨hu1, hu2, hu3, hus, hue⟩ := id hu
  obtain ⟨U, hU, hU0, hU1⟩ := Parametrisation.exists_homotopy hus hs hn
  have hE (p) (hp : p ∈ u.punctures) (σ : ℤˣ) (C : Set M) (m : ℕ) (h : u.IsEnd α p σ C m) :
      TendsToEnd (fun t z => U (t, z)) p σ C ∧ (u.withMap fun z => U (1, z)).IsEnd α p σ C m := by
    obtain ⟨-, h1, h2⟩ := hU1 p hp
    have h3 := h.eventually_homotopy (hh p hp σ C m h) h1 h2
    exact ⟨⟨fun R => (h3 R Filter.univ_mem).mono fun z hz t _ => (hz t).1,
      fun {N} hN => (h3 0 hN).mono fun z hz t _ => (hz t).2⟩,
        isEnd_of_near h (tendsto_atTop.2 fun R =>
          (h3 R Filter.univ_mem).mono fun z hz => (hz 1).1.le)
            fun W hW => (h2 W hW).mono fun z hz => hz 1⟩
  refine ⟨fun z => U (1, z), ⟨hu1, hu2, hu3, hU.comp (contMDiffOn_const.prodMk contMDiffOn_id)
    fun z hz => ⟨mem_univ _, hz⟩, fun p hp => ?_⟩, ?_, fun p hp => ⟨(hU1 p hp).1,
      fun σ C m h => (hE p hp σ C m h).2⟩⟩
  · obtain ⟨σ, C, m, h, h'⟩ := hue p hp
    exact ⟨σ, C, m, (hE p hp σ C m h).2, h'⟩
  · exact .of_homotopy hα hu (hU.continuousOn.mono (prod_mono (subset_univ _) subset_rfl))
      (fun z _ => ⟨hU0 z, rfl⟩) hE

end RefinedNotions
