/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Lead.SwapChartDefs
import Canon.Lemmas.QuantumTrace.SideChart

/-!
# Transversality in the plane coordinates of a smooth triangle

A surface with a smooth ideal triangulation with one face, whose three sides are three different
edges, carries global plane coordinates, in which the side `0` of the face is a piece of the line
where the second coordinate, the *depth*, vanishes.  An arc which ends on that side and is
transversal to the boundary there enters the triangle with a positive speed: its depth, read
from the end, has a positive derivative at the end.

## Main statements

* `Skein.IsTransverseEnd.exists_hasDerivWithinAt_plane`: the depth of a transversal arc has a
  positive derivative at its end.
-/

open scoped Manifold ContDiff Topology
open Set Surface

noncomputable section

namespace Skein

open KRel (fromEnd)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*}

/-- **Transversality in plane coordinates.**  Let `pl` be the smooth plane coordinates of a smooth
triangle, and let the arc `γ`, read on `[0, 1]`, have its end `e` on the side `0` of the face and
be transversal to the boundary there.  Then the depth of the arc, the second plane coordinate
read from the end, has a positive derivative at the end. -/
theorem IsTransverseEnd.exists_hasDerivWithinAt_plane [Subsingleton F]
    {o : Manifold.Orientation (𝓡∂ 2) S} {lam : Surface.IdealTriangulation S F E}
    (h : lam.IsSmooth (𝓡∂ 2) o) (f : F) (hf : Function.Injective (lam.side f))
    {pl : S → EuclideanSpace ℝ (Fin 2)}
    (hpl : ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ pl)
    (hplx : ∀ x : idealTriangle, pl (lam.faceMap f x) = triangleToPlane x)
    {γ : ℝ → S} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ (Icc 0 1)) {e : Bool}
    (hside : γ (endParam e) ∈ lam.edgeSet (lam.side f 0))
    (ht : IsTransverseEnd γ (endParam e)) :
    ∃ d : ℝ, 0 < d ∧ HasDerivWithinAt (fun s => pl (γ (fromEnd e s)) 1) d (Icc 0 1) 0 := by
  obtain ⟨_, hg⟩ := h
  obtain ⟨g, hgf, hgsm, -⟩ := hg f
  obtain ⟨U, hU, φ, hφ, hbd, d₀, hd₀, hder⟩ := ht
  have hsurj := (lam.isHomeomorph_faceMap_of_injective f hf).surjective
  set T : Set (EuclideanSpace ℝ (Fin 2)) := planeToTriangle ⁻¹' idealTriangle with hT
  -- the plane coordinates invert the parametrisation of the face
  have hplT : ∀ z, pl z ∈ T := fun z => by
    obtain ⟨x, rfl⟩ := hsurj z
    rw [hplx, hT, mem_preimage, planeToTriangle_triangleToPlane x.2]
    exact x.2
  have hgpl : ∀ z, g (pl z) = z := fun z => by
    obtain ⟨x, rfl⟩ := hsurj z
    rw [hgf _ (hplT _)]
    congr 1
    exact Subtype.ext ((congrArg planeToTriangle (hplx x)).trans
      (planeToTriangle_triangleToPlane x.2))
  have hdepth : ∀ z, 0 ≤ pl z 1 := fun z => by
    obtain ⟨x, rfl⟩ := hsurj z
    rw [hplx]
    exact idealTriangle_nonneg x.2 2
  -- the point of the end: its depth vanishes and it is not a vertex
  set t₀ : ℝ := endParam e with ht₀
  have ht₀mem : t₀ ∈ Icc (0 : ℝ) 1 := by cases e <;> simp [ht₀, endParam]
  obtain ⟨f', l, x₀, hl, hx₀, hx₀e⟩ := hside
  obtain rfl := Subsingleton.elim f f'
  obtain rfl := hf hl
  have hx₀' : (x₀ : Fin 3 → ℝ) 2 = 0 := hx₀
  set p₀ := pl (γ t₀) with hp₀
  have hp₀x : p₀ = triangleToPlane x₀ := by rw [hp₀, ← hx₀e, hplx]
  have hp₀1 : p₀ 1 = 0 := by rw [hp₀x]; exact hx₀'
  obtain ⟨hnn, hsum, hne⟩ := mem_idealTriangle_iff.1 x₀.2
  have ha0 : 0 < p₀ 0 := by
    rw [hp₀x, triangleToPlane_apply_zero]
    refine lt_of_le_of_ne (hnn 1) fun h1 => hne 0 ?_
    linarith
  have ha1 : p₀ 0 < 1 := by
    rw [hp₀x, triangleToPlane_apply_zero]
    refine lt_of_le_of_ne ?_ (hne 1)
    linarith [hnn 0]
  -- the derivative of the arc in plane coordinates
  have hplγ : ContDiffOn ℝ ∞ (pl ∘ γ) (Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.1 (hpl.comp_contMDiffOn hγ)
  obtain ⟨v, hv⟩ : ∃ v, HasDerivWithinAt (pl ∘ γ) v (Icc 0 1) t₀ :=
    ⟨_, ((hplγ.differentiableOn (by simp)) t₀ ht₀mem).hasDerivWithinAt⟩
  -- the function `φ` read in plane coordinates
  have hgp₀ : g p₀ = γ t₀ := hgpl _
  have hψ : DifferentiableWithinAt ℝ (φ ∘ g) T p₀ := by
    have h1 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ) ∞ φ (g p₀) := by
      rw [hgp₀]
      exact (hφ _ (mem_of_mem_nhds hU)).contMDiffAt hU
    have h2 := h1.comp_contMDiffWithinAt p₀ (hgsm p₀ (hplT _))
    exact (contMDiffWithinAt_iff_contDiffWithinAt.1 h2).differentiableWithinAt (by simp)
  set L := fderivWithin ℝ (φ ∘ g) T p₀ with hL
  have hLd : HasFDerivWithinAt (φ ∘ g) L T p₀ := hψ.hasFDerivWithinAt
  -- the chain rule along the arc
  have hchain : d₀ = L v := by
    have h1 : HasDerivWithinAt ((φ ∘ g) ∘ (pl ∘ γ)) (L v) (Icc 0 1) t₀ :=
      hLd.comp_hasDerivWithinAt t₀ hv (fun t _ => hplT _)
    have h2 : (φ ∘ g) ∘ (pl ∘ γ) = φ ∘ γ := by
      funext t
      simp only [Function.comp_apply, hgpl]
    rw [h2] at h1
    exact (uniqueDiffOn_Icc zero_lt_one t₀ ht₀mem).eq_deriv _ hder h1
  -- the derivative in the direction of the side vanishes
  have hside0 : L (EuclideanSpace.single 0 1) = 0 := by
    set c : ℝ → EuclideanSpace ℝ (Fin 2) := fun s => p₀ + s • EuclideanSpace.single 0 (1 : ℝ)
      with hc
    have hc0 : c 0 = p₀ := by simp [hc]
    have hcd : HasDerivAt c (EuclideanSpace.single 0 (1 : ℝ)) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))).const_add p₀
      rw [one_smul] at this
      exact this
    have hN : Ioo (-p₀ 0) (1 - p₀ 0) ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) (by linarith)
    have hcT : MapsTo c (Ioo (-p₀ 0) (1 - p₀ 0)) T := by
      intro s hs
      have e0 : c s 0 = p₀ 0 + s := by simp [hc]
      have e1 : c s 1 = 0 := by simp [hc, hp₀1]
      rw [hT, mem_preimage, mem_idealTriangle_iff]
      refine ⟨fun i => ?_, ?_, fun i => ?_⟩
      · fin_cases i <;> simp [planeToTriangle, e0, e1] <;> linarith [hs.1, hs.2]
      · simp [planeToTriangle, e0, e1]
      · fin_cases i <;> simp [planeToTriangle, e0, e1] <;> linarith [hs.1, hs.2]
    have h1 : HasDerivAt ((φ ∘ g) ∘ c) (L (EuclideanSpace.single 0 1)) 0 := by
      have h2 : HasDerivWithinAt ((φ ∘ g) ∘ c) (L (EuclideanSpace.single 0 1))
          (Ioo (-p₀ 0) (1 - p₀ 0)) 0 := by
        have := (hc0 ▸ hLd : HasFDerivWithinAt (φ ∘ g) L T (c 0))
        exact this.comp_hasDerivWithinAt 0 hcd.hasDerivWithinAt hcT
      exact h2.hasDerivAt hN
    have hzero : (φ ∘ g) ∘ c =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
      have hcont : Filter.Tendsto (g ∘ c) (𝓝 0) (𝓝 (γ t₀)) := by
        have h3 : Filter.Tendsto c (𝓝 0) (𝓝[T] p₀) := by
          rw [← hc0]
          exact tendsto_nhdsWithin_iff.2 ⟨hcd.continuousAt, Filter.mem_of_superset hN hcT⟩
        rw [← hgp₀]
        exact ((hgsm p₀ (hplT _)).continuousWithinAt).tendsto.comp h3
      filter_upwards [hcont hU, hN] with s hsU hsN
      have hmem : g (c s) ∈ (𝓡∂ 2).boundary S := by
        rw [hgf _ (hcT hsN)]
        refine Surface.IdealTriangulation.edgeSet_subset_boundary ?_
          (lam.faceMap_mem_edgeSet (k := 0) ?_)
        · exact ⟨(f, 0), rfl, fun p hp => by
            obtain ⟨f', k⟩ := p
            obtain rfl := Subsingleton.elim f f'
            exact Prod.ext rfl (hf hp)⟩
        · simp [planeToTriangle, hc, hp₀1]
      have : g (c s) ∈ {z ∈ U | φ z = 0} := hbd ▸ ⟨hmem, hsU⟩
      exact this.2
    exact h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero)
  -- hence the depth of the arc has a nonzero derivative
  have hv1 : v 1 ≠ 0 := by
    intro hv1
    have hv' : v = v 0 • EuclideanSpace.single 0 (1 : ℝ) := by
      ext i
      fin_cases i <;> simp [hv1]
    apply hd₀
    rw [hchain, hv', map_smul, hside0, smul_zero]
  -- the arc read from its end
  obtain ⟨σ, hσ, hσd⟩ : ∃ σ : ℝ, σ ≠ 0 ∧ HasDerivAt (fromEnd e) σ 0 := by
    cases e
    · exact ⟨1, one_ne_zero, hasDerivAt_id 0⟩
    · exact ⟨-1, by norm_num, (hasDerivAt_id (0 : ℝ)).const_sub 1⟩
  have hq : HasDerivWithinAt (fun s => pl (γ (fromEnd e s))) (σ • v) (Icc 0 1) 0 := by
    have hv' : HasDerivWithinAt (pl ∘ γ) v (Icc 0 1) (fromEnd e 0) := by
      rw [KRel.fromEnd_zero]
      exact hv
    exact hv'.scomp 0 hσd.hasDerivWithinAt (fun s hs => KRel.fromEnd_mem_Icc e hs)
  have hD : HasDerivWithinAt (fun s => pl (γ (fromEnd e s)) 1) (σ * v 1) (Icc 0 1) 0 := by
    have := (EuclideanSpace.proj (1 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt 0 hq
    exact this
  refine ⟨σ * v 1, lt_of_le_of_ne ?_ (mul_ne_zero hσ hv1).symm, hD⟩
  -- the depth is not negative and vanishes at the end
  have hD0 : pl (γ (fromEnd e 0)) 1 = 0 := by
    rw [KRel.fromEnd_zero]
    exact hp₀1
  have hslope := (hasDerivWithinAt_iff_tendsto_slope'
    (show (0 : ℝ) ∉ Ioc (0 : ℝ) 1 from fun h => lt_irrefl _ h.1)).1 (hD.mono Ioc_subset_Icc_self)
  rw [nhdsWithin_Ioc_eq_nhdsGT zero_lt_one] at hslope
  refine ge_of_tendsto hslope ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [slope_def_field, hD0, sub_zero, sub_zero]
  exact div_nonneg (hdepth _) (le_of_lt hs)

end Skein
