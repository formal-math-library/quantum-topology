import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Atlas
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Smoothable

/-!
# A smooth product over a compact part of a surface

Over a compact set of a surface without boundary, a product neighbourhood in a 3-manifold has a
smooth structure in which the height is a submersion: charts of the surface near the compact set
are made compatible and multiplied with the line.

## Main results

* `Canon.exists_smooth_product`.
-/

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X : Type*} [TopologicalSpace X]

variable {M : Type*} [TopologicalSpace M]

/-- Over a compact part of a surface, a product neighbourhood in a 3-manifold contains an open set
around that part with a smooth structure in which the height is smooth and regular. -/
theorem exists_smooth_product [T2Space X] [LocallyCompactSpace X] (hX : HasPlaneCharts X)
    {c : X × Ioo (-1 : ℝ) 1 → M} (hc : IsOpenEmbedding c) {τ : M → ℝ}
    (hτ : ∀ p, τ (c p) = p.2) {K : Set X} (hK : IsCompact K) :
    ∃ (P : Opens M) (_ : ChartedSpace E3 P), IsManifold (𝓡 3) ∞ P ∧
      c '' (K ×ˢ univ) ⊆ P ∧ (P : Set M) ⊆ range c ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun z : P => τ z) ∧
      ∀ z : P, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z : P => τ z) z ≠ 0 := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, -⟩
  · obtain ⟨cs, hmfd, -⟩ := Smoothing.exists_isManifold_of_charts (W := (⊥ : Opens M)) ∅
      (fun x hx => absurd hx (notMem_empty x)) (fun e he => absurd he (notMem_empty e))
    exact ⟨⊥, cs, hmfd, by simp, fun x hx => absurd hx (notMem_empty x),
      fun z => absurd z.2 (notMem_empty _), fun z => absurd z.2 (notMem_empty _)⟩
  obtain ⟨𝒜, h𝒜, hKA⟩ := exists_isSmoothFamily_of_isCompact hX hK
  obtain ⟨L⟩ : Nonempty ((ℂ × ℝ) ≃L[ℝ] E3) := ⟨ContinuousLinearEquiv.ofFinrankEq (by simp)⟩
  have : Nonempty (X × Ioo (-1 : ℝ) 1) := ⟨(x₀, ⟨0, by simp⟩)⟩
  have : Nonempty (Ioo (-1 : ℝ) 1) := ⟨⟨0, by simp⟩⟩
  let v : OpenPartialHomeomorph (Ioo (-1 : ℝ) 1) ℝ :=
    isOpen_Ioo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _
  let E : OpenPartialHomeomorph X ℂ → OpenPartialHomeomorph M E3 := fun χ =>
    ((hc.toOpenPartialHomeomorph c).symm.trans (χ.prod v)).trans
      L.toHomeomorph.toOpenPartialHomeomorph
  have hinv : ∀ p, (hc.toOpenPartialHomeomorph c).symm (c p) = p :=
    fun p => hc.toOpenPartialHomeomorph_left_inv c
  have hE : ∀ χ p, E χ (c p) = L (χ p.1, (p.2 : ℝ)) := fun χ p => by simp [E, v, hinv]
  have hEs : ∀ χ p, c p ∈ (E χ).source ↔ p.1 ∈ χ.source := fun χ p => by simp [E, v, hinv]
  have hEc : ∀ χ {z}, z ∈ (E χ).source → ∃ p, c p = z := fun χ z hz => by
    simp [E] at hz
    obtain ⟨⟨a, b, h, e⟩, -⟩ := hz
    exact ⟨(a, ⟨b, h⟩), e⟩
  let Q : Opens M := ⟨⋃ χ ∈ 𝒜, (E χ).source, isOpen_biUnion fun χ _ => (E χ).open_source⟩
  obtain ⟨cs, hmfd, hLD⟩ := Smoothing.exists_isManifold_of_charts (W := Q) (E '' 𝒜)
    (fun z hz => by
      obtain ⟨χ, hχ, hz⟩ := mem_iUnion₂.1 (show z ∈ ⋃ χ ∈ 𝒜, (E χ).source from hz)
      exact ⟨_, mem_image_of_mem E hχ, hz⟩) (by
    rintro _ ⟨χ, hχ, rfl⟩ _ ⟨χ', hχ', rfl⟩ y hy hy'
    rw [contMDiffAt_iff_contDiffAt]
    have hys : (E χ).symm y ∈ (E χ).source := (E χ).map_target hy
    obtain ⟨p, hp⟩ := hEc χ hys
    rw [← hp, hEs] at hys hy'
    have hy0 : L.symm y = (χ p.1, (p.2 : ℝ)) := by
      rw [L.symm_apply_eq, ← hE, hp, (E χ).right_inv hy]
    have hsmooth : ContDiffAt ℝ ∞ (fun y => L (χ' (χ.symm (L.symm y).1), (L.symm y).2)) y := by
      refine L.contDiff.contDiffAt.comp y (ContDiffAt.prodMk ?_
        ((contDiff_snd.comp L.symm.contDiff).contDiffAt))
      have h := (h𝒜 χ' hχ' p.1 hy' χ hχ hys).contDiffAt
      rw [show χ p.1 = (L.symm y).1 by rw [hy0]] at h
      have hf : ContDiffAt ℝ ∞ (fun y : E3 => (L.symm y).1) y :=
        (contDiff_fst.comp L.symm.contDiff).contDiffAt
      exact ContDiffAt.comp y (g := (χ' ∘ χ.symm)) h hf
    refine hsmooth.congr_of_eventuallyEq ?_
    filter_upwards [(E χ).open_target.mem_nhds hy] with w hw
    obtain ⟨q, hq⟩ := hEc χ ((E χ).map_target hw)
    have hqs : q.1 ∈ χ.source := (hEs χ q).1 (hq ▸ (E χ).map_target hw)
    have hw0 : L.symm w = (χ q.1, (q.2 : ℝ)) := by
      rw [L.symm_apply_eq, ← hE, hq, (E χ).right_inv hw]
    simp only [Function.comp_apply, ← hq, hE, hw0, χ.left_inv hqs])
  have hev : ∀ z : Q, ∃ χ ∈ 𝒜, (z : M) ∈ (E χ).source ∧
      (fun w : Q => τ w) =ᶠ[𝓝 z] fun w : Q => (L.symm (E χ w)).2 := fun z => by
    obtain ⟨χ, hχ, hz⟩ := mem_iUnion₂.1 (show (z : M) ∈ ⋃ χ ∈ 𝒜, (E χ).source from z.2)
    refine ⟨χ, hχ, hz, ?_⟩
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      ((E χ).open_source.mem_nhds hz)] with w hw
    obtain ⟨p, hp⟩ := hEc χ (show (w : M) ∈ (E χ).source from hw)
    rw [← hp, hτ, hE, L.symm_apply_apply]
  let f : E3 →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℂ ℝ).comp (L.symm : E3 →L[ℝ] ℂ × ℝ)
  refine ⟨Q, cs, hmfd, ?_, fun z hz => ?_, fun z => ?_, fun z hd => ?_⟩
  · rintro _ ⟨p, ⟨hp, -⟩, rfl⟩
    obtain ⟨χ, hχ, hpχ⟩ := hKA _ hp
    exact mem_iUnion₂.2 ⟨χ, hχ, (hEs χ p).2 hpχ⟩
  · obtain ⟨χ, -, hz⟩ := mem_iUnion₂.1 (show z ∈ ⋃ χ ∈ 𝒜, (E χ).source from hz)
    exact hEc χ hz
  · obtain ⟨χ, hχ, hz, he⟩ := hev z
    exact (f.contDiff.contDiffAt.comp_contMDiffAt
      (hLD z _ (mem_image_of_mem E hχ) hz).contMDiffAt).congr_of_eventuallyEq he
  · obtain ⟨χ, hχ, hz, he⟩ := hev z
    have hld := hLD z _ (mem_image_of_mem E hχ) hz
    have hcomp : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun w : Q => τ w) z =
        f.comp (mfderiv (𝓡 3) (𝓡 3) (fun w : Q => E χ w) z) := by
      rw [he.mfderiv_eq]
      exact (f.hasMFDerivAt.comp z (hld.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    let A := hld.mfderivToContinuousLinearEquiv (by simp)
    have h1 : (0 : ℝ) = f (mfderiv (𝓡 3) (𝓡 3) (fun w : Q => E χ w) z (A.symm (L (0, 1)))) :=
      DFunLike.congr_fun (hd.symm.trans hcomp) (A.symm (L (0, 1)))
    rw [show mfderiv (𝓡 3) (𝓡 3) (fun w : Q => E χ w) z (A.symm (L (0, 1))) = L (0, 1) from
        A.apply_symm_apply _] at h1
    simp [f] at h1

end Canon

end
