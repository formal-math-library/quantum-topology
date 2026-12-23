/-
A germ of a map of space made a translation.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.RibbonGraph.SpaceFrame
import Canon.Lemmas.Surface.PlaneIsotopy

/-!
# A germ made a translation

A smooth germ of a map of space which keeps the orientation becomes a translation after a
diffeomorphism of space that keeps the orientation and fixes the points outside a given
neighbourhood of the value.

## Main results

* `RibbonGraphB.exists_straighten_germ`.
-/

open Set Filter Function
open scoped ContDiff Manifold Topology

noncomputable section

namespace RibbonGraphB

/-- A map of space which preserves the orientation has a differential with positive
determinant. -/
theorem det_fderiv_pos_of_preservesAt {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {p : ℝ × ℝ × ℝ}
    (h : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) f p) :
    0 < LinearMap.det (fderiv ℝ f p : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) := by
  obtain ⟨A, hA, hAo⟩ := h
  let A' : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ × ℝ := A
  have e : (fderiv ℝ f p : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) = A'.toLinearMap :=
    LinearMap.ext fun v => ((hA v).trans (by rw [mfderiv_eq_fderiv]; rfl)).symm
  rw [e]
  exact (Manifold.Orientation.PreservesAt.reindex_map_eq_self_iff (V := ℝ × ℝ × ℝ) A' A'.finrank_eq
    spaceOrientation).1 hAo

/-- **A germ made a translation.** -/
theorem exists_straighten_germ {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {V : Set (ℝ × ℝ × ℝ)}
    {p : ℝ × ℝ × ℝ} (hV : IsOpen V) (hp : p ∈ V) (hf : ContDiffOn ℝ ∞ f V)
    (hdet : 0 < LinearMap.det (fderiv ℝ f p : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ))
    {O : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O) (hpO : f p ∈ O) :
    ∃ K : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, Manifold.IsSupportedFamily O K ∧
      ∀ᶠ x in 𝓝 p, K 1 (f x) = f p + (x - p) := by
  set q := f p with hq
  set T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun y => p + (y - q) with hT
  have hTd : ContDiff ℝ ∞ T := contDiff_const.add (contDiff_id.sub contDiff_const)
  have hTq : T q = p := by simp [hT]
  set L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ := fderiv ℝ f p with hL
  obtain ⟨A, hA, hAs, hA0, hA1⟩ := Surface.Plane.exists_linear_family L hdet
  set σ : ℝ → ℝ := Real.smoothTransition with hσ
  have hσc : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  set m : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun y => f (T y) - q - L (y - q) with hm
  set g : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun s y => q + A (1 - σ s) (y - q) + σ s • m y with hg
  set W : Set (ℝ × ℝ × ℝ) := T ⁻¹' V with hW
  have hWo : IsOpen W := hV.preimage hTd.continuous
  have hqW : q ∈ W := by rw [hW, mem_preimage, hTq]; exact hp
  have hmq : m q = 0 := by simp [hm, hTq, ← hq]
  have hgc : ContDiffOn ℝ ∞ (uncurry g) (univ ×ˢ W) := by
    have h1 : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ × ℝ × ℝ => f (T x.2)) (univ ×ˢ W) :=
      hf.comp (hTd.comp contDiff_snd).contDiffOn fun x hx => hx.2
    have h2 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ × ℝ => A (1 - σ x.1) (x.2 - q) :=
      hAs.comp ((contDiff_const.sub (hσc.comp contDiff_fst)).prodMk
        (contDiff_snd.sub contDiff_const))
    have h3 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ × ℝ => L (x.2 - q) :=
      L.contDiff.comp (contDiff_snd.sub contDiff_const)
    exact (contDiffOn_const.add h2.contDiffOn).add
      ((hσc.comp contDiff_fst).contDiffOn.smul ((h1.sub contDiffOn_const).sub h3.contDiffOn))
  have hgd : ∀ s, HasFDerivAt (g s) (A (1 - σ s)) q := fun s => by
    have hfd : HasFDerivAt f L p :=
      ((hf.contDiffAt (hV.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    have hTd' : HasFDerivAt T (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) q :=
      ((hasFDerivAt_id q).sub_const q).const_add p
    have h1 : HasFDerivAt (fun y => f (T y)) L q := by
      have := (hTq ▸ hfd : HasFDerivAt f L (T q)).comp q hTd'
      simpa [Function.comp_def] using this
    have h2 : HasFDerivAt (fun y => L (y - q)) L q := by
      simp only [map_sub]
      exact L.hasFDerivAt.sub_const _
    have h3 : HasFDerivAt (fun y => A (1 - σ s) (y - q)) (A (1 - σ s)) q := by
      simp only [map_sub]
      exact (A (1 - σ s)).hasFDerivAt.sub_const _
    have h4 := ((h3.const_add q).add (((h1.sub_const q).sub h2).const_smul (σ s)))
    rw [sub_self, smul_zero, add_zero] at h4
    exact h4
  obtain ⟨Θ, τ, hΘ, -, -, -, hτ, -, hev⟩ := Manifold.exists_supportedFamily_extending
    (isCompact_singleton (x := q)) hWo (singleton_subset_iff.2 hqW) hgc
    (fun y _ => by simp [hg, hσ, Real.smoothTransition.zero, hA1]) hO isOpen_empty
    (fun s y hy => hy.1.elim) (fun _ _ => injOn_singleton _ _)
    (fun s _ y hy => by
      obtain rfl : y = q := hy
      rw [(hgd s).fderiv]
      exact ((A (1 - σ s)).toContinuousLinearEquivOfDetNeZero (hA _).ne').bijective)
    (fun s _ y hy => Or.inl (by
      obtain rfl : y = q := hy
      simpa [hg, hmq] using hpO))
  obtain ⟨K, hK, hinv⟩ := hΘ.exists_inverse
  refine ⟨K, hK, ?_⟩
  rw [nhdsSet_singleton] at hev
  have hc : Tendsto (fun x => q + (x - p)) (𝓝 p) (𝓝 q) := by
    have : Continuous fun x : ℝ × ℝ × ℝ => q + (x - p) := by fun_prop
    simpa using this.tendsto p
  filter_upwards [hc.eventually hev] with x hx
  have e : Θ 1 (q + (x - p)) = f x := by
    rw [hx 1, hτ]
    simp [hg, hσ, Real.smoothTransition.one, hA0, hm, hT]
  rw [← e, (hinv 1 _).1]

end RibbonGraphB

end
