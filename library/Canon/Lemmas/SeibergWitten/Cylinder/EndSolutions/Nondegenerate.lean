/-
Conjugations which are one off a compact set carry monopoles to monopoles and non-degenerate ones
to non-degenerate ones.
-/
import Canon.Lemmas.Manifold.FrameDerivLocal
import Canon.Lemmas.Manifold.FrameVolumeFinite
import Canon.Lemmas.SeibergWitten.Cylinder.ConjugationFlow
import Canon.Lemmas.SeibergWitten.Cylinder.EndSolutions.CountableFields

/-!
# Conjugations trivial off a compact set

A conjugation which is one off a compact set has bounded derivatives and moves a configuration
only on a compact set.  So it carries monopoles to monopoles, and the jets of the kernel of the
linearised operator to jets of the kernel, injectively.  With the countably many representatives
of the end fields, non-degeneracy of the monopoles of all end fields is a countable condition.

## Main results

* `SeibergWitten.Cylinder.IsEndMonopole.conjugate_of_eq_one`: monopoles go over by conjugations
  which are one off a compact set.
* `SeibergWitten.Cylinder.eq_zero_of_conjugation`: injectivity of the linearised operator goes
  over as well.
* `SeibergWitten.Cylinder.exists_countable_nondegenerate`: non-degeneracy for countably many
  fields is non-degeneracy for all.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Filter Quaternion Manifold MeasureTheory Module

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u v : (x : M) → TangentSpace I x} {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
  {R f : M → C₇} {g : M → ℍ[ℝ]}

/-- A monopole is carried to a monopole by a conjugation which is one off a compact set. -/
theorem IsEndMonopole.conjugate_of_eq_one (hf : IsEndMonopole he u η R f)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x ⬝ᵥ direction he u x = 1)
    (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g) (hg1 : ∀ x, normSq (g x) = 1)
    (h : ∀ x, imQ (direction he v x) = star (g x) * imQ (direction he u x) * g x)
    {L : Set M} (hL : IsCompact L) (hgL : ∀ x ∉ L, g x = 1) :
    IsEndMonopole he v η R
      fun x => ((f x).1 * g x, (f x).2 + conjugationForm he u g x) := by
  have := isLocallyFiniteMeasure_frameVolume he
  set p := ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)
  set q := ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)
  set f' : M → C₇ := fun x => ((f x).1 * g x, (f x).2 + conjugationForm he u g x) with hf'
  have h1 : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => (f x).1 * g x :=
    contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (p.contMDiff.comp hf.contMDiff) hg
  have h2 : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ fun x => (f x).2 + conjugationForm he u g x :=
    (q.contMDiff.comp hf.contMDiff).add (contMDiff_conjugationForm hdir hg)
  have hs : ContMDiff I 𝓘(ℝ, C₇) ∞ f' := h1.prodMk_space h2
  have hd : ∀ {w : M → C₇}, ContMDiff I 𝓘(ℝ, C₇) ∞ w → ∀ i,
      Continuous fun x => frameDeriv e i w x := fun hw i =>
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hw).continuous
  have hev : ∀ x ∉ L, f' =ᶠ[𝓝 x] f := fun x hx => by
    filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hx] with y hy
    have h0 : ∀ i, frameDeriv e i g y = 0 := fun i =>
      frameDeriv_eq_zero_of_eqOn hL.isClosed.isOpen_compl (fun z hz => hgL z hz) hy i
    have hθ : conjugationForm he u g y = 0 := by
      funext i
      simp [conjugationForm, mulFrameVec, h0, imVec, dotProduct, Fin.sum_univ_three]
    simp [hf', hgL y hy, hθ]
  refine ⟨hs, fun x => ?_, ?_, fun i => ?_⟩
  · have hj : (f' x, fun i => frameDeriv e i f' x) =
        conjugationJet he u g x (f x, fun i => frameDeriv e i f x) := by
      refine Prod.ext rfl (funext fun i => Prod.ext ?_ ?_)
      · refine ((frameDeriv_clm_apply e i p (hs.mdifferentiableAt (by simp))).symm).trans ?_
        show frameDeriv e i (fun y => (f y).1 * g y) x = _
        rw [frameDeriv_fun_mul e i (p := fun y => (f y).1)
          ((p.contMDiff.comp hf.contMDiff).mdifferentiableAt (by simp))
          (hg.mdifferentiableAt (by simp))]
        rw [add_comm]
        show frameDeriv e i (fun y => p (f y)) x * _ + _ = _
        rw [frameDeriv_clm_apply e i p (hf.contMDiff.mdifferentiableAt (by simp))]
        rfl
      · refine ((frameDeriv_clm_apply e i q (hs.mdifferentiableAt (by simp))).symm).trans ?_
        show frameDeriv e i (fun y => q (f y) + conjugationForm he u g y) x = _
        rw [frameDeriv_fun_add e i (f := fun y => q (f y))
          ((q.contMDiff.comp hf.contMDiff).mdifferentiableAt (by simp))
          ((contMDiff_conjugationForm hdir hg).mdifferentiableAt (by simp))]
        show frameDeriv e i (fun y => q (f y)) x + _ = _
        rw [frameDeriv_clm_apply e i q (hf.contMDiff.mdifferentiableAt (by simp))]
        rfl
    rw [hj, seibergWittenAt_conjugationJet hdir hn hg hg1 h η x, hf.equation x]
    simp
  · have hc : HasCompactSupport fun x => f' x - f x := HasCompactSupport.intro hL fun x hx => by
      rw [(hev x hx).eq_of_nhds, sub_self]
    exact (memLp_congr_ae (ae_of_all _ fun x => (sub_add_sub_cancel _ _ _).symm)).2
      (((hs.continuous.sub hf.contMDiff.continuous).memLp_of_hasCompactSupport hc).add hf.memLp_sub)
  · have hc : HasCompactSupport fun x => frameDeriv e i f' x - frameDeriv e i f x :=
      HasCompactSupport.intro hL fun x hx => by
        simp only [frameDeriv, (hev x hx).mfderiv_eq]
        exact sub_self _
    exact (memLp_congr_ae (ae_of_all _ fun x => (sub_add_sub_cancel _ _ _).symm)).2
      ((((hd hs i).sub (hd hf.contMDiff i)).memLp_of_hasCompactSupport hc).add
        (hf.memLp_frameDeriv_sub i))

/-- **Injectivity goes over**: if a conjugation with bounded derivatives carries `(u, f)` to
`(v, f')` and the linearised operator at the second is injective on jets, so it is at the
first. -/
theorem eq_zero_of_conjugation [SigmaCompactSpace M]
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x ⬝ᵥ direction he u x = 1)
    (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g) (hg1 : ∀ x, normSq (g x) = 1) {B : ℝ}
    (hB : ∀ j x, ‖frameDeriv e j g x‖ ≤ B)
    (h : ∀ x, imQ (direction he v x) = star (g x) * imQ (direction he u x) * g x)
    (hinj : ∀ J : ↥(frameSobolevJets V₈ he), (∀ᵐ x ∂frameVolume e, linearizationSymbol he v x
      ((f x).1 * g x) ((f x).2 + conjugationForm he u g x) (J.1 x) = 0) → J = 0)
    (J : ↥(frameSobolevJets V₈ he))
    (hJ : ∀ᵐ x ∂frameVolume e, linearizationSymbol he u x (f x).1 (f x).2 (J.1 x) = 0) :
    J = 0 := by
  obtain ⟨_, V, -, hV, -⟩ := exists_spinorMul_equivs (he := he) hg hg1 hB
  refine V.map_eq_zero_iff.1 (hinj (V J) ?_)
  filter_upwards [hV J, hJ] with x hx hx0
  rw [hx, linearizationSymbol_conjugation hdir hn hg hg1 h, hx0]
  simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M] in
/-- A map which is one off a compact set has bounded derivatives along the frame. -/
theorem exists_bound_frameDeriv_of_eq_one (he : IsLocalFrameOn I E ∞ e univ)
    (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g) {L : Set M} (hL : IsCompact L) (hgL : ∀ x ∉ L, g x = 1) :
    ∃ B : ℝ, ∀ j x, ‖frameDeriv e j g x‖ ≤ B := by
  have hc : ∀ j, HasCompactSupport fun x => frameDeriv e j g x := fun j =>
    HasCompactSupport.intro hL fun x hx =>
      frameDeriv_eq_zero_of_eqOn hL.isClosed.isOpen_compl (fun z hz => hgL z hz) hx j
  choose B hB using fun j => (hc j).exists_bound_of_continuous
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he j) hg).continuous
  refine ⟨Finset.univ.sup' Finset.univ_nonempty B, fun j x => ?_⟩
  exact (hB j x).trans (Finset.le_sup' B (Finset.mem_univ j))

/-- **Non-degeneracy of all end monopoles is a countable condition.** -/
theorem exists_countable_nondegenerate [SigmaCompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (u₀ : (x : M) → TangentSpace I x) {τ : M → ℝ}
    (hτ : Continuous τ) (hτc : ∀ T, IsCompact {x | τ x ≤ T}) :
    ∃ S : Set ((x : M) → TangentSpace I x), S.Countable ∧ (∀ v ∈ S, IsEndField he u₀ v) ∧
      ∀ (R : M → C₇) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ),
        (∀ v ∈ S, ∀ f, IsEndMonopole he v η R f → ∀ J : ↥(frameSobolevJets V₈ he),
          (∀ᵐ x ∂frameVolume e, linearizationSymbol he v x (f x).1 (f x).2 (J.1 x) = 0) →
            J = 0) →
        ∀ u f, IsEndField he u₀ u → IsEndMonopole he u η R f →
          ∀ J : ↥(frameSobolevJets V₈ he),
            (∀ᵐ x ∂frameVolume e, linearizationSymbol he u x (f x).1 (f x).2 (J.1 x) = 0) →
              J = 0 := by
  obtain ⟨S, hSc, hSF, hS⟩ := exists_countable_endFields he u₀ hτ hτc
  refine ⟨S, hSc, hSF, fun R η hreg u f hu hf J hJ => ?_⟩
  obtain ⟨v, hvS, m, g, hg, hg1, hgc, hgo⟩ := hS u hu
  have hdir := contMDiff_direction he u hu.contMDiff hu.ne_zero
  have hn := fun x => dotProduct_direction_self he u (hu.ne_zero x)
  have hgL : ∀ x ∉ {x | τ x ≤ (m : ℝ)}, g x = 1 := fun x hx => (hgo x (not_le.1 hx)).1
  obtain ⟨B, hB⟩ := exists_bound_frameDeriv_of_eq_one he hg (hτc m) hgL
  have hm := hf.conjugate_of_eq_one hdir hn hg hg1 hgc (hτc m) hgL
  exact eq_zero_of_conjugation (v := v) (f := f) hdir hn hg hg1 hB hgc
    (fun K hK => hreg v hvS _ hm K hK) J hJ

end SeibergWitten.Cylinder

end
