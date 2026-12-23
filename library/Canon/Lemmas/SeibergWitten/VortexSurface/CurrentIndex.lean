/-
The index of the currents between orbit sets of flat data.
-/
import Canon.Lemmas.SeibergWitten.VortexPosition.CurrentDirection

/-!
# The currents of flat data

The contact form `α'` of flat data has the short closed orbits of the contact form `α`. So each
current for `α'` between short orbit sets has an index with the indices of the closed orbits for
`α`.

## Main results

* `SeibergWitten.VortexSurface.IsFlatPath.exists_hasTamedIndex`: the index.
* `SeibergWitten.VortexSurface.IsFlatPath.isOrbitSet_of_isBrokenLimit`: the orbit sets between the
  levels of a broken limit.
-/

open EmbeddedContact EmbeddedContact.Flat Manifold Manifold3 MonopoleFloer Set
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {P : DataPath Y}
  {o : Manifold.Orientation (𝓡 3) Y} {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {v : Y → Fin 3 → ℝ} {L : ℝ} {ι : Type*} {T : ι → LinearTube (P.frame 0)}

/-- **The currents of flat data** have an index. -/
theorem IsFlatPath.exists_hasTamedIndex (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    {J : (x : Y) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
    (hJ : IsCompatibleStructure α J) (hP : IsFlatPath P o α α' v L T) {p m : Set Y →₀ ℕ}
    (hp : IsOrbitSet α p) (hpL : action α p < L) {𝒞 : Set (ℝ × Y) →₀ ℕ}
    (h : IsTamedCurrent α' (leftMul (P.isLocalFrameOn 0) v) p m 𝒞) :
    ∃ I, HasTamedIndex α J α' (leftMul (P.isLocalFrameOn 0) v) p m 𝒞 I := by
  have hα' : IsContactForm o α' := hP.isReebFrame.isContactForm
  have hp' : action α' p < L :=
    (isOrbitSet_and_action_eq (fun γ T hT => hP.isReebOrbit_iff hα hT) hp hpL).2.trans_lt hpL
  have hm' : action α' m < L :=
    (h.action_le hα' (isTamedStructure_leftMul hP.isReebFrame)).trans_lt hp'
  have hm := (isOrbitSet_and_action_eq (fun γ T hT => (hP.isReebOrbit_iff hα hT).symm)
    h.isOrbitSet.2 hm').1
  obtain ⟨u, Q, N, hu, hQ, hN⟩ := h
  obtain ⟨ψ, hψ, hψα, hψC⟩ := exists_isFrameOn_reebOrbits hα hn
  have hE (k) : (u k).HasEnds α (Q k) (N k) := by
    obtain ⟨σ, C, n, h1, hQk, hNk⟩ := (hu k).2.2
    refine ⟨σ, C, n, fun z hz => ?_, hQk, hNk⟩
    obtain ⟨hk, γ, τ, c, hγ, hC, h2⟩ := h1 z hz
    have h3 {r : Set Y →₀ ℕ} {R : ↥𝒞.support → Set Y →₀ ℕ} (hr : action α' r < L)
        (hR : r = ∑ k : ↥𝒞.support, 𝒞 (k : Set (ℝ × Y)) • R k) (h : C z ∈ (R k).support) :
        τ < L := by
      rw [← sInf_period_eq hα' hγ, hC]
      refine (sInf_period_le_action ?_).trans_lt hr
      rw [hR, Finsupp.mem_support_iff, Finsupp.finsetSum_apply]
      exact fun h5 => mul_ne_zero (Finsupp.mem_support_iff.1 k.2) (Finsupp.mem_support_iff.1 h)
        (Finset.sum_eq_zero_iff.1 h5 k (Finset.mem_univ k))
    have h4 := mem_support_union (σ := σ) (C := C) hz hk
    rw [← hQk, ← hNk] at h4
    exact ⟨hk, γ, τ, c, (hP.isReebOrbit_iff hα ((Finset.mem_union.1 h4).elim (h3 hp' hQ)
      (h3 hm' hN))).1 hγ, hC, h2⟩
  obtain ⟨I, hI⟩ := exists_hasFamilyIndex_of_isFramedSurface hα hn hJ (P.isLocalFrameOn 0) hψ hψα
    hψC (fun k => (hu k).1.isFramedSurface (hE k) hψ hψC) (fun k => 𝒞 (k : Set (ℝ × Y))) hp hm
  exact ⟨I, ψ, u, hψ, hψα, fun k => ⟨(hu k).1, (hu k).2.1⟩, ⟨Q, N, fun k => (hu k).2.2, hQ, hN⟩, hI⟩

/-- **The orbit sets between the levels** of a broken limit. -/
theorem IsFlatPath.isOrbitSet_of_isBrokenLimit (hα : IsContactForm o α)
    (hP : IsFlatPath P o α α' v L T) {Z : ℕ → Set (ℝ × Y)} {c : ℕ → (ℂ → ℝ × Y) → ℤ} {k : ℕ}
    {a : ℕ → Fin k → ℝ} {𝒞 : Fin k → Set (ℝ × Y) →₀ ℕ} {q : Fin (k + 1) → Set Y →₀ ℕ}
    (hq : IsOrbitSet α (q (Fin.last k))) (hqL : action α (q (Fin.last k)) < L)
    (h : IsBrokenLimit α' (leftMul (P.isLocalFrameOn 0) v) Z c a 𝒞 q) (j : Fin (k + 1)) :
    IsOrbitSet α (q j) ∧ action α (q j) ≤ action α (q (Fin.last k)) := by
  obtain ⟨h1, h2⟩ := isOrbitSet_and_action_eq (fun γ T hT => hP.isReebOrbit_iff hα hT) hq hqL
  have h3 : IsOrbitSet α' (q j) := by
    induction j using Fin.lastCases with
    | last => exact h1
    | cast i => exact (h.isTamedCurrent i).isOrbitSet.2
  have h4 : action α' (q j) ≤ action α' (q (Fin.last k)) :=
    (Fin.strictMono_iff_lt_succ (f := fun j => action α' (q j)).2 h.action_lt).monotone
      (Fin.le_last j)
  obtain ⟨h5, h6⟩ := isOrbitSet_and_action_eq
    (fun γ T hT => (hP.isReebOrbit_iff hα hT).symm) h3 (h4.trans_lt (h2.trans_lt hqL))
  exact ⟨h5, h6.trans_le (h4.trans_eq h2)⟩

end SeibergWitten.VortexSurface
