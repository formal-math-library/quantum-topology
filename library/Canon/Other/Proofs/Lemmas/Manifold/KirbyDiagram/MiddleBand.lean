import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.MiddleField
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.BandOrbits
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SaddleCoordinates

/-!
# The middle band of saddles of a handle order

The critical points between the two levels of a handle order, with oriented linear coordinates,
are the saddles of a band.

## Main results

* `Canon.IsHandleOrder.exists_saddleBand`: the middle critical points as a band of saddles.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M]
  {f : M → ℝ} {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {a b : ℝ}

namespace IsHandleOrder

/-- The middle critical points, with oriented linear coordinates, form a band of saddles as soon
as their descending orbits reach the lower level. -/
theorem exists_saddleBand (h : IsHandleOrder f X φ a b) (oM : ManifoldOrientation (𝓡 4) M)
    (hdesc : ∀ p x, IsLinearZero X p 2 → x ≠ p → Tendsto (fun t => φ t x) atTop (𝓝 p) →
      ∃ t, f (φ t x) = a) :
    ∃ (k : ℕ) (S : Fin k → SaddleData f X) (lo hi : ℝ), IsSaddleBand f X φ S lo a b hi ∧
      (∀ i, IsLinearZero X (S i).point 2) ∧
      ∀ i, IsPositiveTangentFrame oM fun j => tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (S i).embed
        ⟨(0 : ℂ × ℂ), (![(Complex.I, 0), (1, 0), (0, 1), (0, Complex.I)] j : ℂ × ℂ)⟩ := by
  have hV := h.isGradientLike
  have hfc := h.isMorse.1
  have hfin : {p | IsCriticalPoint (𝓡 4) f p}.Finite := h.isMorse.finite_setOf_isCriticalPoint
  have hidx : ∀ p, IsCriticalPoint (𝓡 4) f p → f p ∈ Ioo a b → hessianIndex (𝓡 4) f p = 2 :=
    fun p hp hI => by
      obtain ⟨-, χ, hχ⟩ := (hV.hasMorseIndex_iff hp).2 (h.isLinearZero_two hp hI.1.le hI.2.le)
      exact IsMorseChart.hessianIndex_eq (χ := χ) hχ (by norm_num)
        ((hfc p).of_le (WithTop.coe_le_coe.2 le_top))
  set Cs := {p | IsCriticalPoint (𝓡 4) f p ∧ f p ∈ Ioo a b}
  have : Finite Cs := (hfin.subset fun p hp => hp.1).to_subtype
  obtain ⟨k, ⟨enum⟩⟩ := Finite.exists_equiv_fin Cs
  choose S hS hSor using fun i : Fin k => exists_saddleData oM hV hfc
    (enum.symm i).2.1 (hidx _ (enum.symm i).2.1 (enum.symm i).2.2)
  obtain ⟨ε, hε, hεc⟩ : ∃ ε, 0 < ε ∧
      ∀ p, IsCriticalPoint (𝓡 4) f p → ε < |f p - a| ∧ ε < |f p - b| := by
    have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ {p | IsCriticalPoint (𝓡 4) f p},
        ε < |f p - a| ∧ ε < |f p - b| := hfin.eventually_all.2 fun p hp =>
      nhdsWithin_le_nhds ((show ∀ᶠ ε in 𝓝 (0 : ℝ), ε < |f p - a| from
        Iio_mem_nhds (abs_pos.2 (sub_ne_zero.2 (h.ne_low hp)))).and
        (Iio_mem_nhds (abs_pos.2 (sub_ne_zero.2 (h.ne_high hp)))))
    obtain ⟨ε, h2, h3⟩ :=
      (h2.and (self_mem_nhdsWithin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioi (0 : ℝ))).exists
    exact ⟨ε, h3, h2⟩
  refine ⟨k, S, a - ε, b + ε, ?_, fun i => ?_, hSor⟩
  swap
  · rw [hS i]
    exact h.isLinearZero_two (enum.symm i).2.1 (enum.symm i).2.2.1.le (enum.symm i).2.2.2.le
  refine
    { gradientLike := hV
      isFlow := h.isFlow
      contMDiff := hfc
      lo_lt := by linarith
      lt_hi := by linarith
      isCompact_band := (isClosed_Icc.preimage hfc.continuous).isCompact
      injOn_criticalPoints := h.injOn_criticalPoints
      injective_point := fun i j he => enum.symm.injective
        (Subtype.ext (((hS i).symm.trans he).trans (hS j)))
      value_mem := fun i => by rw [hS i]; exact (enum.symm i).2.2
      exists_eq_point := fun p hp hI => ?_
      descending := fun i x hx hl => ?_ }
  · obtain ⟨h1, h2⟩ := hεc p hp
    have hI' : f p ∈ Ioo a b := by
      constructor
      · by_contra h
        rw [abs_sub_comm, abs_of_nonneg (by linarith [not_lt.1 h])] at h1
        linarith [hI.1]
      · by_contra h
        rw [abs_of_nonneg (by linarith [not_lt.1 h])] at h2
        linarith [hI.2]
    exact ⟨enum ⟨p, hp, hI'⟩, by rw [hS, enum.symm_apply_apply]⟩
  · rw [hS i] at hx hl
    exact hdesc _ x (h.isLinearZero_two (enum.symm i).2.1 (enum.symm i).2.2.1.le
      (enum.symm i).2.2.2.le) hx hl

end IsHandleOrder

end Canon

end
