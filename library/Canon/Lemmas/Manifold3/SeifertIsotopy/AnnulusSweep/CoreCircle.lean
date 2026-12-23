/-
Circles about the hole of a thickened annulus are isotopic to the inner rim.
-/
import Canon.Lemmas.Jordan.NestedIsotopy
import Canon.Lemmas.Manifold3.SeifertIsotopy.CableCore

/-!
# The circles about the hole

An isotopy of the plane off the origin from a Jordan curve about the closed unit disc to the unit
circle, faded out in the thickness, is an isotopy of the thickened annulus with compact support,
hence one of the ambient space.

## Main results

* `Manifold3.SeifertIsotopy.exists_isotopy_rim_circle`

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric Function Topology

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- **A circle about the hole is isotopic to the rim.** -/
theorem exists_isotopy_rim_circle {a : ℂ × ℝ → M}
    (ha : IsOpenEmbedding fun p : {p : ℂ × ℝ | p.1 ≠ 0} => a p) {J : Set ℂ}
    (hJ : Jordan.IsJordanCurve J) (hin : closedBall (0 : ℂ) 1 ⊆ Jordan.inside J) :
    ∃ Ψ : M ≃ₜ M, Homeomorph.IsotopicThrough ⊤ Ψ 1 ∧
      Ψ '' ((fun z => a (z, 0)) '' sphere 0 1) = (fun z => a (z, 0)) '' J := by
  have h1 : Jordan.inside (sphere (0 : ℂ) 1) = ball 0 1 := Jordan.inside_sphere one_pos
  have hJ0 : ∀ z ∈ J, z ≠ 0 := fun z hz e => (Jordan.disjoint_inside J).le_bot
    ⟨hin (e ▸ mem_closedBall_self zero_le_one), hz⟩
  obtain ⟨K, hKc, hK0, hK1, A, hA, hA0, hKA⟩ := Jordan.isotopicIn_of_subset_inside
    (E := {z | z ≠ 0}) (Jordan.isJordanCurve_sphere one_pos) hJ
    (sphere_subset_closedBall.trans hin) isOpen_ne fun z hz e =>
      hz.2 (by rw [h1, e]; exact mem_ball_self one_pos)
  let X : Set (ℂ × ℝ) := {p | p.1 ≠ 0}
  let χ : ℝ → unitInterval := fun r => projIcc 0 1 zero_le_one (1 - |r|)
  have hχ : Continuous χ := continuous_projIcc.comp (by fun_prop)
  have hK00 : ∀ s, K s 0 = 0 := fun s => hKA s 0 fun h => hA0 h rfl
  have hne : ∀ s z, z ≠ 0 → K s z ≠ 0 := fun s z hz e => hz ((K s).injective (e.trans (hK00 s).symm))
  let G : unitInterval × X → X := fun q =>
    ⟨(K (q.1 * χ (q.2 : ℂ × ℝ).2) (q.2 : ℂ × ℝ).1, (q.2 : ℂ × ℝ).2), hne _ _ q.2.2⟩
  have hG : Continuous G := by
    refine Continuous.subtype_mk ((hKc.comp (Continuous.prodMk ?_ ?_)).prodMk ?_) _
    · exact Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp (hχ.comp (by fun_prop)))) _
    · fun_prop
    · fun_prop
  have hb : ∀ t, Bijective fun x => G (t, x) := by
    refine fun t => ⟨fun x y hxy => ?_, fun y => ?_⟩
    · have h' := congrArg Subtype.val hxy
      simp only [G, Prod.mk.injEq] at h'
      obtain ⟨h2, h3⟩ := h'
      rw [h3] at h2
      exact Subtype.ext (Prod.ext ((K _).injective h2) h3)
    · refine ⟨⟨((K (t * χ (y : ℂ × ℝ).2)).symm (y : ℂ × ℝ).1, (y : ℂ × ℝ).2), fun e => y.2 ?_⟩,
        Subtype.ext (Prod.ext ((K _).apply_symm_apply _) rfl)⟩
      rw [← (K (t * χ (y : ℂ × ℝ).2)).apply_symm_apply (y : ℂ × ℝ).1, show
        (K (t * χ (y : ℂ × ℝ).2)).symm (y : ℂ × ℝ).1 = 0 from e, hK00]
  have hC : IsCompact (Subtype.val ⁻¹' (A ×ˢ Icc (-1 : ℝ) 1) : Set X) :=
    IsInducing.subtypeVal.isCompact_preimage' (hA.prod isCompact_Icc)
      (by rw [Subtype.range_coe]; exact fun p hp => hA0 hp.1)
  obtain ⟨Ψ, hΨ, hΨe, -⟩ := exists_isotopicThrough_of_supported ha hG hb
    (fun x => Subtype.ext (Prod.ext (by simp [G, hK0]) rfl)) hC fun t x hx => by
      refine Subtype.ext (Prod.ext ?_ rfl)
      show K _ (x : ℂ × ℝ).1 = _
      by_cases hz : (x : ℂ × ℝ).1 ∈ A
      · have hr : ¬|(x : ℂ × ℝ).2| ≤ 1 := fun h => hx ⟨hz, abs_le.1 h⟩
        have hχ0 : χ (x : ℂ × ℝ).2 = 0 := projIcc_of_le_left _ (by linarith [not_le.1 hr])
        rw [hχ0, mul_zero, hK0]
        rfl
      · exact hKA _ _ hz
  have hmove : ∀ z (hz : z ≠ 0), Ψ (a (z, 0)) = a (K 1 z, 0) := fun z hz => by
    rw [hΨe ⟨(z, 0), hz⟩]
    simp [G, χ]
  refine ⟨Ψ⁻¹, hΨ.inv_one, ?_⟩
  refine Set.ext fun x => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [← hK1] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact ⟨w, hw, ((Ψ.symm_apply_eq).2 (hmove w (hJ0 w hw)).symm).symm⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, ⟨K 1 w, hK1 ▸ mem_image_of_mem _ hw, rfl⟩,
      (Ψ.symm_apply_eq).2 (hmove w (hJ0 w hw)).symm⟩

end Manifold3.SeifertIsotopy

end
