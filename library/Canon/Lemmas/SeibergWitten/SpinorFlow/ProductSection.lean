/-
The relative Chern number of a surface from sections of the two lines of spinors.
-/
import Canon.Lemmas.SeibergWitten.SpinorFlow.ContactVector
import Canon.Lemmas.SeibergWitten.SpinorFlow.CrossingPoints
import Canon.Lemmas.SeibergWitten.SpinorFlow.DiscOrder

/-!
# The relative Chern number from products of spinors

Sections of the two lines of spinors along a surface give a section of the contact planes. So the
relative Chern number is a difference of numbers of zeros.

## Main results

* `SeibergWitten.SpinorFlow.relativeChernNumber_eq`: this difference.
-/

open Complex EmbeddedContact Filter Manifold Manifold3 Set Topology
open BorderedFloer.Strips.Adjunction (HasOrder)
open SeibergWitten.LargeField (alphaPart betaPart)
open SeibergWitten.VortexSurface (IsReebFrame)
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.SpinorFlow

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y}
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {v n : Y → Fin 3 → ℝ}
  {ψ : (y : Y) → TangentSpace (𝓡 3) y} {w : Parametrisation Y} {b : ℝ × Y → ℍ[ℝ]}

/-- The vector of a product does not vanish if the second factor is not in the wrong line. -/
theorem contactVector_mul_star_ne_zero
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {y : Y} {a b : ℍ[ℝ]}
    (hv : v y ⬝ᵥ v y = 1) (hn : n y ⬝ᵥ n y = 1) (hb : imQ (v y) * b = -(b * imQ (n y)))
    (hb0 : b ≠ 0) (ha : alphaPart (v y) (n y) a ≠ 0) : contactVector e α v y (b * star a) ≠ 0 := by
  intro h
  have h1 := imQ_mul_comm_of_contactVector he h
  have h2 := imQ_mul_mul_star_neg hb (LargeField.imQ_mul_alphaPart (φ := a) hv hn)
  have h3 := imQ_mul_mul_star_comm hb (LargeField.imQ_mul_betaPart (φ := a) hv hn)
  rw [← LargeField.alphaPart_add_betaPart (v y) (n y) a, star_add, mul_add, mul_add, add_mul, h2,
    h3, add_left_inj, neg_eq_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero, mul_eq_zero,
    mul_eq_zero] at h1
  have h4 : imQ (v y) ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_imQ_eq_one hv]; exact one_ne_zero)
  exact ha (star_eq_zero.1 (((h1.resolve_left two_ne_zero).resolve_right h4).resolve_left hb0))

/-- **The relative Chern number** is the number of zeros of a section of the second line, minus that
of a section of the first line near the surface, plus the turns of their product at the
punctures. -/
theorem relativeChernNumber_eq (hα : IsReebFrame o he α v) (hJ : IsCompatibleStructure α J)
    (hn : Continuous n) (hn1 : ∀ y, n y ⬝ᵥ n y = 1)
    (hb : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ b)
    (hbv : ∀ q, imQ (v q.2) * b q = -(b q * imQ (n q.2)))
    (hbP : ∀ z ∈ w.punctures, ∀ᶠ y in 𝓝[≠] z, b (w.map y) ≠ 0)
    (hbu : ∀ z ∈ w.interior, b (w.map z) = 0 → crossingSign n b w z ≠ 0) {c : ℤ}
    (hc : HasRelativeChernNumber α ψ w c) {A : Finset w.Domain} (hA : ↑A ⊆ w.interior)
    {a : w.Domain → ℍ[ℝ]} {x : w.Domain → Y}
    (ha : ∀ z ∈ w.interior \ A, ContinuousAt a z ∧ a z ≠ 0 ∧ lineDist v n (w.map z).2 (x z) < 1 / 4)
    (hav : ∀ z, imQ (v (x z)) * a z = a z * imQ (n (x z)))
    (hx : ∀ z ∈ w.interior, ∀ᶠ z' in 𝓝[≠] z, lineDist v n (w.map z).2 (x z') < 1 / 4)
    {m m' : w.Domain → ℤ} (hm : ∀ z ∈ A, ∃ φ : ℍ[ℝ], ‖φ‖ = 1 ∧
      imQ (v (w.map z).2) * φ = φ * imQ (n (w.map z).2) ∧
        HasOrder (fun ζ => spinorInner (n (w.map z).2) (a ((chartAt ℂ z).symm ζ)) φ)
          (chartAt ℂ z z) (m z))
    (hp : ∀ p ∈ w.punctures, HasOrder (fun ζ => frameCoord α J ψ (w.map ((chartAt ℂ p).symm ζ)).2
      (contactVector e α v (w.map ((chartAt ℂ p).symm ζ)).2 (b (w.map ((chartAt ℂ p).symm ζ)) *
        star (a ((chartAt ℂ p).symm ζ))))) (chartAt ℂ p p) (m' p)) :
    c = crossingCount n b w - ∑ z ∈ A, m z + ∑ p ∈ w.punctures, m' p := by
  classical
  obtain ⟨hw1, hw2, hw3, hws, -⟩ := id hc.1
  have hint := w.isOpen_interior
  have hv1 := hα.dotProduct_self
  have hB := finite_zeros_of_crossingSign hc.1 hb hbP hbu
  let B := hB.toFinset
  have hBw : (B : Set w.Domain) ⊆ w.interior := fun z hz => (hB.mem_toFinset.1 hz).1
  have hwz (z) (hz : z ∈ w.interior) :
      ∀ᶠ z' in 𝓝 z, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ w.map z' :=
    (hint.eventually_mem hz).mono fun y hy => hws.contMDiffAt (hint.mem_nhds hy)
  have hwc (z) (hz : z ∈ w.interior) : ContinuousAt (fun z => (w.map z).2) z :=
    continuousAt_snd.comp (hwz z hz).self_of_nhds.continuousAt
  have hbc (z) (hz : z ∈ w.interior) : ContinuousAt (fun z => b (w.map z)) z :=
    hb.continuous.continuousAt.comp (hwz z hz).self_of_nhds.continuousAt
  have hAo : IsOpen (w.interior \ A) := hint.sdiff A.finite_toSet.isClosed
  let N (z : w.Domain) : ℤ := if z ∈ w.punctures then m' z else
    (if b (w.map z) = 0 then crossingSign n b w z else 0) - if z ∈ A then m z else 0
  have h := hc.eq_sum hα.isContactForm hJ (s := fun z => contactVector e α v (w.map z).2
    (b (w.map z) * star (a z))) (Z := A ∪ B) (n := N) ?_ ?_ ?_ ?_ ?_ ?_
  · have h1 : crossingCount n b w = ∑ z ∈ B, crossingSign n b w z := by
      rw [crossingCount, finsum_mem_eq_finite_toFinset_sum _ hB]
    have h2 : ∑ z ∈ A ∪ B, N z = ∑ z ∈ A ∪ B, ((if z ∈ B then crossingSign n b w z else 0) -
        if z ∈ A then m z else 0) := Finset.sum_congr rfl fun z hz => by
      have hzw : z ∈ w.interior :=
        (Finset.mem_union.1 hz).elim (fun h => hA h) fun h => hBw h
      have h3 : z ∈ B ↔ b (w.map z) = 0 := by simp [B, hzw]
      simp only [h3]
      exact if_neg hzw
    rw [h, h2, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem,
      Finset.union_inter_cancel_left, Finset.union_inter_cancel_right, h1]
    exact congrArg _ (Finset.sum_congr rfl fun p hp => if_pos hp)
  · rw [Finset.coe_union]
    exact union_subset hA hBw
  · refine fun z hz => (continuousAt_contactVector hα (f := fun z => (w.map z).2) (hwc z hz.1)
      ((hbc z hz.1).mul (continuous_star.continuousAt.comp
        (ha z ⟨hz.1, fun h => hz.2 (by simp [Finset.mem_coe.1 h])⟩).1))).continuousWithinAt
  · exact fun z _ => form_contactVector hα _ _
  · rintro z ⟨hz, hzZ⟩
    obtain ⟨-, h1, h2⟩ := ha z ⟨hz, fun h => hzZ (by simp [Finset.mem_coe.1 h])⟩
    rw [lineDist] at h2
    refine contactVector_mul_star_ne_zero he (hv1 _) (hn1 _) (hbv _)
      (fun h => hzZ (by simp [B, hz, h])) fun h => ?_
    have h3 := norm_betaPart_le (v' := v (w.map z).2) (hv1 _) (hn1 _) (hn1 (w.map z).2) (hav z)
    have h4 := LargeField.alphaPart_add_betaPart (v (w.map z).2) (n (w.map z).2) (a z)
    rw [h, zero_add] at h4
    rw [h4, norm_sub_rev, norm_sub_rev (imQ (n (x z)))] at h3
    nlinarith [norm_pos_iff.2 h1]
  · intro z hz
    have hzw : z ∈ w.interior :=
      (Finset.mem_union.1 hz).elim (fun h => hA h) fun h => hBw h
    obtain ⟨φ, h1, hφ, hφm⟩ : ∃ φ : ℍ[ℝ], ‖φ‖ = 1 ∧
        imQ (v (w.map z).2) * φ = φ * imQ (n (w.map z).2) ∧ (z ∈ A → HasOrder (fun ζ =>
          spinorInner (n (w.map z).2) (a ((chartAt ℂ z).symm ζ)) φ) (chartAt ℂ z z) (m z)) := by
      by_cases hzA : z ∈ A
      · exact (hm z hzA).imp fun φ h => ⟨h.1, h.2.1, fun _ => h.2.2⟩
      · exact (exists_unit_spinor (hv1 (w.map z).2) (hn1 (w.map z).2)).imp fun φ h =>
          ⟨h.1, h.2, fun h => absurd h hzA⟩
    obtain ⟨χ, h2, hχ⟩ := exists_unit_spinor_neg (hv1 (w.map z).2) (hn1 (w.map z).2)
    have h3 (z' : w.Domain) (h : lineDist v n (w.map z).2 (x z') < 1 / 4) :=
      norm_le_spinorInner (hv1 _) (hn1 _) (hv1 _) (hn1 _) hφ h1 (hav z') h
    have hNz : N z = (if b (w.map z) = 0 then crossingSign n b w z else 0) -
        if z ∈ A then m z else 0 := if_neg hzw
    rw [hNz]
    refine hasSectionOrder_contactVector hα hJ hn hn1 ((hint.eventually_mem hzw).mono hwc) ?_
      (.of_forall fun z' => hbv (w.map z')) hφ hχ h1 h2 ?_ ?_ (C := 8 / 7) ?_
    · have h4 : ∀ᶠ z' in 𝓝[≠] z, z' ∈ (A : Set w.Domain)ᶜ :=
        nhdsNE_le_cofinite z A.finite_toSet.compl_mem_cofinite
      filter_upwards [nhdsWithin_le_nhds (hint.mem_nhds hzw), h4] with z' h5 h6
      exact ⟨(ha z' ⟨h5, h6⟩).1, hbc z' h5⟩
    · convert hasOrder_crossingSign hα.contMDiff.continuous hn hn1 (hwz z hzw) hb hbv hχ h2
        (hbu z hzw)
    · split_ifs with hzA
      · exact hφm hzA
      · have h4 : ∀ᶠ ζ in 𝓝 (chartAt ℂ z z), (chartAt ℂ z).symm ζ ∈ w.interior \ A ∧
            ζ ∈ (chartAt ℂ z).target :=
          (((chartAt ℂ z).tendsto_symm (mem_chart_source ℂ z)).eventually
            (hAo.mem_nhds ⟨hzw, hzA⟩)).and
              ((chartAt ℂ z).open_target.mem_nhds (mem_chart_target ℂ z))
        refine BorderedFloer.Strips.Adjunction.hasOrder_zero_of_ne (h4.mono fun ζ h5 => ?_)
          fun h5 => ?_
        · simp only [← spinorForm_apply]
          exact (spinorForm φ (n (w.map z).2)).continuous.continuousAt.comp
            ((ha _ h5.1).1.comp ((chartAt ℂ z).continuousAt_symm h5.2))
        · obtain ⟨-, h6, h7⟩ := ha z ⟨hzw, hzA⟩
          have h8 := h3 z h7
          rw [(chartAt ℂ z).left_inv (mem_chart_source ℂ z)] at h5
          rw [h5, norm_zero] at h8
          linarith [norm_pos_iff.2 h6]
    · exact (hx z hzw).mono fun z' h => by linarith [h3 z' h]
  · intro p hpw
    simp only [N, if_pos hpw]
    exact hp p hpw

end SeibergWitten.SpinorFlow
