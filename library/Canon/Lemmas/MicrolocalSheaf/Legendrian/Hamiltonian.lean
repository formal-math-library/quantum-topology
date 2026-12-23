/-
A homogeneous Hamiltonian for a moving Legendrian cone.
-/
import Canon.Lemmas.MicrolocalSheaf.Geometry.Cutoff
import Canon.Lemmas.MicrolocalSheaf.Legendrian.Extension
import Canon.Lemmas.MicrolocalSheaf.Legendrian.Velocity

/-!
# A Hamiltonian for a moving Legendrian torus

The form `ξ dx` on the velocity of a moving Legendrian torus is a function on the moving torus. It
extends to a homogeneous function of the time and the non-zero covector, with compact support in the
time and the base point.

## Main results

* `MicrolocalSheaf.IsLegendrianFamily.exists_hamiltonian`.
-/

open Set
open scoped ContDiff

noncomputable section

namespace MicrolocalSheaf

variable {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ψ : ℝ × A → E × E}

namespace IsLegendrianFamily

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ E] in
/-- A period of a family is one of the form `ξ dx` on its velocity. -/
theorem contactVelocity_add {a : A} (ha : ∀ s, ψ (s + (0, a)) = ψ s) (s : ℝ × A) :
    contactVelocity ψ (s + (0, a)) = contactVelocity ψ s := by
  have h1 : fderiv ℝ ψ (s + (0, a)) = fderiv ℝ ψ s := by
    rw [← fderiv_comp_add_right, funext ha]
  rw [contactVelocity, ha, h1, contactVelocity]

/-- The function `ξ dx` on the velocity of a family extends from the moving cone, at the times of a
compact set, to a homogeneous function with compact support in time and base. -/
theorem exists_hamiltonian (h : IsLegendrianFamily ψ) {T : Set ℝ} (hT : IsCompact T) :
    ∃ (H : ℝ × E × E → ℝ) (S : Set (ℝ × E)), IsHomogeneousHamiltonian H ∧
      IsCompact S ∧ (∀ q ∈ nonzeroSet ℝ E, (q.1, q.2.1) ∉ S → H q = 0) ∧
      ∀ t ∈ T, ∀ a, H (t, ψ (t, a)) = contactVelocity ψ (t, a) := by
  obtain ⟨K, hK, hKc⟩ := h.exists_compact
  have hψd : ∀ s, HasFDerivAt ψ (fderiv ℝ ψ s) s := fun s =>
    (h.smooth.differentiable (by simp) s).hasFDerivAt
  have hv : ContDiff ℝ ∞ (contactVelocity ψ) := by
    have h1 : ContDiff ℝ ∞ (fderiv ℝ ψ) := h.smooth.fderiv_right (WithTop.coe_le_coe.2 le_top)
    exact h.smooth.snd.inner ℝ (h1.clm_apply contDiff_const).fst
  obtain ⟨g, hg, hgv⟩ := exists_contDiff_forall_eq (J := fun s : ℝ × A => (s.1, ψ s))
    (contDiff_fst.prodMk h.smooth) hv (hT.prod hK) (fun s _ => by
      have h1 : fderiv ℝ (fun s : ℝ × A => (s.1, ψ s)) s =
          (ContinuousLinearMap.fst ℝ ℝ A).prod (fderiv ℝ ψ s) :=
        (hasFDerivAt_fst.prodMk (hψd s)).fderiv
      rw [h1]
      refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
      obtain ⟨h2, h3⟩ := Prod.ext_iff.1 hu
      replace h2 : u.1 = 0 := h2
      have h4 : u = (0, u.2) := Prod.ext h2 rfl
      rw [h4] at h3 ⊢
      exact Prod.ext rfl (h.eq_zero_of_fderiv s _ h3))
    (fun p _ q _ hpq r => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hpq
      replace h1 : p.1 = q.1 := h1
      have h3 : p - q = (0, p.2 - q.2) := Prod.ext (sub_eq_zero.2 h1) rfl
      have h4 := h.map_add_of_eq p.1 p.2 q.2 (by
        rw [h1]; exact (show ψ (q.1, p.2) = ψ q by rw [← h1]; exact h2))
      rw [h3]
      exact ⟨Prod.ext (by simp) (h4 r), contactVelocity_add h4 r⟩)
  have hbc : Continuous fun s : ℝ × A => (s.1, (ψ s).1) :=
    continuous_fst.prodMk h.smooth.continuous.fst
  obtain ⟨χ, hχ, hχc, -, hχ1, -⟩ := exists_cutoff_eq_one_nhdsSet ((hT.prod hK).image hbc)
    isOpen_univ (subset_univ _)
  refine ⟨fun q => χ (q.1, q.2.1) * (‖q.2.2‖ * g (q.1, q.2.1, direction q.2.2)), tsupport χ,
    ⟨fun q hq => ContDiffAt.contDiffWithinAt ?_, fun q hq c hc => ?_⟩, hχc, fun q _ hq => ?_,
    fun t ht a => ?_⟩
  · refine (hχ.comp (contDiff_fst.prodMk contDiff_snd.fst)).contDiffAt.mul
      ((contDiff_snd.snd.contDiffAt.norm ℝ hq).mul (hg.contDiffAt.comp q ?_))
    exact contDiffAt_fst.prodMk (contDiff_snd.fst.contDiffAt.prodMk
      ((contDiffAt_direction hq).comp q contDiff_snd.snd.contDiffAt))
  · simp only [norm_smul, Real.norm_of_nonneg hc.le, direction_smul hc]
    ring
  · simp only [image_eq_zero_of_notMem_tsupport hq, zero_mul]
  · obtain ⟨b, hb, h1⟩ := hKc a
    have h2 : (t, a) = (t, b) + ((0 : ℝ), a - b) := by simp
    rw [h2, h1, contactVelocity_add h1]
    have h3 : direction (ψ (t, b)).2 = (ψ (t, b)).2 := by
      rw [direction, h.norm_snd, inv_one, one_smul]
    have h4 : χ (t, (ψ (t, b)).1) = 1 :=
      hχ1.self_of_nhdsSet _ ⟨(t, b), ⟨ht, hb⟩, rfl⟩
    simp only [h4, h.norm_snd, h3, one_mul]
    exact hgv (t, b) ⟨ht, hb⟩

end IsLegendrianFamily

end MicrolocalSheaf
