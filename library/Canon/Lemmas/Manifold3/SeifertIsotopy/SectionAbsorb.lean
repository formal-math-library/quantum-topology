/-
A section of a Seifert fibration whose singular points in a disc are gathered at the centre.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.Index

/-!
# Gathering the singular points of a section

Let a tube lie over a chart of the space of fibres and a section be given off finitely many
points, none of which lies on the circle of radius `R` of the chart.  Inside the circle the
section is replaced by the cone over its values on the circle, which is singular at the centre
only.

## Main results

* `Manifold3.SeifertFibration.IsTubeChart.exists_isSectionOn_gather`: the new section.
-/

open Set Filter Topology Metric
open Jordan (dir)

namespace Manifold3.SeifertFibration

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M} {p : ℤ} {q : ℕ}
  {φ : ℂ × Circle → M} {j : ℂ → Quotient S.fibres}

/-- The singular points of a section inside a circle of a chart under a tube are replaced by the
centre of the circle. -/
theorem IsTubeChart.exists_isSectionOn_gather (h : S.IsTubeChart p q φ j)
    {F : Set (Quotient S.fibres)} {s : Quotient S.fibres → M} (hs : S.IsSectionOn univ F s)
    {R : ℝ} (hR : 0 < R) (hF : ∀ v ∈ sphere (0 : ℂ) R, j v ∉ F) :
    ∃ s', S.IsSectionOn univ (insert (j 0) (F \ j '' closedBall 0 R)) s' := by
  classical
  have := S.t2Space_fibreSpace
  have hj := h.isOpenEmbedding
  obtain ⟨c, hc, hcs⟩ := h.exists_lift hs
  have hmem : ∀ v ∈ sphere (0 : ℂ) R, v ∈ j ⁻¹' (univ \ F) := fun v hv => ⟨trivial, hF v hv⟩
  let ret : ℂ → ℂ := fun v => (R : ℂ) * (dir v : ℂ)
  have hret : ∀ v, ret v ∈ sphere (0 : ℂ) R := fun v => by
    simp [ret, abs_of_pos hR, Circle.norm_coe]
  let cone : ℂ → ℂ × Circle := fun v =>
    ((((‖v‖ / R) ^ (q : ℝ)⁻¹ : ℝ) : ℂ) * (c (ret v)).1, (c (ret v)).2)
  have hcone : ∀ v ≠ 0, tubeProj p q (cone v) = v := fun v hv => by
    have e := (hcs _ (hmem _ (hret v))).1
    rw [tubeProj] at e ⊢
    rw [mul_pow, ← Complex.ofReal_pow,
      Real.rpow_inv_natCast_pow (by positivity) h.isTube.ne_zero, mul_assoc, e]
    simp only [ret]
    conv_rhs => rw [← Jordan.norm_mul_dir hv]
    rw [← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hR.ne']
  have hsph : ∀ v ∈ sphere (0 : ℂ) R, cone v = c v := fun v hv => by
    have hv' : ‖v‖ = R := mem_sphere_zero_iff_norm.1 hv
    have hr : ret v = v := by
      simp only [ret, ← hv', Jordan.norm_mul_dir (ne_of_mem_sphere hv hR.ne')]
    simp [cone, hr, hv', hR.ne']
  have hconec : ContinuousOn cone {0}ᶜ := by
    have hretc : ContinuousOn ret {0}ᶜ :=
      continuousOn_const.mul (continuous_circleCoe.comp_continuousOn Jordan.continuousOn_dir)
    have h1 : ContinuousOn (fun v => c (ret v)) {0}ᶜ :=
      (hc.mono hmem).comp hretc fun v _ => hret v
    exact ((Complex.continuous_ofReal.comp ((continuous_norm.div_const R).rpow_const
      fun _ => Or.inr (by positivity))).continuousOn.mul h1.fst).prodMk h1.snd
  let e := hj.toOpenPartialHomeomorph j
  have he : ∀ v, e.symm (j v) = v := fun v => hj.toOpenPartialHomeomorph_left_inv
  set D := j '' closedBall 0 R
  let s' : Quotient S.fibres → M := fun b => if b ∈ D then φ (cone (e.symm b)) else s b
  set F' := insert (j 0) (F \ D)
  have hin : ∀ v ∈ closedBall (0 : ℂ) R, s' (j v) = φ (cone v) := fun v hv =>
    (if_pos (mem_image_of_mem j hv)).trans (by rw [he])
  have hD : IsClosed D := ((isCompact_closedBall _ _).image hj.continuous).isClosed
  have hball : IsOpen (j '' ball 0 R) := hj.isOpenMap _ isOpen_ball
  have hnotF : ∀ b, b ∉ F' → b ∉ j '' ball 0 R → b ∉ F := by
    intro b hb hb' hF'
    by_cases hbD : b ∈ D
    · obtain ⟨v, hv, rfl⟩ := hbD
      rcases (mem_closedBall_zero_iff.1 hv).lt_or_eq with hlt | heq
      · exact hb' (mem_image_of_mem j (mem_ball_zero_iff.2 hlt))
      · exact hF v (mem_sphere_zero_iff_norm.2 heq) hF'
    · exact hb (Or.inr ⟨hF', hbD⟩)
  have hout : EqOn s' s (univ \ F' ∩ (j '' ball 0 R)ᶜ) := fun b hb => by
    by_cases hbD : b ∈ D
    · obtain ⟨v, hv, rfl⟩ := hbD
      have hv' : v ∈ sphere (0 : ℂ) R := by
        rw [mem_sphere_zero_iff_norm]
        refine le_antisymm (mem_closedBall_zero_iff.1 hv) (not_lt.1 fun hlt => ?_)
        exact hb.2 (mem_image_of_mem j (mem_ball_zero_iff.2 hlt))
      rw [hin v hv, hsph v hv']
      exact (hcs v (hmem v hv')).2
    · exact if_neg hbD
  refine ⟨s', ⟨(hs.finite.sdiff).insert _, fun b hb => ?_, fun b hb => ?_⟩⟩
  · have hcover : univ \ F' ⊆ (univ \ F' ∩ D) ∪ (univ \ F' ∩ (j '' ball 0 R)ᶜ) := fun x hx => by
      by_cases hxD : x ∈ j '' ball 0 R
      · exact Or.inl ⟨hx, image_mono ball_subset_closedBall hxD⟩
      · exact Or.inr ⟨hx, hxD⟩
    refine ContinuousWithinAt.mono (ContinuousWithinAt.union ?_ ?_) hcover
    · by_cases hbD : b ∈ D
      · have h1 : ContinuousOn (fun b => φ (cone (e.symm b))) (D \ {j 0}) := by
          refine h.isTube.isOpenEmbedding.continuous.comp_continuousOn (hconec.comp
            (e.continuousOn_symm.mono ?_) ?_)
          · rintro _ ⟨⟨v, -, rfl⟩, -⟩
            simp [e]
          · rintro _ ⟨⟨v, -, rfl⟩, hv⟩ h0
            rw [mem_singleton_iff, he] at h0
            exact hv (by rw [h0]; rfl)
        refine ((h1.congr fun x hx => if_pos hx.1).mono ?_) b ⟨hb, hbD⟩
        exact fun x hx => ⟨hx.2, fun h0 => hx.1.2 (Or.inl h0)⟩
      · exact continuousWithinAt_of_notMem_closure fun hcl =>
          hbD (hD.closure_subset_iff.2 inter_subset_right hcl)
    · by_cases hbB : b ∈ j '' ball 0 R
      · exact continuousWithinAt_of_notMem_closure fun hcl =>
          (hball.isClosed_compl.closure_subset_iff.2 inter_subset_right hcl) hbB
      · exact ((hs.continuousOn.mono fun x hx => ⟨trivial, hnotF x hx.1.2 hx.2⟩).congr hout)
          b ⟨hb, hbB⟩
  · by_cases hbD : b ∈ D
    · obtain ⟨v, hv, rfl⟩ := hbD
      have hv0 : v ≠ 0 := fun h0 => hb.2 (Or.inl (by rw [h0]))
      rw [hin v hv, ← h.fibreMk_eq, hcone v hv0]
    · rw [show s' b = s b from if_neg hbD]
      exact hs.fibreMk_eq b ⟨trivial, fun h' => hb.2 (Or.inr ⟨h', hbD⟩)⟩

end Manifold3.SeifertFibration
