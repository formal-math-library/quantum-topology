/-
The second coefficient of the linearised equation behind an edge.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgePage

/-!
# The second coefficient

The second coefficient of the linearised equation of the surface behind an edge changes slowly with
the time.

## Main definition

* `SeibergWitten.HeegaardPlug.edgeSide`: the second coefficient.
-/

open Complex Set
open scoped ComplexConjugate

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The second coefficient of the linearised equation changes slowly. -/
theorem IsGraphPoint.exists_hasDerivAt_graphSide {C P σ t u' : ℝ} {u : ℝ → ℝ} {v x : ℝ → ℂ}
    {y v' x' : ℂ} (H : IsGraphPoint P σ (u t) (v t) (x t) y) (hσ : |σ| = 1) (hu : HasDerivAt u u' t)
    (hv : HasDerivAt v v' t) (hx : HasDerivAt x x' t) (hu' : |u'| ≤ C) (h1 : ‖v'‖ * ‖x t‖ ≤ C)
    (h2 : ‖v t‖ * ‖x'‖ ≤ C) :
    ∃ k, HasDerivAt (fun s => graphSide σ (u s) (v s) (x s)) k t ∧ ‖k‖ ≤ 8 * C := by
  have e1 := hv.star.mul hx
  have e2 : HasDerivAt (fun s => (conj (v s) * x s).re) (conj v' * x t + conj (v t) * x').re t :=
    reCLM.hasFDerivAt.comp_hasDerivAt t e1
  have e3 : HasDerivAt (fun s => (conj (v s) * x s).im) (conj v' * x t + conj (v t) * x').im t :=
    imCLM.hasFDerivAt.comp_hasDerivAt t e1
  have e4 := (((e2.ofReal_comp.const_mul (σ : ℂ)).mul_const I).const_add 1).const_mul (σ : ℂ)
  have e5 := (hu.sub (e3.const_mul σ)).ofReal_comp
  obtain ⟨h3, h4⟩ := H.sub_mem hσ
  have hg : ((u t - σ * (conj (v t) * x t).im : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
  refine ⟨_, e4.div e5 hg, ?_⟩
  have h5 : ‖conj v' * x t + conj (v t) * x'‖ ≤ C + C :=
    norm_add_le_of_le (by simpa using h1) (by simpa using h2)
  have hσ' : ‖(σ : ℂ)‖ ≤ 1 := ((norm_real σ).trans hσ).le
  have h6 : ‖(σ * (σ * (conj v' * x t + conj (v t) * x').re * I) : ℂ)‖ ≤ 1 * (1 * (C + C) * 1) :=
    norm_mul_le_of_le hσ' (norm_mul_le_of_le (norm_mul_le_of_le hσ' ((norm_real _).trans_le
      ((abs_re_le_norm _).trans h5))) norm_I.le)
  have h7 : ‖(σ * (1 + σ * (conj (v t) * x t).re * I) : ℂ)‖ ≤ 1 * (1 + 1 / 64) := by
    refine norm_mul_le_of_le hσ' (norm_add_le_of_le norm_one.le ?_)
    rw [norm_mul, norm_I, mul_one, ← ofReal_mul, norm_real]
    exact (H.abs_le hσ).1
  have h8 : |u' - σ * (conj v' * x t + conj (v t) * x').im| ≤ C + 1 * (C + C) := by
    refine (abs_sub _ _).trans (add_le_add hu' ?_)
    rw [abs_mul, hσ]
    gcongr
    exact (abs_im_le_norm _).trans h5
  have hC : 0 ≤ C := (abs_nonneg _).trans hu'
  have h9 : ‖((u t - σ * (conj (v t) * x t).im : ℝ) : ℂ)‖ ≤ 11 / 10 := by
    rw [norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    exact h4
  have h10 : (9 / 10) ^ 2 ≤ ‖((u t - σ * (conj (v t) * x t).im : ℝ) : ℂ) ^ 2‖ := by
    rw [norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    gcongr
  rw [norm_div, div_le_iff₀ (by linarith)]
  refine (norm_sub_le_of_le (norm_mul_le_of_le h6 h9) (norm_mul_le_of_le h7
    ((norm_real _).trans_le h8))).trans ?_
  calc _ ≤ 8 * C * (9 / 10) ^ 2 := by linarith
    _ ≤ _ := by gcongr

/-- The second coefficient of the linearised equation of the surface behind an edge. -/
def edgeSide (σ c : ℝ) (ν : ℂ × ℝ → ℂ) (ξ : ℝ × ℝ → ℂ) (U : ℝ × ℂ × ℝ → ℂ × ℝ) (z : ℂ) : ℂ :=
  graphSide σ (guideField ξ U (edgeTime c z)).2 (guidePart ν ξ U (edgeTime c z))
    (guideSpeed ν ξ (edgeTime c z))

variable {σ K κ ℓ k d δ w : ℝ} {ν : ℂ × ℝ → ℂ} {r : ℝ → ℝ} {X : ℂ → ℂ}

theorem IsSqueezedStrip.exists_edgeSide_bound (H : IsSqueezedStrip w δ k d ν r) (hσ : |σ| = 1)
    (hK : 1 ≤ K) (hκ : 0 ≤ κ) (hℓ : 0 < ℓ) (hX : ∀ z : ℂ, z.re ∈ Ioo 0 ℓ →
      |(X z).im| ≤ δ / 2 ∧ ‖fderiv ℝ X z‖ ≤ K * Real.exp (-κ * |z.im|)) :
    ∃ C μ₀, 1 ≤ C ∧ 0 < μ₀ ∧ ∀ {η c μ D : ℝ} {h : ℝ → ℝ} {ξ : ℝ × ℝ → ℂ}
      {V U : ℝ × ℂ × ℝ → ℂ × ℝ} {W : Set (ℝ × ℂ × ℝ)} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ},
      IsEdgeField σ K κ ℓ η k d δ c μ D ν r h X ξ V U W J → μ ≤ μ₀ → ∀ z ∈ edgeStrip ℓ c μ D,
      ‖fderiv ℝ (edgeSide σ c (stripTurn μ ν h) ξ U) z I‖ ≤ C := by
  obtain ⟨P, μ₁, hP, hμ₁, h1⟩ := H.exists_isGraphPoint hσ hK hκ hℓ hX
  obtain ⟨A, μ₂, hA, hμ₂, h2⟩ := H.exists_isSlow hσ hK hκ hℓ
  refine ⟨8 * A, min μ₁ μ₂, by linarith, lt_min hμ₁ hμ₂, fun {η c μ D h ξ V U W J} N hμ z hz => ?_⟩
  obtain ⟨m1, m2⟩ := le_min_iff.1 hμ
  have hc := N.scale_pos
  set ν' := stripTurn μ ν h
  have e1 : HasDerivAt (fun s : ℝ => edgeSide σ c ν' ξ U (z + s • I))
      (fderiv ℝ (edgeSide σ c ν' ξ U) z I) 0 :=
    (((N.contDiffOn_frame H hσ (h1 N m1)).2.2.2.contDiffAt ((isOpen_edgeStrip ℓ c μ D).mem_nhds
      hz)).differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt I
  have e2 (s : ℝ) : z + s • I ∈ edgeStrip ℓ c μ D := by simpa [edgeStrip] using hz
  obtain hz0 | hz0 := le_or_gt 0 z.re
  · have e3 (s : ℝ) : edgeSide σ c ν' ξ U (z + s • I) = σ := by
      obtain ⟨-, i1, i2⟩ := N.guideField_page H (e2 s) (by simpa using hz0)
      rw [edgeSide, i1, i2]
      simp [graphSide]
    rw [e1.unique ((hasDerivAt_const 0 _).congr_of_eventuallyEq (.of_forall e3)), norm_zero]
    linarith
  · have hq := N.edgeTime_mem_pos hz hz0
    obtain ⟨u', v', x', i1, i2, i3, i4, i5⟩ := h2 N.toIsSqueezedGuide m2 _ hq (c, 0) (by
      simpa [abs_of_pos hc] using N.scale_mem.2) (by simp)
    have i7 := h1 N m1 z hz
    dsimp only at i7
    rw [N.guideField_eq hq, N.guidePart_eq hq] at i7
    obtain ⟨k, i8, i9⟩ := IsGraphPoint.exists_hasDerivAt_graphSide (by simpa using i7) hσ i1 i2 i3
      (C := A) (by simpa using i5) (by simpa using i4.norm_deriv_mul_le) (by
        simpa using i4.norm_mul_deriv_le)
    have i10 (s : ℝ) : edgeTime c (z + s • I) = edgeTime c z + s • (c, (0 : ℝ)) := by
      simp [edgeTime]
      ring
    rwa [e1.unique (i8.congr_of_eventuallyEq (.of_forall fun s => by
      have i11 : (edgeTime c (z + s • I)).2 ∈ Ioo 0 D := by rw [i10]; simpa using hq
      beta_reduce
      rw [edgeSide, N.guideField_eq i11, N.guidePart_eq i11, i10]))]

end SeibergWitten.HeegaardPlug
