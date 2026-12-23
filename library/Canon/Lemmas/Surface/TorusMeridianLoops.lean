/-
The circles `Circle × {1}` and `Circle × {-1}` of the torus are homologous, and they are the
frontier of the closed upper half of the torus.
-/
import Canon.Lemmas.Surface.TorusMeridians
import Canon.Lemmas.SingularHomology.LoopSimplex

/-!
# The two parallel circles of the torus are homologous

This file contains lemmas only:

* `Surface.TorusMeridian.frontier_upper`: the frontier of the closed upper half of the torus is
  the union of the circles `Circle × {1}` and `Circle × {-1}`;
* `Surface.TorusMeridian.exists_homologous_loops`: there are singular one-simplices running once
  around each of the two circles whose chains are homologous cycles.
-/

open Set Topology AlgebraicTopology

noncomputable section

namespace Surface.TorusMeridian

/-- The value `-1` of the exponential map of the circle. -/
theorem exp_pi : Circle.exp Real.pi = -1 := by
  apply Circle.ext
  rw [Circle.coe_exp]
  simp [Complex.exp_pi_mul_I]

/-- The frontier of the closed upper half of the torus is the union of the two circles. -/
theorem frontier_upper : frontier {p : Circle × Circle | 0 ≤ (p.2 : ℂ).im} =
    {p | p.2 = 1} ∪ {p | p.2 = -1} := by
  have hc : Continuous fun p : Circle × Circle => (p.2 : ℂ).im :=
    Complex.continuous_im.comp (continuous_subtype_val.comp continuous_snd)
  apply Subset.antisymm
  · intro p hp
    have h1 : (0 : ℝ) = (p.2 : ℂ).im := frontier_le_subset_eq continuous_const hc hp
    exact (im_eq_zero_iff p.2).1 h1.symm
  · -- a point of either circle is a limit of points of the open lower half
    have key : ∀ (z w : Circle) (ε : ℝ), (w : ℂ).im = 0 → (ε * (w : ℂ).re = -1) →
        (z, w) ∈ frontier {p : Circle × Circle | 0 ≤ (p.2 : ℂ).im} := by
      intro z w ε hw hε
      rw [frontier_eq_closure_inter_closure]
      refine ⟨subset_closure (show (0 : ℝ) ≤ (w : ℂ).im from hw.ge), ?_⟩
      let c : ℝ → Circle × Circle := fun t => (z, w * Circle.exp (ε * t))
      have hcc : Continuous c := continuous_const.prodMk
        (continuous_const.mul (Circle.exp.continuous.comp (continuous_const.mul continuous_id)))
      have h0 : c 0 = (z, w) := by
        change (z, w * Circle.exp (ε * 0)) = (z, w)
        rw [mul_zero, Circle.exp_zero, mul_one]
      have hmem : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) Real.pi) := by
        rw [closure_Ioo Real.pi_pos.ne]
        exact ⟨le_rfl, Real.pi_pos.le⟩
      have h1 : c 0 ∈ closure (c '' Ioo (0 : ℝ) Real.pi) :=
        image_closure_subset_closure_image hcc ⟨0, hmem, rfl⟩
      rw [h0] at h1
      refine closure_mono ?_ h1
      rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
      change ¬ (0 : ℝ) ≤ ((w * Circle.exp (ε * t) : Circle) : ℂ).im
      rw [Circle.coe_mul, Circle.coe_exp, Complex.mul_im, Complex.exp_ofReal_mul_I_im,
        Complex.exp_ofReal_mul_I_re, hw, zero_mul, add_zero, not_le]
      have hsin := Real.sin_pos_of_pos_of_lt_pi ht0 ht1
      have hre : (w : ℂ).re * (w : ℂ).re = 1 := by
        have := circle_re_sq_add_im_sq w
        rw [hw] at this
        nlinarith
      have hε' : ε = -(w : ℂ).re := by
        have h : ε * ((w : ℂ).re * (w : ℂ).re) = -1 * (w : ℂ).re := by
          rw [← mul_assoc, hε]
        rw [hre, mul_one] at h
        linarith
      rcases (im_eq_zero_iff w).1 hw with rfl | rfl
      · have e : ε = -1 := by simpa using hε'
        rw [e, Circle.coe_one, Complex.one_re, one_mul, neg_one_mul, Real.sin_neg]
        linarith
      · have e : ε = 1 := by simpa using hε'
        rw [e, Circle.coe_neg, Circle.coe_one, Complex.neg_re, Complex.one_re, one_mul]
        linarith
    rintro ⟨z, w⟩ (h | h)
    · have hw : w = 1 := h
      subst hw
      exact key z 1 (-1) (by simp) (by simp)
    · have hw : w = -1 := h
      subst hw
      exact key z (-1) 1 (by simp) (by simp)

/-- The circle `Circle × {w}` of the torus, as a map of the circle into the complement of the
empty set. -/
def slice (w : Circle) : C(Circle, ↥(∅ : Set (Circle × Circle))ᶜ) :=
  ⟨fun z => ⟨(z, w), Set.notMem_empty _⟩,
    (continuous_id.prodMk continuous_const).subtype_mk _⟩

/-- The circle `Circle × {w}` of the torus is parametrized injectively. -/
theorem slice_injective (w : Circle) : Function.Injective (slice w) := fun _ _ h =>
  congrArg (fun q : ↥(∅ : Set (Circle × Circle))ᶜ => (q : Circle × Circle).1) h

/-- The image of `slice w` is the set of the points of the torus with second coordinate `w`. -/
theorem range_slice (w : Circle) :
    range (slice w) = Subtype.val ⁻¹' {p : Circle × Circle | p.2 = w} := by
  ext ⟨⟨a, b⟩, hp⟩
  constructor
  · rintro ⟨z, hz⟩
    exact (congrArg (fun q : ↥(∅ : Set (Circle × Circle))ᶜ => (q : Circle × Circle).2) hz).symm
  · intro h
    have hb : b = w := h
    subst hb
    exact ⟨a, rfl⟩

/-- The circles `Circle × {1}` and `Circle × {-1}` are homotopic, through the circles
`Circle × {exp (π i t)}`. -/
theorem slice_homotopic : (slice 1).Homotopic (slice (-1)) := by
  refine ⟨⟨⟨fun q => ⟨(q.2, Circle.exp (Real.pi * q.1)), Set.notMem_empty _⟩, ?_⟩, ?_, ?_⟩⟩
  · exact (continuous_snd.prodMk (Circle.exp.continuous.comp
      (continuous_const.mul (continuous_subtype_val.comp continuous_fst)))).subtype_mk _
  · intro z
    apply Subtype.ext
    change (z, Circle.exp (Real.pi * ((0 : unitInterval) : ℝ))) = (z, 1)
    rw [Set.Icc.coe_zero, mul_zero, Circle.exp_zero]
  · intro z
    apply Subtype.ext
    change (z, Circle.exp (Real.pi * ((1 : unitInterval) : ℝ))) = (z, -1)
    rw [Set.Icc.coe_one, mul_one, exp_pi]

/-- **The two circles are homologous.**  There are singular one-simplices of the torus running
once around the circles `Circle × {1}` and `Circle × {-1}` (equal at the two vertices, injective
otherwise, with these circles as ranges) whose chains are homologous cycles. -/
theorem exists_homologous_loops :
    ∃ σ τ : C(stdSimplex ℝ (Fin 2), ↥(∅ : Set (Circle × Circle))ᶜ),
      (σ (stdSimplex.vertex 0) = σ (stdSimplex.vertex 1) ∧
        (∀ s t, σ s = σ t → s = t ∨ (s = stdSimplex.vertex 0 ∧ t = stdSimplex.vertex 1) ∨
          (s = stdSimplex.vertex 1 ∧ t = stdSimplex.vertex 0)) ∧
        range σ = Subtype.val ⁻¹' {p : Circle × Circle | p.2 = 1}) ∧
      (τ (stdSimplex.vertex 0) = τ (stdSimplex.vertex 1) ∧
        (∀ s t, τ s = τ t → s = t ∨ (s = stdSimplex.vertex 0 ∧ t = stdSimplex.vertex 1) ∨
          (s = stdSimplex.vertex 1 ∧ t = stdSimplex.vertex 0)) ∧
        range τ = Subtype.val ⁻¹' {p : Circle × Circle | p.2 = -1}) ∧
      cycleClass ℤ (singularChainComplexB ℤ ↥(∅ : Set (Circle × Circle))ᶜ) 1
          (singularChainComplexB.ofSimplex ℤ 1 σ) =
        cycleClass ℤ (singularChainComplexB ℤ ↥(∅ : Set (Circle × Circle))ᶜ) 1
          (singularChainComplexB.ofSimplex ℤ 1 τ) := by
  refine ⟨(slice 1).comp Circle.loopSimplex, (slice (-1)).comp Circle.loopSimplex, ?_, ?_,
    Circle.cycleClass_comp_loopSimplex_eq_of_homotopic ℤ slice_homotopic⟩
  · rw [← range_slice]
    exact Circle.loopSimplex_comp_spec _ (slice_injective 1)
  · rw [← range_slice]
    exact Circle.loopSimplex_comp_spec _ (slice_injective (-1))

end Surface.TorusMeridian
