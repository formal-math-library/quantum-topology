/-
Strips along circles of the boundary.
-/
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.RimNormal.AnnulusChart

/-!
# Strips along the circles of a graph

A circle of the boundary of a polyhedral 3-manifold that is open in a set `Q` of the boundary is
the middle line of a strip of the boundary, injective on windows of one period, that meets `Q` in
this line only.

## Main results

* `Manifold3.Hyperbolisation.exists_circleStrip`: the strip.
-/

noncomputable section

open Set Function Metric Topology Canon TopManifold
open scoped Real

namespace Manifold3.Hyperbolisation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- **A strip along a circle of a set of the boundary.** -/
theorem exists_circleStrip {A Q : Set E} (hM : IsTopologicalManifold 3 A)
    (hQA : Q ⊆ setBoundary A) {e : Circle → A} (he : IsEmbedding e)
    (heQ : ∃ U, IsOpen U ∧ range e = Subtype.val ⁻¹' Q ∩ U) :
    ∃ Θ : ℝ × ℝ → setBoundary A, Continuous Θ ∧
      (∀ x, (Θ (x, 0) : E) = e (Circle.exp (2 * π * x))) ∧
      (∀ a, InjOn Θ (Ioo a (a + 1) ×ˢ Ioo (-1) 1)) ∧
      (∀ a, ∀ W ⊆ Ioo a (a + 1) ×ˢ Ioo (-1 : ℝ) 1, IsOpen W → IsOpen (Θ '' W)) ∧
      ∀ p : ℝ × ℝ, |p.2| ≤ 1 → (Θ p : E) ∈ Q → p.2 = 0 := by
  obtain ⟨U, hU, heU⟩ := heQ
  have heQ : ∀ u, (e u : E) ∈ Q := fun u => (heU.le (mem_range_self u)).1
  let γ : ℝ → setBoundary A := fun x => ⟨e (Circle.exp (2 * π * x)), hQA (heQ _)⟩
  obtain ⟨ε, hε, Θ, hΘ, hΘ0, hΘp, hΘi⟩ := exists_curveStrip (hasPlaneCharts_setBoundary hM)
    (γ := γ) ((continuous_subtype_val.comp (he.continuous.comp (by fun_prop))).subtype_mk _)
    (fun t => by
      show γ (t + 1) = γ t
      simp only [γ, mul_add, mul_one, Circle.periodic_exp _])
    fun s t h => by
      have h' : e (Circle.exp (2 * π * s)) = e (Circle.exp (2 * π * t)) :=
        Subtype.ext (congrArg (fun z : setBoundary A => (z : E)) h)
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (he.injective h')
      refine ⟨-m, ?_⟩
      have hpi : (0 : ℝ) < 2 * π := by positivity
      have : 2 * π * s = 2 * π * (t + m) := by rw [hm]; ring
      have := mul_left_cancel₀ hpi.ne' this
      push_cast
      linarith
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hεabs : |ε| = 1 := (abs_eq zero_le_one).2 hε
  -- heights from which the circle is the only part of `Q` in reach
  let j : ℝ × ℝ → A := fun p => ⟨Θ p, setBoundary_subset A (Θ p).2⟩
  have hj : Continuous j := (continuous_subtype_val.comp hΘ).subtype_mk _
  obtain ⟨U₁, U₂, -, hU₂, hU₁I, hU₂0, hsub⟩ := generalized_tube_lemma
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (isCompact_singleton (x := (0 : ℝ)))
    (hU.preimage hj) (by
      rintro ⟨x, y⟩ ⟨-, rfl⟩
      show (⟨Θ (x, 0), _⟩ : A) ∈ U
      have hx : (⟨Θ (x, 0), setBoundary_subset A (Θ (x, 0)).2⟩ : A) = e (Circle.exp (2 * π * x)) :=
        Subtype.ext (by rw [hΘ0])
      rw [hx]
      exact (heU.le (mem_range_self _)).2)
  obtain ⟨η₀, hη₀, hball⟩ := Metric.isOpen_iff.1 hU₂ 0 (hU₂0 rfl)
  set η : ℝ := min (η₀ / 2) 1
  have hη : 0 < η := lt_min (half_pos hη₀) one_pos
  have hη1 : η ≤ 1 := min_le_right _ _
  have hshift : ∀ (n : ℤ) (x y : ℝ), ∃ y', |y'| = |y| ∧ Θ (x + n, y) = Θ (x, y') := by
    intro n
    induction n with
    | zero => exact fun x y => ⟨y, rfl, by simp⟩
    | succ n ih =>
      intro x y
      obtain ⟨y', hy', he'⟩ := ih x (ε * y)
      refine ⟨y', by rw [hy', abs_mul, hεabs, one_mul], ?_⟩
      rw [← he', ← hΘp]
      push_cast
      ring_nf
    | pred n ih =>
      intro x y
      obtain ⟨y', hy', he'⟩ := ih x (ε⁻¹ * y)
      refine ⟨y', by rw [hy', abs_mul, abs_inv, hεabs, inv_one, one_mul], ?_⟩
      rw [← he']
      have := hΘp (x + (-(n : ℤ) - 1 : ℤ)) (ε⁻¹ * y)
      rw [← mul_assoc, mul_inv_cancel₀ hε0, one_mul] at this
      rw [← this]
      push_cast
      ring_nf
  have hin : ∀ x y, |y| ≤ η → j (x, y) ∈ U := fun x y hy => by
    obtain ⟨y', hy', he'⟩ := hshift ⌊x⌋ (Int.fract x) y
    rw [Int.fract_add_floor] at he'
    have hm : (Int.fract x, y') ∈ U₁ ×ˢ U₂ := by
      refine ⟨hU₁I ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, hball ?_⟩
      rw [mem_ball, Real.dist_eq, sub_zero, hy']
      exact (hy.trans (min_le_left _ _)).trans_lt (half_lt_self hη₀)
    have h' : j (x, y) = j (Int.fract x, y') := Subtype.ext (congrArg (fun z : setBoundary A => (z : E)) he')
    rw [h']
    exact hsub hm
  have hscale : ∀ y, |y| ≤ 1 → |η * y| ≤ η := fun y hy => by
    rw [abs_mul, abs_of_pos hη]
    exact mul_le_of_le_one_right hη.le hy
  let Θ' : ℝ × ℝ → setBoundary A := fun p => Θ (p.1, η * p.2)
  have hΘ' : Continuous Θ' := hΘ.comp (by fun_prop)
  have hinj : ∀ a, InjOn Θ' (Ioo a (a + 1) ×ˢ Ioo (-1) 1) := fun a p hp q hq h => by
    obtain ⟨n, hn⟩ := hΘi (p.1, η * p.2) (q.1, η * q.2)
      ((hscale _ (abs_le.2 ⟨hp.2.1.le, hp.2.2.le⟩)).trans hη1)
      ((hscale _ (abs_le.2 ⟨hq.2.1.le, hq.2.2.le⟩)).trans hη1) h
    obtain ⟨h1, h2⟩ := Prod.mk.inj hn
    dsimp only at h1 h2
    have hn0 : n = 0 := by
      have hl : (n : ℝ) < 1 := by linarith [hp.1.1, hq.1.2]
      have hg : (-1 : ℝ) < n := by linarith [hp.1.2, hq.1.1]
      have : n < 1 := by exact_mod_cast hl
      have : -1 < n := by exact_mod_cast hg
      omega
    subst hn0
    rw [zpow_zero, one_mul] at h2
    exact Prod.ext (by simpa using h1.symm) (mul_left_cancel₀ hη.ne' h2.symm)
  refine ⟨Θ', hΘ', fun x => ?_, hinj, fun a W hWa hW => ?_, fun p hp hpQ => ?_⟩
  · show (Θ (x, η * 0) : E) = _
    rw [mul_zero, hΘ0]
  · exact isOpen_image_of_planeCharts
      (fun z => ⟨Complex.equivRealProdCLM.symm.toHomeomorph.toOpenPartialHomeomorph, mem_univ z⟩)
      (hasPlaneCharts_setBoundary hM) hW hΘ'.continuousOn ((hinj a).mono hWa)
  · obtain ⟨u, hu⟩ := heU.ge (show j (p.1, η * p.2) ∈ Subtype.val ⁻¹' Q ∩ U from
      ⟨hpQ, hin _ _ (hscale _ hp)⟩)
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    have hval : (Θ (p.1, η * p.2)) = Θ (θ / (2 * π), 0) := by
      refine Subtype.ext ?_
      rw [hΘ0]
      show _ = ((e (Circle.exp (2 * π * (θ / (2 * π)))) : A) : E)
      rw [mul_div_cancel₀ _ (by positivity), hu]
    obtain ⟨n, hn⟩ := hΘi (p.1, η * p.2) (θ / (2 * π), 0) ((hscale _ hp).trans hη1) (by simp) hval
    have h2 := (Prod.mk.inj hn).2
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h2.symm).resolve_left (zpow_ne_zero _ hε0))).resolve_left
      hη.ne'

end Manifold3.Hyperbolisation

end
