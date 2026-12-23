/-
The change of the winding of the self-incidence between two triangles with the same vertices.
-/
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.CrossingTurns
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.TriangleSelfIncidence
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.TurnJumps

/-!
# The self-incidence along translates

Two triangles with the same vertices have angles on the edges that differ at the ends by turns.
The pair increments of the edges are then affine in the turns, but for the products of the turns
of two edges with the intersection numbers of the curves.  As the edges of either triangle have no
increment with a closed curve of the first family, only the product of the turns on the second and
third families remains: the square of the difference.

## Main definitions

* `FloerAnalysis.IND.HasPushedCrossings`: full pair increments count crossings after the push.

## Main results

* `FloerAnalysis.IND.exists_hasPushedCrossings`: they do for small times.
* `FloerAnalysis.IND.pushBox_add_turns`: a box with turns added at the ends.
* `FloerAnalysis.IND.exists_selfIncidence_shift`: the change of the winding.
-/

noncomputable section

namespace FloerAnalysis

namespace IND

open Set Filter Metric HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ModelDisk
  SymmetricProductSpace Increment TransverseField
open scoped Manifold ContDiff Topology Real

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- The pair increment of a whole curve of `e` with a whole pushed curve of `g` is `-2πi` times
their intersection number. -/
def HasPushedCrossings (f : S → S) (e g : Fin d → Circle → S) : Prop :=
  ∀ i j, ∀ p q : ℝ, AvoidsAt (e i) (f ∘ g j) p → AvoidsAt (f ∘ g j) (e i) q →
    pairIncrement (e i ∘ Circle.exp) ((f ∘ g j) ∘ Circle.exp) p (p + 2 * π) q (q + 2 * π) =
      -(algebraicIntersection (e i) (g j) : ℂ) * (2 * π * Complex.I)

/-- Pushes by small times have crossings that count. -/
theorem exists_hasPushedCrossings {Φ : ℝ → S → S} {V : S → ℂ} (hΦ : IsPush Φ V)
    {e g : Fin d → Circle → S} (he : IsCurveFamily e) (hg : IsCurveFamily g) (heg : Crosses e g) :
    ∃ ε > 0, ∀ s : ℝ, |s| < ε → HasPushedCrossings (Φ s) e g := by
  have h : ∀ᶠ s : ℝ in 𝓝 0, HasPushedCrossings (Φ s) e g := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    obtain ⟨ε, hε, h⟩ := exists_pairIncrement_pushed hΦ he hg heg i j
    filter_upwards [ball_mem_nhds (0 : ℝ) hε] with s hs p q hp hq
    exact h s (by rwa [mem_ball, Real.dist_eq, sub_zero] at hs) p q hp hq
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 h
  exact ⟨ε, hε, fun s hs => h (by rwa [Real.dist_eq, sub_zero])⟩

/-- **A box with turns added at both ends** is affine in the turns but for their products with
the crossings. -/
theorem pushBox_add_turns {m m' : ℕ} {f : S → S} (hf : Continuous f) {e : Fin m → Circle → S}
    {e' : Fin m' → Circle → S} (he : ∀ k, Continuous (e k)) (he' : ∀ l, Continuous (e' l))
    {x₀ x₁ : Fin m → ℝ} {y₀ y₁ : Fin m' → ℝ}
    (hx : ∀ k l, AvoidsAt (e k) (f ∘ e' l) (x₀ k) ∧ AvoidsAt (e k) (f ∘ e' l) (x₁ k))
    (hy : ∀ k l, AvoidsAt (f ∘ e' l) (e k) (y₀ l) ∧ AvoidsAt (f ∘ e' l) (e k) (y₁ l))
    {J : Fin m → Fin m' → ℤ} (hJ : ∀ k l, pairIncrement (e k ∘ Circle.exp)
      ((f ∘ e' l) ∘ Circle.exp) (x₀ k) (x₀ k + 2 * π) (y₀ l) (y₀ l + 2 * π) =
        -(J k l : ℂ) * (2 * π * Complex.I))
    (μ : Fin m → ℤ) (ν : Fin m' → ℤ) :
    pushBox f e e' x₀ (fun k => x₁ k + μ k * (2 * π)) y₀ (fun l => y₁ l + ν l * (2 * π)) =
      pushBox f e e' x₀ x₁ y₀ y₁ +
        ∑ k, (μ k : ℂ) * ∑ l, pairIncrement (e k ∘ Circle.exp) ((f ∘ e' l) ∘ Circle.exp)
          (x₀ k) (x₀ k + 2 * π) (y₀ l) (y₁ l) +
        ∑ l, (ν l : ℂ) * ∑ k, pairIncrement (e k ∘ Circle.exp) ((f ∘ e' l) ∘ Circle.exp)
          (x₀ k) (x₁ k) (y₀ l) (y₀ l + 2 * π) -
        ((∑ k, ∑ l, μ k * ν l * J k l : ℤ) : ℂ) * (2 * π * Complex.I) := by
  have hone : ∀ k l, pairIncrement (e k ∘ Circle.exp) ((f ∘ e' l) ∘ Circle.exp)
      (x₀ k) (x₁ k + μ k * (2 * π)) (y₀ l) (y₁ l + ν l * (2 * π)) =
      pairIncrement (e k ∘ Circle.exp) ((f ∘ e' l) ∘ Circle.exp) (x₀ k) (x₁ k) (y₀ l) (y₁ l) +
        μ k * pairIncrement (e k ∘ Circle.exp) ((f ∘ e' l) ∘ Circle.exp)
          (x₀ k) (x₀ k + 2 * π) (y₀ l) (y₁ l) +
        ν l * pairIncrement (e k ∘ Circle.exp) ((f ∘ e' l) ∘ Circle.exp)
          (x₀ k) (x₁ k) (y₀ l) (y₀ l + 2 * π) -
        μ k * ν l * J k l * (2 * π * Complex.I) := fun k l => by
    rw [pairIncrement_add_turns (he k) (hf.comp (he' l)) (hx k l).1 (hx k l).2 (hy k l).1
      (hy k l).2, hJ]
    ring
  simp only [pushBox, hone, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun k l => (ν l : ℂ) * pairIncrement (e k ∘ Circle.exp)
    ((f ∘ e' l) ∘ Circle.exp) (x₀ k) (x₁ k) (y₀ l) (y₀ l + 2 * π))]
  push_cast
  simp only [Finset.sum_mul]

variable {a b c : Fin d → Circle → S} {x y v : SymmetricProductSpace S d}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {Φ : ℝ → S → S} {V : S → ℂ}

/-- **The change of the winding of the self-incidence** from a triangle to another one with the
same vertices is the change of the windings about the pushed points of the first vertex, a value
linear in the turns, and the product of the turns with the crossings of the second and the third
family. -/
theorem exists_selfIncidence_shift (hΦ : IsPush Φ V) (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hVa : ∀ k t, V (a k t) ≠ 0) (hVb : ∀ k t, V (b k t) ≠ 0)
    (hVc : ∀ k t, V (c k t) ≠ 0)
    (hu : IsWhitneyTriangle (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) x y v u) {W : Set S} {s : ℝ}
    (hs : IsSmallTime Φ a b c W s) (hxW : ∀ p ∈ points x, p ∈ W) (hyW : ∀ p ∈ points y, p ∈ W)
    (hvW : ∀ p ∈ points v, p ∈ W) (haW : ∀ l, a l 1 ∈ W)
    (hca : HasPushedCrossings (Φ s) c a) (hba : HasPushedCrossings (Φ s) b a)
    (hbc : HasPushedCrossings (Φ s) b c) {px : Fin d → S} (hpx : mk px = x)
    {va vc vb : Fin d → ℝ → ℝ}
    (hva : IsBoundaryLift a u (-(π / 2)) (π / 2) va) (hvc : IsBoundaryLift c u (π / 2) π vc)
    (hvb : IsBoundaryLift b u π (3 * π / 2) vb) {n : S → ℤ}
    (hn : ∀ w, (∀ k t, a k t ≠ w) → (∀ k t, b k t ≠ w) → (∀ k t, c k t ≠ w) →
      HasWindingAt w u (n w))
    {FR : ℂ → ℂ} (hFR : IsGlued (closedBall 0 1) (diskExtension u) (diskExtension u)
      (fun φ z => selfIncidence V φ.1 (diskExtension u z)) FR) {nR : ℤ}
    (hnR : HasWinding FR nR) :
    ∃ αa αb αc : Fin d → ℂ, ∀ (u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)),
      IsWhitneyTriangle (torus fun k => range (a k)) (torus fun k => range (b k))
        (torus fun k => range (c k)) x y v u' →
      ∀ (va' vc' vb' : Fin d → ℝ → ℝ) (ma mb mc : Fin d → ℤ),
      HasTurnedLifts a b c u u' va vc vb va' vc' vb' ma mb mc → ∀ n' : S → ℤ,
      (∀ w, (∀ k t, a k t ≠ w) → (∀ k t, b k t ≠ w) → (∀ k t, c k t ≠ w) →
        HasWindingAt w u' (n' w)) →
      ∀ (FR' : ℂ → ℂ) (nR' : ℤ), IsGlued (closedBall 0 1) (diskExtension u') (diskExtension u')
        (fun φ z => selfIncidence V φ.1 (diskExtension u' z)) FR' → HasWinding FR' nR' →
      ((nR' - nR : ℤ) : ℂ) * (2 * π * Complex.I) =
        ((∑ k, (n' (Φ s (px k)) - n (Φ s (px k))) + ∑ k, (n' (Φ (-s) (px k)) - n (Φ (-s) (px k))) +
          ∑ k, ∑ l, mb k * mc l * algebraicIntersection (b k) (c l) : ℤ) : ℂ) *
            (2 * π * Complex.I) +
          (∑ k, (ma k : ℂ) * αa k + ∑ k, (mb k : ℂ) * αb k + ∑ k, (mc k : ℂ) * αc k) := by
  have hs0 := hs.ne_zero
  set U : Set S := (⋃ k, range (a k)) ∪ ((⋃ k, range (b k)) ∪ ⋃ k, range (c k)) with hU
  have hΦs : Continuous (Φ s) := hΦ.continuous.comp (Continuous.prodMk_right s)
  have h01 : -(π / 2) ≤ π / 2 := ModelDisk.neg_pi_div_two_le_pi_div_two
  have h12 : π / 2 ≤ π := by linarith [Real.pi_pos]
  have h23 : π ≤ 3 * π / 2 := by linarith [Real.pi_pos]
  obtain ⟨hfx, hfy, hfv⟩ := diskExtension_vertices hu
  have hx₀ : diskExtension u (Complex.exp ((-(π / 2) : ℝ) * Complex.I)) = x := by
    rw [ModelDisk.exp_neg_pi_div_two_mul_I, hfx]
  have hv₁ : diskExtension u (Complex.exp ((π / 2 : ℝ) * Complex.I)) = v := by
    rw [ModelDisk.exp_pi_div_two_mul_I', hfv]
  have hy₂ : diskExtension u (Complex.exp ((π : ℝ) * Complex.I)) = y := by
    rw [Complex.exp_pi_mul_I, hfy]
  have hx₃ : diskExtension u (Complex.exp ((3 * π / 2 : ℝ) * Complex.I)) = x := by
    rw [ModelDisk.exp_three_pi_div_two_mul_I, hfx]
  have ea := ends_mem_of_isBoundaryLift h01 hva hx₀ hv₁ hxW hvW
  have ec := ends_mem_of_isBoundaryLift h12 hvc hv₁ hy₂ hvW hyW
  have eb := ends_mem_of_isBoundaryLift h23 hvb hy₂ hx₃ hyW hxW
  have hUa : ∀ k, range (a k) ⊆ U := fun k _ hp => Or.inl (mem_iUnion.2 ⟨k, hp⟩)
  have hUb : ∀ k, range (b k) ⊆ U := fun k _ hp => Or.inr (Or.inl (mem_iUnion.2 ⟨k, hp⟩))
  have hUc : ∀ k, range (c k) ⊆ U := fun k _ hp => Or.inr (Or.inr (mem_iUnion.2 ⟨k, hp⟩))
  -- points of `W` avoid pushed curves and pushed points of `W` the curves
  have havl : ∀ {γ δ : Circle → S} {t : ℝ}, γ (Circle.exp t) ∈ W → range δ ⊆ U →
      AvoidsAt γ (Φ s ∘ δ) t := fun {γ δ t} hγ hδ r =>
    hs.points.ne hΦ.apply_zero hs0 le_rfl hγ (hδ (mem_range_self r))
  have havr : ∀ {γ δ : Circle → S} {t : ℝ}, δ (Circle.exp t) ∈ W → range γ ⊆ U →
      AvoidsAt (Φ s ∘ δ) γ t := fun {γ δ t} hδ hγ r =>
    (hs.points.symm.ne hΦ.apply_zero hs0 le_rfl (hγ (mem_range_self r)) hδ).symm
  have ha₀ : ∀ l, a l (Circle.exp 0) ∈ W := fun l => by rw [Circle.exp_zero]; exact haW l
  have ha₂ : ∀ l, a l (Circle.exp (0 + 2 * π)) ∈ W := fun l => by
    rw [zero_add, Circle.exp_two_pi]; exact haW l
  -- a box of two edges with turns
  have hbox : ∀ {e g : Fin d → Circle → S} {x₀ x₁ y₀ y₁ : Fin d → ℝ}, IsCurveFamily e →
      IsCurveFamily g → HasPushedCrossings (Φ s) e g → (∀ k, range (e k) ⊆ U) →
      (∀ l, range (g l) ⊆ U) →
      (∀ k, e k (Circle.exp (x₀ k)) ∈ W ∧ e k (Circle.exp (x₁ k)) ∈ W) →
      (∀ l, g l (Circle.exp (y₀ l)) ∈ W ∧ g l (Circle.exp (y₁ l)) ∈ W) →
      ∀ μ ν : Fin d → ℤ,
      pushBox (Φ s) e g x₀ (fun k => x₁ k + μ k * (2 * π)) y₀ (fun l => y₁ l + ν l * (2 * π)) =
      pushBox (Φ s) e g x₀ x₁ y₀ y₁ +
        ∑ k, (μ k : ℂ) * ∑ l, pairIncrement (e k ∘ Circle.exp) ((Φ s ∘ g l) ∘ Circle.exp)
          (x₀ k) (x₀ k + 2 * π) (y₀ l) (y₁ l) +
        ∑ l, (ν l : ℂ) * ∑ k, pairIncrement (e k ∘ Circle.exp) ((Φ s ∘ g l) ∘ Circle.exp)
          (x₀ k) (x₁ k) (y₀ l) (y₀ l + 2 * π) -
        ((∑ k, ∑ l, μ k * ν l * algebraicIntersection (e k) (g l) : ℤ) : ℂ) *
          (2 * π * Complex.I) :=
    fun {e g x₀ x₁ y₀ y₁} he hg hcr heU hgU hx hy μ ν => pushBox_add_turns hΦs he.continuous
      hg.continuous (fun k l => ⟨havl (hx k).1 (hgU l), havl (hx k).2 (hgU l)⟩)
      (fun k l => ⟨havr (hy l).1 (heU k), havr (hy l).2 (heU k)⟩)
      (fun k l => hcr k l _ _ (havl (hx k).1 (hgU l)) (havr (hy l).1 (heU k))) μ ν
  refine ⟨fun l => -((∑ k, pairIncrement (c k ∘ Circle.exp) ((Φ s ∘ a l) ∘ Circle.exp)
      (vc k (π / 2)) (vc k π) (va l (-(π / 2))) (va l (-(π / 2)) + 2 * π)) +
    ∑ k, pairIncrement (b k ∘ Circle.exp) ((Φ s ∘ a l) ∘ Circle.exp)
      (vb k π) (vb k (3 * π / 2)) (va l (-(π / 2))) (va l (-(π / 2)) + 2 * π)),
    fun k => -((∑ l, pairIncrement (b k ∘ Circle.exp) ((Φ s ∘ a l) ∘ Circle.exp)
      (vb k π) (vb k π + 2 * π) (va l (-(π / 2))) (va l (π / 2))) +
    ∑ l, pairIncrement (b k ∘ Circle.exp) ((Φ s ∘ c l) ∘ Circle.exp)
      (vb k π) (vb k π + 2 * π) (vc l (π / 2)) (vc l π)),
    fun k => -((∑ l, pairIncrement (c k ∘ Circle.exp) ((Φ s ∘ a l) ∘ Circle.exp)
      (vc k (π / 2)) (vc k (π / 2) + 2 * π) (va l (-(π / 2))) (va l (π / 2))) +
    ∑ j, pairIncrement (b j ∘ Circle.exp) ((Φ s ∘ c k) ∘ Circle.exp)
      (vb j π) (vb j (3 * π / 2)) (vc k (π / 2)) (vc k (π / 2) + 2 * π)), ?_⟩
  intro u' hu' va' vc' vb' ma mb mc H n' hn' FR' nR' hFR' hnR'
  -- the edges of either triangle have no increment with a closed curve of the first family
  have hzero : ∀ l, ∑ k, mb k * algebraicIntersection (b k) (a l) +
      ∑ k, mc k * algebraicIntersection (c k) (a l) = 0 := by
    intro l
    have h₀ := pushBox_closed_sum_eq_zero hΦ ha hb hc hu hs hxW hyW hvW hva hvc hvb
      (ha.continuous l) (hUa l) (ha₀ l)
    have h₁ := pushBox_closed_sum_eq_zero hΦ ha hb hc hu' hs hxW hyW hvW H.first' H.third'
      H.second' (ha.continuous l) (hUa l) (ha₀ l)
    simp only [H.first_start, H.third_start, H.second_start, H.first_end, H.third_end,
      H.second_end] at h₁
    have hclosed : ∀ {e : Fin d → Circle → S} {x₀ x₁ : Fin d → ℝ}, IsCurveFamily e →
        (∀ k, range (e k) ⊆ U) →
        (∀ k, e k (Circle.exp (x₀ k)) ∈ W ∧ e k (Circle.exp (x₁ k)) ∈ W) →
        ∀ J : Fin d → ℤ, (∀ k, pairIncrement (e k ∘ Circle.exp) ((Φ s ∘ a l) ∘ Circle.exp)
          (x₀ k) (x₀ k + 2 * π) 0 (0 + 2 * π) = -(J k : ℂ) * (2 * π * Complex.I)) →
        ∀ μ : Fin d → ℤ,
        pushBox (Φ s) e (fun _ : Fin 1 => a l) x₀ (fun k => x₁ k + μ k * (2 * π))
            (fun _ => 0) (fun _ => 0 + 2 * π) =
          pushBox (Φ s) e (fun _ : Fin 1 => a l) x₀ x₁ (fun _ => 0) (fun _ => 0 + 2 * π) -
            ((∑ k, μ k * J k : ℤ) : ℂ) * (2 * π * Complex.I) := by
      intro e x₀ x₁ he heU hx J hJ μ
      have h := pushBox_add_turns (m' := 1) hΦs he.continuous (e' := fun _ : Fin 1 => a l)
        (fun _ => ha.continuous l) (x₀ := x₀) (x₁ := x₁) (y₀ := fun _ => (0 : ℝ))
        (y₁ := fun _ => 0 + 2 * π)
        (fun k _ => ⟨havl (hx k).1 (hUa l), havl (hx k).2 (hUa l)⟩)
        (fun k _ => ⟨havr (ha₀ l) (heU k), havr (ha₂ l) (heU k)⟩)
        (J := fun k _ => J k) (fun k _ => hJ k) μ 0
      simp only [Pi.zero_apply, Int.cast_zero, zero_mul, add_zero, Finset.sum_const_zero,
        mul_zero, Fin.sum_univ_one, hJ] at h
      rw [h]
      push_cast
      simp only [neg_mul, mul_neg, Finset.sum_neg_distrib, Finset.sum_mul, ← mul_assoc]
      exact sub_zero _
    have hJa : ∀ k, pairIncrement (a k ∘ Circle.exp) ((Φ s ∘ a l) ∘ Circle.exp)
        (va k (-(π / 2))) (va k (-(π / 2)) + 2 * π) 0 (0 + 2 * π) =
          -((0 : ℤ) : ℂ) * (2 * π * Complex.I) := fun k => by
      rw [pairIncrement_eq_zero ((ha.continuous k).comp Circle.exp.continuous)
        ((hΦs.comp (ha.continuous l)).comp Circle.exp.continuous) fun p _ =>
          hs.first.ne hΦ.apply_zero hs0 le_rfl (mem_iUnion.2 ⟨k, mem_range_self _⟩)
            (mem_iUnion.2 ⟨l, mem_range_self _⟩)]
      simp
    rw [hclosed ha hUa ea (fun _ => 0) hJa,
      hclosed hc hUc ec _ (fun k => hca k l _ _ (havl (ec k).1 (hUa l)) (havr (ha₀ l) (hUc k))),
      hclosed hb hUb eb _ (fun k => hba k l _ _ (havl (eb k).1 (hUa l)) (havr (ha₀ l) (hUb k)))]
      at h₁
    simp only [mul_zero, Finset.sum_const_zero, Int.cast_zero, zero_mul, sub_zero] at h₁
    have e : ((∑ k, mb k * algebraicIntersection (b k) (a l) +
        ∑ k, mc k * algebraicIntersection (c k) (a l) : ℤ) : ℂ) * (2 * π * Complex.I) = 0 := by
      push_cast at h₁ ⊢
      linear_combination h₀ - h₁
    exact_mod_cast (mul_eq_zero.1 e).resolve_right Complex.two_pi_I_ne_zero
  have e₀ := selfIncidence_winding_eq hΦ ha hb hc hVa hVb hVc hu hs hxW hyW hvW hpx hva hvc hvb hn
    hFR hnR
  have e₁ := selfIncidence_winding_eq hΦ ha hb hc hVa hVb hVc hu' hs hxW hyW hvW hpx H.first'
    H.third' H.second' hn' hFR' hnR'
  simp only [H.first_start, H.third_start, H.second_start, H.first_end, H.third_end,
    H.second_end] at e₁
  rw [hbox hc ha hca hUc hUa ec ea mc ma, hbox hb ha hba hUb hUa eb ea mb ma,
    hbox hb hc hbc hUb hUc eb ec mb mc] at e₁
  have hkill : ∑ k, ∑ l, mb k * ma l * algebraicIntersection (b k) (a l) +
      ∑ k, ∑ l, mc k * ma l * algebraicIntersection (c k) (a l) = 0 := by
    rw [Finset.sum_comm, Finset.sum_comm (f := fun k l => mc k * ma l *
      algebraicIntersection (c k) (a l)), ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [← mul_zero (ma l), ← hzero l, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun k _ => by ring
  have hkill' := congrArg (Int.cast : ℤ → ℂ) hkill
  simp only [mul_neg, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]
  push_cast at e₀ e₁ hkill' ⊢
  linear_combination e₁ - e₀ + (2 * π * Complex.I) * hkill'

end IND

end FloerAnalysis

end
