/-
Periodic domains and the boundaries of two-chains.
-/
import Canon.Lemmas.FloerAnalysis.MOV.SplitDomain
import Canon.Lemmas.FloerAnalysis.Naturality.PeriodicSums
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.AdmissibleWeights
import Canon.Lemmas.Sutured.DiagramCircles

/-!
# Periodic domains

A periodic domain of two crossing families of circles on a surface is an integer combination of
regions, with multiplicity zero at given points, whose boundary is a combination of whole circles.

## Main results

* `Manifold3.isPeriodicDomain_iff_boundary`: periodic domains by their boundary.
* `Sutured.BalancedDiagram.isAdmissible_iff_boundary`: admissible diagrams of sutured manifolds.
-/

open Set Filter Topology FloerAnalysis FloerAnalysis.DomainBoundary HeegaardFloer
  HeegaardFloer.CurveFamily
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b : Fin d → Circle → S} {O : Set S} {f : S → ℤ}

/-- **Periodic domains by their boundary.**  Let the families `a` and `b` of circles on a surface
cross transversally.  A function is a periodic domain exactly when it is constant on every region,
zero at the points of `O`, and its boundary is a combination of whole circles: for integers `n i` and
`m j` it is greater by `n i` just left of `a i` than just right of it, all along `a i`, and by `m j`
along `b j`. -/
theorem isPeriodicDomain_iff_boundary (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b) : IsPeriodicDomain univ (circleSet a) (circleSet b) O f ↔
      (∀ x ∉ circleSet a ∪ circleSet b,
        ∀ y ∈ connectedComponentIn (circleSet a ∪ circleSet b)ᶜ x, f y = f x) ∧
      (∀ y ∈ O, f y = 0) ∧
      ∃ n m : Fin d → ℤ,
        (∀ i θ, a i (Circle.exp θ) ∉ circleSet b → HasJump f (a i) θ (n i)) ∧
        ∀ j θ, b j (Circle.exp θ) ∉ circleSet a → HasJump f (b j) θ (m j) := by
  constructor
  · intro h
    choose n hn using exists_hasJump_of_isPeriodicDomain ha hb hab h
    choose m hm using exists_hasJump_of_isPeriodicDomain hb ha (MOV.crosses_symm hab)
      (isPeriodicDomain_swap h)
    exact ⟨eq_on_regions_of_isPeriodicDomain h, h.2.1, n, m, hn, hm⟩
  · rintro ⟨hreg, hO, n, -, hn, -⟩
    have := ChartedSpace.locallyConnectedSpace ℂ S
    refine isPeriodicDomain_of_isSplit (isSplit_of_forall_exists (isClosed_curves ha)
      (isClosed_curves hb) (fun x hx y hy => hreg x hx.2 y (by rwa [compl_eq_univ_sdiff]))
      fun p hp => ?_) hO
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hp.1
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
    obtain ⟨j, u, hju⟩ := mem_iUnion.1 hp.2
    obtain ⟨φ, rfl⟩ := Circle.exp_surjective u
    obtain ⟨r, σ, Ψ, hr, -, -, -, hΨ, -, hpar, -, hax⟩ := exists_straightening_crossing (n := 1)
      one_ne_zero ha hb hab ha.contMDiff hb.contMDiff hju.symm (U := univ) univ_mem
    have hc := CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax
    obtain ⟨hR, hL⟩ := eventually_hasJump_crossing ha hb hreg hΨ hr hpar hax
    have hoff : ∀ t, |(t - θ) / r| < 1 → t ≠ θ → a i (Circle.exp t) ∉ circleSet b :=
      fun t ht h0 hB => by
        have hu : (((t - θ) / r : ℝ) : ℂ) ∈ Ψ.target := by
          rwa [hΨ.target_eq, mem_ball_zero_iff, Complex.norm_real]
        have h1 := hpar _ ht
        rw [mul_div_cancel₀ _ hr.ne', add_sub_cancel] at h1
        have h2 := (hax _ (Ψ.map_target hu)).2.1 (h1 ▸ hB)
        rw [Ψ.right_inv hu, Complex.ofReal_re, div_eq_zero_iff] at h2
        exact h2.elim (fun h => h0 (sub_eq_zero.1 h)) hr.ne'
    obtain ⟨t, ht, htR⟩ := (hR.and (Ioo_mem_nhdsGT (lt_add_of_pos_right θ hr))).exists
    obtain ⟨t', ht', htL⟩ := (hL.and (Ioo_mem_nhdsLT (sub_lt_self θ hr))).exists
    have h1 := ht.unique (hn i t (hoff t (by
      rw [abs_lt, lt_div_iff₀ hr, div_lt_iff₀ hr]; constructor <;> linarith [htR.1, htR.2])
      htR.1.ne'))
    have h2 := ht'.unique (hn i t' (hoff t' (by
      rw [abs_lt, lt_div_iff₀ hr, div_lt_iff₀ hr]; constructor <;> linarith [htL.1, htL.2])
      htL.2.ne))
    refine ⟨_, hc, fun q hq => ?_⟩
    have hq' : ∀ j, f (q j) = f (quadrantPoint (CornerChart.onUniv Ψ) j) := fun j => by
      obtain ⟨z, hz, hzq⟩ := hq j
      exact hzq ▸ CornerChart.apply_eq_quadrantPoint hreg hc hz
    rw [sum_neg_one_pow_val_mul]
    simp only [hq']
    linarith

end Manifold3

namespace Sutured.BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

open Manifold3

/-- **Admissible diagrams.**  A balanced diagram is admissible exactly when every integer
combination `f` of regions that is zero in the regions at the boundary of the surface, of which the
boundary is a combination of whole circles and which is not zero, has positive and negative
coefficients. -/
theorem isAdmissible_iff_boundary (D : BalancedDiagram γ) :
    D.IsAdmissible ↔ ∀ f : D.Surface → ℤ,
      (∀ x ∉ circleSet D.lower ∪ circleSet D.upper,
        ∀ y ∈ connectedComponentIn (circleSet D.lower ∪ circleSet D.upper)ᶜ x, f y = f x) →
      (∀ y ∈ D.outerRegions, f y = 0) →
      (∃ n m : Fin D.size → ℤ,
        (∀ i θ, D.lower i (Circle.exp θ) ∉ circleSet D.upper → HasJump f (D.lower i) θ (n i)) ∧
        ∀ j θ, D.upper j (Circle.exp θ) ∉ circleSet D.lower → HasJump f (D.upper j) θ (m j)) →
      (∃ x ∉ circleSet D.lower ∪ circleSet D.upper, f x ≠ 0) →
      (∃ x ∉ circleSet D.lower ∪ circleSet D.upper, 0 < f x) ∧
        ∃ x ∉ circleSet D.lower ∪ circleSet D.upper, f x < 0 := by
  have key : ∀ f : D.Surface → ℤ, IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper)
      D.outerRegions f ↔ _ := fun f =>
    isPeriodicDomain_iff_boundary D.isCurveFamily_lower D.isCurveFamily_upper D.transverse
  constructor
  · intro h f h1 h2 h3 ⟨x, hx, hfx⟩
    have hf := (key f).2 ⟨h1, h2, h3⟩
    constructor
    · by_contra! hc
      exact hfx (neg_eq_zero.1 (h _ (isPeriodicDomain_neg hf)
        (fun y hy => neg_nonneg.2 (hc y hy.2)) x ⟨mem_univ x, hx⟩))
    · by_contra! hc
      exact hfx (h f hf (fun y hy => hc y hy.2) x ⟨mem_univ x, hx⟩)
  · intro h f hf h0 x hx
    by_contra hfx
    obtain ⟨h1, h2, h3⟩ := (key f).1 hf
    obtain ⟨-, y, hy, hfy⟩ := h f h1 h2 h3 ⟨x, hx.2, hfx⟩
    exact absurd (h0 y ⟨mem_univ y, hy⟩) hfy.not_ge

end Sutured.BalancedDiagram
