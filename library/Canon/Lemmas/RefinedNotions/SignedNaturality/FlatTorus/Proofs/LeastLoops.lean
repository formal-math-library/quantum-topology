/-
Loops whose domain is as small as possible at a generator have a constant domain.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Edges.Proofs.StepGuard
import Canon.Lemmas.FloerAnalysis.BP.CrossingMeasure
import Canon.Lemmas.FloerAnalysis.HS.SlideCrossings

/-!
# Loops with least point measure

Let the domain of a class of discs from a generator to itself be at least `m`, and let its point
measure at the generator be that of the constant `m`.  Then it is `m` in the four quarters at each
point of the generator.  So it does not jump across any circle, and it is constant.

## Main results

* `RefinedNotions.SignedNaturality.eq_of_pointMeasure`: the domain.
-/

open Set Filter Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis Manifold3

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {D : PointedDiagram} {r : Fin D.d → D.Surface} {m : ℤ} {g : D.Surface → ℤ}

/-- Each quarter at a point of a tuple of crossings has the least value. -/
theorem quadrantPoint_eq_of_pointMeasure
    (hg : ∀ z ∉ (⋃ k, range (D.lower k)) ∪ ⋃ k, range (D.upper k),
      ∀ w ∈ connectedComponentIn ((⋃ k, range (D.lower k)) ∪ ⋃ k, range (D.upper k))ᶜ z,
        g w = g z)
    (hle : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), m ≤ g p)
    (hm : pointMeasure (range ∘ D.lower) (range ∘ D.upper) g (SymmetricProductSpace.mk r) ≤ D.d * m)
    (hr : ∀ k, IsCrossing (range ∘ D.lower) (range ∘ D.upper) (r k)) {k : Fin D.d}
    {c : OpenPartialHomeomorph (univ : Set D.Surface) ℂ} (hc : IsCrossingChart univ
      (curveUnion (range ∘ D.lower)) (curveUnion (range ∘ D.upper)) (r k) c) (l : ZMod 4) :
    g (quadrantPoint c l) = m := by
  have hl : ∀ {p} {c : OpenPartialHomeomorph (univ : Set D.Surface) ℂ}, IsCrossingChart univ
      (curveUnion (range ∘ D.lower)) (curveUnion (range ∘ D.upper)) p c → ∀ l ∈ Finset.univ,
        (m : ℚ) ≤ g (quadrantPoint c l) := fun h l _ => by
    exact_mod_cast hle _ (quadrantPoint_mem_offCurves h l)
  have h4 : ∑ _l : ZMod 4, (m : ℚ) = 4 * m := by simp [ZMod.card]
  have h1 : ∀ k ∈ Finset.univ,
      (m : ℚ) ≤ pointMeasureAt (range ∘ D.lower) (range ∘ D.upper) g (r k) := fun k _ => by
    obtain ⟨c, hc⟩ := hr k
    rw [BP.pointMeasureAt_eq_of_chart (a := range ∘ D.lower) (b := range ∘ D.upper) hg hc,
      le_div_iff₀ (by norm_num), mul_comm, ← h4]
    exact Finset.sum_le_sum (hl hc)
  rw [pointMeasure, SymmetricProductSpace.points_mk, Multiset.map_coe, Multiset.sum_coe,
    List.map_ofFn, List.sum_ofFn] at hm
  have h2 := (Finset.sum_eq_sum_iff_of_le h1).1 (le_antisymm (Finset.sum_le_sum h1)
    (hm.trans (by simp))) k (Finset.mem_univ k)
  rw [BP.pointMeasureAt_eq_of_chart (a := range ∘ D.lower) (b := range ∘ D.upper) hg hc,
    eq_div_iff (by norm_num), mul_comm, ← h4] at h2
  exact_mod_cast ((Finset.sum_eq_sum_iff_of_le (hl hc)).1 h2 l (Finset.mem_univ l)).symm

/-- **Loops with least point measure** have a constant domain. -/
theorem eq_of_pointMeasure [Subsingleton (Fin D.k)] {x : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 x.1}
    (hg : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ g)
    (hle : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), m ≤ g p)
    (hm : pointMeasure (range ∘ D.lower) (range ∘ D.upper) g x.1 ≤ D.d * m) :
    ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), g p = m := by
  have ha := D.isCurveFamily_lower
  have hb := D.isCurveFamily_upper
  have hP := hg.isPeriodicDomain (fun i => (D.isClosed_circles i).1)
    (fun i => (D.isClosed_circles i).2) (B := ∅) (by simp)
  have hreg := DomainBoundary.eq_on_regions_of_isPeriodicDomain hP
  obtain ⟨r, hr, hx⟩ := x.2.1
  have hrc : ∀ k, IsCrossing (range ∘ D.lower) (range ∘ D.upper) (r k) := fun k =>
    D.isCrossing_of_mem_points x (hx ▸ SymmetricProductSpace.mem_points_mk.2 ⟨k, rfl⟩)
  rw [← hx] at hm
  have key : ∀ k, ∃ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), g q = m ∧
      ∃ θ, D.lower k (Circle.exp θ) ∉ circleSet D.upper ∧ HasJump g (D.lower k) θ 0 := by
    intro k
    obtain ⟨u, hu⟩ := hr k
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    obtain ⟨c, -, hc0, hz⟩ := hrc k
    obtain ⟨j, v, hv⟩ := mem_iUnion.1 ((hz 0 (by simp)).2.2 rfl)
    rw [hc0] at hv
    obtain ⟨φ, rfl⟩ := Circle.exp_surjective v
    obtain ⟨ρ, σ, Ψ, hρ, -, -, -, hΨ, -, hpar, -, hax⟩ := exists_straightening_crossing (n := 1)
      one_ne_zero ha hb D.crosses ha.contMDiff hb.contMDiff (hu.trans hv.symm) (U := univ) univ_mem
    have hc := CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax
    have hq := quadrantPoint_eq_of_pointMeasure hreg hle hm hrc (k := k) (hu ▸ hc)
    have hJ := (DomainBoundary.eventually_hasJump_crossing ha hb hreg hΨ hρ hpar hax).1
    rw [hq, hq, sub_self] at hJ
    have hoff : ∀ᶠ t in 𝓝[>] θ, D.lower k (Circle.exp t) ∉ circleSet D.upper := by
      filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right θ hρ)] with t ht h
      have h0 : 0 < (t - θ) / ρ := div_pos (sub_pos.2 ht.1) hρ
      have h1 : |(t - θ) / ρ| < 1 := by
        rw [abs_of_pos h0, div_lt_one hρ]
        linarith [ht.2]
      have hmem : (((t - θ) / ρ : ℝ) : ℂ) ∈ Ψ.target := by
        rwa [hΨ.target_eq, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      rw [show t = θ + ρ * ((t - θ) / ρ) by field_simp; ring, ← hpar _ h1] at h
      have := (hax _ (Ψ.map_target hmem)).2.1 h
      rw [Ψ.right_inv hmem, Complex.ofReal_re] at this
      exact h0.ne' this
    obtain ⟨t, h₁, h₂⟩ := (hJ.and hoff).exists
    exact ⟨_, quadrantPoint_mem_offCurves hc 0, hq 0, t, h₂, h₁⟩
  have hconst := fun {p q} => D.eq_of_forall_hasJump_zero_lower (f := g) (p := p) (q := q)
    (fun p hp => hg.eventually_eq ha hb hp) fun k θ hθ => by
      obtain ⟨n, hn⟩ := exists_hasJump_of_isPeriodicDomain ha hb D.crosses hP k
      obtain ⟨-, -, -, t, h₁, h₂⟩ := key k
      rw [h₂.unique (hn t h₁)]
      exact hn θ fun h => (mem_iUnion.1 h).elim hθ
  obtain ⟨q, hq, hqm, -⟩ := key ⟨0, D.d_pos⟩
  exact fun p hp => (hconst hp hq).trans hqm

end RefinedNotions.SignedNaturality
