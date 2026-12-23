/-
The velocity of a curve which runs inside a tangle is a multiple of the velocity of the tangle.
-/
import Canon.Lemmas.Tangle.IsotopyExtension
import Canon.Tangle.Diagram

/-!
# Velocities are determined by the image, locally

A tangle is an embedded curve, so a differentiable curve which stays in the image of the tangle
near one of its parameters has there a velocity which is a multiple of the velocity of the
tangle at this point (`TangleB.exists_mem_jets_of_eventually_mem_carrier`; one-sided, for a
curve which stays in the image on one side of the parameter only:
`TangleB.exists_mem_jets_of_hasDerivWithinAt`).  In particular, if
the image of a second tangle is contained in the image of the first inside an open set, the
points of the second tangle in this set, with their velocities, are points of the first with
their velocities up to nonzero factors (`TangleB.exists_mem_jets_of_carrier_inter_subset`).
No global comparison of the two tangles is needed: they may have different numbers of
components and lie in different boxes.
-/

open Set Filter
open scoped Topology ContDiff

namespace TangleB

section Curve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Let the curve `γ` have the nonzero strict derivative `v` at `s₀`, and let the curve `β`,
with the derivative `w` at `t₀` within the set `S`, pass through `γ s₀` at `t₀` and have, at the
parameters of `S` near `t₀`, only points `γ s` with `s` as close to `s₀` as we wish.  If `S`
determines derivatives at `t₀` (an interval at one of its ends, for instance), then `w` is a
multiple of `v`. -/
theorem exists_eq_smul_of_hasDerivWithinAt {γ β : ℝ → E} {v w : E} {s₀ t₀ : ℝ} {S : Set ℝ}
    (hγ : HasStrictDerivAt γ v s₀) (hv : v ≠ 0) (hβ : HasDerivWithinAt β w S t₀)
    (hS : UniqueDiffWithinAt ℝ S t₀) (h0 : β t₀ = γ s₀)
    (hloc : ∀ ε > 0, ∀ᶠ t in 𝓝[S] t₀, ∃ s, |s - s₀| < ε ∧ β t = γ s) :
    ∃ l : ℝ, w = l • v := by
  obtain ⟨L, hL⟩ := SeparatingDual.exists_eq_one (R := ℝ) hv
  have hg : HasStrictDerivAt (fun s => L (γ s)) (1 : ℝ) s₀ := by
    have h := L.hasStrictFDerivAt.comp_hasStrictDerivAt s₀ hγ
    rwa [hL] at h
  have h1 : (1 : ℝ) ≠ 0 := one_ne_zero
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℝ, ψ = hg.localInverse (fun s => L (γ s)) 1 s₀ h1 := ⟨_, rfl⟩
  have hleft : ∀ᶠ s in 𝓝 s₀, ψ (L (γ s)) = s := hψ ▸ hg.eventually_left_inverse h1
  obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff.1 hleft
  have hψd : HasStrictDerivAt ψ (1 : ℝ)⁻¹ (L (γ s₀)) := hψ ▸ hg.to_localInverse h1
  have hσ : HasDerivWithinAt (fun t => ψ (L (β t))) ((1 : ℝ)⁻¹ * L w) S t₀ := by
    have hLβ : HasDerivWithinAt (fun t => L (β t)) (L w) S t₀ :=
      L.hasFDerivAt.comp_hasDerivWithinAt t₀ hβ
    have hψ' : HasDerivAt ψ (1 : ℝ)⁻¹ (L (β t₀)) := by
      rw [h0]
      exact hψd.hasDerivAt
    exact hψ'.comp_hasDerivWithinAt t₀ hLβ
  have hσ0 : ψ (L (β t₀)) = s₀ := by
    rw [h0]
    exact hεs (by rwa [dist_self])
  have heq : β =ᶠ[𝓝[S] t₀] fun t => γ (ψ (L (β t))) := by
    filter_upwards [hloc ε hε] with t ht
    obtain ⟨s, hs, hts⟩ := ht
    have h2 : ψ (L (γ s)) = s := hεs (by rwa [Real.dist_eq])
    rw [hts, h2]
  have hγσ : HasDerivWithinAt (fun t => γ (ψ (L (β t)))) (((1 : ℝ)⁻¹ * L w) • v) S t₀ := by
    have hγ' : HasDerivAt γ v (ψ (L (β t₀))) := by
      rw [hσ0]
      exact hγ.hasDerivAt
    exact hγ'.scomp_hasDerivWithinAt t₀ hσ
  exact ⟨(1 : ℝ)⁻¹ * L w,
    hS.eq_deriv _ hβ (hγσ.congr_of_eventuallyEq heq (by rw [hσ0, h0]))⟩

end Curve

variable {a c : ℕ}

/-- **The velocity of a curve inside a tangle, one-sided.**  A curve which has the derivative
`w` at `t₀` within the set `S`, passes through a point of the tangle `T` at `t₀` and stays in
the image of `T` at the parameters of `S` near `t₀` has a derivative `w` which is a multiple of
the velocity of `T` at this point, if `S` determines derivatives at `t₀`. -/
theorem exists_mem_jets_of_hasDerivWithinAt (T : TangleB a c) {β : ℝ → ℝ × ℝ × ℝ}
    {w : ℝ × ℝ × ℝ} {S : Set ℝ} {t₀ : ℝ} (hβ : HasDerivWithinAt β w S t₀)
    (hS : UniqueDiffWithinAt ℝ S t₀) (h0 : β t₀ ∈ T.carrier)
    (hmem : ∀ᶠ t in 𝓝[S] t₀, β t ∈ T.carrier) :
    ∃ (l : ℝ) (v : ℝ × ℝ × ℝ), (β t₀, v) ∈ T.jets ∧ w = l • v := by
  rcases h0 with hp | hp
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    obtain ⟨s₀, hs₀, e⟩ := hi
    have hγ : HasStrictDerivAt (T.arc i) (deriv (T.arc i) s₀) s₀ :=
      (T.arc_contDiff i).contDiffAt.hasStrictDerivAt (by simp)
    obtain ⟨l, hl⟩ := exists_eq_smul_of_hasDerivWithinAt hγ (T.arc_deriv_ne_zero i s₀ hs₀) hβ hS
      e.symm fun ε hε => by
        obtain ⟨U, hU, hUa, hUc⟩ := T.arc_separated i hs₀ hε
        have hβU : ∀ᶠ t in 𝓝[S] t₀, β t ∈ U := hβ.continuousWithinAt (by rw [← e]; exact hU)
        filter_upwards [hβU, hmem] with t htU htc
        rcases htc with htc | htc
        · obtain ⟨i', hi'⟩ := mem_iUnion.1 htc
          obtain ⟨t', ht', e'⟩ := hi'
          obtain ⟨rfl, hlt⟩ := hUa i' t' ht' (by rw [e']; exact htU)
          exact ⟨t', hlt, e'.symm⟩
        · obtain ⟨j, hj⟩ := mem_iUnion.1 htc
          obtain ⟨t', e'⟩ := hj
          exact absurd (by rw [e']; exact htU) (hUc j t')
    exact ⟨l, _, Or.inl ⟨i, s₀, hs₀, by rw [e]⟩, hl⟩
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hp
    obtain ⟨s₀, e⟩ := hk
    have hγ : HasStrictDerivAt (T.circle k) (deriv (T.circle k) s₀) s₀ :=
      (T.circle_contDiff k).contDiffAt.hasStrictDerivAt (by simp)
    obtain ⟨l, hl⟩ := exists_eq_smul_of_hasDerivWithinAt hγ (T.circle_deriv_ne_zero k s₀) hβ hS
      e.symm fun ε hε => by
        obtain ⟨U, hU, hUa, hUc⟩ := T.circle_separated k s₀ hε
        have hβU : ∀ᶠ t in 𝓝[S] t₀, β t ∈ U := hβ.continuousWithinAt (by rw [← e]; exact hU)
        filter_upwards [hβU, hmem] with t htU htc
        rcases htc with htc | htc
        · obtain ⟨i, hi⟩ := mem_iUnion.1 htc
          obtain ⟨t', ht', e'⟩ := hi
          exact absurd (by rw [e']; exact htU) (hUa i t' ht')
        · obtain ⟨k', hk'⟩ := mem_iUnion.1 htc
          obtain ⟨t', e'⟩ := hk'
          obtain ⟨rfl, m, hm⟩ := hUc k' t' (by rw [e']; exact htU)
          refine ⟨t' - m, hm, ?_⟩
          rw [← e', ← T.circle_add_int k' (t' - m) m, sub_add_cancel]
    exact ⟨l, _, Or.inr ⟨k, s₀, by rw [e]⟩, hl⟩

/-- **The velocity of a curve inside a tangle.**  A curve which is differentiable at `t₀` and
stays in the image of the tangle `T` near `t₀` has at `t₀` a velocity which is a multiple of the
velocity of `T` at this point. -/
theorem exists_mem_jets_of_eventually_mem_carrier (T : TangleB a c) {β : ℝ → ℝ × ℝ × ℝ}
    {t₀ : ℝ} (hβ : DifferentiableAt ℝ β t₀) (hmem : ∀ᶠ t in 𝓝 t₀, β t ∈ T.carrier) :
    ∃ (l : ℝ) (v : ℝ × ℝ × ℝ), (β t₀, v) ∈ T.jets ∧ deriv β t₀ = l • v :=
  T.exists_mem_jets_of_hasDerivWithinAt hβ.hasDerivAt.hasDerivWithinAt uniqueDiffWithinAt_univ
    hmem.self_of_nhds (by rwa [nhdsWithin_univ])

/-- **Velocities are determined by the image, locally.**  Let the image of the tangle `T'` be
contained in the image of the tangle `T` inside the open set `U`.  Then every point of `T'` in
`U` which is not an end point, with its velocity, is a point of `T` with its velocity up to a
nonzero factor. -/
theorem exists_mem_jets_of_carrier_inter_subset {a' c' : ℕ} {T : TangleB a c}
    {T' : TangleB a' c'} {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    (h : T'.carrier ∩ U ⊆ T.carrier) {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ T'.jets)
    (hjU : j.1 ∈ U) (h0 : j.1.2.2 ≠ 0) (h1 : j.1.2.2 ≠ T'.height) :
    ∃ l : ℝ, l ≠ 0 ∧ ∃ v, (j.1, v) ∈ T.jets ∧ j.2 = l • v := by
  rcases hj with ⟨i, t, ht, rfl⟩ | ⟨k, t, rfl⟩
  · have ht0 : t ≠ 0 := by
      rintro rfl
      rcases (T'.arc_zero_mem i).2.2.2 with hz | hz
      · exact h0 hz
      · exact h1 hz
    have ht1 : t ≠ 1 := by
      rintro rfl
      rcases (T'.arc_one_mem i).2.2.2 with hz | hz
      · exact h0 hz
      · exact h1 hz
    have hmem : ∀ᶠ τ in 𝓝 t, T'.arc i τ ∈ T.carrier := by
      have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝 t :=
        Ioo_mem_nhds (lt_of_le_of_ne ht.1 (Ne.symm ht0)) (lt_of_le_of_ne ht.2 ht1)
      have hUt : ∀ᶠ τ in 𝓝 t, T'.arc i τ ∈ U :=
        (T'.arc_contDiff i).continuous.continuousAt (hU.mem_nhds hjU)
      filter_upwards [hIoo, hUt] with τ hτ hτU
      exact h ⟨Or.inl (mem_iUnion.2 ⟨i, τ, ⟨hτ.1.le, hτ.2.le⟩, rfl⟩), hτU⟩
    obtain ⟨l, v, hv, hl⟩ := T.exists_mem_jets_of_eventually_mem_carrier
      ((T'.arc_contDiff i).differentiable (by simp)).differentiableAt hmem
    refine ⟨l, ?_, v, hv, hl⟩
    rintro rfl
    exact T'.arc_deriv_ne_zero i t ht (by rw [hl, zero_smul])
  · have hmem : ∀ᶠ τ in 𝓝 t, T'.circle k τ ∈ T.carrier := by
      have hUt : ∀ᶠ τ in 𝓝 t, T'.circle k τ ∈ U :=
        (T'.circle_contDiff k).continuous.continuousAt (hU.mem_nhds hjU)
      filter_upwards [hUt] with τ hτU
      exact h ⟨Or.inr (mem_iUnion.2 ⟨k, τ, rfl⟩), hτU⟩
    obtain ⟨l, v, hv, hl⟩ := T.exists_mem_jets_of_eventually_mem_carrier
      ((T'.circle_contDiff k).differentiable (by simp)).differentiableAt hmem
    refine ⟨l, ?_, v, hv, hl⟩
    rintro rfl
    exact T'.circle_deriv_ne_zero k t (by rw [hl, zero_smul])

end TangleB
