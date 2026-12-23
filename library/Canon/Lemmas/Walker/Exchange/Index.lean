/-
The number of irreducible meetings and the indices of the abelian ones, exchanged.
-/
import Canon.Lemmas.Walker.Exchange.Parameters
import Canon.Lemmas.Walker.Turning.Transvection

/-!
# Exchange of irreducible meetings and indices

The representations of two handlebodies move with the time `t`, and one of the two sets is moved, in
addition, by finitely many twists with the parameters `s i`.  At each of finitely many abelian
meetings, numbered by `k`, the two spaces of normal vectors are the graphs of the unitary matrix
`M k (t, s)` and of `1`.  The position is clean if no `M k (t, s)` has more fixed vectors than those
that come from conjugation, the image of the projection `P k t`.

While the position is clean, the number of irreducible meetings is constant; when it is not clean
for some parameter of a twist, the number jumps by the number of the bad meetings, counted with
weights `w k`, such as `1 / 2` for each member of a pair of inverse characters.  The indices of the
abelian meetings jump at the same parameters, so the difference is the same for all clean positions.

## Main result

* `ComparisonTheorems.Walker.sub_sum_index_eq`
-/

open Matrix Function Filter Set
open scoped Topology

noncomputable section

namespace ComparisonTheorems.Walker

variable {n T ι κ : Type*} [Fintype n] [DecidableEq n] [TopologicalSpace T] [PreconnectedSpace T]
  [Finite ι] [DecidableEq ι] [Fintype κ]

/-- **The corrected number of irreducible meetings is the same in all clean positions.** -/
theorem sub_sum_index_eq {M : κ → C(T × (ι → ℝ), unitaryGroup n ℂ)} {P : κ → C(T, Matrix n n ℂ)}
    {θ : κ → C(T × (ι → ℝ), ℝ)} {N : T × (ι → ℝ) → ℝ} {w : κ → ℝ}
    (hθ : ∀ k p, unitaryDet (M k p) = Circle.exp (2 * Real.pi * θ k p))
    (hP : ∀ k t, (P k t).IsHermitian ∧ P k t * P k t = P k t)
    (hMP : ∀ k p, (M k p).1 * P k p.1 = P k p.1)
    (htwist : ∀ k t s i, ∃ a b : n → ℂ, star a ⬝ᵥ a = star b ⬝ᵥ b ∧ P k t *ᵥ a = P k t *ᵥ b ∧
      ∀ (r : ℝ) x, (M k (t, update s i r)).1 *ᵥ (x + (Complex.I * r *
        (star a ⬝ᵥ x - star b ⬝ᵥ ((M k (t, update s i 0)).1 *ᵥ x))) • a) =
          (M k (t, update s i 0)).1 *ᵥ x + (Complex.I * r *
            (star a ⬝ᵥ x - star b ⬝ᵥ ((M k (t, update s i 0)).1 *ᵥ x))) • b)
    (hN : ∀ t s, (∀ᶠ t' in 𝓝 t, ∀ k, IsFixedProjection (M k (t', s)).1 (P k t')) →
      ∀ᶠ t' in 𝓝 t, N (t', s) = N (t, s))
    (hjump : ∀ t s i r₁ r₂, r₁ ≤ r₂ → (∀ k, IsFixedProjection (M k (t, update s i r₁)).1 (P k t)) →
      (∀ k, IsFixedProjection (M k (t, update s i r₂)).1 (P k t)) →
        N (t, update s i r₁) = N (t, update s i r₂) + ∑ k, w k * {r ∈ Ioo r₁ r₂ |
          ¬IsFixedProjection (M k (t, update s i r)).1 (P k t)}.ncard)
    (hex : ∀ t, ∃ s, ∀ k, IsFixedProjection (M k (t, s)).1 (P k t)) {p q : T × (ι → ℝ)}
    (hp : ∀ k, IsFixedProjection (M k p).1 (P k p.1))
    (hq : ∀ k, IsFixedProjection (M k q).1 (P k q.1)) :
    N p - ∑ k, w k * (θ k p + cornerAngle (M k p) (P k p.1)) =
      N q - ∑ k, w k * (θ k q + cornerAngle (M k q) (P k q.1)) := by
  -- single parameters
  have hsub : ∀ k t s i r, IsFixedProjection (M k (t, update s i r)).1 (P k t) →
      {r | ¬IsFixedProjection (M k (t, update s i r)).1 (P k t)}.Subsingleton :=
      fun k t s i r h => by
    obtain ⟨a, b, hab, hPab, hV⟩ := htwist k t s i
    exact subsingleton_not_isFixedProjection hab (V := fun r => M k (t, update s i r)) hV hPab h
  have hindex : ∀ k t s i r₁ r₂, r₁ ≤ r₂ →
      IsFixedProjection (M k (t, update s i r₁)).1 (P k t) →
      IsFixedProjection (M k (t, update s i r₂)).1 (P k t) →
      θ k (t, update s i r₁) + cornerAngle (M k (t, update s i r₁)) (P k t) =
        θ k (t, update s i r₂) + cornerAngle (M k (t, update s i r₂)) (P k t) +
          {r ∈ Ioo r₁ r₂ | ¬IsFixedProjection (M k (t, update s i r)).1 (P k t)}.ncard :=
    fun k t s i r₁ r₂ h h₁ h₂ => by
      obtain ⟨a, b, hab, hPab, hV⟩ := htwist k t s i
      exact add_cornerAngle_transvection hab (V := fun r => M k (t, update s i r)) hV hPab
        (θ := fun r => θ k (t, update s i r)) (by fun_prop) (fun r => hθ k _) h h₁ h₂
  have hQ : ∀ t s i r₁ r₂, r₁ ≤ r₂ →
      (∀ k, IsFixedProjection (M k (t, update s i r₁)).1 (P k t)) →
      (∀ k, IsFixedProjection (M k (t, update s i r₂)).1 (P k t)) →
      N (t, update s i r₁) - ∑ k, w k * (θ k (t, update s i r₁) +
          cornerAngle (M k (t, update s i r₁)) (P k t)) =
        N (t, update s i r₂) - ∑ k, w k * (θ k (t, update s i r₂) +
          cornerAngle (M k (t, update s i r₂)) (P k t)) := fun t s i r₁ r₂ h h₁ h₂ => by
    rw [hjump t s i r₁ r₂ h h₁ h₂, Finset.sum_congr rfl fun k _ =>
      congrArg (w k * ·) (hindex k t s i r₁ r₂ h (h₁ k) (h₂ k))]
    simp only [mul_add, Finset.sum_add_distrib]
    ring
  refine eq_of_exchange (C := {p | ∀ k, IsFixedProjection (M k p).1 (P k p.1)})
    (Q := fun p => N p - ∑ k, w k * (θ k p + cornerAngle (M k p) (P k p.1))) ?_ ?_ ?_ hex hp hq
  · rintro ⟨t, s⟩ hts
    have h : ∀ k, ∀ᶠ t' in 𝓝 t, IsFixedProjection (M k (t', s)).1 (P k t') ∧
        θ k (t', s) + cornerAngle (M k (t', s)) (P k t') =
          θ k (t, s) + cornerAngle (M k (t, s)) (P k t) := fun k => by
      let W : Set T := {t' | IsUnit ((M k (t', s)).1 - 1 + P k t').det}
      have hW : IsOpen W := by
        have hc : Continuous fun t' => ((M k (t', s)).1 - 1 + P k t').det :=
          Continuous.matrix_det (by fun_prop)
        simpa only [W, isUnit_iff_ne_zero] using isOpen_ne_fun hc continuous_const
      have hWc : ∀ t' : W, IsFixedProjection (M k (t', s)).1 (P k t') := fun t' =>
        ⟨(hP k t').1, (hP k t').2, hMP k (t', s), (Matrix.isUnit_iff_isUnit_det _).2 t'.2⟩
      have htW : t ∈ W := (Matrix.isUnit_iff_isUnit_det _).1 (hts k).2.2.2
      have h1 := (IsLocallyConstant.iff_eventually_eq _).1 (isLocallyConstant_index (X := W)
        (U := fun t' => M k (t', s)) (by fun_prop) (P := fun t' => P k t') (by fun_prop) hWc
        (θ := fun t' => θ k (t', s)) (by fun_prop) fun t' => hθ k _) ⟨t, htW⟩
      rw [nhds_subtype_eq_comap, eventually_comap] at h1
      filter_upwards [h1, hW.mem_nhds htW] with t' h2 h3
      exact ⟨hWc ⟨t', h3⟩, h2 ⟨t', h3⟩ rfl⟩
    filter_upwards [eventually_all.2 h,
      hN t s ((eventually_all.2 h).mono fun t' h1 k => (h1 k).1)] with t' h1 h2
    refine ⟨fun k => (h1 k).1, ?_⟩
    rw [h2, Finset.sum_congr rfl fun k _ => congrArg (w k * ·) (h1 k).2]
  · rintro ⟨t, s⟩ hts i
    refine (Set.finite_iUnion fun k => (hsub k t s i (s i) ?_).finite).subset fun r hr => ?_
    · simpa using hts k
    · simpa using hr
  · rintro ⟨t, s⟩ hts i r hr
    have h0 : update s i (s i) = s := update_eq_self i s
    rcases le_total (s i) r with h | h
    · have := hQ t s i (s i) r h (by rw [h0]; exact hts) hr
      rw [h0] at this
      exact this.symm
    · have := hQ t s i r (s i) h hr (by rw [h0]; exact hts)
      rw [h0] at this
      exact this

end ComparisonTheorems.Walker

end
