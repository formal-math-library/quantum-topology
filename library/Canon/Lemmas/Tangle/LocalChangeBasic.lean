import Canon.Lemmas.Tangle.PresentsEnds
import Canon.Lemmas.Tangle.PresentsErase

/-!
# Local changes of parametrised tangles: first consequences

Let the tangles `T` and `T'` differ by a local change in some windows of parameters
(`TangleB.IsLocalChange`).  This file collects what follows for the points, the velocities and
the crossings of the two tangles, in the form in which the codes of their diagrams are compared.

## Main results

* `TangleB.IsLocalChange.deriv_eq`: at a parameter away from the closed windows the two tangles
  have the same velocity.
* `TangleB.IsLocalChange.exists_mem_Ioo_of_proj_eq`, `exists_mem_Ioo_of_proj_eq'`: a point over or
  under a point of a window lies in an open window.
* `TangleB.IsLocalChange.not_sameParam_of_mem_crossings`: if the windows of `T` are injective in
  projection and do not cross each other, the crossings of `T` lie away from the closed windows.
* `TangleB.IsLocalChange.mem_crossings_or`: a crossing of `T'` is a crossing of `T` or lies under
  a point of an open window.
* `TangleB.IsLocalChange.agree_of_isMarking`: `T'` passes through the points of the darts of a
  code placed on `T`, at their parameters and, at the crossings, with the same velocities.
* `TangleB.IsLocalChange.card_free_circles`: the closed components without crossings of the two
  tangles, when every window of `T'` passes through a crossing.
-/

open Set Filter Topology

namespace TangleB

variable {k l r : ℕ}

/-- A parameter that is not a point of a closed window has a neighbourhood of parameters outside
the open window. -/
theorem exists_pos_forall_not_inWindow {y : Fin k ⊕ Fin l} {lo hi τ : ℝ}
    (hτ : ∀ σ ∈ Icc lo hi, ¬ SameParam y σ τ) :
    ∃ ε > 0, ∀ t, |t - τ| < ε → ¬ InWindow y lo hi t := by
  rcases y with i | j
  · have hτ' : τ ∉ Icc lo hi := fun hmem => hτ τ hmem rfl
    rcases lt_or_ge τ lo with h1 | h1
    · refine ⟨lo - τ, by linarith, fun t ht => ?_⟩
      rintro ⟨σ, hσ, hs⟩
      have hs' : σ = t := hs
      rw [abs_lt] at ht
      linarith [hσ.1]
    · have h2 : hi < τ := by
        by_contra h2
        exact hτ' ⟨h1, not_lt.1 h2⟩
      refine ⟨τ - hi, by linarith, fun t ht => ?_⟩
      rintro ⟨σ, hσ, hs⟩
      have hs' : σ = t := hs
      rw [abs_lt] at ht
      linarith [hσ.2]
  · have h1 : lo ≤ τ - ⌊τ - lo⌋ := by linarith [Int.floor_le (τ - lo)]
    have h2 : τ - ⌊τ - lo⌋ < lo + 1 := by linarith [Int.lt_floor_add_one (τ - lo)]
    have h3 : hi < τ - ⌊τ - lo⌋ := by
      by_contra h3
      exact hτ (τ - ⌊τ - lo⌋) ⟨h1, not_lt.1 h3⟩ ⟨-⌊τ - lo⌋, by push_cast; ring⟩
    refine ⟨min (τ - ⌊τ - lo⌋ - hi) (lo + 1 - (τ - ⌊τ - lo⌋)), lt_min (by linarith) (by linarith),
      fun t ht => ?_⟩
    rintro ⟨σ, hσ, z, hz⟩
    rw [lt_min_iff, abs_lt, abs_lt] at ht
    have h4 : (⌊τ - lo⌋ : ℝ) < -z := by linarith [hσ.2, ht.1.1]
    have h5 : ⌊τ - lo⌋ + 1 ≤ -z := by
      have : (⌊τ - lo⌋ : ℤ) < -z := by exact_mod_cast h4
      omega
    have h6 : ((⌊τ - lo⌋ : ℤ) : ℝ) + 1 ≤ -(z : ℝ) := by exact_mod_cast h5
    linarith [hσ.1, ht.2.2]

namespace IsLocalChange

variable {T T' : TangleB k l} {x : Fin r → Fin k ⊕ Fin l} {lo hi : Fin r → ℝ}

/-- The parameters of a window are parameters of its component. -/
theorem mem_familyDomain (h : IsLocalChange T T' x lo hi) {j : Fin r} {σ : ℝ}
    (hσ : σ ∈ Icc (lo j) (hi j)) : σ ∈ familyDomain (x j) := by
  have hm := h.mem j
  rcases hx : x j with i | j'
  · rw [hx] at hm
    have hm' : 0 < lo j ∧ hi j < 1 := hm
    exact ⟨le_trans hm'.1.le hσ.1, le_trans hσ.2 hm'.2.le⟩
  · exact mem_univ σ

/-- A parameter away from the closed windows has a neighbourhood of parameters outside the open
windows. -/
theorem exists_pos_forall_outside (h : IsLocalChange T T' x lo hi) {y : Fin k ⊕ Fin l} {τ : ℝ}
    (hτ : ∀ j, x j = y → ∀ σ ∈ Icc (lo j) (hi j), ¬ SameParam y σ τ) :
    ∃ ε > 0, ∀ t, |t - τ| < ε → ∀ j, x j = y → ¬ InWindow y (lo j) (hi j) t := by
  have _ := h
  have h1 : ∀ j, ∃ ε > 0, x j = y → ∀ t, |t - τ| < ε → ¬ InWindow y (lo j) (hi j) t := by
    intro j
    by_cases hj : x j = y
    · obtain ⟨ε, hε, hε'⟩ := exists_pos_forall_not_inWindow (hτ j hj)
      exact ⟨ε, hε, fun _ => hε'⟩
    · exact ⟨1, one_pos, fun hj' => absurd hj' hj⟩
  choose ε hε hε' using h1
  by_cases hr : Nonempty (Fin r)
  · obtain ⟨j₀, hj₀⟩ := Finite.exists_min ε
    exact ⟨ε j₀, hε j₀, fun t ht j hj => hε' j hj t (lt_of_lt_of_le ht (hj₀ j))⟩
  · exact ⟨1, one_pos, fun t _ j => (hr ⟨j⟩).elim⟩

/-- At a parameter away from the closed windows, and not an end point of an arc, the two tangles
have the same velocity. -/
theorem deriv_eq (h : IsLocalChange T T' x lo hi) {y : Fin k ⊕ Fin l} {τ : ℝ}
    (hτ : ∀ j, x j = y → ∀ σ ∈ Icc (lo j) (hi j), ¬ SameParam y σ τ)
    (hint : ∀ i, y = Sum.inl i → τ ∈ Ioo (0 : ℝ) 1) :
    deriv (T'.curve y) τ = deriv (T.curve y) τ := by
  obtain ⟨ε, hε, hout⟩ := h.exists_pos_forall_outside hτ
  apply Filter.EventuallyEq.deriv_eq
  have hball : ∀ᶠ t in 𝓝 τ, |t - τ| < ε := by
    filter_upwards [Metric.ball_mem_nhds τ hε] with t ht
    rwa [Metric.mem_ball, Real.dist_eq] at ht
  rcases y with i | j
  · filter_upwards [hball, Ioo_mem_nhds (hint i rfl).1 (hint i rfl).2] with t ht ht'
    exact h.curve_eq _ t ⟨ht'.1.le, ht'.2.le⟩ (hout t ht)
  · filter_upwards [hball] with t ht
    exact h.curve_eq _ t (mem_univ t) (hout t ht)

/-- In the first tangle, a point over or under a point of a closed window, and different from
it, is a point of an open window. -/
theorem exists_mem_Ioo_of_proj_eq (h : IsLocalChange T T' x lo hi) {j : Fin r} {σ : ℝ}
    (hσ : σ ∈ Icc (lo j) (hi j)) {q : ℝ × ℝ × ℝ} (hq : q ∈ T.carrier)
    (hne : T.curve (x j) σ ≠ q) (hproj : proj (T.curve (x j) σ) = proj q) :
    ∃ j', ∃ σ' ∈ Ioo (lo j') (hi j'), T.curve (x j') σ' = q := by
  obtain ⟨y', τ', hτ', rfl⟩ := T.exists_curve_eq_of_mem_carrier hq
  by_contra hcon
  refine h.separated j σ hσ y' τ' hτ' (fun j' hj' hw => hcon ?_) hne hproj
  obtain ⟨σ', hσ', hs⟩ := hw
  exact ⟨j', σ', hσ', by rw [hj']; exact T.curve_eq_of_sameParam hs⟩

/-- In the second tangle, a point over or under a point of a closed window, and different from
it, is a point of an open window. -/
theorem exists_mem_Ioo_of_proj_eq' (h : IsLocalChange T T' x lo hi) {j : Fin r} {σ : ℝ}
    (hσ : σ ∈ Icc (lo j) (hi j)) {q : ℝ × ℝ × ℝ} (hq : q ∈ T'.carrier)
    (hne : T'.curve (x j) σ ≠ q) (hproj : proj (T'.curve (x j) σ) = proj q) :
    ∃ j', ∃ σ' ∈ Ioo (lo j') (hi j'), T'.curve (x j') σ' = q := by
  obtain ⟨y', τ', hτ', rfl⟩ := T'.exists_curve_eq_of_mem_carrier hq
  by_contra hcon
  refine h.separated' j σ hσ y' τ' hτ' (fun j' hj' hw => hcon ?_) hne hproj
  obtain ⟨σ', hσ', hs⟩ := hw
  exact ⟨j', σ', hσ', by rw [hj']; exact T'.curve_eq_of_sameParam hs⟩

/-- If the windows of the first tangle have injective projections and do not cross each other,
then its crossings lie away from the closed windows. -/
theorem not_sameParam_of_mem_crossings (h : IsLocalChange T T' x lo hi)
    (hinj : ∀ j, InjOn (fun t => proj (T.curve (x j) t)) (Icc (lo j) (hi j)))
    (hdisj : ∀ j j', j ≠ j' → ∀ s ∈ Icc (lo j) (hi j), ∀ t ∈ Icc (lo j') (hi j'),
      proj (T.curve (x j) s) ≠ proj (T.curve (x j') t))
    {y : Fin k ⊕ Fin l} {τ : ℝ} (hc : proj (T.curve y τ) ∈ T.crossings) (j : Fin r)
    (hj : x j = y) (σ : ℝ) (hσ : σ ∈ Icc (lo j) (hi j)) : ¬ SameParam y σ τ := by
  intro hs
  subst hj
  rw [← T.curve_eq_of_sameParam hs] at hc
  obtain ⟨p₁, hp₁, p₂, hp₂, hne, h1, h2⟩ := hc
  obtain ⟨q, hq, hqne, hqp⟩ : ∃ q ∈ T.carrier, T.curve (x j) σ ≠ q ∧
      proj (T.curve (x j) σ) = proj q := by
    by_cases h3 : T.curve (x j) σ = p₁
    · exact ⟨p₂, hp₂, h3 ▸ hne, h2.symm⟩
    · exact ⟨p₁, hp₁, h3, h1.symm⟩
  obtain ⟨j', σ', hσ', rfl⟩ := h.exists_mem_Ioo_of_proj_eq hσ hq hqne hqp
  have hσ'' : σ' ∈ Icc (lo j') (hi j') := ⟨hσ'.1.le, hσ'.2.le⟩
  by_cases hjj : j = j'
  · subst hjj
    exact hqne (congrArg _ (hinj j hσ hσ'' hqp))
  · exact hdisj j j' hjj σ hσ σ' hσ'' hqp

/-- A crossing of the second tangle is a crossing of the first, or lies under a point of an open
window of the second. -/
theorem mem_crossings_or (h : IsLocalChange T T' x lo hi) {c : ℝ × ℝ}
    (hc : c ∈ T'.crossings) :
    c ∈ T.crossings ∨ ∃ j, ∃ σ ∈ Ioo (lo j) (hi j), proj (T'.curve (x j) σ) = c := by
  obtain ⟨p, hp, q, hq, hne, hpc, hqc⟩ := hc
  obtain ⟨y₁, τ₁, hτ₁, rfl⟩ := T'.exists_curve_eq_of_mem_carrier hp
  obtain ⟨y₂, τ₂, hτ₂, rfl⟩ := T'.exists_curve_eq_of_mem_carrier hq
  by_cases h1 : ∀ j, x j = y₁ → ¬ InWindow y₁ (lo j) (hi j) τ₁
  · by_cases h2 : ∀ j, x j = y₂ → ¬ InWindow y₂ (lo j) (hi j) τ₂
    · rw [h.curve_eq y₁ τ₁ hτ₁ h1] at hne hpc
      rw [h.curve_eq y₂ τ₂ hτ₂ h2] at hne hqc
      exact Or.inl ⟨_, T.curve_mem_carrier_of_mem_familyDomain hτ₁, _,
        T.curve_mem_carrier_of_mem_familyDomain hτ₂, hne, hpc, hqc⟩
    · push Not at h2
      obtain ⟨j, hj, σ, hσ, hs⟩ := h2
      exact Or.inr ⟨j, σ, hσ, by rw [hj, T'.curve_eq_of_sameParam hs]; exact hqc⟩
  · push Not at h1
    obtain ⟨j, hj, σ, hσ, hs⟩ := h1
    exact Or.inr ⟨j, σ, hσ, by rw [hj, T'.curve_eq_of_sameParam hs]; exact hpc⟩

/-- If the crossings of the first tangle lie away from the closed windows, the two tangles agree
at the parameters of the points of the first over its crossings. -/
theorem curve_eq_of_mem_crossings (h : IsLocalChange T T' x lo hi)
    (hoff : ∀ y τ, τ ∈ familyDomain y → proj (T.curve y τ) ∈ T.crossings →
      ∀ j, x j = y → ∀ σ ∈ Icc (lo j) (hi j), ¬ SameParam y σ τ)
    {y : Fin k ⊕ Fin l} {τ : ℝ} (hτ : τ ∈ familyDomain y)
    (hc : proj (T.curve y τ) ∈ T.crossings) : T'.curve y τ = T.curve y τ :=
  h.curve_eq y τ hτ fun j hj ⟨σ, hσ, hs⟩ => hoff y τ hτ hc j hj σ ⟨hσ.1.le, hσ.2.le⟩ hs

/-- If the crossings of the first tangle lie away from the closed windows, they are crossings of
the second tangle. -/
theorem crossings_subset (h : IsLocalChange T T' x lo hi)
    (hoff : ∀ y τ, τ ∈ familyDomain y → proj (T.curve y τ) ∈ T.crossings →
      ∀ j, x j = y → ∀ σ ∈ Icc (lo j) (hi j), ¬ SameParam y σ τ) :
    T.crossings ⊆ T'.crossings := by
  rintro c ⟨p, hp, q, hq, hne, hpc, hqc⟩
  have hc : c ∈ T.crossings := ⟨p, hp, q, hq, hne, hpc, hqc⟩
  obtain ⟨y₁, s₁, hs₁, rfl⟩ := T.exists_curve_eq_of_mem_carrier hp
  obtain ⟨y₂, s₂, hs₂, rfl⟩ := T.exists_curve_eq_of_mem_carrier hq
  have e1 := h.curve_eq_of_mem_crossings hoff hs₁ (hpc ▸ hc)
  have e2 := h.curve_eq_of_mem_crossings hoff hs₂ (hqc ▸ hc)
  exact ⟨_, T'.curve_mem_carrier_of_mem_familyDomain hs₁, _,
    T'.curve_mem_carrier_of_mem_familyDomain hs₂,
    by rw [e1, e2]; exact hne, by rw [e1]; exact hpc, by rw [e2]; exact hqc⟩

/-- If the crossings of the first tangle lie away from the closed windows and the second tangle
is in generic position, then a point of the second tangle over a crossing of the first is the
point of the first at the same parameter. -/
theorem curve_eq_of_proj_mem_crossings' (h : IsLocalChange T T' x lo hi)
    (hoff : ∀ y τ, τ ∈ familyDomain y → proj (T.curve y τ) ∈ T.crossings →
      ∀ j, x j = y → ∀ σ ∈ Icc (lo j) (hi j), ¬ SameParam y σ τ)
    {y : Fin k ⊕ Fin l} {t : ℝ} (ht : t ∈ familyDomain y)
    (hc : proj (T'.curve y t) ∈ T.crossings) : T.curve y t = T'.curve y t := by
  obtain ⟨p, hp, q, hq, hne, hpc, hqc⟩ := id hc
  obtain ⟨y₁, s₁, hs₁, rfl⟩ := T.exists_curve_eq_of_mem_carrier hp
  obtain ⟨y₂, s₂, hs₂, rfl⟩ := T.exists_curve_eq_of_mem_carrier hq
  have e1 := h.curve_eq_of_mem_crossings hoff hs₁ (hpc ▸ hc)
  have e2 := h.curve_eq_of_mem_crossings hoff hs₂ (hqc ▸ hc)
  have h3 := h.generic'.2.2 _ (T'.curve_mem_carrier_of_mem_familyDomain hs₁) _
    (T'.curve_mem_carrier_of_mem_familyDomain hs₂) _ (T'.curve_mem_carrier_of_mem_familyDomain ht)
    (by rw [e1, e2, hpc, hqc]) (by rw [e2, hqc])
  rcases h3 with h3 | h3 | h3
  · exact absurd (by rw [← e1, ← e2]; exact h3) hne
  · obtain ⟨rfl, hs⟩ := T'.curve_eq_imp hs₂ ht h3
    rw [← h3, e2]
    exact (T.curve_eq_of_sameParam hs).symm
  · obtain ⟨rfl, hs⟩ := T'.curve_eq_imp hs₁ ht h3
    rw [← h3, e1]
    exact (T.curve_eq_of_sameParam hs).symm

/-- If the crossings of the first tangle lie away from the closed windows, the second tangle
passes through the point of every dart of a code placed on the first, at the parameter of the
dart, and at the crossings it has the velocity of the first tangle there. -/
theorem agree_of_isMarking (h : IsLocalChange T T' x lo hi)
    (hoff : ∀ y τ, τ ∈ familyDomain y → proj (T.curve y τ) ∈ T.crossings →
      ∀ j, x j = y → ∀ σ ∈ Icc (lo j) (hi j), ¬ SameParam y σ τ)
    {a b : ℕ} {P : RawPD a b} {o : P.Orientation} {comp : P.Dart → Fin k ⊕ Fin l}
    {par : P.Dart → ℝ} (hm : P.IsMarking o T comp par) :
    (∀ d : P.Dart, T'.curve (comp d) (par d) = T.curve (comp d) (par d)) ∧
      ∀ z : P.Crossing × ZMod 4, deriv (T'.curve (comp (Sum.inl z))) (par (Sum.inl z)) =
        deriv (T.curve (comp (Sum.inl z))) (par (Sum.inl z)) := by
  have hz : ∀ z : P.Crossing × ZMod 4, ∀ j, x j = comp (Sum.inl z) →
      ∀ σ ∈ Icc (lo j) (hi j), ¬ SameParam (comp (Sum.inl z)) σ (par (Sum.inl z)) := fun z =>
    hoff _ _ (hm.par_mem_familyDomain _) (hm.proj_markPoint_mem_crossings z)
  refine ⟨?_, fun z => h.deriv_eq (hz z) fun i hi => ?_⟩
  · rintro (z | p)
    · exact h.curve_eq _ _ (hm.par_mem_familyDomain _) fun j hj ⟨σ, hσ, hs⟩ =>
        hz z j hj σ ⟨hσ.1.le, hσ.2.le⟩ hs
    · obtain ⟨e, h1, h2, -, -, -⟩ := hm.exists_endPoint p
      rw [h1, h2]
      exact h.endPoint_eq e
  · obtain ⟨p₁, hp₁, p₂, hp₂, hne, h1, h2⟩ := hm.proj_markPoint_mem_crossings z
    have hpar := hm.par_mem_familyDomain (Sum.inl z)
    have hmp : RawPD.markPoint T comp par (Sum.inl z) = T.arc i (par (Sum.inl z)) := by
      show T.curve (comp (Sum.inl z)) (par (Sum.inl z)) = _
      rw [hi]
      rfl
    rw [hi] at hpar
    rw [hmp] at h1 h2
    by_cases h3 : T.arc i (par (Sum.inl z)) = p₁
    · exact T.mem_Ioo_of_proj_arc_eq hpar hp₂ (h3 ▸ hne) h2.symm
    · exact T.mem_Ioo_of_proj_arc_eq hpar hp₁ h3 h1.symm

/-- If the crossings of the first tangle lie away from the closed windows, a closed component
without crossings in the second tangle has no crossing in the first. -/
theorem forall_notMem_crossings_of_forall_notMem_crossings' (h : IsLocalChange T T' x lo hi)
    (hoff : ∀ y τ, τ ∈ familyDomain y → proj (T.curve y τ) ∈ T.crossings →
      ∀ j, x j = y → ∀ σ ∈ Icc (lo j) (hi j), ¬ SameParam y σ τ)
    {j : Fin l} (hj : ∀ t, proj (T'.circle j t) ∉ T'.crossings) (t : ℝ) :
    proj (T.circle j t) ∉ T.crossings := by
  intro hc
  apply hj t
  have e1 : T'.curve (Sum.inr j) t = T.curve (Sum.inr j) t :=
    h.curve_eq_of_mem_crossings hoff (mem_univ t) hc
  show proj (T'.curve (Sum.inr j) t) ∈ T'.crossings
  rw [e1]
  exact h.crossings_subset hoff hc

/-- If the crossings of the first tangle lie away from the closed windows, a closed component
that carries no window and has no crossing in the first tangle has no crossing in the second. -/
theorem forall_notMem_crossings'_of_forall_ne (h : IsLocalChange T T' x lo hi)
    (hoff : ∀ y τ, τ ∈ familyDomain y → proj (T.curve y τ) ∈ T.crossings →
      ∀ j, x j = y → ∀ σ ∈ Icc (lo j) (hi j), ¬ SameParam y σ τ)
    {j : Fin l} (hx : ∀ i, x i ≠ Sum.inr j) (hj : ∀ t, proj (T.circle j t) ∉ T.crossings)
    (t : ℝ) : proj (T'.circle j t) ∉ T'.crossings := by
  intro hc
  have ht : t ∈ familyDomain (Sum.inr j : Fin k ⊕ Fin l) := mem_univ t
  rcases h.mem_crossings_or hc with h1 | ⟨i, σ, hσ, hp⟩
  · have e1 := h.curve_eq_of_proj_mem_crossings' hoff (y := Sum.inr j) ht h1
    exact hj t (by
      show proj (T.curve (Sum.inr j) t) ∈ T.crossings
      rw [e1]
      exact h1)
  · have hσ' : σ ∈ Icc (lo i) (hi i) := ⟨hσ.1.le, hσ.2.le⟩
    by_cases he : T'.curve (x i) σ = T'.curve (Sum.inr j) t
    · exact hx i (T'.curve_eq_imp (h.mem_familyDomain hσ') ht he).1
    · obtain ⟨i', σ', hσ'', he'⟩ := h.exists_mem_Ioo_of_proj_eq' hσ'
        (T'.curve_mem_carrier_of_mem_familyDomain ht) he hp
      exact hx i' (T'.curve_eq_imp (h.mem_familyDomain ⟨hσ''.1.le, hσ''.2.le⟩) ht he').1

/-- **The closed components without crossings.**  Suppose that the crossings of the first tangle
lie away from the closed windows and that every window of the second tangle passes through a
crossing.  Then the closed components without crossings of the first tangle are those of the
second together with those that carry a window. -/
theorem card_free_circles (h : IsLocalChange T T' x lo hi)
    (hoff : ∀ y τ, τ ∈ familyDomain y → proj (T.curve y τ) ∈ T.crossings →
      ∀ j, x j = y → ∀ σ ∈ Icc (lo j) (hi j), ¬ SameParam y σ τ)
    (hwin : ∀ j, ∃ σ, proj (T'.curve (x j) σ) ∈ T'.crossings) :
    Nat.card {j : Fin l // ∀ t, proj (T.circle j t) ∉ T.crossings} =
      Nat.card {j : Fin l // ∀ t, proj (T'.circle j t) ∉ T'.crossings} +
        Nat.card {j : Fin l // (∀ t, proj (T.circle j t) ∉ T.crossings) ∧
          ∃ i, x i = Sum.inr j} := by
  classical
  have hdisj : ∀ j : Fin l, (∀ t, proj (T'.circle j t) ∉ T'.crossings) →
      ¬ ((∀ t, proj (T.circle j t) ∉ T.crossings) ∧ ∃ i, x i = Sum.inr j) := by
    rintro j hj ⟨-, i, hi⟩
    obtain ⟨σ, hσ⟩ := hwin i
    rw [hi] at hσ
    exact hj σ hσ
  have hiff : ∀ j : Fin l, (∀ t, proj (T.circle j t) ∉ T.crossings) ↔
      ((∀ t, proj (T'.circle j t) ∉ T'.crossings) ∨
        ((∀ t, proj (T.circle j t) ∉ T.crossings) ∧ ∃ i, x i = Sum.inr j)) := by
    intro j
    constructor
    · intro hj
      by_cases hx : ∃ i, x i = Sum.inr j
      · exact Or.inr ⟨hj, hx⟩
      · exact Or.inl (h.forall_notMem_crossings'_of_forall_ne hoff (not_exists.1 hx) hj)
    · rintro (hj | hj)
      · exact h.forall_notMem_crossings_of_forall_notMem_crossings' hoff hj
      · exact hj.1
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype, Fintype.card_subtype, Finset.filter_or,
    Finset.card_union_of_disjoint]
  rw [Finset.disjoint_filter]
  exact fun j _ => hdisj j

end IsLocalChange

end TangleB
