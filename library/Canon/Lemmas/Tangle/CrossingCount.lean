/-
The number of crossings of the plane diagram along a smooth family of tangles.
-/
import Canon.Lemmas.Tangle.DefectFinite
import Canon.Lemmas.Tangle.EventWindows
import Canon.Lemmas.Tangle.EventBigon
import Canon.Lemmas.Tangle.DiagramIsotopyCrossings
import Canon.Lemmas.Reidemeister.Smooth.EventCross

/-!
# The number of crossings along a family of plane diagrams

Let `F` be a smooth family of tangles whose member `F s₀` is in generic position.  Then the plane
diagrams of all members near `F s₀` have as many crossings as the diagram of `F s₀`.

No crossing disappears: a crossing of `F s₀` is a transversal double point of the projection, so
by the implicit function theorem it persists in the nearby members and moves continuously; the
continuations of different crossings stay apart.  No crossing appears: if members arbitrarily
close to `F s₀` had more crossings, then along an ultrafilter the parameters of the two branches
of each of them would converge, and the limits would be branches of crossings of `F s₀`, because
the projection of `F s₀` is an immersion; two of the crossings would have the same limit, and near
a transversal double point the nearby members have only one double point.

Hence the number of crossings is constant along a family of tangles in generic position, and
isotopic plane diagrams have the same number of crossings.

## Main results

* `TangleB.IsSmoothFamily.eventually_exists_mem_crossings`: a crossing of a member in generic
  position persists in the nearby members, near the same point of the plane.
* `TangleB.IsSmoothFamily.eventually_encard_crossings_ge`,
  `TangleB.IsSmoothFamily.eventually_encard_crossings_le`: the nearby members have at least, and at
  most, as many crossings.
* `TangleB.IsSmoothFamily.encard_crossings_eq`: all members of a smooth family of tangles in generic
  position have the same number of crossings.
* `TangleB.DiagramIsotopic.encard_crossings_eq`: isotopic plane diagrams have the same number of
  crossings.
-/

open Set Filter Topology
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-- A parameter of a component at which a member of a family of tangles lies over a crossing of
its diagram is an interior point of the parameter set of the component: the end points of the
arcs are not crossings. -/
theorem eventually_mem_familyDomain_of_ne (F : ℝ → TangleB a c) (u : ℝ)
    {k k' : Fin a ⊕ Fin c} {τ τ' : ℝ} (hτ : τ ∈ familyDomain k) (hτ' : τ' ∈ familyDomain k')
    (hne : familyCurve F k u τ ≠ familyCurve F k' u τ')
    (hproj : projCurve F k u τ = projCurve F k' u τ') : ∀ᶠ σ in 𝓝 τ, σ ∈ familyDomain k := by
  cases k with
  | inl i =>
    have hb := mem_openBox_of_proj_eq_of_ne (EventBigon.familyCurve_mem_carrier F u (Sum.inl i) hτ)
      (EventBigon.familyCurve_mem_carrier F u k' hτ') hne hproj
    obtain ⟨-, -, -, -, h5, h6⟩ := hb
    have h0 : τ ≠ 0 := by
      rintro rfl
      rcases ((F u).arc_zero_mem i).2.2.2 with h | h
      · exact lt_irrefl _ (h ▸ h5)
      · exact lt_irrefl _ (h ▸ h6)
    have h1 : τ ≠ 1 := by
      rintro rfl
      rcases ((F u).arc_one_mem i).2.2.2 with h | h
      · exact lt_irrefl _ (h ▸ h5)
      · exact lt_irrefl _ (h ▸ h6)
    exact Icc_mem_nhds (lt_of_le_of_ne hτ.1 (Ne.symm h0)) (lt_of_le_of_ne hτ.2 h1)
  | inr j => exact Eventually.of_forall fun _ => mem_univ _

/-- **A crossing persists and moves continuously.**  If a member of a smooth family of tangles is
in generic position and `x` is a crossing of its diagram, then the diagrams of all nearby members
have a crossing in any given neighbourhood of `x`. -/
theorem IsSmoothFamily.eventually_exists_mem_crossings {F : ℝ → TangleB a c}
    (hF : IsSmoothFamily F) {s₀ : ℝ} (hg : (F s₀).HasGenericProjection) {x : ℝ × ℝ}
    (hx : x ∈ (F s₀).crossings) {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 x) :
    ∀ᶠ s in 𝓝 s₀, ∃ y ∈ (F s).crossings, y ∈ U := by
  obtain ⟨p, hp, q, hq, hpq, hpx, hqx⟩ := hx
  obtain ⟨k, t₁, ht₁, rfl⟩ := (mem_carrier_iff_familyCurve F s₀).1 hp
  obtain ⟨k', t₂, ht₂, rfl⟩ := (mem_carrier_iff_familyCurve F s₀).1 hq
  have hproj : projCurve F k s₀ t₁ = projCurve F k' s₀ t₂ := hpx.trans hqx.symm
  have hd₁ := eventually_mem_familyDomain_of_ne F s₀ ht₁ ht₂ hpq hproj
  have hd₂ := eventually_mem_familyDomain_of_ne F s₀ ht₂ ht₁ hpq.symm hproj.symm
  -- the double point is transversal
  have htr : det2L (deriv (projCurve F k s₀) t₁) (deriv (projCurve F k' s₀) t₂) ≠ 0 := by
    rw [det2L_apply, deriv_projCurve, deriv_projCurve]
    exact hg.2.1 _ ((mem_jets_iff_familyCurve F s₀).2 ⟨k, t₁, ht₁, rfl⟩) _
      ((mem_jets_iff_familyCurve F s₀).2 ⟨k', t₂, ht₂, rfl⟩) hpq hproj
  obtain ⟨α, β, hα, hβ, ⟨α', β', hα', hβ', -⟩, hloc⟩ :=
    Reidemeister.Smooth.exists_crossing isAreaForm_det2L (hF.contDiff_projCurve k)
      (hF.contDiff_projCurve k') hproj htr
  obtain ⟨δ, -, -, ε, hε, hall⟩ := hloc 1 one_pos
  have hcα : Tendsto α (𝓝 s₀) (𝓝 t₁) := by
    rw [← hα]
    exact hα'.continuousAt
  have hcβ : Tendsto β (𝓝 s₀) (𝓝 t₂) := by
    rw [← hβ]
    exact hβ'.continuousAt
  have hP : Tendsto (fun s => familyCurve F k s (α s)) (𝓝 s₀) (𝓝 (familyCurve F k s₀ t₁)) :=
    ((hF.contDiff_familyCurve k).continuous.tendsto (s₀, t₁)).comp (tendsto_id.prodMk_nhds hcα)
  have hQ : Tendsto (fun s => familyCurve F k' s (β s)) (𝓝 s₀) (𝓝 (familyCurve F k' s₀ t₂)) :=
    ((hF.contDiff_familyCurve k').continuous.tendsto (s₀, t₂)).comp (tendsto_id.prodMk_nhds hcβ)
  have hPQ : ∀ᶠ s in 𝓝 s₀, familyCurve F k s (α s) ≠ familyCurve F k' s (β s) :=
    (hP.prodMk_nhds hQ).eventually (isClosed_diagonal.isOpen_compl.mem_nhds hpq)
  have hX : Tendsto (fun s => projCurve F k s (α s)) (𝓝 s₀) (𝓝 x) := by
    rw [← hpx]
    exact ((hF.contDiff_projCurve k).continuous.tendsto (s₀, t₁)).comp
      (tendsto_id.prodMk_nhds hcα)
  filter_upwards [hPQ, hcα.eventually hd₁, hcβ.eventually hd₂, Metric.ball_mem_nhds s₀ hε,
    hX.eventually hU] with s hs1 hs2 hs3 hs4 hs5
  have h : projCurve F k s (α s) = projCurve F k' s (β s) :=
    (hall s (by simpa [Real.dist_eq] using hs4)).2.2.1
  exact ⟨_, ⟨_, EventBigon.familyCurve_mem_carrier F s k hs2, _,
    EventBigon.familyCurve_mem_carrier F s k' hs3, hs1, rfl, h.symm⟩, hs5⟩

/-- **No crossing disappears.**  If a member of a smooth family of tangles is in generic position,
then the diagrams of all nearby members have at least as many crossings as its diagram. -/
theorem IsSmoothFamily.eventually_encard_crossings_ge {F : ℝ → TangleB a c}
    (hF : IsSmoothFamily F) {s₀ : ℝ} (hg : (F s₀).HasGenericProjection) :
    ∀ᶠ s in 𝓝 s₀, (F s₀).crossings.encard ≤ (F s).crossings.encard := by
  have hfin := finite_crossings_of_hasGenericProjection hg
  obtain ⟨U, hU, hdisj⟩ := hfin.t2_separation
  have hev : ∀ᶠ s in 𝓝 s₀, ∀ x ∈ (F s₀).crossings, ∃ y ∈ (F s).crossings, y ∈ U x :=
    (eventually_all_finite hfin).2 fun x hx =>
      hF.eventually_exists_mem_crossings hg hx ((hU x).2.mem_nhds (hU x).1)
  filter_upwards [hev] with s hs
  choose! f hf hfU using hs
  refine encard_le_encard_of_injOn hf fun x hx x' hx' hxx' => ?_
  by_contra hne
  have h1 := hfU x hx
  have h2 := hfU x' hx'
  rw [hxx'] at h1
  exact (disjoint_left.1 (hdisj hx hx' hne)) h1 h2

/-- Along a filter of members of a smooth family of tangles that converges to a member in generic
position, two different points of the members with the same projection converge to two
different points: a double point of the projections does not come out of a single point of the
limit. -/
theorem IsSmoothFamily.ne_of_tendsto_of_ne {F : ℝ → TangleB a c} (hF : IsSmoothFamily F) {s₀ : ℝ}
    (hg : (F s₀).HasGenericProjection) {X : Type*} {l : Filter X} [NeBot l] {σ : X → ℝ}
    (hσ : Tendsto σ l (𝓝 s₀)) {k k' : Fin a ⊕ Fin c} {τ τ' : X → ℝ} {t t' : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1) (hτ : Tendsto τ l (𝓝 t))
    (hτ' : Tendsto τ' l (𝓝 t'))
    (hne : ∀ᶠ x in l, familyCurve F k (σ x) (τ x) ≠ familyCurve F k' (σ x) (τ' x))
    (heq : ∀ᶠ x in l, projCurve F k (σ x) (τ x) = projCurve F k' (σ x) (τ' x)) :
    familyCurve F k s₀ t ≠ familyCurve F k' s₀ t' ∧
      projCurve F k s₀ t = projCurve F k' s₀ t' := by
  have hlim : projCurve F k s₀ t = projCurve F k' s₀ t' := by
    have h1 : Tendsto (fun x => projCurve F k (σ x) (τ x)) l (𝓝 (projCurve F k s₀ t)) :=
      ((hF.contDiff_projCurve k).continuous.tendsto (s₀, t)).comp (hσ.prodMk_nhds hτ)
    have h2 : Tendsto (fun x => projCurve F k' (σ x) (τ' x)) l (𝓝 (projCurve F k' s₀ t')) :=
      ((hF.contDiff_projCurve k').continuous.tendsto (s₀, t')).comp (hσ.prodMk_nhds hτ')
    exact tendsto_nhds_unique_of_eventuallyEq h1 h2 heq
  refine ⟨fun hpt => ?_, hlim⟩
  obtain ⟨rfl, m, hm0, hm⟩ := familyCurve_eq_imp F s₀ (mem_familyDomain_of_mem_Icc k ht)
    (mem_familyDomain_of_mem_Icc k' ht') hpt
  have hv : deriv (projCurve F k s₀) t ≠ 0 := by
    rw [deriv_projCurve]
    exact hg.1 _ ((mem_jets_iff_familyCurve F s₀).2 ⟨k, t, mem_familyDomain_of_mem_Icc k ht, rfl⟩)
  have hper : t' + m * familyPeriod k = t := by
    cases k with
    | inl i =>
      have h0 : m = 0 := hm0 rfl
      rw [hm, h0]
      simp [familyPeriod]
    | inr j =>
      rw [hm]
      simp [familyPeriod]
  have key := eventually_familyCurve_eq_of_deriv_ne_zero (m₁ := 0) (m₂ := m) hF hv hσ hτ hτ'
    (by simp) hper
  obtain ⟨x, hx1, hx2, hx3⟩ := (hne.and (heq.and key)).exists
  exact hx1 (hx3 hx2)

/-- Along a filter of members of a smooth family of tangles that converges to a member in generic
position, two double points of the projections whose two branches converge to the two branches of
one crossing of the limit, in the same order, coincide eventually: near a transversal double
point there is only one. -/
theorem IsSmoothFamily.eventually_projCurve_eq_of_tendsto {F : ℝ → TangleB a c}
    (hF : IsSmoothFamily F) {s₀ : ℝ} (hg : (F s₀).HasGenericProjection) {X : Type*}
    {l : Filter X} {σ : X → ℝ} (hσ : Tendsto σ l (𝓝 s₀)) {k k' k₂ k₂' : Fin a ⊕ Fin c}
    {τ₁ τ₁' τ₂ τ₂' : X → ℝ} {t t' t₂ t₂' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Icc (0 : ℝ) 1) (ht₂' : t₂' ∈ Icc (0 : ℝ) 1)
    (hτ₁ : Tendsto τ₁ l (𝓝 t)) (hτ₁' : Tendsto τ₁' l (𝓝 t')) (hτ₂ : Tendsto τ₂ l (𝓝 t₂))
    (hτ₂' : Tendsto τ₂' l (𝓝 t₂'))
    (hne : familyCurve F k s₀ t ≠ familyCurve F k' s₀ t')
    (hproj : projCurve F k s₀ t = projCurve F k' s₀ t')
    (hP : familyCurve F k₂ s₀ t₂ = familyCurve F k s₀ t)
    (hQ : familyCurve F k₂' s₀ t₂' = familyCurve F k' s₀ t')
    (heq₁ : ∀ᶠ x in l, projCurve F k (σ x) (τ₁ x) = projCurve F k' (σ x) (τ₁' x))
    (heq₂ : ∀ᶠ x in l, projCurve F k₂ (σ x) (τ₂ x) = projCurve F k₂' (σ x) (τ₂' x)) :
    ∀ᶠ x in l, projCurve F k (σ x) (τ₁ x) = projCurve F k₂ (σ x) (τ₂ x) := by
  obtain ⟨rfl, m, hm0, hm⟩ := familyCurve_eq_imp F s₀ (mem_familyDomain_of_mem_Icc k₂ ht₂)
    (mem_familyDomain_of_mem_Icc k ht) hP
  obtain ⟨rfl, m', hm0', hm'⟩ := familyCurve_eq_imp F s₀ (mem_familyDomain_of_mem_Icc k₂' ht₂')
    (mem_familyDomain_of_mem_Icc k' ht') hQ
  have htr : det2L (deriv (projCurve F k₂ s₀) t) (deriv (projCurve F k₂' s₀) t') ≠ 0 := by
    rw [det2L_apply, deriv_projCurve, deriv_projCurve]
    exact hg.2.1 _ ((mem_jets_iff_familyCurve F s₀).2
        ⟨k₂, t, mem_familyDomain_of_mem_Icc k₂ ht, rfl⟩) _
      ((mem_jets_iff_familyCurve F s₀).2 ⟨k₂', t', mem_familyDomain_of_mem_Icc k₂' ht', rfl⟩)
      hne hproj
  obtain ⟨α, β, -, -, -, hloc⟩ :=
    Reidemeister.Smooth.exists_crossing isAreaForm_det2L (hF.contDiff_projCurve k₂)
      (hF.contDiff_projCurve k₂') hproj htr
  obtain ⟨δ, hδ, -, ε, hε, hall⟩ := hloc 1 one_pos
  have e1 : ∀ᶠ x in l, |τ₁ x - t| < δ := by
    filter_upwards [hτ₁.eventually (Metric.ball_mem_nhds t hδ)] with x hx
    rwa [Real.dist_eq] at hx
  have e1' : ∀ᶠ x in l, |τ₁' x - t'| < δ := by
    filter_upwards [hτ₁'.eventually (Metric.ball_mem_nhds t' hδ)] with x hx
    rwa [Real.dist_eq] at hx
  have e2 : ∀ᶠ x in l, |τ₂ x - m - t| < δ := by
    have h : Tendsto (fun x => τ₂ x - m) l (𝓝 t) := by
      have h1 := hτ₂.sub_const (m : ℝ)
      rwa [hm, add_sub_cancel_right] at h1
    filter_upwards [h.eventually (Metric.ball_mem_nhds t hδ)] with x hx
    rwa [Real.dist_eq] at hx
  have e2' : ∀ᶠ x in l, |τ₂' x - m' - t'| < δ := by
    have h : Tendsto (fun x => τ₂' x - m') l (𝓝 t') := by
      have h1 := hτ₂'.sub_const (m' : ℝ)
      rwa [hm', add_sub_cancel_right] at h1
    filter_upwards [h.eventually (Metric.ball_mem_nhds t' hδ)] with x hx
    rwa [Real.dist_eq] at hx
  filter_upwards [hσ.eventually (Metric.ball_mem_nhds s₀ hε), e1, e1', e2, e2', heq₁, heq₂]
    with x hx h1 h1' h2 h2' hq1 hq2
  obtain ⟨-, -, -, huniq⟩ := hall (σ x) (by rwa [Real.dist_eq] at hx)
  have hshift : projCurve F k₂ (σ x) (τ₂ x - m) = projCurve F k₂ (σ x) (τ₂ x) :=
    congrArg proj (EventBigon.familyCurve_sub_int F k₂ (σ x) (τ₂ x) hm0)
  have hshift' : projCurve F k₂' (σ x) (τ₂' x - m') = projCurve F k₂' (σ x) (τ₂' x) :=
    congrArg proj (EventBigon.familyCurve_sub_int F k₂' (σ x) (τ₂' x) hm0')
  have hA := huniq (τ₁ x) (τ₁' x) h1 h1' hq1
  have hB := huniq (τ₂ x - m) (τ₂' x - m') h2 h2' (by rw [hshift, hshift']; exact hq2)
  rw [hA.1, ← hB.1, hshift]

/-- Along a filter of members of a smooth family of tangles that converges to a member in generic
position, two double points of the projections that converge to one crossing of the limit
coincide eventually. -/
theorem IsSmoothFamily.eventually_projCurve_eq_of_proj_eq {F : ℝ → TangleB a c}
    (hF : IsSmoothFamily F) {s₀ : ℝ} (hg : (F s₀).HasGenericProjection) {X : Type*}
    {l : Filter X} {σ : X → ℝ} (hσ : Tendsto σ l (𝓝 s₀)) {k₁ k₁' k₂ k₂' : Fin a ⊕ Fin c}
    {τ₁ τ₁' τ₂ τ₂' : X → ℝ} {t₁ t₁' t₂ t₂' : ℝ} (ht₁ : t₁ ∈ Icc (0 : ℝ) 1)
    (ht₁' : t₁' ∈ Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Icc (0 : ℝ) 1) (ht₂' : t₂' ∈ Icc (0 : ℝ) 1)
    (hτ₁ : Tendsto τ₁ l (𝓝 t₁)) (hτ₁' : Tendsto τ₁' l (𝓝 t₁')) (hτ₂ : Tendsto τ₂ l (𝓝 t₂))
    (hτ₂' : Tendsto τ₂' l (𝓝 t₂'))
    (hne₁ : familyCurve F k₁ s₀ t₁ ≠ familyCurve F k₁' s₀ t₁')
    (hproj₁ : projCurve F k₁ s₀ t₁ = projCurve F k₁' s₀ t₁')
    (hne₂ : familyCurve F k₂ s₀ t₂ ≠ familyCurve F k₂' s₀ t₂')
    (hproj₂ : projCurve F k₂ s₀ t₂ = projCurve F k₂' s₀ t₂')
    (hx : projCurve F k₁ s₀ t₁ = projCurve F k₂ s₀ t₂)
    (heq₁ : ∀ᶠ x in l, projCurve F k₁ (σ x) (τ₁ x) = projCurve F k₁' (σ x) (τ₁' x))
    (heq₂ : ∀ᶠ x in l, projCurve F k₂ (σ x) (τ₂ x) = projCurve F k₂' (σ x) (τ₂' x)) :
    ∀ᶠ x in l, projCurve F k₁ (σ x) (τ₁ x) = projCurve F k₂ (σ x) (τ₂ x) := by
  have hc : ∀ (k : Fin a ⊕ Fin c) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      familyCurve F k s₀ t ∈ (F s₀).carrier := fun k t ht =>
    EventBigon.familyCurve_mem_carrier F s₀ k (mem_familyDomain_of_mem_Icc k ht)
  have h3 := hg.2.2
  rcases h3 _ (hc k₁ t₁ ht₁) _ (hc k₁' t₁' ht₁') _ (hc k₂ t₂ ht₂) hproj₁
    (hproj₁.symm.trans hx) with h | h | h
  · exact absurd h hne₁
  · -- the first branch of the second double point tends to the second branch of the crossing
    have hQ₂ : familyCurve F k₂' s₀ t₂' = familyCurve F k₁ s₀ t₁ := by
      rcases h3 _ (hc k₁ t₁ ht₁) _ (hc k₁' t₁' ht₁') _ (hc k₂' t₂' ht₂') hproj₁
        (hproj₁.symm.trans (hx.trans hproj₂)) with h' | h' | h'
      · exact absurd h' hne₁
      · exact absurd (h.symm.trans h') hne₂
      · exact h'.symm
    have key := hF.eventually_projCurve_eq_of_tendsto hg hσ ht₁ ht₁' ht₂' ht₂ hτ₁ hτ₁' hτ₂'
      hτ₂ hne₁ hproj₁ hQ₂ h.symm heq₁ (heq₂.mono fun x hx => hx.symm)
    filter_upwards [key, heq₂] with x h1 h2
    exact h1.trans h2.symm
  · have hQ₂ : familyCurve F k₂' s₀ t₂' = familyCurve F k₁' s₀ t₁' := by
      rcases h3 _ (hc k₁ t₁ ht₁) _ (hc k₁' t₁' ht₁') _ (hc k₂' t₂' ht₂') hproj₁
        (hproj₁.symm.trans (hx.trans hproj₂)) with h' | h' | h'
      · exact absurd h' hne₁
      · exact h'.symm
      · exact absurd (h.symm.trans h') hne₂
    exact hF.eventually_projCurve_eq_of_tendsto hg hσ ht₁ ht₁' ht₂ ht₂' hτ₁ hτ₁' hτ₂ hτ₂' hne₁
      hproj₁ h.symm hQ₂ heq₁ heq₂

/-- **No crossing appears.**  If a member of a smooth family of tangles is in generic position,
then the diagrams of all nearby members have at most as many crossings as its diagram. -/
theorem IsSmoothFamily.eventually_encard_crossings_le {F : ℝ → TangleB a c}
    (hF : IsSmoothFamily F) {s₀ : ℝ} (hg : (F s₀).HasGenericProjection) :
    ∀ᶠ s in 𝓝 s₀, (F s).crossings.encard ≤ (F s₀).crossings.encard := by
  have hfin := finite_crossings_of_hasGenericProjection hg
  by_contra hcon
  set N := (F s₀).crossings.ncard with hN
  have hNe : (F s₀).crossings.encard = (N : ℕ∞) := (hfin.cast_ncard_eq).symm
  -- the parameters with more crossings accumulate at `s₀`
  set S : Set ℝ := {s | ((N + 1 : ℕ) : ℕ∞) ≤ (F s).crossings.encard} with hS
  have hfreq : ∃ᶠ s in 𝓝 s₀, s ∈ S := by
    refine (not_eventually.1 hcon).mono fun s hs => ?_
    rw [hNe, not_le] at hs
    exact (ENat.add_one_le_iff (ENat.natCast_ne_top N)).2 hs
  have : NeBot (𝓝 s₀ ⊓ 𝓟 S) := frequently_mem_iff_neBot.1 hfreq
  set l : Ultrafilter ℝ := Ultrafilter.of (𝓝 s₀ ⊓ 𝓟 S) with hl
  have hle : (l : Filter ℝ) ≤ 𝓝 s₀ ⊓ 𝓟 S := Ultrafilter.of_le _
  have hσ : Tendsto (fun s : ℝ => s) l (𝓝 s₀) := hle.trans inf_le_left
  have hSl : ∀ᶠ s in (l : Filter ℝ), s ∈ S := (hle.trans inf_le_right) (mem_principal_self S)
  -- `N + 1` different crossings of the members with more crossings
  have hdata : ∀ s ∈ S, ∃ f : Fin (N + 1) → ℝ × ℝ, Function.Injective f ∧
      ∀ i, ∃ (k k' : Fin a ⊕ Fin c) (τ τ' : ℝ), τ ∈ Icc (0 : ℝ) 1 ∧ τ' ∈ Icc (0 : ℝ) 1 ∧
        familyCurve F k s τ ≠ familyCurve F k' s τ' ∧ projCurve F k s τ = f i ∧
        projCurve F k' s τ' = f i := by
    intro s hs
    obtain ⟨t, hts, ht⟩ := Set.exists_subset_encard_eq hs
    have htfin : t.Finite := Set.finite_of_encard_eq_coe ht
    have htn : t.ncard = N + 1 := by
      have := htfin.cast_ncard_eq
      rw [ht] at this
      exact_mod_cast this
    have := htfin.fintype
    have hcard : Fintype.card t = N + 1 := by
      rw [← htn, Set.ncard_eq_toFinset_card', Set.toFinset_card]
    let e : Fin (N + 1) ≃ t := (Fintype.equivFinOfCardEq hcard).symm
    refine ⟨fun i => (e i : ℝ × ℝ), fun i j hij => e.injective (Subtype.ext hij), fun i => ?_⟩
    obtain ⟨p, hp, q, hq, hpq, hpx, hqx⟩ := hts (e i).2
    obtain ⟨k, τ, hτ, rfl⟩ := EventBigon.exists_familyCurve_eq_of_mem_carrier F s hp
    obtain ⟨k', τ', hτ', rfl⟩ := EventBigon.exists_familyCurve_eq_of_mem_carrier F s hq
    exact ⟨k, k', τ, τ', hτ, hτ', hpq, hpx, hqx⟩
  have hnonempty : Nonempty (Fin a ⊕ Fin c) := by
    obtain ⟨s₁, hs₁⟩ := hfreq.exists
    obtain ⟨f₁, -, h⟩ := hdata s₁ hs₁
    obtain ⟨k, -⟩ := h 0
    exact ⟨k⟩
  choose! f hfinj κ κ' τ τ' hτ hτ' hne hpr hpr' using hdata
  -- along the ultrafilter the components are constant and the parameters converge
  have hconst : ∀ (g : ℝ → Fin (N + 1) → Fin a ⊕ Fin c) (i : Fin (N + 1)),
      ∃ k, ∀ᶠ s in (l : Filter ℝ), g s i = k := by
    intro g i
    obtain ⟨k, hk⟩ := (l.map fun s => g s i).eq_pure_of_finite
    refine ⟨k, ?_⟩
    have h1 : {k} ∈ (l.map fun s => g s i) := by
      rw [hk]
      exact mem_pure.2 rfl
    exact h1
  have hconv : ∀ (g : ℝ → Fin (N + 1) → ℝ), (∀ s ∈ S, ∀ i, g s i ∈ Icc (0 : ℝ) 1) →
      ∀ i : Fin (N + 1), ∃ t ∈ Icc (0 : ℝ) 1, Tendsto (fun s => g s i) l (𝓝 t) := by
    intro g hgI i
    have h1 : ((l.map fun s => g s i : Ultrafilter ℝ) : Filter ℝ) ≤ 𝓟 (Icc (0 : ℝ) 1) := by
      rw [le_principal_iff]
      exact hSl.mono fun s hs => hgI s hs i
    obtain ⟨t, ht, hlt⟩ := isCompact_Icc.ultrafilter_le_nhds _ h1
    exact ⟨t, ht, hlt⟩
  choose k hk using hconst κ
  choose k' hk' using hconst κ'
  choose t ht htend using hconv τ hτ
  choose t' ht' htend' using hconv τ' hτ'
  -- the limits are crossings of the diagram of `F s₀`
  have hev : ∀ i, ∀ᶠ s in (l : Filter ℝ),
      familyCurve F (k i) s (τ s i) ≠ familyCurve F (k' i) s (τ' s i) ∧
      projCurve F (k i) s (τ s i) = f s i ∧ projCurve F (k' i) s (τ' s i) = f s i := by
    intro i
    filter_upwards [hSl, hk i, hk' i] with s hs h1 h2
    rw [← h1, ← h2]
    exact ⟨hne s hs i, hpr s hs i, hpr' s hs i⟩
  have hlim : ∀ i, familyCurve F (k i) s₀ (t i) ≠ familyCurve F (k' i) s₀ (t' i) ∧
      projCurve F (k i) s₀ (t i) = projCurve F (k' i) s₀ (t' i) := fun i =>
    hF.ne_of_tendsto_of_ne hg hσ (ht i) (ht' i) (htend i) (htend' i)
      ((hev i).mono fun s hs => hs.1) ((hev i).mono fun s hs => hs.2.1.trans hs.2.2.symm)
  have hmem : ∀ i ∈ (univ : Set (Fin (N + 1))),
      projCurve F (k i) s₀ (t i) ∈ (F s₀).crossings := fun i _ =>
    ⟨_, EventBigon.familyCurve_mem_carrier F s₀ (k i) (mem_familyDomain_of_mem_Icc (k i) (ht i)),
      _, EventBigon.familyCurve_mem_carrier F s₀ (k' i)
        (mem_familyDomain_of_mem_Icc (k' i) (ht' i)), (hlim i).1, rfl, (hlim i).2.symm⟩
  -- two of them have the same limit
  obtain ⟨i, -, j, -, hij, hx⟩ := Set.exists_ne_map_eq_of_ncard_lt_of_maps_to
    (by rw [Set.ncard_univ, Nat.card_fin]; exact Nat.lt_succ_self N) hmem hfin
  have key := hF.eventually_projCurve_eq_of_proj_eq hg hσ (ht i) (ht' i) (ht j) (ht' j)
    (htend i) (htend' i) (htend j) (htend' j) (hlim i).1 (hlim i).2 (hlim j).1 (hlim j).2 hx
    ((hev i).mono fun s hs => hs.2.1.trans hs.2.2.symm)
    ((hev j).mono fun s hs => hs.2.1.trans hs.2.2.symm)
  obtain ⟨s, hs, h1, h2, h3⟩ := (hSl.and (key.and ((hev i).and (hev j)))).exists
  exact hij (hfinj s hs (h2.2.1.symm.trans (h1.trans h3.2.1)))

/-- **The number of crossings is locally constant.**  If a member of a smooth family of tangles
is in generic position, then the diagrams of all nearby members have the same number of crossings
as its diagram. -/
theorem IsSmoothFamily.eventually_encard_crossings_eq {F : ℝ → TangleB a c}
    (hF : IsSmoothFamily F) {s₀ : ℝ} (hg : (F s₀).HasGenericProjection) :
    ∀ᶠ s in 𝓝 s₀, (F s).crossings.encard = (F s₀).crossings.encard := by
  filter_upwards [hF.eventually_encard_crossings_ge hg,
    hF.eventually_encard_crossings_le hg] with s h1 h2
  exact le_antisymm h2 h1

/-- Along a smooth family of tangles in generic position the number of crossings of the diagram
does not change. -/
theorem IsSmoothFamily.encard_crossings_eq {F : ℝ → TangleB a c} (hF : IsSmoothFamily F)
    (hgen : ∀ s, (F s).HasGenericProjection) (s u : ℝ) :
    (F s).crossings.encard = (F u).crossings.encard :=
  ((IsLocallyConstant.iff_eventually_eq _).2 fun s₀ =>
    hF.eventually_encard_crossings_eq (hgen s₀)).apply_eq_of_preconnectedSpace s u

/-- **Isotopic plane diagrams have the same number of crossings.** -/
theorem DiagramIsotopic.encard_crossings_eq {T T' : TangleB a c} (h : T.DiagramIsotopic T') :
    T.crossings.encard = T'.crossings.encard := by
  obtain ⟨-, -, F, hF, -, hgen, -, -, h0, h1⟩ := h
  have hcr : ∀ {T₁ T₂ : TangleB a c}, T₁.carrier = T₂.carrier → T₁.crossings = T₂.crossings := by
    intro T₁ T₂ e
    unfold crossings
    rw [e]
  rw [← hcr h0, ← hcr h1]
  exact hF.encard_crossings_eq hgen 0 1

end TangleB
