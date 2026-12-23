/-
The heights of a family of links are compared in one way along moving intersection points.
-/
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.FamilyCrossingless
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.LinkFamily

/-!
# Moving intersection points of a family of links

In a family of links let two parameters, one on each of two curves, move continuously such that
their images agree at every time. Then they are at every time one place of one curve, or two fixed
ends of arcs, or the two parameters of a crossing; so the comparison of the heights is constant.

## Main results

* `Published3.Links.MarkedLink.height_le_iff`: the comparison at the first time is the one at the
  last time.
-/

open Set Filter Metric Topology

noncomputable section

namespace Published3.Links.MarkedLink

open Canon.MarkedSurface

variable {S : Canon.MarkedSurface} (F : LinkFamily S) {i j : Fin F.numCurves}
  {t u : C(unitInterval, ℝ)}

/-- A property of times that is closed and stable holds at all times or never. -/
private theorem forall_of_isClopen {P : unitInterval → Prop} (hc : IsClosed {s | P s})
    (ho : ∀ s, P s → ∀ᶠ s' in 𝓝 s, P s') {s₀ : unitInterval} (h₀ : P s₀) (s : unitInterval) :
    P s :=
  eq_univ_iff_forall.1 ((isClopen_iff.1 ⟨hc, isOpen_iff_mem_nhds.2 ho⟩).resolve_left
    (nonempty_iff_ne_empty.1 ⟨s₀, h₀⟩)) s

/-- Parameters that are one place of a curve at one time are so at every time. -/
theorem eq_add_int_of_eq (ht : ∀ s, t s ∈ paramDomain (F.isArc i))
    (hu : ∀ s, u s ∈ paramDomain (F.isArc i))
    (h : ∀ s : unitInterval, F.curve i s (t s) = F.curve i s (u s))
    {k : ℤ} (hk : F.isArc i = true → k = 0) {s₀ : unitInterval} (h₀ : u s₀ = t s₀ + k)
    (s : unitInterval) : u s = t s + k := by
  refine forall_of_isClopen (P := fun s => u s = t s + k)
    (isClosed_eq u.continuous (t.continuous.add continuous_const)) (fun s₁ h₁ => ?_) h₀ s
  obtain ⟨ε, hε, hinj⟩ := exists_injOn_family F.contMDiffOn_prod F.isTransverse
    (s₀ := (s₁ : ℝ)) (ht s₁)
  have huk : Tendsto (fun s => u s - k) (𝓝 s₁) (𝓝 (t s₁)) := by
    simpa [h₁, Pi.sub_def] using (u.continuous.sub (continuous_const (y := (k : ℝ)))).tendsto s₁
  filter_upwards [(continuous_subtype_val.tendsto s₁).eventually_mem (ball_mem_nhds _ hε),
    (t.continuous.tendsto s₁).eventually_mem (ball_mem_nhds _ hε),
    huk.eventually_mem (ball_mem_nhds _ hε)] with s h1 h2 h3
  have hd : u s - k ∈ paramDomain (F.isArc i) := by
    cases hi : F.isArc i
    · trivial
    · simpa [hk hi, hi] using hu s
  have hper : F.curve i s (u s - k) = F.curve i s (u s) := by
    cases hi : F.isArc i
    · simpa [sub_eq_add_neg] using ((F.isTransverse s).periodic hi).int_mul (-k) (u s)
    · simp [hk hi]
  linarith [hinj s h1 ⟨h2, ht s⟩ ⟨h3, hd⟩ ((h s).trans hper.symm)]

/-- Parameters that are two different ends at one time are so at every time. -/
theorem eq_endParam_of_eq (ht : ∀ s, t s ∈ paramDomain (F.isArc i))
    (hu : ∀ s, u s ∈ paramDomain (F.isArc j))
    (h : ∀ s : unitInterval, F.curve i s (t s) = F.curve j s (u s))
    (hi : F.isArc i = true) (hj : F.isArc j = true) {a b : Bool} (hab : ¬(i = j ∧ a = b))
    {s₀ : unitInterval} (h₀ : t s₀ = endParam a ∧ u s₀ = endParam b)
    (s : unitInterval) : t s = endParam a ∧ u s = endParam b := by
  refine forall_of_isClopen (P := fun s => t s = endParam a ∧ u s = endParam b)
    ((isClosed_eq t.continuous continuous_const).inter (isClosed_eq u.continuous continuous_const))
    (fun s₁ ⟨h₁, h₂⟩ => ?_) h₀ s
  have hmeet : ∀ᶠ s : unitInterval in 𝓝 s₁, ¬(t s ∈ innerDomain true ∧ u s ∈ innerDomain true) := by
    have he : F.curve i s₁ (endParam a) = F.curve j s₁ (endParam b) := by rw [← h₁, ← h₂, h]
    have h1 := eventually_nhdsWithin_iff.1 (eventually_not_meets_at_end F.contMDiffOn_prod
      F.isTransverse hi hj hab he)
    have h2 : Tendsto (fun s : unitInterval => ((s : ℝ), t s, u s)) (𝓝 s₁)
        (𝓝 ((s₁ : ℝ), endParam a, endParam b)) := by
      rw [← h₁, ← h₂]
      exact (continuous_subtype_val.prodMk (t.continuous.prodMk u.continuous)).tendsto s₁
    filter_upwards [h2.eventually h1] with s h3 h4 using h3 h4 (h s)
  have hnear : ∀ {w : C(unitInterval, ℝ)} {c : Bool}, w s₁ = endParam c →
      ∀ᶠ s in 𝓝 s₁, ∀ c', w s = endParam c' → c' = c := fun {w c} hw => by
    have h1 : ∀ᶠ s in 𝓝 s₁, w s ≠ endParam (!c) :=
      (w.continuous.tendsto s₁).eventually (isOpen_ne.mem_nhds (by
        rw [hw]; cases c <;> simp [endParam]))
    filter_upwards [h1] with s h1 c' hc'
    cases c <;> cases c' <;> simp_all
  filter_upwards [hmeet, hnear h₁, hnear h₂] with s h1 h2 h3
  have hm := (F.isTransverse s).mem_marked_iff (ht s)
  have hm' := (F.isTransverse s).mem_marked_iff (hu s)
  rw [h s, hm'] at hm
  rcases mem_innerDomain_or_eq_endParam (ht s) with hti | hte
  · rcases mem_innerDomain_or_eq_endParam (hu s) with hui | hue
    · exact absurd ⟨hi ▸ hti, hj ▸ hui⟩ h1
    · exact absurd (h s ▸ hm'.2 hue) ((F.isTransverse s).notMem_marked hti)
  · obtain ⟨-, c', hc'⟩ := hm.2 hte
    obtain ⟨-, c, hc⟩ := hte
    exact ⟨h2 c hc ▸ hc, h3 c' hc' ▸ hc'⟩

/-- **Moving intersection points.** Along two parameters which have the same image at every time
the comparison of the heights does not change. -/
theorem height_le_iff (ht : ∀ s, t s ∈ paramDomain (F.isArc i))
    (hu : ∀ s, u s ∈ paramDomain (F.isArc j))
    (h : ∀ s : unitInterval, F.curve i s (t s) = F.curve j s (u s)) :
    F.height j 0 (u 0) ≤ F.height i 0 (t 0) ↔ F.height j 1 (u 1) ≤ F.height i 1 (t 1) := by
  by_cases hA : i = j ∧ ∃ k : ℤ, (F.isArc i = true → k = 0) ∧ ∃ s, u s = t s + k
  · obtain ⟨rfl, k, hk, s₀, h₀⟩ := hA
    have key : ∀ s : unitInterval, F.height i s (u s) = F.height i s (t s) := fun s => by
      rw [eq_add_int_of_eq F ht hu h hk h₀ s]
      cases hi : F.isArc i
      · simpa using (F.periodic_height i s hi).int_mul k (t s)
      · simp [hk hi]
    have h0 := key 0
    have h1 := key 1
    simp only [Icc.coe_zero, Icc.coe_one] at h0 h1
    simp [h0, h1]
  by_cases hB : ∃ a b, ∃ s, t s = endParam a ∧ u s = endParam b ∧ F.isArc i = true ∧
      F.isArc j = true
  · obtain ⟨a, b, s₀, h1, h2, hi, hj⟩ := hB
    have hab : ¬(i = j ∧ a = b) := fun ⟨e, e'⟩ => hA ⟨e, 0, fun _ => rfl, s₀, by simp [h1, h2, e']⟩
    have key := eq_endParam_of_eq F ht hu h hi hj hab ⟨h1, h2⟩
    rw [(key 0).1, (key 0).2, (key 1).1, (key 1).2, ← not_lt, ← not_lt]
    refine not_congr (F.height_end_lt_iff 0 1 i j a b hi hj ?_)
    simpa [(key 0).1, (key 0).2] using h 0
  have hin : ∀ s, t s ∈ innerDomain (F.isArc i) ∧ u s ∈ innerDomain (F.isArc j) := fun s => by
    rcases mem_innerDomain_or_eq_endParam (ht s) with hti | hte <;>
      rcases mem_innerDomain_or_eq_endParam (hu s) with hui | hue
    · exact ⟨hti, hui⟩
    · exact absurd (h s ▸ ((F.isTransverse s).mem_marked_iff (hu s)).2 hue)
        ((F.isTransverse s).notMem_marked hti)
    · exact absurd (h s ▸ ((F.isTransverse s).mem_marked_iff (ht s)).2 hte)
        ((F.isTransverse s).notMem_marked hui)
    · obtain ⟨hi, a, ha⟩ := hte
      obtain ⟨hj, b, hb⟩ := hue
      exact absurd ⟨a, b, s, ha, hb, hi, hj⟩ hB
  have hne : ∀ s : unitInterval, F.height i s (t s) ≠ F.height j s (u s) := fun s => by
    refine F.height_ne s i j _ (hin s).1 _ (hin s).2 (h s) ?_
    rintro ⟨rfl, k, hk⟩
    refine hA ⟨rfl, k, fun hi => ?_, s, hk⟩
    have h1 := hin s
    rw [hi] at h1
    have h2 : ((k : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [h1.1.1, h1.2.2]
    have h3 : (((-1) : ℤ) : ℝ) < k := by push_cast; linarith [h1.1.2, h1.2.1]
    rw [Int.cast_lt] at h2 h3
    omega
  have hc : ∀ {k : Fin F.numCurves} {w : C(unitInterval, ℝ)},
      (∀ s, w s ∈ paramDomain (F.isArc k)) → Continuous fun s : unitInterval =>
        F.height k s (w s) := fun {k w} hw =>
    (F.continuousOn_height k).comp_continuous (continuous_subtype_val.prodMk w.continuous)
      fun s => ⟨trivial, hw s⟩
  have hlt : ∀ s s' : unitInterval, F.height i s (t s) < F.height j s (u s) →
      F.height i s' (t s') < F.height j s' (u s') := fun s s' hs => by
    refine forall_of_isClopen (P := fun s => F.height i s (t s) < F.height j s (u s)) ?_
      (fun s₁ => (isOpen_lt (hc ht) (hc hu)).mem_nhds) hs s'
    have : {s : unitInterval | F.height i s (t s) < F.height j s (u s)} =
        {s : unitInterval | F.height i s (t s) ≤ F.height j s (u s)} :=
      Set.ext fun s => (hne s).le_iff_lt.symm
    exact this ▸ isClosed_le (hc ht) (hc hu)
  rw [← not_lt, ← not_lt]
  exact not_congr ⟨fun h => by simpa using hlt 0 1 (by simpa using h),
    fun h => by simpa using hlt 1 0 (by simpa using h)⟩

end Published3.Links.MarkedLink
