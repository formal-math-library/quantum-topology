/-
Pieces of the components of a tangle between two points, avoiding a set of the plane.
-/
import Canon.Lemmas.Tangle.CarrierReparam
import Canon.Lemmas.Tangle.ArcInCurve
import Canon.Lemmas.Tangle.MarkingPoints
import Canon.Lemmas.Tangle.ProductWords

/-!
# Runs of a tangle between two points

A tangle runs from `p` to `q` avoiding a set `Z` of the plane if some component passes `p` and
afterwards `q`, and the projection of every point in between is outside `Z`.  In this form the
condition on the arcs of the code of a plane diagram does not mention parameters, so it can be
moved between tangles with the same oriented image.

## Main statements

* `TangleB.Runs.exists_next`: the run starts at every parameter of its first point.
* `TangleB.Runs.trans`: two runs with a common point make one.
* `TangleB.Runs.exists_circle`: a run that returns to its start covers a closed component.
* `TangleB.exists_strictMonoOn_lift`: a simple curve in the oriented image of a tangle is a
  component run in the positive direction.
* `TangleB.Runs.map`: runs of a tangle give runs of every tangle that contains a translate of its
  oriented image.
-/

open Set Filter
open scoped Topology

namespace TangleB

variable {k l : ℕ} {T : TangleB k l} {Z Z' : Set (ℝ × ℝ)} {p q r : ℝ × ℝ × ℝ}

/-- The tangle `T` runs from `p` to `q` and meets no point over `Z` in between. -/
def Runs (T : TangleB k l) (Z : Set (ℝ × ℝ)) (p q : ℝ × ℝ × ℝ) : Prop :=
  ∃ x : Fin k ⊕ Fin l, ∃ s ∈ familyDomain x, ∃ δ > 0, s + δ ∈ familyDomain x ∧
    T.curve x s = p ∧ T.curve x (s + δ) = q ∧ ∀ θ ∈ Ioo 0 δ, proj (T.curve x (s + θ)) ∉ Z

/-- A point of a component with a positive multiple of the velocity there lies in the oriented
image. -/
theorem curve_mem_orientedCarrier (T : TangleB k l) {x : Fin k ⊕ Fin l} {t : ℝ}
    (ht : t ∈ familyDomain x) : (T.curve x t, deriv (T.curve x) t) ∈ T.orientedCarrier := by
  rcases x with i | j
  · simpa [curve] using T.mem_orientedCarrier_arc i ht one_pos
  · simpa [curve] using T.mem_orientedCarrier_circle j t one_pos

/-- The components have non-zero velocity. -/
theorem deriv_curve_ne_zero (T : TangleB k l) {x : Fin k ⊕ Fin l} {t : ℝ}
    (ht : t ∈ familyDomain x) : deriv (T.curve x) t ≠ 0 := by
  rcases x with i | j
  · exact T.arc_deriv_ne_zero i t ht
  · exact T.circle_deriv_ne_zero j t

/-- The components are differentiable. -/
theorem differentiable_curve (T : TangleB k l) (x : Fin k ⊕ Fin l) :
    Differentiable ℝ (T.curve x) := by
  rcases x with i | j
  · exact (T.arc_contDiff i).differentiable (by simp)
  · exact (T.circle_contDiff j).differentiable (by simp)

/-- A run starts at every parameter of its first point. -/
theorem Runs.exists_next (h : T.Runs Z p q) {x : Fin k ⊕ Fin l} {s : ℝ} (hs : s ∈ familyDomain x)
    (hp : T.curve x s = p) :
    ∃ δ > 0, s + δ ∈ familyDomain x ∧ T.curve x (s + δ) = q ∧
      ∀ θ ∈ Ioo 0 δ, proj (T.curve x (s + θ)) ∉ Z := by
  obtain ⟨y, s', hs', δ, hδ, hδ', hp', hq, hZ⟩ := h
  obtain ⟨rfl, hss⟩ := T.curve_eq_imp hs hs' (hp.trans hp'.symm)
  have e : ∀ θ, T.curve x (s + θ) = T.curve x (s' + θ) := fun θ =>
    T.curve_eq_of_sameParam (hss.add_right θ)
  refine ⟨δ, hδ, ?_, (e δ).trans hq, fun θ hθ => by rw [e]; exact hZ θ hθ⟩
  rcases x with i | j
  · have hss' : s = s' := hss
    rw [hss']
    exact hδ'
  · exact mem_univ _

/-- Runs avoid also every smaller set. -/
theorem Runs.mono (h : T.Runs Z p q) (hZ : Z' ⊆ Z) : T.Runs Z' p q := by
  obtain ⟨x, s, hs, δ, hδ, hδ', hp, hq, hno⟩ := h
  exact ⟨x, s, hs, δ, hδ, hδ', hp, hq, fun θ hθ hmem => hno θ hθ (hZ hmem)⟩

/-- The end of a run lies on the tangle. -/
theorem Runs.right_mem_carrier (h : T.Runs Z p q) : q ∈ T.carrier := by
  obtain ⟨x, s, -, δ, -, hδ, -, rfl, -⟩ := h
  exact T.curve_mem_carrier_of_mem_familyDomain hδ

/-- A run that starts on a closed component ends on it. -/
theorem Runs.exists_circle_eq (h : T.Runs Z p q) {j : Fin l} {t : ℝ} (hp : T.circle j t = p) :
    ∃ t', T.circle j t' = q := by
  obtain ⟨δ, -, -, hq, -⟩ := h.exists_next (x := Sum.inr j) (mem_univ t) hp
  exact ⟨_, hq⟩

/-- A run that ends on a closed component starts on it. -/
theorem Runs.exists_circle_eq_left (h : T.Runs Z p q) {j : Fin l} {t : ℝ}
    (hq : T.circle j t = q) : ∃ t', T.circle j t' = p := by
  obtain ⟨x, s, -, δ, -, hδ, hp, hq', -⟩ := h
  obtain ⟨rfl, -⟩ := T.curve_eq_imp (y := Sum.inr j) hδ (mem_univ t) (hq'.trans hq.symm)
  exact ⟨s, hp⟩

/-- Two runs with a common point make one, which avoids the points that both avoid and the
common point does. -/
theorem Runs.trans (h₁ : T.Runs Z p q) (h₂ : T.Runs Z q r) (hZ : Z' ⊆ Z) (hq : proj q ∉ Z') :
    T.Runs Z' p r := by
  obtain ⟨x, s, hs, δ, hδ, hδ', hp, hq', hno⟩ := h₁
  obtain ⟨ε, hε, hε', hr, hno'⟩ := h₂.exists_next hδ' hq'
  refine ⟨x, s, hs, δ + ε, by linarith, by rwa [← add_assoc], hp, by rw [← add_assoc]; exact hr,
    fun θ hθ => ?_⟩
  rcases lt_trichotomy θ δ with hlt | rfl | hgt
  · exact fun hmem => hno θ ⟨hθ.1, hlt⟩ (hZ hmem)
  · rw [hq']
    exact hq
  · have := hno' (θ - δ) ⟨by linarith, by linarith [hθ.2]⟩
    rw [show s + δ + (θ - δ) = s + θ by ring] at this
    exact fun hmem => this (hZ hmem)

/-- A run that returns to its start covers a closed component, which meets no point over `Z`
except the start. -/
theorem Runs.exists_circle (h : T.Runs Z p p) :
    ∃ j, (∃ t, T.circle j t = p) ∧ ∀ t, proj (T.circle j t) ∈ Z → T.circle j t = p := by
  obtain ⟨x, s, hs, δ, hδ, hδ', hp, hq, hno⟩ := h
  obtain ⟨-, hsame⟩ := T.curve_eq_imp hδ' hs (hq.trans hp.symm)
  rcases x with i | j
  · have : s + δ = s := hsame
    linarith
  · obtain ⟨z, hz⟩ : ∃ z : ℤ, s + δ - s = z := hsame
    rw [add_sub_cancel_left] at hz
    have hz1 : (1 : ℝ) ≤ z := by
      have : (0 : ℤ) < z := by exact_mod_cast hz ▸ hδ
      exact_mod_cast this
    refine ⟨j, ⟨s, hp⟩, fun t ht => ?_⟩
    have hper : T.circle j (s + Int.fract (t - s)) = T.circle j t :=
      T.curve_eq_of_sameParam (x := Sum.inr j) ⟨-⌊t - s⌋, by
        rw [Int.fract]
        push_cast
        ring⟩
    rcases (Int.fract_nonneg (t - s)).eq_or_lt with h0 | h0
    · rw [← hper, ← h0, add_zero]
      exact hp
    · refine absurd ?_ (hno (Int.fract (t - s))
        ⟨h0, (Int.fract_lt_one _).trans_le (hz ▸ hz1)⟩)
      rw [show T.curve (Sum.inr j) (s + Int.fract (t - s)) = T.circle j t from hper]
      exact ht

/-- The closed component through `p`, run once around. -/
theorem runs_circle (T : TangleB k l) (j : Fin l) (t : ℝ) {Z : Set (ℝ × ℝ)}
    (h : ∀ θ ∈ Ioo (0 : ℝ) 1, proj (T.circle j (t + θ)) ∉ Z) :
    T.Runs Z (T.circle j t) (T.circle j t) :=
  ⟨Sum.inr j, t, mem_univ _, 1, one_pos, mem_univ _, rfl, T.circle_periodic j t, h⟩

/-! ### Lifting a curve to the parameters of a tangle -/

/-- A simple curve whose points and velocities lie in the oriented image of a tangle is part of
one component, and the parameters of this component increase along it. -/
theorem exists_strictMonoOn_lift (T : TangleB k l) {γ : ℝ → ℝ × ℝ × ℝ} (hγ : Differentiable ℝ γ)
    {u v : ℝ} (huv : u < v) (hinj : InjOn γ (Icc u v))
    (hmem : ∀ t ∈ Icc u v, (γ t, deriv γ t) ∈ T.orientedCarrier) :
    ∃ (x : Fin k ⊕ Fin l) (φ : ℝ → ℝ), ContinuousOn φ (Icc u v) ∧ StrictMonoOn φ (Icc u v) ∧
      ∀ t ∈ Icc u v, φ t ∈ familyDomain x ∧ T.curve x (φ t) = γ t := by
  have hcar : ∀ t ∈ Icc u v, γ t ∈ T.carrier := fun t ht =>
    T.mem_carrier_iff_exists.2 ⟨_, hmem t ht⟩
  have hu : u ∈ Icc u v := left_mem_Icc.2 huv.le
  obtain ⟨x, hx⟩ : ∃ x, γ u ∈ T.component x :=
    mem_iUnion.1 (T.carrier_eq_iUnion_component ▸ hcar u hu)
  have hsub : γ '' Icc u v ⊆ T.component x := by
    refine subset_of_isPreconnected_of_subset_iUnion T.isClosed_component
      (fun m m' => T.eq_of_component_inter_nonempty)
      (isPreconnected_Icc.image _ hγ.continuous.continuousOn) ?_ ⟨γ u, mem_image_of_mem _ hu, hx⟩
    rintro _ ⟨t, ht, rfl⟩
    exact T.carrier_eq_iUnion_component ▸ hcar t ht
  obtain ⟨φ, hφ, hφ'⟩ : ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc u v) ∧
      ∀ t ∈ Icc u v, φ t ∈ familyDomain x ∧ T.curve x (φ t) = γ t := by
    rcases x with i | j
    · exact exists_continuousOn_lift isCompact_Icc Subset.rfl
        (T.arc_contDiff i).continuous.continuousOn
        (fun s hs t ht e => (T.arc_injective i i s hs t ht e).2) hγ.continuous.continuousOn
        (fun t ht => hsub (mem_image_of_mem _ ht)) fun t _ s hs _ => hs
    · have hper := T.circle_periodic j
      obtain ⟨τ, hτ⟩ : ∃ τ, T.circle j τ ∉ γ '' Icc u v := by
        have himg : (fun r => γ (u + r * (v - u))) '' Icc (0 : ℝ) 1 = γ '' Icc u v := by
          refine Subset.antisymm ?_ ?_
          · rintro _ ⟨r, hr, rfl⟩
            exact ⟨_, ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩, rfl⟩
          · rintro _ ⟨t, ht, rfl⟩
            refine ⟨(t - u) / (v - u), ⟨div_nonneg (by linarith [ht.1]) (by linarith), ?_⟩, ?_⟩
            · rw [div_le_one (by linarith)]
              linarith [ht.2]
            · show γ (u + (t - u) / (v - u) * (v - u)) = γ t
              rw [div_mul_cancel₀ _ (by linarith : v - u ≠ 0), add_sub_cancel]
        obtain ⟨τ, hτ⟩ := exists_notMem_iUnion_image (ι := Unit)
          (T.circle_contDiff j).continuous hper
          (fun s hs t ht e => (T.circle_injective j j s hs t ht e).2)
          (α := fun _ r => γ (u + r * (v - u)))
          (fun _ => (hγ.continuous.comp (by fun_prop)).continuousOn)
          (fun _ s hs t ht e => by
            have := hinj ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
              ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩ e
            exact mul_right_cancel₀ (by linarith : v - u ≠ 0) (add_left_cancel this))
          (fun a b h => absurd (Subsingleton.elim a b) h)
        exact ⟨τ, himg ▸ hτ ()⟩
      have hrange : ∀ t ∈ Icc u v, γ t ∈ T.circle j '' Ioo τ (τ + 1) := by
        intro t ht
        obtain ⟨s, hs⟩ := hsub (mem_image_of_mem _ ht)
        have e : T.circle j (τ + Int.fract (s - τ)) = γ t := by
          rw [← hs]
          exact T.curve_eq_of_sameParam (x := Sum.inr j) ⟨-⌊s - τ⌋, by
            rw [Int.fract]
            push_cast
            ring⟩
        refine ⟨_, ⟨?_, by linarith [Int.fract_lt_one (s - τ)]⟩, e⟩
        rcases (Int.fract_nonneg (s - τ)).eq_or_lt with h0 | h0
        · exact absurd ⟨t, ht, by rw [← e, ← h0, add_zero]⟩ hτ
        · linarith
      have hoff : ∀ t ∈ Icc u v, ∀ s ∈ Icc τ (τ + 1), T.circle j s = γ t →
          s ∈ Ioo τ (τ + 1) := fun t ht s hs e =>
        ⟨lt_of_le_of_ne hs.1 fun h => hτ ⟨t, ht, by rw [← e, ← h]⟩,
          lt_of_le_of_ne hs.2 fun h => hτ ⟨t, ht, by rw [← e, h, hper]⟩⟩
      obtain ⟨φ, hφ, hφ'⟩ := exists_continuousOn_lift (K := Icc τ (τ + 1)) (K₀ := Ioo τ (τ + 1))
        isCompact_Icc Ioo_subset_Icc_self (T.circle_contDiff j).continuous.continuousOn
        (fun s hs t ht e => by
          obtain ⟨-, n, hn⟩ := T.circle_eq_imp e
          have h1 : (n : ℝ) < 1 := by linarith [hs.2, ht.1]
          have h2 : (-1 : ℝ) < n := by linarith [hs.1, ht.2]
          have : n = 0 := by
            have h1' : n < 1 := by exact_mod_cast h1
            have h2' : -1 < n := by exact_mod_cast h2
            omega
          rw [this] at hn
          push_cast at hn
          linarith) hγ.continuous.continuousOn hrange hoff
      exact ⟨φ, hφ, fun t ht => ⟨mem_univ _, (hφ' t ht).2⟩⟩
  have hφinj : InjOn φ (Icc u v) := fun s hs t ht e =>
    hinj hs ht (by rw [← (hφ' s hs).2, ← (hφ' t ht).2, e])
  refine ⟨x, φ, hφ, ?_, hφ'⟩
  rcases hφ.strictMonoOn_of_injOn_Icc' huv.le hφinj with hmono | hanti
  · exact hmono
  · exfalso
    obtain ⟨t₀, ht₀, ht₀'⟩ := exists_between huv
    have hmem₀ : t₀ ∈ Icc u v := ⟨ht₀.le, ht₀'.le⟩
    obtain ⟨hdom, hpt⟩ := hφ' t₀ hmem₀
    obtain ⟨c, hc, hv⟩ := T.exists_pos_smul_eq_of_mem_orientedCarrier
      (hpt ▸ T.curve_mem_orientedCarrier hdom) (hmem t₀ hmem₀)
    obtain ⟨ℓ, hℓ⟩ := exists_functional_pos (T.deriv_curve_ne_zero hdom)
    have hβ : HasDerivAt (fun s => ℓ (T.curve x s)) (ℓ (deriv (T.curve x) (φ t₀))) (φ t₀) :=
      ℓ.hasFDerivAt.comp_hasDerivAt _ (T.differentiable_curve x _).hasDerivAt
    have hα : HasDerivAt (fun t => ℓ (γ t)) (ℓ (deriv γ t₀)) t₀ :=
      ℓ.hasFDerivAt.comp_hasDerivAt _ (hγ t₀).hasDerivAt
    have hℓγ : 0 < ℓ (deriv γ t₀) := by
      rw [hv, map_smul, smul_eq_mul]
      exact mul_pos hc hℓ
    have hnear : ∀ᶠ t in 𝓝[>] t₀, t ∈ Icc u v := by
      filter_upwards [Ioo_mem_nhdsGT ht₀'] with t ht using ⟨by linarith [ht.1], ht.2.le⟩
    have htend : Tendsto φ (𝓝[>] t₀) (𝓝[≠] φ t₀) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (hφ.continuousAt (Icc_mem_nhds ht₀ ht₀')).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [hnear, self_mem_nhdsWithin] with t ht hgt
        exact (hanti hmem₀ ht hgt).ne
    have h1 := htend.eventually (eventually_mul_pos_of_hasDerivAt hβ hℓ.ne')
    have h2 := (eventually_mul_pos_of_hasDerivAt hα hℓγ.ne').filter_mono
      (nhdsWithin_mono _ fun t (ht : t₀ < t) => ht.ne')
    obtain ⟨t, ⟨ht, hgt⟩, h1', h2'⟩ :=
      ((hnear.and self_mem_nhdsWithin).and (h1.and h2)).exists
    have hgt' : t₀ < t := hgt
    simp only [(hφ' t ht).2, hpt] at h1'
    have h3 : ℓ (deriv (T.curve x) (φ t₀)) * (φ t - φ t₀) < 0 :=
      mul_neg_of_pos_of_neg hℓ (by linarith [hanti hmem₀ ht hgt'])
    have h4 : 0 < ℓ (deriv γ t₀) * (t - t₀) := mul_pos hℓγ (by linarith)
    nlinarith [(pos_iff_pos_of_mul_pos h2').2 h4]

/-- The interior points of a component lie in the open box. -/
theorem curve_add_mem_openBox (T : TangleB k l) {x : Fin k ⊕ Fin l} {s δ θ : ℝ}
    (hs : s ∈ familyDomain x) (hδ : s + δ ∈ familyDomain x) (hθ : θ ∈ Ioo 0 δ) :
    T.curve x (s + θ) ∈ openBox T.width T.height := by
  rcases x with i | j
  · exact T.arc_mem_openBox i _ ⟨by linarith [hs.1, hθ.1], by linarith [hδ.2, hθ.2]⟩
  · exact T.circle_mem_openBox j _

/-- **Runs move along translations of oriented images.**  If the oriented image of `T₁`,
translated by `w`, lies in that of `T`, a run of `T₁` avoiding `Z` gives a run of `T` avoiding
`Z'`, provided the translate of an interior point of `T₁` lies over `Z'` only if the point lies
over `Z`. -/
theorem Runs.map {k₁ l₁ : ℕ} {T₁ : TangleB k₁ l₁} (h : T₁.Runs Z p q) {w : ℝ × ℝ × ℝ}
    (hw : ∀ e ∈ T₁.orientedCarrier, (e.1 + w, e.2) ∈ T.orientedCarrier)
    (hZ : ∀ e ∈ T₁.carrier, e ∈ openBox T₁.width T₁.height → proj (e + w) ∈ Z' → proj e ∈ Z) :
    T.Runs Z' (p + w) (q + w) := by
  obtain ⟨x, s, hs, δ, hδ, hδ', rfl, rfl, hno⟩ := h
  obtain ⟨n, hn⟩ : ∃ n : ℕ, δ ≤ (n : ℝ) / 2 := ⟨⌈2 * δ⌉₊, by linarith [Nat.le_ceil (2 * δ)]⟩
  induction n generalizing s δ with
  | zero => exact absurd hn (by simp; linarith)
  | succ n ih =>
    have hdom : ∀ θ ∈ Icc (0 : ℝ) δ, s + θ ∈ familyDomain x := by
      intro θ hθ
      rcases x with i | j
      · exact ⟨by linarith [hs.1, hθ.1], by linarith [hδ'.2, hθ.2]⟩
      · exact mem_univ _
    have hint : ∀ θ ∈ Ioo 0 δ, proj (T₁.curve x (s + θ) + w) ∉ Z' := fun θ hθ hmem =>
      hno θ hθ (hZ _ (T₁.curve_mem_carrier_of_mem_familyDomain (hdom θ ⟨hθ.1.le, hθ.2.le⟩))
        (T₁.curve_add_mem_openBox hs hδ' hθ) hmem)
    by_cases hshort : δ ≤ 1 / 2
    · obtain ⟨y, φ, hφ, hmono, hφ'⟩ := T.exists_strictMonoOn_lift
        (γ := fun t => T₁.curve x (s + t) + w)
        (((T₁.differentiable_curve x).comp (by fun_prop)).add_const w) hδ
        (fun a ha b hb e => by
          have e' : T₁.curve x (s + a) = T₁.curve x (s + b) := add_right_cancel e
          obtain ⟨-, hab⟩ := T₁.curve_eq_imp (hdom a ha) (hdom b hb) e'
          rcases x with i | j
          · exact add_left_cancel (hab : s + a = s + b)
          · obtain ⟨z, hz⟩ : ∃ z : ℤ, s + a - (s + b) = z := hab
            have h1 : (z : ℝ) < 1 := by linarith [ha.2, hb.1]
            have h2 : (-1 : ℝ) < z := by linarith [ha.1, hb.2]
            have : z = 0 := by
              have h1' : z < 1 := by exact_mod_cast h1
              have h2' : -1 < z := by exact_mod_cast h2
              omega
            rw [this] at hz
            push_cast at hz
            linarith)
        (fun t ht => by
          have hd : deriv (fun t => T₁.curve x (s + t) + w) t = deriv (T₁.curve x) (s + t) := by
            rw [deriv_add_const, deriv_comp_const_add]
          rw [hd]
          exact hw _ (T₁.curve_mem_orientedCarrier (hdom t ht)))
      obtain ⟨hd0, he0⟩ := hφ' 0 (left_mem_Icc.2 hδ.le)
      obtain ⟨hd1, he1⟩ := hφ' δ (right_mem_Icc.2 hδ.le)
      refine ⟨y, φ 0, hd0, φ δ - φ 0, sub_pos.2 (hmono (left_mem_Icc.2 hδ.le)
        (right_mem_Icc.2 hδ.le) hδ), by rwa [add_sub_cancel], by simpa using he0,
        by rw [add_sub_cancel]; exact he1, fun θ hθ => ?_⟩
      obtain ⟨t, ht, e⟩ := intermediate_value_Ioo hδ.le hφ
        (show φ 0 + θ ∈ Ioo (φ 0) (φ δ) from ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
      rw [← e, (hφ' t (Ioo_subset_Icc_self ht)).2]
      exact hint t ht
    · have hlt : 1 / 2 < δ := not_le.1 hshort
      have hm : (1 / 2 : ℝ) ∈ Icc 0 δ := ⟨by norm_num, hlt.le⟩
      have hfirst := ih s hs (1 / 2) (by norm_num) (hdom _ hm) (fun θ hθ =>
        hno θ ⟨hθ.1, hθ.2.trans hlt⟩)
      have hsecond := ih (s + 1 / 2) (hdom _ hm) (δ - 1 / 2) (by linarith)
        (by rw [show s + 1 / 2 + (δ - 1 / 2) = s + δ by ring]; exact hδ') (fun θ hθ => by
          rw [show s + 1 / 2 + θ = s + (1 / 2 + θ) by ring]
          exact hno _ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
      rw [show s + 1 / 2 + (δ - 1 / 2) = s + δ by ring] at hsecond
      refine (hfirst ?_).trans (hsecond ?_) Subset.rfl (hint _ ⟨by norm_num, hlt⟩)
      · have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        rcases n with _ | n
        · simp at hn
          linarith
        · push_cast
          linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      · push_cast at hn
        linarith

end TangleB
