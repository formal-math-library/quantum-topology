/-
Two maps that lift some homotopies and not others.
-/
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Separation.Lemmas

/-!
# Maps that lift some homotopies

The projection of the punctured plane to the line lifts paths from every point over their start,
but not every homotopy of an interval. The leaning comb, the segment `y = 0` and the segments
`y = x + 1 / (n + 1)` over the unit interval, lifts the homotopies of connected spaces, so those of
cubes, but not those of a convergent sequence.

## Main statements

* `exists_path_lift_puncturedPlane`, `exists_square_not_lift_puncturedPlane`: the punctured plane.
* `exists_lift_leaningComb`, `exists_not_lift_leaningComb`: the leaning comb.
-/

open Topology Set
open scoped unitInterval

namespace Supplements.HomotopyLifting

/-! ### The punctured plane -/

/-- A path in the line lifts to the punctured plane from every point over its start. -/
theorem exists_path_lift_puncturedPlane (e : {v : ℝ × ℝ // v ≠ 0}) (γ : C(I, ℝ))
    (h : γ 0 = e.1.1) :
    ∃ δ : C(I, {v : ℝ × ℝ // v ≠ 0}), δ 0 = e ∧ ∀ t, (δ t).1.1 = γ t := by
  obtain ⟨⟨x, y⟩, he⟩ := e
  change γ 0 = x at h
  by_cases hy : y = 0
  · have hx : x ≠ 0 := fun hx => he (by rw [hx, hy, Prod.mk_zero_zero])
    refine ⟨⟨fun t => ⟨(γ t, |γ t - x|), fun h0 => ?_⟩, by fun_prop⟩, ?_, fun t => rfl⟩
    · obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 h0
      exact hx (by rw [h1, zero_sub, abs_neg, abs_eq_zero] at h2; exact h2)
    · exact Subtype.ext (Prod.ext h (by simp [h, hy]))
  · exact ⟨⟨fun t => ⟨(γ t, y), fun h0 => hy (Prod.mk_eq_zero.1 h0).2⟩, by fun_prop⟩,
      Subtype.ext (Prod.ext h rfl), fun t => rfl⟩

/-- A function on the unit interval without zeros keeps its sign. -/
theorem neg_of_forall_ne_zero {f : I → ℝ} (hf : Continuous f) (h : ∀ t, f t ≠ 0) {s t : I}
    (hs : f s < 0) : f t < 0 := by
  by_contra ht
  obtain ⟨u, hu⟩ := mem_range_of_exists_le_of_exists_ge hf ⟨s, hs.le⟩ ⟨t, not_lt.1 ht⟩
  exact h u hu

/-- Some homotopy of an interval in the line, with a lift of its start to the punctured plane, has
no lift that begins with it. -/
theorem exists_square_not_lift_puncturedPlane :
    ∃ (g : C(I^(Fin 1), {v : ℝ × ℝ // v ≠ 0})) (H : C((I^(Fin 1)) × I, ℝ)),
      (∀ c, H (c, 0) = (g c).1.1) ∧
        ¬ ∃ G : C((I^(Fin 1)) × I, {v : ℝ × ℝ // v ≠ 0}),
          (∀ c, G (c, 0) = g c) ∧ ∀ c, (G c).1.1 = H c := by
  refine ⟨⟨fun c => ⟨((c 0 : ℝ) * (1 - c 0), 2 * (c 0 : ℝ) - 1), fun h => ?_⟩, by fun_prop⟩,
    ⟨fun c => (1 - (c.2 : ℝ)) * ((c.1 0 : ℝ) * (1 - c.1 0)), by fun_prop⟩, fun c => by simp, ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 h
    have : (c 0 : ℝ) = 1 / 2 := by linarith
    rw [this] at h1
    norm_num at h1
  rintro ⟨G, hG0, hG⟩
  have hcont : Continuous fun c => (G c).1.2 := by fun_prop
  have hne : ∀ c, (G c).1.1 = 0 → (G c).1.2 ≠ 0 := fun c h1 h2 => (G c).2 (Prod.ext h1 h2)
  have h0 : (G (fun _ => 0, 0)).1.2 < 0 := by
    rw [hG0]
    norm_num
  have h1 : 0 < (G (fun _ => 1, 0)).1.2 := by
    rw [hG0]
    norm_num
  have hl : (G (fun _ => 0, 1)).1.2 < 0 :=
    neg_of_forall_ne_zero (f := fun t => (G (fun _ => 0, t)).1.2) (by fun_prop)
      (fun t => hne _ (by rw [hG]; simp)) h0
  have hm : (G (fun _ => 1, 1)).1.2 < 0 :=
    neg_of_forall_ne_zero (f := fun s => (G (fun _ => s, 1)).1.2) (by fun_prop)
      (fun t => hne _ (by rw [hG]; simp)) hl
  have hr : (G (fun _ => 1, 0)).1.2 < 0 :=
    neg_of_forall_ne_zero (f := fun t => (G (fun _ => 1, t)).1.2) (by fun_prop)
      (fun t => hne _ (by rw [hG]; simp)) hm
  exact lt_asymm h1 hr

/-! ### The leaning comb -/

/-- On the segment of the leaning comb through a point the number `max (y - x) 0` is constant, and
these numbers are countably many. -/
theorem countable_range_leaningComb :
    (range fun v : {v : ℝ × ℝ // v.1 ∈ I ∧ (v.2 = 0 ∨ ∃ n : ℕ, v.2 = v.1 + 1 / (n + 1))} =>
      max (v.1.2 - v.1.1) 0).Countable := by
  refine ((countable_range fun n : ℕ => (1 / (n + 1) : ℝ)).insert 0).mono ?_
  rintro _ ⟨v, rfl⟩
  obtain h | ⟨n, h⟩ := v.2.2
  · exact Or.inl (max_eq_right (by simpa [h] using v.2.1.1))
  · refine Or.inr ⟨n, (max_eq_left ?_).symm.trans (congrArg (max · 0) ?_)⟩
    · positivity
    · rw [h, add_sub_cancel_left]

/-- A map from a connected space to the leaning comb stays in one segment. -/
theorem max_sub_eq_of_preconnectedSpace {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (g : C(X, {v : ℝ × ℝ // v.1 ∈ I ∧ (v.2 = 0 ∨ ∃ n : ℕ, v.2 = v.1 + 1 / (n + 1))})) (x x' : X) :
    max ((g x).1.2 - (g x).1.1) 0 = max ((g x').1.2 - (g x').1.1) 0 :=
  countable_range_leaningComb.isTotallyDisconnected _ (by rintro _ ⟨x, rfl⟩; exact ⟨g x, rfl⟩)
    (isPreconnected_range (f := fun x => max ((g x).1.2 - (g x).1.1) 0) (by fun_prop))
    ⟨x, rfl⟩ ⟨x', rfl⟩

/-- The leaning comb lifts the homotopies of every connected space. -/
theorem exists_lift_leaningComb {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (g : C(X, {v : ℝ × ℝ // v.1 ∈ I ∧ (v.2 = 0 ∨ ∃ n : ℕ, v.2 = v.1 + 1 / (n + 1))}))
    (H : C(X × I, I)) (h : ∀ x, (H (x, 0) : ℝ) = (g x).1.1) :
    ∃ G : C(X × I, {v : ℝ × ℝ // v.1 ∈ I ∧ (v.2 = 0 ∨ ∃ n : ℕ, v.2 = v.1 + 1 / (n + 1))}),
      (∀ x, G (x, 0) = g x) ∧ ∀ c, (G c).1.1 = H c := by
  by_cases h0 : ∀ x, (g x).1.2 = 0
  · exact ⟨⟨fun c => ⟨(H c, 0), (H c).2, Or.inl rfl⟩, by fun_prop⟩,
      fun x => Subtype.ext (Prod.ext (h x) (h0 x).symm), fun _ => rfl⟩
  obtain ⟨x₀, hx₀⟩ := not_forall.1 h0
  obtain ⟨n, hn⟩ := (g x₀).2.2.resolve_left hx₀
  have hpos : (0 : ℝ) < 1 / (n + 1) := by positivity
  refine ⟨⟨fun c => ⟨(H c, H c + 1 / (n + 1)), (H c).2, Or.inr ⟨n, rfl⟩⟩, by fun_prop⟩,
    fun x => Subtype.ext (Prod.ext (h x) ?_), fun _ => rfl⟩
  have e := max_sub_eq_of_preconnectedSpace g x x₀
  rw [hn, add_sub_cancel_left, max_eq_left hpos.le] at e
  have e' : (g x).1.2 - (g x).1.1 = 1 / (n + 1) := by
    rcases max_cases ((g x).1.2 - (g x).1.1) 0 with h' | h' <;> linarith [h'.1]
  change (H (x, 0) : ℝ) + 1 / (n + 1) = (g x).1.2
  rw [h x, ← e', add_sub_cancel]

/-- The leaning comb does not lift the homotopies of a convergent sequence: the sequence of the
upper ends of the segments has no limit in it. -/
theorem exists_not_lift_leaningComb :
    ∃ (g : C({r : ℝ // r = 0 ∨ ∃ n : ℕ, r = 1 / (n + 1)},
        {v : ℝ × ℝ // v.1 ∈ I ∧ (v.2 = 0 ∨ ∃ n : ℕ, v.2 = v.1 + 1 / (n + 1))}))
      (H : C({r : ℝ // r = 0 ∨ ∃ n : ℕ, r = 1 / (n + 1)} × I, I)),
      (∀ x, (H (x, 0) : ℝ) = (g x).1.1) ∧
        ¬ ∃ G : C({r : ℝ // r = 0 ∨ ∃ n : ℕ, r = 1 / (n + 1)} × I,
            {v : ℝ × ℝ // v.1 ∈ I ∧ (v.2 = 0 ∨ ∃ n : ℕ, v.2 = v.1 + 1 / (n + 1))}),
          (∀ x, G (x, 0) = g x) ∧ ∀ c, (G c).1.1 = H c := by
  refine ⟨⟨fun r => ⟨(0, r), unitInterval.zero_mem, by simpa using r.2⟩, by fun_prop⟩,
    ContinuousMap.snd, fun _ => rfl, ?_⟩
  rintro ⟨G, hG0, hG⟩
  have hr : ∀ r : {r : ℝ // r = 0 ∨ ∃ n : ℕ, r = 1 / (n + 1)},
      max ((G (r, 1)).1.2 - 1) 0 = r := fun r => by
    have e := max_sub_eq_of_preconnectedSpace
      (G.comp ((ContinuousMap.const I r).prodMk (ContinuousMap.id I))) 1 0
    have h0 : (0 : ℝ) ≤ r := by
      obtain h | ⟨n, h⟩ := r.2
      · exact h.ge
      · rw [h]
        positivity
    simpa [hG, hG0, h0] using e
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n => by positivity
  have hlim : Filter.Tendsto (fun n : ℕ => (G (⟨1 / (n + 1), Or.inr ⟨n, rfl⟩⟩, 1)).1.2) Filter.atTop
      (𝓝 (G (⟨0, Or.inl rfl⟩, 1)).1.2) := by
    refine (Continuous.tendsto (f := fun r : {r : ℝ // r = 0 ∨ ∃ n : ℕ, r = 1 / (n + 1)} =>
      (G (r, 1)).1.2) (by fun_prop) _).comp ?_
    exact tendsto_subtype_rng.2 tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : ∀ n : ℕ, (G (⟨1 / (n + 1), Or.inr ⟨n, rfl⟩⟩, 1)).1.2 = 1 + 1 / (n + 1) := fun n => by
    have e := hr ⟨1 / (n + 1), Or.inr ⟨n, rfl⟩⟩
    rcases max_cases ((G (⟨1 / (n + 1), Or.inr ⟨n, rfl⟩⟩, 1)).1.2 - 1) 0 with h' | h' <;>
      linarith [h'.1, hpos n]
  have h0 : (G (⟨0, Or.inl rfl⟩, 1)).1.2 = 0 := by
    obtain h | ⟨n, h⟩ := (G (⟨0, Or.inl rfl⟩, 1)).2.2
    · exact h
    · have e := hr ⟨0, Or.inl rfl⟩
      rw [h, hG] at e
      simp only [ContinuousMap.snd_apply, Icc.coe_one, add_sub_cancel_left,
        max_eq_left (hpos n).le] at e
      exact absurd e (hpos n).ne'
  simp only [h1, h0] at hlim
  have hlim' : Filter.Tendsto (fun n : ℕ => (1 : ℝ) + 1 / (n + 1)) Filter.atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  exact absurd (tendsto_nhds_unique hlim hlim') (by norm_num)

end Supplements.HomotopyLifting
