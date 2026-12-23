/-
The curves in which two transverse surfaces meet.
-/
import Canon.Lemmas.Published5.HalfSpaceChart

/-!
# The curves in which two transverse surfaces meet

Near each of its points, the intersection of two transverse surfaces is the first axis of a half-space
chart.  So points in one component of the intersection are joined by a path in it.

## Main results

* `Published5.joinedIn_of_isPreconnected`: the path.
-/

open Metric Set Topology

namespace Published5

variable {X : Type*} [TopologicalSpace X] {L A : Set X}

/-- If a set is near each of its points the first axis of a half-space chart, then two points of a
preconnected part of it are joined by a path in it. -/
theorem joinedIn_of_isPreconnected (hL : ∀ x ∈ L, ∃ Φ : OpenPartialHomeomorph X (EuclideanHalfSpace 3),
      x ∈ Φ.source ∧ ∀ y ∈ Φ.source, y ∈ L ↔ (Φ y).1 1 = 0 ∧ (Φ y).1 2 = 0)
    (hA : IsPreconnected A) (hAL : A ⊆ L) {x y : X} (hx : x ∈ A) (hy : y ∈ A) : JoinedIn L x y := by
  refine hA.induction₂ (JoinedIn L) (fun x hx => ?_) (fun _ _ _ _ _ _ => JoinedIn.trans)
    (fun _ _ _ _ => JoinedIn.symm) hx hy
  obtain ⟨Φ, hxΦ, hΦ⟩ := hL x (hAL hx)
  obtain ⟨t, ht, hsub⟩ := (mem_nhds_induced Subtype.val _ _).1 (Φ.open_target.mem_nhds (Φ.map_source hxΦ))
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1 ht
  have hline : ∀ {y}, y ∈ Φ.source → y ∈ L → (Φ y).1 = vector ((Φ y).1 0, 0, 0) := fun {y} hy hyL => by
    refine PiLp.ext fun i => ?_
    fin_cases i
    · rfl
    · exact ((hΦ y hy).1 hyL).1
    · exact ((hΦ y hy).1 hyL).2
  have hnear : ∀ᶠ y in 𝓝 x, y ∈ Φ.source ∧ (Φ y).1 ∈ ball (Φ x).1 r :=
    Filter.Eventually.and (Φ.open_source.mem_nhds hxΦ) ((continuous_subtype_val.continuousAt.comp
      (Φ.continuousAt hxΦ)).eventually (ball_mem_nhds _ hr))
  filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with y hy hyA
  let v (s : unitInterval) : EuclideanHalfSpace 3 :=
    ⟨vector ((1 - s) * (Φ x).1 0 + s * (Φ y).1 0, 0, 0), add_nonneg
      (mul_nonneg (sub_nonneg.2 s.2.2) (Φ x).2) (mul_nonneg s.2.1 (Φ y).2)⟩
  have hv : Continuous v := Continuous.subtype_mk (vector.continuous.comp (by fun_prop)) _
  have hmem : ∀ s, v s ∈ Φ.target := fun s => hsub <| hrt <| by
    have h1 := (convex_ball (Φ x).1 r) (mem_ball_self hr) hy.2 (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel _ _)
    have h2 : (1 - (s : ℝ)) • (Φ x).1 + (s : ℝ) • (Φ y).1 = (v s).1 := by
      rw [hline hxΦ (hAL hx), hline hy.1 (hAL hyA)]
      refine PiLp.ext fun i => ?_
      have h3 : (1 - (s : ℝ)) * 0 + (s : ℝ) * 0 = 0 := by rw [mul_zero, mul_zero, add_zero]
      fin_cases i
      exacts [rfl, h3, h3]
    rwa [h2] at h1
  refine ⟨{ toFun := fun s => Φ.symm (v s)
            continuous_toFun := Φ.continuousOn_symm.comp_continuous hv hmem
            source' := ?_
            target' := ?_ }, fun s => (hΦ _ (Φ.map_target (hmem s))).2 ?_⟩
  · have h1 : v 0 = Φ x := Subtype.ext (by
      rw [hline hxΦ (hAL hx)]
      show vector ((1 - 0) * (Φ x).1 0 + 0 * (Φ y).1 0, 0, 0) = _
      rw [sub_zero, one_mul, zero_mul, add_zero])
    rw [h1, Φ.left_inv hxΦ]
  · have h1 : v 1 = Φ y := Subtype.ext (by
      rw [hline hy.1 (hAL hyA)]
      show vector ((1 - 1) * (Φ x).1 0 + 1 * (Φ y).1 0, 0, 0) = _
      rw [sub_self, one_mul, zero_mul, zero_add])
    rw [h1, Φ.left_inv hy.1]
  · show (Φ (Φ.symm (v s))).1 1 = 0 ∧ (Φ (Φ.symm (v s))).1 2 = 0
    rw [Φ.right_inv (hmem s)]
    exact ⟨rfl, rfl⟩

end Published5
