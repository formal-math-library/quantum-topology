import Canon.Other.Proofs.Lemmas.Braid.Braiding.Braided
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopyExtension

/-!
# What braiding leaves alone

A point of the plane that keeps a distance from the shadows of the windows of a cutting keeps,
during the tuned push, away from everything that moves at moderate heights. So a short vertical
segment over it is not met by the moving link.

## Main results

* `Canon.Braiding.Cutting.Tuned.moved_eq_of_near`: near the segment the push moves nothing.
* `Canon.Braiding.Cutting.Tuned.exists_ambientIsotopy_fixing`: the push is realised by an ambient
  isotopy fixing such a segment with its neighbourhood.
-/

noncomputable section

open Set Function

namespace Canon.Braiding.Cutting

variable {L : Link} {ι : Type} [Fintype ι] {C : Cutting L ι} {e ℓ K ρ c R s r : ℝ} {P : ℝ × ℝ}
  (h : C.Tuned ρ c R e ℓ K)
  (hwin : ∀ k, ∀ t ∈ Icc (C.lo k - C.w) (C.hi k + C.w), r ≤ ‖L.shadow (C.comp k) t - P‖)
include h hwin

/-- Within `r - c` of a point that keeps the distance `r` from the windows, and at heights up to
`2R`, the push moves nothing. -/
theorem Tuned.profile_eq_zero_of_near (hs : s ∈ Icc (0 : ℝ) 1) {i : Fin L.numComponents} {a : ℝ}
    (hP : ‖C.movedShadow e ℓ s i a - P‖ < r - c) (hz : |C.movedHeight e ℓ K s i a| ≤ 2 * R) :
    ∀ k, C.comp k = i → C.profile e ℓ k a = 0 := by
  have hA := h.toAdmissible
  have hM := h.margins
  have hc := hM.c_pos
  intro k hk
  by_contra hne
  obtain ⟨m, hm⟩ := hA.exists_of_profile_ne_zero hne
  have hfar : r ≤ ‖L.shadow i a - P‖ := by
    subst hk
    have := hwin k (a - m) ⟨by linarith [hm.1, C.w_pos], by linarith [hm.2, C.w_pos]⟩
    rwa [shadow_sub_int] at this
  suffices hpush : ‖s • C.shadowPush e ℓ i a‖ ≤ c by
    have h3 : ‖L.shadow i a - P‖ ≤ ‖C.movedShadow e ℓ s i a - P‖ + ‖s • C.shadowPush e ℓ i a‖ := by
      refine le_trans (le_of_eq (congrArg norm ?_)) (norm_sub_le _ _)
      simp only [movedShadow]
      abel
    linarith
  rcases h.light_or_heavy i a with hlight | ⟨l, hl, -, hone⟩
  · linarith [(h.light_bounds hs hlight).1]
  · obtain ⟨q₁, q₂⟩ := shadowPush_eq (K := K) hl hone
    set σ := s * C.profile e ℓ l a
    have hσ : 0 ≤ σ := mul_nonneg hs.1 (hA.profile_mem l a).1
    rw [movedHeight, q₂, ← mul_assoc] at hz
    have hg := hM.abs_curve_le i a
    have hσK : σ * K ≤ 3 * R := h.le_of_height hσ (k := l) (by
      rw [← abs_of_nonneg hσ, ← abs_mul]
      calc |σ * C.height K l| = |(L.curve i a 2 + σ * C.height K l) - L.curve i a 2| := by ring_nf
        _ ≤ |L.curve i a 2 + σ * C.height K l| + |L.curve i a 2| := abs_sub _ _
        _ ≤ 3 * R := by linarith)
    have hp := h.norm_smul_push_le hσ l i a
    obtain ⟨-, hK, -, -, -⟩ := h.K_bounds
    have hcR := h.c_le i
    have hR := hM.one_le
    have : 3 * R * σ < c := by
      refine lt_of_mul_lt_mul_right (a := K) ?_ (by linarith [h.one_lt])
      nlinarith
    rw [q₁, smul_smul]
    linarith

/-- Within `r - c` of the point and at heights up to `2R` the moved curves are the link itself, at
all times. -/
theorem Tuned.moved_eq_of_near (hs : s ∈ Icc (0 : ℝ) 1) {i : Fin L.numComponents} {a : ℝ}
    (hP : ‖C.movedShadow e ℓ s i a - P‖ < r - c) (hz : |C.movedHeight e ℓ K s i a| ≤ 2 * R)
    (u : ℝ) : C.moved e ℓ K u i a = L.curve i a := by
  have h0 := h.profile_eq_zero_of_near hwin hs hP hz
  have hp : C.shadowPush e ℓ i a = 0 :=
    Finset.sum_eq_zero fun k hk => by simp [h0 k (Finset.mem_filter.1 hk).2]
  have hl : C.lift e ℓ K i a = 0 :=
    Finset.sum_eq_zero fun k hk => by simp [h0 k (Finset.mem_filter.1 hk).2]
  ext m
  fin_cases m <;> simp [moved, movedShadow, movedHeight, hp, hl, Link.shadow]

/-- The push is realised by an ambient isotopy that ends at the identity on the closed cylinder of
radius `r / 2` over the point, between the heights `-R` and `R`. -/
theorem Tuned.exists_ambientIsotopy_fixing (hrc : c < r / 2) :
    ∃ ψ : AmbientIsotopy, (∀ i t, ψ.toFun 1 (L.curve i t) = C.moved e ℓ K 1 i t) ∧
      ∀ q : EuclideanSpace ℝ (Fin 3), ‖(q 0, q 1) - P‖ ≤ r / 2 → |q 2| ≤ R →
        ψ.toFun 1 q = q := by
  have hR := h.margins.one_le
  set F : Set (EuclideanSpace ℝ (Fin 3)) := {q | ‖(q 0, q 1) - P‖ ≤ r / 2 ∧ |q 2| ≤ R}
  set U : Set (EuclideanSpace ℝ (Fin 3)) := {q | ‖(q 0, q 1) - P‖ < r - c ∧ |q 2| < 2 * R}
  have hsh : Continuous fun q : EuclideanSpace ℝ (Fin 3) => ‖(q 0, q 1) - P‖ := by fun_prop
  have hht : Continuous fun q : EuclideanSpace ℝ (Fin 3) => |q 2| := by fun_prop
  obtain ⟨ψ, hψ, hψF⟩ := Link.exists_ambientIsotopy_of_family_fixing
    (H := fun i u => C.moved e ℓ K u i) (F := F) (U := U)
    (fun i => h.toAdmissible.contDiff_moved i) (a := 0) (b := 1)
    (fun u hu => by
      rw [uIcc_of_le zero_le_one] at hu
      exact ⟨h.link hu, Equiv.refl _, fun i => rfl⟩)
    ((isClosed_le hsh continuous_const).inter (isClosed_le hht continuous_const))
    ((isOpen_lt hsh continuous_const).inter (isOpen_lt hht continuous_const))
    (fun q hq => ⟨by linarith [hq.1], by linarith [hq.2]⟩) fun i u hu t ht v => by
      rw [uIcc_of_le zero_le_one] at hu
      obtain ⟨hP, hz⟩ := ht
      simp only [moved] at hP hz
      simp at hP hz
      rw [h.moved_eq_of_near hwin hu hP hz.le, h.moved_eq_of_near hwin hu hP hz.le]
  exact ⟨ψ, fun i t => by simpa [moved_zero] using hψ i t, fun q hq hq' => hψF q ⟨hq, hq'⟩⟩

end Canon.Braiding.Cutting

end
