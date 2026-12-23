/-
The framing numbers of a slide of rings in the unit sphere.
-/
import Canon.Lemmas.Published5.Cerf.RingSlide
import Canon.Models.Published5.Cerf.BallMoves

/-!
# Framing numbers of slides of rings

A new component beside an old one of an attaching link in the unit sphere has the same framing, and
after the slide over the old one it has the framing zero.

## Main results

* `Published5.Cerf.Rings.framing_withParallel_zero`: the new component has the framing of the old
  one.
* `Published5.Cerf.Rings.framing_withSlidParallel_zero`: after the slide its framing is zero.
* `Published5.Cerf.Rings.framing_withParallel_unknot`: the framings of two parallel unknots.
-/

open Manifold Metric Set Real
open scoped Manifold ContDiff

noncomputable section

namespace Published5.Cerf.Rings

open Ball

variable {L : AttachingLink (EuclideanSpace ℝ (Fin 4))} (hL : ∀ x, L.cut x = 0 → ‖x‖ = 1)
  (k : Fin L.numTubes)

/-- The old components keep their framings when a component is added. -/
theorem framing_withParallel_succ (i : Fin L.numTubes) :
    (framedLink (L := withParallel L k) hL).framing i.succ = (framedLink hL).framing i := by
  refine sphereLinkingNumber_eq_framing hL (v := ((1 : ℝ) / 16 : ℝ) * (2 / 3)) (by norm_num)
    (by norm_num) (fun t => Subtype.ext ?_) fun t => Subtype.ext ?_
  · show L.tube i (t, ((1 : ℝ) / 16 : ℝ) * shrink ((0 : ℕ) : ℂ)) = L.tube i (t, 0)
    rw [Nat.cast_zero, shrink_zero, mul_zero]
  · show L.tube i (t, ((1 : ℝ) / 16 : ℝ) * shrink ((1 : ℕ) : ℂ)) = L.tube i (t, _)
    rw [Nat.cast_one, shrink_one]

/-- The new component, which runs beside the component `k`, has the framing of that component. -/
theorem framing_withParallel_zero :
    (framedLink (L := withParallel L k) hL).framing (0 : Fin (L.numTubes + 1)) =
      (framedLink hL).framing k := by
  have hl := log_two_bounds
  have key (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
      ∃ w, shrink w = Complex.equivRealProdCLM.symm (x, -(log 2 / 2)) :=
    exists_shrink_eq (by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.equivRealProdCLM_symm_apply_re, Complex.equivRealProdCLM_symm_apply_im]
      nlinarith [hx.1, hx.2])
  obtain ⟨w₀, h₀⟩ := key (2 / 48) (by norm_num)
  obtain ⟨w₁, h₁⟩ := key ((2 + 2 / 3) / 48) (by norm_num)
  have hw : w₀ ≠ w₁ := by
    rintro rfl
    have := congrArg Complex.re (h₀.symm.trans h₁)
    norm_num at this
  have hP : (tube (L := withParallel L k) hL).corePair (0 : Fin (L.numTubes + 1)) =
      ((tube hL).curvePair k k w₀ w₁ (Or.inr hw)).reorient fun _ => true :=
    Knot.Link.ext fun a t => Subtype.ext (by
      fin_cases a
      · show L.tube k (discPoint (inner (t, shrink ((0 : ℕ) : ℂ)))) = L.tube k (-t, shrink w₀)
        rw [Nat.cast_zero, shrink_zero, h₀]
        simp [discPoint, inner, neg_div]
      · show L.tube k (discPoint (inner (t, shrink ((1 : ℕ) : ℂ)))) = L.tube k (-t, shrink w₁)
        rw [Nat.cast_one, shrink_one, h₁]
        simp [discPoint, inner, neg_div])
  exact (congrArg (fun P : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 =>
    P.sphereLinkingNumber 0 1) hP).trans ((Knot.Link.sphereLinkingNumber_reorient_of_eq _
      (ε := fun _ => true) (i := 0) (j := 1) rfl).trans
        ((tube hL).sphereLinkingNumber_curvePair_self k hw))

/-- After the slide over the component `k` the new component has the framing zero. -/
theorem framing_withSlidParallel_zero :
    (framedLink (L := withSlidParallel L k) hL).framing (0 : Fin (L.numTubes + 1)) = 0 := by
  have hl := log_two_bounds
  refine SkeinStructure.NullType.sphereLinkingNumber_eq_zero_of_contraction _
    (G := fun p => solid hL k (discPoint
      (log 2 * (1 / 2 + (1 - (p.1 : ℝ)) * (Kirby.stadiumX p.2 - 1 / 2)),
        π * (3 / 2 + (1 - (p.1 : ℝ)) * (Kirby.stadiumY p.2 - 3 / 2)), 2 + 2 / 3)))
    ?_ (fun u t => ?_) ?_ (fun t => ?_) fun t => ?_
  · refine (contMDiff_solid hL k).continuous.comp ?_
    have h1 : Continuous discPoint := by
      unfold discPoint
      fun_prop
    refine h1.comp ?_
    have h2 := Kirby.contDiff_stadiumX.continuous
    have h3 := Kirby.contDiff_stadiumY.continuous
    fun_prop
  · show solid hL k _ = solid hL k _
    rw [Kirby.stadiumX_add_two_pi, Kirby.stadiumY_add_two_pi]
  · rintro ⟨u, t⟩ ⟨s, hs⟩
    have h1 : L.tube k (discPoint (slid (s, shrink ((0 : ℕ) : ℂ)))) = L.tube k (discPoint _) :=
      congrArg Subtype.val hs
    rw [Nat.cast_zero, shrink_zero] at h1
    have h2 := (L.isTubeFamily.injective _ _ _ _ _ _
      (norm_discPoint_le (slid_mem_ringBox s (w := 0) (by simp))) (norm_discPoint_le ?_) h1).2.1
    · have := congrArg Complex.re h2
      simp [discPoint, slid] at this
    · have h3 := Kirby.stadiumX_nonneg t
      have h4 := Kirby.stadiumX_le_one t
      have h5 : |(1 - (u : ℝ)) * (Kirby.stadiumX t - 1 / 2)| ≤ 1 * (1 / 2) := by
        rw [abs_mul]
        exact mul_le_mul (abs_le.2 ⟨by linarith [u.2.2], by linarith [u.2.1]⟩)
          (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) zero_le_one
      rw [abs_le] at h5
      exact ⟨abs_le.2 ⟨by nlinarith, by nlinarith⟩, by norm_num [abs_le]⟩
  · refine Subtype.ext ?_
    show L.tube k (discPoint _) = L.tube k (discPoint (slid (t, shrink ((1 : ℕ) : ℂ))))
    rw [Nat.cast_one, shrink_one]
    simp [discPoint, slid]
  · simp

/-- Before the slide two parallel unknots with the framing `n` have the framings `n` and `n`. -/
theorem framing_withParallel_unknot (n : ℤ) (i : Fin 2) :
    (framedLink (L := withParallel (ofTube (Knot.SphereTube.tube n)) (0 : Fin 1))
      fun _ => norm_eq_one_of_ofTube (Knot.SphereTube.tube n)).framing i = n := by
  have hL : ∀ x, (ofTube (Knot.SphereTube.tube n)).cut x = 0 → ‖x‖ = 1 := fun _ =>
    norm_eq_one_of_ofTube _
  have h : (framedLink hL).framing (0 : Fin 1) = n := by
    rw [framedLink_ofTube]
    exact Knot.SphereTube.sphereLinkingNumber_corePair_tube n
  fin_cases i
  · exact (framing_withParallel_zero hL (0 : Fin 1)).trans h
  · exact (framing_withParallel_succ hL (0 : Fin 1) (0 : Fin 1)).trans h

end Published5.Cerf.Rings
