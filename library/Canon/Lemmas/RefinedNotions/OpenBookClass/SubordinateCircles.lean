/-
The upper circles of two open books that differ by a twist are those of a two-handle.
-/
import Canon.HeegaardFloer.TwoHandleTriple
import Canon.Lemmas.FurtherProofs.ContactClass.TwistStep.SlowCircles

/-!
# The upper circles of a twist are in subordinate position

On the surface of a twist the slowly climbing upper circles meet the circles at one height in one
point in the band of the twist.  In each other band the two meet in two points, and sliding the
heights in the band carries the one to the other.

## Main results

* `RefinedNotions.OpenBookClass.hasSubordinatePosition`: the two families are in the position of a
  framed knot.
-/

open Set Function FurtherProofs.ContactClass
open FloerAnalysis (HasSubordinatePosition otherCircles)
open FloerAnalysis.Surgery (graphCircle)
open scoped Real

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {a : Fin d → Circle → S}
  {G : Fin d → ℝ × ℝ → S} {B : ℝ × ℝ → S} {Q : Set S} {i₀ : Fin d} {κ ε k : ℝ} {z : S}

/-- In a band that is not twisted the upper circles meet in two points. -/
theorem inter_eq_pair (h : IsTwistSurface a G B Q i₀ κ z) (hs : IsSlowTwist G B i₀ κ ε k)
    {i : Fin d} (hi : i ≠ i₀) : range (slowCircles G B i₀ κ ε k i) ∩ range (levelCircles G κ i) =
      {G i (Real.arccos k, κ), G i (-Real.arccos k, κ)} := by
  have hcos : Real.cos (Real.arccos k) = k :=
    Real.cos_arccos (by linarith [hs.shift_mem.1]) (by linarith [hs.shift_mem.2])
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨u, rfl⟩, v, hv⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective u
    obtain ⟨s, rfl⟩ := Circle.exp_surjective v
    obtain ⟨-, hc, ⟨m, rfl⟩, -⟩ := h.exists_of_mem_inter hs hv
    rw [← hv, h.level_exp, (h.isBand i).periodic_int]
    obtain ⟨l, hl | hl⟩ := Real.cos_eq_cos_iff.1 (hcos.trans hc.symm)
    · exact .inl (by
        rw [show t = Real.arccos k + l * (2 * π) by linarith, (h.isBand i).periodic_int])
    · exact .inr (by
        rw [mem_singleton_iff, show t = -Real.arccos k + l * (2 * π) by linarith,
          (h.isBand i).periodic_int])
  · have key : ∀ t, Real.cos t = k →
        G i (t, κ) ∈ range (slowCircles G B i₀ κ ε k i) ∩ range (levelCircles G κ i) :=
      fun t ht => ⟨⟨Circle.exp t, by
        rw [h.slow_exp_of_sin i (.inl hi), (slowHeight_eq_iff hs.slope_mem.1.ne').2 ht]⟩,
        Circle.exp t, h.level_exp i t⟩
    exact insert_subset (key _ hcos) (singleton_subset_iff.2 (key _ ((Real.cos_neg _).trans hcos)))

/-- **The upper circles of a twist are in subordinate position**: one pair is a meridian and a
framing, the others are small translates. -/
theorem hasSubordinatePosition (h : IsTwistSurface a G B Q i₀ κ z)
    (hs : IsSlowTwist G B i₀ κ ε k) :
    HasSubordinatePosition (slowCircles G B i₀ κ ε k) (levelCircles G κ) z 1 := by
  refine ⟨1, {i₀}, Finset.card_singleton i₀, fun i j hij => ?_, fun i hi => ?_,
    fun i hi => ⟨?_, ?_⟩⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective u
    obtain ⟨s, rfl⟩ := Circle.exp_surjective v
    exact hij (h.exists_of_mem_inter hs hv).1
  · obtain rfl := Finset.mem_singleton.1 hi
    rw [inter_comm, Equiv.Perm.one_apply, h.inter_eq_singleton hs, ncard_singleton]
  · rw [Equiv.Perm.one_apply, inter_eq_pair h hs fun e => hi (Finset.mem_singleton.2 e)]
    refine ncard_pair fun e => ?_
    obtain ⟨-, m, hm⟩ := (h.isBand i).injective _ _ h.abs_level_lt h.abs_level_lt e
    have h0 : 0 < Real.arccos k := Real.arccos_pos.2 (by linarith [hs.shift_mem.2])
    have h1 : Real.arccos k < π := by
      refine lt_of_le_of_ne (Real.arccos_le_pi k) fun e => ?_
      linarith [Real.arccos_eq_pi.1 e, hs.shift_mem.1]
    simp only at hm
    have hm0 : (0 : ℝ) < m := by nlinarith [Real.pi_pos]
    have hm1 : (m : ℝ) < 1 := by nlinarith [Real.pi_pos]
    exact absurd (Int.cast_pos.1 hm0) (not_lt.2 (Int.lt_add_one_iff.1 (by exact_mod_cast hm1)))
  · have hi' : i ≠ i₀ := fun e => hi (Finset.mem_singleton.2 e)
    let y : unitInterval → ℝ → ℝ := fun r t => (1 - r) * slowHeight κ ε k t + r * κ
    let F : unitInterval × Circle → S := fun p => graphCircle (G i) (y p.1) p.2
    have hF : ∀ r t, F (r, Circle.exp t) = G i (t, y r t) := fun r t =>
      Manifold.circleDescent_exp ((h.isBand i).periodic_graph fun s => by
        simp only [y, periodic_slowHeight s]) t
    have hy : ∀ r t, |y r t| < 1 := fun r t => by
      have h1 := h.slowHeight_mem hs t
      have h2 := h.height_mem
      have h3 := r.2
      exact abs_lt.2 ⟨by nlinarith [h1.1, h2.1, h3.1, h3.2], by nlinarith [h1.2, h2.2, h3.1, h3.2]⟩
    refine ⟨F, ?_, fun u => ?_, fun u v e => ?_, ?_, fun p hp => ?_⟩
    · refine (IsOpenQuotientMap.id.prodMap ⟨Circle.exp_surjective, Circle.exp.continuous,
        isLocalHomeomorph_circleExp.isOpenMap⟩).continuous_comp_iff.1 ?_
      refine ((h.isBand i).contMDiff.continuous.comp (continuous_snd.prodMk (?_ :
        Continuous fun p : unitInterval × ℝ => y p.1 p.2))).congr fun p => (hF p.1 p.2).symm
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (contDiff_slowHeight.continuous.comp continuous_snd)).add
          ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
    · obtain ⟨t, rfl⟩ := Circle.exp_surjective u
      rw [hF, h.slow_exp_of_sin i (.inl hi')]
      simp [y]
    · obtain ⟨t, rfl⟩ := Circle.exp_surjective u
      obtain ⟨s, rfl⟩ := Circle.exp_surjective v
      simp only [hF] at e
      obtain ⟨-, m, hm⟩ := (h.isBand i).injective _ _ (hy 1 t) (hy 1 s) e
      exact Circle.exp_eq_exp.2 ⟨m, by linarith⟩
    · refine congrArg range (funext fun u => ?_)
      obtain ⟨t, rfl⟩ := Circle.exp_surjective u
      rw [hF, Equiv.Perm.one_apply, h.level_exp]
      simp [y]
    · obtain ⟨r, u⟩ := p
      obtain ⟨t, rfl⟩ := Circle.exp_surjective u
      rw [hF] at hp
      simp only [otherCircles, empty_union, mem_insert_iff, mem_union, mem_iUnion] at hp
      obtain hp | ⟨j, hj, v, hv⟩ | ⟨j, hj, v, hv⟩ := hp
      · exact h.basepoint_ne i _ (hy r t) hp
      · obtain ⟨s, rfl⟩ := Circle.exp_surjective v
        rcases eq_or_ne j i₀ with rfl | hj₀
        · rw [h.slow_exp, update_self] at hv
          exact h.twisted_ne i hi' _ _ (h.abs_slowHeight_lt hs s) (hy r t) hv
        · rw [h.slow_exp_of_sin j (.inl hj₀)] at hv
          exact hj (h.eq_of_apply_eq j i _ _ (h.abs_slowHeight_lt hs s) (hy r t) hv)
      · obtain ⟨s, rfl⟩ := Circle.exp_surjective v
        rw [h.level_exp] at hv
        exact hj (h.eq_of_apply_eq j i _ _ h.abs_level_lt (hy r t) hv)

end RefinedNotions.OpenBookClass
