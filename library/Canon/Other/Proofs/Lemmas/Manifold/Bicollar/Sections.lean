import Canon.Other.Proofs.Manifold.ThreeManifold.EmbeddedSurface
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.LocallyFinite

/-!
# Bicollars from sections of a translation

Let a set be covered by finitely many closed pieces, and let a subset have, near each of its
points, one direction along which each piece there may be translated and a continuous function on
each piece that grows at unit speed along it and vanishes exactly on the subset. Then translation
gives the subset a bicollar at each of its points.

## Main results

* `Canon.isLocallyBicollared_of_sections`
-/

open Set Metric Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Finite ι]
  {X S : Set E} {A : ι → Set E}

/-- A subset of a finite union of closed pieces is locally bicollared if near each of its points a
translation preserves the pieces and is transverse to it, as measured by continuous functions. -/
theorem isLocallyBicollared_of_sections (hA : ∀ i, IsClosed (A i)) (hX : X = ⋃ i, A i)
    (h : ∀ x ∈ S ∩ X, ∃ (d : E) (r : ℝ), 0 < r ∧ ∀ i, x ∈ A i → ∃ f : E → ℝ,
      ContinuousOn f (A i) ∧ ∀ z ∈ A i ∩ ball x r, ∀ t : ℝ, |t| < r →
        z + t • d ∈ A i ∧ f (z + t • d) = f z + t ∧ (z + t • d ∈ S ↔ f z + t = 0)) :
    IsLocallyBicollared (Subtype.val ⁻¹' S : Set X) := by
  classical
  rintro ⟨⟨x, hxX⟩, hxS : x ∈ S⟩
  obtain ⟨d, r, hr, hd⟩ := h x ⟨hxS, hxX⟩
  choose! f hf hfd using hd
  have hzero : ∀ i, x ∈ A i → f i x = 0 := fun i hi => by
    simpa [hxS] using (hfd i hi x ⟨hi, mem_ball_self hr⟩ 0 (by simpa using hr)).2.2
  -- a ball meeting only the pieces at the point, on which the functions are small
  obtain ⟨ρ, hρ, hρr, hρA⟩ : ∃ ρ > 0, ρ ≤ r ∧
      ∀ i, ∀ z ∈ A i ∩ ball x ρ, x ∈ A i ∧ |f i z| < r := by
    have key : ∀ i, ∀ᶠ z in 𝓝 x, z ∈ A i → x ∈ A i ∧ |f i z| < r := fun i => by
      by_cases hi : x ∈ A i
      · have hc := (continuous_abs.continuousAt.comp_continuousWithinAt (hf i hi x hi)).eventually
          (gt_mem_nhds (show |f i x| < r by simpa [hzero i hi] using hr))
        exact (eventually_nhdsWithin_iff.1 hc).mono fun z hz hzA => ⟨hi, hz hzA⟩
      · exact ((hA i).isOpen_compl.eventually_mem hi).mono fun z hz hzA => absurd hzA hz
    obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff.1 (Filter.eventually_all.2 key)
    exact ⟨min ρ r, lt_min hρ hr, min_le_right _ _, fun i z hz =>
      hb ((mem_ball.1 hz.2).trans_le (min_le_left _ _)) i hz.1⟩
  have hsec : ∀ i, ∀ z ∈ A i ∩ ball x ρ, ∀ t : ℝ, |t| < r →
      z + t • d ∈ A i ∧ f i (z + t • d) = f i z + t ∧ (z + t • d ∈ S ↔ f i z + t = 0) :=
    fun i z hz t ht => hfd i (hρA i z hz).1 z ⟨hz.1, ball_subset_ball hρr hz.2⟩ t ht
  -- the functions agree on common points, so glue on the ball
  have hagree : ∀ i j, ∀ z ∈ ball x ρ, z ∈ A i → z ∈ A j → f i z = f j z := fun i j z hz hi hj => by
    have ht : |-f i z| < r := by simpa using (hρA i z ⟨hi, hz⟩).2
    have h1 := (hsec i z ⟨hi, hz⟩ _ ht).2.2.2 (add_neg_cancel _)
    have h2 := (hsec j z ⟨hj, hz⟩ _ ht).2.2.1 h1
    linarith
  let W : Set X := {z | (z : E) ∈ ball x ρ}
  have hW : IsOpen W := isOpen_ball.preimage continuous_subtype_val
  have hcov : ∀ z : X, ∃ i, (z : E) ∈ A i := fun z => mem_iUnion.1 (hX.subset z.2)
  choose idx hidx using hcov
  let F : W → ℝ := fun z => f (idx z) z
  have hF : ∀ (z : W) i, (z : E) ∈ A i → F z = f i z := fun z i hi =>
    hagree _ _ _ z.2 (hidx z) hi
  have hFc : Continuous F := by
    refine (locallyFinite_of_finite fun i => {z : W | (z : E) ∈ A i}).continuous
      (eq_univ_of_forall fun z => mem_iUnion.2 ⟨idx z, hidx z⟩)
      (fun i => (hA i).preimage (continuous_subtype_val.comp continuous_subtype_val)) fun i => ?_
    intro z (hz : (z : E) ∈ A i)
    have hi := (hρA i z ⟨hz, z.2⟩).1
    have hv : ContinuousWithinAt (fun y : W => ((y : X) : E))
        {y : W | ((y : X) : E) ∈ A i} z :=
      (continuous_subtype_val.comp continuous_subtype_val).continuousWithinAt
    exact (ContinuousWithinAt.comp (x := z) (g := f i) (hf i hi ((z : X) : E) hz) hv
      fun y hy => hy).congr (fun y hy => hF y i hy) (hF z i hz)
  -- the radius of the piece of the surface and the width of the collar
  set η := min (r / 2) (ρ / (4 * (‖d‖ + 1))) with hη
  have hη0 : 0 < η := lt_min (half_pos hr) (by positivity)
  have hηr : η < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hηd : η * ‖d‖ ≤ ρ / 4 := by
    have h1 : η * (4 * (‖d‖ + 1)) ≤ ρ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith [norm_nonneg d]
  let U : Set (Subtype.val ⁻¹' S : Set X) := {u | ((u : X) : E) ∈ ball x (ρ / 2)}
  have hU : IsOpen U :=
    isOpen_ball.preimage (continuous_subtype_val.comp continuous_subtype_val)
  let O : Set W := {z | |F z| < η ∧ ((z : X) : E) - F z • d ∈ ball x (ρ / 2)}
  have hvalW : Continuous fun z : W => ((z : X) : E) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hO : IsOpen O := (isOpen_lt (continuous_abs.comp hFc) continuous_const).inter
    (isOpen_ball.preimage (hvalW.sub (hFc.smul continuous_const)))
  -- forwards
  have hin : ∀ (u : U) (t : ℝ), |t| < η → ∃ hX' : ((u.1 : X) : E) + t • d ∈ X,
      ∃ hW' : (⟨_, hX'⟩ : X) ∈ W, F ⟨⟨_, hX'⟩, hW'⟩ = t := fun u t ht => by
    have hu : ((u.1 : X) : E) ∈ ball x ρ := ball_subset_ball (half_le_self hρ.le) u.2
    obtain ⟨h1, h2, -⟩ := hsec _ _ ⟨hidx u.1.1, hu⟩ t (ht.trans hηr)
    have hball : ((u.1 : X) : E) + t • d ∈ ball x ρ := by
      rw [mem_ball]
      calc dist _ x ≤ dist (((u.1 : X) : E) + t • d) (u.1 : X) + dist ((u.1 : X) : E) x :=
            dist_triangle _ _ _
        _ < ρ := by
            rw [dist_self_add_left, norm_smul, Real.norm_eq_abs]
            have := mul_le_mul_of_nonneg_right ht.le (norm_nonneg d)
            linarith [mem_ball.1 u.2]
    refine ⟨hX.symm.subset (mem_iUnion.2 ⟨_, h1⟩), hball, ?_⟩
    rw [hF _ _ h1, h2]
    have h0 : f (idx u.1.1) ((u.1 : X) : E) = 0 := by
      simpa [show ((u.1 : X) : E) ∈ S from u.1.2] using
        (hsec _ _ ⟨hidx u.1.1, hu⟩ 0 (by simpa using hr)).2.2
    rw [h0, zero_add]
  -- backwards
  have hout : ∀ z ∈ O, ((z : X) : E) - F z • d ∈ X ∩ S := fun z hz => by
    obtain ⟨h1, -, h2⟩ := hsec _ _ ⟨hidx z.1, z.2⟩ (-F z) (by rw [abs_neg]; exact hz.1.trans hηr)
    simp only [neg_smul, ← sub_eq_add_neg] at h1 h2
    exact ⟨hX.symm.subset (mem_iUnion.2 ⟨_, h1⟩), h2.2 (sub_self _)⟩
  have hscale : ∀ τ : Ioo (-1 : ℝ) 1, |η * τ| < η := fun τ => by
    rw [abs_mul, abs_of_pos hη0]
    exact (mul_lt_iff_lt_one_right hη0).2 (abs_lt.2 τ.2)
  let e : U × Ioo (-1 : ℝ) 1 ≃ₜ O :=
    { toFun := fun p => ⟨⟨⟨((p.1.1 : X) : E) + (η * p.2) • d, (hin p.1 _ (hscale p.2)).choose⟩,
          (hin p.1 _ (hscale p.2)).choose_spec.choose⟩, by
        show |F _| < η ∧ _ - F _ • d ∈ ball x (ρ / 2)
        rw [(hin p.1 _ (hscale p.2)).choose_spec.choose_spec, add_sub_cancel_right]
        exact ⟨hscale p.2, p.1.2⟩⟩
      invFun := fun z => (⟨⟨⟨_, (hout z z.2).1⟩, (hout z z.2).2⟩, z.2.2⟩,
        ⟨F z / η, abs_lt.1 (by rw [abs_div, abs_of_pos hη0, div_lt_one hη0]; exact z.2.1)⟩)
      left_inv := fun p => by
        have hFp := (hin p.1 _ (hscale p.2)).choose_spec.choose_spec
        refine Prod.ext (Subtype.ext (Subtype.ext (Subtype.ext ?_))) (Subtype.ext ?_)
        · simp only [hFp, add_sub_cancel_right]
        · simp only [hFp, mul_div_cancel_left₀ _ hη0.ne']
      right_inv := fun z => Subtype.ext (Subtype.ext (Subtype.ext (by
        simp [mul_div_cancel₀ _ hη0.ne'])))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨U, hU, mem_ball_self (half_pos hρ), fun p => ((e p : W) : X), ?_, fun u => ?_⟩
  · exact (hW.isOpenEmbedding_subtypeVal.comp hO.isOpenEmbedding_subtypeVal).comp
      e.isOpenEmbedding
  · exact Subtype.ext (by simp [e])

end Canon
