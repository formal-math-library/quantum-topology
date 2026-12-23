import Canon.Other.Proofs.Lemmas.Manifold.Surface.Orientation

/-!
# Maps of the plane with displacements that are nowhere opposite

Two maps of the plane that are continuous near a point and whose displacements from there never
point in opposite directions have the same local class, so if one preserves orientation there, so
does the other. In particular a map that preserves orientation, sends reals to reals in increasing
order and each open half-plane into an open half-plane keeps the half-planes.

## Main results

* `Canon.IsPlaneOrientationPreservingAt.of_zero_notMem_segment`: the comparison.
* `Canon.IsPlaneOrientationPreservingAt.exists_im_pos`: the sides of the real axis.
-/

open Set Metric Filter Topology

noncomputable section

namespace Canon

/-- Of two maps with displacements never opposite, one preserves orientation if the other does. -/
theorem IsPlaneOrientationPreservingAt.of_zero_notMem_segment {f g : ℂ → ℂ} {p : ℂ}
    (hg : IsPlaneOrientationPreservingAt g p) (hf : ∀ᶠ z in 𝓝 p, ContinuousAt f z)
    (hgc : ∀ᶠ z in 𝓝 p, ContinuousAt g z)
    (hne : ∀ᶠ z in 𝓝[≠] p, (0 : ℂ) ∉ segment ℝ (g z - g p) (f z - f p)) :
    IsPlaneOrientationPreservingAt f p := by
  set c := Complex.orthonormalBasisOneI.repr with hc
  obtain ⟨R, hR, hsub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.1 ((hf.and hgc).and (eventually_nhdsWithin_iff.1 hne))
  filter_upwards [(show HasLocalClass _ _ _ from hg), Ioc_mem_nhdsGT hR] with r ⟨G, hG, hG'⟩ hr
  let z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℂ :=
    fun u => c.symm (c p + r • (u : EuclideanSpace ℝ (Fin 2)))
  have hz : ∀ u, z u ∈ closedBall p R ∧ z u ≠ p := fun u => by
    refine ⟨?_, fun h => ?_⟩
    · rw [mem_closedBall, ← c.isometry.dist_eq, c.apply_symm_apply, ← mem_closedBall]
      exact add_smul_mem_closedBall u hr.1.le hr.2
    · exact add_smul_ne u hr.1 (c p) (by simpa [z] using congrArg c h)
  have hzc : Continuous z :=
    c.symm.continuous.comp (continuous_const.add (continuous_subtype_val.const_smul r))
  have hseg : ∀ (t : unitInterval) u,
      (1 - (t : ℝ)) • (f (z u) - f p) + (t : ℝ) • (g (z u) - g p) ≠ 0 := fun t u h =>
    (hsub (hz u).1).2 (hz u).2 (segment_symm ℝ (g (z u) - g p) (f (z u) - f p) ▸
      ⟨1 - t, t, sub_nonneg.2 t.2.2, t.2.1, sub_add_cancel 1 _, h⟩)
  have hne' : ∀ (t : unitInterval) u,
      c ((1 - (t : ℝ)) • (f (z u) - f p) + (t : ℝ) • (g (z u) - g p)) ≠ 0 := fun t u h =>
    hseg t u (c.map_eq_zero_iff.1 h)
  have hcf : Continuous fun u => f (z u) - f p :=
    ((continuousOn_of_forall_continuousAt fun w hw => (hsub hw).1.1).comp_continuous hzc
      fun u => (hz u).1).sub continuous_const
  have hcg : Continuous fun u => g (z u) - g p :=
    ((continuousOn_of_forall_continuousAt fun w hw => (hsub hw).1.2).comp_continuous hzc
      fun u => (hz u).1).sub continuous_const
  let F : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}) :=
    ⟨fun u => ⟨c (f (z u) - f p), by simpa using hne' 0 u⟩,
      Continuous.subtype_mk (c.continuous.comp hcf) fun u => by simpa using hne' 0 u⟩
  refine ⟨F, fun u => by simp [F, z, hc], (homotopic_of_family
    (fun t u => c ((1 - t) • (f (z u) - f p) + t • (g (z u) - g p))) ?_ hne'
    (fun u => by simp [F]) fun u => by simp [hG u, z, hc]).trans hG'⟩
  exact c.continuous.comp (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
    (hcf.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul (hcg.comp continuous_snd)))

/-- A map that preserves orientation at a real point and carries reals near it to reals in
increasing order carries some point above the axis, as close as wanted, above the axis. -/
theorem IsPlaneOrientationPreservingAt.exists_im_pos {f : ℂ → ℂ} {t : ℝ} {g : ℝ → ℝ}
    (hf : IsPlaneOrientationPreservingAt f t) (hc : ∀ᶠ z : ℂ in 𝓝 (t : ℂ), ContinuousAt f z)
    (hreal : ∀ᶠ u : ℝ in 𝓝 t, f u = g u ∧ (u < t → g u < g t) ∧ (t < u → g t < g u))
    (hoff : ∀ᶠ z : ℂ in 𝓝 (t : ℂ), z.im ≠ 0 → (f z).im ≠ 0) {W : Set ℂ}
    (hW : W ∈ 𝓝 (t : ℂ)) : ∃ z ∈ W, 0 < z.im ∧ 0 < (f z).im ∨ z.im < 0 ∧ (f z).im < 0 := by
  by_contra! hcon
  refine not_isPlaneOrientationPreservingAt_conj (t : ℂ)
    (hf.of_zero_notMem_segment (.of_forall fun _ => Complex.continuous_conj.continuousAt) hc ?_)
  have ht : (f t).im = 0 := by simp [hreal.self_of_nhds.1]
  have hre : ∀ᶠ z : ℂ in 𝓝 (t : ℂ), f (z.re : ℂ) = g z.re ∧
      (z.re < t → g z.re < g t) ∧ (t < z.re → g t < g z.re) :=
    (Complex.continuous_re.tendsto' (t : ℂ) t (Complex.ofReal_re t)).eventually hreal
  refine eventually_nhdsWithin_iff.2 ?_
  filter_upwards [hW, hoff, hre] with z hzW hz0 ⟨hz1, hz2, hz3⟩ hzt ⟨a, b, ha, hb, hab, h0⟩
  have him : a * (f z).im + b * -z.im = 0 := by
    simpa [ht] using congrArg Complex.im h0
  have hcases : z.im = 0 ∨ 0 < z.im ∧ (f z).im < 0 ∨ z.im < 0 ∧ 0 < (f z).im := by
    rcases lt_trichotomy z.im 0 with h | h | h
    · exact .inr (.inr ⟨h, (hz0 h.ne).symm.lt_of_le ((hcon z hzW).2 h)⟩)
    · exact .inl h
    · exact .inr (.inl ⟨h, (hz0 h.ne').lt_of_le ((hcon z hzW).1 h)⟩)
  rcases hcases with h | ⟨h, h'⟩ | ⟨h, h'⟩
  · have hz : (z.re : ℂ) = z := Complex.ext rfl (by simp [h])
    have hre' : a * (g z.re - g t) + b * (z.re - t) = 0 := by
      have h0' := congrArg Complex.re h0
      rw [← hz, hz1, hreal.self_of_nhds.1] at h0'
      simpa using h0'
    rcases lt_trichotomy z.re t with hl | he | hl
    · exact (ne_of_lt (convex_Iio (0 : ℝ) (sub_neg.2 (hz2 hl)) (sub_neg.2 hl) ha hb hab)) hre'
    · exact hzt (hz ▸ congrArg Complex.ofReal he)
    · exact (ne_of_gt (convex_Ioi (0 : ℝ) (sub_pos.2 (hz3 hl)) (sub_pos.2 hl) ha hb hab)) hre'
  · exact (ne_of_lt (convex_Iio (0 : ℝ) h' (neg_neg_of_pos h) ha hb hab)) him
  · exact (ne_of_gt (convex_Ioi (0 : ℝ) h' (neg_pos.2 h) ha hb hab)) him

end Canon
