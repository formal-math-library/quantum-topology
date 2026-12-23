import Canon.Lemmas.Skein.DiagramClass.HeightChange
import Canon.Lemmas.Skein.Wall.HeightShear

/-!
# Shifting the heights of a tangle in a window

A smooth function on the thickened surface which is increasing on every vertical line moves a
tangle of bands along the vertical lines.  The new tangle is isotopic to the old one if the ends
over one component of the boundary keep their order.  Functions on the surface give such changes of
heights which shift the heights in a window and keep those away from it.

## Main results

* `Published3.Links.Tangles.exists_isotopicB_heightImage`: the moved tangle.
* `Published3.Links.Tangles.exists_heightShift`: the shift in a window of heights.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3.Links.Tangles

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- **A tangle under a change of heights** which keeps the order of the ends over every component
of the boundary. -/
theorem exists_isotopicB_heightImage [FiniteDimensional ℝ E] [IsManifold I ∞ S] {L : Type*}
    {f : S × ℝ → ℝ} (hf : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f)
    (hpos : ∀ x z, 0 < deriv (fun t => f (x, t)) z)
    (T : Skein.StatedTangle I (I.boundary S) L)
    (hord : ∀ p ∈ T.1.1, ∀ q ∈ T.1.1, p.1 ∈ I.boundary S → q.1 ∈ I.boundary S →
      connectedComponentIn (I.boundary S) p.1 = connectedComponentIn (I.boundary S) q.1 →
      p.2 < q.2 → f p < f q) :
    ∃ T' : Skein.StatedTangle I (I.boundary S) L, T.IsotopicB T' ∧
      T'.1.1 = (fun p => (p.1, f p)) '' T.1.1 ∧
      ∀ l, T'.1.2 l = (fun p => (p.1, f p)) '' T.1.2 l := by
  obtain ⟨n, m, c, a, σ, hpar, hB, he⟩ := T.2
  have key : ∀ {u A B A' B' : ℝ}, u ∈ Icc (0 : ℝ) 1 → A < B → A' < B' →
      (1 - u) * A + u * A' < (1 - u) * B + u * B' := by
    intro u A B A' B' hu hA hA'
    rcases hu.1.eq_or_lt with rfl | h0
    · simpa using hA
    · nlinarith [mul_pos h0 (sub_pos.2 hA'), mul_nonneg (sub_nonneg.2 hu.2) (sub_pos.2 hA).le]
  have hF : ∀ u : ℝ, ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      fun p : S × ℝ => (1 - u) * p.2 + u * f p := fun u =>
    (contMDiff_const.mul contMDiff_snd).add (contMDiff_const.mul hf)
  have hFpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x z,
      0 < deriv (fun t => (1 - u) * t + u * f (x, t)) z := by
    intro u hu x z
    have d := (differentiableAt_of_deriv_ne_zero (hpos x z).ne').hasDerivAt
    have e := (((hasDerivAt_id z).const_mul (1 - u)).add (d.const_mul u)).deriv
    refine lt_of_lt_of_eq ?_ e.symm
    simpa using key hu one_pos (hpos x z)
  have hend : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ Skein.bandSystemSet c a, ∀ q ∈ Skein.bandSystemSet c a,
      p.1 ∈ I.boundary S → q.1 ∈ I.boundary S →
      connectedComponentIn (I.boundary S) p.1 = connectedComponentIn (I.boundary S) q.1 →
      (1 - u) * p.2 + u * f p = (1 - u) * q.2 + u * f q → p = q := by
    intro u hu p hp q hq hpb hqb hcc hpq
    rw [← hB] at hp hq
    rcases lt_trichotomy p.2 q.2 with h | h | h
    · exact absurd hpq (key hu h (hord p hp q hq hpb hqb hcc h)).ne
    · rw [hB] at hp hq
      exact hpar.2.2.2 p hp q hq (Skein.KRel.mem_boundary_prod_line_iff.2 hpb)
        (Skein.KRel.mem_boundary_prod_line_iff.2 hqb) hcc h
    · exact absurd hpq (key hu h (hord q hq p hp hqb hpb hcc.symm h)).ne'
  have h1 : Skein.IsTangleParam I (I.boundary S) (fun i x => ((c i x).1, f (c i x)))
      fun j x => ((a j x).1, f (a j x)) := by
    simpa using hpar.comp_heightChange (hF 1) (hFpos 1 (right_mem_Icc.2 zero_le_one))
      (hend 1 (right_mem_Icc.2 zero_le_one))
  refine ⟨Skein.StatedTangle.ofParam h1 σ, ⟨n, m,
    fun u i x => ((c i x).1, (1 - u) * (c i x).2 + u * f (c i x)),
    fun u j x => ((a j x).1, (1 - u) * (a j x).2 + u * f (a j x)), σ, ⟨fun i => ?_, fun j => ?_⟩,
    fun u hu => hpar.comp_heightChange (hF u) (hFpos u hu) (hend u hu), ?_, ?_⟩, ?_, fun l => ?_⟩
  · have hc : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ fun p : ℝ × ℝ × ℝ => c i p.2 :=
      (hpar.1.1.1 i).comp contDiff_snd.contMDiff
    have hu : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × ℝ × ℝ => p.1 :=
      contDiff_fst.contMDiff
    exact (contMDiff_fst.comp hc).prodMk
      (((contMDiff_const.sub hu).mul (contMDiff_snd.comp hc)).add (hu.mul (hf.comp hc)))
  · have ha : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × ℝ × ℝ => a j p.2)
        (univ ×ˢ Skein.bandRect) :=
      (hpar.1.2.1 j).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2
    have hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × ℝ × ℝ => p.1)
        (univ ×ˢ Skein.bandRect) := contDiff_fst.contMDiff.contMDiffOn
    exact (contMDiff_fst.comp_contMDiffOn ha).prodMk
      (((contMDiffOn_const.sub hu).mul (contMDiff_snd.comp_contMDiffOn ha)).add
        (hu.mul (hf.comp_contMDiffOn ha)))
  · refine Eq.trans ?_ (show (Skein.bandSystemSet c a, Skein.bandEnds a σ) = _ from ?_)
    · exact Prod.ext hB (funext fun l => by rw [he])
    · simp
  · simp [Skein.StatedTangle.ofParam_val]
  · rw [hB]
    exact Skein.TangleStack.bandSystemSet_comp (fun p : S × ℝ => (p.1, f p)) c a
  · rw [he]
    exact Skein.TangleStack.bandEnds_comp (fun p : S × ℝ => (p.1, f p)) a σ l

/-- **The shift in a window of heights.**  A bounded smooth function `g` on the surface gives a
change of heights which is the shift by `g` while the heights stay at distance at most `r` from
`h`, and which keeps the heights at distance at least `R` from `h` and all heights over the zeros
of `g`. -/
theorem exists_heightShift {g : S → ℝ} (hg : ContMDiff I 𝓘(ℝ) ∞ g) {A : ℝ} (hA : ∀ x, |g x| ≤ A)
    (h : ℝ) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ f : S × ℝ → ℝ, ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f ∧
      (∀ x z, 0 < deriv (fun t => f (x, t)) z) ∧
      (∀ x z, |z - h| + |g x| ≤ r → f (x, z) = z + g x) ∧
      (∀ x z, R ≤ |z - h| → f (x, z) = z) ∧ ∀ x z, g x = 0 → f (x, z) = z := by
  let χ : ContDiffBump h := ⟨r, R, hr, hrR⟩
  have hχ : ContDiff ℝ ∞ χ := χ.contDiff
  have hone : ∀ y, |y - h| ≤ r → χ y = 1 := fun y hy =>
    χ.one_of_mem_closedBall (by rw [Metric.mem_closedBall, Real.dist_eq]; exact hy)
  have hzero : ∀ y, R ≤ |y - h| → χ y = 0 := fun y hy =>
    χ.zero_of_le_dist (by rw [Real.dist_eq]; exact hy)
  obtain ⟨M, hM⟩ := (hχ.continuous_deriv (by simp)).bounded_above_of_compact_support
    χ.hasCompactSupport.deriv
  have hM' : ∀ z, |deriv χ z| ≤ M := fun z => by simpa using hM z
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM' 0)
  obtain ⟨N, hN⟩ := exists_nat_gt (max 0 (A * M))
  have hN0 : (0 : ℝ) < N := (le_max_left _ _).trans_lt hN
  have hsmall : ∀ x, |g x| * M < N := fun x =>
    (mul_le_mul_of_nonneg_right (hA x) hM0).trans_lt ((le_max_right _ _).trans_lt hN)
  refine ⟨fun p => Skein.KRel.shearIter χ N N (g p.1) p.2, ?_,
    fun x z => Skein.KRel.deriv_shearIter_pos hχ hM' (hsmall x) N z, fun x z hz => ?_,
    fun x z hz => Skein.KRel.shearIter_of_eq_zero N N (g x) (hzero z hz), fun x z hx => ?_⟩
  · have h1 : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ fun q : S × ℝ => (g q.1, q.2) :=
      (hg.comp contMDiff_fst).prodMk_space contMDiff_snd
    exact (Skein.KRel.contDiff_shearIter hχ N N).contMDiff.comp h1
  · show Skein.KRel.shearIter χ N N (g x) z = z + g x
    rw [Skein.KRel.shearIter_of_eq_one hone le_rfl hz, mul_div_cancel₀ _ hN0.ne']
  · show Skein.KRel.shearIter χ N N (g x) z = z
    rw [hx]
    exact Skein.KRel.shearIter_zero_left χ N N z

end Published3.Links.Tangles
