/-
The turns of a domain round the core of a band, read off from two values.
-/
import Canon.Lemmas.FloerAnalysis.HS.TwoSidedJump
import Canon.Lemmas.FloerAnalysis.ISO.LensFamily
import Canon.Lemmas.FurtherProofs.FloerNaturality.Labels.Turns

/-!
# Turns round the cores of bands

The boundary of the domain of a class of discs from a common point to itself goes round each circle
a number of times.  Let a lower circle be the core of a band in which the upper circles are the
graph of a sine.  Then this number is the difference of the values of the domain at two points of
the band, up to a factor that depends on the band only.

## Main results

* `RefinedNotions.SignedNaturality.exists_turnFactor`: the factor.
-/

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Isotopy FurtherProofs.FloerNaturality
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {D : PointedDiagram} {ι : Type*} {G : ι → ℝ × ℝ → D.Surface}

/-- **The turns of a domain** round a lower circle that is the core of a band are the differences of
its values below the band and in the first lens, up to a factor. -/
theorem exists_turnFactor
    (h : IsLensFamily (curveUnion (range ∘ D.lower)) (curveUnion (range ∘ D.upper)) G) {i : ι}
    {k : Fin D.d} (hi : range (D.lower k) = range fun u => G i (u, 0)) :
    ∃ J : ℤ, ∀ {x y : D.Generator}
      {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
      {f : D.Surface → ℤ} {p : Fin D.d → ℤ}, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
        HasTurns D.lower D.upper f p →
          p k = (f (G i (π / 2, -(1 / 8))) - f (G i (π / 2, 1 / 8))) * J := by
  have hπ := Real.pi_pos
  have hh : lensHeight (π / 2) = 1 / 4 := by simp [lensHeight]
  have hmem : ∀ q : ℝ × ℝ, |q.2| ≤ 1 / 2 → (G i q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) ↔
      q.2 ≠ 0 ∧ q.2 ≠ lensHeight q.1) := fun q hq =>
    not_or.trans (and_congr (h.mem_lower_iff i q hq).not (h.mem_upper_iff i q hq).not)
  -- domains are constant on convex sets off the circles
  have hconst : ∀ {x y : D.Generator}
      {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
      {f : D.Surface → ℤ}, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      ∀ {V : Set (ℝ × ℝ)}, Convex ℝ V → (∀ q ∈ V, |q.2| ≤ 1 / 2 ∧ q.2 ≠ 0 ∧ q.2 ≠ lensHeight q.1) →
        ∀ q ∈ V, ∀ q' ∈ V, f (G i q) = f (G i q') := fun {x y φ f} hf {V} hV hoff q hq q' hq' =>
    hf.eq_of_mem_connectedComponentIn (fun k => (D.isClosed_circles k).1)
      (fun k => (D.isClosed_circles k).2) ((hmem q' (hoff q' hq').1).2 (hoff q' hq').2)
      ((hV.isPreconnected.image (G i) (h.isBand i).contMDiff.continuous.continuousOn)
        |>.subset_connectedComponentIn (mem_image_of_mem _ hq') (image_subset_iff.2 fun p hp =>
          mem_preimage.2 ((hmem p (hoff p hp).1).2 (hoff p hp).2)) (mem_image_of_mem _ hq))
  obtain ⟨s, hs⟩ : G i (π / 2, 0) ∈ range (D.lower k) := by
    rw [hi]
    exact ⟨_, rfl⟩
  obtain ⟨t, rfl⟩ := Circle.exp_surjective s
  have hnear : ∀ᶠ x : ℝ × ℝ in 𝓝 (π / 2, 0), (x.1 ∈ Ioo 0 π ∧ x.2 < lensHeight x.1) ∧
      x.2 ∈ Ioo (-(1 / 2)) (1 / 2) := by
    refine (((isOpen_Ioo.preimage continuous_fst).inter (isOpen_lt continuous_snd
      ((Real.continuous_sin.div_const 4).comp continuous_fst))).inter
        (isOpen_Ioo.preimage continuous_snd)).mem_nhds ⟨⟨⟨by positivity, by linarith⟩, ?_⟩, ?_⟩
    · simp
    · norm_num
  obtain ⟨J, hJ⟩ := HS.exists_jumpFactor (D.isCurveFamily_lower.injective k)
    (D.isCurveFamily_lower.contMDiff k) (D.isCurveFamily_lower.velocity_ne_zero k) (θ := t)
    (P := G i) (q := (π / 2, 0)) (ℓ := Prod.snd)
    ((h.isBand i).isLocalDiffeomorphAt _ (by simp)) hs.symm continuous_snd (by
      filter_upwards [hnear] with x hx
      rw [← h.mem_lower_iff i x (abs_lt.2 hx.2).le]
      refine ⟨fun hx => mem_iUnion.2 ⟨k, hx⟩, fun hm => ?_⟩
      rw [h.mem_lower_iff i x (abs_lt.2 hx.2).le] at hm
      rw [hi, ← hm]
      exact ⟨x.1, rfl⟩)
  refine ⟨J, fun {x y φ f p} hf hp => hJ f _ _ _ ?_ ?_ (hp k t fun j hj => ?_)⟩
  · filter_upwards [hnear] with x hx h0
    refine hconst hf (V := Ioo 0 π ×ˢ Ioo (-(1 / 2)) 0) ((convex_Ioo _ _).prod (convex_Ioo _ _))
      (fun q hq => ⟨(abs_lt.2 ⟨hq.2.1, hq.2.2.trans (by norm_num)⟩).le, hq.2.2.ne, ?_⟩) x
        ⟨hx.1.1, hx.2.1, h0⟩ _ ⟨⟨by positivity, by linarith⟩, by norm_num, by norm_num⟩
    exact (hq.2.2.trans (div_pos (Real.sin_pos_of_mem_Ioo hq.1) (by norm_num))).ne
  · filter_upwards [hnear] with x hx h0
    exact hconst hf convex_lensModel (fun q hq => ⟨(abs_snd_lt_of_mem_lensModel hq).le, hq.2.1.ne',
      hq.2.2.ne⟩) x ⟨hx.1.1, h0, hx.1.2⟩ _ ⟨⟨by positivity, by linarith⟩, by norm_num, by
        rw [hh]
        norm_num⟩
  · rw [hs] at hj
    have := (h.mem_upper_iff i (π / 2, 0) (by simp)).1 (mem_iUnion.2 ⟨j, hj⟩)
    rw [hh] at this
    norm_num at this

end RefinedNotions.SignedNaturality
