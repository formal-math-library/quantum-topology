/-
A map of the square into the punctured plane whose boundary would wind around the puncture.
-/
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Homotopy.Lifting

/-!
# The boundary of a square in the punctured plane does not wind around the puncture

A continuous map of the closed unit square into the complex plane without the origin has a
continuous logarithm, because the exponential is a covering map of the punctured plane.  Hence
the image of the boundary of the square cannot wind once around the origin.

## Main statement

* `Complex.false_of_continuousOn_square`: there is no continuous map of the unit square into the
  punctured plane which sends the bottom side into the plane slit along the negative real axis
  and the three other sides into the plane slit along the positive real axis, and whose values at
  the two bottom corners lie on different sides of the real axis.
-/

open Set
open scoped Real

/-- A continuous real function on a preconnected set all of whose values are integers is
constant. -/
theorem IsPreconnected.eq_of_continuousOn_of_forall_exists_int {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsPreconnected S) {k : X → ℝ} (hk : ContinuousOn k S)
    (hint : ∀ x ∈ S, ∃ n : ℤ, k x = n) {x y : X} (hx : x ∈ S) (hy : y ∈ S) : k x = k y := by
  have hd : IsDiscrete (Set.range ((↑) : ℤ → ℝ)) :=
    Int.isClosedEmbedding_coe_real.isInducing.isDiscrete_range
  exact hS.constant_of_mapsTo hd hk (fun z hz => by
    obtain ⟨n, hn⟩ := hint z hz
    exact ⟨n, hn.symm⟩) hx hy

namespace Complex

/-- There is no continuous map `G` of the closed unit square into the plane without the origin
which sends the bottom side into the plane slit along the negative real axis and the three other
sides into the plane slit along the positive real axis, while its values at the two bottom
corners lie on different sides of the real axis: the image of the boundary of the square would
wind once around the origin. -/
theorem false_of_continuousOn_square {G : ℝ × ℝ → ℂ}
    (hG : ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (h0 : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, G p ≠ 0)
    (hbot : ∀ t ∈ Icc (0 : ℝ) 1, G (t, 0) ∈ slitPlane)
    (hside : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 1 →
      -G p ∈ slitPlane)
    (hc : (G (0, 0)).im * (G (1, 0)).im < 0) : False := by
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- extend `G` to the plane through the retraction onto the square
  let cl : ℝ × ℝ → ℝ × ℝ := fun p => (max 0 (min 1 p.1), max 0 (min 1 p.2))
  have hcl : Continuous cl := by fun_prop
  have hclmem : ∀ p, cl p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := fun p =>
    ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  have hclid : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, cl p = p := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    exact Prod.ext (by simp [cl, ha.1, ha.2]) (by simp [cl, hb.1, hb.2])
  let f : C(ℝ × ℝ, ℂ) := ⟨G ∘ cl, hG.comp_continuous hcl hclmem⟩
  obtain ⟨F, ⟨-, hF⟩, -⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts f
    (a₀ := (0, 0)) (e₀ := log (f (0, 0))) (exp_log (h0 _ (hclmem _)))
    (fun a => h0 _ (hclmem a))
  have hexp : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, exp (F p) = G p := by
    intro p hp
    have h := congrFun hF p
    simp only [Function.comp_apply] at h
    rw [h]
    show G (cl p) = G p
    rw [hclid p hp]
  have hFc : Continuous fun p => (F p).im := continuous_im.comp F.continuous
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  -- the bottom side
  set S₁ : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ {0} with hS₁
  have hS₁sub : S₁ ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    rintro ⟨x, y⟩ ⟨hx, rfl : y = 0⟩
    exact ⟨hx, z0⟩
  have hS₁pre : IsPreconnected S₁ := isPreconnected_Icc.prod isPreconnected_singleton
  have hbot' : ∀ p ∈ S₁, G p ∈ slitPlane := by
    rintro ⟨x, y⟩ ⟨hx, rfl : y = 0⟩
    exact hbot x hx
  have hk₁ : ContinuousOn (fun p => ((F p).im - (G p).arg) / (2 * π)) S₁ := by
    refine (hFc.continuousOn.sub fun p hp => ?_).div_const _
    exact (continuousAt_arg (hbot' p hp)).comp_continuousWithinAt ((hG.mono hS₁sub) p hp)
  have hint₁ : ∀ p ∈ S₁, ∃ n : ℤ, ((F p).im - (G p).arg) / (2 * π) = n := by
    intro p hp
    have h1 : exp (F p) = exp (log (G p)) := by
      rw [hexp p (hS₁sub hp), exp_log (h0 p (hS₁sub hp))]
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h1
    refine ⟨n, ?_⟩
    have h2 := congrArg Complex.im hn
    simp only [add_im, log_im, mul_im, intCast_re, intCast_im, mul_re, re_ofNat, ofReal_re,
      im_ofNat, ofReal_im, I_im, I_re] at h2
    rw [h2]
    field_simp
    ring
  -- the three other sides
  set T : Set (ℝ × ℝ) :=
    ({0} ×ˢ Icc (0 : ℝ) 1 ∪ Icc (0 : ℝ) 1 ×ˢ {1}) ∪ {1} ×ˢ Icc (0 : ℝ) 1 with hT
  have hTsub : T ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    rintro ⟨x, y⟩ ((⟨rfl : x = 0, hy⟩ | ⟨hx, rfl : y = 1⟩) | ⟨rfl : x = 1, hy⟩)
    · exact ⟨z0, hy⟩
    · exact ⟨hx, z1⟩
    · exact ⟨z1, hy⟩
  have hTpre : IsPreconnected T := by
    refine IsPreconnected.union (1, 1) (Or.inr ⟨z1, rfl⟩) ⟨rfl, z1⟩
      (IsPreconnected.union (0, 1) ⟨rfl, z1⟩ ⟨z0, rfl⟩
        (isPreconnected_singleton.prod isPreconnected_Icc)
        (isPreconnected_Icc.prod isPreconnected_singleton))
      (isPreconnected_singleton.prod isPreconnected_Icc)
  have hside' : ∀ p ∈ T, -G p ∈ slitPlane := by
    intro p hp
    refine hside p (hTsub hp) ?_
    rcases hp with (hp | hp) | hp
    · exact Or.inl hp.1
    · exact Or.inr (Or.inr hp.2)
    · exact Or.inr (Or.inl hp.1)
  have hk₂ : ContinuousOn (fun p => ((F p).im - (-G p).arg - π) / (2 * π)) T := by
    refine ((hFc.continuousOn.sub fun p hp => ?_).sub continuousOn_const).div_const _
    have hneg : ContinuousWithinAt (fun q => -G q) T p := ((hG.mono hTsub) p hp).neg
    exact ContinuousAt.comp_continuousWithinAt (g := arg) (continuousAt_arg (hside' p hp)) hneg
  have hint₂ : ∀ p ∈ T, ∃ n : ℤ, ((F p).im - (-G p).arg - π) / (2 * π) = n := by
    intro p hp
    have hne : -G p ≠ 0 := neg_ne_zero.2 (h0 p (hTsub hp))
    have h1 : exp (F p) = exp (log (-G p) + π * I) := by
      rw [hexp p (hTsub hp), exp_add, exp_log hne, exp_pi_mul_I]
      ring
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h1
    refine ⟨n, ?_⟩
    have h2 := congrArg Complex.im hn
    simp only [add_im, log_im, mul_im, intCast_re, intCast_im, mul_re, re_ofNat, ofReal_re,
      im_ofNat, ofReal_im, I_im, I_re] at h2
    rw [h2]
    field_simp
    ring
  -- the two corners belong to both parts
  have c0₁ : ((0 : ℝ), (0 : ℝ)) ∈ S₁ := ⟨z0, rfl⟩
  have c1₁ : ((1 : ℝ), (0 : ℝ)) ∈ S₁ := ⟨z1, rfl⟩
  have c0₂ : ((0 : ℝ), (0 : ℝ)) ∈ T := Or.inl (Or.inl ⟨rfl, z0⟩)
  have c1₂ : ((1 : ℝ), (0 : ℝ)) ∈ T := Or.inr ⟨rfl, z0⟩
  have e₁ := hS₁pre.eq_of_continuousOn_of_forall_exists_int hk₁ hint₁ c0₁ c1₁
  have e₂ := hTpre.eq_of_continuousOn_of_forall_exists_int hk₂ hint₂ c0₂ c1₂
  have hneg : ∀ p : ℝ × ℝ, (G p).im < 0 →
      ((F p).im - (-G p).arg - π) / (2 * π) = ((F p).im - (G p).arg) / (2 * π) - 1 := by
    intro p hp
    rw [arg_neg_eq_arg_add_pi_of_im_neg hp]
    field_simp
    ring
  have hpos : ∀ p : ℝ × ℝ, 0 < (G p).im →
      ((F p).im - (-G p).arg - π) / (2 * π) = ((F p).im - (G p).arg) / (2 * π) := by
    intro p hp
    rw [arg_neg_eq_arg_sub_pi_of_im_pos hp]
    ring
  have hne0 : (G (0, 0)).im ≠ 0 := fun h => by
    rw [h, zero_mul] at hc
    exact lt_irrefl _ hc
  rcases lt_or_gt_of_ne hne0 with h00 | h00
  · have h10 : 0 < (G (1, 0)).im := pos_of_mul_neg_right hc h00.le
    rw [hneg _ h00, hpos _ h10] at e₂
    linarith
  · have h10 : (G (1, 0)).im < 0 := neg_of_mul_neg_right hc h00.le
    rw [hpos _ h00, hneg _ h10] at e₂
    linarith

end Complex
