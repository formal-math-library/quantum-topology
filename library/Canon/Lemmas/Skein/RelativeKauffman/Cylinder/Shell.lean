/-
The relative Kauffman skein module of the cylinder: the shell of a coned link along a motion of
the framed points.
-/
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.EndBlend.Convex
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Homothety
import Canon.Lemmas.Skein.BandFamilyMap

/-!
# The shell of a coned link along a motion of the framed points

A relative link of the cylinder whose rectangles are cones over their ends is made smaller by a
homothety of ratio `ρ` about the centre; the strips swept out between the radii `ρ` and `1` by the
framed points, moving along a motion `P` at the time `g r` at the radius `r`, continue its
rectangles up to the lateral surface.  The result, `Skein.RelKauffmanCylinder.shellSet`, is again
a relative link, for the framed points at the end of the motion.

## Main definitions

* `Skein.RelKauffmanCylinder.shellExt`, `Skein.RelKauffmanCylinder.shellRect`: a rectangle
  continued beyond its two ends by the strips of the framed points, and the rectangle of the
  shell that it gives.
* `Skein.RelKauffmanCylinder.IsShellData`: the hypotheses of the construction.

## Main results

* `Skein.RelKauffmanCylinder.contDiffOn_shellRect`: the shell rectangle is smooth, jointly in
  parameters on which the rectangle and the time function depend.
* `Skein.RelKauffmanCylinder.IsShellData.isRelLinkParam_shell`: the annuli made smaller and the
  shell rectangles parametrise a relative link for the framed points at the end of the motion.
* `Skein.RelKauffmanCylinder.IsShellData.bandSet_union_arcSet_shell`: they sweep out the shell.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

/-! ## Homotheties and the cylinder -/

/-- Homotheties are smooth, jointly in the ratio and the point. -/
theorem contDiff_homothety_uncurry :
    ContDiff ℝ ∞ fun q : ℝ × E3 => homothety q.1 q.2 := by
  unfold homothety
  fun_prop

/-- A homothety of ratio in `[0, 1]` maps the cylinder into itself. -/
theorem homothety_mem_cyl {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) {p : E3} (hp : p ∈ cyl) :
    homothety c p ∈ cyl := by
  rcases h1.lt_or_eq with h | rfl
  · exact interior_subset (homothety_mem_interior_cyl h0 h hp)
  · rwa [homothety_one]

/-- The boundary of the cylinder lies in the cylinder. -/
theorem regionBoundary_cyl_subset : regionBoundary 𝓘(ℝ, E3) cyl ⊆ cyl :=
  fun p hp => isClosed_cyl.frontier_subset ((mem_regionBoundary_cyl_iff_frontier p).1 hp)

/-! ## The shell of a rectangle -/

/-- A rectangle `a` from the framed point `i₀` to the framed point `i₁` at the time `g₀` of the
motion `P`, continued beyond its two ends: beyond the end `s = 0` by the points
`homothety (1 - s) (P (g (ρ (1 - s))) i₀ (-t))`, and beyond the end `s = 1` by the points
`homothety s (P (g (ρ s)) i₁ t)`.  For a rectangle that is a cone over its ends near them, and a
time function `g` equal to `g₀` up to the radius `ρ`, the three formulas agree near the two
ends.  The homothety of ratio `ρ` maps the part between the parameters `1 - 1 / ρ` and `1 / ρ`
onto a rectangle of the shell. -/
def shellExt {k : ℕ} (P : ℝ → Fin k → ℝ → E3) (ρ : ℝ) (g : ℝ → ℝ) (i₀ i₁ : Fin k)
    (a : ℝ × ℝ → E3) (p : ℝ × ℝ) : E3 :=
  if p.1 < 0 then homothety (1 - p.1) (P (g (ρ * (1 - p.1))) i₀ (-p.2))
  else if p.1 ≤ 1 then a p
  else homothety p.1 (P (g (ρ * p.1)) i₁ p.2)

/-- The rectangle of the shell of a rectangle `a` from the framed point `i₀` to the framed point
`i₁`: the strip swept out by the framed point `i₀` between the radii `1` and `ρ`, the rectangle
`a` made smaller by the homothety of ratio `ρ`, and the strip swept out by the framed point `i₁`
between the radii `ρ` and `1`, parametrised affinely. -/
def shellRect {k : ℕ} (P : ℝ → Fin k → ℝ → E3) (ρ : ℝ) (g : ℝ → ℝ) (i₀ i₁ : Fin k)
    (a : ℝ × ℝ → E3) (p : ℝ × ℝ) : E3 :=
  homothety ρ (shellExt P ρ g i₀ i₁ a (1 - 1 / ρ + p.1 * (2 / ρ - 1), p.2))

section Smooth

variable {k : ℕ} {P : ℝ → Fin k → ℝ → E3} {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- The strip swept out by a framed point of a motion is smooth: the point at the parameter
`τ x` of the framed point at the time `γ x`, made smaller by the homothety of ratio `r x`, for
smooth functions `r`, `γ`, `τ`. -/
theorem contDiffOn_strip {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (hP : IsMotion P)
    (i : Fin k) {r γ τ : X → ℝ} (hr : ContDiff ℝ ∞ r) (hγ : ContDiff ℝ ∞ γ)
    (hτ : ContDiff ℝ ∞ τ) {S : Set X} (hS : ∀ x ∈ S, τ x ∈ Icc (-1 : ℝ) 1) :
    ContDiffOn ℝ ∞ (fun x : X => homothety (r x) (P (γ x) i (τ x))) S := by
  have h2 : ContDiffOn ℝ ∞ (fun x : X => P (γ x) i (τ x)) S :=
    (hP.contDiffOn i).comp (hγ.prodMk hτ).contDiffOn fun x hx => ⟨mem_univ _, hS x hx⟩
  exact contDiff_homothety_uncurry.comp_contDiffOn (hr.contDiffOn.prodMk h2)

/-- **The continued rectangle is smooth**, jointly in a parameter `q` on which the time function
and the rectangle depend smoothly, as soon as the rectangle is a cone over its two ends, the
framed points `i₀` and `i₁` at the time `g₀`, to a depth `ε`, and the time function is `g₀` up
to the radius `ρ`. -/
theorem contDiffOn_shellExt (hP : IsMotion P) {ρ ε g₀ : ℝ} (hρ : 0 < ρ) (hε : 0 < ε)
    {g : Q → ℝ → ℝ} (hg : ContDiff ℝ ∞ fun x : Q × ℝ => g x.1 x.2)
    (hg₀ : ∀ q r, r ≤ ρ → g q r = g₀) {i₀ i₁ : Fin k} {a : Q → ℝ × ℝ → E3}
    (ha : ContDiffOn ℝ ∞ (fun x : Q × ℝ × ℝ => a x.1 x.2) (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)))
    (hc₀ : ∀ q, ∀ s ∈ Icc (0 : ℝ) ε, ∀ t ∈ Icc (-1 : ℝ) 1,
      a q (s, t) = coneArc (P g₀ i₀ (-t)) s)
    (hc₁ : ∀ q, ∀ s ∈ Icc (0 : ℝ) ε, ∀ t ∈ Icc (-1 : ℝ) 1,
      a q (1 - s, t) = coneArc (P g₀ i₁ t) s) :
    ContDiffOn ℝ ∞ (fun x : Q × ℝ × ℝ => shellExt P ρ (g x.1) i₀ i₁ (a x.1) x.2)
      (univ ×ˢ (univ ×ˢ Icc (-1) 1)) := by
  have hF₀ : ContDiffOn ℝ ∞ (fun x : Q × ℝ × ℝ =>
      homothety (1 - x.2.1) (P (g x.1 (ρ * (1 - x.2.1))) i₀ (-x.2.2)))
      (univ ×ˢ (univ ×ˢ Icc (-1) 1)) :=
    contDiffOn_strip hP i₀ (r := fun x : Q × ℝ × ℝ => 1 - x.2.1)
      (γ := fun x => g x.1 (ρ * (1 - x.2.1))) (τ := fun x => -x.2.2) (by fun_prop)
      (hg.comp (by fun_prop : ContDiff ℝ ∞ fun x : Q × ℝ × ℝ => (x.1, ρ * (1 - x.2.1))))
      (by fun_prop) fun x hx => ⟨by linarith [hx.2.2.2], by linarith [hx.2.2.1]⟩
  have hF₂ : ContDiffOn ℝ ∞ (fun x : Q × ℝ × ℝ =>
      homothety x.2.1 (P (g x.1 (ρ * x.2.1)) i₁ x.2.2)) (univ ×ˢ (univ ×ˢ Icc (-1) 1)) :=
    contDiffOn_strip hP i₁ (r := fun x : Q × ℝ × ℝ => x.2.1)
      (γ := fun x => g x.1 (ρ * x.2.1)) (τ := fun x => x.2.2) (by fun_prop)
      (hg.comp (by fun_prop : ContDiff ℝ ∞ fun x : Q × ℝ × ℝ => (x.1, ρ * x.2.1)))
      (by fun_prop) fun x hx => hx.2.2
  have hcσ : Continuous fun x : Q × ℝ × ℝ => x.2.1 := by fun_prop
  set ε' : ℝ := min ε (1 / 2) with hε'
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  have hε'1 : ε' ≤ 1 / 2 := min_le_right _ _
  have hε'ε : ε' ≤ ε := min_le_left _ _
  rintro ⟨q, σ, t⟩ hx
  have ht : t ∈ Icc (-1 : ℝ) 1 := hx.2.2
  rcases lt_or_ge σ ε' with h | h
  · -- near the end `s = 0`
    refine (hF₀ _ hx).congr_of_eventuallyEq ?_ ?_
    · refine Filter.mem_of_superset (inter_mem_nhdsWithin _
        ((isOpen_lt hcσ continuous_const).mem_nhds (show σ < ε' from h))) ?_
      rintro ⟨q', σ', t'⟩ ⟨hy, hσ'⟩
      have ht' : t' ∈ Icc (-1 : ℝ) 1 := hy.2.2
      replace hσ' : σ' < ε' := hσ'
      show shellExt P ρ (g q') i₀ i₁ (a q') (σ', t') = _
      unfold shellExt
      by_cases h0 : σ' < 0
      · rw [if_pos h0]
      · rw [if_neg h0, if_pos (by linarith : σ' ≤ 1),
          hc₀ q' σ' ⟨not_lt.1 h0, by linarith⟩ t' ht', coneArc_eq_homothety]
        show _ = homothety (1 - σ') (P (g q' (ρ * (1 - σ'))) i₀ (-t'))
        rw [hg₀ q' (ρ * (1 - σ')) (by nlinarith [not_lt.1 h0])]
    · show shellExt P ρ (g q) i₀ i₁ (a q) (σ, t) = _
      unfold shellExt
      by_cases h0 : σ < 0
      · rw [if_pos h0]
      · rw [if_neg h0, if_pos (by linarith : σ ≤ 1),
          hc₀ q σ ⟨not_lt.1 h0, by linarith⟩ t ht, coneArc_eq_homothety]
        show _ = homothety (1 - σ) (P (g q (ρ * (1 - σ))) i₀ (-t))
        rw [hg₀ q (ρ * (1 - σ)) (by nlinarith [not_lt.1 h0])]
  rcases lt_or_ge (1 - ε') σ with h' | h'
  · -- near the end `s = 1`
    refine (hF₂ _ hx).congr_of_eventuallyEq ?_ ?_
    · refine Filter.mem_of_superset (inter_mem_nhdsWithin _
        ((isOpen_lt continuous_const hcσ).mem_nhds (show 1 - ε' < σ from h'))) ?_
      rintro ⟨q', σ', t'⟩ ⟨hy, hσ'⟩
      have ht' : t' ∈ Icc (-1 : ℝ) 1 := hy.2.2
      replace hσ' : 1 - ε' < σ' := hσ'
      show shellExt P ρ (g q') i₀ i₁ (a q') (σ', t') = _
      unfold shellExt
      by_cases h1 : σ' ≤ 1
      · have e := hc₁ q' (1 - σ') ⟨by linarith, by linarith⟩ t' ht'
        rw [sub_sub_cancel] at e
        rw [if_neg (by linarith : ¬ σ' < 0), if_pos h1, e, coneArc_eq_homothety, sub_sub_cancel]
        show _ = homothety σ' (P (g q' (ρ * σ')) i₁ t')
        rw [hg₀ q' (ρ * σ') (by nlinarith)]
      · rw [if_neg (by linarith : ¬ σ' < 0), if_neg h1]
    · show shellExt P ρ (g q) i₀ i₁ (a q) (σ, t) = _
      unfold shellExt
      by_cases h1 : σ ≤ 1
      · have e := hc₁ q (1 - σ) ⟨by linarith, by linarith⟩ t ht
        rw [sub_sub_cancel] at e
        rw [if_neg (by linarith : ¬ σ < 0), if_pos h1, e, coneArc_eq_homothety, sub_sub_cancel]
        show _ = homothety σ (P (g q (ρ * σ)) i₁ t)
        rw [hg₀ q (ρ * σ) (by nlinarith)]
      · rw [if_neg (by linarith : ¬ σ < 0), if_neg h1]
  · -- in the middle
    have hmid : (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) : Set (Q × ℝ × ℝ)) ∈
        𝓝[univ ×ˢ (univ ×ˢ Icc (-1 : ℝ) 1)] (q, σ, t) := by
      refine Filter.mem_of_superset (inter_mem_nhdsWithin _
        (((isOpen_lt continuous_const hcσ).inter (isOpen_lt hcσ continuous_const)).mem_nhds
          (show (0 : ℝ) < σ ∧ σ < 1 from ⟨by linarith, by linarith⟩))) ?_
      rintro ⟨q', σ', t'⟩ ⟨hy, hσ'⟩
      replace hσ' : 0 < σ' ∧ σ' < 1 := hσ'
      exact ⟨mem_univ _, ⟨hσ'.1.le, hσ'.2.le⟩, hy.2.2⟩
    have hx' : ((q, σ, t) : Q × ℝ × ℝ) ∈ (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
        Set (Q × ℝ × ℝ)) := ⟨mem_univ _, ⟨by linarith, by linarith⟩, ht⟩
    refine ((ha _ hx').mono_of_mem_nhdsWithin hmid).congr_of_eventuallyEq ?_ ?_
    · refine Filter.mem_of_superset (inter_mem_nhdsWithin _
        (((isOpen_lt continuous_const hcσ).inter (isOpen_lt hcσ continuous_const)).mem_nhds
          (show (0 : ℝ) < σ ∧ σ < 1 from ⟨by linarith, by linarith⟩))) ?_
      rintro ⟨q', σ', t'⟩ ⟨-, hσ'⟩
      replace hσ' : 0 < σ' ∧ σ' < 1 := hσ'
      show shellExt P ρ (g q') i₀ i₁ (a q') (σ', t') = _
      unfold shellExt
      rw [if_neg (by linarith : ¬ σ' < 0), if_pos hσ'.2.le]
    · show shellExt P ρ (g q) i₀ i₁ (a q) (σ, t) = _
      unfold shellExt
      rw [if_neg (by linarith : ¬ σ < 0), if_pos (by linarith : σ ≤ 1)]

end Smooth

section Motion

variable {k : ℕ} {P : ℝ → Fin k → ℝ → E3}

/-- The framed points of a motion lie in the cylinder. -/
theorem IsMotion.mem_cyl (hP : IsMotion P) {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) (i : Fin k) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) : P h i t ∈ cyl :=
  regionBoundary_cyl_subset ((hP.framed h hh).2.2.2 i t ht)

/-- At every time of a motion, the framed points are embedded and pairwise disjoint. -/
theorem IsMotion.eq_of_eq (hP : IsMotion P) {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) {i j : Fin k}
    {t t' : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) (ht' : t' ∈ Icc (-1 : ℝ) 1) (e : P h i t = P h j t') :
    i = j ∧ t = t' :=
  (hP.framed h hh).2.2.1 i j t ht t' ht' e

/-- The framed points of a motion are differentiable arcs. -/
theorem IsMotion.differentiableWithinAt (hP : IsMotion P) {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1)
    (i : Fin k) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    DifferentiableWithinAt ℝ (P h i) (Icc (-1) 1) t := by
  have h1 := (hP.framed h hh).1 i
  rw [contMDiffOn_iff_contDiffOn] at h1
  exact h1.differentiableOn (by simp) t ht

/-- The framed points of a motion have nowhere vanishing velocity. -/
theorem IsMotion.derivWithin_ne_zero (hP : IsMotion P) {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1)
    (i : Fin k) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : derivWithin (P h i) (Icc (-1) 1) t ≠ 0 := by
  intro h0
  have h1 : fderivWithin ℝ (P h i) (Icc (-1) 1) t ≠ 0 := by
    have h2 := (hP.framed h hh).2.1 i t ht
    rwa [mfderivWithin_eq_fderivWithin] at h2
  refine h1 (ContinuousLinearMap.ext_ring ?_)
  rw [fderivWithin_derivWithin, h0]
  simp

/-- A framed point of a motion, made smaller by the homothety of ratio `r`, lies at the
horizontal distance `r` from the axis. -/
theorem IsMotion.homothety_sq_add_sq (hP : IsMotion P) {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1)
    (i : Fin k) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) (r : ℝ) :
    homothety r (P h i t) 0 ^ 2 + homothety r (P h i t) 1 ^ 2 = r ^ 2 := by
  rw [homothety_radius, hP.side h hh i t ht, mul_one]

/-- **The strips of a shell are immersed.**  The map sending `(s, t)` to the framed point `i` of
the motion at the time `g (r₀ + c s)`, run through in the direction `e`, made smaller by the
homothety of ratio `r₀ + c s`, has injective differential at the points of the rectangle where
the ratio does not vanish: the horizontal distance to the axis is the ratio, and the framed
points have nonzero velocity. -/
theorem injective_fderivWithin_strip (hP : IsMotion P) {g : ℝ → ℝ} (hgs : ContDiff ℝ ∞ g)
    (hgm : ∀ r, g r ∈ Icc (0 : ℝ) 1) (i : Fin k) {r₀ c e : ℝ} (hc : c ≠ 0)
    (he : e = 1 ∨ e = -1) {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
    (hr : r₀ + c * p.1 ≠ 0) :
    Function.Injective (fderivWithin ℝ
      (fun q : ℝ × ℝ => homothety (r₀ + c * q.1) (P (g (r₀ + c * q.1)) i (e * q.2)))
      (Icc 0 1 ×ˢ Icc (-1) 1) p) := by
  set F : ℝ × ℝ → E3 :=
    fun q => homothety (r₀ + c * q.1) (P (g (r₀ + c * q.1)) i (e * q.2)) with hF
  have hemem : ∀ t ∈ Icc (-1 : ℝ) 1, e * t ∈ Icc (-1 : ℝ) 1 := by
    intro t ht
    rcases he with rfl | rfl
    · rwa [one_mul]
    · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have he0 : e ≠ 0 := by rcases he with rfl | rfl <;> norm_num
  have hud : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p :=
    (uniqueDiffOn_Icc_zero_one.prod (uniqueDiffOn_Icc (by norm_num))) p hp
  have hFs : ContDiffOn ℝ ∞ F (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    contDiffOn_strip hP i (r := fun q : ℝ × ℝ => r₀ + c * q.1)
      (γ := fun q => g (r₀ + c * q.1)) (τ := fun q => e * q.2) (by fun_prop)
      (hgs.comp (by fun_prop)) (by fun_prop) fun q hq => hemem _ hq.2
  have hFd : DifferentiableWithinAt ℝ F (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p :=
    hFs.differentiableOn (by simp) p hp
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  -- the first component vanishes: the horizontal distance to the axis
  have hR : HasFDerivAt (fun x : E3 => x 0 ^ 2 + x 1 ^ 2)
      (fderiv ℝ (fun x : E3 => x 0 ^ 2 + x 1 ^ 2) (F p)) (F p) :=
    DifferentiableAt.hasFDerivAt (by fun_prop)
  have hG : HasFDerivAt (fun q : ℝ × ℝ => (r₀ + c * q.1) ^ 2)
      ((2 * (r₀ + c * p.1) * c) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => r₀ + c * q.1)
        (c • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      (hasFDerivAt_fst.const_mul c).const_add r₀
    refine (h1.pow 2).congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    simp
    ring
  have hcomp : HasFDerivWithinAt (fun q : ℝ × ℝ => (r₀ + c * q.1) ^ 2)
      ((fderiv ℝ (fun x : E3 => x 0 ^ 2 + x 1 ^ 2) (F p)).comp
        (fderivWithin ℝ F (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p))
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p := by
    refine (hR.comp_hasFDerivWithinAt p hFd.hasFDerivWithinAt).congr (fun q hq => ?_) ?_
    · exact (hP.homothety_sq_add_sq (hgm _) i (hemem _ hq.2) _).symm
    · exact (hP.homothety_sq_add_sq (hgm _) i (hemem _ hp.2) _).symm
  have h1 : 2 * (r₀ + c * p.1) * c * v.1 = 0 := by
    have h2 := DFunLike.congr_fun (hud.eq hG.hasFDerivWithinAt hcomp) v
    rw [ContinuousLinearMap.comp_apply, hv, map_zero] at h2
    simpa using h2
  have hv1 : v.1 = 0 := by
    rcases mul_eq_zero.1 h1 with h2 | h2
    · rcases mul_eq_zero.1 h2 with h3 | h3
      · rcases mul_eq_zero.1 h3 with h4 | h4
        · norm_num at h4
        · exact absurd h4 hr
      · exact absurd h3 hc
    · exact h2
  -- the second component vanishes: the velocity of the framed point
  set r : ℝ := r₀ + c * p.1 with hrdef
  have hline : HasDerivWithinAt (fun τ : ℝ => F (p.1, τ))
      (fderivWithin ℝ F (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p (0, 1)) (Icc (-1) 1) p.2 := by
    have h2 : HasDerivWithinAt (fun τ : ℝ => (p.1, τ)) ((0 : ℝ), (1 : ℝ)) (Icc (-1) 1) p.2 :=
      (hasDerivWithinAt_const p.2 _ p.1).prodMk (hasDerivWithinAt_id p.2 _)
    have h3 : MapsTo (fun τ : ℝ => ((p.1, τ) : ℝ × ℝ)) (Icc (-1 : ℝ) 1)
        (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := fun τ hτ => ⟨hp.1, hτ⟩
    exact hFd.hasFDerivWithinAt.comp_hasDerivWithinAt p.2 h2 h3
  have hvel : HasDerivWithinAt (fun τ : ℝ => F (p.1, τ))
      (r • (e • derivWithin (P (g r) i) (Icc (-1) 1) (e * p.2))) (Icc (-1) 1) p.2 := by
    have h3 : HasDerivWithinAt (fun τ : ℝ => e * τ) e (Icc (-1) 1) p.2 := by
      simpa using (hasDerivWithinAt_id p.2 (Icc (-1 : ℝ) 1)).const_mul e
    have h4 : HasDerivWithinAt (fun τ : ℝ => P (g r) i (e * τ))
        (e • derivWithin (P (g r) i) (Icc (-1) 1) (e * p.2)) (Icc (-1) 1) p.2 :=
      (hP.differentiableWithinAt (hgm r) i (hemem _ hp.2)).hasDerivWithinAt.scomp p.2 h3
        fun τ hτ => hemem τ hτ
    exact ((h4.sub_const ctr).const_smul r).const_add ctr
  have hud2 : UniqueDiffWithinAt ℝ (Icc (-1 : ℝ) 1) p.2 := uniqueDiffOn_Icc (by norm_num) p.2 hp.2
  have h5 := hud2.eq_deriv _ hline hvel
  have hv' : v = v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext
    · simpa using hv1
    · simp
  rw [hv', map_smul, h5] at hv
  have hne : r • (e • derivWithin (P (g r) i) (Icc (-1) 1) (e * p.2)) ≠ 0 :=
    smul_ne_zero hr (smul_ne_zero he0 (hP.derivWithin_ne_zero (hgm r) i (hemem _ hp.2)))
  have hv2 : v.2 = 0 := (smul_eq_zero.1 hv).resolve_right hne
  exact Prod.ext hv1 hv2

end Motion

/-- **The middle of a shell rectangle is immersed.**  The map sending `(s, t)` to the point
`a (α + w s, t)` of an immersed rectangle `a`, made smaller by a homothety, has injective
differential at the points `(s, t)` of the rectangle with `0 < α + w s < 1`. -/
theorem injective_fderivWithin_middle {a : ℝ × ℝ → E3}
    (ha : ContDiffOn ℝ ∞ a (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hinj : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      Function.Injective (fderivWithin ℝ a (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p))
    {ρ α w : ℝ} (hρ : ρ ≠ 0) (hw : w ≠ 0) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (h0 : 0 < α + p.1 * w) (h1 : α + p.1 * w < 1) :
    Function.Injective (fderivWithin ℝ (fun q : ℝ × ℝ => homothety ρ (a (α + q.1 * w, q.2)))
      (Icc 0 1 ×ˢ Icc (-1) 1) p) := by
  set V : Set (ℝ × ℝ) := {q | 0 < α + q.1 * w ∧ α + q.1 * w < 1} with hV
  have hc : Continuous fun q : ℝ × ℝ => α + q.1 * w := by fun_prop
  have hVo : IsOpen V := (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
  have hVp : V ∈ 𝓝 p := hVo.mem_nhds ⟨h0, h1⟩
  have hAp : ((α + p.1 * w, p.2) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨⟨h0.le, h1.le⟩, hp.2⟩
  have hud : UniqueDiffWithinAt ℝ ((Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∩ V) p :=
    ((uniqueDiffOn_Icc_zero_one.prod (uniqueDiffOn_Icc (by norm_num))) p hp).inter hVp
  have hA : HasFDerivAt (fun q : ℝ × ℝ => ((α + q.1 * w, q.2) : ℝ × ℝ))
      ((w • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => α + q.1 * w) (w • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      (hasFDerivAt_fst.mul_const w).const_add α
    exact h2.prodMk hasFDerivAt_snd
  have hda : HasFDerivWithinAt a
      (fderivWithin ℝ a (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (α + p.1 * w, p.2))
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (α + p.1 * w, p.2) :=
    (ha.differentiableOn (by simp) _ hAp).hasFDerivWithinAt
  have hmaps : MapsTo (fun q : ℝ × ℝ => ((α + q.1 * w, q.2) : ℝ × ℝ))
      ((Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∩ V) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    fun q hq => ⟨⟨hq.2.1.le, hq.2.2.le⟩, hq.1.2⟩
  have hcomp : HasFDerivWithinAt (fun q : ℝ × ℝ => a (α + q.1 * w, q.2))
      ((fderivWithin ℝ a (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (α + p.1 * w, p.2)).comp
        ((w • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)))
      ((Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∩ V) p :=
    hda.comp p hA.hasFDerivWithinAt hmaps
  have hF : HasFDerivWithinAt (fun q : ℝ × ℝ => homothety ρ (a (α + q.1 * w, q.2)))
      (ρ • (fderivWithin ℝ a (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (α + p.1 * w, p.2)).comp
        ((w • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)))
      ((Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∩ V) p :=
    ((hcomp.sub_const ctr).const_smul ρ).const_add ctr
  rw [← fderivWithin_inter hVp, hF.fderivWithin hud]
  intro v v' hvv
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul] at hvv
  have h2 := hinj _ hAp (smul_right_injective _ hρ hvv)
  rw [Prod.mk.injEq] at h2
  exact Prod.ext (mul_left_cancel₀ hw h2.1) h2.2

section Zones

variable {k : ℕ} {P : ℝ → Fin k → ℝ → E3} {ρ : ℝ} {g : ℝ → ℝ} {i₀ i₁ : Fin k} {a : ℝ × ℝ → E3}

/-- The parameter of the continued rectangle at the parameter `s` of the shell rectangle,
multiplied by the ratio. -/
theorem mul_shellParam (hρ : ρ ≠ 0) (s : ℝ) :
    ρ * (1 - 1 / ρ + s * (2 / ρ - 1)) = ρ - 1 + s * (2 - ρ) := by
  field_simp

/-- The parameters of the middle of a shell rectangle are sent to the parameters of the
rectangle. -/
theorem shellParam_mem (hρ : 0 < ρ) {s : ℝ} (h0 : 1 - ρ ≤ s * (2 - ρ)) (h1 : s * (2 - ρ) ≤ 1) :
    1 - 1 / ρ + s * (2 / ρ - 1) ∈ Icc (0 : ℝ) 1 := by
  have e := mul_shellParam hρ.ne' s
  constructor
  · by_contra hh
    nlinarith [mul_neg_of_pos_of_neg hρ (not_le.1 hh)]
  · by_contra hh
    nlinarith [mul_lt_mul_of_pos_left (not_le.1 hh) hρ]

/-- The first part of a shell rectangle: the strip swept out by the framed point `i₀`. -/
theorem shellRect_of_lt (hρ : 0 < ρ) {p : ℝ × ℝ} (h : p.1 * (2 - ρ) < 1 - ρ) :
    shellRect P ρ g i₀ i₁ a p =
      homothety (1 - p.1 * (2 - ρ)) (P (g (1 - p.1 * (2 - ρ))) i₀ (-p.2)) := by
  have e := mul_shellParam hρ.ne' p.1
  have hσ : 1 - 1 / ρ + p.1 * (2 / ρ - 1) < 0 := by
    by_contra hh
    nlinarith [mul_nonneg hρ.le (not_lt.1 hh)]
  have e' : ρ * (1 - (1 - 1 / ρ + p.1 * (2 / ρ - 1))) = 1 - p.1 * (2 - ρ) := by
    rw [mul_sub, e]
    ring
  unfold shellRect shellExt
  rw [if_pos hσ, homothety_homothety, e']

/-- The middle part of a shell rectangle: the rectangle made smaller. -/
theorem shellRect_of_mem (hρ : 0 < ρ) {p : ℝ × ℝ} (h0 : 1 - ρ ≤ p.1 * (2 - ρ))
    (h1 : p.1 * (2 - ρ) ≤ 1) :
    shellRect P ρ g i₀ i₁ a p = homothety ρ (a (1 - 1 / ρ + p.1 * (2 / ρ - 1), p.2)) := by
  have hm := shellParam_mem hρ h0 h1
  unfold shellRect shellExt
  rw [if_neg (not_lt.2 hm.1), if_pos hm.2]

/-- The last part of a shell rectangle: the strip swept out by the framed point `i₁`. -/
theorem shellRect_of_gt (hρ : 0 < ρ) {p : ℝ × ℝ} (h : 1 < p.1 * (2 - ρ)) :
    shellRect P ρ g i₀ i₁ a p =
      homothety (ρ - 1 + p.1 * (2 - ρ)) (P (g (ρ - 1 + p.1 * (2 - ρ))) i₁ p.2) := by
  have e := mul_shellParam hρ.ne' p.1
  have hσ1 : ¬ 1 - 1 / ρ + p.1 * (2 / ρ - 1) ≤ 1 := by
    intro hh
    nlinarith [mul_le_mul_of_nonneg_left hh hρ.le]
  have hσ0 : ¬ 1 - 1 / ρ + p.1 * (2 / ρ - 1) < 0 := fun hh => hσ1 (by linarith)
  unfold shellRect shellExt
  rw [if_neg hσ0, if_neg hσ1, homothety_homothety, e]

/-- Near its first end, as far as the rectangle is a cone over its end, a shell rectangle is
the strip swept out by the framed point `i₀`. -/
theorem shellRect_eq_strip_zero (hρ : 0 < ρ) {ε g₀ : ℝ} (hg₀ : ∀ r, r ≤ ρ → g r = g₀)
    (hc₀ : ∀ s ∈ Icc (0 : ℝ) ε, ∀ t ∈ Icc (-1 : ℝ) 1, a (s, t) = coneArc (P g₀ i₀ (-t)) s)
    {p : ℝ × ℝ} (hp : p.2 ∈ Icc (-1 : ℝ) 1) (h : ρ - 1 + p.1 * (2 - ρ) ≤ ρ * ε)
    (h1 : p.1 * (2 - ρ) ≤ 1) :
    shellRect P ρ g i₀ i₁ a p =
      homothety (1 - p.1 * (2 - ρ)) (P (g (1 - p.1 * (2 - ρ))) i₀ (-p.2)) := by
  by_cases hlt : p.1 * (2 - ρ) < 1 - ρ
  · exact shellRect_of_lt hρ hlt
  · have e := mul_shellParam hρ.ne' p.1
    have hm := shellParam_mem hρ (not_lt.1 hlt) h1
    have hσε : 1 - 1 / ρ + p.1 * (2 / ρ - 1) ≤ ε := by
      by_contra hh
      nlinarith [mul_lt_mul_of_pos_left (not_le.1 hh) hρ]
    rw [shellRect_of_mem hρ (not_lt.1 hlt) h1, hc₀ _ ⟨hm.1, hσε⟩ _ hp, coneArc_eq_homothety,
      homothety_homothety, hg₀ (1 - p.1 * (2 - ρ)) (by linarith [not_lt.1 hlt])]
    congr 1
    rw [mul_sub, e]
    ring

/-- Near its last end, as far as the rectangle is a cone over its end, a shell rectangle is
the strip swept out by the framed point `i₁`. -/
theorem shellRect_eq_strip_one (hρ : 0 < ρ) {ε g₀ : ℝ} (hg₀ : ∀ r, r ≤ ρ → g r = g₀)
    (hc₁ : ∀ s ∈ Icc (0 : ℝ) ε, ∀ t ∈ Icc (-1 : ℝ) 1, a (1 - s, t) = coneArc (P g₀ i₁ t) s)
    {p : ℝ × ℝ} (hp : p.2 ∈ Icc (-1 : ℝ) 1) (h0 : 1 - ρ ≤ p.1 * (2 - ρ))
    (h : ρ * (1 - ε) ≤ ρ - 1 + p.1 * (2 - ρ)) :
    shellRect P ρ g i₀ i₁ a p =
      homothety (ρ - 1 + p.1 * (2 - ρ)) (P (g (ρ - 1 + p.1 * (2 - ρ))) i₁ p.2) := by
  by_cases hgt : 1 < p.1 * (2 - ρ)
  · exact shellRect_of_gt hρ hgt
  · have e := mul_shellParam hρ.ne' p.1
    have hm := shellParam_mem hρ h0 (not_lt.1 hgt)
    have hσε : 1 - ε ≤ 1 - 1 / ρ + p.1 * (2 / ρ - 1) := by
      by_contra hh
      nlinarith [mul_lt_mul_of_pos_left (not_le.1 hh) hρ]
    have e2 := hc₁ (1 - (1 - 1 / ρ + p.1 * (2 / ρ - 1))) ⟨by linarith [hm.2], by linarith⟩ _ hp
    rw [sub_sub_cancel] at e2
    rw [shellRect_of_mem hρ h0 (not_lt.1 hgt), e2, coneArc_eq_homothety, sub_sub_cancel,
      homothety_homothety, e, hg₀ (ρ - 1 + p.1 * (2 - ρ)) (by linarith [not_lt.1 hgt])]

end Zones

/-! ## The shell of a coned link -/

/-- The hypotheses of the shell construction: a motion `P` of the framed points, a time function
`g` from the time `g₀` at the radius `ρ` to the time `g₁` at the radius `1`, and a relative link
for the framed points at the time `g₀`, with annuli `b` and rectangles `a` that are cones over
their ends to the depth `ε`, the rectangle `a j` running from the framed point `i₀ j` to the
framed point `i₁ j`. -/
structure IsShellData {k : ℕ} (P : ℝ → Fin k → ℝ → E3) (ρ κ : ℝ) (g : ℝ → ℝ) (g₀ g₁ ε : ℝ)
    {n m : ℕ} (b : Fin n → ℝ × ℝ → E3) (a : Fin m → ℝ × ℝ → E3) (i₀ i₁ : Fin m → Fin k) :
    Prop where
  /-- The framed points move on the lateral surface. -/
  motion : IsMotion P
  /-- The time function of the shell. -/
  time : IsShellTime ρ κ g g₀ g₁
  /-- The depth of the cones is positive. -/
  depth : 0 < ε
  /-- The annuli and the rectangles parametrise a relative link. -/
  param : IsRelLinkParam 𝓘(ℝ, E3) cyl (P g₀) b a
  /-- The rectangles are cones over their ends. -/
  coned : IsConed ε a
  /-- The rectangle `a j` starts at the framed point `i₀ j`. -/
  start : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1, a j (0, t) = P g₀ (i₀ j) (-t)
  /-- The rectangle `a j` ends at the framed point `i₁ j`. -/
  finish : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1, a j (1, t) = P g₀ (i₁ j) t

/-- The rectangles of a relative link start and end at framed points. -/
theorem exists_isShellData {k : ℕ} {P : ℝ → Fin k → ℝ → E3} (hP : IsMotion P) {ρ κ g₀ g₁ : ℝ}
    {g : ℝ → ℝ} (hg : IsShellTime ρ κ g g₀ g₁) {ε : ℝ} (hε : 0 < ε) {n m : ℕ}
    {b : Fin n → ℝ × ℝ → E3} {a : Fin m → ℝ × ℝ → E3}
    (hba : IsRelLinkParam 𝓘(ℝ, E3) cyl (P g₀) b a) (hc : IsConed ε a) :
    ∃ i₀ i₁ : Fin m → Fin k, IsShellData P ρ κ g g₀ g₁ ε b a i₀ i₁ := by
  choose i₀ i₁ hi using hba.2.2.2.2.2.2.2.1
  exact ⟨i₀, i₁, hP, hg, hε, hba, hc, fun j t ht => (hi j t ht).1, fun j t ht => (hi j t ht).2⟩

namespace IsShellData

variable {k : ℕ} {P : ℝ → Fin k → ℝ → E3} {ρ κ : ℝ} {g : ℝ → ℝ} {g₀ g₁ ε : ℝ} {n m : ℕ}
  {b : Fin n → ℝ × ℝ → E3} {a : Fin m → ℝ × ℝ → E3} {i₀ i₁ : Fin m → Fin k}

section

variable (h : IsShellData P ρ κ g g₀ g₁ ε b a i₀ i₁)
include h

/-- The ratio of a shell is positive. -/
theorem ratio_pos : 0 < ρ := h.time.radius.1

/-- The ratio of a shell is less than `1`. -/
theorem ratio_lt_one : ρ < 1 := by
  have := h.time.radius
  linarith

/-- The time function of a shell is `g₀` up to the radius `ρ`. -/
theorem time_of_le {r : ℝ} (hr : r ≤ ρ) : g r = g₀ :=
  h.time.inner r (by have := h.time.radius; linarith)

/-- The time function of a shell is `g₁` at the radius `1`. -/
theorem time_one : g 1 = g₁ :=
  h.time.outer 1 (by have := h.time.radius; linarith)

/-- The time at the inner radius of a shell is a time of the motion. -/
theorem time_zero_mem : g₀ ∈ Icc (0 : ℝ) 1 :=
  h.time_of_le le_rfl ▸ h.time.mem ρ

/-- The time at the outer radius of a shell is a time of the motion. -/
theorem time_one_mem : g₁ ∈ Icc (0 : ℝ) 1 :=
  h.time_one ▸ h.time.mem 1

/-- Near its first end a rectangle is the cone over the framed point it starts at. -/
theorem coned_zero (j : Fin m) : ∀ s ∈ Icc (0 : ℝ) ε, ∀ t ∈ Icc (-1 : ℝ) 1,
    a j (s, t) = coneArc (P g₀ (i₀ j) (-t)) s := fun s hs t ht => by
  rw [(h.coned j s hs t ht).1, h.start j t ht]

/-- Near its last end a rectangle is the cone over the framed point it ends at. -/
theorem coned_one (j : Fin m) : ∀ s ∈ Icc (0 : ℝ) ε, ∀ t ∈ Icc (-1 : ℝ) 1,
    a j (1 - s, t) = coneArc (P g₀ (i₁ j) t) s := fun s hs t ht => by
  rw [(h.coned j s hs t ht).2, h.finish j t ht]

/-- Different rectangles start at different framed points. -/
theorem start_injective : Function.Injective i₀ := by
  intro j j' e
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hp : ((0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨⟨le_rfl, zero_le_one⟩, h0⟩
  have e2 : a j (0, 0) = a j' (0, 0) := by rw [h.start j 0 h0, h.start j' 0 h0, e]
  exact (h.param.2.2.2.2.1 j j' _ hp _ hp e2).1

/-- Different rectangles end at different framed points. -/
theorem finish_injective : Function.Injective i₁ := by
  intro j j' e
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hp : ((1 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨⟨zero_le_one, le_rfl⟩, h0⟩
  have e2 : a j (1, 0) = a j' (1, 0) := by rw [h.finish j 0 h0, h.finish j' 0 h0, e]
  exact (h.param.2.2.2.2.1 j j' _ hp _ hp e2).1

/-- No rectangle starts at a framed point at which a rectangle ends. -/
theorem start_ne_finish (j j' : Fin m) : i₀ j ≠ i₁ j' := by
  intro e
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hp0 : ((0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨⟨le_rfl, zero_le_one⟩, h0⟩
  have hp1 : ((1 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨⟨zero_le_one, le_rfl⟩, h0⟩
  have e2 : a j (0, 0) = a j' (1, 0) := by rw [h.start j 0 h0, h.finish j' 0 h0, e, neg_zero]
  exact zero_ne_one (congrArg Prod.fst (h.param.2.2.2.2.1 j j' _ hp0 _ hp1 e2).2)

/-- The rectangles are smooth. -/
theorem contDiffOn_rect (j : Fin m) :
    ContDiffOn ℝ ∞ (a j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
  contMDiffOn_iff_contDiffOn.1 (h.param.2.2.1 j)

/-- The rectangles are immersed. -/
theorem injective_fderivWithin_rect (j : Fin m) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    Function.Injective (fderivWithin ℝ (a j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p) := by
  have h1 := h.param.2.2.2.1 j p hp
  rwa [mfderivWithin_eq_fderivWithin] at h1

/-- The points of the rectangles lie in the cylinder. -/
theorem rect_mem_cyl (j : Fin m) {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    a j p ∈ cyl :=
  (h.param.2.2.2.2.2.2.1 j p hp).1

/-- A point of a strip of the shell is not a point of the link made smaller. -/
theorem strip_ne_of_mem_cyl {r τ : ℝ} (hr : ρ < r) (hτ : τ ∈ Icc (-1 : ℝ) 1) (i : Fin k)
    {x : E3} (hx : x ∈ cyl) : homothety r (P (g r) i τ) ≠ homothety ρ x := by
  intro e
  have h1 := h.motion.homothety_sq_add_sq (h.time.mem r) i hτ r
  rw [e, homothety_radius] at h1
  have h2 : ρ ^ 2 < r ^ 2 := by nlinarith [h.ratio_pos]
  nlinarith [hx.1, sq_nonneg ρ, h.ratio_pos]

/-- Two points of strips of the shell are equal only if they lie at the same radius, on the
strip of the same framed point, at the same parameter. -/
theorem strip_eq_strip {r r' τ τ' : ℝ} (hr : 0 < r) (hr' : 0 < r') (hτ : τ ∈ Icc (-1 : ℝ) 1)
    (hτ' : τ' ∈ Icc (-1 : ℝ) 1) {i i' : Fin k}
    (e : homothety r (P (g r) i τ) = homothety r' (P (g r') i' τ')) :
    r = r' ∧ i = i' ∧ τ = τ' := by
  have h1 := h.motion.homothety_sq_add_sq (h.time.mem r) i hτ r
  rw [e, h.motion.homothety_sq_add_sq (h.time.mem r') i' hτ' r'] at h1
  have hrr : r = r' := by nlinarith
  subst hrr
  have h2 := h.motion.eq_of_eq (h.time.mem r) hτ hτ' (homothety_injective hr.ne' e)
  exact ⟨rfl, h2⟩

/-- **The shell rectangles are embedded and pairwise disjoint.** -/
theorem shellRect_injective {j j' : Fin m} {p p' : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (hp' : p' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
    (e : shellRect P ρ g (i₀ j) (i₁ j) (a j) p = shellRect P ρ g (i₀ j') (i₁ j') (a j') p') :
    j = j' ∧ p = p' := by
  have hρ := h.ratio_pos
  have hρ1 := h.ratio_lt_one
  have hn : -p.2 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩
  have hn' : -p'.2 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hp'.2.2], by linarith [hp'.2.1]⟩
  rcases lt_or_ge (p.1 * (2 - ρ)) (1 - ρ) with hz | hz
  · -- the first point lies on the first strip
    rw [shellRect_of_lt hρ hz] at e
    rcases lt_or_ge (p'.1 * (2 - ρ)) (1 - ρ) with hz' | hz'
    · rw [shellRect_of_lt hρ hz'] at e
      obtain ⟨e1, e2, e3⟩ := h.strip_eq_strip (by linarith) (by linarith) hn hn' e
      refine ⟨h.start_injective e2, Prod.ext ?_ (neg_injective e3)⟩
      have : p.1 * (2 - ρ) = p'.1 * (2 - ρ) := by linarith
      exact mul_right_cancel₀ (by linarith : (2 - ρ) ≠ 0) this
    rcases le_or_gt (p'.1 * (2 - ρ)) 1 with hy' | hy'
    · rw [shellRect_of_mem hρ hz' hy'] at e
      exact absurd e (h.strip_ne_of_mem_cyl (by linarith) hn _
        (h.rect_mem_cyl j' ⟨shellParam_mem hρ hz' hy', hp'.2⟩))
    · rw [shellRect_of_gt hρ hy'] at e
      obtain ⟨-, e2, -⟩ := h.strip_eq_strip (by linarith) (by linarith) hn hp'.2 e
      exact absurd e2 (h.start_ne_finish j j')
  rcases le_or_gt (p.1 * (2 - ρ)) 1 with hy | hy
  · -- the first point lies in the middle
    rw [shellRect_of_mem hρ hz hy] at e
    rcases lt_or_ge (p'.1 * (2 - ρ)) (1 - ρ) with hz' | hz'
    · rw [shellRect_of_lt hρ hz'] at e
      exact absurd e.symm (h.strip_ne_of_mem_cyl (by linarith) hn' _
        (h.rect_mem_cyl j ⟨shellParam_mem hρ hz hy, hp.2⟩))
    rcases le_or_gt (p'.1 * (2 - ρ)) 1 with hy' | hy'
    · rw [shellRect_of_mem hρ hz' hy'] at e
      obtain ⟨e1, e2⟩ := h.param.2.2.2.2.1 j j' (1 - 1 / ρ + p.1 * (2 / ρ - 1), p.2)
        ⟨shellParam_mem hρ hz hy, hp.2⟩ (1 - 1 / ρ + p'.1 * (2 / ρ - 1), p'.2)
        ⟨shellParam_mem hρ hz' hy', hp'.2⟩ (homothety_injective hρ.ne' e)
      rw [Prod.mk.injEq] at e2
      refine ⟨e1, Prod.ext ?_ e2.2⟩
      have hw : (2 / ρ - 1) ≠ 0 := by
        have : 2 < 2 / ρ := by rw [lt_div_iff₀ hρ]; linarith
        linarith
      have : p.1 * (2 / ρ - 1) = p'.1 * (2 / ρ - 1) := by linarith [e2.1]
      exact mul_right_cancel₀ hw this
    · rw [shellRect_of_gt hρ hy'] at e
      exact absurd e.symm (h.strip_ne_of_mem_cyl (by linarith) hp'.2 _
        (h.rect_mem_cyl j ⟨shellParam_mem hρ hz hy, hp.2⟩))
  · -- the first point lies on the last strip
    rw [shellRect_of_gt hρ hy] at e
    rcases lt_or_ge (p'.1 * (2 - ρ)) (1 - ρ) with hz' | hz'
    · rw [shellRect_of_lt hρ hz'] at e
      obtain ⟨-, e2, -⟩ := h.strip_eq_strip (by linarith) (by linarith) hp.2 hn' e
      exact absurd e2.symm (h.start_ne_finish j' j)
    rcases le_or_gt (p'.1 * (2 - ρ)) 1 with hy' | hy'
    · rw [shellRect_of_mem hρ hz' hy'] at e
      exact absurd e (h.strip_ne_of_mem_cyl (by linarith) hp.2 _
        (h.rect_mem_cyl j' ⟨shellParam_mem hρ hz' hy', hp'.2⟩))
    · rw [shellRect_of_gt hρ hy'] at e
      obtain ⟨e1, e2, e3⟩ := h.strip_eq_strip (by linarith) (by linarith) hp.2 hp'.2 e
      refine ⟨h.finish_injective e2, Prod.ext ?_ e3⟩
      have : p.1 * (2 - ρ) = p'.1 * (2 - ρ) := by linarith
      exact mul_right_cancel₀ (by linarith : (2 - ρ) ≠ 0) this

end

end IsShellData

section ShellSmooth

variable {k : ℕ} {P : ℝ → Fin k → ℝ → E3} {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- **The shell rectangle is smooth**, jointly in a parameter `q` on which the time function and
the rectangle depend smoothly, as soon as the rectangle is a cone over its two ends, the framed
points `i₀` and `i₁` at the time `g₀`, to a depth `ε`, and the time function is `g₀` up to the
radius `ρ`. -/
theorem contDiffOn_shellRect (hP : IsMotion P) {ρ ε g₀ : ℝ} (hρ : 0 < ρ) (hε : 0 < ε)
    {g : Q → ℝ → ℝ} (hg : ContDiff ℝ ∞ fun x : Q × ℝ => g x.1 x.2)
    (hg₀ : ∀ q r, r ≤ ρ → g q r = g₀) {i₀ i₁ : Fin k} {a : Q → ℝ × ℝ → E3}
    (ha : ContDiffOn ℝ ∞ (fun x : Q × ℝ × ℝ => a x.1 x.2) (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)))
    (hc₀ : ∀ q, ∀ s ∈ Icc (0 : ℝ) ε, ∀ t ∈ Icc (-1 : ℝ) 1,
      a q (s, t) = coneArc (P g₀ i₀ (-t)) s)
    (hc₁ : ∀ q, ∀ s ∈ Icc (0 : ℝ) ε, ∀ t ∈ Icc (-1 : ℝ) 1,
      a q (1 - s, t) = coneArc (P g₀ i₁ t) s) :
    ContDiffOn ℝ ∞ (fun x : Q × ℝ × ℝ => shellRect P ρ (g x.1) i₀ i₁ (a x.1) x.2)
      (univ ×ˢ (univ ×ˢ Icc (-1) 1)) := by
  have h1 : ContDiff ℝ ∞ fun x : Q × ℝ × ℝ =>
      ((x.1, 1 - 1 / ρ + x.2.1 * (2 / ρ - 1), x.2.2) : Q × ℝ × ℝ) :=
    contDiff_fst.prodMk (((contDiff_const.add
      ((contDiff_fst.comp contDiff_snd).mul contDiff_const))).prodMk
        (contDiff_snd.comp contDiff_snd))
  have h2 : ContDiffOn ℝ ∞ (fun x : Q × ℝ × ℝ => shellExt P ρ (g x.1) i₀ i₁ (a x.1)
      (1 - 1 / ρ + x.2.1 * (2 / ρ - 1), x.2.2)) (univ ×ˢ (univ ×ˢ Icc (-1) 1)) :=
    (contDiffOn_shellExt hP hρ hε hg hg₀ ha hc₀ hc₁).comp h1.contDiffOn
      fun x hx => ⟨mem_univ _, mem_univ _, hx.2.2⟩
  exact (contDiff_homothety ρ).comp_contDiffOn h2

end ShellSmooth

namespace IsShellData

variable {k : ℕ} {P : ℝ → Fin k → ℝ → E3} {ρ κ : ℝ} {g : ℝ → ℝ} {g₀ g₁ ε : ℝ} {n m : ℕ}
  {b : Fin n → ℝ × ℝ → E3} {a : Fin m → ℝ × ℝ → E3} {i₀ i₁ : Fin m → Fin k}

section

variable (h : IsShellData P ρ κ g g₀ g₁ ε b a i₀ i₁)
include h

/-- The shell rectangles are smooth. -/
theorem contDiffOn_shellRect (j : Fin m) :
    ContDiffOn ℝ ∞ (shellRect P ρ g (i₀ j) (i₁ j) (a j)) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  have hg : ContDiff ℝ ∞ fun x : ℝ × ℝ => (fun _ : ℝ => g) x.1 x.2 :=
    h.time.contDiff.comp contDiff_snd
  have ha : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ × ℝ => (fun _ : ℝ => a j) x.1 x.2)
      (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)) :=
    (h.contDiffOn_rect j).comp contDiff_snd.contDiffOn fun x hx => hx.2
  have h1 := RelKauffmanCylinder.contDiffOn_shellRect h.motion h.ratio_pos h.depth hg
    (fun _ r hr => h.time_of_le hr) ha (fun _ => h.coned_zero j) (fun _ => h.coned_one j)
  have h1' : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ × ℝ => shellRect P ρ g (i₀ j) (i₁ j) (a j) x.2)
      (univ ×ˢ (univ ×ˢ Icc (-1) 1)) := h1
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (((0 : ℝ), p) : ℝ × ℝ × ℝ) :=
    contDiff_const.prodMk contDiff_id
  have hmaps : MapsTo (fun p : ℝ × ℝ => (((0 : ℝ), p) : ℝ × ℝ × ℝ))
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (univ ×ˢ (univ ×ˢ Icc (-1) 1)) :=
    fun p hp => ⟨mem_univ _, mem_univ _, hp.2⟩
  have h3 : ContDiffOn ℝ ∞ ((fun x : ℝ × ℝ × ℝ => shellRect P ρ g (i₀ j) (i₁ j) (a j) x.2) ∘
      (fun p : ℝ × ℝ => (((0 : ℝ), p) : ℝ × ℝ × ℝ)))
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := ContDiffOn.comp h1' h2.contDiffOn hmaps
  exact h3

/-- **The shell rectangles are immersed.** -/
theorem injective_fderivWithin_shellRect (j : Fin m) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    Function.Injective (fderivWithin ℝ (shellRect P ρ g (i₀ j) (i₁ j) (a j))
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p) := by
  have hρ := h.ratio_pos
  have hρ1 := h.ratio_lt_one
  set ε' : ℝ := min ε (1 / 2) with hε'
  have hε'0 : 0 < ε' := lt_min h.depth (by norm_num)
  have hε'1 : ε' ≤ 1 / 2 := min_le_right _ _
  have hε'ε : ε' ≤ ε := min_le_left _ _
  have hcx : Continuous fun q : ℝ × ℝ => ρ - 1 + q.1 * (2 - ρ) := by fun_prop
  rcases lt_or_ge (ρ - 1 + p.1 * (2 - ρ)) (ρ * ε') with hA | hA
  · -- near the first end
    have hloc : ∀ q : ℝ × ℝ, q.2 ∈ Icc (-1 : ℝ) 1 → ρ - 1 + q.1 * (2 - ρ) < ρ * ε' →
        shellRect P ρ g (i₀ j) (i₁ j) (a j) q =
          homothety (1 + -(2 - ρ) * q.1) (P (g (1 + -(2 - ρ) * q.1)) (i₀ j) (-1 * q.2)) := by
      intro q hq hq'
      have e1 : 1 + -(2 - ρ) * q.1 = 1 - q.1 * (2 - ρ) := by ring
      have e2 : -1 * q.2 = -q.2 := by ring
      rw [e1, e2]
      exact shellRect_eq_strip_zero hρ (fun r => h.time_of_le) (h.coned_zero j) hq
        (by nlinarith) (by nlinarith)
    have heq : shellRect P ρ g (i₀ j) (i₁ j) (a j) =ᶠ[𝓝[Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1] p]
        fun q => homothety (1 + -(2 - ρ) * q.1) (P (g (1 + -(2 - ρ) * q.1)) (i₀ j) (-1 * q.2)) :=
      Filter.mem_of_superset (inter_mem_nhdsWithin _
        ((isOpen_lt hcx continuous_const).mem_nhds (show ρ - 1 + p.1 * (2 - ρ) < ρ * ε' from hA)))
        fun q hq => hloc q hq.1.2 hq.2
    rw [heq.fderivWithin_eq (hloc p hp.2 hA)]
    exact injective_fderivWithin_strip h.motion h.time.contDiff h.time.mem (i₀ j)
      (by linarith : -(2 - ρ) ≠ 0) (Or.inr rfl) hp (by nlinarith)
  rcases lt_or_ge (ρ * (1 - ε')) (ρ - 1 + p.1 * (2 - ρ)) with hC | hC
  · -- near the last end
    have hloc : ∀ q : ℝ × ℝ, q.2 ∈ Icc (-1 : ℝ) 1 → ρ * (1 - ε') < ρ - 1 + q.1 * (2 - ρ) →
        shellRect P ρ g (i₀ j) (i₁ j) (a j) q =
          homothety (ρ - 1 + (2 - ρ) * q.1) (P (g (ρ - 1 + (2 - ρ) * q.1)) (i₁ j) (1 * q.2)) := by
      intro q hq hq'
      have e1 : ρ - 1 + (2 - ρ) * q.1 = ρ - 1 + q.1 * (2 - ρ) := by ring
      rw [e1, one_mul]
      exact shellRect_eq_strip_one hρ (fun r => h.time_of_le) (h.coned_one j) hq
        (by nlinarith) (by nlinarith)
    have heq : shellRect P ρ g (i₀ j) (i₁ j) (a j) =ᶠ[𝓝[Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1] p]
        fun q => homothety (ρ - 1 + (2 - ρ) * q.1)
          (P (g (ρ - 1 + (2 - ρ) * q.1)) (i₁ j) (1 * q.2)) :=
      Filter.mem_of_superset (inter_mem_nhdsWithin _
        ((isOpen_lt continuous_const hcx).mem_nhds
          (show ρ * (1 - ε') < ρ - 1 + p.1 * (2 - ρ) from hC)))
        fun q hq => hloc q hq.1.2 hq.2
    rw [heq.fderivWithin_eq (hloc p hp.2 hC)]
    exact injective_fderivWithin_strip h.motion h.time.contDiff h.time.mem (i₁ j)
      (by linarith : (2 - ρ) ≠ 0) (Or.inl rfl) hp (by nlinarith)
  · -- in the middle
    have hloc : ∀ q : ℝ × ℝ, 0 < ρ - 1 + q.1 * (2 - ρ) → ρ - 1 + q.1 * (2 - ρ) < ρ →
        shellRect P ρ g (i₀ j) (i₁ j) (a j) q =
          homothety ρ (a j (1 - 1 / ρ + q.1 * (2 / ρ - 1), q.2)) :=
      fun q hq hq' => shellRect_of_mem hρ (by linarith) (by linarith)
    have h0 : 0 < ρ - 1 + p.1 * (2 - ρ) := by nlinarith
    have h1 : ρ - 1 + p.1 * (2 - ρ) < ρ := by nlinarith
    have heq : shellRect P ρ g (i₀ j) (i₁ j) (a j) =ᶠ[𝓝[Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1] p]
        fun q => homothety ρ (a j (1 - 1 / ρ + q.1 * (2 / ρ - 1), q.2)) :=
      Filter.mem_of_superset (inter_mem_nhdsWithin _
        (((isOpen_lt continuous_const hcx).inter (isOpen_lt hcx continuous_const)).mem_nhds
          (show 0 < ρ - 1 + p.1 * (2 - ρ) ∧ ρ - 1 + p.1 * (2 - ρ) < ρ from ⟨h0, h1⟩)))
        fun q hq => hloc q hq.2.1 hq.2.2
    rw [heq.fderivWithin_eq (hloc p h0 h1)]
    have e := mul_shellParam hρ.ne' p.1
    have hw : (2 / ρ - 1) ≠ 0 := by
      have : 2 < 2 / ρ := by rw [lt_div_iff₀ hρ]; linarith
      linarith
    refine injective_fderivWithin_middle (h.contDiffOn_rect j)
      (fun q hq => h.injective_fderivWithin_rect j hq) hρ.ne' hw hp ?_ ?_
    · by_contra hh
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hρ.le (not_lt.1 hh)]
    · by_contra hh
      nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 hh) hρ.le]

/-- The points of the shell rectangles lie in the cylinder, and on its boundary exactly at the
two ends of the rectangles. -/
theorem shellRect_mem (j : Fin m) {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    shellRect P ρ g (i₀ j) (i₁ j) (a j) p ∈ cyl ∧
      (shellRect P ρ g (i₀ j) (i₁ j) (a j) p ∈ regionBoundary 𝓘(ℝ, E3) cyl ↔
        p.1 = 0 ∨ p.1 = 1) := by
  have hρ := h.ratio_pos
  have hρ1 := h.ratio_lt_one
  have hn : -p.2 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩
  have hs0 : 0 ≤ p.1 := hp.1.1
  have hs1 : p.1 ≤ 1 := hp.1.2
  rcases lt_or_ge (p.1 * (2 - ρ)) (1 - ρ) with hz | hz
  · rw [shellRect_of_lt hρ hz]
    have hx0 : 0 ≤ p.1 * (2 - ρ) := mul_nonneg hs0 (by linarith)
    refine ⟨homothety_mem_cyl (by linarith) (by linarith) (h.motion.mem_cyl (h.time.mem _) _ hn),
      fun hb => ?_, ?_⟩
    · left
      by_contra hne
      have hx : 0 < p.1 * (2 - ρ) := mul_pos (lt_of_le_of_ne hs0 (Ne.symm hne)) (by linarith)
      exact notMem_regionBoundary_of_mem_interior (homothety_mem_interior_cyl (by linarith)
        (by linarith) (h.motion.mem_cyl (h.time.mem _) _ hn)) hb
    · rintro (h0 | h1)
      · rw [h0, zero_mul, sub_zero, homothety_one, h.time_one]
        exact (h.motion.framed g₁ h.time_one_mem).2.2.2 _ _ hn
      · rw [h1, one_mul] at hz
        linarith
  rcases le_or_gt (p.1 * (2 - ρ)) 1 with hy | hy
  · rw [shellRect_of_mem hρ hz hy]
    have hint := homothety_mem_interior_cyl hρ.le hρ1 (h.rect_mem_cyl j
      (p := (1 - 1 / ρ + p.1 * (2 / ρ - 1), p.2)) ⟨shellParam_mem hρ hz hy, hp.2⟩)
    refine ⟨interior_subset hint,
      fun hb => absurd hb (notMem_regionBoundary_of_mem_interior hint), ?_⟩
    rintro (h0 | h1)
    · rw [h0, zero_mul] at hz
      linarith
    · rw [h1, one_mul] at hy
      linarith
  · rw [shellRect_of_gt hρ hy]
    have hx1 : p.1 * (2 - ρ) ≤ 2 - ρ := by nlinarith
    refine ⟨homothety_mem_cyl (by linarith) (by linarith)
      (h.motion.mem_cyl (h.time.mem _) _ hp.2), fun hb => ?_, ?_⟩
    · right
      by_contra hne
      have hx : p.1 * (2 - ρ) < 2 - ρ := by
        have : p.1 < 1 := lt_of_le_of_ne hs1 hne
        nlinarith
      exact notMem_regionBoundary_of_mem_interior (homothety_mem_interior_cyl (by linarith)
        (by linarith) (h.motion.mem_cyl (h.time.mem _) _ hp.2)) hb
    · rintro (h0 | h1)
      · rw [h0, zero_mul] at hy
        linarith
      · have e1 : ρ - 1 + p.1 * (2 - ρ) = 1 := by rw [h1]; ring
        rw [e1, homothety_one, h.time_one]
        exact (h.motion.framed g₁ h.time_one_mem).2.2.2 _ _ hp.2

/-- The first end of a shell rectangle is the framed point `i₀ j` at the end of the motion. -/
theorem shellRect_zero (j : Fin m) (t : ℝ) :
    shellRect P ρ g (i₀ j) (i₁ j) (a j) (0, t) = P g₁ (i₀ j) (-t) := by
  have hρ1 := h.ratio_lt_one
  rw [shellRect_of_lt h.ratio_pos (by simpa using hρ1)]
  simp only [zero_mul, sub_zero]
  rw [homothety_one, h.time_one]

/-- The last end of a shell rectangle is the framed point `i₁ j` at the end of the motion. -/
theorem shellRect_one (j : Fin m) (t : ℝ) :
    shellRect P ρ g (i₀ j) (i₁ j) (a j) (1, t) = P g₁ (i₁ j) t := by
  have hρ1 := h.ratio_lt_one
  rw [shellRect_of_gt h.ratio_pos (by simp only [one_mul]; linarith)]
  have e1 : ρ - 1 + (1 : ℝ) * (2 - ρ) = 1 := by ring
  simp only [e1]
  rw [homothety_one, h.time_one]

end

end IsShellData

namespace IsShellData

variable {k : ℕ} {P : ℝ → Fin k → ℝ → E3} {ρ κ : ℝ} {g : ℝ → ℝ} {g₀ g₁ ε : ℝ} {n m : ℕ}
  {b : Fin n → ℝ × ℝ → E3} {a : Fin m → ℝ × ℝ → E3} {i₀ i₁ : Fin m → Fin k}

section

variable (h : IsShellData P ρ κ g g₀ g₁ ε b a i₀ i₁)
include h

/-- **The shell of a coned relative link is a relative link** for the framed points at the end
of the motion: the annuli made smaller by the homothety of ratio `ρ` and the shell rectangles
parametrise a relative link. -/
theorem isRelLinkParam_shell :
    IsRelLinkParam 𝓘(ℝ, E3) cyl (P g₁) (fun i p => homothety ρ (b i p))
      (fun j => shellRect P ρ g (i₀ j) (i₁ j) (a j)) := by
  have hρ := h.ratio_pos
  have hρ1 := h.ratio_lt_one
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hn0 : (-0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by rw [neg_zero]; exact h0
  obtain ⟨hb, hbint, -, -, -, hba, -, -, hall⟩ := h.param
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine hb.comp_of_injOn (contDiff_homothety ρ).contMDiff
      (homothety_injective hρ.ne').injOn (fun x _ => ?_)
      (fun x _ => BoundarylessManifold.isInteriorPoint)
    exact injective_mfderiv_of_leftInverse (g := homothety ρ⁻¹)
      ((contDiff_homothety ρ).contMDiff.mdifferentiableAt (by simp))
      ((contDiff_homothety ρ⁻¹).contMDiff.mdifferentiableAt (by simp))
      (fun y => by rw [homothety_homothety, inv_mul_cancel₀ hρ.ne', homothety_one])
  · exact fun i s t ht =>
      homothety_mem_interior_cyl hρ.le hρ1 (interior_subset (hbint i s t ht))
  · exact fun j => contMDiffOn_iff_contDiffOn.2 (h.contDiffOn_shellRect j)
  · intro j p hp
    rw [mfderivWithin_eq_fderivWithin]
    exact h.injective_fderivWithin_shellRect j hp
  · exact fun j j' p hp p' hp' e => h.shellRect_injective hp hp' e
  · intro i j s t ht p hp e
    replace e : homothety ρ (b i (s, t)) = shellRect P ρ g (i₀ j) (i₁ j) (a j) p := e
    have hbc : b i (s, t) ∈ cyl := interior_subset (hbint i s t ht)
    have hn : -p.2 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩
    rcases lt_or_ge (p.1 * (2 - ρ)) (1 - ρ) with hz | hz
    · rw [shellRect_of_lt hρ hz] at e
      exact h.strip_ne_of_mem_cyl (by linarith) hn _ hbc e.symm
    rcases le_or_gt (p.1 * (2 - ρ)) 1 with hy | hy
    · rw [shellRect_of_mem hρ hz hy] at e
      exact hba i j s t ht (1 - 1 / ρ + p.1 * (2 / ρ - 1), p.2)
        ⟨shellParam_mem hρ hz hy, hp.2⟩ (homothety_injective hρ.ne' e)
    · rw [shellRect_of_gt hρ hy] at e
      exact h.strip_ne_of_mem_cyl (by linarith) hp.2 _ hbc e.symm
  · exact fun j p hp => h.shellRect_mem j hp
  · exact fun j => ⟨i₀ j, i₁ j, fun t _ => ⟨h.shellRect_zero j t, h.shellRect_one j t⟩⟩
  · intro i
    obtain ⟨j, hj | hj⟩ := hall i
    · refine ⟨j, Or.inl ?_⟩
      show shellRect P ρ g (i₀ j) (i₁ j) (a j) (0, 0) = P g₁ i 0
      rw [h.start j 0 h0] at hj
      have e := (h.motion.eq_of_eq h.time_zero_mem hn0 h0 hj).1
      rw [h.shellRect_zero, e, neg_zero]
    · refine ⟨j, Or.inr ?_⟩
      show shellRect P ρ g (i₀ j) (i₁ j) (a j) (1, 0) = P g₁ i 0
      rw [h.finish j 0 h0] at hj
      have e := (h.motion.eq_of_eq h.time_zero_mem h0 h0 hj).1
      rw [h.shellRect_one, e]

/-- **The shell rectangles and the annuli made smaller sweep out the shell** of the link. -/
theorem bandSet_union_arcSet_shell :
    bandSet (fun i p => homothety ρ (b i p)) ∪
        arcSet (fun j => shellRect P ρ g (i₀ j) (i₁ j) (a j)) =
      shellSet P ρ g (bandSet b ∪ arcSet a) := by
  have hρ := h.ratio_pos
  have hρ1 := h.ratio_lt_one
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hn0 : (-0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by rw [neg_zero]; exact h0
  have hall := h.param.2.2.2.2.2.2.2.2
  have key : ∀ (j : Fin m) (σ t : ℝ), 0 ≤ σ → σ ≤ 1 → |t| ≤ 1 →
      homothety ρ (a j (σ, t)) ∈ arcSet (fun j => shellRect P ρ g (i₀ j) (i₁ j) (a j)) := by
    intro j σ t hσ0 hσ1 ht
    have hs : (ρ * σ + 1 - ρ) / (2 - ρ) * (2 - ρ) = ρ * σ + 1 - ρ :=
      div_mul_cancel₀ _ (by linarith)
    have hσ : 1 - 1 / ρ + (ρ * σ + 1 - ρ) / (2 - ρ) * (2 / ρ - 1) = σ := by
      have e := mul_shellParam hρ.ne' ((ρ * σ + 1 - ρ) / (2 - ρ))
      rw [hs] at e
      exact mul_left_cancel₀ hρ.ne' (by rw [e]; ring)
    have hm : ρ * σ ≤ ρ := by nlinarith
    have hm0 : 0 ≤ ρ * σ := mul_nonneg hρ.le hσ0
    refine ⟨j, (ρ * σ + 1 - ρ) / (2 - ρ), t, div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).2 (by linarith), ht, ?_⟩
    show shellRect P ρ g (i₀ j) (i₁ j) (a j) ((ρ * σ + 1 - ρ) / (2 - ρ), t) = _
    rw [shellRect_of_mem hρ (by rw [hs]; linarith) (by rw [hs]; linarith), hσ]
  ext x
  constructor
  · rintro (⟨i, s, t, ht, rfl⟩ | ⟨j, s, t, hs0, hs1, ht, rfl⟩)
    · exact Or.inl ⟨b i (s, t), Or.inl ⟨i, s, t, ht, rfl⟩, rfl⟩
    · have ht' : t ∈ Icc (-1 : ℝ) 1 := abs_le.1 ht
      have hn : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht'.2], by linarith [ht'.1]⟩
      show shellRect P ρ g (i₀ j) (i₁ j) (a j) (s, t) ∈ _
      rcases lt_or_ge (s * (2 - ρ)) (1 - ρ) with hz | hz
      · exact Or.inr ⟨i₀ j, 1 - s * (2 - ρ),
          ⟨by linarith, by nlinarith [mul_nonneg hs0 (by linarith : (0 : ℝ) ≤ 2 - ρ)]⟩, -t, hn,
          shellRect_of_lt (p := (s, t)) hρ hz⟩
      rcases le_or_gt (s * (2 - ρ)) 1 with hy | hy
      · have hm := shellParam_mem hρ hz hy
        have e := shellRect_of_mem (P := P) (g := g) (i₀ := i₀ j) (i₁ := i₁ j) (a := a j)
          (p := (s, t)) hρ hz hy
        exact Or.inl ⟨a j (1 - 1 / ρ + s * (2 / ρ - 1), t),
          Or.inr ⟨j, 1 - 1 / ρ + s * (2 / ρ - 1), t, hm.1, hm.2, ht, rfl⟩, e.symm⟩
      · exact Or.inr ⟨i₁ j, ρ - 1 + s * (2 - ρ), ⟨by linarith, by nlinarith⟩, t, ht',
          shellRect_of_gt (p := (s, t)) hρ hy⟩
  · rintro (⟨y, (⟨i, s, t, ht, rfl⟩ | ⟨j, σ, t, hσ0, hσ1, ht, rfl⟩), rfl⟩ | ⟨i, r, hr, t, ht, rfl⟩)
    · exact Or.inl ⟨i, s, t, ht, rfl⟩
    · exact Or.inr (key j σ t hσ0 hσ1 ht)
    · right
      have hn : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      obtain ⟨j, hj | hj⟩ := hall i
      · rw [h.start j 0 h0] at hj
        have e := (h.motion.eq_of_eq h.time_zero_mem hn0 h0 hj).1
        rcases eq_or_lt_of_le hr.1 with hr0 | hr0
        · have e2 : homothety r (P (g r) i t) = homothety ρ (a j (0, -t)) := by
            rw [h.start j (-t) hn, neg_neg, ← hr0, h.time_of_le le_rfl, e]
          rw [e2]
          exact key j 0 (-t) le_rfl zero_le_one (by rw [abs_neg]; exact abs_le.2 ht)
        · have hs : (1 - r) / (2 - ρ) * (2 - ρ) = 1 - r := div_mul_cancel₀ _ (by linarith)
          refine ⟨j, (1 - r) / (2 - ρ), -t, div_nonneg (by linarith [hr.2]) (by linarith),
            (div_le_one (by linarith)).2 (by linarith), by rw [abs_neg]; exact abs_le.2 ht, ?_⟩
          show shellRect P ρ g (i₀ j) (i₁ j) (a j) ((1 - r) / (2 - ρ), -t) = _
          rw [shellRect_of_lt hρ (by rw [hs]; linarith), hs, sub_sub_cancel, neg_neg, e]
      · rw [h.finish j 0 h0] at hj
        have e := (h.motion.eq_of_eq h.time_zero_mem h0 h0 hj).1
        rcases eq_or_lt_of_le hr.1 with hr0 | hr0
        · have e2 : homothety r (P (g r) i t) = homothety ρ (a j (1, t)) := by
            rw [h.finish j t ht, ← hr0, h.time_of_le le_rfl, e]
          rw [e2]
          exact key j 1 t zero_le_one le_rfl (abs_le.2 ht)
        · have hs : (r + 1 - ρ) / (2 - ρ) * (2 - ρ) = r + 1 - ρ :=
            div_mul_cancel₀ _ (by linarith)
          refine ⟨j, (r + 1 - ρ) / (2 - ρ), t, div_nonneg (by linarith) (by linarith),
            (div_le_one (by linarith)).2 (by linarith [hr.2]), abs_le.2 ht, ?_⟩
          show shellRect P ρ g (i₀ j) (i₁ j) (a j) ((r + 1 - ρ) / (2 - ρ), t) = _
          have e3 : ρ - 1 + (r + 1 - ρ) = r := by ring
          rw [shellRect_of_gt hρ (by rw [hs]; linarith), hs, e3, e]

end

end IsShellData

end RelKauffmanCylinder

end Skein
