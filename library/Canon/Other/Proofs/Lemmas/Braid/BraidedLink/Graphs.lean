import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.Word
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.PolarDiagram
import Canon.Other.Proofs.Lemmas.Knot.ProjectionExamples

/-!
# Closed pure braids drawn as polar graphs

Finitely many periodic radii and heights give closed curves around the vertical axis, one turn
each. If the graphs of the radii meet transversally, at finitely many times in a turn and one pair
at a time, the curves form a braided link whose diagram is the closure of the word read off in
the order of these times: a crossing stands in the position given by the number of graphs further
out, and it is positive exactly when the upper strand moves outwards.

## Main results

* `Canon.BraidedGraphs.link`: the link of a family of graphs;
* `Canon.BraidedGraphs.isProjectionOf_closureDiagram`: its diagram is the closure of its word.
-/

noncomputable section

open Real Set
open scoped ContDiff

namespace Canon

/-- A time at which two graphs cross, with the upper and the lower of them. -/
structure GraphCrossing (m : ℕ) where
  /-- The time of the crossing. -/
  time : ℝ
  /-- The strand on top. -/
  upper : Fin m
  /-- The strand below. -/
  lower : Fin m

/-- Radii and heights of `m` strands over the circle of angles, with the list of all crossings of
the graphs of the radii in the order of time. -/
structure BraidedGraphs (m : ℕ) where
  /-- The radius of each strand. -/
  radius : Fin m → ℝ → ℝ
  /-- The height of each strand. -/
  height : Fin m → ℝ → ℝ
  /-- The crossings. -/
  crossings : List (GraphCrossing m)
  contDiff_radius : ∀ i, ContDiff ℝ ∞ (radius i)
  contDiff_height : ∀ i, ContDiff ℝ ∞ (height i)
  periodic_radius : ∀ i, Function.Periodic (radius i) 1
  periodic_height : ∀ i, Function.Periodic (height i) 1
  radius_pos : ∀ i t, 0 < radius i t
  time_mem : ∀ g ∈ crossings, g.time ∈ Ico (0 : ℝ) 1
  sorted : crossings.Pairwise fun g g' => g.time < g'.time
  upper_ne_lower : ∀ g ∈ crossings, g.upper ≠ g.lower
  meet : ∀ g ∈ crossings, radius g.upper g.time = radius g.lower g.time
  height_lt : ∀ g ∈ crossings, height g.lower g.time < height g.upper g.time
  transverse : ∀ g ∈ crossings, deriv (radius g.upper) g.time ≠ deriv (radius g.lower) g.time
  complete : ∀ t ∈ Ico (0 : ℝ) 1, ∀ i j, i ≠ j → radius i t = radius j t →
    ∃ g ∈ crossings, g.time = t ∧ ((g.upper = i ∧ g.lower = j) ∨ (g.upper = j ∧ g.lower = i))

namespace BraidedGraphs

variable {m : ℕ} (G : BraidedGraphs m)

open Classical in
/-- The letter of a crossing: the number of graphs further out, and whether the upper strand
moves outwards against the lower one. -/
def letter (g : GraphCrossing m) : ℕ × Bool :=
  ((Finset.univ.filter fun i => G.radius g.upper g.time < G.radius i g.time).card,
    decide (deriv (G.radius g.lower) g.time < deriv (G.radius g.upper) g.time))

/-- The letters in the order of time. -/
def word : List (ℕ × Bool) := G.crossings.map G.letter

/-- A strand has one crossing at most at a time, and only one pair of strands crosses. -/
lemma crossing_ext {g g' : GraphCrossing m} (hg : g ∈ G.crossings) (hg' : g' ∈ G.crossings)
    (h : g.time = g'.time) : g = g' := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg'
  have hs := List.pairwise_iff_getElem.1 G.sorted
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact absurd h (hs i j hi hj hij).ne
  · rfl
  · exact absurd h (hs j i hj hi hij).ne'

/-- The radii are periodic with every whole number of turns. -/
lemma radius_add_int (i : Fin m) (t : ℝ) (k : ℤ) : G.radius i (t + k) = G.radius i t := by
  simpa using (G.periodic_radius i).int_mul k t

/-- The heights are periodic with every whole number of turns. -/
lemma height_add_int (i : Fin m) (t : ℝ) (k : ℤ) : G.height i (t + k) = G.height i t := by
  simpa using (G.periodic_height i).int_mul k t

/-- The space curve of a strand. -/
def spaceCurve (i : Fin m) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(polarPoint (G.radius i t) t).1, (polarPoint (G.radius i t) t).2, G.height i t]

/-- The velocity of the projection of a strand. -/
lemma hasDerivAt_shadow (i : Fin m) (t : ℝ) :
    HasDerivAt (fun u => polarPoint (G.radius i u) u)
      (deriv (G.radius i) t * cos (2 * π * t) - G.radius i t * (2 * π * sin (2 * π * t)),
        deriv (G.radius i) t * sin (2 * π * t) + G.radius i t * (2 * π * cos (2 * π * t))) t := by
  have hr := ((G.contDiff_radius i).differentiable (by simp) t).hasDerivAt
  have hu : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  exact ((hr.mul hu.cos).congr_deriv (by ring)).prodMk ((hr.mul hu.sin).congr_deriv (by ring))

/-- The space curve of a strand is smooth. -/
lemma contDiff_spaceCurve (i : Fin m) : ContDiff ℝ ∞ (G.spaceCurve i) := by
  have := G.contDiff_radius i
  have := G.contDiff_height i
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp [spaceCurve, polarPoint] <;> fun_prop

/-- The space curve of a strand closes up after one turn. -/
lemma periodic_spaceCurve (i : Fin m) : Function.Periodic (G.spaceCurve i) 1 := fun t => by
  simp only [spaceCurve, polarPoint, G.periodic_radius i t, G.periodic_height i t,
    show 2 * π * (t + 1) = 2 * π * t + 2 * π by ring, cos_add_two_pi, sin_add_two_pi]

/-- Two points with one shadow are at times a whole number of turns apart, on strands that meet
at that time. -/
lemma shadow_eq {i j : Fin m} {s t : ℝ}
    (h : polarPoint (G.radius i s) s = polarPoint (G.radius j t) t) :
    G.radius i s = G.radius j s ∧ ∃ k : ℤ, t = s + k := by
  obtain ⟨hr, k, hk⟩ := (PolarGraphs.polarPoint_eq_iff (G.radius_pos i s) (G.radius_pos j t)).1 h
  exact ⟨by rw [hr, hk, G.radius_add_int], k, hk⟩

/-- The link of the graphs. -/
def link : Link where
  numComponents := m
  curve := G.spaceCurve
  smooth := G.contDiff_spaceCurve
  periodic := G.periodic_spaceCurve
  deriv_ne_zero i t h := by
    have hd := ((G.contDiff_spaceCurve i).differentiable (by simp) t).hasDerivAt
    have h₀ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd
    have h₁ := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd
    have hs := (G.hasDerivAt_shadow i t).unique (h₀.prodMk h₁)
    rw [h, map_zero, map_zero] at hs
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 hs
    simp only at e₁ e₂
    have h2 : 2 * π * G.radius i t = 0 := by
      linear_combination (-sin (2 * π * t)) * e₁ + cos (2 * π * t) * e₂ -
        (2 * π * G.radius i t) * sin_sq_add_cos_sq (2 * π * t)
    exact (mul_pos two_pi_pos (G.radius_pos i t)).ne' h2
  eq_imp i j s t h := by
    have hc : ∀ l : Fin 3, G.spaceCurve i s l = G.spaceCurve j t l := fun l => by rw [h]
    have h0 := hc 0
    have h1 := hc 1
    have h2 := hc 2
    simp [spaceCurve] at h0 h1 h2
    obtain ⟨hr, k, hk⟩ := G.shadow_eq (Prod.ext h0 h1)
    refine ⟨?_, k, hk⟩
    by_contra hne
    have hr' : G.radius i (Int.fract s) = G.radius j (Int.fract s) := by
      rw [Int.fract, sub_eq_add_neg, ← Int.cast_neg, G.radius_add_int, G.radius_add_int, hr]
    obtain ⟨g, hg, htime, hor⟩ :=
      G.complete _ ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩ i j hne hr'
    have hz := G.height_lt g hg
    rw [htime, Int.fract, sub_eq_add_neg, ← Int.cast_neg] at hz
    rw [hk, G.height_add_int] at h2
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · rw [G.height_add_int, G.height_add_int] at hz
        linarith

/-- The projection of a strand is its polar graph. -/
@[simp] lemma link_shadow (i : Fin G.link.numComponents) (t : ℝ) :
    G.link.shadow i t = polarPoint (G.radius i t) t := by
  simp [Link.shadow, link, spaceCurve]

/-- The third coordinate of a strand is its height. -/
lemma link_height (i : Fin G.link.numComponents) (t : ℝ) :
    G.link.curve i t 2 = G.height i t := by
  simp [link, spaceCurve]

/-- The velocity of the projection of a component. -/
lemma deriv_link_shadow (i : Fin G.link.numComponents) (t : ℝ) :
    deriv (G.link.shadow i) t =
      (deriv (G.radius i) t * cos (2 * π * t) - G.radius i t * (2 * π * sin (2 * π * t)),
        deriv (G.radius i) t * sin (2 * π * t) + G.radius i t * (2 * π * cos (2 * π * t))) := by
  rw [show G.link.shadow i = fun u => polarPoint (G.radius i u) u from funext (G.link_shadow i)]
  exact (G.hasDerivAt_shadow i t).deriv

/-- The cross product of the velocities of two strands at a meeting. -/
lemma planeCross_deriv {i j : Fin G.link.numComponents} {t : ℝ}
    (h : G.radius i t = G.radius j t) :
    Link.planeCross (deriv (G.link.shadow i) t) (deriv (G.link.shadow j) t) =
      2 * π * G.radius i t * (deriv (G.radius i) t - deriv (G.radius j) t) := by
  rw [deriv_link_shadow, deriv_link_shadow, ← h, Link.planeCross]
  linear_combination (2 * π * G.radius i t * (deriv (G.radius i) t - deriv (G.radius j) t)) *
    sin_sq_add_cos_sq (2 * π * t)

/-- The angular momentum of a strand is positive. -/
lemma planeCross_shadow (i : Fin G.link.numComponents) (t : ℝ) :
    Link.planeCross (G.link.shadow i t) (deriv (G.link.shadow i) t) =
      2 * π * G.radius i t ^ 2 := by
  rw [deriv_link_shadow, link_shadow, Link.planeCross]
  simp only [polarPoint]
  linear_combination (2 * π * G.radius i t ^ 2) * sin_sq_add_cos_sq (2 * π * t)

/-- The link of the graphs is braided. -/
lemma isBraided : G.link.IsBraided := fun i t => by
  rw [G.planeCross_shadow]
  exact mul_pos two_pi_pos (pow_pos (G.radius_pos i t) 2)

/-- The meeting points are double only. -/
lemma meet_cases {i j : Fin G.link.numComponents} {s t : ℝ} (hs : s ∈ Ico (0 : ℝ) 1)
    (ht : t ∈ Ico (0 : ℝ) 1) (h : G.link.shadow i s = G.link.shadow j t) (hne : (i, s) ≠ (j, t)) :
    ∃ g ∈ G.crossings, g.time = s ∧ t = s ∧
      ((g.upper = i ∧ g.lower = j) ∨ (g.upper = j ∧ g.lower = i)) := by
  rw [link_shadow, link_shadow] at h
  obtain ⟨hr, k, hk⟩ := G.shadow_eq h
  obtain rfl : k = 0 := by
    have h1 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [hs.2, ht.1]
    have h2 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hs.1, ht.2]
    have := Int.cast_lt.1 h1
    have := Int.cast_lt.1 h2
    omega
  obtain rfl : t = s := by simpa using hk
  obtain ⟨g, hg, htime, hor⟩ := G.complete _ ht i j (fun e => hne (by rw [e])) hr
  exact ⟨g, hg, htime, rfl, hor⟩

/-- The link of the graphs is in general position. -/
lemma isGeneric : G.link.IsGeneric where
  immersed i t h := by
    have h1 := G.isBraided i t
    rw [h] at h1
    simp [Link.planeCross] at h1
  double p q r hp hq hr hpq hpr := by
    by_contra hne
    simp only [not_or] at hne
    obtain ⟨h₁, h₂, h₃⟩ := hne
    obtain ⟨g, hg, hgt, hqt, hgor⟩ := G.meet_cases hp hq hpq h₁
    obtain ⟨g', hg', hgt', hrt, hgor'⟩ := G.meet_cases hp hr hpr h₂
    obtain rfl := G.crossing_ext hg hg' (hgt.trans hgt'.symm)
    have hqr : q.1 = r.1 := by
      have hg'' := G.upper_ne_lower g hg
      rcases hgor with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hgor' with ⟨c, d⟩ | ⟨c, d⟩ <;>
        first
          | exact b.symm.trans d
          | exact a.symm.trans c
          | exact absurd (a.trans d.symm) hg''
          | exact absurd (c.trans b.symm) hg''
    exact h₃ (Prod.ext hqr (hqt.trans hrt.symm))
  transverse p q hp hq hne h := by
    obtain ⟨g, hg, hgt, hqt, hor⟩ := G.meet_cases hp hq h hne
    rw [link_shadow, link_shadow] at h
    rw [hqt, G.planeCross_deriv (G.shadow_eq h).1]
    refine mul_ne_zero (mul_pos two_pi_pos (G.radius_pos _ _)).ne' (sub_ne_zero.2 ?_)
    have htr := G.transverse g hg
    rw [hgt] at htr
    rcases hor with ⟨a, b⟩ | ⟨a, b⟩
    · rwa [← a, ← b]
    · rw [← a, ← b]; exact htr.symm

/-- The distance of a strand from the axis is its radius. -/
lemma radius_link (i : Fin G.link.numComponents) (t : ℝ) :
    G.link.radius i t = G.radius i t := by
  have h := congrArg (fun z : ℂ => ‖z‖) (G.isBraided.exp_logShadow i t)
  simp only [Complex.norm_exp, Link.planePoint, link_shadow, polarPoint] at h
  rw [Link.radius, h, Complex.norm_def, Complex.normSq_add_mul_I]
  rw [show (G.radius i t * cos (2 * π * t)) ^ 2 + (G.radius i t * sin (2 * π * t)) ^ 2 =
    G.radius i t ^ 2 by linear_combination (G.radius i t ^ 2) * sin_sq_add_cos_sq (2 * π * t)]
  exact sqrt_sq (G.radius_pos i t).le

/-- The angle of a strand at a parameter is the parameter. -/
lemma turns_link (i : Fin G.link.numComponents) (t : ℝ) : G.link.turns i t = t := by
  have hd : ∀ u, HasDerivAt (fun u => G.link.turns i u - u) 0 u := fun u => by
    refine ((G.isBraided.hasDerivAt_turns i u).sub (hasDerivAt_id u)).congr_deriv ?_
    have hq : (G.link.shadow i u).1 ^ 2 + (G.link.shadow i u).2 ^ 2 = G.radius i u ^ 2 := by
      simp only [link_shadow, polarPoint]
      linear_combination (G.radius i u ^ 2) * sin_sq_add_cos_sq (2 * π * u)
    have hc := G.planeCross_shadow i u
    simp only [Link.planeCross] at hc
    simp only [Link.logVelocity, Link.planePoint, Complex.div_im, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
      zero_add]
    have hr := G.radius_pos i u
    rw [show (G.link.shadow i u).1 * (G.link.shadow i u).1 +
      (G.link.shadow i u).2 * (G.link.shadow i u).2 = G.radius i u ^ 2 by rw [← hq]; ring]
    field_simp
    linear_combination hc
  have h0 : G.link.turns i 0 = 0 := by
    have hp : G.link.planePoint i 0 = (G.radius i 0 : ℂ) := by
      simp [Link.planePoint, polarPoint]
    simp [Link.turns, Link.logShadow, hp, Complex.log_im,
      Complex.arg_ofReal_of_nonneg (G.radius_pos i 0).le]
  have h : G.link.turns i t - t = G.link.turns i 0 - 0 :=
    is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) t 0
  rw [h0] at h
  linarith

/-- Every strand goes round the axis once. -/
lemma winding_link (i : Fin G.link.numComponents) : G.isBraided.winding i = 1 := by
  have h := G.isBraided.turns_add_one i 0
  rw [turns_link, turns_link] at h
  exact_mod_cast (add_left_cancel h).symm

/-- The radius of a sheet is that of its strand. -/
lemma sheetRadius_link (a : G.isBraided.Sheet) (φ : ℝ) :
    G.isBraided.sheetRadius a φ = G.radius a.1 φ := by
  obtain ⟨i, x⟩ := a
  have hx : (x : ℕ) = 0 := by have := x.isLt; have := G.winding_link i; omega
  have hp : G.isBraided.paramAt i φ = φ :=
    (G.turns_link i _).symm.trans (G.isBraided.turns_paramAt i φ)
  simp [Link.IsBraided.sheetRadius, hx, hp, radius_link]

/-- The sheets are the strands. -/
def sheetEquiv : G.isBraided.Sheet ≃ Fin m where
  toFun a := a.1
  invFun i := ⟨i, ⟨0, G.isBraided.winding_pos i⟩⟩
  left_inv := fun ⟨i, x⟩ => Sigma.ext rfl (heq_of_eq (Fin.ext (by
    have := x.isLt; have := G.winding_link i; simp only; omega)))
  right_inv _ := rfl

/-- There are as many sheets as strands. -/
lemma card_sheet : Fintype.card G.isBraided.Sheet = m := by
  rw [Fintype.card_congr G.sheetEquiv, Fintype.card_fin]

/-- The sheets further out than a radius are counted by the strands. -/
lemma numOuter_link (r φ : ℝ) :
    G.isBraided.numOuter r φ = (Finset.univ.filter fun i => r < G.radius i φ).card :=
  Finset.card_equiv G.sheetEquiv fun a => by
    simp [sheetRadius_link, sheetEquiv]; rfl

/-- The diagram of the link of the graphs is the closure of its word, the crossing of each
letter being that of the same place in the list of crossings. -/
theorem exists_isProjectionVia_closureDiagram {w : BraidWord m}
    (hw : w.map (Prod.map Fin.val id) = G.word) :
    ∃ place, w.closureDiagram.IsProjectionVia G.link place ∧
      ∀ (c : Fin w.length) (b : Bool), ∃ h : (c : ℕ) < G.crossings.length,
        place (c, b) = (if b then G.crossings[(c : ℕ)].upper else G.crossings[(c : ℕ)].lower,
          G.crossings[(c : ℕ)].time) := by
  classical
  obtain ⟨D, -, strand, hs⟩ := G.isGeneric.exists_isProjectionOf
  set hb := G.isBraided
  have hV := hs.isVisitPlacement
  have hcell : ∀ c, ∃ g ∈ G.crossings, strand (c, true) = (g.upper, g.time) ∧
      strand (c, false) = (g.lower, g.time) := by
    intro c
    obtain ⟨g, hg, hgt, ht, hor⟩ := G.meet_cases (hV.mem_Ico (c, true)) (hV.mem_Ico (c, false))
      (hV.shadow_eq c) (hV.injective.ne (by simp))
    rcases hor with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨g, hg, Prod.ext a.symm hgt.symm, Prod.ext b.symm (ht.trans hgt.symm)⟩
    · have hlt := (hs.2.2.1 c).2.1
      rw [link_height, link_height, ← a, ← b, ht, ← hgt] at hlt
      exact absurd hlt (G.height_lt g hg).not_gt
  choose cell hmem hup hlow using hcell
  have hinj : Function.Injective cell := fun c d h => by
    have e : strand (c, true) = strand (d, true) := by rw [hup, hup, h]
    simpa using hV.injective e
  have hsurj : ∀ g ∈ G.crossings, ∃ c, cell c = g := by
    intro g hg
    have hd : G.link.IsDoublePoint (g.upper, g.time) :=
      ⟨(g.lower, g.time), G.time_mem g hg, fun h => G.upper_ne_lower g hg h.1.symm,
        (G.link_shadow _ _).trans ((congrArg (polarPoint · g.time) (G.meet g hg).symm).trans
          (G.link_shadow _ _).symm)⟩
    obtain ⟨⟨c, b⟩, hc⟩ := hV.exists_visit hd
    rw [Int.fract_eq_self.2 (G.time_mem g hg)] at hc
    refine ⟨c, G.crossing_ext (hmem c) hg ?_⟩
    cases b
    · exact congrArg Prod.snd ((hlow c).symm.trans hc)
    · exact congrArg Prod.snd ((hup c).symm.trans hc)
  have hangle : ∀ c, G.link.crossingAngle strand c = (cell c).time := fun c => by
    rw [Link.crossingAngle, turns_link, hup c, Int.fract_eq_self.2 (G.time_mem _ (hmem c))]
  have hletter : ∀ c, (hb.level strand c, D.isPositive c) = G.letter (cell c) := by
    intro c
    refine Prod.ext ?_ (Bool.eq_iff_iff.2 ?_)
    · show hb.numOuter _ _ = _
      rw [hangle, numOuter_link, Link.crossingRadius, radius_link, hup c]
      rfl
    · rw [hV.isPositive_iff c, hup c, hlow c, G.planeCross_deriv (G.meet _ (hmem c)),
        mul_pos_iff_of_pos_left (mul_pos two_pi_pos (G.radius_pos _ _)), sub_pos]
      exact (decide_eq_true_iff).symm
  set l := List.ofFn fun j => cell (Tuple.sort (G.link.crossingAngle strand) j) with hl
  have hword : (hb.braidWord hV).map (Prod.map Fin.val id) = l.map G.letter := by
    simp only [hl, Link.IsBraided.braidWord, List.map_ofFn]
    exact congrArg List.ofFn (funext fun j => hletter _)
  have hsort : l.Pairwise fun g g' => g.time < g'.time := List.pairwise_ofFn.2 fun i j hij => by
    refine lt_of_le_of_ne ?_ fun e => ?_
    · rw [← hangle, ← hangle]
      exact Tuple.monotone_sort (G.link.crossingAngle strand) hij.le
    · exact hij.ne ((Tuple.sort _).injective (hinj (G.crossing_ext (hmem _) (hmem _) e)))
  have hnd : ∀ {l' : List (GraphCrossing m)},
      l'.Pairwise (fun g g' => g.time < g'.time) → l'.Nodup := fun h =>
    h.imp fun {a b} hab (e : a = b) => hab.ne (congrArg GraphCrossing.time e)
  have hlist : l = G.crossings := by
    refine List.Perm.eq_of_pairwise (fun a b _ _ h h' => absurd h' h.not_gt) hsort G.sorted
      ((List.perm_ext_iff_of_nodup (hnd hsort) (hnd G.sorted)).2 fun g => ?_)
    rw [hl, List.mem_ofFn]
    refine ⟨fun ⟨j, hj⟩ => hj ▸ hmem _, fun hg => ?_⟩
    obtain ⟨c, hc⟩ := hsurj g hg
    exact ⟨(Tuple.sort (G.link.crossingAngle strand)).symm c, by simpa using hc⟩
  have key : ∀ {n : ℕ}, Fintype.card hb.Sheet = n → ∀ v : BraidWord n,
      v.map (Prod.map Fin.val id) = (hb.braidWord hV).map (Prod.map Fin.val id) →
        ∃ place, v.closureDiagram.IsProjectionVia G.link place ∧
          ∀ (c : Fin v.length) (b : Bool), ∃ h : (c : ℕ) < l.length,
            place (c, b) = (if b then l[(c : ℕ)].upper else l[(c : ℕ)].lower,
              l[(c : ℕ)].time) := by
    rintro n rfl v hv
    obtain rfl := List.map_injective_iff.2 (Fin.val_injective.prodMap Function.injective_id) hv
    have hp := hs.reindex (D' := (hb.braidWord hV).closureDiagram)
      (hs.2.2.2.2.trans (hb.card_untouched hV G.isGeneric).symm)
      (e := hb.letterEquiv hV) (hpos := fun c => (hb.get_letterEquiv hV c).2)
      (he := hb.map_edge_letterEquiv G.isGeneric hs)
    refine ⟨_, hp, fun c b => ⟨?_, ?_⟩⟩
    · simpa [hl, hb.length_braidWord hV] using c.isLt
    · simp only [hl, List.getElem_ofFn]
      cases b
      · exact hlow _
      · exact hup _
  obtain ⟨place, hp, hp'⟩ := key G.card_sheet w (by rw [hw, hword, hlist]; rfl)
  exact ⟨place, hp, by rw [← hlist]; exact hp'⟩

/-- The diagram of the link of the graphs is the closure of its word. -/
theorem isProjectionOf_closureDiagram {w : BraidWord m}
    (hw : w.map (Prod.map Fin.val id) = G.word) : w.closureDiagram.IsProjectionOf G.link :=
  let ⟨place, hp, _⟩ := G.exists_isProjectionVia_closureDiagram hw
  ⟨G.isGeneric, place, hp⟩

end BraidedGraphs

end Canon
