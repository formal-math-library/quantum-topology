/-
Two arcs that cross obey the crossing relation.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.TriangularChart
import Canon.Lemmas.Skein.RogerYang.PlaneLinks
import Canon.Lemmas.Skein.RogerYang.Quantum.CrossingExists

/-!
# A crossing of two arcs

In the plane with the punctures `(± 4, ± 4)` the two arcs between opposite punctures cross over the
origin.  They are the first link of a crossing triple, so the crossing relation holds for arcs as
it does for knots.

## Main result

* `Skein.RogerYang.Plane.exists_arcs_isCrossingTriple`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.RogerYang.Plane

/-- The four punctures `(± 4, ± 4)`. -/
abbrev corners : Set E2 :=
  {x | |x 0| = 4 ∧ |x 1| = 4}

/-- Two arcs between opposite corners that cross over the origin, the one along `y = x` above the
other, are the first link of a crossing triple: arcs obey the crossing relation as knots do. -/
theorem exists_arcs_isCrossingTriple :
    ∃ Lp LA LB : Link corners, IsCrossingTriple (Manifold.Orientation.euclidean 2) Lp LA LB ∧
      Lp.1 = graphBand id hill (-4) 4 '' bandRect ∪
        graphBand Neg.neg (fun x => -hill x) (-4) 4 '' bandRect := by
  have hc : ∀ t : ℝ, |(1 - t) * -4 + t * 4| = 4 ↔ t = 0 ∨ t = 1 := fun t => by
    rw [abs_eq (by norm_num)]
    constructor
    · rintro (h | h)
      exacts [.inr (by linarith), .inl (by linarith)]
    · rintro (rfl | rfl) <;> norm_num
  have h1 := isLinkParam_graphBand (V := corners) (g := id) (z := hill) (a := -4) (b := 4)
    contDiff_id contDiff_hill (by norm_num) fun t _ => by simpa [point, corners] using hc t
  have h2 := isLinkParam_graphBand (V := corners) (g := Neg.neg) (z := fun x => -hill x) (a := -4)
    (b := 4) contDiff_neg contDiff_hill.neg (by norm_num) fun t _ => by
      show |(1 - t) * -4 + t * 4| = 4 ∧ |-((1 - t) * -4 + t * 4)| = 4 ↔ _
      rw [abs_neg, and_self]
      exact hc t
  have hd : Disjoint (graphBand id hill (-4) 4 '' bandRect)
      (graphBand Neg.neg (fun x => -hill x) (-4) 4 '' bandRect) := by
    rw [Set.disjoint_left]
    intro q h h'
    rw [mem_image_graphBand (by norm_num)] at h h'
    have h0 : q.1 0 = 0 := by
      have := h.2.2.1.symm.trans h'.2.2.1
      simp only [id] at this
      linarith
    have hh : hill 0 = 1 := by simp [hill, Real.smoothTransition.one]
    rw [h0, hh] at h h'
    have := abs_le.1 h.2.2.2
    have := abs_le.1 h'.2.2.2
    linarith
  have hP := h1.append h2 (by simpa only [bandSystemSet_graphBand] using hd)
  let Lp : Link corners := ⟨_, _, _, _, _, hP, rfl⟩
  have hLp : Lp.1 = graphBand id hill (-4) 4 '' bandRect ∪
      graphBand Neg.neg (fun x => -hill x) (-4) 4 '' bandRect := by
    show bandSystemSet _ _ = _
    rw [TangleStack.bandSystemSet_append, bandSystemSet_graphBand, bandSystemSet_graphBand]
  -- the ball along the two lines
  let ψ : E3 → E2 × ℝ := fun p => RibbonCurl.split !₂[p 0 - p 1, p 0 + p 1, p 2]
  have hψ : IsOrientedBall (thickenedOrientation (Manifold.Orientation.euclidean 2)) ψ := by
    let R : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)
    let G : E3 →L[ℝ] ℝ := EuclideanSpace.proj 2
    refine (KCF.isOrientedBall_triangular (R := R) (G := G) R.contDiff G.contDiff
      (fun x y h => ?_) (fun q => ?_) fun p => ?_).1.comp RibbonCurl.contMDiff_split
        RibbonCurl.injective_split RibbonCurl.preserves_split
    · have h0 : x.1 - x.2 = y.1 - y.2 := congrArg Prod.fst h
      have h1 : x.1 + x.2 = y.1 + y.2 := congrArg Prod.snd h
      exact Prod.ext (by linarith) (by linarith)
    · rw [R.fderiv]
      norm_num [R]
    · rw [G.fderiv]
      simp [G]
  have hfin : (corners : Set E2).Finite := by
    refine Set.Finite.subset (s := {point 4 4, point 4 (-4), point (-4) 4, point (-4) (-4)})
      (by simp) fun x hx => ?_
    obtain ⟨h0, h1⟩ := hx
    have hx : x = point (x 0) (x 1) := by
      ext i
      fin_cases i <;> simp [point]
    rw [hx]
    rcases (abs_eq (by norm_num)).1 h0 with h | h <;>
      rcases (abs_eq (by norm_num)).1 h1 with h' | h' <;> simp [h, h']
  have hoff : ∀ p ∈ standardBall, (ψ p).1 ∉ corners := by
    rintro p hp ⟨h0, h1⟩
    have h0' : (p 0 - p 1) ^ 2 = 4 ^ 2 := by rw [← sq_abs, ← h0]; rfl
    have h1' : (p 0 + p 1) ^ 2 = 4 ^ 2 := by rw [← sq_abs, ← h1]; rfl
    have h2 := abs_le.1 (hp 0)
    have h3 := abs_le.1 (hp 1)
    have h4 : p 0 * p 1 = 0 := by linarith
    rcases mul_eq_zero.1 h4 with h | h <;> rw [h] at h0' <;> nlinarith
  have hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      graphBand id hill (-4) 4 (1 / 2 + 1 / 8 * x, 1 * s) = ψ (overRibbon (x, s)) := by
    intro x _ s _
    have : (1 - (1 / 2 + 1 / 8 * x)) * -4 + (1 / 2 + 1 / 8 * x) * 4 = x := by ring
    simp only [graphBand, this]
    simp [ψ, RibbonCurl.split, overRibbon, point]
  have hunder : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      graphBand Neg.neg (fun x => -hill x) (-4) 4 (1 / 2 + -(1 / 8) * x, 1 * s) =
        ψ (underRibbon (x, s)) := by
    intro x _ s _
    have : (1 - (1 / 2 + -(1 / 8) * x)) * -4 + (1 / 2 + -(1 / 8) * x) * 4 = -x := by ring
    simp only [graphBand, this]
    simp [ψ, RibbonCurl.split, underRibbon, point, hill]
  have hneg : ∀ x, hill (-x) = hill x := fun x => by simp [hill]
  have hball : Lp.1 ∩ ψ '' standardBall = ψ '' (ribbonCrossing ∩ standardBall) := by
    have key : ∀ p ∈ standardBall, ψ p ∈ Lp.1 ↔ p ∈ ribbonCrossing := fun p hp => by
      have h2 := abs_le.1 (hp 0)
      have h3 := abs_le.1 (hp 1)
      rw [hLp, mem_union, mem_image_graphBand (by norm_num), mem_image_graphBand (by norm_num)]
      show (-4 ≤ p 0 - p 1 ∧ p 0 - p 1 ≤ 4 ∧ p 0 + p 1 = p 0 - p 1 ∧
        |p 2 - hill (p 0 - p 1)| ≤ 1 / 4) ∨ (-4 ≤ p 0 - p 1 ∧ p 0 - p 1 ≤ 4 ∧
          p 0 + p 1 = -(p 0 - p 1) ∧ |p 2 - -hill (p 0 - p 1)| ≤ 1 / 4) ↔
        (p 1 = 0 ∧ |p 2 - hill (p 0)| ≤ 1 / 4) ∨ (p 0 = 0 ∧ |p 2 + hill (p 1)| ≤ 1 / 4)
      refine or_congr ⟨fun ⟨_, _, h, h'⟩ => ?_, fun ⟨h, h'⟩ => ?_⟩ ⟨fun ⟨_, _, h, h'⟩ => ?_,
        fun ⟨h, h'⟩ => ?_⟩
      · have h1 : p 1 = 0 := by linarith
        rw [h1, sub_zero] at h'
        exact ⟨h1, h'⟩
      · rw [h, sub_zero, add_zero]
        exact ⟨by linarith, by linarith, rfl, h'⟩
      · have h0 : p 0 = 0 := by linarith
        rw [h0, zero_sub, hneg, sub_neg_eq_add] at h'
        exact ⟨h0, h'⟩
      · rw [h, zero_sub, zero_add, neg_neg, hneg, sub_neg_eq_add]
        exact ⟨by linarith, by linarith, rfl, h'⟩
    ext q
    constructor
    · rintro ⟨hq, p, hp, rfl⟩
      exact ⟨p, ⟨(key p hp).1 hq, hp⟩, rfl⟩
    · rintro ⟨p, ⟨hc, hp⟩, rfl⟩
      exact ⟨(key p hp).2 hc, p, hp, rfl⟩
  obtain ⟨LA, LB, -, -, h⟩ := Quantum.exists_isCrossingTriple hfin hP (L := Lp) rfl hψ hoff
    (ko := .inr (Fin.castAdd 1 0)) (ku := .inr (Fin.natAdd 1 0)) (so := 1 / 2)
    (co := 1 / 8) (su := 1 / 2) (cu := -(1 / 8)) (e := 1) (by norm_num) (by norm_num) abs_one
    (fun x hx s hs => ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, by
      rw [Sum.elim_inr, Fin.append_left]
      exact hover x hx s hs⟩)
    (fun x hx s hs => ⟨⟨by linarith [hx.2], by linarith [hx.1]⟩, by
      rw [Sum.elim_inr, Fin.append_right]
      exact hunder x hx s hs⟩)
    hball
  exact ⟨Lp, LA, LB, h, hLp⟩

end Skein.RogerYang.Plane
