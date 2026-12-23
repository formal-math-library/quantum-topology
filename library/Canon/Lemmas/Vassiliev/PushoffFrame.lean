/-
A frame of horizontal push-offs of a singular knot.
-/
import Canon.Lemmas.Vassiliev.HorizontalPushoff

/-!
# A frame of horizontal push-offs of a singular knot

A singular knot in `ℝ³` has a positive resolution by horizontal push-offs of one singular curve
(`Vassiliev.exists_horizontal_pushoff`).  Here the data of such a resolution are collected in one
structure, with windows of a common half-width around the first parameters of the double points:
the bumps vanish outside the windows, and the closed windows contain no critical point of the
height, meet no critical level, lie at pairwise disjoint heights and stay off the pairs of points
of the curve that differ by a multiple of the direction of the push.

## Main definitions

* `Vassiliev.IsPushoffFrame`: a frame of horizontal push-offs of a singular closed curve.

## Main results

* `Vassiliev.exists_isPushoffFrame`: every singular knot has a frame of horizontal push-offs whose
  corners are isotopic to the members of a positive complete resolution.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Vassiliev

open Knot

variable {k : ℕ}

/-- A frame of horizontal push-offs: a singular closed curve `κ` with double points at the
parameters `a l`, `b l` whose height `t ↦ κ t 2` is a Morse function, a horizontal unit vector
`e`, signs `up l` of the triple products of the velocities of the two branches and `e` at the
double points, and periodic bump functions `ζ l` with values in `[0, 1]`, equal to `1` at `a l`
and vanishing outside the window of half-width `δ` around it, such that: the height has no
critical point in the closed windows, no critical point of the height is at the height of a
point of a closed window, points of different closed windows are at different heights, and
`ζ l` vanishes at both parameters of every pair of points of the curve that differ by a nonzero
multiple of `e`. -/
structure IsPushoffFrame (κ : ℝ → EuclideanSpace ℝ (Fin 3)) (a b : Fin k → ℝ)
    (e : EuclideanSpace ℝ (Fin 3)) (up : Fin k → Bool) (ζ : Fin k → ℝ → ℝ) (δ : ℝ) : Prop where
  /-- The curve is singular with the double points at `a l`, `b l`. -/
  sing : IsSingCurve κ a b
  /-- The parameters of the double points are distinct points of the circle. -/
  chordParams : IsChordParams a b
  /-- The curve is periodic. -/
  periodic : ∀ t, κ (t + 2 * Real.pi) = κ t
  /-- The direction of the push is a unit vector. -/
  norm_dir : ‖e‖ = 1
  /-- The direction of the push is horizontal. -/
  dir_two : e 2 = 0
  /-- The height is a Morse function. -/
  morse : ∀ t, deriv (fun s => κ s 2) t = 0 → deriv (deriv fun s => κ s 2) t ≠ 0
  /-- The velocities of the two branches at a double point and the direction of the push are
  linearly independent. -/
  tripleProduct_ne : ∀ l, tripleProduct (deriv κ (a l)) (deriv κ (b l)) e ≠ 0
  /-- The sign of a double point. -/
  up_iff : ∀ l, up l = true ↔ 0 < tripleProduct (deriv κ (a l)) (deriv κ (b l)) e
  /-- The half-width of the windows is positive. -/
  width_pos : 0 < δ
  /-- The windows are shorter than the circle. -/
  width_lt : δ < Real.pi
  /-- The bumps are smooth. -/
  bump_smooth : ∀ l, ContDiff ℝ ∞ (ζ l)
  /-- The bumps are periodic. -/
  bump_periodic : ∀ l t, ζ l (t + 2 * Real.pi) = ζ l t
  /-- A bump is `1` at the first parameter of its double point. -/
  bump_center : ∀ l, ζ l (a l) = 1
  /-- The bumps take values in `[0, 1]`. -/
  bump_mem : ∀ l t, ζ l t ∈ Set.Icc (0 : ℝ) 1
  /-- A bump vanishes outside its window. -/
  bump_supp : ∀ l t, ζ l t ≠ 0 → ∃ m : ℤ, |t - a l - m * (2 * Real.pi)| < δ
  /-- The height has no critical point in a closed window. -/
  window_regular : ∀ l, ∀ t ∈ Set.Icc (a l - δ) (a l + δ), deriv (fun s => κ s 2) t ≠ 0
  /-- No critical point of the height is at the height of a point of a closed window. -/
  window_noncritical : ∀ l, ∀ t ∈ Set.Icc (a l - δ) (a l + δ), ∀ s,
    deriv (fun r => κ r 2) s = 0 → κ s 2 ≠ κ t 2
  /-- Points of different closed windows are at different heights. -/
  window_disjoint : ∀ l l', l ≠ l' → ∀ t ∈ Set.Icc (a l - δ) (a l + δ),
    ∀ t' ∈ Set.Icc (a l' - δ) (a l' + δ), κ t 2 ≠ κ t' 2
  /-- The bumps vanish at the parameters of two points that differ by a nonzero multiple of the
  direction of the push. -/
  off_crossings : ∀ (l : Fin k) (s t r : ℝ), r ≠ 0 → κ s - κ t = r • e → ζ l s = 0 ∧ ζ l t = 0

/-- Every singular knot in `ℝ³` has a frame of horizontal push-offs whose corners
are isotopic to the members of a positive complete resolution of the knot. -/
theorem exists_isPushoffFrame
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k) :
    ∃ (κ : ℝ → EuclideanSpace ℝ (Fin 3)) (e : EuclideanSpace ℝ (Fin 3)) (up : Fin k → Bool)
      (ζ : Fin k → ℝ → ℝ) (δ : ℝ)
      (T : (Fin k → Bool) →
        Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
      IsPushoffFrame κ (fun l => (K.branch l true).2) (fun l => (K.branch l false).2) e up ζ δ ∧
      K.IsPositiveResolution T ∧
      ∀ ε, ∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        (T ε).IsotopicB L ∧ ∀ t, L 0 t = κ t +
          (∑ l, (if ε l = up l then (1 : ℝ) else -1) * ζ l t) • e := by
  classical
  obtain ⟨κ, e, up, hsing, hper, hnorm, he2, hmorse, hreg, hup, hδ⟩ := exists_horizontal_pushoff K
  have hab := isChordParams_branch K
  set a : Fin k → ℝ := fun l => (K.branch l true).2 with ha
  set b : Fin k → ℝ := fun l => (K.branch l false).2 with hb
  set hgt : ℝ → ℝ := fun s => κ s 2 with hhgt
  have hsm : ContDiff ℝ ∞ hgt :=
    (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp hsing.1
  have hcont : Continuous hgt := hsm.continuous
  have hcont' : Continuous (deriv hgt) := (contDiff_infty_iff_deriv.1 hsm).2.continuous
  -- periodicity
  have hperm : ∀ (t : ℝ) (m : ℤ), κ (t + m * (2 * Real.pi)) = κ t := fun t m =>
    (hsing.2.2.1 _ _).2 (Or.inl ⟨m, by ring⟩)
  have hgper : ∀ (t : ℝ) (m : ℤ), hgt (t + m * (2 * Real.pi)) = hgt t := fun t m => by
    simp only [hhgt, hperm t m]
  have hg'per : ∀ (t : ℝ) (m : ℤ), deriv hgt (t + m * (2 * Real.pi)) = deriv hgt t :=
    fun t m => by
      rw [← deriv_comp_add_const]
      congr 1
      exact funext fun x => hgper x m
  -- facts about the curve alone, from the push-offs of width one
  obtain ⟨-, ζ₁, -, -, -, y3, -, -, y6, y7, -⟩ := hδ 1 one_pos
  have hz1 : ∀ l, ζ₁ l (a l) ≠ 0 := fun l => by
    rw [show ζ₁ l (a l) = 1 from y3 l]
    exact one_ne_zero
  have hnc : ∀ l s, deriv hgt s = 0 → hgt s ≠ hgt (a l) := fun l s hs =>
    y6 l (a l) s (hz1 l) hs
  have hrega : ∀ l, deriv hgt (a l) ≠ 0 := fun l h0 => hnc l (a l) h0 rfl
  have hdis : ∀ l l', l ≠ l' → hgt (a l) ≠ hgt (a l') := fun l l' hne =>
    y7 l l' (a l) (a l') hne (hz1 l) (hz1 l')
  -- the critical values
  set CV : Set ℝ := hgt '' (Set.Icc 0 (2 * Real.pi) ∩ {r | deriv hgt r = 0}) with hCV
  have hCVc : IsClosed CV :=
    ((isCompact_Icc.inter_right (isClosed_eq hcont' continuous_const)).image hcont).isClosed
  have hCVmem : ∀ r, deriv hgt r = 0 → hgt r ∈ CV := by
    intro r hr
    have hmod := toIcoMod_mem_Ico Real.two_pi_pos 0 r
    have heq : toIcoMod Real.two_pi_pos 0 r = r + (-toIcoDiv Real.two_pi_pos 0 r : ℤ) *
        (2 * Real.pi) := by
      rw [← self_sub_toIcoDiv_zsmul]
      simp only [zsmul_eq_mul, Int.cast_neg]
      ring
    refine ⟨toIcoMod Real.two_pi_pos 0 r, ⟨⟨hmod.1, ?_⟩, ?_⟩, ?_⟩
    · have := hmod.2
      rw [zero_add] at this
      exact this.le
    · show deriv hgt _ = 0
      rw [heq, hg'per, hr]
    · rw [heq, hgper]
  have hnotCV : ∀ l, hgt (a l) ∉ CV := by
    rintro l ⟨r, ⟨-, hr⟩, hrl⟩
    exact hnc l r hr hrl
  -- small windows around the first parameters of the double points
  have C0 : ∀ l, ∃ η > 0, ∀ t, |t - a l| < η → deriv hgt t ≠ 0 := by
    intro l
    have hopen : IsOpen {t | deriv hgt t ≠ 0} := isOpen_ne_fun hcont' continuous_const
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hopen (a l) (hrega l)
    exact ⟨η, hη, fun t ht => hball (by rwa [Metric.mem_ball, Real.dist_eq])⟩
  have C1 : ∀ l, ∃ η > 0, ∀ t, |t - a l| < η → hgt t ∉ CV := by
    intro l
    have hopen : IsOpen (hgt ⁻¹' CVᶜ) := hCVc.isOpen_compl.preimage hcont
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hopen (a l) (hnotCV l)
    exact ⟨η, hη, fun t ht => hball (by rwa [Metric.mem_ball, Real.dist_eq])⟩
  have C2 : ∀ p : Fin k × Fin k, ∃ η > 0, p.1 ≠ p.2 → ∀ t t', |t - a p.1| < η →
      |t' - a p.2| < η → hgt t ≠ hgt t' := by
    intro p
    by_cases hp : p.1 = p.2
    · exact ⟨1, one_pos, fun h => absurd hp h⟩
    · have hopen : IsOpen {q : ℝ × ℝ | hgt q.1 ≠ hgt q.2} :=
        isOpen_ne_fun (hcont.comp continuous_fst) (hcont.comp continuous_snd)
      obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hopen (a p.1, a p.2) (hdis _ _ hp)
      refine ⟨η, hη, fun _ t t' ht ht' => ?_⟩
      have hmem : (t, t') ∈ Metric.ball (a p.1, a p.2) η := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
        exact ⟨ht, ht'⟩
      exact hball hmem
  choose η0 hη0pos hη0 using C0
  choose η1 hη1pos hη1 using C1
  choose η2 hη2pos hη2 using C2
  obtain ⟨θ0, hθ0, hθ0le⟩ := exists_pos_forall_le Finset.univ η0 fun l _ => hη0pos l
  obtain ⟨θ1, hθ1, hθ1le⟩ := exists_pos_forall_le Finset.univ η1 fun l _ => hη1pos l
  obtain ⟨θ2, hθ2, hθ2le⟩ := exists_pos_forall_le Finset.univ η2 fun p _ => hη2pos p
  obtain ⟨δ₀, hδ₀, hwin⟩ := exists_window_off_crossings hsing hab hreg
  -- the common half-width
  set δ : ℝ := min (min (θ0 / 2) (min (θ1 / 2) (θ2 / 2))) (min δ₀ (Real.pi / 2)) with hδdef
  have hδpos : 0 < δ := lt_min (lt_min (half_pos hθ0) (lt_min (half_pos hθ1) (half_pos hθ2)))
    (lt_min hδ₀ (half_pos Real.pi_pos))
  have hδ0 : δ < θ0 :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hθ0)
  have hδ1 : δ < θ1 :=
    ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt
      (half_lt_self hθ1)
  have hδ2 : δ < θ2 :=
    ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans_lt
      (half_lt_self hθ2)
  have hδw : δ ≤ δ₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hδpi : δ < Real.pi :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self Real.pi_pos)
  have hwindow : ∀ l t, t ∈ Set.Icc (a l - δ) (a l + δ) → |t - a l| ≤ δ := fun l t ht =>
    abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨T, ζ, hT, z1, z2, z3, z4, z5, -, -, z8⟩ := hδ δ hδpos
  refine ⟨κ, e, up, ζ, δ, T, ⟨hsing, hab, hper, hnorm, he2, hmorse,
    fun l => tripleProduct_ne_zero_of_linearIndependent (hreg.2.1 l), hup, hδpos, hδpi, z1, z2,
    z3, z4, z5, fun l t ht => ?_, fun l t ht s hs => ?_, fun l l' hne t ht t' ht' => ?_, ?_⟩,
    hT, z8⟩
  · exact hη0 l t (((hwindow l t ht).trans_lt hδ0).trans_le (hθ0le l (Finset.mem_univ l)))
  · intro heq
    refine hη1 l t (((hwindow l t ht).trans_lt hδ1).trans_le (hθ1le l (Finset.mem_univ l))) ?_
    have hmem := hCVmem s hs
    rwa [show hgt s = hgt t from heq] at hmem
  · exact hη2 (l, l') hne t t'
      (((hwindow l t ht).trans_lt hδ2).trans_le (hθ2le (l, l') (Finset.mem_univ _)))
      (((hwindow l' t' ht').trans_lt hδ2).trans_le (hθ2le (l, l') (Finset.mem_univ _)))
  · exact (hwin ζ fun l t hz => (z5 l t hz).imp fun m hm => hm.trans_le hδw).2.2

end Vassiliev

end
