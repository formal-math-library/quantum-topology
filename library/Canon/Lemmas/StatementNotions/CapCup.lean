/-
The annuli of the cobordism that caps a pair of parallels off and bears it anew.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.Lasagna.CabledHomology.AnnulusEuler
import Canon.Lemmas.Lasagna.PairStrands
import Canon.Lemmas.Lasagna.TwoHandle.Neck.Born.Arc
import Canon.StatementNotions.StrandExchange

/-!
# The annuli of the cobordism `⌣ ∘ ⌢`

The cobordism consists of one annulus for every old strand, the annulus at the radii from `1/2` to
`5/8` that caps the pair off and the annulus at the radii from `3/4` to `1` that bears it anew.
Each is swept by a curve of pairs of a radius and a place in the disc, and the curves do not meet.

## Main definitions and results

* `StatementNotions.capCupCurve`: the curves.
* `StatementNotions.capCupCurve_injective`: they are disjoint over each component.
-/

open scoped Manifold ContDiff
open Lasagna Metric Set

noncomputable section

namespace StatementNotions

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- The bounds of the radii of the two annuli over the unit interval. -/
theorem radius_bounds {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    cappedRadius s ∈ Icc (1 / 2 : ℝ) (5 / 8) ∧ bornRadius s ∈ Icc (3 / 4 : ℝ) 1 := by
  have h0 : 0 ≤ Real.sin (Real.pi * s) := Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le hs.1) (mul_le_of_le_one_right Real.pi_pos.le hs.2)
  have h1 := Real.sin_le_one (Real.pi * s)
  simp only [cappedRadius, bornRadius, mem_Icc]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- Inside the interval the two annuli are off the spheres. -/
theorem radius_bounds_of_mem_Ioo {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    1 / 2 < cappedRadius s ∧ bornRadius s < 1 := by
  have h0 : 0 < Real.sin (Real.pi * s) := Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos hs.1) (mul_lt_of_lt_one_right Real.pi_pos hs.2)
  simp only [cappedRadius, bornRadius]
  constructor <;> linarith

/-- The derivatives of the radii. -/
theorem hasDerivAt_radius (s : ℝ) :
    HasDerivAt cappedRadius (Real.pi * Real.cos (Real.pi * s) / 8) s ∧
      HasDerivAt bornRadius (-(Real.pi * Real.cos (Real.pi * s) / 4)) s := by
  have h := ((hasDerivAt_id s).const_mul Real.pi).sin
  simp only [id, mul_one] at h
  constructor
  · exact ((h.div_const 8).const_add (1 / 2)).congr_deriv (by ring)
  · exact ((h.div_const 4).const_sub 1).congr_deriv (by ring)

/-- The arc of the two annuli is smooth. -/
theorem contDiff_pairArc (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) :
    ContDiff ℝ ∞ (pairArc k i) :=
  (contDiff_bornArc k i).comp (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))

/-- Its places are those of the arc of the born pair. -/
theorem smoothTransition_mem_Icc (s : ℝ) : Real.smoothTransition (3 * s - 1) ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The ends of the arc are the places of the pair. -/
theorem pairArc_ends (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) :
    pairArc k i 0 = (Strand.newPos k i).point ∧ pairArc k i 1 = (Strand.newNeg k i).point := by
  constructor
  · rw [pairArc, Real.smoothTransition.zero_of_nonpos (by norm_num), (bornArc_ends k i).1]
  · rw [pairArc, Real.smoothTransition.one_of_one_le (by norm_num), (bornArc_ends k i).2]

/-- In its middle the arc moves to the left. -/
theorem deriv_pairArc_half_re (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) :
    (deriv (pairArc k i) (1 / 2)).re < 0 := by
  have h1 : HasDerivAt (fun s : ℝ => 3 * s - 1) 3 (1 / 2) := by
    simpa using ((hasDerivAt_id (1 / 2 : ℝ)).const_mul 3).sub_const 1
  have h2 : HasDerivAt (fun s : ℝ => Real.smoothTransition (3 * s - 1)) (2 * 3) (1 / 2) := by
    refine HasDerivAt.comp (1 / 2 : ℝ) (h₂ := Real.smoothTransition) ?_ h1
    rw [show 3 * (1 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
    exact Real.smoothTransition_hasDerivAt_half
  have h3 : HasDerivAt (pairArc k i) ((2 * 3 : ℝ) • deriv (bornArc k i) (1 / 2)) (1 / 2) := by
    refine HasDerivAt.scomp (1 / 2 : ℝ) (g₁ := bornArc k i) ?_ h2
    rw [show 3 * (1 / 2 : ℝ) - 1 = 1 / 2 by norm_num, Real.smoothTransition_half]
    exact (((contDiff_bornArc k i).differentiable (by simp)) _).hasDerivAt
  rw [h3.deriv, Complex.smul_re, smul_eq_mul]
  have := deriv_bornArc_half_re k i
  linarith

/-- Two points of an annulus with the same radius and the same place are equal. -/
theorem eq_of_pairArc_eq (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hr : Real.sin (Real.pi * s) = Real.sin (Real.pi * t)) (h : pairArc k i s = pairArc k i t) :
    s = t := by
  have e := bornArc_injOn k i (smoothTransition_mem_Icc s) (smoothTransition_mem_Icc t) h
  have hI : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → Real.pi * u ∈ Icc 0 Real.pi := fun hu =>
    ⟨mul_nonneg Real.pi_pos.le hu.1, mul_le_of_le_one_right Real.pi_pos.le hu.2⟩
  have hc : Real.cos (Real.pi * s) = Real.cos (Real.pi * t) ∨
      Real.cos (Real.pi * s) = Real.cos (Real.pi * (1 - t)) := by
    rw [mul_sub, mul_one, Real.cos_pi_sub]
    refine sq_eq_sq_iff_eq_or_eq_neg.1 ?_
    rw [Real.cos_sq', Real.cos_sq', hr]
  obtain h' | rfl : s = t ∨ s = 1 - t := by
    refine hc.imp (fun h => ?_) fun h => ?_
    · exact mul_left_cancel₀ Real.pi_pos.ne' (Real.injOn_cos (hI hs) (hI ht) h)
    · exact mul_left_cancel₀ Real.pi_pos.ne' (Real.injOn_cos (hI hs)
        (hI ⟨by linarith [ht.2], by linarith [ht.1]⟩) h)
  · exact h'
  · rw [show 3 * (1 - t) - 1 = 1 - (3 * t - 1) by ring, Real.smoothTransition_one_sub] at e
    have := Real.smoothTransition_eq_half_iff.1 (show Real.smoothTransition (3 * t - 1) = 1 / 2 by
      linarith)
    linarith

/-- The radius of a strand of direction `d` over the unit interval: it grows from `1/2` to `1` for
`d = 1` and falls from `1` to `1/2` for `d = -1`. -/
def shellRadius (d u : ℝ) : ℝ := 3 / 4 + d / 2 * (u - 1 / 2)

/-- The curves of the cobordism: the old strands over the shell, the arc that is capped off, and
the arc that is born, run backwards. -/
def capCupCurve (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) : Strand k ⊕ Bool → ℝ → ℝ × ℂ
  | .inl a, u => (shellRadius a.direction u, a.point)
  | .inr false, u => (cappedRadius u, pairArc k i u)
  | .inr true, u => (bornRadius (1 - u), pairArc k i (1 - u))

/-- The components of the curves. -/
def capCupComp (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) : Strand k ⊕ Bool → Fin m :=
  Sum.elim (fun a => a.1) fun _ => i

/-- The velocities of the curves. -/
theorem hasDerivAt_capCupCurve (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m)
    (x : Strand k ⊕ Bool) (u : ℝ) :
    HasDerivAt (capCupCurve k i x) (match x with
      | .inl a => (a.direction / 2, 0)
      | .inr false => (Real.pi * Real.cos (Real.pi * u) / 8, deriv (pairArc k i) u)
      | .inr true => (Real.pi * Real.cos (Real.pi * (1 - u)) / 4,
          -deriv (pairArc k i) (1 - u))) u := by
  have hb : ∀ s, HasDerivAt (pairArc k i) (deriv (pairArc k i) s) s := fun s =>
    ((contDiff_pairArc k i).differentiable (by simp) s).hasDerivAt
  have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) u := by simpa using (hasDerivAt_id u).const_sub 1
  rcases x with a | _ | _
  · have h : HasDerivAt (shellRadius a.direction) (a.direction / 2) u := by
      have := (((hasDerivAt_id u).sub_const (1 / 2)).const_mul (a.direction / 2)).const_add (3 / 4)
      rw [mul_one] at this
      exact this
    exact h.prodMk (hasDerivAt_const u a.point)
  · exact (hasDerivAt_radius u).1.prodMk (hb u)
  · refine (((hasDerivAt_radius (1 - u)).2.comp u h1).prodMk ((hb (1 - u)).scomp u h1)).congr_deriv
      (Prod.ext ?_ ?_)
    · show -(Real.pi * Real.cos (Real.pi * (1 - u)) / 4) * -1 = _
      ring
    · show (-1 : ℝ) • deriv (pairArc k i) (1 - u) = _
      rw [neg_one_smul]

/-- The curves are smooth. -/
theorem contDiff_capCupCurve (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) (x : Strand k ⊕ Bool) :
    ContDiff ℝ ∞ (capCupCurve k i x) := by
  have hs : ContDiff ℝ ∞ fun s : ℝ => Real.sin (Real.pi * s) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have h1 : ContDiff ℝ ∞ fun u : ℝ => 1 - u := contDiff_const.sub contDiff_id
  rcases x with a | _ | _
  · exact (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))).prodMk
      contDiff_const
  · exact (contDiff_const.add (hs.div_const 8)).prodMk (contDiff_pairArc k i)
  · exact ((contDiff_const.sub (hs.div_const 4)).comp h1).prodMk ((contDiff_pairArc k i).comp h1)

/-- The curves stay in the shell. -/
theorem capCupCurve_mem_Icc (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) (x : Strand k ⊕ Bool)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : (capCupCurve k i x u).1 ∈ Icc (1 / 2 : ℝ) 1 := by
  rcases x with a | _ | _
  · show shellRadius a.direction u ∈ Icc (1 / 2 : ℝ) 1
    rcases a.direction_eq with h | h <;> simp only [shellRadius, h] <;>
      constructor <;> linarith [hu.1, hu.2]
  · exact ⟨(radius_bounds hu).1.1, (radius_bounds hu).1.2.trans (by norm_num)⟩
  · have h := (radius_bounds (s := 1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩).2
    exact ⟨le_trans (by norm_num) h.1, h.2⟩

/-- **The curves are disjoint** over each component, and none meets itself. -/
theorem capCupCurve_injective (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) {x y : Strand k ⊕ Bool}
    {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
    (hc : capCupComp k i x = capCupComp k i y) (h : capCupCurve k i x u = capCupCurve k i y v) :
    x = y ∧ u = v := by
  have hflip : ∀ u ∈ Icc (0 : ℝ) 1, 1 - u ∈ Icc (0 : ℝ) 1 := fun u hu =>
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have off : ∀ (a : Strand k) (s : ℝ), s ∈ Icc (0 : ℝ) 1 → a.1 = i → a.point ≠ pairArc k i s :=
    fun a s hs ha e => BornSphere.bornArc_ne_point k i (smoothTransition_mem_Icc s) ha e.symm
  rcases x with a | _ | _ <;> rcases y with b | _ | _ <;>
    simp only [capCupComp, Sum.elim_inl, Sum.elim_inr] at hc <;>
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h <;> simp only [capCupCurve] at h1 h2
  · obtain rfl := Strand.point_injective hc h2
    refine ⟨rfl, ?_⟩
    simp only [shellRadius, add_right_inj, mul_eq_mul_left_iff, sub_left_inj] at h1
    exact h1.resolve_right (div_ne_zero a.direction_ne_zero two_ne_zero)
  · exact absurd h2 (off a v hv hc)
  · exact absurd h2 (off a _ (hflip v hv) hc)
  · exact absurd h2.symm (off b u hu hc.symm)
  · exact ⟨rfl, eq_of_pairArc_eq k i hu hv (by simp only [cappedRadius] at h1; linarith) h2⟩
  · linarith [(radius_bounds hu).1.2, (radius_bounds (hflip v hv)).2.1]
  · exact absurd h2.symm (off b _ (hflip u hu) hc.symm)
  · linarith [(radius_bounds hv).1.2, (radius_bounds (hflip u hu)).2.1]
  · refine ⟨rfl, ?_⟩
    have := eq_of_pairArc_eq k i (hflip u hu) (hflip v hv)
      (by simp only [bornRadius] at h1; linarith) h2
    linarith

/-- Every radius of the shell is taken on every old strand. -/
theorem exists_shellRadius_eq {k : (Fin m → ℕ) × (Fin m → ℕ)} (a : Strand k) {ρ : ℝ}
    (hρ : ρ ∈ Icc (1 / 2 : ℝ) 1) : ∃ u ∈ Icc (0 : ℝ) 1, shellRadius a.direction u = ρ := by
  rcases a.direction_eq with h | h
  · exact ⟨2 * ρ - 1, ⟨by linarith [hρ.1], by linarith [hρ.2]⟩, by
      simp only [shellRadius, h]; ring⟩
  · exact ⟨2 - 2 * ρ, ⟨by linarith [hρ.2], by linarith [hρ.1]⟩, by
      simp only [shellRadius, h]; ring⟩

/-- The annuli of the cobordism, swept by the curves. -/
theorem tubeSheets_capCup (T : Knot.Tube L) (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) :
    tubeSheets T (capCupComp k i) (fun x u => (capCupCurve k i x u).1)
        (fun x u => (capCupCurve k i x u).2) 0 1 =
      strandCylinders T (fun (a : Strand k) _ => a.point) ∪
        (pairAnnulus T k i cappedRadius ∪ pairAnnulus T k i bornRadius) := by
  ext x
  constructor
  · rintro ⟨a | _ | _, t, u, hu, rfl⟩
    · exact .inl ⟨a, t, _, capCupCurve_mem_Icc k i (.inl a) hu, rfl⟩
    · exact .inr (.inl ⟨t, u, hu, rfl⟩)
    · exact .inr (.inr ⟨t, 1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, rfl⟩)
  · rintro (⟨a, t, ρ, hρ, rfl⟩ | ⟨t, s, hs, rfl⟩ | ⟨t, s, hs, rfl⟩)
    · obtain ⟨u, hu, h⟩ := exists_shellRadius_eq a hρ
      exact ⟨.inl a, t, u, hu, by rw [← h]; rfl⟩
    · exact ⟨.inr false, t, s, hs, rfl⟩
    · refine ⟨.inr true, t, 1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
      simp only [capCupCurve, sub_sub_cancel]
      rfl

end StatementNotions

end
