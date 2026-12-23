import Canon.Lemmas.Tangle.IdentityLaw
import Canon.Lemmas.Tangle.FramingPairs

/-!
# The identity law for products of framed tangles

A framed tangle that runs vertically, with the blackboard framing, through a slab below a level
`b` and through a slab above a level `h + b`, and that is a framed tangle `T` of height `h`,
moved up by `b`, in between, is isotopic to `T`: the collars are cut off as for tangles, and the
framing is carried along.  In particular every product of a framed tangle `T` with vertical
strands that have the blackboard framing, on either side, is isotopic to `T`.

## Main results

* `TangleB.IsCollarCut.exists_framed_isotopic`: the framed tangle left when collars with the
  blackboard framing are cut off is isotopic to the given one.
* `FramedTangleB.isotopic_of_hasCollars`: a framed tangle with vertical collars below and above
  `T`, in which the framing is the blackboard framing, is isotopic to `T`.
* `FramedTangleB.isotopic_of_isProduct_vertical_right`,
  `FramedTangleB.isotopic_of_isProduct_vertical_left`: a factor with vertical velocities and the
  blackboard framing can be removed from a product of framed tangles.
-/

open Set
open scoped ContDiff

namespace TangleB

/-- The derivative of `z ↦ κ * (z - u)` is `κ`. -/
theorem deriv_mul_sub (κ u z : ℝ) : deriv (fun z : ℝ => κ * (z - u)) z = κ := by
  have hd : HasDerivAt (fun z : ℝ => κ * (z - u)) κ z := by
    simpa using ((hasDerivAt_id z).sub_const u).const_mul κ
  exact hd.deriv

namespace IsCollarCut

variable {a c : ℕ} {P : FramedTangleB a c} {b e : ℝ} {A B : Fin a → ℝ → ℝ} {l : ℝ}

/-- The framed tangle that is left when the fraction `l` of two collars is cut off the framed
tangle `P` and the heights are stretched back, for collars at whose cuts the framing of `P` is
the blackboard framing: the framing vectors of `P` are carried along by the stretching. -/
noncomputable def framedTangle (h : IsCollarCut P.toTangleB b e A B)
    (hfr : ∀ i, ∀ l ∈ Icc (0 : ℝ) 1,
      P.arcFrame i (A i l) = (0, -1, 0) ∧ P.arcFrame i (B i l) = (0, -1, 0))
    (l : ℝ) (hl : l ∈ Icc (0 : ℝ) 1) : FramedTangleB a c where
  toTangleB := h.tangle l hl
  arcFrame i t := ((P.arcFrame i ((B i l - A i l) * t + A i l)).1,
    (P.arcFrame i ((B i l - A i l) * t + A i l)).2.1,
    cutSlope P.height b e l * (P.arcFrame i ((B i l - A i l) * t + A i l)).2.2)
  circleFrame j t := ((P.circleFrame j t).1, (P.circleFrame j t).2.1,
    cutSlope P.height b e l * (P.circleFrame j t).2.2)
  arcFrame_not_tangent i t ht r he := by
    have he' : (deriv (fun x : ℝ => x) (P.arc i ((B i l - A i l) * t + A i l)).1 *
          (P.arcFrame i ((B i l - A i l) * t + A i l)).1,
        (P.arcFrame i ((B i l - A i l) * t + A i l)).2.1,
        deriv (fun z : ℝ => cutSlope P.height b e l * (z - l * b))
          (P.arc i ((B i l - A i l) * t + A i l)).2.2 *
          (P.arcFrame i ((B i l - A i l) * t + A i l)).2.2) =
        r • deriv (fun t => ((P.arc i ((B i l - A i l) * t + A i l)).1,
          (P.arc i ((B i l - A i l) * t + A i l)).2.1,
          cutSlope P.height b e l * ((P.arc i ((B i l - A i l) * t + A i l)).2.2 - l * b))) t := by
      rw [deriv_id'', one_mul, deriv_mul_sub]
      exact he
    have h1 := FramedTangleB.eq_smul_deriv_of_scaleFrame (f := fun x => x)
      (g := fun z => cutSlope P.height b e l * (z - l * b)) isIncrDiffeo_id
      (isIncrDiffeo_mul_sub (h.slope_pos hl) _)
      (γ := fun t => P.arc i ((B i l - A i l) * t + A i l))
      ((P.arc_contDiff i).comp ((contDiff_const.mul contDiff_id).add contDiff_const)) he'
    rw [deriv_comp_affine, smul_smul] at h1
    exact P.arcFrame_not_tangent i _ (h.time_mem_Icc hl i ht) _ h1
  arcFrame_zero i := by
    show ((P.arcFrame i ((B i l - A i l) * 0 + A i l)).1,
      (P.arcFrame i ((B i l - A i l) * 0 + A i l)).2.1,
      cutSlope P.height b e l * (P.arcFrame i ((B i l - A i l) * 0 + A i l)).2.2) = _
    rw [mul_zero, zero_add, (hfr i l hl).1, mul_zero]
  arcFrame_one i := by
    show ((P.arcFrame i ((B i l - A i l) * 1 + A i l)).1,
      (P.arcFrame i ((B i l - A i l) * 1 + A i l)).2.1,
      cutSlope P.height b e l * (P.arcFrame i ((B i l - A i l) * 1 + A i l)).2.2) = _
    rw [mul_one, sub_add_cancel, (hfr i l hl).2, mul_zero]
  arcFrame_contDiff i := by
    have hν : ContDiff ℝ ∞ fun t => P.arcFrame i ((B i l - A i l) * t + A i l) :=
      (P.arcFrame_contDiff i).comp ((contDiff_const.mul contDiff_id).add contDiff_const)
    exact hν.fst.prodMk (hν.snd.fst.prodMk (contDiff_const.mul hν.snd.snd))
  circleFrame_not_tangent j t r he := by
    have he' : (deriv (fun x : ℝ => x) (P.circle j t).1 * (P.circleFrame j t).1,
        (P.circleFrame j t).2.1,
        deriv (fun z : ℝ => cutSlope P.height b e l * (z - l * b)) (P.circle j t).2.2 *
          (P.circleFrame j t).2.2) =
        r • deriv (fun t => ((P.circle j t).1, (P.circle j t).2.1,
          cutSlope P.height b e l * ((P.circle j t).2.2 - l * b))) t := by
      rw [deriv_id'', one_mul, deriv_mul_sub]
      exact he
    exact P.circleFrame_not_tangent j t r (FramedTangleB.eq_smul_deriv_of_scaleFrame
      (f := fun x => x) (g := fun z => cutSlope P.height b e l * (z - l * b)) isIncrDiffeo_id
      (isIncrDiffeo_mul_sub (h.slope_pos hl) _) (P.circle_contDiff j) he')
  circleFrame_periodic j t := by
    show ((P.circleFrame j (t + 1)).1, (P.circleFrame j (t + 1)).2.1,
      cutSlope P.height b e l * (P.circleFrame j (t + 1)).2.2) = _
    rw [P.circleFrame_periodic j t]
  circleFrame_contDiff j :=
    (P.circleFrame_contDiff j).fst.prodMk ((P.circleFrame_contDiff j).snd.fst.prodMk
      (contDiff_const.mul (P.circleFrame_contDiff j).snd.snd))

/-- The framed tangle left after the cut depends on the fraction only. -/
theorem framedTangle_congr (h : IsCollarCut P.toTangleB b e A B)
    (hfr : ∀ i, ∀ l ∈ Icc (0 : ℝ) 1,
      P.arcFrame i (A i l) = (0, -1, 0) ∧ P.arcFrame i (B i l) = (0, -1, 0))
    {l l' : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) (hl' : l' ∈ Icc (0 : ℝ) 1) (hll : l = l') :
    h.framedTangle hfr l hl = h.framedTangle hfr l' hl' := by
  subst hll
  rfl

/-- Before anything is cut off, the framed tangle is `P` rescaled to the height it has at the
end. -/
theorem isRescaling_framedTangle_zero (h : IsCollarCut P.toTangleB b e A B)
    (hfr : ∀ i, ∀ l ∈ Icc (0 : ℝ) 1,
      P.arcFrame i (A i l) = (0, -1, 0) ∧ P.arcFrame i (B i l) = (0, -1, 0)) :
    P.IsRescaling (h.framedTangle hfr 0 ⟨le_rfl, zero_le_one⟩) := by
  refine ⟨fun x => x, fun z => cutSlope P.height b e 0 * (z - 0 * b),
    h.isRescalingVia_tangle_zero, fun i t => ?_, fun j t => ?_⟩
  · show ((P.arcFrame i ((B i 0 - A i 0) * t + A i 0)).1,
      (P.arcFrame i ((B i 0 - A i 0) * t + A i 0)).2.1,
      cutSlope P.height b e 0 * (P.arcFrame i ((B i 0 - A i 0) * t + A i 0)).2.2) = _
    rw [h.left_zero, h.right_zero, sub_zero, one_mul, add_zero, deriv_id'', one_mul,
      deriv_mul_sub]
  · show ((P.circleFrame j t).1, (P.circleFrame j t).2.1,
      cutSlope P.height b e 0 * (P.circleFrame j t).2.2) = _
    rw [deriv_id'', one_mul, deriv_mul_sub]

/-- The framed tangles left when a growing fraction of the collars is cut off form a smooth
family. -/
theorem isSmoothFamily_framedTangle (h : IsCollarCut P.toTangleB b e A B)
    (hfr : ∀ i, ∀ l ∈ Icc (0 : ℝ) 1,
      P.arcFrame i (A i l) = (0, -1, 0) ∧ P.arcFrame i (B i l) = (0, -1, 0)) :
    FramedTangleB.IsSmoothFamily fun s =>
      h.framedTangle hfr (Real.smoothTransition s) (smoothTransition_mem_Icc s) := by
  have hκ := h.contDiff_cutSlope
  refine ⟨h.isSmoothFamily_tangle, fun i => ?_, fun j => ?_⟩
  · have hν := (P.arcFrame_contDiff i).comp (h.contDiff_time i)
    exact hν.fst.prodMk (hν.snd.fst.prodMk (hκ.mul hν.snd.snd))
  · have hν : ContDiff ℝ ∞ fun p : ℝ × ℝ => P.circleFrame j p.2 :=
      (P.circleFrame_contDiff j).comp contDiff_snd
    exact hν.fst.prodMk (hν.snd.fst.prodMk (hκ.mul hν.snd.snd))

/-- **Cutting collars off a framed tangle.**  The framed tangle that is left when two collars,
at whose cuts the framing is the blackboard framing, are cut off `P`, moved down by the
thickness of the lower collar, is isotopic to `P`. -/
theorem exists_framed_isotopic (h : IsCollarCut P.toTangleB b e A B)
    (hfr : ∀ i, ∀ l ∈ Icc (0 : ℝ) 1,
      P.arcFrame i (A i l) = (0, -1, 0) ∧ P.arcFrame i (B i l) = (0, -1, 0)) :
    ∃ T' : FramedTangleB a c, T'.width = P.width ∧ T'.height = P.height - b - e ∧
      (∀ i t, T'.arc i t = P.arc i ((B i 1 - A i 1) * t + A i 1) + (0, 0, -b)) ∧
      (∀ j t, T'.circle j t = P.circle j t + (0, 0, -b)) ∧
      (∀ i t, T'.arcFrame i t = P.arcFrame i ((B i 1 - A i 1) * t + A i 1)) ∧
      (∀ j t, T'.circleFrame j t = P.circleFrame j t) ∧ P.IsotopicB T' := by
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hone := h.cutSlope_one
  refine ⟨h.framedTangle hfr 1 m1, rfl, rfl, fun i t => ?_, fun j t => ?_, fun i t => ?_,
    fun j t => ?_, h.framedTangle hfr 0 m0, h.isRescaling_framedTangle_zero hfr,
    fun s => h.framedTangle hfr (Real.smoothTransition s) (smoothTransition_mem_Icc s),
    h.isSmoothFamily_framedTangle hfr, h.hasFixedEnds_tangle, ?_, ?_⟩
  · show ((P.arc i ((B i 1 - A i 1) * t + A i 1)).1, (P.arc i ((B i 1 - A i 1) * t + A i 1)).2.1,
      cutSlope P.height b e 1 * ((P.arc i ((B i 1 - A i 1) * t + A i 1)).2.2 - 1 * b)) = _
    rw [hone, one_mul, one_mul]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [sub_eq_add_neg]
  · show ((P.circle j t).1, (P.circle j t).2.1,
      cutSlope P.height b e 1 * ((P.circle j t).2.2 - 1 * b)) = _
    rw [hone, one_mul, one_mul]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [sub_eq_add_neg]
  · show ((P.arcFrame i ((B i 1 - A i 1) * t + A i 1)).1,
      (P.arcFrame i ((B i 1 - A i 1) * t + A i 1)).2.1,
      cutSlope P.height b e 1 * (P.arcFrame i ((B i 1 - A i 1) * t + A i 1)).2.2) = _
    rw [hone, one_mul]
  · show ((P.circleFrame j t).1, (P.circleFrame j t).2.1,
      cutSlope P.height b e 1 * (P.circleFrame j t).2.2) = _
    rw [hone, one_mul]
  · show (h.framedTangle hfr 0 m0).IsReparam
      (h.framedTangle hfr (Real.smoothTransition 0) (smoothTransition_mem_Icc 0))
    rw [h.framedTangle_congr hfr (smoothTransition_mem_Icc 0) m0 Real.smoothTransition.zero]
    exact FramedTangleB.IsReparam.refl _
  · show (h.framedTangle hfr (Real.smoothTransition 1) (smoothTransition_mem_Icc 1)).IsReparam
      (h.framedTangle hfr 1 m1)
    rw [h.framedTangle_congr hfr (smoothTransition_mem_Icc 1) m1 Real.smoothTransition.one]
    exact FramedTangleB.IsReparam.refl _

end IsCollarCut

end TangleB

namespace FramedTangleB

variable {a c : ℕ}

/-- **Vertical collars with the blackboard framing can be cut off.**  Let the framed tangle `P`
have vertical collars about the framed tangle `T`, carry the framing of `T`, moved up, and carry
the framing `(0, -1, 0)` in the collars.  Then `P` is isotopic to `T`. -/
theorem isotopic_of_hasCollars {P T : FramedTangleB a c} {b e : ℝ}
    (h : TangleB.HasCollars P.toTangleB T.toTangleB b e)
    (hsub : ∀ q ∈ ({q | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, q = (T.arc i t, T.arcFrame i t)} ∪
        {q | ∃ j, ∃ t : ℝ, q = (T.circle j t, T.circleFrame j t)} :
          Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))),
      (q.1 + (0, 0, b), q.2) ∈
        ({q | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, q = (P.arc i t, P.arcFrame i t)} ∪
          {q | ∃ j, ∃ t : ℝ, q = (P.circle j t, P.circleFrame j t)} :
            Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))))
    (hcol : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      (P.arc i t).2.2 ≤ b ∨ T.height + b ≤ (P.arc i t).2.2 → P.arcFrame i t = (0, -1, 0)) :
    P.IsotopicB T := by
  have hPe : P.height - e = T.height + b := by rw [h.height_eq]; ring
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨A, B, hcut, hS⟩ := h.exists_isCollarCut
  have hfr : ∀ i, ∀ l ∈ Icc (0 : ℝ) 1,
      P.arcFrame i (A i l) = (0, -1, 0) ∧ P.arcFrame i (B i l) = (0, -1, 0) := by
    intro i l hl
    have h1 := hcut.left_nonneg i l hl
    have h2 := hcut.left_lt_right i l hl
    have h3 := hcut.right_le_one i l hl
    have hlb : l * b ≤ b := mul_le_of_le_one_left h.bot_nonneg hl.2
    have hle : l * e ≤ e := mul_le_of_le_one_left h.top_nonneg hl.2
    constructor
    · refine hcol i _ ⟨h1, h2.le.trans h3⟩ ?_
      rcases (hcut.arc_left i l hl).2.2 with ⟨-, hz⟩ | ⟨-, hz⟩
      · left
        rw [hz]
        exact hlb
      · right
        rw [hz]
        linarith
    · refine hcol i _ ⟨h1.trans h2.le, h3⟩ ?_
      rcases (hcut.arc_right i l hl).2.2 with ⟨-, hz⟩ | ⟨-, hz⟩
      · left
        rw [hz]
        exact hlb
      · right
        rw [hz]
        linarith
  obtain ⟨T', hw', hh', harc, hcirc, hfa, hfc, hiso⟩ := hcut.exists_framed_isotopic hfr
  obtain ⟨σ, τ, φ, ψ, hvia⟩ := TangleB.isReparam_of_collarCut
    (fun i => hcut.left_lt_right i 1 m1) hS h.width_eq h.height_eq h.add_mem h.mid_mem hw' hh'
    harc hcirc
  have hadd : ∀ p : ℝ × ℝ × ℝ, p + (0, 0, -b) + (0, 0, b) = p := fun p => by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
  refine hiso.trans (IsReparam.fixedEndIsotopic
    ⟨σ, τ, φ, ψ, hvia, fun i t ht => ?_, fun j t => ?_⟩).isotopic
  · have hφ : φ i t ∈ Icc (0 : ℝ) 1 :=
      (hvia.arc_diffeo i).mem_Icc (hvia.arc_zero i) (hvia.arc_one i) ht
    have hτ := hcut.time_mem_Icc m1 i hφ
    have hp : T.arc (σ i) t + (0, 0, b) = P.arc i ((B i 1 - A i 1) * φ i t + A i 1) := by
      rw [hvia.arc_eq i ht, harc, hadd]
    rw [hfa]
    rcases hsub _ (Or.inl ⟨σ i, t, ht, rfl⟩) with ⟨i', t', ht', he⟩ | ⟨j', t', he⟩
    · obtain ⟨rfl, rfl⟩ := P.arc_injective i i' _ hτ _ ht' (hp.symm.trans (congrArg Prod.fst he))
      exact congrArg Prod.snd he
    · exact absurd (hp.symm.trans (congrArg Prod.fst he)) (P.arc_ne_circle i j' _ hτ t')
  · have hp : T.circle (τ j) t + (0, 0, b) = P.circle j (ψ j t) := by
      rw [hvia.circle_eq j t, hcirc, hadd]
    rw [hfc]
    rcases hsub _ (Or.inr ⟨τ j, t, rfl⟩) with ⟨i', t', ht', he⟩ | ⟨j', t', he⟩
    · exact absurd (hp.symm.trans (congrArg Prod.fst he)).symm (P.arc_ne_circle i' j _ ht' _)
    · exact (congrArg Prod.snd he).trans
        (P.circleFrame_eq_of_circle_eq (hp.symm.trans (congrArg Prod.fst he))).symm

variable {a₂ c₂ : ℕ} {T P : FramedTangleB a c} {S : FramedTangleB a₂ c₂}

/-- **The identity law on the right for framed tangles**, for a lower factor whose velocities
are all vertical and whose framing is the blackboard framing: every product of a framed tangle
`T` with such a framed tangle below it is isotopic to `T`. -/
theorem isotopic_of_isProduct_vertical_right (h : T.toTangleB.IsProduct S.toTangleB P.toTangleB)
    (hS : ∀ q ∈ S.toTangleB.orientedCarrier, q.2.1 = 0 ∧ q.2.2.1 = 0) (hSb : S.IsBlackboard)
    (hfr : ({q | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, q = (P.arc i t, P.arcFrame i t)} ∪
        {q | ∃ j, ∃ t : ℝ, q = (P.circle j t, P.circleFrame j t)} :
          Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) =
      ({q | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, q = (S.arc i t, S.arcFrame i t)} ∪
        {q | ∃ j, ∃ t : ℝ, q = (S.circle j t, S.circleFrame j t)}) ∪
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (0, 0, S.height), q.2)) ''
        ({q | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, q = (T.arc i t, T.arcFrame i t)} ∪
          {q | ∃ j, ∃ t : ℝ, q = (T.circle j t, T.circleFrame j t)})) :
    P.IsotopicB T := by
  refine isotopic_of_hasCollars (h.hasCollars_right hS) (fun q hq => ?_) (fun i t ht hz => ?_)
  · rw [hfr]
    exact Or.inr ⟨q, hq, rfl⟩
  · rcases hz with hz | hz
    · have hmem : (P.arc i t, P.arcFrame i t) ∈
          ({q | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, q = (P.arc i t, P.arcFrame i t)} ∪
            {q | ∃ j, ∃ t : ℝ, q = (P.circle j t, P.circleFrame j t)} :
              Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) := Or.inl ⟨i, t, ht, rfl⟩
      rw [hfr] at hmem
      rcases hmem with (⟨i', t', ht', he⟩ | ⟨j', t', he⟩) |
        ⟨q, ⟨i', t', ht', rfl⟩ | ⟨j', t', rfl⟩, he⟩
      · exact (congrArg Prod.snd he).trans (hSb.1 i' t' ht')
      · exact (congrArg Prod.snd he).trans (hSb.2 j' t')
      · have he1 : (T.arc i' t').2.2 + S.height = (P.arc i t).2.2 :=
          congrArg (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => q.1.2.2) he
        exact (congrArg Prod.snd he).symm.trans
          (T.arcFrame_eq_of_face i' ht' (Or.inl (by linarith)))
      · have he1 : (T.circle j' t').2.2 + S.height = (P.arc i t).2.2 :=
          congrArg (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => q.1.2.2) he
        obtain ⟨-, -, -, -, p5, -⟩ := T.circle_mem_openBox j' t'
        exact absurd hz (not_le.2 (by linarith))
    · exact P.arcFrame_eq_of_face i ht (Or.inr (by rw [h.height_eq]; exact hz))

/-- **The identity law on the left for framed tangles**, for an upper factor whose velocities
are all vertical and whose framing is the blackboard framing: every product of such a framed
tangle with a framed tangle `T` below it is isotopic to `T`. -/
theorem isotopic_of_isProduct_vertical_left (h : S.toTangleB.IsProduct T.toTangleB P.toTangleB)
    (hS : ∀ q ∈ S.toTangleB.orientedCarrier, q.2.1 = 0 ∧ q.2.2.1 = 0) (hSb : S.IsBlackboard)
    (hfr : ({q | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, q = (P.arc i t, P.arcFrame i t)} ∪
        {q | ∃ j, ∃ t : ℝ, q = (P.circle j t, P.circleFrame j t)} :
          Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) =
      ({q | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, q = (T.arc i t, T.arcFrame i t)} ∪
        {q | ∃ j, ∃ t : ℝ, q = (T.circle j t, T.circleFrame j t)}) ∪
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (0, 0, T.height), q.2)) ''
        ({q | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, q = (S.arc i t, S.arcFrame i t)} ∪
          {q | ∃ j, ∃ t : ℝ, q = (S.circle j t, S.circleFrame j t)})) :
    P.IsotopicB T := by
  refine isotopic_of_hasCollars (h.hasCollars_left hS) (fun q hq => ?_) (fun i t ht hz => ?_)
  · have e0 : (q.1 + ((0 : ℝ), (0 : ℝ), (0 : ℝ)), q.2) = q := by
      rw [show ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = 0 from rfl, add_zero]
    rw [hfr, e0]
    exact Or.inl hq
  · rcases hz with hz | hz
    · exact P.arcFrame_eq_of_face i ht (Or.inl hz)
    · have hmem : (P.arc i t, P.arcFrame i t) ∈
          ({q | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, q = (P.arc i t, P.arcFrame i t)} ∪
            {q | ∃ j, ∃ t : ℝ, q = (P.circle j t, P.circleFrame j t)} :
              Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) := Or.inl ⟨i, t, ht, rfl⟩
      rw [hfr] at hmem
      rcases hmem with (⟨i', t', ht', he⟩ | ⟨j', t', he⟩) |
        ⟨q, ⟨i', t', ht', rfl⟩ | ⟨j', t', rfl⟩, he⟩
      · have he1 : P.arc i t = T.arc i' t' := congrArg Prod.fst he
        rw [he1] at hz
        exact (congrArg Prod.snd he).trans
          (T.arcFrame_eq_of_face i' ht' (Or.inr (by linarith)))
      · have he1 : P.arc i t = T.circle j' t' := congrArg Prod.fst he
        rw [he1] at hz
        obtain ⟨-, -, -, -, -, p6⟩ := T.circle_mem_openBox j' t'
        exact absurd hz (not_le.2 (by linarith))
      · exact (congrArg Prod.snd he).symm.trans (hSb.1 i' t' ht')
      · exact (congrArg Prod.snd he).symm.trans (hSb.2 j' t')

end FramedTangleB
