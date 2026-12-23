import Canon.Other.Proofs.Lemmas.Knot.PlaneMove.ArcSlots
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.Constancy

/-!
# Motions that keep a further circle

A column has a motion that also keeps any circle apart from its rim which the slices cross cleanly
where the picture is in general position: the velocities of the two are blended, so that the
result is tangent to both circles. So a disc beside the one of the column is kept, and two nested
columns have a common motion.

## Main results

* `LinkCobordism.IsColumn.exists_motion_keeping`;
* `LinkCobordism.IsColumn.exists_nested_motion`.
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c c' c₀ : ℝ × ℝ} {r r' ρ a b : ℝ}

/-- A disc inside another one has fewer moving points, as a part of the picture. -/
theorem IsMovingPart.mono (h : openRoundDisc c' r' ⊆ openRoundDisc c r) {P : ℝ × ℝ}
    (hP : T.IsMovingPart c r a b P) : T.IsMovingPart c' r' a b P :=
  hP.imp_left fun hP' h' => hP' (h h')

/-- A motion of a column that keeps a larger disc, as a motion of the column of that disc. -/
def ColumnMotion.widen (M : T.ColumnMotion c' r' c₀ ρ a b)
    (h : openRoundDisc c' r' ⊆ openRoundDisc c r)
    (hkeep : (∀ t x, (M.planeFlow t x).1 ∈ openRoundDisc c r ↔ x.1 ∈ openRoundDisc c r) ∧
      (∀ t x, (M.planeFlow t x).1 ∈ roundDisc c r ↔ x.1 ∈ roundDisc c r) ∧
      ∀ x θ, x.1 = circlePlanePoint c r θ → ∃ φ : ℝ → ℝ, Continuous φ ∧ φ 0 = θ ∧
        ∀ u, (M.planeFlow u x).1 = circlePlanePoint c r (φ u)) :
    T.ColumnMotion c r c₀ ρ a b :=
  { M with
    mem_openRoundDisc_iff := hkeep.1
    mem_roundDisc_iff := hkeep.2.1
    exists_angle := hkeep.2.2
    field_mem := fun p hp ht hout => M.field_mem p hp ht (hout.mono h)
    eventually_flow_mem := fun p hp ht hout => M.eventually_flow_mem p hp ht (hout.mono h) }

/-- **A motion of a column keeps a further circle.** The circle is apart from the rim, the slices
cross it transversally, at no two points over one, and it lies in the large disc. -/
theorem IsColumn.exists_motion_keeping (hcol' : T.IsColumn c' r' a b) (hr : 0 < r)
    (hrimT : ∀ p ∈ T.carrier, p.2 ∈ Icc a b →
      ((p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2) →
      ∀ v ∈ tangentSpan T.carrier p, v.2 = 0 →
        (p.1 0 - c.1) * v.1 0 + (p.1 1 - c.2) * v.1 1 = 0 → v = 0)
    (hrimI : ∀ p ∈ T.carrier, ∀ q ∈ T.carrier, p.2 ∈ Icc a b →
      ((p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2) →
      p.2 = q.2 → shadowPoint p = shadowPoint q → p = q)
    (hapart : ∀ P : ℝ × ℝ, (P.1 - c'.1) ^ 2 + (P.2 - c'.2) ^ 2 = r' ^ 2 →
      (P.1 - c.1) ^ 2 + (P.2 - c.2) ^ 2 ≠ r ^ 2)
    (hbig : ∀ p ∈ T.carrier, p.2 ∈ Icc a b → shadowPoint p ∈ openRoundDisc c₀ ρ)
    (hsub : roundDisc c r ⊆ openRoundDisc c₀ ρ) (hsub' : roundDisc c' r' ⊆ openRoundDisc c₀ ρ) :
    ∃ M : T.ColumnMotion c' r' c₀ ρ a b,
      (∀ t x, (M.planeFlow t x).1 ∈ openRoundDisc c r ↔ x.1 ∈ openRoundDisc c r) ∧
      (∀ t x, (M.planeFlow t x).1 ∈ roundDisc c r ↔ x.1 ∈ roundDisc c r) ∧
      ∀ x θ, x.1 = circlePlanePoint c r θ → ∃ φ : ℝ → ℝ, Continuous φ ∧ φ 0 = θ ∧
        ∀ u, (M.planeFlow u x).1 = circlePlanePoint c r (φ u) := by
  set U : Set (ℝ × ℝ) := {P | T.IsMovingPart c' r' a b P}
  have hgen : ∀ τ ∈ Icc a b, T.IsGenericOver τ U := fun τ hτ => hcol'.generic_moving hτ
  obtain ⟨X, O, hX, hXc, hO, hZO, hrim, hfar, htan⟩ :=
    exists_planeField hrimT hrimI hbig hsub isClosed_isMovingPart hgen
  obtain ⟨X', O', hX', hXc', hO', hZO', hrim', hfar', htan'⟩ :=
    exists_planeField hcol'.rim_transverse hcol'.rim_injective hbig hsub' isClosed_isMovingPart hgen
  -- a weight that is zero on the circle and one on the rim
  let g : ℝ × ℝ → ℝ := fun P => ((P.1 - c.1) ^ 2 + (P.2 - c.2) ^ 2 - r ^ 2) ^ 2
  obtain ⟨η, hη, hle⟩ : ∃ η > 0, ∀ P ∈ {P : ℝ × ℝ |
      (P.1 - c'.1) ^ 2 + (P.2 - c'.2) ^ 2 = r' ^ 2}, η ≤ g P :=
    ((isCompact_roundDisc c' r').of_isClosed_subset (isClosed_eq (by fun_prop) continuous_const)
      fun P hP => le_of_eq (α := ℝ) hP).exists_forall_le' (by fun_prop) fun P hP =>
        pow_two_pos_of_ne_zero (sub_ne_zero.2 (hapart P hP))
  let χ : (ℝ × ℝ) × ℝ → ℝ := fun x => Real.smoothTransition (g x.1 / η)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (by fun_prop)
  let Y : (ℝ × ℝ) × ℝ → ℝ × ℝ := fun x => (1 - χ x) • X x + χ x • X' x
  have hY : ContDiff ℝ ∞ Y := ((contDiff_const.sub hχ).smul hX).add (hχ.smul hX')
  have hYc : HasCompactSupport Y := HasCompactSupport.intro (hXc.isCompact.union hXc'.isCompact)
    fun x hx => by
      rw [mem_union, not_or] at hx
      simp [Y, image_eq_zero_of_notMem_tsupport hx.1, image_eq_zero_of_notMem_tsupport hx.2]
  have hYrim : ∀ x, (x.1.1 - c.1) ^ 2 + (x.1.2 - c.2) ^ 2 = r ^ 2 →
      (x.1.1 - c.1) * (Y x).1 + (x.1.2 - c.2) * (Y x).2 = 0 := fun x hx => by
    have : χ x = 0 := Real.smoothTransition.zero_of_nonpos (by simp [g, hx])
    simpa [Y, this] using hrim x hx
  have hYrim' : ∀ x, (x.1.1 - c'.1) ^ 2 + (x.1.2 - c'.2) ^ 2 = r' ^ 2 →
      (x.1.1 - c'.1) * (Y x).1 + (x.1.2 - c'.2) * (Y x).2 = 0 := fun x hx => by
    have : χ x = 1 := Real.smoothTransition.one_of_one_le ((one_le_div hη).2 (hle x.1 hx))
    simpa [Y, this] using hrim' x hx
  have hYfar : ∀ x, x.1 ∉ openRoundDisc c₀ ρ → Y x = 0 := fun x hx => by
    simp [Y, hfar x hx, hfar' x hx]
  obtain ⟨M, hM⟩ := hcol'.exists_motion_of_planeField hY hYc (hO.inter hO')
    (subset_inter hZO hZO') hYrim' hYfar fun p hp hpO => by
      obtain ⟨z, hz⟩ := htan p hp hpO.1
      obtain ⟨z', hz'⟩ := htan' p hp hpO.2
      refine ⟨(1 - χ (shadowTime p)) * z + χ (shadowTime p) * z', ?_⟩
      convert add_mem (Submodule.smul_mem _ (1 - χ (shadowTime p)) hz)
        (Submodule.smul_mem _ (χ (shadowTime p)) hz') using 1
      refine Prod.ext ?_ (by simp [liftVelocity])
      ext j
      fin_cases j <;> simp [liftVelocity, Y]
  exact ⟨M, hM hr hYrim⟩

/-- **Nested columns have a common motion.** -/
theorem IsColumn.exists_nested_motion (hcol : T.IsColumn c r a b) (hcol' : T.IsColumn c' r' a b)
    (hin : roundDisc c' r' ⊆ openRoundDisc c r)
    (hbig : ∀ p ∈ T.carrier, p.2 ∈ Icc a b → shadowPoint p ∈ openRoundDisc c₀ ρ)
    (hsub : roundDisc c r ⊆ openRoundDisc c₀ ρ) :
    ∃ (M : T.ColumnMotion c r c₀ ρ a b) (M' : T.ColumnMotion c' r' c₀ ρ a b),
      M.planeMap = M'.planeMap ∧ M.spaceMap = M'.spaceMap ∧
        ∀ u x, (M'.planeFlow u x).1 ∈ roundDisc c r ↔ x.1 ∈ roundDisc c r := by
  have hopen : openRoundDisc c' r' ⊆ openRoundDisc c r := fun P hP => hin (le_of_lt (α := ℝ) hP)
  obtain ⟨M', hM'⟩ := hcol'.exists_motion_keeping hcol.radius_pos hcol.rim_transverse
    hcol.rim_injective (fun P hP => (show _ < r ^ 2 from hin (le_of_eq (α := ℝ) hP)).ne) hbig hsub
    fun P hP => hsub (le_of_lt (α := ℝ) (hin hP))
  exact ⟨M'.widen hopen hM', M', rfl, rfl, hM'.2.1⟩

end Canon.LinkCobordism
