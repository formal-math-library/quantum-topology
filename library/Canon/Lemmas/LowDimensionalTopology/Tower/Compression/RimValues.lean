/-
Values of a labelling of a surface on the regions beside a disc with its rim in it.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Compression.Essential
import Canon.Lemmas.LowDimensionalTopology.Tower.Compression.Push

/-!
# Values along the regions beside a rim

A labelling of a surface with values in a group is spread over the darts of the complex cut along
the surface and along a disc on the side `b`: a dart on the side of an arc of the surface starts
and ends with the values of that arc, the values in between are one chosen for the arc, and the
copies of the disc carry the identity. The values agree where one dart follows another, and their
steps agree from glued regions when those chosen for glued arcs match.

## Main results

* `NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsFlatLabelling.exists_midValue`.
* `NormalSurfaces.Knottedness.PatternedComplex.Pattern.rimValue_cutNext` and
  `NormalSurfaces.Knottedness.PatternedComplex.Pattern.rimValue_across`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv

variable {C : PatternedComplex} {P : C.Pattern} {G : Type} [Group G] {ψ : Point P.count → G}

/-- The side of a flat labelling seen from the glued polygon. -/
theorem IsFlatLabelling.step_glue (hψ : IsFlatLabelling P ψ) (p : Point P.count) :
    (ψ (P.gluePoint (P.arc p)))⁻¹ * ψ (P.arc (P.gluePoint (P.arc p))) =
      (ψ (P.arc p))⁻¹ * ψ p := by
  simpa only [P.arc_arc] using hψ.2 (P.arc p)

/-- A point is not the glued point of the other end of its arc. -/
theorem gluePoint_arc_ne {p : Point P.count} (hk : C.kind p.1 = .glued) :
    P.gluePoint (P.arc p) ≠ p := fun e => by
  refine C.glue_not_sameCycle (P.arc p).1 ((P.kind_arc p).trans hk) ?_
  rw [← P.fst_gluePoint, e]
  exact (P.sameRegion_arc p).symm

/-- **Values in the middle of the arcs**, taken at opposite ends on glued arcs. -/
theorem IsFlatLabelling.exists_midValue (hψ : IsFlatLabelling P ψ) :
    ∃ mid : Point P.count → G, ∀ p, C.kind p.1 = .glued →
      (ψ (P.gluePoint (P.arc p)))⁻¹ * mid (P.gluePoint (P.arc p)) =
        (ψ (P.arc p))⁻¹ * mid p := by
  classical
  let n := Fintype.equivFin (Point P.count)
  refine ⟨fun p => if n p ≤ n (P.gluePoint (P.arc p)) then ψ (P.arc p) else ψ p,
    fun p hk => ?_⟩
  have hback : P.gluePoint (P.arc (P.gluePoint (P.arc p))) = p := by
    rw [P.arc_gluePoint, P.arc_arc, P.gluePoint_gluePoint]
  have hne : n p ≠ n (P.gluePoint (P.arc p)) := fun e => gluePoint_arc_ne hk (n.injective e).symm
  simp only [hback]
  by_cases hle : n p ≤ n (P.gluePoint (P.arc p))
  · rw [if_pos hle, if_neg fun e => hne (le_antisymm hle e), inv_mul_cancel, inv_mul_cancel]
  · rw [if_neg hle, if_pos (le_of_not_ge hle)]
    exact hψ.step_glue p

/-- The value at the point of a dart of a new lake. -/
def newLakeValue (f : Point P.count → G) : P.CutDart → G
  | .beside p => f p
  | _ => 1

variable (D : (C.cut P).Pattern) (ψ) (mid : Point P.count → G)

open Classical in
/-- The values at the tails and at the heads of the darts of the complex cut twice. -/
noncomputable def rimValue : D.CutDart → Bool → G
  | .seg y, false =>
    if y.2.1 = 0 then newLakeValue (fun p => ψ (P.arc p)) ((cutEquiv P).symm y.1)
    else newLakeValue mid ((cutEquiv P).symm y.1)
  | .seg y, true =>
    if y.2.1 < D.count y.1 then newLakeValue mid ((cutEquiv P).symm y.1)
    else newLakeValue ψ ((cutEquiv P).symm y.1)
  | .along q, false => newLakeValue mid (cutDart q)
  | .along q, true => newLakeValue mid (cutDart (D.arc q))
  | .beside _, _ => 1

variable {D ψ mid} {s : Point P.count → Bool} {b : Bool}

/-- The values agree where a dart follows another. -/
theorem rimValue_cutNext (hψ : IsFlatLabelling P ψ)
    {u : D.CutDart} (hu : InPushSet D s b u) :
    rimValue ψ D mid (D.cutNext u) false = rimValue ψ D mid u true := by
  rcases u with y | q | q
  · by_cases hlt : y.2.1 < D.count y.1
    · rw [D.cutNext_seg_eq_along (q := ⟨y.1, ⟨y.2.1, hlt⟩⟩) rfl rfl]
      simp only [rimValue, if_pos hlt]
      rfl
    · have := y.2.2
      rw [D.cutNext_seg_eq_seg (y := ⟨(C.cut P).next y.1, 0⟩) (by omega) rfl rfl]
      simp only [rimValue, if_neg hlt, Fin.val_zero, ↓reduceIte]
      obtain ⟨v, hv⟩ := (cutEquiv P).surjective y.1
      replace hu : OnSide s b ((cutEquiv P).symm y.1) := hu
      rw [← hv, Equiv.symm_apply_apply] at hu
      rw [← hv, cut_next, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      rcases v with x | p | p
      · exact hu.elim
      · exact hu.elim
      · show ψ (P.arc (P.arc (P.flipPoint p))) = ψ p
        rw [P.arc_arc, hψ.1]
  · simp only [cutNext, rimValue, Point.place, Fin.val_succ, Nat.add_one_ne_zero, ↓reduceIte]
    rfl
  · rfl

/-- **Glued regions see one step.** -/
theorem rimValue_across (hψ : IsFlatLabelling P ψ)
    (hmid : ∀ p, C.kind p.1 = .glued →
      (ψ (P.gluePoint (P.arc p)))⁻¹ * mid (P.gluePoint (P.arc p)) = (ψ (P.arc p))⁻¹ * mid p)
    {u : D.CutDart} (hu : InPushSet D s b u) (hflip : ¬ InPushSet D s b (D.cutFlip u))
    (hk : D.cutKind (D.cutFlip u) = .glued) :
    (rimValue ψ D mid (D.cutFlip (D.cutGlue (D.cutFlip u))) true)⁻¹ *
        rimValue ψ D mid (D.cutFlip (D.cutGlue (D.cutFlip u))) false =
      (rimValue ψ D mid u false)⁻¹ * rimValue ψ D mid u true := by
  rcases u with y | q | q
  · obtain ⟨v, hv⟩ := (cutEquiv P).surjective y.1
    replace hu : OnSide s b ((cutEquiv P).symm y.1) := hu
    rw [← hv, Equiv.symm_apply_apply] at hu
    rcases v with x | p | p
    · exact hu.elim
    · exact hu.elim
    have hf : (C.cut P).flip y.1 = cutEquiv P (.along p) := by rw [← hv, cut_flip]; rfl
    replace hk : (C.cut P).kind ((C.cut P).flip y.1) = .glued := hk
    have hkp : C.kind p.1 = .glued := by rwa [hf, cut_kind] at hk
    have hc : D.count ((C.cut P).flip ((C.cut P).glue ((C.cut P).flip y.1))) = D.count y.1 := by
      rw [D.count_flip, D.count_glue, D.count_flip]
    have hto : (C.cut P).flip ((C.cut P).glue ((C.cut P).flip y.1)) =
        cutEquiv P (.beside (P.gluePoint (P.arc p))) := by
      rw [hf, cut_glue, cut_flip]
      simp only [cutGlue, if_pos hkp, cutFlip]
    have := y.2.2
    have he : D.cutFlip (D.cutGlue (D.cutFlip (.seg y))) = .seg
        ⟨(C.cut P).flip ((C.cut P).glue ((C.cut P).flip y.1)),
          ⟨D.count y.1 - y.2.1, by omega⟩⟩ := by
      simp only [cutFlip, cutGlue, if_pos hk]
      refine congrArg CutDart.seg (Place.ext_val rfl ?_)
      simp only [D.count_glue, D.count_flip]
      omega
    have hA := hmid p hkp
    have hF := hψ.step_glue p
    have hB : (mid (P.gluePoint (P.arc p)))⁻¹ * ψ (P.arc (P.gluePoint (P.arc p))) =
        (mid p)⁻¹ * ψ p :=
      calc _ = ((ψ (P.gluePoint (P.arc p)))⁻¹ * mid (P.gluePoint (P.arc p)))⁻¹ *
            ((ψ (P.gluePoint (P.arc p)))⁻¹ * ψ (P.arc (P.gluePoint (P.arc p)))) := by group
        _ = ((ψ (P.arc p))⁻¹ * mid p)⁻¹ * ((ψ (P.arc p))⁻¹ * ψ p) := by rw [hA, hF]
        _ = _ := by group
    rw [he]
    simp only [rimValue]
    rw [show (cutEquiv P).symm y.1 = .beside p from (cutEquiv P).symm_apply_eq.2 hv.symm,
      show (cutEquiv P).symm ((C.cut P).flip ((C.cut P).glue ((C.cut P).flip y.1))) =
        .beside (P.gluePoint (P.arc p)) from (cutEquiv P).symm_apply_eq.2 hto, hc]
    simp only [newLakeValue]
    by_cases h0 : y.2.1 = 0 <;> by_cases h1 : y.2.1 < D.count y.1
    · rw [if_neg (show ¬ D.count y.1 - y.2.1 < D.count y.1 by omega),
        if_neg (show ¬ D.count y.1 - y.2.1 = 0 by omega), if_pos h0, if_pos h1]
      exact hA
    · rw [if_neg (show ¬ D.count y.1 - y.2.1 < D.count y.1 by omega),
        if_pos (show D.count y.1 - y.2.1 = 0 by omega), if_pos h0, if_neg h1]
      exact hF
    · rw [if_pos (show D.count y.1 - y.2.1 < D.count y.1 by omega),
        if_neg (show ¬ D.count y.1 - y.2.1 = 0 by omega), if_neg h0, if_pos h1]
      simp
    · rw [if_pos (show D.count y.1 - y.2.1 < D.count y.1 by omega),
        if_pos (show D.count y.1 - y.2.1 = 0 by omega), if_neg h0, if_neg h1]
      exact hB
  · exact absurd trivial hflip
  · replace hk : (C.cut P).kind q.1 = .glued := hk
    simp only [cutFlip, cutGlue, if_pos hk, rimValue]

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
