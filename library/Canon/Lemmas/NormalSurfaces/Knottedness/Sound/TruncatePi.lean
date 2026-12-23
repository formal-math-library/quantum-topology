/-
Cochains of an opened complex from those of its truncation.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.BridgeChain
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.SteadyCochain
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Path

/-!
# Truncation and the group of the complex

A crossing of an edge with opened bridges becomes in the truncated complex a path through the new
lakes along the edge. A cochain of the truncated complex gives one of the old complex: along an
edge the potential is the product of the regions crossed on the way to the boundary, and at the
corners of a fan it is read from the edge of the fan. So a walk that is null stays null.

## Main definitions

* `PatternedComplex.seamDart`, `PatternedComplex.truncPath`: the darts of the
  truncated complex by their names and a crossing as a path there.
* `PatternedComplex.IsOpenedStage.truncCochain`: the cochain of the old complex.

## Main results

* `PatternedComplex.IsOpenedStage.piValue_truncPath`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex} {H : Type*} [Group H]

/-- A dart of the seamed truncation by its name: `truncEquiv`, typed by the darts of the seamed
truncation so that rewriting sees through its values. -/
def seamDart {E : Fin C.size → Bool} (hE : C.IsTruncatable E) :
    C.TruncDart E ≃ Fin (C.truncateSeamed hE).size :=
  truncEquiv E

section SeamDart

variable {E : Fin C.size → Bool} (hE : C.IsTruncatable E) (u : C.TruncDart E)

/-- The flip, by names. -/
theorem seamDart_flip :
    (C.truncateSeamed hE).flip (seamDart hE u) = seamDart hE (truncFlip u) :=
  truncateSeamed_flip hE u

/-- The gluing, by names. -/
theorem seamDart_glue :
    (C.truncateSeamed hE).glue (seamDart hE u) = seamDart hE (truncGlue u) :=
  truncateSeamed_glue hE u

/-- The next dart along a rim, by names. -/
theorem seamDart_next :
    (C.truncateSeamed hE).next (seamDart hE u) = seamDart hE (truncNext hE u) :=
  truncateSeamed_next hE u

/-- The kinds, by names. -/
theorem seamDart_kind : (C.truncateSeamed hE).kind (seamDart hE u) = truncKind u :=
  truncateSeamed_kind hE u

/-- The marks, by names. -/
theorem seamDart_mark : (C.truncateSeamed hE).mark (seamDart hE u) = truncSeamMark u :=
  truncateSeamed_mark hE u

end SeamDart

/-- A crossing in the complex with the opened bridges truncated: the old crossing, then those out
of the new lakes along the edge. -/
noncomputable def truncPath (hE : C.IsTruncatable C.openBridge) (d : Fin C.size) :
    List (Fin (C.truncateSeamed hE).size) :=
  seamDart hE (.old d) ::
    (C.chainList (C.flip d)).tail.map fun x => seamDart hE (truncFlip (.old x))

namespace IsOpenedStage

variable (hC : C.IsOpenedStage) (hE : C.IsTruncatable C.openBridge) (hF : C.HasSeparateFans)
include hC

/-- The dart across the corner of a dart on a fan is on it. -/
theorem isOnFan_edgeStep {w : Fin C.size} (hw : C.kind w = .glued) (h : C.IsOnFan w) :
    C.IsOnFan (C.edgeStep w) := by
  rcases h with h | h | h
  · refine Or.inr (Or.inr ?_)
    rwa [edgeStep_apply, C.flip_flip, C.glue_glue]
  · exact Or.inl (hC.openBridge_flip h)
  · by_cases hf : C.kind (C.flip w) = .glued
    · have hr : C.ReachesBoundary w := reachesBoundary_flip_iff.1 (reachesBoundary_glue_iff.1
        (hC.openBridge_iff_reaches.1 h).2.2)
      refine Or.inr (Or.inr ?_)
      rw [edgeStep_apply, C.flip_flip, C.glue_glue]
      exact hC.openBridge_of_glued hw hf hr
    · rw [C.glue_eq_self hf] at h
      exact absurd (kind_of_openBridge h) hf

/-- A dart on a fan is of an edge that reaches the boundary. -/
theorem reaches_of_isOnFan {w : Fin C.size} (h : C.IsOnFan w) : C.ReachesBoundary w := by
  rcases h with h | h | h
  · exact (hC.openBridge_iff_reaches.1 h).2.2
  · exact reachesBoundary_glue_iff.1 (hC.openBridge_iff_reaches.1 h).2.2
  · exact reachesBoundary_flip_iff.1 (reachesBoundary_glue_iff.1
      (hC.openBridge_iff_reaches.1 h).2.2)

/-- Away from opened bridges a corner turns to the one across the glued region. -/
theorem turn_rot_rot {w : Fin C.size} (hw : C.kind w = .glued)
    (hx : C.kind (C.rot (C.rot w)) ≠ .glued)
    (hn : ¬ C.openBridge (C.glue (C.flip (C.rot (C.rot w)))) = true) :
    C.kind (C.edgeStep (C.flip (C.rot (C.rot w)))) ≠ .glued ∧
      C.boundaryMate (C.rot (C.rot w)) = C.edgeStep (C.flip (C.rot (C.rot w))) ∧
        C.turn (C.rot (C.rot w)) = C.rot (C.rot (C.edgeStep w)) := by
  have hu : C.kind (C.flip (C.rot (C.rot w))) = .glued := by
    rw [← kind_rot, C.rot_rot_rot, hw]
  have hr : C.ReachesBoundary (C.flip (C.rot (C.rot w))) :=
    reachesBoundary_flip_iff.2 (reachesBoundary_of_ne hx)
  have hz : C.kind (C.edgeStep (C.flip (C.rot (C.rot w)))) ≠ .glued := fun h =>
    hn (hC.openBridge_of_glued ((C.kind_glue _).trans hu) h (reachesBoundary_glue hr))
  have hm : C.boundaryMate (C.rot (C.rot w)) = C.edgeStep (C.flip (C.rot (C.rot w))) := by
    rw [boundaryMate_eq_chainLast hx, ← chainLast_edgeStep hu hr, chainLast_of_ne hz]
  refine ⟨hz, hm, ?_⟩
  rw [turn_apply, hm, edgeStep_apply, C.next_flip, rot_edgeStep hw]

/-- The darts passed after a bridge are bridges. -/
theorem openBridge_of_mem_chainList {d x : Fin C.size} (hf : C.kind (C.flip d) = .glued)
    (hr : C.ReachesBoundary d) (hx : x ∈ C.chainList d) : C.openBridge x = true := by
  refine ReachesBoundary.induction (P := fun z => C.kind (C.flip z) = .glued →
    x ∈ C.chainList z → C.openBridge x = true) hr (fun z hz _ hz' => ?_)
    (fun z hz hrz ih hfz hz' => ?_) hf hx
  · rw [chainList_of_ne hz] at hz'
    simp at hz'
  · rw [chainList_of_glued hz hrz, List.mem_cons] at hz'
    rcases hz' with rfl | hz'
    · exact hC.openBridge_of_glued hz hfz hrz
    · exact ih (by rw [edgeStep_apply, C.flip_flip, C.kind_glue, hz]) hz'

include hF

/-- Beside a glued region only that one of the two other regions at a corner may be on a fan. -/
theorem not_isOnFan_rot_of_glued {w : Fin C.size} (hw : C.kind w = .glued)
    (hx : C.kind (C.rot (C.rot w)) ≠ .glued) : ¬ C.IsOnFan (C.rot w) := by
  have hf : C.kind (C.flip (C.rot w)) ≠ .glued := by rwa [← kind_rot]
  rintro (h | h | h)
  · exact hf (hC.openBridge_iff_reaches.1 h).2.1
  · exact (hF _ h hf).1 (by rwa [C.rot_rot_rot])
  · rw [C.glue_eq_self hf] at h
    exact hf (kind_of_openBridge h)

/-- Without a fan on one side of a glued region there is none across it. -/
theorem not_isOnFan_across {w : Fin C.size} (hw : C.kind w = .glued)
    (hx : C.kind (C.rot (C.rot w)) ≠ .glued)
    (hn : ¬ C.openBridge (C.glue (C.flip (C.rot (C.rot w)))) = true) (hwf : ¬ C.IsOnFan w) :
    ¬ C.IsOnFan (C.edgeStep w) ∧ ¬ C.IsOnFan (C.rot (C.edgeStep w)) ∧
      ¬ C.IsOnFan (C.rot (C.rot (C.edgeStep w))) := by
  obtain ⟨hz, -, -⟩ := hC.turn_rot_rot hw hx hn
  have hu : C.kind (C.flip (C.rot (C.rot w))) = .glued := by
    rw [← kind_rot, C.rot_rot_rot, hw]
  have hg : C.kind (C.rot (C.edgeStep w)) = .glued := by rw [rot_edgeStep hw, C.kind_glue, hu]
  have hfx : C.flip (C.rot (C.edgeStep w)) = C.edgeStep (C.flip (C.rot (C.rot w))) := by
    rw [rot_edgeStep hw, edgeStep_apply]
  have hy : C.kind (C.rot (C.rot (C.edgeStep w))) ≠ .glued := by
    rw [kind_rot, hfx]; exact hz
  refine ⟨?_, ?_, ?_⟩
  · rintro (h | h | h)
    · refine hwf (Or.inr (Or.inl ?_))
      have := hC.openBridge_flip h
      rwa [edgeStep_apply, C.flip_flip] at this
    · have hs : C.kind (C.edgeStep w) = .glued :=
        (C.kind_glue _).symm.trans (kind_of_openBridge h)
      refine hwf (Or.inr (Or.inl ?_))
      have hb := hC.openBridge_of_glued hs (by rw [edgeStep_apply, C.flip_flip, C.kind_glue, hw])
        (reachesBoundary_glue_iff.1 (hC.openBridge_iff_reaches.1 h).2.2)
      have := hC.openBridge_flip hb
      rwa [edgeStep_apply, C.flip_flip] at this
    · rw [edgeStep_apply, C.flip_flip, C.glue_glue] at h
      exact hwf (Or.inl h)
  · rintro (h | h | h)
    · rw [rot_edgeStep hw] at h
      exact hn h
    · rw [rot_edgeStep hw, C.glue_glue] at h
      have := (hC.openBridge_iff_reaches.1 h).2.1
      rw [C.flip_flip] at this
      exact hx this
    · rw [hfx, C.glue_eq_self hz] at h
      exact hz (kind_of_openBridge h)
  · rintro (h | h | h)
    · exact hy (kind_of_openBridge h)
    · rw [C.glue_eq_self hy] at h
      exact hy (kind_of_openBridge h)
    · refine (hF _ h (by rwa [C.flip_flip])).2 ?_
      rw [C.next_flip]
      simpa only [C.rot_rot_rot] using hg

omit hF
include hE

/-- The mate of a dart beside one glued region after truncation. -/
theorem boundaryMate_truncFlip_old {g : Fin C.size} (hg : C.kind g = .glued)
    (hf : C.openBridge g = true ∨ C.kind (C.flip g) ≠ .glued) :
    (C.truncateSeamed hE).boundaryMate (seamDart hE (truncFlip (.old g))) =
      seamDart hE (truncFlip (.old (C.glue g))) := by
  rw [(hC.hasSteadyBridges_truncateSeamed hE).boundaryMate_eq_flip_glue_flip]
  · rw [seamDart_flip, truncFlip_truncFlip hE, seamDart_glue, seamDart_flip]
    rfl
  · rw [seamDart_kind]
    by_cases hb : C.openBridge g = true
    · simp [truncFlip, hb, truncKind]
    · simpa [truncFlip, hb, truncKind] using hf.resolve_left hb
  · rw [seamDart_flip, truncFlip_truncFlip hE, seamDart_kind]
    exact hg

omit hC in
/-- The mate of an old dart with no glued region at its edge after truncation. -/
theorem boundaryMate_truncate_old {x : Fin C.size} (hx : C.kind x ≠ .glued)
    (hf : C.kind (C.flip x) ≠ .glued) :
    (C.truncateSeamed hE).boundaryMate (seamDart hE (.old x)) =
      seamDart hE (.old (C.flip x)) := by
  have hb : ¬ C.openBridge x = true := fun h => hx (kind_of_openBridge h)
  rw [boundaryMate_eq_flip (by rw [seamDart_kind]; exact hx), seamDart_flip]
  · simp [truncFlip, hb]
  · rw [seamDart_flip, seamDart_kind]
    simpa [truncFlip, hb, truncKind] using hf

omit hE in
/-- An old dart beside a glued region is the new flip of that one. -/
theorem truncFlip_old_flip {x : Fin C.size} (hx : C.kind x ≠ .glued) :
    truncFlip (E := C.openBridge) (.old (C.flip x)) = .old x := by
  have : ¬ C.openBridge (C.flip x) = true := fun h =>
    hx (by simpa [C.flip_flip] using (hC.openBridge_iff_reaches.1 h).2.1)
  simp [truncFlip, this, C.flip_flip]

variable (c : (C.truncateSeamed hE).Cochain H)

/-- Crossing out of a dart beside one glued region after truncation. -/
theorem crossing_truncFlip_old {g : Fin C.size} (hg : C.kind g = .glued)
    (hf : C.openBridge g = true ∨ C.kind (C.flip g) ≠ .glued) :
    (C.truncateSeamed hE).crossing c.corner (seamDart hE (truncFlip (.old g))) =
      c.cross (seamDart hE (.old g)) := by
  rw [c.crossing_eq_cross_of_steady (hC.hasSteadyBridges_truncateSeamed hE)]
  · rw [seamDart_flip, truncFlip_truncFlip hE]
  · rw [seamDart_kind]
    by_cases hb : C.openBridge g = true
    · simp [truncFlip, hb, truncKind]
    · simpa [truncFlip, hb, truncKind] using hf.resolve_left hb
  · rw [seamDart_flip, truncFlip_truncFlip hE, seamDart_kind]
    exact hg

omit hC hE in
/-- The product of the crossings on the way to the boundary. -/
noncomputable def chainProd {hE : C.IsTruncatable C.openBridge}
    (c : (C.truncateSeamed hE).Cochain H) (d : Fin C.size) : H :=
  ((C.chainList d).map fun x => c.cross (seamDart hE (.old x))).prod

omit hC in
/-- From a glued dart the first region is crossed. -/
theorem chainProd_of_glued {d : Fin C.size} (h : C.kind d = .glued) (hr : C.ReachesBoundary d) :
    chainProd c d = c.cross (seamDart hE (.old d)) * chainProd c (C.edgeStep d) := by
  simp [chainProd, chainList_of_glued h hr]

omit hC in
/-- Nothing is crossed from the boundary. -/
theorem chainProd_of_ne {d : Fin C.size} (h : C.kind d ≠ .glued) : chainProd c d = 1 := by
  simp [chainProd, chainList_of_ne h]

omit hC in
/-- The crossing values of the old darts are those of the regions. -/
theorem cross_old_next (d : Fin C.size) :
    c.cross (seamDart hE (.old (C.next d))) =
      c.cross (seamDart hE (.old d)) := by
  conv_rhs => rw [← c.cross_next (seamDart hE (.old d)), seamDart_next]
  simp only [truncNext]
  split
  · conv_rhs => rw [← c.cross_next, seamDart_next]
    simp only [truncNext, C.rot_rot_rot]
  · rfl

open scoped Classical in
omit hC hE in
/-- The potential at a corner: on a fan that of its edge, elsewhere the old one. -/
noncomputable def truncCorner {hE : C.IsTruncatable C.openBridge}
    (c : (C.truncateSeamed hE).Cochain H) (x : Fin C.size) : H :=
  if C.IsOnFan x then chainProd c (C.flip x)
  else if C.IsOnFan (C.rot x) then chainProd c (C.flip (C.rot x))
  else if C.IsOnFan (C.rot (C.rot x)) then chainProd c (C.flip (C.rot (C.rot x)))
  else c.corner (seamDart hE (.old x))

include hF

/-- The potential at a fan. -/
theorem truncCorner_eq {g : Fin C.size} (h : C.IsOnFan g) :
    truncCorner c g = chainProd c (C.flip g) ∧
      truncCorner c (C.rot g) = chainProd c (C.flip g) ∧
      truncCorner c (C.rot (C.rot g)) = chainProd c (C.flip g) := by
  refine ⟨if_pos h, ?_, ?_⟩
  · rw [truncCorner, if_neg (hC.not_isOnFan_rot hF h), if_neg (hC.not_isOnFan_rot_rot hF h),
      C.rot_rot_rot, if_pos h]
  · rw [truncCorner, if_neg (hC.not_isOnFan_rot_rot hF h), C.rot_rot_rot, if_pos h]

/-- **Round a vertex the potential changes by the crossings.** -/
theorem truncCorner_turn {x : Fin C.size} (hx : C.kind x ≠ .glued) :
    truncCorner c x = chainProd c (C.flip x) * truncCorner c (C.turn x) := by
  have hxb : ¬ C.openBridge x = true := fun h => hx (kind_of_openBridge h)
  have hnone : ∀ {y : Fin C.size}, ¬ C.IsOnFan y → ¬ C.IsOnFan (C.rot y) →
      ¬ C.IsOnFan (C.rot (C.rot y)) →
      truncCorner c y = c.corner (seamDart hE (.old y)) := fun h₀ h₁ h₂ => by
    rw [truncCorner, if_neg h₀, if_neg h₁, if_neg h₂]
  have hcross : ∀ {a b : H}, a * b⁻¹ = c.cross (seamDart hE (.old (C.flip x))) →
      a = c.cross (seamDart hE (.old (C.flip x))) * b := fun h => by
    rw [← h, inv_mul_cancel_right]
  by_cases hf : C.kind (C.flip x) = .glued
  swap
  · have hturn : C.turn x = C.rot x := by rw [turn_apply, boundaryMate_eq_flip hx hf, C.next_flip]
    have hn : ¬ C.IsOnFan x := by
      rintro (h | h | h)
      · exact hxb h
      · exact hxb (C.glue_eq_self hx ▸ h)
      · exact hf (kind_of_openBridge (C.glue_eq_self hf ▸ h))
    rw [hturn, chainProd_of_ne hE c hf, one_mul]
    by_cases h₁ : C.IsOnFan (C.rot x)
    · have := hC.truncCorner_eq hE hF c h₁
      rw [C.rot_rot_rot] at this
      rw [this.1, this.2.2]
    by_cases h₂ : C.IsOnFan (C.rot (C.rot x))
    · have := hC.truncCorner_eq hE hF c h₂
      simp only [C.rot_rot_rot] at this
      rw [this.2.1, this.2.2]
    rw [hnone hn h₁ h₂, hnone h₁ h₂ (by rwa [C.rot_rot_rot])]
    have ht : (C.truncateSeamed hE).turn (seamDart hE (.old x)) =
        seamDart hE (.old (C.rot x)) := by
      rw [turn_apply, boundaryMate_truncate_old hE hx hf, seamDart_next, truncNext,
        dif_neg (show ¬ C.openBridge (C.rot (C.next (C.flip x))) = true from fun h =>
          h₂ (Or.inl (by rwa [C.next_flip] at h)))]
      rw [C.next_flip]
    refine mul_inv_eq_one.1 ?_
    rw [← ht]
    exact c.crossing_eq_one (by rw [seamDart_kind]; exact hx)
      (by rw [seamDart_flip, seamDart_kind]; simpa [truncFlip, hxb, truncKind] using hf)
  have hr : C.ReachesBoundary (C.flip x) := reachesBoundary_flip_iff.2 (reachesBoundary_of_ne hx)
  by_cases hb : C.openBridge (C.glue (C.flip x)) = true
  · -- the corner at the end of a fan and the one across the edge
    rw [(hC.truncCorner_eq hE hF c (Or.inr (Or.inr hb))).1]
    have hlast : C.chainLast (C.flip (C.glue (C.flip x))) = C.boundaryMate x := by
      rw [boundaryMate_eq_chainLast hx, ← chainLast_edgeStep hf hr, edgeStep_apply]
    have hm := hC.openBridge_glue_flip_chainLast (hC.openBridge_flip hb)
    rw [hlast] at hm
    have := (hC.truncCorner_eq hE hF c (g := C.flip (C.boundaryMate x)) (Or.inr (Or.inl hm))).2.1
    rw [C.flip_flip, ← next_apply] at this
    rw [turn_apply, this, chainProd_of_ne hE c (kind_boundaryMate_ne hx), mul_one]
  obtain ⟨w, rfl⟩ : ∃ w, C.rot (C.rot w) = x := ⟨C.rot x, C.rot_rot_rot x⟩
  have hw : C.kind w = .glued := by
    rw [← C.rot_rot_rot w, kind_rot]; exact hf
  obtain ⟨hz, hm, hturn⟩ := hC.turn_rot_rot hw hx hb
  have hP : chainProd c (C.flip (C.rot (C.rot w))) =
      c.cross (seamDart hE (.old (C.flip (C.rot (C.rot w))))) := by
    rw [chainProd_of_glued hE c hf hr, chainProd_of_ne hE c hz, mul_one]
  rw [hturn, hP]
  by_cases hwf : C.IsOnFan w
  · rw [(hC.truncCorner_eq hE hF c hwf).2.2,
      (hC.truncCorner_eq hE hF c (hC.isOnFan_edgeStep hw hwf)).2.2]
    have hwr := hC.reaches_of_isOnFan hwf
    have hg : C.kind (C.glue w) = .glued := (C.kind_glue w).trans hw
    rw [edgeStep_apply, C.flip_flip, chainProd_of_glued hE c hg (reachesBoundary_glue hwr),
      edgeStep_apply, C.glue_glue, ← mul_assoc]
    have hnext : C.next (C.glue w) = C.glue (C.flip (C.rot (C.rot w))) := by
      rw [← rot_edgeStep hw]; rfl
    have hinv := c.cross_glue (seamDart hE (.old (C.flip (C.rot (C.rot w)))))
      (by rw [seamDart_kind]; exact hf)
    rw [seamDart_glue, truncGlue] at hinv
    rw [← cross_old_next hE c (C.glue w), hnext, mul_eq_one_comm.1 hinv, one_mul]
  · have hx₀ : ¬ C.IsOnFan (C.rot (C.rot w)) := by
      rintro (h | h | h)
      · exact hxb h
      · exact hxb (C.glue_eq_self hx ▸ h)
      · exact hb h
    have hx₂ := hC.not_isOnFan_rot_of_glued hF hw hx
    obtain ⟨hy₁, hy₂, hy₀⟩ := hC.not_isOnFan_across hF hw hx hb hwf
    rw [hnone hx₀ (by rwa [C.rot_rot_rot]) (by rwa [C.rot_rot_rot]),
      hnone hy₀ (by rwa [C.rot_rot_rot]) (by rwa [C.rot_rot_rot])]
    refine hcross ?_
    have ht : (C.truncateSeamed hE).turn (seamDart hE (.old (C.rot (C.rot w)))) =
        seamDart hE (.old (C.rot (C.rot (C.edgeStep w)))) := by
      rw [turn_apply, ← hC.truncFlip_old_flip hx,
        hC.boundaryMate_truncFlip_old hE hf (Or.inr (by rwa [C.flip_flip]))]
      have hold : truncFlip (E := C.openBridge) (.old (C.glue (C.flip (C.rot (C.rot w))))) =
          .old (C.edgeStep (C.flip (C.rot (C.rot w)))) := dif_neg hb
      rw [hold, seamDart_next, truncNext, dif_neg]
      · rw [edgeStep_apply, C.next_flip, rot_edgeStep hw]
      · rw [edgeStep_apply, C.next_flip, ← rot_edgeStep hw, C.rot_rot_rot]
        exact fun h => hy₁ (Or.inl h)
    rw [← ht]
    refine Eq.trans ?_ (hC.crossing_truncFlip_old hE c hf (Or.inr (by rwa [C.flip_flip])))
    rw [hC.truncFlip_old_flip hx]
    rfl

open scoped Classical in
/-- The cochain of the old complex. -/
noncomputable def truncCochain : C.Cochain H where
  cross d := c.cross (seamDart hE (.old d))
  edge d := if C.ReachesBoundary d then chainProd c d
    else c.edge (seamDart hE (.old d))
  corner := truncCorner c
  cross_next := cross_old_next hE c
  cross_glue d hd := by
    have := c.cross_glue (seamDart hE (.old d)) (by rw [seamDart_kind]; exact hd)
    rwa [seamDart_glue] at this
  edge_step d hd := by
    rw [← edgeStep_apply]
    simp only [reachesBoundary_edgeStep_iff]
    by_cases hr : C.ReachesBoundary d
    · rw [if_pos hr, if_pos hr, chainProd_of_glued hE c hd hr]
    · have := c.edge_step (seamDart hE (.old d))
        (by rw [seamDart_kind]; exact hd)
      rw [seamDart_glue, seamDart_flip] at this
      rw [if_neg hr, if_neg hr, this]
      simp only [truncGlue, truncFlip]
      rw [dif_neg fun h => hr (reachesBoundary_glue_iff.1
        (hC.openBridge_iff_reaches.1 h).2.2)]
      rfl
  edge_corner d hd := by
    have h₁ : C.ReachesBoundary (C.flip d) :=
      reachesBoundary_flip_iff.2 (reachesBoundary_of_ne hd)
    rw [if_pos h₁, if_pos (reachesBoundary_of_ne (kind_boundaryMate_ne hd)),
      chainProd_of_ne hE c (kind_boundaryMate_ne hd), inv_one, mul_one, crossing]
    exact eq_mul_inv_of_mul_eq (hC.truncCorner_turn hE hF c hd).symm

/-- A crossing and its path have one value. -/
theorem walkValue_truncPath {d : Fin C.size} (hd : C.kind d ≠ .glued) :
    (C.truncateSeamed hE).walkValue c.corner (truncPath hE d) =
      C.crossing (hC.truncCochain hE hF c).corner d := by
  rw [← (hC.truncCochain hE hF c).edge_corner d hd]
  simp only [truncCochain]
  have h₁ : C.ReachesBoundary (C.flip d) := reachesBoundary_flip_iff.2 (reachesBoundary_of_ne hd)
  rw [if_pos h₁, if_pos (reachesBoundary_of_ne (kind_boundaryMate_ne hd)),
    chainProd_of_ne hE c (kind_boundaryMate_ne hd), inv_one, mul_one, truncPath, walkValue_cons]
  by_cases hf : C.kind (C.flip d) = .glued
  · rw [chainProd_of_glued hE c hf h₁, chainList_of_glued hf h₁, List.tail_cons,
      ← hC.truncFlip_old_flip hd,
      hC.crossing_truncFlip_old hE c hf (Or.inr (by rwa [C.flip_flip]))]
    congr 1
    rw [walkValue, chainProd, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun x hx => ?_)
    have hb := hC.openBridge_of_mem_chainList
      (by rw [edgeStep_apply, C.flip_flip, C.kind_glue, hf])
      (reachesBoundary_edgeStep_iff.2 h₁) hx
    exact hC.crossing_truncFlip_old hE c (kind_of_openBridge hb) (Or.inl hb)
  · rw [chainProd_of_ne hE c hf, chainList_of_ne hf, List.tail_nil, List.map_nil, walkValue_nil,
      mul_one]
    exact c.crossing_eq_one (by rw [seamDart_kind]; exact hd) (by
      rw [seamDart_flip, seamDart_kind]
      simpa [truncFlip, show ¬ C.openBridge d = true from fun h => hd (kind_of_openBridge h),
        truncKind] using hf)

/-- **A walk that is null stays null after truncation.** -/
theorem piValue_truncPath {l : List (Fin C.size)} (hl : ∀ d ∈ l, C.kind d ≠ .glued)
    (h : C.piValue l = 1) :
    (C.truncateSeamed hE).piValue (l.flatMap (truncPath hE)) = 1 := by
  set c := (C.truncateSeamed hE).piCochain
  have key : (C.truncateSeamed hE).walkValue c.corner (l.flatMap (truncPath hE)) =
      C.walkValue (hC.truncCochain hE hF c).corner l := by
    clear h
    induction l with
    | nil => rfl
    | cons d l ih =>
      rw [List.forall_mem_cons] at hl
      rw [List.flatMap_cons, walkValue_append, walkValue_cons, ih hl.2,
        hC.walkValue_truncPath hE hF c hl.1]
  change (C.truncateSeamed hE).walkValue c.corner _ = 1
  rw [key, ← (hC.truncCochain hE hF c).hom_walkValue]
  exact (congrArg _ h).trans (map_one _)

end IsOpenedStage

end NormalSurfaces.Knottedness.PatternedComplex
