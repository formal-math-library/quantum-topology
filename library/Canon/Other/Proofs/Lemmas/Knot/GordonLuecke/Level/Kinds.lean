import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.Exclusion

/-!
# The kinds of a pair of levels

A pair of a level of the knot and one of the dual knot has low or high kind when a disc in the
trace of the dual level is low or high at the level of the knot. For a thin knot other than the
unknot two dual levels do not give both kinds at one level, and where discs of one kind avoid all
heights of the dual sphere none gives the other kind, as next to an extremum.

## Main definitions

* `Canon.GordonLuecke.SurgeryPair.HasLowDisc`, `Canon.GordonLuecke.SurgeryPair.HasHighDisc`

## Main results

* `Canon.GordonLuecke.SurgeryPair.not_hasHighDisc`
* `Canon.GordonLuecke.SurgeryPair.HighDiscsAvoid.not_hasLowDisc`
* `Canon.GordonLuecke.SurgeryPair.LowDiscsAvoid.not_hasHighDisc`
-/

noncomputable section

open Set

namespace Canon.GordonLuecke.SurgeryPair

open ThinPosition

variable (S : SurgeryPair)

/-- Some disc in the trace of the height `b` of the dual sphere is low at the level `a`. -/
def HasLowDisc (a b : ℝ) : Prop :=
  ∃ D : LevelDisc S.knot a, D.IsLow ∧ D.disc ⊆ S.knot.1.sphereImage ∪ {x | (S.map x).1 3 = b}

/-- Some disc in the trace of the height `b` of the dual sphere is high at the level `a`. -/
def HasHighDisc (a b : ℝ) : Prop :=
  ∃ D : LevelDisc S.knot a, D.IsHigh ∧ D.disc ⊆ S.knot.1.sphereImage ∪ {x | (S.map x).1 3 = b}

variable {S}

/-- At a regular level of a thin knot other than the unknot the low kind with one dual level
excludes the high kind with another. -/
theorem not_hasHighDisc (hK : IsThin S.knot) (hunk : ¬IsUnknotInSphere S.knot.1.sphereImage)
    {a b b' : ℝ} (ha : a ∉ height S.knot '' critical S.knot) (hb : b ≠ b')
    (hlow : S.HasLowDisc a b) : ¬S.HasHighDisc a b' := fun ⟨_, hE, hEsub⟩ =>
  let ⟨_, hD, hDsub⟩ := hlow
  not_isLow_of_isHigh hK hunk ha hb.symm hEsub hDsub hE hD

/-- Where high discs avoid the heights of the dual sphere none gives the low kind. -/
theorem HighDiscsAvoid.not_hasLowDisc {η a : ℝ} (h : S.HighDiscsAvoid η a) (hη : 0 < η)
    (hK : IsThin S.knot) (hunk : ¬IsUnknotInSphere S.knot.1.sphereImage)
    (ha : a ∉ height S.knot '' critical S.knot) (b : ℝ) : ¬S.HasLowDisc a b :=
  fun ⟨_, hD, hsub⟩ => h.not_isLow hη hK hunk ha hsub hD

/-- Where low discs avoid the heights of the dual sphere none gives the high kind. -/
theorem LowDiscsAvoid.not_hasHighDisc {η a : ℝ} (h : S.LowDiscsAvoid η a) (hη : 0 < η)
    (hK : IsThin S.knot) (hunk : ¬IsUnknotInSphere S.knot.1.sphereImage)
    (ha : a ∉ height S.knot '' critical S.knot) (b : ℝ) : ¬S.HasHighDisc a b :=
  fun ⟨_, hD, hsub⟩ => h.not_isHigh hη hK hunk ha hsub hD

end Canon.GordonLuecke.SurgeryPair

end
