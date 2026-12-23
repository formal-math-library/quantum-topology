import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.Crossing.Exclude
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.GenericPair.Window
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.Kinds.Open
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.Window.Exists

/-!
# Good levels exist

A surgery pair of thin knots, neither an unknot, has after moving the tubes and the dual sphere
two good levels: a window exists, a small move makes the two heights generic over a smaller one,
and there the sweeps of the two levels give good levels, as their kind crossing is impossible.

## Main results

* `Canon.GordonLuecke.SurgeryPair.exists_goodLevels`
-/

noncomputable section

open Set

attribute [local instance] finrank_real_complex_fact'

namespace Canon.GordonLuecke.SurgeryPair

open ThinPosition

/-- **Good levels exist**: a surgery pair of thin knots other than the unknot gives one with two
levels whose arcs of intersection are trivial on neither. -/
theorem exists_goodLevels (S : SurgeryPair) (hK : IsThin S.knot) (hK' : IsThin S.dual)
    (hunk : ¬IsUnknotInSphere S.knot.1.sphereImage)
    (hunk' : ¬IsUnknotInSphere S.dual.1.sphereImage) :
    ∃ S' : SurgeryPair, Nonempty S'.GoodLevels := by
  obtain ⟨T, hk, hd, -, W, hcount, hcount'⟩ := exists_levelWindow hK hK' hunk hunk'
  rw [← hk] at hK hunk
  rw [← hd] at hK' hunk'
  obtain ⟨D, hD, hDK, W', hsub, hsub', hgen⟩ := W.exists_isGenericOver
  refine ⟨_, (LevelWindow.nonempty_goodLevels_or_isKindCrossing (W := W') hK hK' hunk hunk' hgen
    W'.hasStableKinds W'.symm.hasStableKinds).resolve_right ?_⟩
  rintro ⟨p, x, y, ψ, χ, δ, h⟩
  exact LevelWindow.false_of_crossing (W := W') hK hK' hunk hunk'
    (fun a ha => hcount a (Ioo_subset_Icc_self (hsub (Ioo_subset_Icc_self ha))))
    (fun b hb => hcount' b (Ioo_subset_Icc_self (hsub' (Ioo_subset_Icc_self hb)))) h

end Canon.GordonLuecke.SurgeryPair

end
