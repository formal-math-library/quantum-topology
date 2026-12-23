/-
The standard orientations of discs.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Orientations

/-!
# Standard orientations

Discs with at most one outgoing boundary have a standard orientation, which isomorphisms, pullbacks
and gluing respect.

## Main definitions

* `StatementNotions.OpenModuli.SurfaceFamily.IsStandard`: the standard orientations.
-/

open ChainFactorization Set

universe u

noncomputable section

namespace StatementNotions.OpenModuli.SurfaceFamily

variable {L : Type u} {α β α' β' α'' β'' : OpenClosedBoundary L} {m n : ℕ} {X : SurfaceFamily α β n}
  {Y : SurfaceFamily α' β' n} {Z : SurfaceFamily α'' β'' n}

/-- The standard orientation of a surface with at most one outgoing boundary: the generator `1` of
the determinant line if there is one, the constant function `1` if there is none. -/
def IsStandard (o : X.Orientation) : Prop :=
  β.numOpen = 0 ∧ o.IsPositive ∨ β.numOpen = 1 ∧ o.IsOne

/-- Discs with at most one outgoing boundary have a standard orientation. -/
theorem exists_isStandard [SimplyConnectedSpace X.carrier] (h : β.numOpen ≤ 1) :
    ∃ o : X.Orientation, IsStandard o := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h | h
  · obtain ⟨o, ho⟩ := X.exists_isPositive h
    exact ⟨o, .inl ⟨h, ho⟩⟩
  · obtain ⟨o, ho⟩ := X.exists_isOne fun x => by
      have e := PreconnectedSpace.connectedComponent_eq_univ x
      rw [e]
      refine ⟨(Homeomorph.Set.univ X.carrier).toHomotopyEquiv.simplyConnectedSpace,
        ⟨0, h ▸ one_pos⟩, ⟨Classical.arbitrary _, Classical.arbitrary _, mem_univ _⟩, fun k _ => ?_⟩
      exact Fin.ext (Nat.lt_one_iff.1 (k.2.trans_eq h))
    exact ⟨o, .inr ⟨h, ho⟩⟩

/-- The standard orientation of a surface with an outgoing boundary is the generator `1`. -/
theorem IsStandard.isOne {o : X.Orientation} (h : IsStandard o) (k : Fin β.numOpen) : o.IsOne :=
  (h.resolve_left fun h => (finCongr h.1 k).elim0).2

/-- The standard orientation is unique. -/
theorem IsStandard.unique {o o' : X.Orientation} (h : IsStandard o) (h' : IsStandard o') :
    o = o' := by
  rcases h with ⟨e, h⟩ | ⟨e, h⟩ <;> rcases h' with ⟨e', h'⟩ | ⟨e', h'⟩
  exacts [h.unique h', absurd (e.symm.trans e') zero_ne_one, absurd (e'.symm.trans e) zero_ne_one,
    h.unique h']

/-- Isomorphisms carry standard orientations to each other. -/
theorem IsStandard.carries {Y : SurfaceFamily α β n}
    {φ : ExtendedSimplex n → X.carrier → Y.carrier} {a : X.Orientation} {b : Y.Orientation}
    (ha : IsStandard a) (hb : IsStandard b) (h : IsPairIso φ) : Carries φ a b := by
  rcases ha with ⟨e, ha⟩ | ⟨e, ha⟩ <;> rcases hb with ⟨e', hb⟩ | ⟨e', hb⟩
  exacts [h.carries_of_isPositive ha hb, absurd (e.symm.trans e') zero_ne_one,
    absurd (e'.symm.trans e) zero_ne_one, h.carries_of_isOne ha hb]

/-- An orientation that an isomorphism carries to a standard one is standard. -/
theorem IsStandard.of_carries {Y : SurfaceFamily α β n}
    {φ : ExtendedSimplex n → X.carrier → Y.carrier} {a : X.Orientation} {b : Y.Orientation}
    (hb : IsStandard b) (h : IsPairIso φ) (hab : Carries φ a b) : IsStandard a := by
  rw [← h.carries_iff.1 hab]
  exact hb.imp (And.imp_right fun h => h.map _ fun _ hm _ => hm _) (And.imp_right fun h => h.map _)

/-- Pullbacks of standard orientations are standard. -/
theorem isStandard_comapOrientation (θ : Fin (m + 1) → Fin (n + 1)) {o : X.Orientation}
    (h : IsStandard o) : IsStandard (comapOrientation θ o) :=
  h.imp (And.imp_right (isPositive_comapOrientation θ)) (And.imp_right fun h => h.map _)

/-- An orientation of a disc is standard if its pullback is. -/
theorem isStandard_comapOrientation_iff [SimplyConnectedSpace X.carrier]
    (θ : Fin (m + 1) → Fin (n + 1)) {o : X.Orientation} :
    IsStandard (comapOrientation θ o) ↔ IsStandard o := by
  refine ⟨fun h => ?_, isStandard_comapOrientation θ⟩
  obtain ⟨o', ho'⟩ := exists_isStandard (X := X) (h.elim (fun h => h.1.trans_le zero_le_one)
    fun h => h.1.le)
  exact (Orientation.map_injective _ (h.unique (isStandard_comapOrientation θ ho'))) ▸ ho'

section Glues

variable {i : ExtendedSimplex n → X.carrier → Z.carrier}
  {j : ExtendedSimplex n → Y.carrier → Z.carrier} {a : X.Orientation} {b : Y.Orientation}
  {c : Z.Orientation}

/-- Gluing a surface with orientation `1` to the incoming boundaries. -/
theorem IsStandard.of_glues_left (hb : IsStandard b) (h : Glues i j a b c) (ha : a.IsOne)
    (e : β''.numOpen = β'.numOpen) : IsStandard c :=
  hb.imp (fun hb => ⟨e.trans hb.1, h.isPositive_of_left ha hb.2⟩)
    fun hb => ⟨e.trans hb.1, h.isOne ha hb.2⟩

end Glues

end StatementNotions.OpenModuli.SurfaceFamily
