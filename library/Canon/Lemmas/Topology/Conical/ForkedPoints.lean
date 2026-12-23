/-
Two points in two strata above a stratum without points.
-/
import Canon.Lemmas.Topology.Conical.TwoPoints

/-!
# Two points over a fork

The two-point space with two strata that are not comparable but lie above a third one, which no
point takes. The identity from the two points without the third stratum is a stratified
homeomorphism; its inverse preserves the order of the strata that are met, but is no stratified
map, since the third stratum has nowhere to go.

## Main definitions

* `Topology.Conical.pointsForked`.
-/

open Set

noncomputable section

namespace Topology.Conical

open ConicalLevel

/-- Two incomparable elements and one below both. -/
abbrev Fork : Type := {p : Bool × Bool // ¬ (p.1 = true ∧ p.2 = true)}

/-- The two incomparable values. -/
def prong (b : Bool) : Fork := ⟨(b, !b), by cases b <;> simp⟩

theorem prong_pos (b : Bool) : (⟨(false, false), by simp⟩ : Fork) < prong b := by
  refine lt_of_le_of_ne ⟨Bool.false_le _, Bool.false_le _⟩ fun h => ?_
  cases b <;> simp [prong] at h

/-- Only the value below the others is no maximal one. -/
theorem eq_prong_of_lt {a b : Fork} (h : a < b) : a.1 = (false, false) ∧ b.1 ≠ (false, false) := by
  obtain ⟨⟨a₁, a₂⟩, ha⟩ := a
  obtain ⟨⟨b₁, b₂⟩, hb⟩ := b
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ : (a₁ ≤ b₁ ∧ a₂ ≤ b₂) ∧ ¬ (b₁ ≤ a₁ ∧ b₂ ≤ a₂) := h
  revert ha hb h₁ h₂ h₃
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> decide

theorem hasRank_prong : (stratifiedPoints prong).HasRank 2 := .of_nat (m := 2) fun n => by
  have hmono : StrictMono fun p : Fork => p.1.1 || p.1.2 := fun a b h => by
    obtain ⟨ha, hb⟩ := eq_prong_of_lt h
    obtain ⟨⟨b₁, b₂⟩, _⟩ := b
    cases b₁ <;> cases b₂ <;> simp_all
  refine ⟨fun ⟨c, hc⟩ => hc ▸ LTSeries.length_lt_card (α := Bool) (c.map _ hmono), fun h => ?_⟩
  rcases n with - | - | n
  · exact ⟨RelSeries.singleton _ (prong true), rfl⟩
  · exact ⟨(RelSeries.singleton {(a, b) : Fork × Fork | a < b} ⟨(false, false), by simp⟩).snoc
      (prong true) (prong_pos true), rfl⟩
  · omega

/-- Two points in two incomparable strata above one that no point takes. -/
def pointsForked : ConicallySmoothStratifiedSpace :=
  ⟨_, 2, (exists_stratifiedPoints prong hasRank_prong emptyLink₂ zero_lt_two).choose⟩

theorem exists_pointChart_forked (b : Bool) :
    ∃ φ ∈ pointsForked.charts, φ.dim = 0 ∧ IsEmpty φ.link.carrier ∧ ∀ z, φ.map z = b :=
  ⟨_, mem_image_of_mem _ ((exists_stratifiedPoints prong hasRank_prong emptyLink₂
    zero_lt_two).choose_spec ⟨b, rfl⟩), rfl, inferInstanceAs (IsEmpty PEmpty), fun _ => rfl⟩

/-- The identity is a stratified map to the two points over the fork. -/
def forkedHom : StratifiedHom pointsApart.toStratifiedSpace.strat
    pointsForked.toStratifiedSpace.strat :=
  ⟨⟨fun b : Bool => b, continuous_id⟩,
    ⟨fun p => WithUpper.toUpper (prong (WithUpper.ofUpper p : Antichain₂).1.1),
      IsUpper.continuous_iff_Iic.2 fun w => by
        refine Eq.mpr (congrArg IsClosed ?_) ((Set.toFinite
          {a : Antichain₂ | WithUpper.toUpper (prong a.1.1) ≤ w}).isClosed_biUnion fun a _ =>
            isClosed_Iic (a := WithUpper.toUpper a))
        ext p
        refine ⟨fun hp => mem_iUnion₂.2 ⟨WithUpper.ofUpper p, hp,
          show (WithUpper.ofUpper p : Antichain₂) ≤ WithUpper.ofUpper p from le_rfl⟩, fun hp => ?_⟩
        obtain ⟨a, ha, hpa⟩ := mem_iUnion₂.1 hp
        obtain rfl : (WithUpper.ofUpper p : Antichain₂) = a :=
          antichain₂_eq_of_le (show (WithUpper.ofUpper p : Antichain₂) ≤ a from hpa)
        exact ha⟩,
    fun _ => rfl⟩

/-- The identity in the other direction is not stratified: the value below the others would go to
one below both values of the two points. -/
theorem coe_ne_of_forked (G : StratifiedHom pointsForked.toStratifiedSpace.strat
    pointsApart.toStratifiedSpace.strat) : ⇑G.toContinuousMap ≠ fun b : Bool => b := fun hG => by
  have hb (b : Bool) : G.base (WithUpper.toUpper (⟨(false, false), by simp⟩ : Fork)) ≤
      WithUpper.toUpper (apart b) := by
    have h1 := G.comm b
    rw [hG] at h1
    exact (IsUpper.isLowerSet_of_isClosed (isClosed_Iic.preimage G.base.continuous))
      (show WithUpper.toUpper _ ≤ WithUpper.toUpper (prong b) from (prong_pos b).le) h1.ge
  have h := (antichain₂_eq_of_le (hb true)).symm.trans (antichain₂_eq_of_le (hb false))
  exact Bool.false_ne_true (congrArg (fun a : Antichain₂ => a.1.1) h).symm

end Topology.Conical

end
