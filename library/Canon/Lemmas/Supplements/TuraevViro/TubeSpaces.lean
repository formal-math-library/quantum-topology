/-
Points of the space with discs.
-/
import Canon.Lemmas.Topology.CompactQuotient
import Canon.TuraevViro.Extended.RelativeTriangulation.Tubes

/-!
# The space with a disc glued to every circle

A point of `Supplements.Tubes.WithDiscs c` is a point of `X`, the centre of a disc, or a point of
a disc off its centre and its rim, in one way.  If the circles are embedded in a compact Hausdorff
space, the space with discs is Hausdorff.
-/

open Set Function Topology

noncomputable section

namespace Supplements.Tubes

variable {X N : Type} [TopologicalSpace N] (c : N → X)

open Classical in
/-- The normal form of a point of the space with discs: a point of `X`, a centre, or another point
of a disc. -/
def normalForm : X ⊕ N × unitInterval → X ⊕ (ConnectedComponents N ⊕ N × unitInterval)
  | .inl w => .inl w
  | .inr (y, s) => if s = 1 then .inl (c y) else
      if s = 0 then .inr (.inl (.mk y)) else .inr (.inr (y, s))

/-- Two points of the space with discs agree if and only if they have the same normal form. -/
theorem withDiscs_mk_eq_iff {a b : X ⊕ N × unitInterval} :
    (Quot.mk _ a : WithDiscs c) = Quot.mk _ b ↔ normalForm c a = normalForm c b := by
  constructor
  · intro h
    refine congrArg (Quot.lift (normalForm c) fun a b hab => ?_) h
    rcases hab with ⟨y, rfl, rfl⟩ | ⟨y, y', hy, rfl, rfl⟩
    · simp [normalForm]
    · simp [normalForm, ConnectedComponents.coe_eq_coe'.2 hy]
  · have key : ∀ a : X ⊕ N × unitInterval, ∀ d, normalForm c a = d →
        (Quot.mk _ a : WithDiscs c) = match d with
          | .inl w => Quot.mk _ (.inl w)
          | .inr (.inl k) => Quot.mk _ (.inr (Quot.out k, 0))
          | .inr (.inr z) => Quot.mk _ (.inr z) := by
      rintro (w | ⟨y, s⟩) _ rfl
      · rfl
      · simp only [normalForm]
        split_ifs with h1 h0
        · subst h1
          refine Eq.symm (Quot.sound ?_)
          exact Or.inl ⟨y, rfl, rfl⟩
        · subst h0
          refine Quot.sound ?_
          exact Or.inr ⟨y, _, ConnectedComponents.coe_eq_coe'.1
            (Quot.out_eq (ConnectedComponents.mk y)), rfl, rfl⟩
        · rfl
    intro h
    rw [key a _ h, key b _ rfl]

variable {c}

/-- The space `X` is a part of the space with discs. -/
theorem mk_inl_eq_inl {a b : X} :
    (Quot.mk _ (.inl a) : WithDiscs c) = Quot.mk _ (.inl b) ↔ a = b :=
  (withDiscs_mk_eq_iff c).trans Sum.inl_injective.eq_iff

/-- A disc meets the space `X` in its rim. -/
theorem mk_inl_eq_inr {a : X} {y : N} {s : unitInterval} :
    (Quot.mk _ (.inl a) : WithDiscs c) = Quot.mk _ (.inr (y, s)) ↔ s = 1 ∧ a = c y := by
  rw [withDiscs_mk_eq_iff]
  simp only [normalForm]
  split_ifs with h1 h0 <;> simp [h1]

/-- Two points of cones agree if and only if they are equal or the same centre. -/
theorem mk_inr_eq_inr (hc : Injective c) {y y' : N} {s s' : unitInterval} :
    (Quot.mk _ (.inr (y, s)) : WithDiscs c) = Quot.mk _ (.inr (y', s')) ↔
      s = s' ∧ (y = y' ∨ s = 0 ∧ ConnectedComponents.mk y = .mk y') := by
  have h01 : (0 : unitInterval) ≠ 1 := zero_ne_one
  rw [withDiscs_mk_eq_iff]
  simp only [normalForm]
  split_ifs with h1 h1' h0' h0 h1' h0' h1' h0' <;>
    simp_all [hc.eq_iff, eq_comm, and_comm]

/-- The space with discs over circles in a compact Hausdorff space is Hausdorff. -/
theorem t2Space_withDiscs [TopologicalSpace X] [T2Space X] [CompactSpace X] [T2Space N]
    [CompactSpace N] (hc : Continuous c) (hi : Injective c) : T2Space (WithDiscs c) := by
  refine isQuotientMap_quot_mk.t2Space_of_isClosed_ker ?_
  let A := X ⊕ N × unitInterval
  let g : N → A × A := fun y => (.inl (c y), .inr (y, 1))
  let k : {q : N × N // ConnectedComponents.mk q.1 = .mk q.2} → A × A :=
    fun q => (.inr (q.1.1, 0), .inr (q.1.2, 0))
  have hg : Continuous g := (continuous_inl.comp hc).prodMk
    (continuous_inr.comp (continuous_id.prodMk continuous_const))
  have hk : Continuous k := (continuous_inr.comp ((continuous_fst.comp
      continuous_subtype_val).prodMk continuous_const)).prodMk
    (continuous_inr.comp ((continuous_snd.comp continuous_subtype_val).prodMk continuous_const))
  have hcl : IsClosed {q : N × N | ConnectedComponents.mk q.1 = .mk q.2} :=
    isClosed_eq (ConnectedComponents.continuous_coe.comp continuous_fst)
      (ConnectedComponents.continuous_coe.comp continuous_snd)
  have : CompactSpace {q : N × N // ConnectedComponents.mk q.1 = .mk q.2} :=
    isCompact_iff_compactSpace.1 hcl.isCompact
  have heq : {p : A × A | (Quot.mk _ p.1 : WithDiscs c) = Quot.mk _ p.2} =
      diagonal A ∪ (range g ∪ Prod.swap '' range g) ∪ range k := by
    refine Subset.antisymm ?_ ?_
    · rintro ⟨a | ⟨y, s⟩, b | ⟨y', s'⟩⟩ h
      · exact Or.inl (Or.inl (congrArg _ (mk_inl_eq_inl.1 h)))
      · obtain ⟨rfl, rfl⟩ := mk_inl_eq_inr.1 h
        exact Or.inl (Or.inr (Or.inl ⟨y', rfl⟩))
      · obtain ⟨rfl, rfl⟩ := mk_inl_eq_inr.1 (Eq.symm h)
        exact Or.inl (Or.inr (Or.inr ⟨_, ⟨y, rfl⟩, rfl⟩))
      · obtain ⟨rfl, rfl | ⟨rfl, hy⟩⟩ := (mk_inr_eq_inr hi).1 h
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨⟨(y, y'), hy⟩, rfl⟩
    · rintro _ ((h | ⟨y, rfl⟩ | ⟨_, ⟨y, rfl⟩, rfl⟩) | ⟨⟨⟨y, y'⟩, h⟩, rfl⟩)
      · exact congrArg _ h
      · exact mk_inl_eq_inr.2 ⟨rfl, rfl⟩
      · exact (mk_inl_eq_inr.2 ⟨rfl, rfl⟩).symm
      · exact (mk_inr_eq_inr hi).2 ⟨rfl, Or.inr ⟨rfl, h⟩⟩
  rw [heq]
  exact (isClosed_diagonal.union ((isCompact_range hg).isClosed.union
    ((isCompact_range hg).image continuous_swap).isClosed)).union (isCompact_range hk).isClosed

end Supplements.Tubes
