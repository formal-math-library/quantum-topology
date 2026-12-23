/-
The two ends of a deck transformation and the sides of single leaves.
-/
import Canon.Lemmas.Surface.FlatCover.LineEnds

/-!
# Ends and the sides of a leaf

For a deck transformation of infinite order and a complete leaf with its two sides, either the
leaf is separated or both ends are on one definite side.  The statements are in terms of a given
pair of sides; for vertical leaves they are used through the exchanged structure.

* `Surface.FlatCover.endsBeside_iff_endsIn`: ends beside a point in terms of its side.
* `Surface.FlatCover.separates_or_endsBeside_side`, `not_endsBeside_both`: the three cases.
* `Surface.FlatCover.EndsBeside.mono`: a smaller side to a larger one.
* `Surface.FlatCover.cross_sides`: the sides of a vertical leaf along a horizontal segment.
-/

open Complex Filter Topology Set

namespace Surface.FlatCover

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] {γ : G}

/-- Ends beside a set remain beside a set whose side is larger. -/
theorem EndsBeside.mono {A B : Set X} {x x' : X} (h : EndsBeside γ A x)
    (hsub : connectedComponentIn Aᶜ x ⊆ connectedComponentIn Bᶜ x') : EndsBeside γ B x' :=
  let ⟨y, hy⟩ := h
  ⟨y, hy.mono fun _ hk => ⟨hsub hk.1, hsub hk.2⟩⟩

variable [T2Space X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
  [ContinuousConstSMul G X] {D : FlatCover G X} {l m p : ℝ → X} {U V : Set X} {x x' : X}

/-- Both ends are beside a point exactly when both are on its side. -/
theorem endsBeside_iff_endsIn (P : D.IsIrreducible) (hl : D.IsHSeg l univ)
    (hγ : ¬ IsOfFinOrder γ) (h : IsSidePair (range l) U V) (hx : x ∈ U) (y : X) :
    EndsBeside γ (range l) x ↔ EndsIn γ y U ∧ EndsIn γ⁻¹ y U := by
  rw [endsBeside_iff P hl hγ y, h.connectedComponentIn_eq hx, eventually_and]
  rfl

/-- Both ends cannot be on both sides. -/
theorem not_endsBeside_both (P : D.IsIrreducible) (hl : D.IsHSeg l univ) (hγ : ¬ IsOfFinOrder γ)
    (h : IsSidePair (range l) U V) (hx : x ∈ U) (hx' : x' ∈ V)
    (hb : EndsBeside γ (range l) x) : ¬ EndsBeside γ (range l) x' := fun hb' =>
  ((endsBeside_iff_endsIn P hl hγ h hx (l 0)).1 hb).1.not_disjoint
    ((endsBeside_iff_endsIn P hl hγ h.symm hx' (l 0)).1 hb').1 h.disjoint

/-- **The three cases.** A leaf is separated or has both ends on one of its sides. -/
theorem separates_or_endsBeside_side (P : D.IsIrreducible) (hl : D.IsHSeg l univ)
    (hγ : ¬ IsOfFinOrder γ) (h : IsSidePair (range l) U V) (hx : x ∈ U) (hx' : x' ∈ V) :
    Separates γ (range l) ∨ EndsBeside γ (range l) x ∨ EndsBeside γ (range l) x' := by
  have hγ' : ¬ IsOfFinOrder γ⁻¹ := fun hf => hγ (isOfFinOrder_inv_iff.1 hf)
  rw [separates_iff_endsIn P hl hγ h (l 0), endsBeside_iff_endsIn P hl hγ h hx (l 0),
    endsBeside_iff_endsIn P hl hγ h.symm hx' (l 0)]
  rcases endsIn_cases P hl hγ h (l 0) with a | a <;>
    rcases endsIn_cases P hl hγ' h (l 0) with b | b
  exacts [Or.inr (Or.inl ⟨a, b⟩), Or.inl (Or.inl ⟨a, b⟩), Or.inl (Or.inr ⟨a, b⟩),
    Or.inr (Or.inr ⟨a, b⟩)]

omit [ContinuousConstSMul G X] in
/-- **The sides of a crossing leaf.** A complete vertical leaf through the point `p t` of a
horizontal segment has the points of the segment before and after `t` on its two sides. -/
theorem cross_sides (P : D.IsIrreducible) (hm : D.IsVSeg m univ) {s : Set ℝ} (hs : s.OrdConnected)
    (hp : D.IsHSeg p s) {t t₁ t₂ : ℝ} (h₁ : t₁ ∈ s) (h₂ : t₂ ∈ s) (ht₁ : t₁ < t) (ht₂ : t < t₂)
    (he : p t ∈ range m) :
    IsSidePair (range m) (connectedComponentIn (range m)ᶜ (p t₂))
        (connectedComponentIn (range m)ᶜ (p t₁)) ∧
      (∀ u ∈ s, t < u → p u ∈ connectedComponentIn (range m)ᶜ (p t₂)) ∧
      ∀ u ∈ s, u < t → p u ∈ connectedComponentIn (range m)ᶜ (p t₁) :=
  leaf_sides P.rotate (isHSeg_rotate_univ.2 hm) hs (isVSeg_rotate.2 hp) h₁ h₂ ht₁ ht₂ he

end Surface.FlatCover
