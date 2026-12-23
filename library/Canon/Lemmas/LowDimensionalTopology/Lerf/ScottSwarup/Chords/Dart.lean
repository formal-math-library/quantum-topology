/-
Successors of sides of regions, equivariance.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.Chords.Extend

/-!
# The sides of the regions of a family of chords under the group

The successor of a side commutes with the group, and neither the successor nor its square has a
fixed side.  A side separates itself from its reverse and no other chord does.

## Main results

* `LowDimensionalTopology.Lerf.Chords.Family.last_eq`: the last chord is characterised by the order.
* `LowDimensionalTopology.Lerf.Chords.Family.next_smul`: the successor commutes with the group.
* `LowDimensionalTopology.Lerf.Chords.Family.next_next_ne`: no region has two sides.
-/

open Set MulAction

namespace LowDimensionalTopology.Lerf.Chords

variable {G V : Type*} [Group G] [MulAction G V] {K : Circle G V}

namespace Circle

variable {a b p q : V}

theorem onSide_smul (g : G) :
    K.OnSide (g • p) (g • q) (g • a) (g • b) ↔ K.OnSide p q a b := by
  simp only [OnSide, K.smul_iff, smul_left_cancel_iff]

theorem onSide_self : K.OnSide a b a b := Or.inl ⟨rfl, rfl⟩

theorem not_onSide_rev (hab : a ≠ b) : ¬ K.OnSide a b b a := by
  rintro (⟨h, -⟩ | h | h)
  · exact hab h.symm
  · exact K.not_cyc₂₂ h
  · exact K.not_cyc₁₁ h

/-- Only the pair itself tells a pair from its reverse. -/
theorem onSide_rev_iff (h : ¬ (a = p ∧ b = q)) (h' : ¬ (a = q ∧ b = p)) :
    K.OnSide p q a b ↔ K.OnSide p q b a := by
  constructor
  · rintro (h1 | h1 | h1)
    · exact absurd h1 h
    · exact Or.inr (Or.inr h1)
    · exact Or.inr (Or.inl h1)
  · rintro (h1 | h1 | h1)
    · exact absurd ⟨h1.2, h1.1⟩ h'
    · exact Or.inr (Or.inr h1)
    · exact Or.inr (Or.inl h1)

end Circle

namespace Family

variable (M : Family K) {a b z : V}

/-- The group moves the darts. -/
instance : MulAction G M.Dart where
  smul g d := ⟨g • d.1, (M.smul_iff g).2 d.2.1, by
    show g • d.1.2 ≠ K.next (g • d.1.1)
    rw [K.next_smul]
    exact fun h => d.2.2 (smul_left_cancel g h)⟩
  one_smul d := Subtype.ext (one_smul G d.1)
  mul_smul g h d := Subtype.ext (mul_smul g h d.1)

theorem last_eq (d : M.Dart) (hz : M.adj d.1.1 z) (hzb : K.cyc d.1.1 z d.1.2)
    (hlast : ∀ w, M.adj d.1.1 w → K.cyc d.1.1 w d.1.2 → ¬ K.cyc d.1.1 z w) : M.last d = z := by
  by_contra hne
  rcases K.total (M.ne (M.adj_last d)) hne (M.ne hz) with h | h
  · exact M.not_cyc_last d hz hzb h
  · exact hlast _ (M.adj_last d) (M.cyc_last d) (K.rot (K.rot h))

theorem last_smul (g : G) (d : M.Dart) : M.last (g • d) = g • M.last d := by
  refine M.last_eq (g • d) ((M.smul_iff g).2 (M.adj_last d)) ((K.smul_iff g).2 (M.cyc_last d))
    fun w hw hwb hzw => ?_
  change M.adj (g • d.1.1) w at hw
  change K.cyc (g • d.1.1) w (g • d.1.2) at hwb
  change K.cyc (g • d.1.1) (g • M.last d) w at hzw
  rw [← smul_inv_smul g w] at hw hwb hzw
  exact M.not_cyc_last d ((M.smul_iff g).1 hw) ((K.smul_iff g).1 hwb) ((K.smul_iff g).1 hzw)

theorem next_smul (g : G) (d : M.Dart) : M.next (g • d) = g • M.next d :=
  Subtype.ext (Prod.ext (M.last_smul g d) rfl)

theorem next_ne (d : M.Dart) : M.next d ≠ d := fun h =>
  M.ne (M.adj_last d) (congrArg (fun x : M.Dart => x.1.1) h).symm

theorem next_next_ne (d : M.Dart) : M.next (M.next d) ≠ d := by
  intro h
  have h2 : M.last d = d.1.2 := congrArg (fun x : M.Dart => x.1.2) h
  exact K.not_cyc₂₂ (h2 ▸ M.cyc_last d)

end Family

end LowDimensionalTopology.Lerf.Chords
