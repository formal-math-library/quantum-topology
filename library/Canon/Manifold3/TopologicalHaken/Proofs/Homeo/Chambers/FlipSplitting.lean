/-
The splitting of the group of a double extended by the flip.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.MirrorSets
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Splitting.Assemble
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Data.ZMod.Basic

/-!
# The flipped splitting of a double

The fundamental group of a double at a point of the seam is extended by the flip.  A rigid
splitting of the group with finitely many orbits extends to the larger group after subdivision.
There the flip is an involution of the tree twisted by the flip on the group and no reflection
inverts an edge, as a crossing times the flip is an involution.

## Main definitions

* `LowDimensionalTopology.Doubling.FlipGroup`: the group extended by the flip.
* `LowDimensionalTopology.Chambers.TreeFlip.ofAction`: the involution of a tree on which it acts.

## Main results

* `LowDimensionalTopology.Chambers.TreeFlip.ofAction_not_adj_mirror`: no reflection inverts an edge.
* `LowDimensionalTopology.Chambers.exists_rigidSplitting_flipGroup`: the extended splitting.
-/

noncomputable section

open SimpleGraph MulAction Canon.TreeSplitting
open Path.Homotopic (Quotient)

namespace LowDimensionalTopology

universe u

variable {X M : Type u} [TopologicalSpace X] [TopologicalSpace M] (D : Doubling X M) (a₀ : D.seam)

namespace Doubling

/-- The flip as an automorphism of the fundamental group. -/
def flipAut : MulAut (FundamentalGroup M (D.base a₀)) :=
  (D.flipHom a₀).toMulEquiv (D.flipHom a₀) (MonoidHom.ext (D.flipHom_flipHom a₀))
    (MonoidHom.ext (D.flipHom_flipHom a₀))

/-- The action of the group of order two by the flip. -/
def flipAction : Multiplicative (ZMod 2) →* MulAut (FundamentalGroup M (D.base a₀)) where
  toFun s := if s = 1 then 1 else D.flipAut a₀
  map_one' := if_pos rfl
  map_mul' s s' := by
    have h : ∀ s : Multiplicative (ZMod 2), s = 1 ∨ s = Multiplicative.ofAdd 1 := by decide
    have h2 : D.flipAut a₀ * D.flipAut a₀ = 1 := MulEquiv.ext (D.flipHom_flipHom a₀)
    have h1 : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
    have h3 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 := by decide
    rcases h s with rfl | rfl <;> rcases h s' with rfl | rfl <;> simp [h1, h2, h3]

/-- The fundamental group of the double extended by the flip. -/
abbrev FlipGroup : Type u :=
  FundamentalGroup M (D.base a₀) ⋊[D.flipAction a₀] Multiplicative (ZMod 2)

/-- The flip in the extended group. -/
def flipElem : D.FlipGroup a₀ :=
  SemidirectProduct.inr (Multiplicative.ofAdd 1)

/-- The flip in the extended group is an involution. -/
theorem flipElem_mul_self : D.flipElem a₀ * D.flipElem a₀ = 1 := by
  rw [flipElem, ← map_mul, show Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 by
    decide, map_one]

/-- The flip in the extended group acts on the fundamental group by the flip. -/
theorem flipElem_mul_inl (g : FundamentalGroup M (D.base a₀)) :
    D.flipElem a₀ * SemidirectProduct.inl g =
      SemidirectProduct.inl (D.flipHom a₀ g) * D.flipElem a₀ := by
  have h : D.flipAction a₀ (Multiplicative.ofAdd 1) g = D.flipHom a₀ g := by
    simp [flipAction, flipAut]
  rw [← h, SemidirectProduct.inl_aut, map_inv, flipElem, inv_mul_cancel_right]

/-- A crossing times the flip is an involution. -/
theorem inl_crossing_flipElem_sq {a : D.seam} (p : Quotient (D.base a₀) (D.copy false a)) :
    SemidirectProduct.inl (D.crossing a₀ p) * D.flipElem a₀ *
      (SemidirectProduct.inl (D.crossing a₀ p) * D.flipElem a₀) = 1 := by
  rw [← mul_assoc, mul_assoc _ (D.flipElem a₀) (SemidirectProduct.inl _), D.flipElem_mul_inl,
    ← mul_assoc, mul_assoc _ (D.flipElem a₀) (D.flipElem a₀), D.flipElem_mul_self, mul_one,
    ← map_mul, D.crossing_mul_flipHom, map_one]

end Doubling

namespace Chambers

variable {D a₀} {W : Type} [MulAction (D.FlipGroup a₀) W] {T : SimpleGraph W}

/-- The flip of a tree on which the extended group acts. -/
def TreeFlip.ofAction (hadj : PreservesAdj (D.FlipGroup a₀) T) :
    letI := MulAction.compHom W
      (SemidirectProduct.inl : FundamentalGroup M (D.base a₀) →* D.FlipGroup a₀)
    TreeFlip D a₀ T :=
  letI := MulAction.compHom W
    (SemidirectProduct.inl : FundamentalGroup M (D.base a₀) →* D.FlipGroup a₀)
  { map := fun v => D.flipElem a₀ • v
    map_map := fun v => by rw [← mul_smul, D.flipElem_mul_self, one_smul]
    map_smul := fun g v => by
      show D.flipElem a₀ • (SemidirectProduct.inl g : D.FlipGroup a₀) • v =
        (SemidirectProduct.inl (D.flipHom a₀ g) : D.FlipGroup a₀) • D.flipElem a₀ • v
      rw [← mul_smul, ← mul_smul, D.flipElem_mul_inl]
    map_adj := fun _ _ h => hadj _ h }

/-- No reflection inverts an edge when the extended group inverts none. -/
theorem TreeFlip.ofAction_not_adj_mirror (hadj : PreservesAdj (D.FlipGroup a₀) T)
    (hinv : NoInversion (D.FlipGroup a₀) T) (a : D.seam) (q : Quotient (a₀ : X) (a : X)) (u : W) :
    letI := MulAction.compHom W
      (SemidirectProduct.inl : FundamentalGroup M (D.base a₀) →* D.FlipGroup a₀)
    ¬ T.Adj u ((TreeFlip.ofAction hadj).mirror q u) := by
  intro h
  set r : D.FlipGroup a₀ :=
    SemidirectProduct.inl (D.crossing a₀ (a := a) (q.map (D.copy false))) * D.flipElem a₀
  have hr : r * r = 1 := D.inl_crossing_flipElem_sq a₀ _
  have h' : T.Adj u (r • u) := by rwa [mul_smul]
  exact hinv r h' rfl (by rw [← mul_smul, hr, one_smul])

/-- **A rigid splitting of the group of a double gives one of the group extended by the flip.**
The old vertices are among the new ones with the same stabilisers in the fundamental group, and
the other new vertices are small. -/
theorem exists_rigidSplitting_flipGroup {V : Type} [MulAction (FundamentalGroup M (D.base a₀)) V]
    {S : SimpleGraph V} {small : Set V} {fibre : V → FundamentalGroup M (D.base a₀)}
    (h : Splitting.IsRigidSplitting (⊤ : Subgroup (FundamentalGroup M (D.base a₀))) S small fibre)
    (hV : ∃ s : Set V, s.Finite ∧ ∀ v, ∃ g : FundamentalGroup M (D.base a₀), g • v ∈ s)
    (hD : ∃ s : Set (V × V), s.Finite ∧
      ∀ v w, S.Adj v w → ∃ g : FundamentalGroup M (D.base a₀), (g • v, g • w) ∈ s) :
    ∃ (W : Type) (_ : MulAction (D.FlipGroup a₀) W) (T : SimpleGraph W) (small' : Set W)
      (fibre' : W → D.FlipGroup a₀) (ι : V → W),
      Splitting.IsRigidSplitting
          (SemidirectProduct.inl : FundamentalGroup M (D.base a₀) →* D.FlipGroup a₀).range
          T small' fibre' ∧ Function.Injective ι ∧
        (∀ v, ι v ∈ small' ↔ v ∈ small) ∧
        (∀ w, (w ∉ small' ∨ ∃ g z, T.Adj w z ∧ (SemidirectProduct.inl g : D.FlipGroup a₀) • w = w ∧
          (SemidirectProduct.inl g : D.FlipGroup a₀) • z ≠ z) → ∃ v, ι v = w) ∧
        (∀ g v, (SemidirectProduct.inl g : D.FlipGroup a₀) • ι v = ι v ↔ g • v = v) ∧
        (∀ v, fibre' (ι v) = SemidirectProduct.inl (fibre v)) ∧
        (∃ s : Set W, s.Finite ∧ ∀ x : W, ∃ g : D.FlipGroup a₀, g • x ∈ s) ∧
        (∃ s : Set (W × W), s.Finite ∧
          ∀ x y : W, T.Adj x y → ∃ g : D.FlipGroup a₀, (g • x, g • y) ∈ s) ∧
        ∀ v, ∃ ν : V → W, (∀ a, S.Adj v a → T.Adj (ι v) (ν a)) ∧
          (∀ a b, S.Adj v a → S.Adj v b → ν a = ν b → a = b) ∧
          (∀ z, T.Adj (ι v) z → ∃ a, S.Adj v a ∧ ν a = z) ∧
          ∀ g a, g • v = v →
            (SemidirectProduct.inl g : D.FlipGroup a₀) • ν a = ν (g • a) := by
  set i : FundamentalGroup M (D.base a₀) →* D.FlipGroup a₀ := SemidirectProduct.inl
  have : i.range.Normal := by
    rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    infer_instance
  let f := MonoidHom.ofInjective (f := i) SemidirectProduct.inl_injective
  obtain ⟨W, act, T, small', fibre', ι, hW, hι, hsmall, hrigid, hstab, hfib, hrepV, hrepD,
      hnbrs⟩ := Splitting.exists_rigidSplitting_of_normal i.range f.symm h hV hD
  refine ⟨W, act, T, small', fibre', ι, hW, hι, hsmall,
    fun w hw => hrigid w (hw.imp_right fun ⟨g, z, hz⟩ => ⟨f g, z, hz⟩),
    fun g v => ?_, fun v => hfib v,
    hrepV, hrepD, fun v => ?_⟩
  · simpa [f, MonoidHom.ofInjective_apply] using hstab (f g) v
  · obtain ⟨ν, h1, h2, h3, h4⟩ := hnbrs v
    refine ⟨ν, h1, h2, h3, fun g a hg => ?_⟩
    have := h4 (f g) a (by simpa using hg)
    rwa [f.symm_apply_apply] at this

end Chambers

end LowDimensionalTopology

end
