/-
Signs for two families of data, with their references.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ConvexSigns

/-!
# Signs over a set of data

Two strips stand beside the monopole equations for two families of data. Over a set of parameters,
the signs of the operators on these two copies agree with complex ones, and there are limits for
references, which move with the data.

## Main definition

* `FurtherProofs.MonopoleKnot.DataPath.AreSignsOver`: signs and references over a set of data.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_areSignsOver`: they exist over compact convex sets.
-/

open Manifold MeasureTheory UniformSpace
open scoped ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.DataPath

open InstantonKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The values of two strips, each beside the values over the slice of one of the data `P` and `P'`
at `z`. -/
abbrev CopiesAt (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (P P' : DataPath Y V)
    (z : V) : Type _ :=
  Copies H (Completion (SmoothSection (P.datum z).pairs)) H
    (Completion (SmoothSection (P'.datum z).pairs))

/-- **Signs over the set `S`** of data for two copies: the references `t` and `t'` have the signs
`u` and `u'`, and the signs `f` of the operators on both copies agree with the complex ones. -/
structure AreSignsOver (P P' : DataPath Y V) (S : Set V) (R : PathOperator H)
    (t : ∀ z : S, (P.datum z).Limit) (t' : ∀ z : S, (P'.datum z).Limit)
    (u : ∀ z : S, (P.datum z).LimitSigns → ℤ) (u' : ∀ z : S, (P'.datum z).LimitSigns → ℤ)
    (J C : ∀ z : S, CopiesAt H P P' z →L[ℝ] CopiesAt H P P' z)
    (f : ∀ z : S, (unitInterval → CopiesAt H P P' z →L[ℝ] CopiesAt H P P' z) →
      BorderFunction (SquarePaths (CopiesAt H P P' z)) (SquarePaths (CopiesAt H P P' z))) :
    Prop where
  isMovingLimit : P.IsMovingLimit (fun z : S => (z : V)) t
  isMovingLimit' : P'.IsMovingLimit (fun z : S => (z : V)) t'
  isSymmetric (z : S) : (t z).term.toLinearMap.IsSymmetric
  isSymmetric' (z : S) : (t' z).term.toLinearMap.IsSymmetric
  isReferenceSign : P.IsReferenceSign (fun z : S => (z : V)) t u
  isReferenceSign' : P'.IsReferenceSign (fun z : S => (z : V)) t' u'
  areCopiesStructures : AreCopiesStructures (fun z : S => P.sliceChange z 0)
    (fun z : S => P'.sliceChange z 0) R (fun z => -(P.datum z).green (t z).term) R
      (fun z => -(P'.datum z).green (t' z).term) J C
  areCopiesSigns : AreCopiesSigns (fun z : S => P.sliceChange z 0) (fun z : S => P'.sliceChange z 0)
    (one_mul (1 : ℝ)) R (fun z => -(P.datum z).green (t z).term) R
      (fun z => -(P'.datum z).green (t' z).term) J C f

/-- **Signs over a compact convex set**, if there are complex structures for all references. -/
theorem exists_areSignsOver (P P' : DataPath Y V) {S : Set V} (hc : IsCompact S) (hS : Convex ℝ S)
    (hne : S.Nonempty) {a : ℝ} (ha : a ≠ 0) {R : PathOperator H} (hR : IsStatic a R)
    {Φ : (∀ z : S, (P.datum z).Limit) → (∀ z : S, (P'.datum z).Limit) →
      (∀ z : S, CopiesAt H P P' z →L[ℝ] CopiesAt H P P' z) →
        (∀ z : S, CopiesAt H P P' z →L[ℝ] CopiesAt H P P' z) → Prop}
    (h : ∀ {t t'}, P.IsMovingLimit (fun z : S => (z : V)) t →
      P'.IsMovingLimit (fun z : S => (z : V)) t' → (∀ z, (t z).term.toLinearMap.IsSymmetric) →
        (∀ z, (t' z).term.toLinearMap.IsSymmetric) → ∃ J C, Φ t t' J C ∧
          AreCopiesStructures (fun z : S => P.sliceChange z 0) (fun z : S => P'.sliceChange z 0) R
            (fun z => -(P.datum z).green (t z).term) R (fun z => -(P'.datum z).green (t' z).term)
              J C) :
    ∃ t t' u u' J C f, Φ t t' J C ∧ P.AreSignsOver P' S R t t' u u' J C f := by
  have h1 := P.exists_isReferenceSign_of_convex hc hS hne
  have h2 := P'.exists_isReferenceSign_of_convex hc hS hne
  obtain ⟨t, u, ht, hts, hu⟩ := h1
  obtain ⟨t', u', ht', hts', hu'⟩ := h2
  have h3 := h ht ht' hts hts'
  obtain ⟨J, C, hΦ, hJ⟩ := h3
  have h4 := P.exists_areCopiesSigns_of_convex P' hS hne (hσ := one_mul 1) ha hR hR ht ht' hts
    hts' hJ
  obtain ⟨f, hf⟩ := h4
  exact ⟨t, t', u, u', J, C, f, hΦ, ht, ht', hts, hts', hu, hu', hJ, hf⟩

end FurtherProofs.MonopoleKnot.DataPath
