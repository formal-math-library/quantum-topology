/-
Classes of based three-manifolds with values in pairs of handlebodies.
-/
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.CarriedReadings
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.TotalReadings

/-!
# Theories of classes

The elements of the Floer homology of based three-manifolds have values in pairs of handlebodies, at
each side with these handlebodies, and surgery on a knot above the side exchanges the second
handlebody.  This is so over the field with two elements, and over the integers up to sign.  What
both have in common is a theory of classes.

## Main definitions

* `RefinedNotions.ClassTheory`: theories of classes.
* `RefinedNotions.ClassTheory.GoesTo`: exchanges at a side carry one class to another one.

## Main results

* `RefinedNotions.ClassTheory.IsReading.eq_pair`: a class has values in one pair.
* `RefinedNotions.ClassTheory.exists_isReading_ne_zero`: classes have values over each side.
-/

noncomputable section

open CategoryTheory Set Function Canon FloerAnalysis HeegaardFloer StatementNotions
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality BasedSurface
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ContDiff

namespace RefinedNotions

/-- A *theory of classes*: the `Spin^c` structures of based three-manifolds have classes, which have
values in pairs of handlebodies, and exchanges of the second handlebody carry values along. -/
structure ClassTheory where
  /-- The classes of a structure. -/
  Class {Y : BasedThreeManifold} (s : Y.SpinClass) : Type 1
  /-- The values in a pair of handlebodies. -/
  Value {F : BasedSurface} (P : BodyPair F) : Type
  [zeroClass {Y : BasedThreeManifold} (s : Y.SpinClass) : Zero (Class s)]
  [zeroValue {F : BasedSurface} (P : BodyPair F) : Zero (Value P)]
  /-- The class has the value `z` in the pair `P` at the side `V`, the boundary of which is `F`,
  included by `i`. -/
  IsReading {Y : BasedThreeManifold} {s : Y.SpinClass} {F : BasedSurface} (V : BasedSide Y)
    (i : C(F, Y.carrier)) (P : BodyPair F) (a : Class s) (z : Value P) : Prop
  exists_vertex {Y : BasedThreeManifold} {s : Y.SpinClass} {F : BasedSurface} {V : BasedSide Y}
    {i : C(F, Y.carrier)} {P : BodyPair F} {a : Class s} {z : Value P} (h : IsReading V i P a z) :
    ∃ (n : FloerVertex Y .hat s) (d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F),
      IsDiagramPair s n.diagram d P ∧ n.side = V ∧ ∀ y, i (d y) = n.diagram.inclusion y
  exists_isReading {Y : BasedThreeManifold} {s : Y.SpinClass} {F : BasedSurface}
    {n : FloerVertex Y .hat s} {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {P : BodyPair F}
    (h : IsDiagramPair s n.diagram d P) {i : C(F, Y.carrier)}
    (hi : ∀ y, i (d y) = n.diagram.inclusion y) (a : Class s) : ∃ z, IsReading n.side i P a z
  unique {Y : BasedThreeManifold} {s : Y.SpinClass} {F : BasedSurface} {V : BasedSide Y}
    {i : C(F, Y.carrier)} {P : BodyPair F} {a : Class s} {z z' : Value P}
    (h : IsReading V i P a z) (h' : IsReading V i P a z') : z = z'
  eq_zero_iff {Y : BasedThreeManifold} {s : Y.SpinClass} {F : BasedSurface} {V : BasedSide Y}
    {i : C(F, Y.carrier)} {P : BodyPair F} {a : Class s} {z : Value P} (h : IsReading V i P a z) :
    z = 0 ↔ a = 0
  eq_zero {Y : BasedThreeManifold} {s : Y.SpinClass} {n : FloerVertex Y .hat s}
    (hn : ¬(n.diagram.spinGenerators s).Nonempty) (a : Class s) : a = 0
  /-- The second handlebody is exchanged. -/
  Exchange {F : BasedSurface} (P Q : BodyPair F) : Prop
  lower_eq {F : BasedSurface} {P Q : BodyPair F} (h : Exchange P Q) : Q.lower = P.lower
  /-- The map of an exchange. -/
  map {F : BasedSurface} {P Q : BodyPair F} (h : Exchange P Q) : Value P → Value Q
  map_zero {F : BasedSurface} {P Q : BodyPair F} (h : Exchange P Q) : map h 0 = 0

namespace ClassTheory

instance {H : ClassTheory} {Y : BasedThreeManifold} (s : Y.SpinClass) : Zero (H.Class s) :=
  H.zeroClass s

instance {H : ClassTheory} {F : BasedSurface} (P : BodyPair F) : Zero (H.Value P) := H.zeroValue P

variable {H : ClassTheory} {Y : BasedThreeManifold} {s : Y.SpinClass} {F : BasedSurface}
  {V : BasedSide Y} {i : C(F, Y.carrier)} {P P' : BodyPair F} {a : H.Class s} {z : H.Value P}
  {z' : H.Value P'}

/-- A structure has the pair in which one of its classes has a value. -/
theorem IsReading.isDiagramPair (h : H.IsReading V i P a z)
    (hs : ∀ n : FloerVertex Y .hat s, (n.diagram.spinGenerators s).Nonempty) {t : Y.SpinClass}
    {n : FloerVertex Y .hat t} (hn : n.side = V) {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
    (hd : ∀ y, i (d y) = n.diagram.inclusion y) : IsDiagramPair s n.diagram d P := by
  obtain ⟨n', d', h, hn', hd'⟩ := H.exists_vertex h
  refine h.of_lowerBody_eq (hs n') ?_ (n.inclusion_basepoint.trans n'.inclusion_basepoint.symm)
    (funext fun y => ((hd _).symm.trans (congrArg i (d.apply_symm_apply y))).trans
      ((hd' _).symm.trans (congrArg i (d'.apply_symm_apply y))).symm)
  rw [← closure_side, ← closure_side, hn, hn']

/-- **A class has values in one pair**, unless it is zero. -/
theorem IsReading.eq_pair (h : H.IsReading V i P a z) (h' : H.IsReading V i P' a z') (ha : a ≠ 0) :
    P = P' := by
  have hs : ∀ n : FloerVertex Y .hat s, (n.diagram.spinGenerators s).Nonempty := fun n => by
    by_contra hn
    exact ha (H.eq_zero hn a)
  obtain ⟨n', d', h', hn', hd'⟩ := H.exists_vertex h'
  exact (h.isDiagramPair hs hn' hd').unique h' (hs n')

/-- The surface on which a class has values is that of each diagram of the side. -/
theorem IsReading.exists_chart (h : H.IsReading V i P a z) {t : Y.SpinClass}
    {n : FloerVertex Y .hat t} (hn : n.side = V) :
    ∃ d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F, ∀ y, i (d y) = n.diagram.inclusion y := by
  obtain ⟨n₁, d₁, h₁, hn₁, hi⟩ := H.exists_vertex h
  have hl : n.diagram.lowerBody = n₁.diagram.lowerBody := by
    rw [← closure_side, ← closure_side, hn, hn₁]
  obtain ⟨φ, -, hφ⟩ := exists_marking (D := n₁.diagram) (genus_eq_of_lowerBody_eq hl ▸ h₁.genus_pos)
    hl.symm (upperBody_eq_of_lowerBody_eq hl).symm
  exact ⟨φ.trans d₁, fun y => (hi _).trans (congrFun hφ y)⟩

/-- The surface on which a class has values. -/
theorem IsReading.isSmoothEmbedding (h : H.IsReading V i P a z) :
    Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ i ∧ range i = frontier V.carrier ∧
      i F.point = Y.basepoint ∧ ∀ u : ∀ x, i x ∈ V.carrierᶜ, P.upper = dyingLoops i u := by
  obtain ⟨n, d, h, hn, hi⟩ := H.exists_vertex h
  let u : VertexReading n := ⟨F, d, P, h⟩
  obtain rfl : i = u.incl := ContinuousMap.ext fun y =>
    (congrArg i (d.apply_symm_apply y)).symm.trans (hi _)
  subst hn
  exact ⟨u.isSmoothEmbedding_incl, u.range_incl, u.incl_point, u.upper_pair⟩

/-- The first handlebody of a pair in which a class has values. -/
theorem IsReading.lower_eq (h : H.IsReading V i P a z) (u : ∀ x, i x ∈ closure V.carrier) :
    P.lower = dyingLoops i u := by
  obtain ⟨n, d, h, hn, hi⟩ := H.exists_vertex h
  let r : VertexReading n := ⟨F, d, P, h⟩
  obtain rfl : i = r.incl := ContinuousMap.ext fun y =>
    (congrArg i (d.apply_symm_apply y)).symm.trans (hi _)
  subst hn
  exact r.lower_pair u

/-- **Nonzero classes have values over each side.** -/
theorem exists_isReading_ne_zero (hg : ∀ n : FloerVertex Y .hat s, n.side = V → 0 < n.diagram.genus)
    (ha : a ≠ 0) : ∃ (F : BasedSurface) (i : C(F, Y.carrier)) (P : BodyPair F) (z : H.Value P),
      H.IsReading V i P a z ∧ z ≠ 0 := by
  let n : FloerVertex Y .hat s := vertexOver .hat s V
  have hn : n.side = V := side_vertexOver V
  obtain ⟨u⟩ := nonempty_vertexReading (hg n hn) (by_contra fun hk => ha (H.eq_zero hk a))
  obtain ⟨z, hz⟩ := H.exists_isReading u.isDiagramPair u.incl_chart a
  exact ⟨u.surface, u.incl, u.pair, z, hn ▸ hz, fun h => ha ((H.eq_zero_iff hz).1 h)⟩

variable {X X₀ : BasedThreeManifold} {L : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube L}
  {k : (reversed X₀).SpinClass} {s : (reversed X).SpinClass}

/-- The class `a` *goes to* `b` at the side `W`: in every pair of handlebodies of `W` the exchange
of the handlebodies above it carries the value of `a` to that of `b`, or to zero if `b` has no
value in this pair. -/
structure GoesTo (H : ClassTheory) (E : DualTube X X₀ T) (W : BasedSide X) (a : H.Class k)
    (b : H.Class s) : Prop where
  eq_zero : a = 0 → b = 0
  map_eq {F : BasedSurface} {i₀ : C(F, X₀.carrier)} {i : C(F, X.carrier)}
    (hi : ∀ x, E.toBase (i₀ x) = i x) {W₀ : BasedSide (reversed X₀)}
    (hW₀ : W₀.carrier = E.toBase ⁻¹' W.carrier) {P Q : BodyPair F} (h : H.Exchange P Q)
    (hW : ∀ x, i x ∈ W.carrierᶜ) (hQ : Q.upper = dyingLoops i hW) {z₀ : H.Value P}
    (hz₀ : H.IsReading W₀ i₀ P a z₀) :
    (∀ z, H.IsReading (turnedSide W) i Q b z → H.map h z₀ = z) ∧
      ((∀ z, ¬H.IsReading (turnedSide W) i Q b z) → H.map h z₀ = 0)

end ClassTheory

end RefinedNotions

end
