/-
The maps that add a crossing of the torus, along joined paths.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.NeckTheory

/-!
# Necks and joined paths

In a theory of necks the map `x ↦ x × {p}` to the object of a path, followed by the identification
of two paths, is the map to the object of every regular path near one that is joined to the first.

## Main result

* `RefinedNotions.SignedNaturality.NeckTheory.exists_isNeck_of_isJoined`: joined paths.
-/

open CategoryTheory Set HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff Topology ENNReal

universe u v

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **Joined paths.** When the morphism `g` to the object of a path is the map `x ↦ x × {p}`, so is
the composite with the identification for all regular paths near a path that is joined to it. -/
theorem NeckTheory.exists_isNeck_of_isJoined {f : Flavour} {E : PointedDiagram} {m : Fin E.k}
    {C : Type u} [Category.{v} C] {N : NeckPlace E} {c : BoundaryCoordinates E.Surface 1}
    {hc : IsShrunkCoordinate c N.coord (1 / 2)} {K : CircleTheory f m C}
    {K' : CircleTheory (E := N.model hc) f m C} (B : NeckTheory hc K K') {S : TupleSystem E}
    {a b : CircleFamily E} {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b}
    {hx : CurveFamily.Crosses a b} {Z : MarkedSurface E.Surface} {r : CirclePath S ha hb hx Z}
    {S' : TupleSystem (N.model hc)} {a' b' : CircleFamily (N.model hc)}
    {ha' : IsDiagramFamily (N.model hc) a'} {hb' : IsDiagramFamily (N.model hc) b'}
    {hx' : CurveFamily.Crosses a' b'}
    {P P' : PositiveDatum (D := withCircles ha' hb' hx') {x | x.1 ∈ S' a' b'}} (h : P.IsJoined P')
    {hk hS hord}
    {q : LowPath (D := withCircles ha' hb' hx') P.data 3 {x | x.1 ∈ S' a' b'} P.surface}
    (hq : q.1 = P.path) {p : AngleTorus} {g}
    (hg : B.IsNeck p r (⟨_, q⟩ : CirclePath (E := N.model hc) S' ha' hb' hx' _) g) :
    ∃ O ∈ 𝓝 (datumPath P'),
      ∀ q' : LowPath (D := withCircles ha' hb' hx') P'.data 3 {x | x.1 ∈ S' a' b'} P'.surface,
        q'.1 ∈ O → B.IsNeck p r (⟨_, q'⟩ : CirclePath (E := N.model hc) S' ha' hb' hx' _)
          (g ≫ (K'.transport hk hS hord
            (⟨_, q⟩ : CirclePath (E := N.model hc) S' ha' hb' hx' _) ⟨_, q'⟩).hom) := by
  induction h with
  | refl =>
    obtain ⟨O, hO, O', hO', key⟩ := B.comp_transport r (.data P.surface P.data P.data P.path
      P.isPath P.isPath P.isPositive) (hk := hk) (hS := hS) (hord := hord)
    exact ⟨O', hO', fun q' hq' => key q q' (mem_of_eq_of_mem hq (mem_of_mem_nhds hO)) hq' hg⟩
  | @tail P₁ P₂ _ h ih =>
    obtain ⟨O₁, hO₁, ih⟩ := ih
    obtain ⟨O, hO, O', hO', key⟩ := B.comp_transport r h (hk := hk) (hS := hS) (hord := hord)
    obtain ⟨r', hr', hr₁⟩ := exists_lowPath_mem _ P₁.isPath (Filter.inter_mem hO hO₁)
    refine ⟨O', hO', fun q' hq' => ?_⟩
    have h₁ := key r' q' hr' hq' (ih r' hr₁)
    rwa [Category.assoc, ← Iso.trans_hom, K'.transport_trans] at h₁

end RefinedNotions.SignedNaturality
