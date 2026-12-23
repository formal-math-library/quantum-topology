import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.GerbeBunCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.Proofs.BunExtensions
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.ConstantCovectors

/-!
# Charts of the gerbe on the stack of bundles through geometric points

The gerbe of square roots of a line on the stack of bundles of a reductive group has charts locally
for smooth maps.  So it has a smooth chart through each point over an algebraically closed field,
and crystals with a point of the curve that are framed over a crystal on the gerbe have its
covectors.

## Main results

* `SatakeTheory.MainEquivalence.hasChartAt_of_smooth`: prestacks with charts locally.
* `SatakeTheory.MainEquivalence.hasChartAt_squareRootGerbe`: the gerbe.
* `SatakeTheory.MainEquivalence.hasConstantCovectors_of_openFrames`
-/

noncomputable section

universe u

open CategoryTheory ClassicalLanglands LanglandsStatement DerivedGeometry
  DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor SatakeTheory.Transforms
open AlgebraicGeometry (Spec Scheme IsSmoothProjectiveCurve)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k]

/-- **Charts through points over algebraically closed fields** exist if they do locally for smooth
maps. -/
theorem hasChartAt_of_smooth {X : ClassicalPrestack k} {a b x : X.obj} (hx : IsField (X.p.obj x))
    (hcl : letI := hx.toField; IsAlgClosed (X.p.obj x)) (ha : X.HasInfinitesimalLifting a)
    [Algebra.Smooth k (X.p.obj a)] [Nontrivial (X.p.obj b)] (f : a ⟶ b) {m : x ⟶ b}
    (hm : (X.p.map m).hom.toRingHom.Smooth) : Crystals.HasChartAt x := by
  let _ := hx.toField
  obtain ⟨r, hr⟩ := exists_retraction (F := X.p.obj x) hm
  obtain ⟨g, -, -⟩ := X.exists_factor m (𝟙 x) r ((X.p.map_id _).trans hr.symm)
  exact ⟨a, ha, ‹_›, ⟨f ≫ g⟩⟩

variable [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {C : Over (Spec (.of k))}
  [IsSmoothProjectiveCurve C.hom]

/-- **Charts of the gerbe** on the stack of bundles through geometric points. -/
theorem hasChartAt_squareRootGerbe (hG : HopfAlgebra.IsReductive k (A := H))
    (L : StackLine (bunStack C (hopfGroup k H))) {x : (squareRootGerbe L).obj}
    (hx : IsField ((squareRootGerbe L).p.obj x))
    (hcl : letI := hx.toField; IsAlgClosed ((squareRootGerbe L).p.obj x)) :
    Crystals.HasChartAt x := by
  obtain ⟨I, a, hs, ha, h⟩ := exists_smooth_gerbeCharts hG C L
  have := hx.isDomain
  obtain ⟨i, b, m, ⟨f⟩, hm, ⟨p, -⟩⟩ := h x ⊥
  have := hs i
  have := p.nontrivial
  exact hasChartAt_of_smooth hx hcl (ha i) f hm

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **(EIG)**: a functor from half-twisted crystals on bundles to those with a point of the curve,
whose value at a crystal has frames over this crystal, has constant covectors. -/
theorem hasConstantCovectors_of_openFrames (hG : HopfAlgebra.IsReductive k (A := H))
    {L : StackLine (bunStack C (hopfGroup k H))} {ι : Type u} [Subsingleton ι] (i : ι)
    {N : HoHalfTwisted L} {K : Type u} [CommRing K] [IsNoetherianRing K] [Algebra k K]
    {α : K →ₐ[k] End ((onGerbe L).obj N)}
    {V : HoHalfTwisted L ⥤ HoHalfTwistedProd L (pointsStack C ι)}
    (h : ∀ β : K →ₐ[k] End ((onGerbeProd L (pointsStack C ι)).obj (V.obj N)),
      (∀ a, ∃ f : N ⟶ N, (onGerbe L).map f = α a ∧
        (onGerbeProd L (pointsStack C ι)).map (V.map f) = β a) →
        HasOpenFrames (fiberProductFst (squareRootGerbe L).toFinal (pointsStack C ι).toFinal)
          ((fiberProductSnd (squareRootGerbe L).toFinal (pointsStack C ι).toFinal).comp
            (evalLabel C ι i)) (mapAction (Crystals.ofStable _) α)
              (mapAction (Crystals.ofStable _) β)) : HasConstantCovectors α V :=
  have := AlgebraicGeometry.SmoothOfRelativeDimension.smooth 1 C.hom
  hasConstantCovectors_of_frames i (hasFibreProducts_squareRootGerbe_bunStack L)
    (fun _ hy hcl => hasChartAt_squareRootGerbe hG L hy hcl) h

end SatakeTheory.MainEquivalence

end
