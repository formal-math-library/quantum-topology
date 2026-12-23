/-
The exterior of a surgery presentation in Turaev's theorems.
-/
import Canon.Bridge.Proofs.SeibergWitten.SurgeryPresentation
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.CableSpace.ParallelSeries
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.PieceClass

/-!
# The exterior of a surgery presentation over the whole first homology

In a surgery presentation of a closed three-manifold a class has on each parallel of the tube
twisted once the value it has on the meridian.  The homology of the exterior is free on the
meridians, so it maps to the whole first homology of the manifold, torsion included.  Along both
the class and its opposite the series of the exterior times the factors of the parallels is one
polynomial.

## Main results

* `SeibergWitten.MengTaubes.apply_parallel_eq_apply_meridian`: the classes of the parallels.
* `SeibergWitten.MengTaubes.exists_exterior_polynomial`: the series for a class and its opposite.
-/

open scoped Manifold ContDiff
open Metric Set Knot SingularHomology GroupRing AddMonoidAlgebra
open Manifold3.EightResolution (torusAxisFst)

noncomputable section

namespace SeibergWitten.MengTaubes

open TorsionSide

attribute [local instance] TorusSystem.addCommGroupH

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [SecondCountableTopology M]
  [ConnectedSpace M]

/-- **The exterior of a presentation**: where the homology of the exterior maps to the whole first
homology by the meridians, an integral class has on a parallel of the tube twisted once its value
on the meridian. -/
theorem apply_parallel_eq_apply_meridian (o : Manifold.Orientation (𝓡 3) M) {n : ℕ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {R : Tube L}
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hg : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) R 0 1 o g)
    (μ : Fin n → C(Circle, M)) (hμ : ∀ i (z : Circle), μ i z = g (R i (0, (z : ℂ))))
    (incl : (linkPiece (R.twist fun _ => 1) (Manifold.sphereOrientation 3)).H →+ integralH1 M)
    (hincl : ∀ i, incl ((R.twist fun _ => 1).pieceMeridian i) =
      integralH1.map (μ i) integralH1.circleGenerator)
    (α : integralH1 M →+ ℤ) (i : Fin n) :
    α (incl ((linkPiece (R.twist fun _ => 1) (Manifold.sphereOrientation 3)).classMap
      (integralH1.map
        ((linkPiece (R.twist fun _ => 1) (Manifold.sphereOrientation 3)).torus i)
        (integralH1.map torusAxisFst integralH1.circleGenerator)))) =
      α (integralH1.map (μ i) integralH1.circleGenerator) := by
  let c : (closedPiece o).H →+ ℤ := QuotientAddGroup.lift _ α fun x hx =>
    (isOfFinAddOrder_iff_eq_zero _).1 (α.isOfFinAddOrder hx)
  obtain ⟨hT, hl⟩ := sum_linkingMatrix_twist_mul_eq o hg μ hμ c
  obtain ⟨d, hdm, hdp⟩ := exists_linkPiece_hom (o := Manifold.sphereOrientation 3)
    (R.twist fun _ => 1) hT fun j => α (integralH1.map (μ j) integralH1.circleGenerator)
  have hd : α.comp incl = d :=
    linkPiece_hom_ext (o := Manifold.sphereOrientation 3) (R.twist fun _ => 1) fun j => by
      refine Eq.trans ?_ (hdm j).symm
      refine (congrArg (α.comp incl) ((R.twist fun _ => 1).pieceMeridian_eq j).symm).trans ?_
      show α (incl ((R.twist fun _ => 1).pieceMeridian j)) = _
      rw [hincl]
  refine (DFunLike.congr_fun hd _).trans ((hdp i).trans ?_)
  simp only [smul_eq_mul]
  exact hl i

variable {K : Comparison} {J : Valuation (geometricSystem K)}
  (hglue : ∀ {E P M : TorusManifold} [PathConnectedSpace P.carrier]
    [PathConnectedSpace M.carrier] (f : TorusGluing E P M), f.numSeams = 1 → f.IsLinear →
      ∀ F : EndMatching P Pants.piece, (∃ ε, F.torusMap = TorusTubes.pantsTorusMap ε) →
      ∀ b : K.Base E, ∃ (b₂ : K.Base P) (bM : K.Base M) (s : M.H) (σ : ℤˣ),
        K.IsGlueComparison b b₂ bM f s σ)
  (hpants : ∀ (P : TorusManifold) (F : EndMatching P Pants.piece),
    (∃ ε, F.torusMap = TorusTubes.pantsTorusMap ε) → ∀ (b : K.Base P) (φ : P.H →+ ℤ),
      φ (F.homologyEquiv.symm (Pants.homologyEquiv.symm (0, 0, 1))) ≠ 0 →
      ∃ (e : ℤ) (ε : ℤˣ), J.valueAlong (K.piece P b) φ =
        ⇑(single e (ε : ℤ) *
          (single (φ (F.homologyEquiv.symm (Pants.homologyEquiv.symm (0, 0, 1)))) 1 - 1) :
          AddMonoidAlgebra ℤ ℤ).coeff)

include hglue hpants in
/-- **One polynomial for a class and its opposite**: the series of the exterior along either,
times the factors of the parallels, for a class which vanishes on no parallel. -/
theorem exists_exterior_polynomial {n : ℕ} [NeZero n]
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Tube L)
    (φ : Fin n → TorusDiffeomorph) (hφ : ∀ i x y, φ i (x * y) = φ i x * φ i y)
    (b : K.Base ((linkPiece T (Manifold.sphereOrientation 3)).reparam φ)) :
    ∃ z : AddMonoidAlgebra ℤ (linkPiece T (Manifold.sphereOrientation 3)).H,
      ∀ c : (linkPiece T (Manifold.sphereOrientation 3)).H →+ ℤ,
      (∀ i : Fin n, c ((linkPiece T (Manifold.sphereOrientation 3)).classMap (integralH1.map
        ((linkPiece T (Manifold.sphereOrientation 3)).torus i)
        (integralH1.map torusAxisFst integralH1.circleGenerator))) ≠ 0) →
      ∀ σ : ℤˣ,
        IsFiniteBelow ((σ : ℤ) • c)
          (J.series (K.piece ((linkPiece T (Manifold.sphereOrientation 3)).reparam φ) b)
            ((σ : ℤ) • c)) ∧
        seriesAction (∏ i : Fin n, (single
            ((linkPiece T (Manifold.sphereOrientation 3)).classMap (integralH1.map
              ((linkPiece T (Manifold.sphereOrientation 3)).torus i)
              (integralH1.map torusAxisFst integralH1.circleGenerator))) 1 - 1))
          (J.series (K.piece ((linkPiece T (Manifold.sphereOrientation 3)).reparam φ) b)
            ((σ : ℤ) • c)) = ⇑z.coeff := by
  obtain ⟨z, hz⟩ := exists_parallelSeries hglue hpants T φ hφ b
  exact ⟨z, fun c hc σ => hz _ fun i => mul_ne_zero σ.ne_zero (hc i)⟩

end SeibergWitten.MengTaubes

end
