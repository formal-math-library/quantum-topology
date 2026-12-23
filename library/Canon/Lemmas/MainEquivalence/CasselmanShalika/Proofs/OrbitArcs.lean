import Canon.Lemmas.MainEquivalence.CasselmanShalika.BorelArcs
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.WhittakerCrystals
import Canon.Lemmas.SatakeTheory.PointWindow.LevelClass

/-!
# Points of Whittaker orbits and arcs of the Borel subgroup

A point of the affine Grassmannian in the Whittaker orbit of `t ^ κ`, moved by `t ^ ν`, is an arc of
the Borel subgroup times `t ^ (ν + κ)`.

## Main results

* `SatakeTheory.MainEquivalence.exists_arc_of_orbitPoint`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra SatakeTheory.OneLabel

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {ι : Type u} {D : CellDatum k H ι Λ (Λ →+ ℤ)} (hev : ∀ x l, D.P.toLinearMap x l = l x)
  (htor : D.torus = P.torus) [Algebra.Smooth k H]

include hev htor in
/-- **Points of Whittaker orbits** come from arcs of the Borel subgroup. -/
theorem exists_arc_of_orbitPoint [CharZero k] [Finite ι] [D.P.IsReduced]
    (R : RootDecomposition P.torus D.P) {b : D.P.Base}
    (hpos : P.positiveRoots = D.P.root '' {i | b.IsPos i}) {ν κ : Λ →+ ℤ} {B : CommAlgCat.{u} k}
    {h : LoopGroup k H B} {z} (φ : (orbitPoint D b (fun i => D.P.root' i ν) κ).obj z ⟶
      (⟨B, fun _ => h⟩ : FramedChain k H 1)) :
    ∃ a : ArcGroup k (H ⧸ P.borel) B,
      loopTorsorClass k H B (constantLoop k H B (P.loopPoint ν) * h) = loopTorsorClass k H B
        (Points.comap (Bialgebra.Quotient.mkBialgHom (R := k) P.borel)
          (ArcGroup.toLoopGroup k (H ⧸ P.borel) B a) *
            constantLoop k H B (P.loopPoint (ν + κ))) := by
  obtain ⟨c, hc⟩ := exists_arc_orbitPoint R hev htor hpos ν κ k
  let ψ : CommAlgCat.of k (MvPolynomial (D.OrbitIndex b (fun i => D.P.root' i ν) κ) k) ⟶ z.1 := z.2
  let χ : z.1 ⟶ B := φ.base
  obtain ⟨a, ha⟩ : h⁻¹ * (DiscChange.ofUnit χ 1).loops H ((DiscChange.ofUnit ψ 1).loops H
      (D.orbitPoint b _ κ k)) ∈ (ArcGroup.toLoopGroup k H B).range := φ.isArc 0
  rw [← DiscChange.loops_comp, ← DiscChange.ofUnit_comp_one, eq_inv_mul_iff_mul_eq] at ha
  let f := DiscChange.ofUnit (ψ ≫ χ) 1
  have hf (y : Λ →+ ℤ) : f.loops H (constantLoop k H (.of k _) (P.loopPoint y)) =
      constantLoop k H B (P.loopPoint y) :=
    (DiscChange.loops_ofUnit_one _ _).trans (map_constantLoop k H (ψ ≫ χ) _)
  refine ⟨f.arcs _ c, loopTorsorClass_eq_iff.2 ⟨a, ?_⟩⟩
  rw [mul_assoc, ha, ← hf, ← map_mul, ← hc, map_mul, hf]
  exact congrArg (· * _) ((Points.pointsMap_comap _ f.laurent _).trans
    (congrArg (Points.comap _) (f.loops_toLoopGroup _ c)))

end SatakeTheory.MainEquivalence

end
