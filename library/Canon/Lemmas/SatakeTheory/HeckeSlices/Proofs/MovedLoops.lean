import Canon.Lemmas.SatakeTheory.CasselmanShalika.Coefficients
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.JetFamilies
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.LatticeActions

/-!
# Families of lattices moved by jets, as families of loops

The jets move the lattices of the loops `t^(-l) u t^l`.  The moved family consists of the lattices
of the products of two families of loops, the second one being `u t^l`.

## Main results

* `SatakeTheory.HeckeSlices.map_jetOrbit_loopPointOver`: the moved lattices of any family of loops.
* `SatakeTheory.HeckeSlices.exists_jetOrbit_eq_classWindow`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra ClassicalLanglands LanglandsStatement
open LanglandsStatement.PuncturedDiscData
open SatakeTheory.OpenWindow (isLoopClass_loopTorsorClass)
open SatakeTheory.OneLabel
open Algebra.TensorProduct (includeLeft)
open LaurentSeries (mapCoeffAlgHom)
open scoped PowerSeries

namespace SatakeTheory.HeckeSlices

section Loops

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H} {N : ℕ}
  {A B : CommAlgCat.{u} k}

/-- Arcs as loops are natural in the algebra. -/
theorem pointsMap_toLoopGroup (f : A ⟶ B) (a : ArcGroup k H A) :
    pointsMap k H (mapCoeffAlgHom f.hom) (ArcGroup.toLoopGroup k H A a) =
      ArcGroup.toLoopGroup k H B (pointsMap k H (PowerSeries.mapAlgHom f.hom) a) :=
  (pointsMap_comp k H _ _ a).symm.trans ((congrArg (fun f ↦ pointsMap k H f a)
    (ofPowerSeriesAlgHom_mapAlgHom k f)).trans (pointsMap_comp k H _ _ a))

private theorem loopPointOver_congr {g g' : LoopGroup k H B} (e : g = g')
    (hg : OneLabel.HasLevel ρ N g) (hg' : OneLabel.HasLevel ρ N g') :
    loopPointOver hg = loopPointOver hg' := by
  subst e
  rfl

/-- **The lattices of a family of loops, moved by jets**, are those of the products. -/
theorem map_jetOrbit_loopPointOver [Algebra.FormallySmooth k H] {x : LoopGroup k H A}
    (hx : OneLabel.HasLevel ρ N x) (v : jetProduct k H N A ⟶ B) {y : LoopGroup k H B}
    (hy : OneLabel.HasLevel ρ N y)
    (h : ArcGroup.toLoopGroup k H B (jetArc (v.hom.comp includeLeft)) *
      mapLoop (jetProductSnd k H N A ≫ v) x = y) :
    testHom v ≫ jetOrbit (loopPointOver hx) = loopPointOver hy :=
  (map_jetOrbit _ v).trans ((congrArg ((ρ.discJetPoints N).act B (pointJet _))
    (Over.OverMorphism.ext (map_windowPoint hx (jetProductSnd k H N A ≫ v).hom))).trans
      ((act_jet_loopPointOver (hx.map _) (jetArc _)).trans (loopPointOver_congr
        (by rw [map_one, mul_one, DiscChange.loops_id]; exact h) _ _)))

end Loops

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] {ρ : MatrixRealisation k H} {N M n : ℕ} {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ} [P.radical.IsHopfIdeal k]
  {l : Λ →+ ℤ} {u : Points k (H ⧸ P.radical) (MvPolynomial (Fin n) k)⟦X⟧}

private theorem toLoopGroup_mul_movedArc {m : ℕ} {J B : CommAlgCat.{u} k}
    (φ : JetAlgebra k H m →ₐ[k] J) (p : J ⟶ B) (q : affineAlgebra k n ⟶ B) :
    ArcGroup.toLoopGroup k H B (jetArc (p.hom.comp φ)) *
        pointsMap k H (mapCoeffAlgHom q.hom) (P.movedArc (R := affineAlgebra k n) l 0 u) =
      pointsMap k H (mapCoeffAlgHom p.hom) (ArcGroup.toLoopGroup k H J (jetArc φ) *
        pointsMap k H (mapCoeffAlgHom (Algebra.ofId k J)) (P.loopPoint l)⁻¹) *
          pointsMap k H (mapCoeffAlgHom q.hom) (P.arcLoop (R := affineAlgebra k n) l u) := by
  rw [BorelTorus.movedArc, add_zero, map_mul, map_mul, map_inv, map_inv, map_inv,
    pointsMap_toLoopGroup, map_jetArc, ← pointsMap_comp k H (mapCoeffAlgHom p.hom),
    ← pointsMap_comp k H (mapCoeffAlgHom q.hom), ← LaurentSeries.mapCoeffAlgHom_comp,
    ← LaurentSeries.mapCoeffAlgHom_comp,
    Subsingleton.elim (p.hom.comp (Algebra.ofId k J)) (q.hom.comp (Algebra.ofId k _)), mul_assoc]

/-- **The lattices of `t^(-l) u t^l`, moved by all jets**, as a family of products of loops. -/
theorem exists_jetOrbit_eq_classWindow
    (hN : OneLabel.HasLevel ρ N (P.arcLoop (R := affineAlgebra k n) l u))
    (hM : OneLabel.HasLevel ρ M (P.loopPoint l)⁻¹)
    (hx : OneLabel.HasLevel ρ (N + M) (P.movedArc (R := affineAlgebra k n) l 0 u)) :
    ∃ (g : LoopGroup k H (jets k H (N + M))) (hg : OneLabel.HasLevel ρ M g),
      ∀ A : CommAlgCat.{u} k, testHom (jetProductMap H A (affineAlgebra k n) (N + M)) ≫
        jetOrbit (loopPointOver hx) = classWindow (isLoopClass_loopTorsorClass.2
          (hasLevel_mulLoops (hg.map (prodSnd A _).hom) hN)) := by
  let J := jets k H (N + M)
  let φ : JetAlgebra k H (2 * (N + M)) →ₐ[k] J := .id k _
  have hg : OneLabel.HasLevel ρ M (ArcGroup.toLoopGroup k H J (jetArc φ) *
      pointsMap k H (mapCoeffAlgHom (Algebra.ofId k J)) (P.loopPoint l)⁻¹) := by
    have h := (hM.map (Algebra.ofId k J)).mul_loops_mul (DiscChange.id J) (jetArc φ) 1
    rwa [map_one, mul_one, DiscChange.loops_id] at h
  refine ⟨_, hg, fun A ↦ ?_⟩
  rw [classWindow_loopTorsorClass]
  exact map_jetOrbit_loopPointOver hx _ (hasLevel_mulLoops (hg.map (prodSnd A J).hom) hN)
    (toLoopGroup_mul_movedArc φ (prodSnd A J ≫ prodFst _ _) (prodSnd _ _))

end SatakeTheory.HeckeSlices

end
