/-
Arcs with values in an Iwahori subgroup.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.SplitStructure.BigCellOpen
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.Radical
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Generation
import Canon.Lemmas.MainEquivalence.Irregular.OrbitPoint
import Canon.Lemmas.SatakeTheory.PointFibre.ConstantDisc

/-!
# Arcs with values in an Iwahori subgroup

An arc lies in an Iwahori subgroup if its value at `t = 0` does.  The constant points of the torus
lie in every Iwahori subgroup, those of the unipotent radical for a base in the one of that base.

## Main results

* `HopfAlgebra.CellDatum.isIwahoriArc_of_centre`: the value at `t = 0`.
* `HopfAlgebra.CellDatum.constant_torus_mem_iwahori`,
  `HopfAlgebra.CellDatum.constant_radical_mem_iwahori`: constant points.
-/

noncomputable section

universe u

open AlgebraicGeometry (ArcGroup)
open SatakeTheory (PointFibre.centre)

namespace HopfAlgebra

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {R S : Type u}
  [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

/-- The value of an arc at `t = 0` is natural. -/
theorem pointsMap_centre (u : ArcGroup k H R) (f : R →ₐ[k] S) :
    pointsMap k H (PointFibre.centre S) (pointsMap k H (PowerSeries.mapAlgHom f) u) =
      pointsMap k H f (pointsMap k H (PointFibre.centre R) u) :=
  congrArg (pointsMap k H · u) (AlgHom.ext fun s => by
    simp [PointFibre.centre, PowerSeries.mapAlgHom_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff] :
    (PointFibre.centre S).comp (PowerSeries.mapAlgHom f) = f.comp (PointFibre.centre R))

namespace CellDatum

variable {ι X Y : Type u} [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) (b : D.P.Base)

/-- An arc lies in an Iwahori subgroup if its values at `t = 0` do. -/
theorem isIwahoriArc_of_centre {c : ArcGroup k H S}
    (h : ∀ ψ : S →ₐ[k] k, pointsMap k H (Algebra.ofId k (LaurentSeries k))
      (pointsMap k H ψ (pointsMap k H (PointFibre.centre S) c)) ∈ D.iwahori b) :
    D.IsIwahoriArc b c := by
  intro ψ
  let g := pointsMap k H ψ (pointsMap k H (PointFibre.centre S) c)
  let c' : ArcGroup k H k := pointsMap k H (PowerSeries.mapAlgHom ψ) c
  have h1 : pointsMap k H (LaurentSeries.mapCoeffAlgHom ψ) (ArcGroup.toLoopGroup k H S c) =
      ArcGroup.toLoopGroup k H k c' :=
    congr($((AlgebraicGeometry.arcGroupToLoopGroup k H).naturality (CommAlgCat.ofHom ψ)) c).symm
  have h2 : ArcGroup.toLoopGroup k H k (pointsMap k H (Algebra.ofId k (PowerSeries k)) g) =
      pointsMap k H (Algebra.ofId k (LaurentSeries k)) g :=
    congrArg (pointsMap k H · g) (Subsingleton.elim
      ((LaurentSeries.ofPowerSeriesAlgHom k k).comp (Algebra.ofId k _)) (Algebra.ofId k _))
  have h3 : ArcGroup.reduction k H (pointsMap k H (Algebra.ofId k (PowerSeries k)) g) = g :=
    congrArg (pointsMap k H · g) (Subsingleton.elim
      ((PointFibre.centre k).comp (Algebra.ofId k _)) (AlgHom.id k k))
  have h4 : ArcGroup.reduction k H c' = g := pointsMap_centre c ψ
  have h5 := mul_mem (h ψ) (D.toLoopGroup_mem_iwahori (b := b)
    (g := (pointsMap k H (Algebra.ofId k (PowerSeries k)) g)⁻¹ * c')
      (by rw [map_mul, map_inv, h3, h4, inv_mul_cancel]))
  rw [← h2, ← map_mul, mul_inv_cancel_left] at h5
  exact h1 ▸ h5

/-- Constant points of the torus lie in the Iwahori subgroups. -/
theorem constant_torus_mem_iwahori (s : AddMonoidAlgebra k X →ₐ[k] k) :
    pointsMap k H (Algebra.ofId k (LaurentSeries k))
      (Points.ofAlgHom k H (s.comp (D.torus : H →ₐ[k] AddMonoidAlgebra k X))) ∈ D.iwahori b := by
  let f : AddMonoidAlgebra k X →ₐ[k] LaurentSeries k := (Algebra.ofId k (LaurentSeries k)).comp s
  refine D.torusArcs_le_iwahori b ⟨(f : AddMonoidAlgebra k X →* LaurentSeries k).comp
    (AddMonoidAlgebra.of k X), fun x => LaurentSeries.algebraMap_mem_degreeGE _, ?_⟩
  rw [CellDatum.tor, torusPoint, Points.pointsMap_ofAlgHom, ← AddMonoidAlgebra.lift_unique',
    AlgHom.comp_assoc]

variable {b} [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [Module.Free ℤ X]
  [Module.Finite ℤ X] [Finite ι] {φ : H →ₐc[k] AddMonoidAlgebra k X} (F : RootDecomposition φ D.P)
  (hroot : D.root = F.rootCurve) (htor : D.torus = φ) (hpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
  {b' : D.P.Base} (hb' : ∀ i, b'.IsPos i ↔ ¬ b.IsPos i)

include hroot htor hpos hb' in
/-- Constant points of the opposite unipotent radical lie in the opposite Iwahori subgroup. -/
theorem constant_radical_mem_iwahori {g : Points k H k}
    (hg : ∀ a ∈ F.radicalIdeal b', g.toAlgHom a = 0) :
    pointsMap k H (Algebra.ofId k (LaurentSeries k)) g ∈ D.iwahori b' := by
  classical
  have : ConnectedSpace (PrimeSpectrum H) := by
    have : UniqueSums X :=
      (Module.Free.chooseBasis ℤ X).repr.toAddEquiv.uniqueSums_iff.mpr inferInstance
    have : IsDomain (AddMonoidAlgebra k X) := NoZeroDivisors.to_isDomain _
    have := D.cell.1.isDomain
    infer_instance
  let D' : CellDatum k H ι X Y :=
    { D with
      lneg := D.lpos
      lpos := D.lneg
      lneg_nodup := D.lpos_nodup
      lpos_nodup := D.lneg_nodup
      mem_lneg_iff := fun i => by rw [D.mem_lneg_iff, not_not]
      cell := by
        have h := F.isDenseBasicOpenImmersion_bigCellMap b' D.lpos D.lneg D.lpos_nodup D.lneg_nodup
          (fun i => by rw [hb', not_not, hpos]) fun i => by rw [hb', D.mem_lneg_iff, hpos]
        rwa [← hroot, ← htor] at h }
  obtain ⟨a, rfl⟩ := D'.exists_pos_eq F htor b' (fun i => by rw [hb', D.mem_lneg_iff, hpos]) hg
  rw [map_list_prod, List.map_map]
  refine Subgroup.list_prod_mem _ fun p hp => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
  refine D.loopRoot_le_iwahori b' (i := i) (n := 0) (Or.inr ⟨rfl, ?_⟩) ?_
  · rw [hb', ← hpos, ← D.mem_lneg_iff]
    exact hi
  · change pointsMap k H (Algebra.ofId k (LaurentSeries k)) (D.x i (a i)) ∈ _
    rw [D.map_x]
    exact D.x_mem_loopRoot (LaurentSeries.algebraMap_mem_degreeGE _)

end CellDatum

end HopfAlgebra
