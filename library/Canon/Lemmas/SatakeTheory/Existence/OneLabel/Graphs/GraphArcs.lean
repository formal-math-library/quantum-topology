import Canon.Lemmas.LanglandsSatake.Graph.RightAction
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.DiscJetAlgebra
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Graphs.GraphMoves
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.CompletePoints
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Smooth.AdicCompletion

/-!
# Jets and arcs on the graphs of loops

The jets of a smooth group over an algebra are the jets of its arcs.  So a jet that acts on the
right of the graph of a loop gives the graph of the loop times an arc.

## Main results

* `SatakeTheory.OneLabel.exists_arc_of_truncated`: jets lift to arcs.
* `SatakeTheory.OneLabel.exists_graphMul_jetGraph`: jets on the graphs of loops.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement LanglandsSatake HopfAlgebra Opposite
open scoped PowerSeries

namespace SatakeTheory.OneLabel

/-- **Jets of a smooth group lift to arcs**, over every algebra. -/
theorem exists_arc_of_truncated {k H R : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FormallySmooth k H] [CommRing R] [Algebra k R] {m : ℕ}
    (x : Points k H (TruncatedDisc R m)) : ∃ c : Points k H R⟦X⟧,
      pointsMap k H (TruncatedDisc.ofSeries.restrictScalars k : _ →ₐ[k] TruncatedDisc R m) c =
        x := by
  obtain rfl | hm := m.eq_zero_or_pos
  · exact ⟨1, Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ =>
      TruncatedDisc.ext_coeff fun _ h => (Nat.not_lt_zero _ h).elim))⟩
  let π : R⟦X⟧ →ₐ[k] TruncatedDisc R m := TruncatedDisc.ofSeries.restrictScalars k
  have hπ : Function.Surjective π := TruncatedDisc.ofSeries_surjective
  have : IsAdicComplete (RingHom.ker π) R⟦X⟧ := by
    refine isAdicComplete_of_le (I := Ideal.span {PowerSeries.X}) (c := m) (fun f hf => ?_) ?_
    · rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff,
        ← PowerSeries.coeff_zero_eq_constantCoeff, ← TruncatedDisc.coeff_ofSeries hm]
      exact (congrArg (TruncatedDisc.coeff 0) hf).trans (map_zero _)
    · rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
      exact (map_pow π _ _).trans ((congrArg (· ^ m) TruncatedDisc.ofSeries_X).trans
        (TruncatedDisc.coord_pow_eq_zero le_rfl))
  let e := Ideal.quotientKerAlgEquivOfSurjective hπ
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (e.symm.toAlgHom.comp x.val.ofConv)
  refine ⟨Points.ofAlgHom k H g, Units.ext (WithConv.ofConv_injective (AlgHom.ext fun h => ?_))⟩
  exact (congrArg e (AlgHom.congr_fun hg h)).trans (e.apply_symm_apply _)

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  {a b N : ℕ} {R : CommAlgCat.{u} k} (c : ArcGroup k H R)

/-- The jets of arcs multiply. -/
theorem DiscChange.jet_id_mul (m : ℕ) (d : ArcGroup k H R) : (DiscChange.id R).jet m (c * d) =
    (DiscChange.id R).jet m c * (DiscChange.id R).jet m d :=
  ((DiscChange.id R).jet_comp (DiscChange.id R) d c).trans (congrArg (_ * ·) (DiscJet.map_id _))

section Jet

variable {c} {φ : JetAlgebra k H (2 * a) →ₐ[k] R}
  (h : (TruncatedDisc.map φ).comp (universalJet k H (2 * a)) =
    (TruncatedDisc.ofSeries.restrictScalars k).comp c.val.ofConv)

include h

/-- The matrix of the jet of an arc. -/
theorem discJetMatrix_jet (j : Fin ρ.count) :
    ρ.discJetMatrix a j ((DiscChange.id R).jet (2 * a) c) = (ρ.jetMatrix j a).map φ := by
  ext p q
  have h1 : ((DiscChange.id R).jet (2 * a) c).factor = 1 :=
    (congrArg (Units.map _) DiscChange.factor_id).trans (map_one _)
  rw [MatrixRealisation.discJetMatrix_apply, h1, one_zpow, Units.val_one, one_mul, Matrix.map_apply,
    MatrixRealisation.jetMatrix, Matrix.of_apply, apply_ite φ, map_zero]
  refine if_congr Iff.rfl ?_ rfl
  have hq : q.down.2.1 - p.down.2.1 < 2 * a := by omega
  rw [← coeff_universalJet hq, ← TruncatedDisc.coeff_map φ hq]
  exact congrArg (TruncatedDisc.coeff _) (AlgHom.congr_fun h _).symm

/-- The graph of the jet of an arc. -/
theorem map_jetGraph : (algSpec (.of k)).map (CommAlgCat.ofHom φ).op ≫ jetGraph ρ a =
    discJetGraph ρ a ((DiscChange.id R).jet (2 * a) c) := by
  refine graphAmbient_hom_ext_of_isLocalPoint (fun j => isLocalPoint_of_isPointOf ?_)
    (isLocalPoint_discJetGraph _)
  rw [discJetMatrix_jet h j]
  refine (congrArg (IsPointOf · _) ?_).mp (isPointOf_jetGraph φ j)
  exact congrArg Over.Hom.left (((algSpec (.of k)).map (CommAlgCat.ofHom φ).op ≫=
    (Category.assoc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (Category.assoc _ _ _).symm)))

end Jet

variable {g : LoopGroup k H R} (hg : HasLevel ρ N g) (hab : a + N ≤ b)

/-- The jet of an arc on the right of the graph of a loop. -/
theorem graphMul_discJetGraph (hgc : HasLevel ρ N (g * ArcGroup.toLoopGroup k H R c)) :
    graphMul (graphPointOver hg hab) (discJetGraph ρ a ((DiscChange.id R).jet (2 * a) c)) =
      graphPointOver hgc hab := by
  have h := moveGraph_graphPointOver (DiscChange.id R) 1 c⁻¹ hg hab
  have e : ((DiscChange.id R).jet (2 * a) c⁻¹)⁻¹ = (DiscChange.id R).jet (2 * a) c := by
    rw [inv_eq_iff_mul_eq_one, ← DiscChange.jet_id_mul, inv_mul_cancel, DiscChange.jet_id]
  rw [moveGraph, e, DiscChange.jet_id, one_graphMul] at h
  refine Eq.trans ?_ (h.trans ?_)
  · exact congrArg (graphMul · _) (((congrArg (· ≫ graphPointOver hg hab)
      ((algSpec (.of k)).map_id (op R))).trans (Category.id_comp _)).symm)
  · congr 1
    rw [map_one, one_mul, inv_inv]
    rfl

/-- **A jet on the right of the graph of a loop** gives that of the loop times an arc. -/
theorem exists_graphMul_jetGraph [Algebra.FormallySmooth k H]
    (z : (algSpec (.of k)).obj (op R) ⟶ affineJetScheme k H (2 * a)) :
    ∃ (c : ArcGroup k H R) (hgc : HasLevel ρ N (g * ArcGroup.toLoopGroup k H R c)),
      graphMul (graphPointOver hg hab) (z ≫ jetGraph ρ a) = graphPointOver hgc hab := by
  have : (algSpec (.of k)).Full := algSpec.instFull
  obtain ⟨φ, rfl⟩ := (algSpec (.of k)).map_surjective (X := op R)
    (Y := op (CommAlgCat.of k (JetAlgebra k H (2 * a)))) z
  obtain ⟨c, hc⟩ := exists_arc_of_truncated (Points.ofAlgHom k H
    ((TruncatedDisc.map φ.unop.hom).comp (universalJet k H (2 * a))))
  have hgc := hg.mul_loops_mul (DiscChange.id R) 1 c
  rw [map_one, one_mul] at hgc
  refine ⟨c, hgc, Eq.trans ?_ (graphMul_discJetGraph c hg hab hgc)⟩
  exact congrArg (graphMul _) (map_jetGraph (congrArg (fun x => x.val.ofConv) hc).symm)

end SatakeTheory.OneLabel

end
