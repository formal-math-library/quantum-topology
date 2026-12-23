/-
The core of the solid torus of a filling is a centre.
-/
import Canon.Lemmas.SeibergWitten.SolidTorus.End.Classification
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.DatumCoord
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.SolidTorusClasses
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.SolidTorusMatch
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Centre

/-!
# The core of a solid torus is a centre

The coordinates of the end of a datum on the solid torus of a filling carry its class, so they
have a model datum of the cover, in which the field of the monopole of degree zero has degree one
half against the core up to sign.  As the parity of degrees does not depend on the datum, twice
the degree of every field of every datum is odd against the core.

## Main results

* `SeibergWitten.TorsionSide.TorusFilling.orientation_capModelFrame`: the model frame is positive.
* `SeibergWitten.TorsionSide.TorusFilling.isCentre_solidPieceCore`: the core is a centre.
-/

open scoped Manifold ContDiff Topology
open Set Function Module Manifold AlgebraicTopology SingularHomology
  SeibergWitten.SolidTorus SeibergWitten.Cylinder

noncomputable section

namespace SeibergWitten.TorsionSide.TorusFilling

attribute [local instance] finrank_real_complex_fact'

variable {E N : TorusManifold} (f : TorusFilling E N) {A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}

/-- The frame of the model is positive. -/
theorem orientation_capModelFrame (hA : IsCapCoordinates A) (hpos : f.IsPositiveCoordinates A)
    (x : f.solidPiece.carrier) :
    (((f.isLocalFrameOn_capModelFrame hA).toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation =
        f.solidPiece.orientation.toFun x := by
  refine Eq.trans ((Basis.orientation_eq_iff_det_pos _ _).2 ?_) (f.orientation_capFrame hA hpos x)
  rw [Basis.det_reindex]
  set B := (f.isLocalFrameOn_capModelFrame hA).toBasisAt (mem_univ x)
  refine lt_of_lt_of_eq (pow_pos hA.capScale_pos 3) (Eq.trans ?_ (congrArg B.det
    (show (fun k => capScale A • B k) = _ from funext fun k => ?_)))
  · rw [AlternatingMap.map_smul_univ B.det (fun _ => capScale A) B, B.det_self]
    simp
  · simp [B, IsLocalFrameOn.toBasisAt_coe, scaledFrame]

/-- **The core is a centre.** -/
theorem isCentre_solidPieceCore : f.solidPiece.IsCentre f.solidPieceCore := by
  intro n b d u hu j
  let i : Fin f.solidPiece.numEnds := ⟨0, Nat.one_pos⟩
  have hC := d.isClassCoord_endCoord d.isFrame d.orientation_eq i
  have hA := (f.isCapCoordinates_of_isClassCoord hC).1
  have hpos := f.isPositiveCoordinates_of_isClassCoord d.orientation_eq hC
  obtain ⟨b₀, hb₀⟩ := f.exists_basis_solidPieceCore
  have hΦ := f.isSolidTorusCover_capCover hA
  have hr : 0 < (1 : ℝ) / capScale (d.endCoord i) ^ 2 := div_pos one_pos (pow_pos hA.capScale_pos 2)
  obtain ⟨L, hL⟩ := exists_cigar_le
  obtain ⟨_, _, p, hp, -⟩ := hΦ.exists_endZero_equiv contDiff_cigar cigar_pos
    hA.irrational_capTwist hr cigar_eq_inv
    (fun σ hσ => by linarith [gaussCurvature_cigar_nonneg σ hσ]) hL tendsto_integral_cigar
    (he := f.isLocalFrameOn_capModelFrame hA)
  let d₀ := f.capData hA hpos one_pos b₀ hb₀
  set w := (p 0).1.1
  have hw : IsEndField d₀.isFrame d₀.endField w :=
    (isEndField_scaledFrame_iff (he := f.isLocalFrameOn_capModelFrame hA) hA.capScale_pos).2
      (p 0).2.1
  have hdir : ∀ y, direction (f.isLocalFrameOn_capFrame hA) w (f.capCover (d.endCoord i) y) =
      endDegreeDirection contDiff_cigar cigar_pos (capTwist (d.endCoord i)) 0 y := fun y =>
    (congrFun (direction_scaledFrame (he := f.isLocalFrameOn_capModelFrame hA) hA.capScale_pos)
      _).trans ((hp 0).2.2.2 y)
  obtain ⟨δ, -, hδ⟩ := f.exists_capDegree hA
  have hdeg : d₀.degree w 0 = ((δ : ℤ) : ℝ) / 2 := by
    refine (hδ b₀ hb₀ contDiff_cigar cigar_pos cigar_eq_inv (f.isLocalFrameOn_capModelFrame hA)
      (f.orientation_capModelFrame hA hpos) (f.isLocalFrameOn_capFrame hA)
      (d₀.contMDiff_circleMap 0) (d₀.isWindingHom_circleMap 0) 0 hw.contMDiff hw.ne_zero
      hdir).trans ?_
    simp
  obtain ⟨k, hk⟩ := d.exists_int_degree_sub_degree d₀ hu hw (d.contMDiff_circleMap j)
    (d.isWindingHom_circleMap j).2.1
  have : ConnectedSpace f.solidPiece.carrier :=
    { f.preconnectedSpace_solidPiece with toNonempty := ⟨f.capCover (d.endCoord i) 0⟩ }
  rw [TorusManifold.Data.degree_circleMap_eq_sum d d₀ j hw, Fin.sum_univ_one, hdeg, hb₀] at hk
  change d.degree u j - _ = _ at hk
  rcases Int.units_eq_one_or δ with rfl | rfl
  · refine ⟨k, ?_⟩
    push_cast at hk
    linarith
  · refine ⟨k - b.coord j f.solidPieceCore, ?_⟩
    push_cast at hk ⊢
    linarith

end SeibergWitten.TorsionSide.TorusFilling

end
