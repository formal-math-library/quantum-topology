/-
The signs of zeros along linear matchings of the ends.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.PieceTurn.Diffeomorph
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.Matching
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.ZeroSignRepresentative
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Transport.Basis
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Transport.Zero
import Canon.Lemmas.SeibergWitten.TurnDefect.Identification

/-!
# Signs along matchings

A linear matching of the ends carries the turned field of a datum pulled back against an outward
field to that of the datum against the field carried along, and the turned configurations and
defects with it.  So the sign of a configuration of the datum pulled back is the sign of the
configuration carried along, and the sign of a zero is that of the corresponding zero.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.Data.pieceSign_pullback`: the signs agree.
* `SeibergWitten.TorsionSide.TorusManifold.Data.zeroSign_zeroEquiv`: so do those of the zeros.
* `SeibergWitten.TorsionSide.TorusManifold.Data.zeroSign_changeBasis`: the basis does not matter.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Quaternion Manifold MeasureTheory Module

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold.Data

open Cylinder

variable {E M : TorusManifold} {G : EndMatching E M}
  {L : Fin M.numEnds → (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} (hL : G.IsLinear L)
  {n : ℕ} {b : Basis (Fin n) ℤ M.H} (d : M.Data b) (Q : E.OutwardField)

/-- The depths agree. -/
theorem turnDepth_map (G : EndMatching E M) (Q : E.OutwardField) :
    PreData.turnDepth (Q.map G) = PreData.turnDepth Q :=
  show max (max Q.bound 1) 1 = max Q.bound 1 by rw [max_assoc, max_self]

/-- The inverse of the matching carries the ends of the datum to those of the datum pulled back. -/
theorem tendsto_symm_comap_exhaustion :
    Tendsto G.diffeo.symm (comap d.exhaustion atTop)
      (comap (d.pullback G hL).exhaustion atTop) :=
  tendsto_comap_iff.2 (tendsto_comap.congr fun y =>
    (congrArg d.exhaustion (G.diffeo.apply_symm_apply y)).symm)

/-- The turned fields correspond. -/
theorem direction_turnedField_pullback (x : E.carrier) :
    direction (d.pullback G hL).isFrame ((d.pullback G hL).turnedField Q) x =
      direction d.isFrame (d.turnedField (Q.map G)) (G.diffeo x) := by
  refine direction_eq_of_diffeomorph (d.mfderiv_pullFrame G.diffeo) (fun y => ?_) x
  rw [show (d.pullback G hL).turnedField Q y =
    (1 - Real.smoothTransition (d.exhaustion (G.diffeo y) - PreData.turnDepth Q)) • Q.toFun y +
      Real.smoothTransition (d.exhaustion (G.diffeo y) - PreData.turnDepth Q) •
        pushField G.diffeo.symm d.endField y from rfl,
    map_add, map_smul, map_smul, mfderiv_pushField_symm, ← pushField_apply G.diffeo Q.toFun y,
    ← turnDepth_map G Q]
  rfl

/-- The defects of the turned fields correspond. -/
theorem defectTerm_turnedField_pullback (x : E.carrier) :
    defectTerm (d.pullback G hL).isFrame
        (direction (d.pullback G hL).isFrame ((d.pullback G hL).turnedField Q)) x =
      defectTerm d.isFrame (direction d.isFrame (d.turnedField (Q.map G))) (G.diffeo x) := by
  have h := turnDefect_of_identification (he := d.isFrame) (he' := (d.pullback G hL).isFrame)
    (isFrameIdentification_of_diffeomorph (d.mfderiv_pullFrame G.diffeo)) (mem_univ x)
    ((contMDiff_direction d.isFrame _ (d.contMDiff_turnedField (Q.map G))
      (d.turnedField_ne_zero (Q.map G))).mdifferentiableAt (by simp))
    (q' := direction (d.pullback G hL).isFrame ((d.pullback G hL).turnedField Q))
    (Eventually.of_forall (d.direction_turnedField_pullback hL Q))
  simp only [defectTerm]
  rw [h]
  rfl

/-- **The signs of configurations correspond** along a linear matching of the ends. -/
theorem pieceSign_pullback {v : E.Field} {T : ℝ}
    (hv : IsEndField (d.pullback G hL).isFrame (d.pullback G hL).endField v)
    (hdir : ∀ x, T < (d.pullback G hL).exhaustion x →
      direction (d.pullback G hL).isFrame v x =
        direction (d.pullback G hL).isFrame (d.pullback G hL).endField x)
    {f : E.carrier → ℍ[ℝ] × (Fin 3 → ℝ)}
    (hf : Tendsto (fun x => f x - (d.pullback G hL).reference x)
      (comap (d.pullback G hL).exhaustion atTop) (𝓝 0)) :
    (d.pullback G hL).pieceSign Q v f =
      d.pieceSign (Q.map G) (pushField G.diffeo v) (f ∘ G.diffeo.symm) := by
  set u := pushField G.diffeo v with hu'
  have hF := d.mfderiv_pullFrame G.diffeo
  have hu : IsEndField d.isFrame d.endField u := d.isEndField_pushField hv
  have hd : ∀ x, direction (d.pullback G hL).isFrame v x = direction d.isFrame u (G.diffeo x) :=
    fun x => by
      conv_lhs => rw [← pushField_symm_pushField (F := G.diffeo) v]
      exact direction_pushField_symm hF _ x
  have hdu : ∀ y, T < d.exhaustion y →
      direction d.isFrame u y = direction d.isFrame d.endField y := fun y hy => by
    obtain ⟨x, rfl⟩ := G.diffeo.surjective y
    exact ((hd x).symm.trans (hdir x hy)).trans (direction_pushField_symm hF d.endField x)
  have hD := fun x (hx : max (PreData.turnDepth (Q.map G) + 1) 0 < d.exhaustion x - max T 0) =>
    d.defectTerm_turnedField_eq_zero (Q.map G) (x := x) (by
      linarith [le_max_left (PreData.turnDepth (Q.map G) + 1) 0, le_max_right T 0])
  have hcomap := d.comap_exhaustion_sub (max T 0)
  refine pieceParity_diffeomorph hF (d.isCylindricalEnd hdu) ⟨hu.contMDiff, hu.ne_zero⟩ hd
    (d.defectTerm_turnedField_pullback hL Q)
    (inner_defectTerm (contMDiff_direction d.isFrame _ (d.contMDiff_turnedField (Q.map G))
      (d.turnedField_ne_zero (Q.map G))) fun x =>
        dotProduct_direction_self d.isFrame _ (d.turnedField_ne_zero (Q.map G) x))
    hD (σ := 2 * Real.sqrt d.strength)
    (mul_ne_zero two_ne_zero (Real.sqrt_ne_zero'.2 d.strength_pos)) (fun x => ?_)
    (fun x => (congrArg f (G.diffeo.symm_apply_apply x)).symm) ?_ ?_
  · show (d.pullback G hL).turnedConfiguration Q x =
      d.turnedConfiguration (Q.map G) (G.diffeo x)
    simp only [PreData.turnedConfiguration, turnDepth_map]
    rfl
  · rw [hcomap]
    exact d.tendsto_turnedConfiguration (Q.map G)
  · rw [hcomap]
    have h0 := hf.comp (d.tendsto_symm_comap_exhaustion hL)
    refine tendsto_sub_nhds_zero_iff.1 (h0.congr' ?_)
    filter_upwards [(eventually_gt_atTop (0 : ℝ)).comap d.exhaustion] with y hy
    show f (G.diffeo.symm y) - d.reference (G.diffeo (G.diffeo.symm y)) = _
    rw [G.diffeo.apply_symm_apply, d.reference_eq hy]
    rfl

/-- **Corresponding zeros have one sign** against outward fields which correspond. -/
theorem zeroSign_zeroEquiv (z : (d.pullback G hL).Zero) :
    d.zeroSign (Q.map G) (d.zeroEquiv hL z) = (d.pullback G hL).zeroSign Q z := by
  obtain ⟨p, rfl, hdir, hlim, hsgn⟩ := (d.pullback G hL).exists_zeroSign_eq Q z
  rw [hsgn, d.pieceSign_pullback hL Q p.2.1 hdir hlim]
  refine d.zeroSign_mk (Q.map G) (d.solutionEquiv hL p) (fun y hy => ?_) ?_
  · obtain ⟨x, rfl⟩ := G.diffeo.surjective y
    have hF := d.mfderiv_pullFrame G.diffeo
    show direction d.isFrame (pushField G.diffeo p.1.1) (G.diffeo x) = _
    rw [← direction_pushField_symm (he' := (d.pullback G hL).isFrame) hF, pushField_symm_pushField]
    exact (hdir x hy).trans (direction_pushField_symm hF d.endField x)
  · refine (hlim.comp (d.tendsto_symm_comap_exhaustion hL)).congr fun y => ?_
    exact congrArg (fun w => p.1.2 (G.diffeo.symm y) - d.reference w) (G.diffeo.apply_symm_apply y)

/-- **The basis of homology does not matter** to the signs of zeros. -/
theorem zeroSign_changeBasis {n' : ℕ} (b' : Basis (Fin n') ℤ M.H) (Q' : M.OutwardField)
    (z : d.Zero) : (d.changeBasis b').zeroSign Q' z = d.zeroSign Q' z := by
  obtain ⟨p, rfl, hdir, hlim, hsgn⟩ := d.exists_zeroSign_eq Q' z
  rw [hsgn]
  exact (d.changeBasis b').zeroSign_mk Q' p hdir hlim

end SeibergWitten.TorsionSide.TorusManifold.Data

end
