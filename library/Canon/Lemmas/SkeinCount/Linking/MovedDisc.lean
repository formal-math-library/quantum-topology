/-
The linking numbers of a disc whose boundary moves through the curve γ.
-/
import Canon.Lemmas.SkeinCount.Compatible
import Canon.Lemmas.SkeinCount.Linking.CrossedFilm
import Canon.Lemmas.SkeinCount.Linking.Disc
import Canon.Lemmas.SkeinCount.Linking.Unique
import Canon.Lemmas.SkeinCount.Shift.Film

/-!
# The linking number of a disc that moves through `γ`

The disc with boundary the unit circle about `(p, 0, 0)` is transverse to the flat brane whose chain
crosses `ℝ³` in the third axis, if `0 ≤ p` and `p ≠ 1`.  For `p < 1` it has a point on the crossing
part of the chain, and its boundary has one on the film.  For `1 < p` it has neither.  The linking
number is `-1` in both cases.

## Main results

* `SkeinsOnBranes.Disc.isTransverse_moved`: transversality.
* `SkeinsOnBranes.Disc.linkingNumber_moved`: the linking number.
-/

open Module Set
open Canon.Models.CayleyDisc
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes.Disc

variable {p : ℝ}

/-- The disc is transverse to the brane. -/
theorem isTransverse_moved (s : ℝ) (hp : 0 ≤ p) (h1 : p ≠ 1) :
    Flat.crossed.IsTransverse s (moved p) := by
  have hd (z : Surface) (k : Fin 2) : (moved p).partialDeriv z k = curve.partialDeriv z k :=
    DFunLike.congr_fun (mfderiv_movedMap p z) _
  refine ⟨fun z hz => ⟨_, (movedMap_boundary p hz).symm⟩, fun z hz => ?_, fun z hz => ⟨?_, ?_⟩⟩
  · obtain ⟨⟨hpos, -⟩, hind⟩ := isTransverse.2.1 z ⟨hz, notMem_empty _⟩
    obtain ⟨x, hx⟩ := isTransverse.1 hz
    refine ⟨hpos.trans_eq (congrArg₂ (fun a b : Fin 3 → ℂ => Flat.form ![a, b]) (hd z 1).symm
      (hd z 0).symm), fun m hm => ⟨?_, fun w hw => h1 ?_⟩⟩
    · exact (congrArg₂ (fun a b : Fin 3 → ℂ => LinearIndependent ℝ ![a, b]) (hd z 1).symm
        ((Flat.mfderiv_real x Flat.field).trans (Flat.mfderiv_real m Flat.field).symm)).mp
          (hind x hx)
    · obtain ⟨v, -, hv⟩ := Flat.mem_crossing.1 hw
      exact eq_one_of_crossing hp (sq_add_sq hz) (hv.trans (hm.trans (movedMap_boundary p hz)))
  · rintro ⟨x, hx⟩
    exact discMap_notMem hz ⟨x - move p, by
      rw [map_sub]
      exact sub_eq_of_eq_add hx⟩
  · rintro (w | v) hw
    · obtain ⟨rfl, rfl⟩ := eq_halfPoint hz hw
      exact fun y => (crossing_bijective.2 y).imp fun w hw => (sumDeriv_half s p w).trans hw
    · obtain ⟨h2, rfl⟩ := eq_fourPoint hz hw
      have h3 := sign_four s h2 ⟨hp, ?_⟩
      · exact (Manifold.intersectionSign_ne_zero_iff.1 (h3.trans_ne one_ne_zero)).2.2
      · have := norm_lt_one hz
        rw [h2] at this
        simp at this
        exact (abs_lt.1 this).2

/-- The boundary of the disc has the intersection number of the circle with the half-plane. -/
theorem isBoundaryNumber_moved (s : ℝ) (hp : 0 ≤ p) (h1 : p ≠ 1) :
    Flat.film.IsBoundaryNumber s (moved p) (Flat.film.curveNumber s (Flat.circle p)) := by
  refine ⟨1, fun _ => circleCurve, fun _ q => Flat.circle p q.2, fun _ => ⟨contMDiff_circleCurve,
    fun θ => ⟨circleCurve_add_one θ, circleCurve_mem_boundary θ, boundarySpeed_circleCurve θ⟩⟩,
    fun _ hz => existsUnique_circleCurve hz, fun _ => ⟨((Flat.contDiff_circle p).comp
      contDiff_snd).contMDiff, Flat.transverse_circle hp, fun θ => ⟨?_, fun t => ⟨?_, ?_⟩⟩⟩, ?_⟩
  · refine Eq.trans ?_ (movedMap_boundary p (circleCurve_mem_boundary θ)).symm
    rw [val_circleCurve, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    rfl
  · simp [Flat.circle, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · rintro - w hw
    obtain ⟨v, -, hv⟩ := Flat.mem_crossing.1 hw
    exact h1 (eq_one_of_crossing hp (Real.cos_sq_add_sin_sq _) hv)
  · simp

/-- **The linking number stays** as the boundary of the disc moves through `γ`. -/
theorem linkingNumber_moved (s : ℝ) (hp : 0 ≤ p) (h1 : p ≠ 1) :
    Flat.film.linkingNumber s (moved p) =
      Finsupp.single ((0 : EuclideanSpace ℝ (Fin 3)) : ConnectedComponents _) (-1) := by
  classical
  rw [BraneFamily.Film.linkingNumber_eq (isBoundaryNumber_moved s hp h1),
    Flat.curveNumber_circle hp, (leavesChain_moved s hp h1).shiftNumber_eq]
  let κ : ConnectedComponents (EuclideanSpace ℝ (Fin 3)) := (0 : EuclideanSpace ℝ (Fin 3))
  refine (congrArg (· + _) (finsum_moved s κ Flat.crossed.chainWeight hp h1)).trans ?_
  change Finsupp.single κ (-1) + (if p ≤ 1 then Finsupp.single κ 2 else 0) +
    (if p ≤ 1 then Finsupp.single κ (-2) else 0) = Finsupp.single κ (-1)
  split_ifs
  · rw [add_assoc, ← Finsupp.single_add, add_neg_cancel, Finsupp.single_zero, add_zero]
  · rw [add_zero, add_zero]

end SkeinsOnBranes.Disc
