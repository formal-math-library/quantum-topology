/-
The stretched form of a cut manifold in the stretched frames, and fields on its collars.
-/
import Canon.Lemmas.SeibergWitten.ClosedFormsFrames
import Canon.Lemmas.SeibergWitten.Cylinder.GluedConfiguration.Monopoles
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.CutDatum.Form
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.EndOperatorData
import Canon.Lemmas.SeibergWitten.TorsionSide.StretchedPerturbation

/-!
# The stretched form on long necks

Let `κ` be a co-closed one-form of a cut manifold with necks, `r` times the direction of the field
of the necks on the collars.  In every stretched frame the stretched form of `κ` has the components
`κ`, so these are smooth, closed and bounded by one constant for all necks.  A field with that
direction on the collars can be stretched there.

## Main results

* `SeibergWitten.TorsionSide.TorusCut.Neck.stretchedForm_apply_eq`: the components.
* `SeibergWitten.TorsionSide.TorusCut.Neck.isWeaklyClosed_stretchedForm`: closedness.
* `SeibergWitten.TorsionSide.TorusCut.Neck.isCollar_of_direction_eq`: the collar of a field.
-/

open scoped Manifold ContDiff Topology
open Set Filter Module Manifold MeasureTheory

noncomputable section

namespace SeibergWitten.TorsionSide.TorusCut.Neck

open Cylinder

variable {M : TorusManifold} {ι : Type} {P : ι → TorusManifold} {C : TorusCut M P}
  {n : ι → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H} {d : ∀ a, (P a).Data (b a)} {r : ℝ}
  (N : C.Neck d)

/-- **The collar of a field** with the direction of the field of the necks there. -/
theorem isCollar_of_direction_eq (h : C.IsMatched d r) {u : M.Field}
    (hu : ∀ x ∈ C.seamRegion d 1, direction N.isFrame u x = direction N.isFrame N.field x) :
    IsCollar N.isFrame u (C.seamRegion d 1) (C.seamHeight d) :=
  { N.isCollar h with
    toIsRotatedFlatRegion := N.isRotatedFlatRegion.congr_direction
      N.isRotatedFlatRegion.isOpen Subset.rfl hu }

variable {κ : M.carrier → Fin 3 → ℝ} (h : C.IsMatched d r)
  (hκU : ∀ z ∈ C.seamRegion d 1, κ z = r • direction N.isFrame N.field z)
include hκU

omit h in
/-- The one-form is horizontal on the collars. -/
theorem apply_two_eq_zero_of_eq_smul_direction {z : M.carrier} (hz : z ∈ C.seamRegion d 1) :
    κ z 2 = 0 := by
  simp [hκU z hz, N.isRotatedFlatRegion.direction_two z hz]

include h

/-- **The components in a stretched frame** are the one-form. -/
theorem stretchedForm_apply_eq {ρ : ℝ → ℝ} (hρ : IsNeckProfile ρ) (z : M.carrier) (i : Fin 3) :
    stretchedForm N.isFrame (C.seamRegion d 1) (C.seamHeight d) (frameTwoForm N.isFrame κ) κ ρ z
        ![stretchFrame (C.seamRegion d 1) (C.seamHeight d) ρ N.frame (i + 1) z,
          stretchFrame (C.seamRegion d 1) (C.seamHeight d) ρ N.frame (i + 2) z] = κ z i :=
  ((N.isCollar h).stretchedForm_apply_stretchFrame hρ
    (fun _ hy => N.apply_two_eq_zero_of_eq_smul_direction hκU hy)
    (fun y _ l => frameTwoForm_apply_succ N.isFrame κ y l) z i).trans
    (frameTwoForm_apply_succ N.isFrame κ z i)

variable (hκ : κ ∈ coclosedForms N.isFrame)
include hκ

/-- **Closedness** of the stretched form, tested on functions in the stretched frame. -/
theorem isWeaklyClosed_stretchedForm [CompactSpace M.carrier] {ρ : ℝ → ℝ}
    (hρ : IsNeckProfile ρ) :
    IsWeaklyClosed (stretchFrame (C.seamRegion d 1) (C.seamHeight d) ρ N.frame)
      (stretchedForm N.isFrame (C.seamRegion d 1) (C.seamHeight d) (frameTwoForm N.isFrame κ) κ
        ρ) := by
  have hU := N.isCollar h
  have hm := hU.stretchedForm_mem_closedTwoForms (k := 0)
    (SeibergWitten.frameTwoForm_mem_closedTwoForms (he := N.isFrame) hκ 0)
    (fun i => (contMDiff_pi_space.1 hκ.1 i).contMDiffOn)
    (fun _ hy => N.apply_two_eq_zero_of_eq_smul_direction hκU hy) (fun z _ => hκ.2 z) hρ
  rw [closedTwoForms_eq_of_frames N.isFrame (hU.isLocalFrameOn_stretchFrame hρ) 0] at hm
  exact fun w hw => (hm.2 w hw (HasCompactSupport.of_compactSpace _)).2

/-- The stretched form has smooth values on the stretched frame. -/
theorem contMDiff_stretchedForm_apply {ρ : ℝ → ℝ} (hρ : IsNeckProfile ρ) (i j : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun z =>
      stretchedForm N.isFrame (C.seamRegion d 1) (C.seamHeight d) (frameTwoForm N.isFrame κ) κ ρ z
        ![stretchFrame (C.seamRegion d 1) (C.seamHeight d) ρ N.frame i z,
          stretchFrame (C.seamRegion d 1) (C.seamHeight d) ρ N.frame j z] := by
  have hU := N.isCollar h
  have hc := hU.indicator_mul_mem_coclosedForms
    (fun i => (contMDiff_pi_space.1 hκ.1 i).contMDiffOn)
    (fun _ hy => N.apply_two_eq_zero_of_eq_smul_direction hκU hy) (fun z _ => hκ.2 z)
    (hρ.contDiff.sub contDiff_const) fun _ ht => hρ.sub_one_eq_zero ht
  refine IsSmoothForm.contMDiff_apply_vectorFields ?_
    (contMDiff_totalSpace_of_isLocalFrameOn (hU.isLocalFrameOn_stretchFrame hρ) i)
    (contMDiff_totalSpace_of_isLocalFrameOn (hU.isLocalFrameOn_stretchFrame hρ) j)
  rw [stretchedForm, ← frameTwoForm_add]
  exact isSmoothForm_frameTwoForm N.isFrame fun i =>
    (contMDiff_pi_space.1 hκ.1 i).add (contMDiff_pi_space.1 hc.1 i)

end SeibergWitten.TorsionSide.TorusCut.Neck

end
