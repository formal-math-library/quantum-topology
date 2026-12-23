/-
A closed one-form of a cut manifold with the direction of the necks on the seams.
-/
import Canon.Lemmas.Manifold.AngularFormFrame
import Canon.Lemmas.SeibergWitten.Cylinder.EndDegree.Level
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.CutDatum.CircleMaps

/-!
# The one-form of a class on the seams

Matched data with the periods of one real class give circle maps on the cut manifold whose
angular forms, weighted by the class, make the direction of the field of the necks on the seams.

## Main results

* `SeibergWitten.TorsionSide.TorusCut.Neck.exists_seamForm`: the form.
-/

open scoped Manifold ContDiff Topology
open Set Function Module Manifold

noncomputable section

namespace SeibergWitten.TorsionSide.TorusCut.Neck

open Cylinder

variable {M : TorusManifold} {ι : Type} {P : ι → TorusManifold} {C : TorusCut M P}
  {n : ι → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H} {d : ∀ a, (P a).Data (b a)} {r : ℝ}
  (N : C.Neck d) [CompactSpace M.carrier]

/-- **The closed form with the direction of the necks on the seams.** -/
theorem exists_seamForm (h : C.IsMatched d r) {nM : ℕ} (bM : Basis (Fin nM) ℤ M.H)
    (x : Fin nM → ℝ)
    (hx : ∀ a l, (d a).periods l = bM.constr ℤ x (TorusManifold.mapH (C.incl a) (b a l))) :
    ∃ θ : M.carrier → Fin 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ θ ∧
      (∀ k z, frameCurl N.isFrame (fun i y => θ y i) k z = 0) ∧
      ∀ z ∈ C.seamRegion d 1, θ z = direction N.isFrame N.field z := by
  obtain ⟨F, hF, hFw, -, hFsum⟩ := h.exists_circleMaps bM x hx
  exact ⟨fun z i => ∑ j, x j * angularForm (𝓡 3) (F j) z (fun _ => N.frame i z),
    contMDiff_pi_space.2 fun i => ContMDiff.sum fun j _ =>
      (contDiff_const.mul contDiff_id).comp_contMDiff
        (contMDiff_angularForm_frame N.isFrame (hF j) i),
    fun k z => frameCurl_sum_angularForm N.isFrame hF (fun j => (hFw j).2.1) x k z,
    fun z hz => funext fun i => N.sum_angularForm_eq_direction hFsum hz i⟩

end SeibergWitten.TorsionSide.TorusCut.Neck

end
