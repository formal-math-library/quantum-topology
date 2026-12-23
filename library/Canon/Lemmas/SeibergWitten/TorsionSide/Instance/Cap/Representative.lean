/-
Representatives of the monopoles of a datum adapted to the ends.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Regularisation.Representative

/-!
# Representatives adapted to the ends

Each monopole of a datum up to conjugation has a representative whose field has the direction of
the end field where the exhaustion is above one, and which tends to the reference uniformly along
the ends.  The monopole is read in the unitary gauge at the level of its own degree, and the field
is then moved to the end field by a conjugation which is one off a compact set.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.Data.exists_representative`: the representative.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Quaternion Manifold MeasureTheory Module

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold.Data

open Cylinder

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.Data b)

/-- **Every zero has a representative adapted to the ends**: its field has the direction of the
end field where the exhaustion is above one, and it tends to the reference along the ends. -/
theorem exists_representative (z : d.Zero) :
    ∃ p : EndSolution d.isFrame d.endField d.form d.reference, Quot.mk _ p = z ∧
      (∀ x, 1 < d.exhaustion x →
        direction d.isFrame p.1.1 x = direction d.isFrame d.endField x) ∧
      Tendsto (fun x => p.1.2 x - d.reference x) (comap d.exhaustion atTop) (𝓝 0) := by
  induction z using Quot.ind with
  | _ p =>
  obtain ⟨v₂, f₂, h₂, hv₂, hf₂, hlim⟩ := d.exists_tendsto_representative p.2.1 p.2.2
  obtain ⟨v, g, L, hv, hg, hg1, hL, hgL, hgc, hdir⟩ := d.exists_conjugation_to_endField hv₂
  have h₃ : IsConjugate d.isFrame (v₂, f₂)
      (v, fun x => ((f₂ x).1 * g x, (f₂ x).2 + conjugationForm d.isFrame v₂ g x)) :=
    ⟨g, hg, hg1, hgc, fun x => rfl⟩
  have hf := hf₂.conjugate_of_eq_one (contMDiff_direction d.isFrame v₂ hv₂.contMDiff hv₂.ne_zero)
    (fun x => dotProduct_direction_self d.isFrame v₂ (hv₂.ne_zero x)) hg hg1 hgc hL hgL
  refine ⟨⟨(v, _), hv, by rwa [← d.form_conjugate _ _ h₃]⟩,
    Quot.sound ((h₂.trans h₃).symm), hdir, ?_⟩
  refine (tendsto_sub_nhds_zero_iff.2 (d.tendsto_conjugate (u := v₂) hlim hL hgL)).congr' ?_
  filter_upwards [(eventually_gt_atTop (0 : ℝ)).comap d.exhaustion] with x hx
  rw [d.reference_eq hx]

end SeibergWitten.TorsionSide.TorusManifold.Data

end
