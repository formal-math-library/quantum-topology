/-
The monopoles of a datum of a closed piece against the counts of the structures.
-/
import Canon.Lemmas.Manifold.DifferentialForm.ApplyFields
import Canon.Lemmas.SeibergWitten.GaugeGroup.ZeroCount
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Datum

/-!
# The counts of a closed piece

On a piece without ends every smooth field without zeros is a field of a datum, and the zeros of
one class of the datum are the monopoles of the structures of that class up to gauge.  So their
signed number is the sum of the counts of these structures, when the sign of a zero is a fixed
sign times the sign of its monopole.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.PreData.contMDiff_form_frame`: smooth components.
* `SeibergWitten.TorsionSide.TorusManifold.Data.finite_and_finsum_relClass_eq_sum`: the sum.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Quaternion Manifold MeasureTheory Module

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold.PreData

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.PreData b)

/-- The components of the perturbations in the frame are smooth. -/
theorem contMDiff_form_frame (u : P.Field) (i j : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => d.form u x ![d.frame i x, d.frame j x] :=
  (d.isSmoothForm_form u).contMDiff_apply_vectorFields
    (contMDiff_totalSpace_of_isLocalFrameOn d.isFrame i)
    (contMDiff_totalSpace_of_isLocalFrameOn d.isFrame j)

end SeibergWitten.TorsionSide.TorusManifold.PreData

namespace SeibergWitten.TorsionSide.TorusManifold.Data

open Cylinder

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.Data b)

/-- **The zeros of one class of a closed piece.**  Let the fields `u i` stand for the structures
of the class `h` against the centre `m`, and let the sign of a zero be `ε` times the sign of its
monopole.  Then the zeros of class `h` are finitely many, and their signed number is `ε` times
the sum of the counts of the structures. -/
theorem finite_and_finsum_relClass_eq_sum [CompactSpace P.carrier] (m h : P.H) {ι : Type*}
    [Fintype ι] (u : ι → P.Field) (hu : ∀ i, IsEndField d.isFrame d.endField (u i))
    (hdis : Pairwise fun i j => ¬ SmoothEulerStructure.Homologous (𝓡 3) (u i) (u j))
    (hcls : ∀ v, IsEndField d.isFrame d.endField v →
      (d.fieldClass m v = h ↔ ∃ i, SmoothEulerStructure.Homologous (𝓡 3) v (u i)))
    {sgn : d.Zero → ℤ} {ε : ℤ}
    (hsgn : ∀ (p : EndSolution d.isFrame d.endField d.form d.reference)
      (c : Configuration d.isFrame),
      (∀ᵐ x ∂frameVolume d.frame,
        c.1 x = (p.1.2 x, fun i => frameDeriv d.frame i p.1.2 x)) →
        sgn (Quot.mk _ p) = ε * monopoleSign d.isFrame p.1.1 c)
    {N : ι → ℤ} (hN : ∀ i, IsMonopoleCount d.isFrame (u i) (d.form (u i)) (N i)) :
    {z | d.relClass m z = h}.Finite ∧
      ∑ᶠ z ∈ {z | d.relClass m z = h}, sgn z = ε * ∑ i, N i := by
  refine finite_and_finsum_eq_sum_monopoleCount (A := {z : d.Zero | d.relClass m z = h})
    d.form_conjugate d.contMDiff_form_frame d.contMDiff_reference u hu hdis (fun p => ?_) hsgn hN
  have hc : IsConjugate d.isFrame (Quot.out (Quot.mk _ p : d.Zero)).1 p.1 :=
    (endZero_mk_eq_iff _ _).1 (Quot.out_eq _)
  obtain ⟨g, hg, hg1, hgc, -⟩ := hc
  have hhom := homologous_of_conjugation d.isFrame (d.isEndField_zeroField _).contMDiff
    (d.isEndField_zeroField _).ne_zero p.2.1.contMDiff p.2.1.ne_zero hg.continuous hg1 hgc
  refine (hcls _ (d.isEndField_zeroField _)).trans
    (exists_congr fun i => ⟨fun h1 => hhom.trans h1, fun h1 => hhom.symm.trans h1⟩)

end SeibergWitten.TorsionSide.TorusManifold.Data

end
