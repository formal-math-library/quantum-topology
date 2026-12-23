/-
Surgery diagrams: the opposite orientation and open subsets.
-/
import Canon.Lemmas.Kirby.SurgeryMirror
import Canon.Lemmas.FurtherTheorems.IntegralForm.Reversal
import Canon.Lemmas.WRT.SurgeryTransport

/-!
# Surgery diagrams

The mirror image of a surgery diagram of an oriented 3-manifold, with the opposite framings, is a
surgery diagram of the manifold with the opposite orientation.  If `|A| = 1`, the bracket of the
mirror image with all components coloured by `∑_{i ∈ s} ⟨e_i⟩ e_i` is the complex conjugate.

## Main results

* `WRT.IsSurgeryDiagram.mirror`: the mirror image of a surgery diagram.
* `WRT.IsSurgeryDiagram.of_opens`: a surgery diagram of an open subset of a manifold is one of the
  same subset inside another manifold.
* `WRT.colouredSum_mirror`, `WRT.colouredStabilizer_neg`: the coloured brackets.
-/

open scoped Manifold ContDiff
open Diagram FurtherTheorems.IntegralForm

namespace WRT

section Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {D : PD} {oD : D.Orientation}
  {f : D.Component → ℤ}

/-- The mirror image of a surgery diagram of `(M, o)`, with the opposite framings, is a surgery
diagram of `M` with the opposite orientation. -/
theorem IsSurgeryDiagram.mirror (h : IsSurgeryDiagram D oD f M o) :
    IsSurgeryDiagram D.mirror ⟨oD.out, oD.out_edge, oD.out_opp, oD.loopDir⟩ (fun a => -f a) M
      (-o) := by
  obtain ⟨n, L, ⟨K, P, comp, par, e, hL, hP, hm, he, hf⟩, hS⟩ := h
  refine ⟨n, ⟨L.toLink.mapDiffeo Braid.reflectDiffeomorph, fun i => -L.framing i⟩,
    ⟨K.mirror, P.mirror, comp, par, e, ?_, hP.mirror, hm.mirror, he,
      fun s => congrArg Neg.neg (hf s)⟩,
    hS.mapDiffeo_of_reverses _ Braid.reflectDiffeomorph_reverses⟩
  rw [Braid.mirror_toSphere_eq_mapDiffeo]
  exact hL.mapDiffeo _

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' 1 M'] [IsManifold I' ∞ M'] {o' : Manifold.Orientation I' M'}

/-- A surgery diagram of an open subset, with the restricted orientation, is a surgery diagram of
its image under a smooth map that preserves the orientation and restricts to a homeomorphism. -/
theorem IsSurgeryDiagram.of_opens {U : TopologicalSpace.Opens M} {V : TopologicalSpace.Opens M'}
    (h : IsSurgeryDiagram D oD f U (o.restrictOpens U)) (ψ : U ≃ₜ V) {φ : M → M'}
    (hφ : ContMDiff I I' ∞ φ) (hφo : ∀ x : U, o.PreservesAt o' φ x)
    (hψ : ∀ x : U, (ψ x : M') = φ x) : IsSurgeryDiagram D oD f V (o'.restrictOpens V) := by
  obtain ⟨n, L, hD, hS⟩ := h
  refine ⟨n, L, hD, hS.of_homeomorph ψ ?_
    (Manifold.Orientation.preserves_restrictOpens_of_eq (hφ.of_le (by norm_num)) hφo hψ)⟩
  rw [Manifold.contMDiff_opens_iff]
  have : (fun y : U => (ψ y : M')) = φ ∘ Subtype.val := funext hψ
  rw [this]
  exact hφ.comp contMDiff_subtype_val

end Diagram

variable {A : ℂˣ} (hA : starRingEnd ℂ (A : ℂ) = ((A⁻¹ : ℂˣ) : ℂ)) (s : Finset ℕ)
include hA

/-- At a parameter of absolute value one, the coloured bracket of the mirror image with the opposite
framings is the complex conjugate. -/
theorem colouredSum_mirror (D : PD) (o : D.Orientation) (f : D.Component → ℤ) :
    colouredSum A s D.mirror ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ (fun a => -f a) =
      starRingEnd ℂ (colouredSum A s D o f) := by
  unfold colouredSum
  rw [LinkPoly.map_multiBracketAt, map_conj hA, ← LinkPoly.multiBracketAt_mirror]
  refine congrArg _ (funext fun a => ?_)
  rw [map_conj_twistedColor hA]
  exact congrArg (twistedColor A s) ((congrArg (fun n : ℤ => -f a - n)
    (linking_mirror D o a a)).trans (by ring))

/-- At a parameter of absolute value one, the coloured unknot with the opposite framing is the
complex conjugate. -/
theorem colouredStabilizer_neg (k : ℤ) :
    colouredStabilizer A s (-k) = starRingEnd ℂ (colouredStabilizer A s k) := by
  rw [colouredStabilizer, colouredStabilizer, ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map,
    map_conj_twistedColor hA, conj_loopValue hA]

end WRT
