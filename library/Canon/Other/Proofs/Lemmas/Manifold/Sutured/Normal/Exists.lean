import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Normal.BandedExists
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Normal.BandedLeaves
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Normal.Turning
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.DiscSuture

/-!
# Normal sheets exist

A class off the filled sutures of a taut piece whose edge caps to no sphere has a straight sheet
without angle and a choice of sides such that each shift of it by copies of `R₊` is normal, has a
normal rim and has no circle that bounds a disc in `R₊` or `R₋`.

## Main results

* `Canon.Sutured.Piece.exists_normal_sheet`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {δ : ℝ} {o : N → ℝ}

/-- A choice of sides of a band is one of each thinner band. -/
private theorem IsSideChoice.mono (ho : P.IsSideChoice δ o) {δ' : ℝ} (h : δ' ≤ δ) :
    P.IsSideChoice δ' o :=
  ⟨ho.contMDiff, ho.mem_Icc, fun x hx hs => ho.eventually_eq x hx (hs.trans h)⟩

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- A class off the filled sutures of a taut piece whose edge caps to no sphere has a normal
sheet, with all its shifts. -/
theorem exists_normal_sheet (hN : IsOrientableManifold 3 N) (hP : P.IsTaut)
    (hf : P.filled.Nonempty) (hc : HasClassOffFilled P) (hs : ¬ P.HasFilledSphere) :
    ∃ (φ₀ : N → ℂ) (δ : ℝ) (o : N → ℝ), P.IsSheet φ₀ ∧ P.IsStraight φ₀ δ ∧ P.IsSideChoice δ o ∧
      (¬ ∃ θ : N → ℝ, ContinuousOn θ P.side ∧
        ∀ x ∈ P.side, Complex.exp (θ x * Complex.I) = φ₀ x) ∧
      ∀ k φ, P.IsSheet φ → P.IsShifted φ₀ δ o k φ →
        P.IsNormal φ ∧ P.HasNormalRim φ ∧ ¬ P.HasTrivialCircle (P.rim φ) := by
  obtain ⟨φ, δ, hφ, hst, hturn, hno, hmono⟩ := exists_turning_sheet hc
  obtain ⟨o, ho, -, hoP, hoM⟩ := exists_isSideChoice_away hN hs (hst.2.1)
  have hoa : P.SidesAway o := by
    intro s x hx
    cases s
    · exact hoM x hx
    · exact hoP x hx
  obtain ⟨φ₀, δ₀, e, u, hδ₀, hu, hue, hφ₀, hst₀, heq, hband⟩ :=
    hφ.exists_banded hst ho hmono
  have hδ : 0 < δ := hst.1
  have ho' : P.IsSideChoice (δ / 2) o := ho.mono (by linarith)
  have ho₀ : P.IsSideChoice δ₀ o := ho.mono (by linarith [hδ₀.2])
  refine ⟨φ₀, δ₀, o, hφ₀, hst₀, ho₀, ?_, fun k φ' hφ' hsh => ?_⟩
  · rintro ⟨θ, hθ, hθe⟩
    exact no_angle_mul_exp ((continuousOn_const (c := 2 * π)).mul hu) hno
      ⟨θ, hθ, fun y hy => (hθe y hy).trans (hue y hy)⟩
  · have hb := hband k φ' hφ' hsh
    have ht := hb.not_hasTrivialCircle hN hφ' ho' hoa hs
    exact ⟨hb.isNormal hN hφ' ho' hoa,
      (hsh.isTurningOnSutures ho₀ hδ₀.1.le (hturn.congr heq)).hasNormalRim hφ' ht
        (hP.noTrivialCircle_sutures hN hf) (hb.hasCoherentRim hN hφ' ho' hoa), ht⟩

end Canon.Sutured.Piece

end
