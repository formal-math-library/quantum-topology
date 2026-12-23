/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComplementaryLemmas.WeilPairing.Alternating
import Canon.Lemmas.ClassicalLanglands.Connection.InvertibleTensor
import Canon.Lemmas.QuantumRep.AnalyticSections.LineQuotient

/-!
# Differences of the exponents of analytic line bundles

If the moduli variety has line bundles whose analytic line bundles are the powers of exponents `m`
and `jm + l` of the line bundle of the moduli space, then it has one for the exponent `l`.

## Main results

* `QuantumRep.SUn.QuantumModuli.exists_isAnalyticLine_of_iso`: isomorphic line bundles have the same
  analytic line bundle.
* `QuantumRep.SUn.QuantumModuli.exists_isAnalyticLine_of_eq_mul_add`: the difference of exponents.
-/

open AlgebraicGeometry CategoryTheory Scheme.Modules Scheme.ValuedPoints
open StatementNotions FlatConnection
open scoped Manifold MatrixGroups

noncomputable section

namespace QuantumRep.SUn.QuantumModuli

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {hh : IsTeichmullerPoint h} {X : Over (Spec (CommRingCat.of ℂ))} {N M : X.left.Modules}
  {m l : ℕ+}

/-- Isomorphic line bundles have the same analytic line bundle. -/
theorem exists_isAnalyticLine_of_iso {x : Q.Total → analyticPoints X}
    {v : ∀ {W : X.left.Opens}, Γ(N, W) → Q.Total → ℂ} (hv : Q.IsAnalyticLine h hh x N m v)
    (i : N ≅ M) :
    ∃ w : ∀ {W : X.left.Opens}, Γ(M, W) → Q.Total → ℂ, Q.IsAnalyticLine h hh x M m w := by
  have hi {W : X.left.Opens} {e : Γ(M, W)} (he : IsGenerator M e) :
      IsGenerator N (i.inv.app W e) :=
    ComplementaryLemmas.WeilPairing.isGenerator_app i.symm he
  refine ⟨fun {W} s => v (i.inv.app W s), ⟨fun hW s f p hp => ?_, fun e he => hv.ne_zero _ (hi he),
    fun e he => hv.rotate _ (hi he), fun e he => hv.continuousOn _ (hi he),
    fun e he => hv.contMDiffAt _ (hi he), fun e he => hv.isHolomorphicAt _ (hi he)⟩⟩
  exact (congrArg (v · p) ((Hom.app_smul _ _ _).trans
    (congrArg (f • ·) (res_app i.inv hW s).symm))).trans (hv.smul hW _ f p hp)

/-- **The difference of exponents**: a line bundle is divided `j` times by another one. -/
theorem exists_isAnalyticLine_of_eq_mul_add (Φ : analyticPoints X ≃ₜ SpecialUnitaryModuli g n d)
    (hΦ : letI := Q.charted; IsComplexStructure (𝓡 (moduliDim g n))
      (fun m : irreducibleModuli g n d => Φ.symm m.1) (Q.J h hh)) (hN : N.IsInvertible)
    {u : ∀ {W : X.left.Opens}, Γ(N, W) → Q.Total → ℂ}
    (hu : Q.IsAnalyticLine h hh (fun p => Φ.symm (Q.proj p)) N m u) (j : ℕ) (hM : M.IsInvertible)
    {k : ℕ+} (hk : (k : ℕ) = j * m + l) {v : ∀ {W : X.left.Opens}, Γ(M, W) → Q.Total → ℂ}
    (hv : Q.IsAnalyticLine h hh (fun p => Φ.symm (Q.proj p)) M k v) :
    ∃ (L : X.left.Modules) (w : ∀ {W : X.left.Opens}, Γ(L, W) → Q.Total → ℂ), L.IsInvertible ∧
      Q.IsAnalyticLine h hh (fun p => Φ.symm (Q.proj p)) L l w := by
  induction j generalizing M k with
  | zero =>
    obtain rfl : k = l := PNat.eq (by rw [hk, zero_mul, zero_add])
    exact ⟨M, v, hM, hv⟩
  | succ j ih =>
    have := isIso_dualEval (M := N) hN.exists_frame
    obtain ⟨v', hv'⟩ := exists_isAnalyticLine_of_iso hv ((tensorUnitIso M).symm ≪≫
      tensorMapIso (asIso (dualEval N)).symm (Iso.refl M) ≪≫
        tensorAssocOfFrames hN.hasFrames hN.dual.hasFrames hM.hasFrames)
    let k' : ℕ+ := ⟨j * m + l, by positivity⟩
    obtain rfl : k = m + k' := PNat.eq (by
      rw [hk, PNat.add_coe, PNat.mk_coe]
      ring)
    obtain ⟨w, hw⟩ := exists_isAnalyticLine_of_tensorObj hN (hN.dual.tensorObj hM) Φ hΦ hu hv'
    exact ih (hN.dual.tensorObj hM) rfl hw

end QuantumRep.SUn.QuantumModuli
