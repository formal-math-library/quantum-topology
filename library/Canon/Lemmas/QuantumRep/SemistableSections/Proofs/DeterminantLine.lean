/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComplementaryLemmas.SemistableModuli.Proofs.Ample
import Canon.Lemmas.QuantumRep.AnalyticSections.Ampleness
import Canon.Lemmas.QuantumRep.AnalyticSections.LineQuotient
import Canon.Lemmas.QuantumRep.SemistableSections.Proofs.Ampleness

/-!
# The prequantum line bundle is the determinant line bundle

A point of Teichmüller space makes the moduli space of flat `SU(N)`-connections on a closed surface
the moduli space of semistable bundles with trivial determinant on a smooth projective curve, and
its prequantum line bundle the determinant line bundle.  The sections of the powers of the latter,
restricted to the irreducible classes, are the elements of the fibres of the Verlinde bundle.

## Main results

* `QuantumRep.SUn.QuantumModuli.exists_cover_isAnalyticLine`: one curve for all ranks.
* `QuantumRep.SUn.QuantumModuli.exists_isAnalyticLine_determinant`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry ClassicalLanglands CurveField.Complex FlatConnection
open FurtherTheory.Faithful HopfAlgebra LaszloLoops LaszloRoute FurtherProofs.LaszloSection
open StackVerlinde.Bridge StatementNotions StatementNotions.SchemePoints UnitaryBundles
open AlgebraicGeometry.Scheme.Modules (tensorPower)
open ComplementaryLemmas (semistableFamilies)
open ClassicalLanglands.BunG (TwoChartTorsor Model)
open ClassicalLanglands.Picard (TwoChartCover)
open scoped Manifold MatrixGroups

namespace QuantumRep.SUn.QuantumModuli

/-- **The prequantum line bundles are the determinant line bundles** on the moduli spaces of
semistable bundles of all ranks on one curve.  The points of these spaces are the classes of flat
connections: that of a flat bundle is the class of its holonomy. -/
theorem exists_cover_isAnalyticLine {g : ℕ} (hg : 2 ≤ g) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) {X : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve X.hom]
    {P : ℂ → Surface (RationalFunctions X)} (hP : IsUniformisation (mirrorMarking h) P) :
    ∃ (C : TwoChartCover X.hom) (U : Cover (mirrorHom h) C.toTwoChartCurve) (b : ℕ),
      U.IsPointed b ∧ U.IsInduced P ∧
      ∀ {N : ℕ} [NeZero N] (Q : QuantumModuli g N 0) (_ : 2 ≤ N) (S : Scheme.SemistableModuli X N),
        letI := Q.charted
        ∃ Φ : analyticPoints S.space.pt ≃ₜ SpecialUnitaryModuli g N 0,
          (∀ (ρ : Rep g N) (T : TwoChartTorsor (SpecialLinearFunctions ℂ N) C.toTwoChartCurve ℂ)
            (M : Model T), U.IsFlatAt (unitaryPoint N) (surfaceHom ρ) T (AlgHom.id ℂ ℂ) →
              ∃ hM : semistableFamilies X N M.obj, ∀ p : analyticPoints S.space.pt,
                p.1 = (S.space.ι.app ⟨M.obj, hM⟩).left → Φ p = ρ.toModuli) ∧
          IsComplexStructure (𝓡 (moduliDim g N)) (fun m : irreducibleModuli g N 0 => Φ.symm m.1)
            (Q.J h hh) ∧
          ∃ v : ∀ {W : S.space.pt.left.Opens}, Γ(S.L.1, W) → Q.Total → ℂ,
            Q.IsAnalyticLine h hh (fun p => Φ.symm (Q.proj p)) S.L.1 1 v := by
  obtain ⟨C, U, b, hU, hUP, H⟩ := exists_homeomorph_verlindeFibre hg hh hP
  refine ⟨C, U, b, hU, hUP, fun {N} _ Q hN S => ?_⟩
  obtain ⟨Φ, hΦ, hJ, hsec⟩ := H Q hN S
  choose e he he' using hsec
  choose E hE hE' using fun k => Q.exists_extension k hh
  have : CompactSpace (analyticPoints S.space.pt) := Φ.symm.compactSpace
  have := ComplementaryLemmas.SemistableModuli.isProper S (by omega)
  obtain ⟨C', U', b', -, -, H⟩ := exists_isDeterminantRoot_vacuaFibre hg hh hP
  obtain ⟨ℒ, hℒ, -⟩ := H hN
  exact ⟨Φ, hΦ, hJ, exists_isAnalyticLine_of_isAmple S.L.2
    (ComplementaryLemmas.SemistableModuli.isAmple S hℒ (by omega)) Φ hJ (E := fun k s => E k (e k s))
    (fun k s => (hE' k).le ⟨_, rfl⟩) (fun k s t c => by rw [map_add, he, map_add, map_smul])
    fun k s p => he' k s _ ((hE' k).le ⟨e k s, rfl⟩).1 (hE k _) p⟩

/-- **The prequantum line bundle is the determinant line bundle** on the moduli space of semistable
bundles, and the fibres of the Verlinde bundle are the spaces of sections of its powers.

Let the upper half-plane cover the smooth projective curve `X` with the group of the point `h` of
Teichmüller space, read on the conjugate surface.  The moduli space of flat `SU(N)`-connections is
the moduli space of semistable bundles of rank `N` with trivial determinant on `X`, with the complex
structure `-*` over the irreducible classes.  The powers of the determinant line bundle have the
powers of the prequantum line bundle as their analytic line bundles, and restriction to the
irreducible classes is an isomorphism from their sections onto the fibres of the Verlinde bundle.

Every point `h` has such a curve, by `Checks.AlgebraicCurves.exists_isUniformisation`, and the
moduli space exists, by `ComplementaryLemmas.SemistableModuli.nonempty_semistableModuli`. -/
theorem exists_isAnalyticLine_determinant {g N : ℕ} (Q : QuantumModuli g N 0) (hN : 2 ≤ N)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h)
    {X : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve X.hom]
    {P : ℂ → Surface (RationalFunctions X)} (hP : IsUniformisation (mirrorMarking h) P)
    (S : Scheme.SemistableModuli X N) :
    ∃ Φ : analyticPoints S.space.pt ≃ₜ SpecialUnitaryModuli g N 0,
      @IsComplexStructure _ _ _ _ _ (𝓡 (moduliDim g N)) _ _ Q.charted _
        (fun m : irreducibleModuli g N 0 => Φ.symm m.1) (Q.J h hh) ∧
      (∃ v : ∀ {W : S.space.pt.left.Opens}, Γ(S.L.1, W) → Q.Total → ℂ,
        Q.IsAnalyticLine h hh (fun p => Φ.symm (Q.proj p)) S.L.1 1 v) ∧
      ∀ k : ℕ+, ∃ (v : ∀ {W : S.space.pt.left.Opens}, Γ(tensorPower S.L.1 k, W) → Q.Total → ℂ)
        (e : S.sections k ≃+ Q.verlindeFibre k h hh),
        Q.IsAnalyticLine h hh (fun p => Φ.symm (Q.proj p)) (tensorPower S.L.1 k) k v ∧
          (∀ (c : ℂ) s, e (@constHom ℂ _ S.space.pt ⊤ c • s) = c • e s) ∧
            ∀ s (p : Q.CircleBundle), (e s).1 p = v s p.1 := by
  have : NeZero N := ⟨by omega⟩
  have hg := Q.two_le_genus
  obtain ⟨C, U, b, hU, hUP, H⟩ := exists_cover_isAnalyticLine hg hh hP
  obtain ⟨Φ, hΦ, hJ, v, hv⟩ := H Q hN S
  obtain ⟨_, _, -, _, hS⟩ := ComplementaryLemmas.SemistableModuli.isNormalVariety S (NeZero.ne N)
  obtain ⟨W, hW⟩ := exists_opens_irreducibleModuli hg hh hU (hUP.mem_iff_ne hg hh hP hU) S hΦ
  have hW₀ : (W : Set S.space.pt.left).Nonempty := by
    have := connectedSpace_moduli (d := 0) hg (Nat.pos_of_neZero N)
    obtain ⟨m, hm⟩ := (LaszloCone.hasConeCharts (d := 0) hg (Nat.pos_of_neZero N)).dense.nonempty
    exact ⟨basePoint (Φ.symm m), mem_pointsIn_iff.1 ((hW _).2 (by rwa [Φ.apply_symm_apply]))⟩
  refine ⟨Φ, hJ, ⟨v, hv⟩, fun k => ?_⟩
  obtain ⟨w, hw⟩ := hv.exists_tensorPower S.L.2 Φ hJ k
  obtain ⟨e, he⟩ := exists_addEquiv_verlindeFibre hS (isInvertible_tensorPower S.L.2 k) Φ hJ hW₀
    (fun p => (hW p).1) hw
  exact ⟨w, e, hw, he⟩

end QuantumRep.SUn.QuantumModuli

end
