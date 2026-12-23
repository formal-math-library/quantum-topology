/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComplementaryLemmas.SemistableModuli.Proofs.Sections
import Canon.Lemmas.QuantumRep.SemistableSections.GlobalValues
import Canon.Lemmas.QuantumRep.SemistableSections.Proofs.FlatValues
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Proofs.SpecialUnitaryModuli

/-!
# The Verlinde bundle and the moduli space of semistable bundles

A point of Teichmüller space makes the moduli space of flat `SU(N)`-connections on a closed surface
the moduli space of semistable bundles of rank `N` with trivial determinant on a smooth projective
curve.  The fibre of the Verlinde bundle of level `k` consists of the sections of the `k`-th power
of the determinant line bundle over it.

## Main results

* `QuantumRep.SUn.QuantumModuli.exists_homeomorph_verlindeFibre`: the moduli space and the sections.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry ClassicalLanglands CurveField.Complex FlatConnection
open FurtherTheory.Faithful HopfAlgebra LaszloLoops LaszloRoute FurtherProofs.LaszloSection
open StackVerlinde.Bridge StatementNotions UnitaryBundles
open AlgebraicGeometry.Scheme (SemistableModuli)
open AlgebraicGeometry.Scheme.Modules (pullbackSec tensorPower)
open ComplementaryLemmas (semistableFamilies)
open ClassicalLanglands.BunG (TwoChartTorsor Model)
open ClassicalLanglands.Picard (TwoChartCover)
open scoped Manifold MatrixGroups

namespace QuantumRep.SUn.QuantumModuli

/-- **The fibres of the Verlinde bundle are the spaces of sections** of the powers of the
determinant line bundles over the moduli spaces of semistable bundles of all ranks.

Let the upper half-plane cover the smooth projective curve `X` with the group of the point `h` of
Teichmüller space, read on the conjugate surface.  The moduli space of semistable bundles of rank
`N` with trivial determinant on `X` is the moduli space of flat `SU(N)`-connections: the class of a
flat bundle is that of its holonomy.  Over the irreducible classes its complex structure is `-*`.
The sections of the `k`-th power of its determinant line bundle are the elements of the fibre of the
Verlinde bundle at `h`, and a section has the same zeros as the continuous function on the whole
circle bundle that extends its element.

Every point `h` has such a curve, by `Checks.AlgebraicCurves.exists_isUniformisation`, and the
moduli spaces exist, by `ComplementaryLemmas.SemistableModuli.nonempty_semistableModuli`. -/
theorem exists_homeomorph_verlindeFibre {g : ℕ} (hg : 2 ≤ g)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h)
    {X : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve X.hom]
    {P : ℂ → Surface (RationalFunctions X)} (hP : IsUniformisation (mirrorMarking h) P) :
    ∃ (C : TwoChartCover X.hom) (U : Cover (mirrorHom h) C.toTwoChartCurve) (b : ℕ),
      U.IsPointed b ∧ U.IsInduced P ∧
      ∀ {N : ℕ} [NeZero N] (Q : QuantumModuli g N 0) (_ : 2 ≤ N) (S : SemistableModuli X N),
        letI := Q.charted
        ∃ Φ : analyticPoints S.space.pt ≃ₜ SpecialUnitaryModuli g N 0,
          (∀ (ρ : Rep g N) (T : TwoChartTorsor (SpecialLinearFunctions ℂ N) C.toTwoChartCurve ℂ)
            (M : Model T), U.IsFlatAt (unitaryPoint N) (surfaceHom ρ) T (AlgHom.id ℂ ℂ) →
              ∃ hM : semistableFamilies X N M.obj, ∀ p : analyticPoints S.space.pt,
                p.1 = (S.space.ι.app ⟨M.obj, hM⟩).left → Φ p = ρ.toModuli) ∧
          IsComplexStructure (𝓡 (moduliDim g N)) (fun m : irreducibleModuli g N 0 => Φ.symm m.1)
            (Q.J h hh) ∧
          ∀ k : ℕ+, ∃ e : S.sections k ≃+ Q.verlindeFibre k h hh,
            (∀ (c : ℂ) s, e (SchemePoints.constHom (X := S.space.pt) ⊤ c • s) = c • e s) ∧
            ∀ s (F : Q.Total → ℂ), Continuous F → (∀ p : Q.CircleBundle, F p.1 = (e s).1 p) →
              ∀ p, F p = 0 ↔ pullbackSec (Φ.symm (Q.proj p)).1 (tensorPower S.L.1 k) ⊤ s = 0 := by
  have h1 := exists_isDeterminantRoot_vacuaFibre hg hh hP
  obtain ⟨C, U, b, hU, hUP, h1⟩ := h1
  refine ⟨C, U, b, hU, hUP, fun {N} _ Q hN S => ?_⟩
  let _ := Q.charted
  have := Q.isManifold
  have h2 := exists_homeomorph_specialUnitaryModuli (moduliAtlas hg N 0).2.2 hg hh
    (moduliComplexStructure hg h hh).2.1 hU (hUP.mem_iff_ne hg hh hP hU) S
  obtain ⟨Φ, hΦ, hJ⟩ := h2
  have : CompactSpace (analyticPoints S.space.pt) := Φ.symm.compactSpace
  refine ⟨Φ, hΦ, hJ, fun k => ?_⟩
  obtain ⟨ℒ, hℒ, hsec⟩ := h1 hN
  have h3 := ComplementaryLemmas.SemistableModuli.exists_addEquiv_sections S hℒ (NeZero.ne N) k
  obtain ⟨e₁, he₁, he₁'⟩ := h3
  have h4 := hsec k
  obtain ⟨e₂, he₂, he₂'⟩ := h4
  have h5 := exists_vacuaFibre_equiv Q hN hh k
  obtain ⟨e₃, he₃⟩ := h5
  refine ⟨(e₁.trans e₂).trans e₃.toAddEquiv, fun c s => ?_, fun s F hF hFs p => ?_⟩
  · have h6 : SchemePoints.constHom (X := S.space.pt) ⊤ c =
        S.space.pt.hom.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c) :=
      congr($(Scheme.Hom.appLE_eq_app (f := S.space.pt.hom) (U := ⊤)).hom _)
    rw [h6]
    exact (congrArg (fun s => e₃ (e₂ s)) (he₁ _ s)).trans
      ((congrArg e₃ (he₂ c _)).trans (map_smul e₃ c _))
  have h6 := Quotient.exists_rep (Q.proj p)
  obtain ⟨ρ, hρ⟩ := h6
  have h7 := exists_glues hg hh ρ
  obtain ⟨w, hw⟩ := h7
  have h8 := exists_isFlatAt U hg hh isComplexification_unitaryPoint (surfaceHom ρ)
  obtain ⟨T, hT⟩ := h8
  have h9 := BunG.nonempty_model T
  obtain ⟨M⟩ := h9
  have h10 := hΦ ρ T M hT
  obtain ⟨hM, hΦM⟩ := h10
  let q : analyticPoints S.space.pt :=
    ⟨(S.space.ι.app ⟨M.obj, hM⟩).left, Over.w (S.space.ι.app ⟨M.obj, hM⟩)⟩
  have hq : Φ.symm (Q.proj p) = q := by
    rw [← hρ, Homeomorph.symm_apply_eq]
    exact (hΦM q rfl).symm
  rw [hq]
  exact (he₃ (e₂ (e₁ s)) F hF hFs ρ w p hw hρ.symm).trans
    ((he₂' M hT hw (e₁ s)).symm.trans (he₁' s ⟨M.obj, hM⟩))

end QuantumRep.SUn.QuantumModuli

end
