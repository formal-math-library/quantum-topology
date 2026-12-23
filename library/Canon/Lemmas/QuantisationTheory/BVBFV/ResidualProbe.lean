/-
Test residual coordinates on a space of residual fields.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Probe.Data
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleGaugeData

/-!
# A space of residual fields with test coordinates

The coordinates of a space of residual fields are enlarged by two coordinates for each test form,
one for the form and one for its derivative, each paired with a vanishing form.  The propagator
and the hidden faces are unchanged, the enlarged data has what Stokes' theorem and the boundary
faces use, and the state vanishes on the coordinates of the vanishing forms.

## Main definitions

* `QuantisationTheory.BVBFV.withTests`: the enlarged data.

## Main results

* `QuantisationTheory.BVBFV.isStokesGaugeData_withTests`
* `QuantisationTheory.BVBFV.isBoundaryAdapted_withTests`
* `QuantisationTheory.BVBFV.feynmanState_withTests_dead`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P)
  {T : Type} [Fintype T] {p : T → ℕ} (inA : T → Bool) (hp : ∀ t, p t ≤ n)
  (β : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (p t)]→L[ℝ] ℝ)

/-- The forms of a space of residual fields with the test coordinates `(t, false)` for `β t` and
`(t, true)` for its derivative added. -/
def withTests : GaugeData n P.M P.N where
  incl := P.incl
  aPart := P.aPart
  Res := W.Res ⊕ (T × Bool)
  deg r := Sum.elim W.deg (probeDegree n p inA) r
  chi
    | Sum.inl r => (W.chi r).1
    | Sum.inr te => probeChi inA β te
  chiDual
    | Sum.inl r => (W.chiDual r).1
    | Sum.inr te => probeChiDual inA hp β te
  eta := W.propagator

variable {inA} {hp} {β}
  (hβ : ∀ t, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (β t))

include hβ in
/-- The representatives for the `A`-fields are smooth. -/
theorem isSmoothForm_chi_withTests :
    ∀ r, Manifold.IsSmoothForm (𝓡∂ (n + 1)) ((withTests W inA hp β).chi r)
  | Sum.inl r => (W.chi r).2.1
  | Sum.inr te => by
    show Manifold.IsSmoothForm (𝓡∂ (n + 1)) (probeChi inA β te)
    unfold probeChi
    split
    · exact isSmoothForm_castForm _ (isSmoothForm_probeForm hβ te)
    · exact Manifold.isSmoothForm_zero

include hβ in
/-- The representatives for the `B`-fields are smooth. -/
theorem isSmoothForm_chiDual_withTests :
    ∀ r, Manifold.IsSmoothForm (𝓡∂ (n + 1)) ((withTests W inA hp β).chiDual r)
  | Sum.inl r => (W.chiDual r).2.1
  | Sum.inr te => by
    show Manifold.IsSmoothForm (𝓡∂ (n + 1)) (probeChiDual inA hp β te)
    unfold probeChiDual
    split
    · exact isSmoothForm_castForm _ (isSmoothForm_probeForm hβ te)
    · exact Manifold.isSmoothForm_zero

include hβ in
/-- **The enlarged data has what Stokes' theorem uses.** -/
theorem isStokesGaugeData_withTests : IsStokesGaugeData P (withTests W inA hp β) where
  incl_eq := rfl
  isClopen_aPart := P.isClopen_aPart
  smooth_eta := W.smooth_propagator
  smooth_chi := isSmoothForm_chi_withTests W hβ
  smooth_chiDual := isSmoothForm_chiDual_withTests W hβ
  deg_le
    | Sum.inl r => W.deg_le r
    | Sum.inr te => probeDegree_le inA hp te
  extDeriv_eta x hx w := by
    refine (W.extDeriv_propagator x hx w).trans (Eq.symm ((Fintype.sum_sum_type _).trans ?_))
    refine (add_eq_left).2 (Finset.sum_eq_zero fun te _ => mul_eq_zero_of_right _ ?_)
    show crossValue (probeChi inA β te x.1) (probeChiDual inA hp β te x.2) w = 0
    cases h : inA te.1
    · rw [probeChiDual_eq_zero h]
      exact wedgeValue_eq_zero_of_mem (q := n + 1 - probeDegree n p inA te)
        (List.mem_cons_of_mem _ (List.mem_singleton.2
          (congrArg (Sigma.mk _) (ContinuousAlternatingMap.ext fun _ => rfl)))) w
    · rw [probeChi_eq_zero h]
      exact wedgeValue_eq_zero_of_mem (q := probeDegree n p inA te)
        (List.mem_cons.2 (Or.inl
          (congrArg (Sigma.mk _) (ContinuousAlternatingMap.ext fun _ => rfl)))) w

include hβ in
/-- The forms with test coordinates vanish on their parts of the boundary. -/
theorem isBoundaryAdapted_withTests
    (hβ0 : ∀ t, ∀ y ∉ (bif inA t then P.aPart else P.bPart),
      Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (β t) y = 0) :
    IsBoundaryAdapted P (withTests W inA hp β) where
  eta_fst z hz x hx u w := W.propagator_aPart z hz x hx u w
  eta_snd z hz x hx u w := W.propagator_bPart z hz x hx u w
  chi_eq_zero
    | Sum.inl r, z, hz, v => DFunLike.congr_fun ((W.chi r).2.2 z hz) v
    | Sum.inr te, z, hz, v => by
      refine DFunLike.congr_fun (?_ : Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl
        (probeChi inA β te) z = 0) v
      unfold probeChi
      split
      · rename_i h
        rw [pullback_castForm]
        exact castForm_eq_zero_at _ (pullback_probeForm hβ P.isClopen_aPart.isOpen (t := te.1)
          (fun y hy => hβ0 te.1 y (by simp [h, PolarisedManifold.bPart, hy])) te.2 z hz)
      · rw [Manifold.pullback_zero]
        rfl
  chiDual_eq_zero
    | Sum.inl r, z, hz, v => DFunLike.congr_fun ((W.chiDual r).2.2 z hz) v
    | Sum.inr te, z, hz, v => by
      refine DFunLike.congr_fun (?_ : Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl
        (probeChiDual inA hp β te) z = 0) v
      unfold probeChiDual
      split
      · rename_i h
        rw [pullback_castForm]
        exact castForm_eq_zero_at _ (pullback_probeForm hβ P.isClopen_aPart.compl.isOpen
          (t := te.1) (fun y hy => hβ0 te.1 y (by simpa [h] using hy)) te.2 z hz)
      · rw [Manifold.pullback_zero]
        rfl

/-- **Hidden faces do not see test coordinates.** -/
theorem hiddenFacesVanish_withTests_iff {ι : Type} [Fintype ι] [DecidableEq ι]
    (V : Interaction n P.M ι) :
    HiddenFacesVanish V (withTests W inA hp β) ↔ HiddenFacesVanish V W.gaugeData :=
  (hiddenFacesVanish_boundaryData_iff (withTests W inA hp β)).symm.trans
    (hiddenFacesVanish_boundaryData_iff W.gaugeData)

/-- **A dead test coordinate kills the state.** -/
theorem feynmanState_withTests_dead {ι : Type} (V : Interaction n P.M ι)
    {l : List ((withTests W inA hp β).variables ι).Point} {i : ι} {te : T × Bool}
    (hl : ∃ x ∈ l, x.1 = Sum.inl (inA te.1, i, Sum.inr te)) :
    feynmanState V (withTests W inA hp β) P.orientation P.boundaryOrientation l = 0 := by
  obtain ⟨x, hx, hx1⟩ := hl
  obtain ⟨a, rfl⟩ := List.get_of_mem hx
  refine feynmanState_eq_zero_of_residualForm_eq_zero _ _ a (by rw [hx1]; rfl) fun z => ?_
  unfold residualForm
  revert hx1
  rcases l.get a with ⟨(⟨b, j, r⟩ | s), v⟩
  · intro hx1
    cases hx1
    cases h : inA te.1
    · show (show ℝ from v) • probeChiDual inA hp β te z = 0
      rw [probeChiDual_eq_zero h]
      exact smul_zero _
    · show (show ℝ from v) • probeChi inA β te z = 0
      rw [probeChi_eq_zero h]
      exact smul_zero _
  · intro hx1
    cases hx1

end QuantisationTheory.BVBFV
