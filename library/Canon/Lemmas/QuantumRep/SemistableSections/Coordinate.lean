/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ConformalBlock.Coordinates.Transport
import Canon.Lemmas.FurtherProofs.LaszloLoops.Uniformisation
import Canon.Lemmas.FurtherProofs.StackVerlinde.Bridge.GlobalFunctions

/-!
# The coordinate of the half-plane and a uniformiser

Let the upper half-plane cover the surface of a complex curve field.  The expansions of the elements
in powers of a uniformiser at the image of `i` come from their expansions in powers of `z - i` by a
change of variable.

## Main results

* `StackVerlinde.Bridge.exists_changeOfVariable`: the change of variable.
-/

noncomputable section

open CFT CurveField CurveField.Complex FlatConnection LaszloLoops LaurentSeries
open scoped MatrixGroups

namespace StackVerlinde.Bridge

/-- **The change of variable** from the coordinate `z - i` to a uniformiser. -/
theorem exists_changeOfVariable {K : Type*} [Field K] [Algebra ℂ K] [IsCurveField ℂ K] {g : ℕ}
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} {P : ℂ → Surface K} (hP : IsUniformisation h P)
    {x : Surface K} (hx : P Complex.I = x) {π : K} (hπ : ord x.place π = 1)
    {ε : K →+* LaurentSeries ℂ} (hε : IsExpansion x π ε) :
    ∃ σ : LaurentSeries ℂ →ₐ[ℂ] LaurentSeries ℂ, (∀ M, ∀ f ∈ orderFrom ℂ M, σ f ∈ orderFrom ℂ M) ∧
      (σ (HahnSeries.single 1 1)).coeff 1 ≠ 0 ∧ ∀ (f : K) (c : LaurentSeries ℂ),
        c.IsExpansionAtZero (fun s => value (P (Complex.I + s)) f) → σ c = ε f := by
  obtain ⟨Q, hQ, hQs⟩ := hP.exists_insertionData Unit
  let Q' : InsertionData (Surface K) Unit :=
    insertionData (p := ⟨fun _ => x, Function.injective_of_subsingleton _⟩) fun _ => hπ
  have hpt : ∀ i, Q'.point i = Q.point i := fun _ => hx.symm.trans hQ.symm
  obtain ⟨h1, h2, h3⟩ := Q.analyticAt_coord_comp_coord_symm Q' hpt ()
  obtain ⟨σ, hσ, hσ1, hexp⟩ := exists_algHom_isExpansionAtZero h1 h2
    (Q.deriv_coord_comp_coord_symm_ne_zero Q' hpt ())
  refine ⟨σ, hσ, hσ1, fun f c hc => (hexp hc).eq_series ?_⟩
  refine (hε.isExpansionAtZero hπ f).of_eventuallyEq ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds h3] with s hs
  refine congrArg (value · f) (Eq.trans ?_ (hQs _))
  exact ((Q.coord ()).left_inv hs.1).symm

end StackVerlinde.Bridge
