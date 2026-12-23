/-
Closed forms extend across a thin set near which they have smooth models.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.ExtendAcross

/-!
# Extension of forms across a thin set

Let a form be smooth and closed on an open set less a closed set with empty interior.  If near
every point of the latter it agrees with a form smooth also there, it extends to a smooth closed
form on the open set, and two extensions agree.

## Main results

* `Manifold.exists_extend_form`: the extension.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

/-- A point of an open set is a limit of points of the set outside a set with dense complement. -/
theorem mem_closure_diff_of_dense {U K : Set M} (hU : IsOpen U) (hK : Dense Kᶜ) {x : M}
    (hx : x ∈ U) : x ∈ closure (U \ K) := by
  rw [sdiff_eq]
  exact hU.inter_closure ⟨hx, hK x⟩

/-- Forms smooth on an open set which agree off a set with dense complement agree. -/
theorem IsSmoothFormOn.eqOn_of_dense {U K : Set M}
    {η η' : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} (h : IsSmoothFormOn I U η)
    (h' : IsSmoothFormOn I U η') (hU : IsOpen U) (hK : Dense Kᶜ)
    (heq : ∀ y ∈ U \ K, η y = η' y) {x : M} (hx : x ∈ U) : η x = η' x :=
  h.eq_of_mem_closure h' heq hx (mem_closure_diff_of_dense hU hK hx)

open Classical in
/-- **Extension across a thin set.**  A smooth closed form which near each point of the set agrees
with a form smooth also there has a smooth closed extension. -/
theorem exists_extend_form {U K : Set M} (hU : IsOpen U) (hK : IsClosed K) (hd : Dense Kᶜ)
    {ν : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} (hν : IsSmoothFormOn I (U \ K) ν)
    (hcl : ∀ x ∈ U \ K, extDeriv I ν x = 0)
    (hloc : ∀ p ∈ K ∩ U, ∃ (V : Set M) (μ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ),
      IsOpen V ∧ p ∈ V ∧ IsSmoothFormOn I V μ ∧ ∀ y ∈ (V ∩ U) \ K, μ y = ν y) :
    ∃ ν' : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ, IsSmoothFormOn I U ν' ∧
      (∀ x ∈ U, extDeriv I ν' x = 0) ∧ ∀ x ∈ U \ K, ν' x = ν x := by
  choose V μ hV hpV hμ hμν using hloc
  let ν' : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ := fun x =>
    if hx : x ∈ K ∩ U then μ x hx x else ν x
  have hoff : ∀ x ∈ U \ K, ν' x = ν x := fun x hx => dif_neg fun h => hx.2 h.1
  have hnear : ∀ p hp, ∀ y ∈ V p hp ∩ U, ν' y = μ p hp y := by
    intro p hp y hy
    by_cases hyK : y ∈ K
    · have hy' : y ∈ K ∩ U := ⟨hyK, hy.2⟩
      simp only [ν', dif_pos hy']
      exact ((hμ y hy').mono (inter_subset_left.trans inter_subset_left)).eqOn_of_dense
        ((hμ p hp).mono (inter_subset_left.trans inter_subset_right))
        (U := V y hy' ∩ V p hp ∩ U) (((hV _ _).inter (hV _ _)).inter hU) hd
        (fun z hz => by
          rw [hμν y hy' z ⟨⟨hz.1.1.1, hz.1.2⟩, hz.2⟩, hμν p hp z ⟨⟨hz.1.1.2, hz.1.2⟩, hz.2⟩])
        ⟨⟨hpV _ _, hy.1⟩, hy.2⟩
    · rw [hoff y ⟨hy.2, hyK⟩, hμν p hp y ⟨hy, hyK⟩]
  have hsm : IsSmoothFormOn I U ν' := fun x hx => by
    by_cases hxK : x ∈ K
    · have hx' : x ∈ K ∩ U := ⟨hxK, hx⟩
      exact ((hμ x hx').mono inter_subset_left).congr ((hV x hx').inter hU) (hnear x hx') x
        ⟨hpV x hx', hx⟩
    · exact hν.congr (hU.sdiff hK) hoff x ⟨hx, hxK⟩
  refine ⟨ν', hsm, fun x hx => ?_, hoff⟩
  refine (hsm.extDeriv hU).eqOn_of_dense (isSmoothFormOn_zero (U := U)) hU hd (fun y hy => ?_) hx
  rw [extDeriv_congr_of_eqOn (hU.sdiff hK) hoff hy]
  exact hcl y hy

end Manifold

end
