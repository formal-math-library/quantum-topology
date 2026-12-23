/-
Local equations on parts of a manifold.
-/
import Canon.Lemmas.Manifold.EquationSystem

/-!
# Local equations on parts of a manifold

Local equations are restricted to smaller open sets, and equations on two disjoint open sets are one
equation on the union.

## Main results

* `Manifold.IsEquationSystem.mono`
* `Manifold.IsEquationSystem.exists_union`
-/

open Set
open scoped ContDiff Manifold Topology

namespace Manifold.IsEquationSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Local equations on smaller open sets. -/
theorem mono {S : Set M} {ι : Type*} {U V : ι → Set M} {f : ι → M → ℂ}
    (h : IsEquationSystem I S U f) (hV : ∀ i, IsOpen (V i)) (hVU : ∀ i, V i ⊆ U i) :
    IsEquationSystem I S V f where
  isOpen := hV
  contMDiffOn i := (h.contMDiffOn i).mono (hVU i)
  eq_zero_iff hx := h.eq_zero_iff (hVU _ hx)
  surjective hx := h.surjective (hVU _ hx)
  isConformalAt hx hx' := h.isConformalAt (hVU _ hx) (hVU _ hx')

/-- **Equations on two disjoint open sets** are one equation on the union. -/
theorem exists_union {S S' U V : Set M} {f g : M → ℂ}
    (hf : IsEquationSystem I S (fun _ : Unit => U) fun _ => f)
    (hg : IsEquationSystem I S' (fun _ : Unit => V) fun _ => g) (hUV : Disjoint U V)
    (hU : Disjoint U S') (hV : Disjoint V S) :
    ∃ k, IsEquationSystem I (S ∪ S') (fun _ : Unit => U ∪ V) fun _ => k := by
  classical
  have h1 {x} (hx : x ∈ U) : U.piecewise f g =ᶠ[𝓝 x] f := by
    filter_upwards [(hf.isOpen ()).mem_nhds hx] with y hy using piecewise_eq_of_mem _ _ _ hy
  have h2 {x} (hx : x ∈ V) : U.piecewise f g =ᶠ[𝓝 x] g := by
    filter_upwards [(hg.isOpen ()).mem_nhds hx] with y hy
      using piecewise_eq_of_notMem _ _ _ (disjoint_right.1 hUV hy)
  refine ⟨U.piecewise f g,
    { isOpen := fun _ => (hf.isOpen ()).union (hg.isOpen ())
      contMDiffOn := fun i x hx => ContMDiffAt.contMDiffWithinAt ?_
      eq_zero_iff := fun {i x} hx => ?_
      surjective := fun {i x} hx hS w => ?_
      isConformalAt := fun _ _ => .refl _ _ }⟩
  all_goals obtain hx | hx := hx
  · exact ((hf.contMDiffOn i).contMDiffAt ((hf.isOpen i).mem_nhds hx)).congr_of_eventuallyEq (h1 hx)
  · exact ((hg.contMDiffOn i).contMDiffAt ((hg.isOpen i).mem_nhds hx)).congr_of_eventuallyEq (h2 hx)
  · rw [(h1 hx).self_of_nhds, hf.eq_zero_iff (i := i) hx]
    exact (or_iff_left (disjoint_left.1 hU hx)).symm
  · rw [(h2 hx).self_of_nhds, hg.eq_zero_iff (i := i) hx]
    exact (or_iff_right (disjoint_left.1 hV hx)).symm
  · obtain ⟨v, hv⟩ := hf.surjective (i := i) hx (hS.resolve_right (disjoint_left.1 hU hx)) w
    exact ⟨v, (DFunLike.congr_fun (h1 hx).mfderiv_eq v).trans hv⟩
  · obtain ⟨v, hv⟩ := hg.surjective (i := i) hx (hS.resolve_left (disjoint_left.1 hV hx)) w
    exact ⟨v, (DFunLike.congr_fun (h2 hx).mfderiv_eq v).trans hv⟩

end Manifold.IsEquationSystem
