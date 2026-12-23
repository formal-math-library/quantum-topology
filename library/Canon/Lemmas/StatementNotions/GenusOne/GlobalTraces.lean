import Canon.Lemmas.StatementNotions.GenusOne.ChartRing
import Mathlib.Algebra.Module.Lattice
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Traces of the global endomorphisms of a bundle on a projective scheme

## Main result

* `StatementNotions.GenusOne.isIntegral_trace_of_forall_chart`: they are integral over the base.
-/

namespace StatementNotions.GenusOne

/-- **Global endomorphisms have integral traces**: an endomorphism that keeps the lattices of all
charts of a projective scheme over `R` has a trace that is integral over `R`. -/
theorem isIntegral_trace_of_forall_chart {R K V ι : Type*} [CommRing R] [Field K] [Algebra R K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Finite ι] {x : ι → K} (hx : x ≠ 0)
    (C : ∀ i, Submodule (chartRing R x i) V) (hC : ∀ i, x i ≠ 0 → (C i).FG)
    (hspan : ∀ i, x i ≠ 0 → Submodule.span K (C i : Set V) = ⊤) {g : Module.End K V}
    (hg : ∀ i, x i ≠ 0 → ∀ v ∈ C i, g v ∈ C i) : IsIntegral R (LinearMap.trace K V g) := by
  have key (O : ValuationSubring K) (hO : Set.range (algebraMap R K) ⊆ O) :
      LinearMap.trace K V g ∈ O := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
    have : Nonempty ι := ⟨j⟩
    obtain ⟨i, hi⟩ := Finite.exists_max fun j ↦ O.valuation (x j)
    have hi₀ : x i ≠ 0 := fun h ↦ hj (by simpa [h] using hi j)
    have hr (r : chartRing R x i) : (r : K) ∈ O := by
      obtain ⟨r, hr⟩ := r
      induction hr using Algebra.adjoin_induction with
      | mem r hr =>
        obtain ⟨l, rfl⟩ := hr
        rw [← O.valuation_le_one_iff, map_div₀]
        exact div_le_one_of_le₀ (hi l) zero_le
      | algebraMap r => exact hO ⟨r, rfl⟩
      | add r r' _ _ h h' => exact O.add_mem _ _ h h'
      | mul r r' _ _ h h' => exact O.mul_mem _ _ h h'
    obtain ⟨s, hs⟩ := hC i hi₀
    let N : Submodule O V := Submodule.span O s
    have hN : ∀ v ∈ C i, v ∈ N := fun v hv ↦ by
      rw [← hs] at hv
      induction hv using Submodule.span_induction with
      | mem v hv => exact Submodule.subset_span hv
      | zero => exact N.zero_mem
      | add v v' _ _ h h' => exact N.add_mem h h'
      | smul r v _ h => exact N.smul_mem (⟨r, hr r⟩ : O) h
    have hgN : ∀ v ∈ N, g v ∈ N := fun v hv ↦ by
      induction hv using Submodule.span_induction with
      | mem v hv => exact hN _ (hg i hi₀ v (hs ▸ Submodule.subset_span hv))
      | zero => simp
      | add v v' _ _ h h' => rw [map_add]; exact N.add_mem h h'
      | smul r v _ h => exact (map_smul g (r : K) v).symm ▸ N.smul_mem r h
    have : Submodule.IsLattice K N :=
      ⟨⟨s, rfl⟩, top_unique ((hspan i hi₀).ge.trans (Submodule.span_mono hN))⟩
    have : Module.IsTorsionFree O V := .trans_faithfulSMul O K V
    have : Module.Flat O N := Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.2
      (Submodule.isTorsionFree_iff_torsion_eq_bot.1 inferInstance)
    have : Module.Free O N := Module.free_of_flat_of_isLocalRing
    let b := Module.Free.chooseBasis O N
    let B := b.extendOfIsLattice K
    rw [LinearMap.trace_eq_matrix_trace K B]
    refine sum_mem fun k _ ↦ ?_
    let w : N := ⟨g (b k), hgN _ (b k).2⟩
    have h : g (B k) = ∑ l, (b.repr w l : K) • B l := by
      simp only [B, Module.Basis.extendOfIsLattice_apply]
      have h := congrArg Subtype.val (b.sum_repr w)
      rw [Submodule.coe_sum] at h
      exact h.symm
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, h, B.repr_sum_self]
    exact (b.repr w k).2
  let S : Subring K := (integralClosure R K).toSubring
  have : IsIntegrallyClosedIn S K := inferInstanceAs (IsIntegrallyClosedIn (integralClosure R K) K)
  have h : LinearMap.trace K V g ∈ S := S.eq_iInf_of_isIntegrallyClosedIn.ge <|
    Subring.mem_iInf.2 fun O ↦ key O.1 <| by
      rintro _ ⟨r, rfl⟩
      exact O.2 (algebraMap_mem (integralClosure R K) r)
  exact h

end StatementNotions.GenusOne
