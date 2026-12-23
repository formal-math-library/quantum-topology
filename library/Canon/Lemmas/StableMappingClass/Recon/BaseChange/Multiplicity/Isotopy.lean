/-
The value of a relative class on complementary linear slices.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Divisor.Hyperplane
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Linear slices of a union of subspaces

The complex linear maps whose range meets given finitely many subspaces only at `0` form a
connected set: on the complex line through two of them only finitely many points are excluded.
So a cocycle near `0` vanishing off the union of the subspaces has the same value on a small
relative cycle read through either map.

## Main results

* `StableMappingClass.Recon.finite_setOf_pencil_meets`: the excluded points of a line.
* `StableMappingClass.Recon.exists_value_push_eq_of_complementary`: the invariance of the value.
-/

open AlgebraicTopology Set Topology
open StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {F E : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- On the line through a map whose range meets `V` only at `0` and another map, only finitely
many maps have a range which meets it elsewhere. -/
theorem finite_setOf_pencil_meets (V : Submodule ℂ E) (L L' : F →L[ℂ] E)
    (hL : ∀ x, L x ∈ V → x = 0) :
    {t : ℂ | ∃ x ≠ 0, ((1 - t) • L + t • L') x ∈ V}.Finite := by
  obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective (V.mkQ.comp (L : F →ₗ[ℂ] E))
    (LinearMap.ker_eq_bot'.2 fun x hx => hL x ((Submodule.Quotient.mk_eq_zero V).1 hx))
  let N : F →ₗ[ℂ] F := P.comp (V.mkQ.comp (L' : F →ₗ[ℂ] E)) - LinearMap.id
  refine ((Module.End.finite_hasEigenvalue N).image fun μ : ℂ => -μ⁻¹).subset ?_
  rintro t ⟨x, hx0, hx⟩
  have hid : P (V.mkQ (L x)) = x := LinearMap.congr_fun hP x
  have hz : P (V.mkQ (((1 - t) • L + t • L') x)) = 0 := by
    rw [show V.mkQ (((1 - t) • L + t • L') x) = 0 from (Submodule.Quotient.mk_eq_zero V).2 hx,
      map_zero]
  simp only [add_apply, smul_apply, map_add, map_smul, hid] at hz
  have hNx : t • N x = -x := by
    simp only [N, LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.coe_coe, LinearMap.id_coe, id_eq, smul_sub]
    linear_combination (norm := module) hz
  have ht : t ≠ 0 := fun h => hx0 (by simpa [h] using hNx.symm)
  refine ⟨-t⁻¹, Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.2 ?_, hx0⟩, by simp⟩
  rw [neg_smul, ← smul_neg, ← hNx, inv_smul_smul₀ ht]

/-- **Complementary slices have equal values.**  A cocycle near `0` vanishing off finitely many
subspaces takes the same value on small relative cycles of the source read through two maps whose
ranges meet the subspaces only at `0`. -/
theorem exists_value_push_eq_of_complementary {ι : Type*} [Finite ι] (V : ι → Submodule ℂ E)
    {L L' : F →L[ℂ] E} (hL : ∀ i x, L x ∈ V i → x = 0) (hL' : ∀ i x, L' x ∈ V i → x = 0)
    {S W : Set E} (hW : IsOpen W) (h0 : (0 : E) ∈ W)
    (hS : ∀ v ∈ W, v ∈ S → ∃ i, v ∈ V i) {k : ℕ} {T : singularCochain E ℂ k}
    (hT : IsRelCocycleOn S W T) :
    ∃ ρ > 0, ∀ {M : Type} [TopologicalSpace M] (e : C(M, F)), (∀ x, ‖e x‖ < ρ) →
      ∀ c : singularChain M k,
        singularChainBoundary M k c ∈ singularChainsIn M {x | e x ≠ 0} (k - 1) →
        Finsupp.linearCombination ℤ T (singularChainPush k ((L : C(F, E)).comp e) c) =
          Finsupp.linearCombination ℤ T (singularChainPush k ((L' : C(F, E)).comp e) c) := by
  classical
  set bad := ⋃ i, {t : ℂ | ∃ x ≠ 0, ((1 - t) • L + t • L') x ∈ V i} with hbad
  have hfin : bad.Finite := finite_iUnion fun i => finite_setOf_pencil_meets _ L L' (hL i)
  have hgood : ∀ {t}, t ∈ badᶜ → ∀ i x, ((1 - t) • L + t • L') x ∈ V i → x = 0 :=
    fun {t} ht i x hx => by_contra fun h => ht (mem_iUnion.2 ⟨i, x, h, hx⟩)
  have h0' : (0 : ℂ) ∈ badᶜ := fun h => by
    obtain ⟨i, x, hx0, hx⟩ := mem_iUnion.1 h
    exact hx0 (hL i x (by simpa using hx))
  have h1' : (1 : ℂ) ∈ badᶜ := fun h => by
    obtain ⟨i, x, hx0, hx⟩ := mem_iUnion.1 h
    exact hx0 (hL' i x (by simpa using hx))
  obtain ⟨p, hp⟩ := (hfin.countable.isPathConnected_compl_of_one_lt_rank (by
    rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat)).joinedIn 0 h0' 1 h1'
  let ℓ : unitInterval → (F →L[ℂ] E) := fun s => (1 - p s) • L + p s • L'
  have hℓ : Continuous ℓ := by fun_prop
  obtain ⟨C, hC⟩ := (isCompact_range hℓ).exists_bound_of_continuousOn continuous_norm.continuousOn
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hW 0 h0
  refine ⟨r / (|C| + 1), div_pos hr (by positivity), fun {M} _ e he c hc => ?_⟩
  let H : C(unitInterval × M, E) := ⟨fun q => ℓ q.1 (e q.2), by fun_prop⟩
  have hHW : ∀ q, H q ∈ W := fun q => hball <| mem_ball_zero_iff.2 <| by
    calc ‖ℓ q.1 (e q.2)‖ ≤ ‖ℓ q.1‖ * ‖e q.2‖ := (ℓ q.1).le_opNorm _
      _ ≤ (|C| + 1) * ‖e q.2‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have := hC _ (mem_range_self q.1)
          rw [norm_norm] at this
          linarith [le_abs_self C]
      _ < (|C| + 1) * (r / (|C| + 1)) := mul_lt_mul_of_pos_left (he q.2) (by positivity)
      _ = r := by field_simp
  have h := hT.value_eq_of_homotopy H hHW (A := {x | e x ≠ 0}) (fun x hx s hs => by
    obtain ⟨i, hi⟩ := hS _ (hHW (s, x)) hs
    exact hx (hgood (hp s) i _ hi)) hc
  have e0 : homotopySlice H 0 = (L : C(F, E)).comp e :=
    ContinuousMap.ext fun x => by simp [homotopySlice, H, ℓ]
  have e1 : homotopySlice H 1 = (L' : C(F, E)).comp e :=
    ContinuousMap.ext fun x => by simp [homotopySlice, H, ℓ]
  rw [e0, e1] at h
  exact h.symm

end StableMappingClass.Recon
