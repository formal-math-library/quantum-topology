import Mathlib.Algebra.Module.BigOperators
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Linear maps detecting a filtration

A graded family of linear maps which detects the even steps of a filtration, with nothing new at
the odd steps, is universal among the linear maps that vanish on a step. Detection follows when a
map from the values back to the graded piece inverts the leading values up to a scalar.

## Main results

* `Canon.mem_of_leadingValue`: detection from leading values.
* `Canon.exists_eq_comp_sum_of_detecting`: universality.
-/

namespace Canon

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- If `Z` has values `c • γ i` at generators `g i` modulo `F` and `Ψ` carries `γ i` to the class
of `g i`, then only elements of `F` have value zero. -/
theorem mem_of_leadingValue {ι : Type*} {F : Submodule K V} {Z : V →ₗ[K] W}
    (hF : F ≤ LinearMap.ker Z) (Ψ : W →ₗ[K] V ⧸ F) {g : ι → V} {γ : ι → W} {c : K} (hc : c ≠ 0)
    (hg : ∀ i, Z (g i) = c • γ i) (hΨ : ∀ i, Ψ (γ i) = F.mkQ (g i)) {x : V}
    (hx : x ∈ Submodule.span K (Set.range g) ⊔ F) (h0 : Z x = 0) : x ∈ F := by
  obtain ⟨y, hy, r, hr, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨a, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hy
  refine F.add_mem ((Submodule.Quotient.mk_eq_zero F).1 ?_) hr
  have h : c • a.sum (fun i b => b • γ i) = 0 := by
    rw [← h0, map_add, LinearMap.mem_ker.1 (hF hr), add_zero, map_finsuppSum, Finsupp.smul_sum]
    exact Finsupp.sum_congr fun i _ => by rw [map_smul, hg, smul_comm]
  have h' := congrArg Ψ ((smul_eq_zero.1 h).resolve_left hc)
  simp only [map_finsuppSum, map_zero, map_smul, hΨ] at h'
  exact (map_finsuppSum F.mkQ _ _).trans
    ((Finsupp.sum_congr fun i _ => map_smul F.mkQ _ _).trans h')

/-- A linear map vanishing at the step `d + 1` of a filtration factors through the parts up to
`d / 2` of a graded family detecting the even steps. -/
theorem exists_eq_comp_sum_of_detecting {A : Type*} [AddCommGroup A] [Module K A]
    (F : ℕ → Submodule K V) (Z : ℕ → V →ₗ[K] W) (π : ℕ → W →ₗ[K] W)
    (hπ : ∀ j k x, π k (Z j x) = if j = k then Z j x else 0) (h0 : F 0 = ⊤)
    (hodd : ∀ n, F (2 * n + 1) ≤ F (2 * n + 2))
    (hlead : ∀ n, ∀ x ∈ F (2 * n), Z n x = 0 → x ∈ F (2 * n + 1)) {d : ℕ} (v : V →ₗ[K] A)
    (hv : F (d + 1) ≤ LinearMap.ker v) :
    ∃ f : W →ₗ[K] A, v = f ∘ₗ ∑ j ∈ Finset.range (d / 2 + 1), Z j := by
  set L := ∑ j ∈ Finset.range (d / 2 + 1), Z j
  have hker : LinearMap.ker L ≤ LinearMap.ker v := fun x hx => hv <| by
    have hZ : ∀ n ≤ d / 2, Z n x = 0 := fun n hn => by
      have := congrArg (π n) (LinearMap.mem_ker.1 hx)
      simp only [L, LinearMap.coe_sum, Finset.sum_apply, map_sum, hπ, map_zero,
        Finset.sum_ite_eq', Finset.mem_range] at this
      rwa [if_pos (by omega)] at this
    have hmem : ∀ n ≤ d / 2, x ∈ F (2 * n) := by
      intro n
      induction n with
      | zero => exact fun _ => by simp [h0]
      | succ n ih => exact fun hn => hodd n (hlead n x (ih (by omega)) (hZ n (by omega)))
    have := hlead _ x (hmem _ le_rfl) (hZ _ le_rfl)
    rcases Nat.even_or_odd d with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rwa [show (m + m) / 2 = m by omega, two_mul] at this
    · rw [show (2 * m + 1) / 2 = m by omega] at this
      exact hodd m this
  obtain ⟨f, hf⟩ :=
    ((Submodule.liftQ _ v hker) ∘ₗ L.quotKerEquivRange.symm.toLinearMap).exists_extend
  refine ⟨f, LinearMap.ext fun x => ?_⟩
  have := LinearMap.congr_fun hf (L.quotKerEquivRange (Submodule.Quotient.mk x))
  simpa using this.symm

end Canon
