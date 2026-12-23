/-
The homology with its action from isomorphisms in the degrees.
-/
import Canon.Lemmas.MonopoleFloer.Complex.AllDegrees
import Canon.Lemmas.MonopoleFloer.Levels.Chains

/-!
# The homology in all degrees with its action

Let a map represent isomorphisms of the homologies of two complexes in enough degrees, on the cycles
of bounded level.  Then the homologies in all degrees are isomorphic as modules over the polynomials
in the actions.

## Main results

* `MonopoleFloer.nonempty_polynomialHomology_equiv_of_cycles`: a map on some of the cycles.
* `MonopoleFloer.LevelComplex.IsHomologyEquiv.nonempty_polynomialHomology_equiv`: a map on the
  cycles of bounded level.
-/

open Finsupp HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis.PolynomialHomology
open scoped Polynomial

namespace MonopoleFloer

/-- A map which represents an isomorphism of the homologies on some of the cycles. -/
theorem nonempty_polynomialHomology_equiv_of_cycles {R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] {U δ : Module.End R M} {U' δ' : Module.End R N}
    (h : Commute U δ) (h' : Commute U' δ') {P : Submodule R M} (hP : P ≤ LinearMap.ker δ)
    (hU : ∀ x ∈ P, U x ∈ P) {T : M →ₗ[R] N} (hT : ∀ x ∈ P, δ' (T x) = 0)
    (hTU : ∀ x ∈ P, T (U x) - U' (T x) ∈ LinearMap.range δ')
    (hr : ∀ x ∈ P, T x ∈ LinearMap.range δ' ↔ x ∈ LinearMap.range δ)
    (h₁ : ∀ x, δ x = 0 → ∃ y ∈ P, y - x ∈ LinearMap.range δ)
    (h₂ : ∀ y, δ' y = 0 → ∃ x ∈ P, T x - y ∈ LinearMap.range δ') :
    Nonempty (polynomialHomology U δ ≃ₗ[R[X]] polynomialHomology U' δ') := by
  let V : Module.End R P := U.restrict hU
  have h0 : Commute V 0 := Commute.zero_right V
  obtain ⟨Φ, hΦ⟩ := exists_map h0 h P.subtype (fun x _ => hP x.2) (fun x => by simp)
    (fun x _ => by simp [V])
  obtain ⟨Ψ, hΨ⟩ := exists_map h0 h' (T ∘ₗ P.subtype) (fun x _ => hT x x.2) (fun x => by simp)
    (fun x _ => hTU x x.2)
  have hΦ' : Function.Surjective Φ := fun c => by
    obtain ⟨x, hx, rfl⟩ := exists_cycleClass_eq h c
    obtain ⟨y, hy, hyx⟩ := h₁ x hx
    exact ⟨cycleClass h0 ⟨y, hy⟩ rfl, (hΦ _ rfl).trans (cycleClass_eq h hyx)⟩
  have hΨ' : Function.Surjective Ψ := fun c => by
    obtain ⟨y, hy, rfl⟩ := exists_cycleClass_eq h' c
    obtain ⟨x, hx, hxy⟩ := h₂ y hy
    exact ⟨cycleClass h0 ⟨x, hx⟩ rfl, (hΨ _ rfl).trans (cycleClass_eq h' hxy)⟩
  have hker : LinearMap.ker Φ = LinearMap.ker Ψ := by
    ext c
    obtain ⟨x, hx, rfl⟩ := exists_cycleClass_eq h0 c
    rw [LinearMap.mem_ker, LinearMap.mem_ker, hΦ, hΨ]
    exact (cycleClass_eq_zero h).trans ((hr x x.2).symm.trans (cycleClass_eq_zero h').symm)
  have e := Φ.quotKerEquivOfSurjective hΦ'
  rw [hker] at e
  exact ⟨e.symm.trans (Ψ.quotKerEquivOfSurjective hΨ')⟩

namespace LevelComplex

variable {N : ℕ} {R : Type*} [CommRing R]

/-- The homogeneous parts of boundaries are boundaries. -/
private theorem mem_range_of_sum_mem {K : LevelComplex N R} {s : Finset (ZMod N)}
    {f : ZMod N → K.Generator →₀ R} (hf : ∀ j, f j ∈ supported R R {y | K.degree y = j})
    (h : ∑ j ∈ s, f j ∈ LinearMap.range K.differential) {j : ZMod N} (hj : j ∈ s) :
    f j ∈ LinearMap.range K.differential := by
  obtain ⟨z, hz⟩ := h
  refine ⟨z.filter fun y => K.degree y = j + 1, ?_⟩
  rw [differential_filter, add_sub_cancel_right, hz, filter_sum, Finset.sum_eq_single_of_mem j hj]
  · exact (filter_eq_self_iff _ _).2 fun y hy => hf j (mem_support_iff.2 hy)
  · exact fun i _ hij => (filter_eq_zero_iff _ _).2 fun y hy => by_contra fun h =>
      hij ((hf i (mem_support_iff.2 h)).symm.trans hy)

/-- **Equivalences of homologies in all degrees** give an isomorphism that commutes with the
actions. -/
theorem IsHomologyEquiv.nonempty_polynomialHomology_equiv {C K : LevelComplex N R} {S : Set ℤ}
    {a₁ a : ℝ} {T} (h : IsHomologyEquiv C K S a₁ a T) (ha : a₁ ≤ a)
    (hS : ∀ k : ℤ, ∃ j ∈ S, (j : ZMod N) = k ∧ j - 2 ∈ S ∧ j - 1 ∈ S ∧ j + 1 ∈ S)
    (hlev : ∀ x k l, C.level x k = C.level x l)
    (hU : ∀ (k : ℤ) b, ∀ x ∈ C.chainsBelow k b, C.action x ∈ C.chainsBelow (k - 2) b) :
    Nonempty (polynomialHomology C.action C.differential ≃ₗ[R[X]]
      polynomialHomology K.action K.differential) := by
  have hS' (j : ZMod N) : ∃ k ∈ S, (k : ZMod N) = j ∧ k - 2 ∈ S ∧ k - 1 ∈ S ∧ k + 1 ∈ S := by
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective j
    exact hS k
  choose m hm hmj hm₂ hm₁ hm' using hS'
  let B : Submodule R (C.Generator →₀ R) := supported R R {x | C.level x 0 ≤ a₁}
  let P := LinearMap.ker C.differential ⊓ B
  have hB (k : ℤ) : C.chainsBelow k a₁ ≤ B := supported_mono fun x hx => (hlev x 0 k).trans_le hx.2
  -- the parts of the chains
  let part {K : LevelComplex N R} (x : K.Generator →₀ R) (j : ZMod N) :=
    x.filter fun y => K.degree y = j
  have hsum {K : LevelComplex N R} (x : K.Generator →₀ R) :
      ∑ j ∈ x.support.image K.degree, part x j = x := sum_filter _ _
  have hcyc {K : LevelComplex N R} {x : K.Generator →₀ R} (hx : K.differential x = 0)
      (j : ZMod N) : part x j ∈ K.cycles (m j) := by
    refine ⟨?_, ?_⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker, differential_filter, hx, filter_zero]
    · have h := K.filter_mem_chains (m j) x
      rwa [hmj] at h
  have hP {x} (hx : x ∈ P) (j : ZMod N) : part x j ∈ C.chainsBelow (m j) a₁ := fun y hy => by
    refine ⟨(hcyc hx.1 j).2 hy, (hlev y _ 0).trans_le (hx.2 ?_)⟩
    rw [support_filter] at hy
    exact (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).1
  have hPa {x} (hx : x ∈ P) (j : ZMod N) : part x j ∈ C.chainsBelow (m j) a :=
    C.chainsBelow_mono _ ha (hP hx j)
  have hr {x} (hx : x ∈ P) (j : ZMod N) :=
    h.range_iff (hm j) (hm₁ j) (hm' j) (hP hx j) (hcyc hx.1 j).1
  refine nonempty_polynomialHomology_equiv_of_cycles (LinearMap.ext C.action_differential)
    (LinearMap.ext K.action_differential) (P := P) inf_le_left (T := T) (fun x hx => ⟨?_, ?_⟩)
    (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ⟨fun h1 => ?_, fun h1 => ?_⟩) (fun x hx => ?_)
    (fun y hy => ?_)
  · rw [SetLike.mem_coe, LinearMap.mem_ker, ← C.action_differential, LinearMap.mem_ker.1 hx.1,
      map_zero]
  · rw [← hsum x, map_sum]
    exact sum_mem fun j _ => hB _ (hU _ _ _ (hP hx j))
  · rw [← hsum x, map_sum, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← h.map_differential (hm j) (hm₁ j) (hPa hx j), (hcyc hx.1 j).1, map_zero]
  · rw [← hsum x, map_sum, map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine sum_mem fun j _ => ?_
    obtain ⟨y, -, hy⟩ := h.map_action (hm j) (hm₁ j) (hm₂ j) (hPa hx j) (hcyc hx.1 j).1
    exact ⟨y, hy.symm⟩
  · rw [← hsum x, map_sum] at h1
    rw [← hsum x]
    refine sum_mem fun j hj => (hr hx j).1 (mem_range_of_sum_mem (fun j => ?_) h1 hj)
    have h2 := h.mem_chains (hm j) (hPa hx j)
    rwa [chains, hmj] at h2
  · rw [← hsum x] at h1
    rw [← hsum x, map_sum]
    refine sum_mem fun j hj => (hr hx j).2 (mem_range_of_sum_mem (fun j => ?_) h1 hj)
    have h2 := (hcyc hx.1 j).2
    rwa [chains, hmj] at h2
  · choose y hy hy' using fun j => h.exists_below (hm j) (hm₁ j) (hm' j) (hcyc hx j)
    refine ⟨∑ j ∈ x.support.image C.degree, (part x j - C.differential (y j)), ⟨?_, ?_⟩, ?_⟩
    · exact sum_mem fun j _ => sub_mem (hcyc hx j).1 (C.differential_differential (y j))
    · exact sum_mem fun j _ => hB _ (hy' j)
    · rw [Finset.sum_sub_distrib, hsum, sub_sub_cancel_left]
      exact neg_mem (sum_mem fun j _ => LinearMap.mem_range_self _ _)
  · choose x hx hx' hx'' using fun j => h.exists_sub_eq (hm j) (hm₁ j) (hm' j) (hcyc hy j)
    refine ⟨∑ j ∈ y.support.image K.degree, x j, ⟨?_, ?_⟩, ?_⟩
    · exact sum_mem fun j _ => hx' j
    · exact sum_mem fun j _ => hB _ (hx j)
    · have h1 := sum_mem fun j (_ : j ∈ y.support.image K.degree) => hx'' j
      rwa [Finset.sum_sub_distrib, hsum, ← map_sum] at h1

end LevelComplex

end MonopoleFloer
