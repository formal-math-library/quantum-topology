/-
Expansions at a point of functions that depend on parameters.
-/
import Canon.Lemmas.TopologicalRecursion.ResidueCalculus
import Mathlib.Algebra.Algebra.Operations

/-!
# Expansions with parameters

A function `F z p` of a complex number `z` near `c` and of a parameter `p` has an expansion with
coefficients in a space `V` of functions of `p` when, up to every power of `z - c`, it is a finite
sum of functions meromorphic at `c` times elements of `V`.  Its residue at `c` is then in `V`.

## Main definition

* `Supplements.RamifiedRoot.HasExpansion A V c F`: the function `F` has an expansion.

## Main results

* `Supplements.RamifiedRoot.HasExpansion.mul`: products of such functions.
* `Supplements.RamifiedRoot.HasExpansion.exists_residue_eq`: their residues.
-/

noncomputable section

open Filter TopologicalRecursion
open scoped Topology

namespace Supplements.RamifiedRoot

variable {P : Type*} {A : Set P} {V W : Submodule ℂ (P → ℂ)} {c : ℂ} {F G : ℂ → P → ℂ}

/-- Up to every power of `z - c` the function `F z p`, for `p` in `A`, is a finite sum of functions
meromorphic at `c` times elements of `V`. -/
def HasExpansion (A : Set P) (V : Submodule ℂ (P → ℂ)) (c : ℂ) (F : ℂ → P → ℂ) : Prop :=
  ∀ N : ℕ, ∃ (n : ℕ) (f : Fin n → ℂ → ℂ) (v : Fin n → P → ℂ), (∀ j, MeromorphicAt (f j) c) ∧
    (∀ j, v j ∈ V) ∧ ∀ p ∈ A, ∃ r : ℂ → ℂ, AnalyticAt ℂ r c ∧
      ∀ᶠ z in 𝓝[≠] c, F z p = ∑ j, f j z * v j p + (z - c) ^ N * r z

namespace HasExpansion

/-- Only the values near `c`, away from `c`, at the parameters in `A` matter. -/
theorem congr (hF : HasExpansion A V c F) (h : ∀ p ∈ A, ∀ᶠ z in 𝓝[≠] c, G z p = F z p) :
    HasExpansion A V c G := fun N => by
  obtain ⟨n, f, v, hf, hv, hr⟩ := hF N
  refine ⟨n, f, v, hf, hv, fun p hp => ?_⟩
  obtain ⟨r, hr, h1⟩ := hr p hp
  exact ⟨r, hr, by filter_upwards [h1, h p hp] with z h2 h3; rw [h3, h2]⟩

/-- The coefficients may be taken in a larger space. -/
theorem mono (hF : HasExpansion A V c F) (h : V ≤ W) : HasExpansion A W c F := fun N => by
  obtain ⟨n, f, v, hf, hv, hr⟩ := hF N
  exact ⟨n, f, v, hf, fun j => h (hv j), hr⟩

/-- A function meromorphic at `c` times an element of `V`. -/
theorem of_meromorphicAt {f : ℂ → ℂ} {v : P → ℂ} (hf : MeromorphicAt f c) (hv : v ∈ V) :
    HasExpansion A V c fun z p => f z * v p := fun _ =>
  ⟨1, fun _ => f, fun _ => v, fun _ => hf, fun _ => hv, fun _ _ => ⟨0, analyticAt_const,
    .of_forall fun z => by simp⟩⟩

/-- Zero. -/
theorem zero : HasExpansion A V c fun _ _ => 0 :=
  (of_meromorphicAt (.const 0 c) V.zero_mem).congr fun _ _ => .of_forall fun _ => by simp

/-- Sums. -/
theorem add (hF : HasExpansion A V c F) (hG : HasExpansion A V c G) :
    HasExpansion A V c fun z p => F z p + G z p := fun N => by
  obtain ⟨m, f, v, hf, hv, hr⟩ := hF N
  obtain ⟨n, g, w, hg, hw, hs⟩ := hG N
  refine ⟨m + n, Fin.append f g, Fin.append v w,
    Fin.addCases (by simpa using hf) (by simpa using hg),
    Fin.addCases (by simpa using hv) (by simpa using hw), fun p hp => ?_⟩
  obtain ⟨r, hr, h1⟩ := hr p hp
  obtain ⟨s, hs, h2⟩ := hs p hp
  refine ⟨fun z => r z + s z, hr.fun_add hs, ?_⟩
  filter_upwards [h1, h2] with z h3 h4
  rw [h3, h4, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  ring

/-- Finite sums. -/
theorem sum {κ : Type*} (s : Finset κ) {F : κ → ℂ → P → ℂ}
    (h : ∀ k ∈ s, HasExpansion A V c (F k)) : HasExpansion A V c fun z p => ∑ k ∈ s, F k z p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert k s hk ih =>
    simpa [Finset.sum_insert hk] using
      (h k (Finset.mem_insert_self k s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The order of the pole is bounded. -/
theorem exists_pole_bound (hF : HasExpansion A V c F) : ∃ m : ℕ, ∀ p ∈ A, ∃ r : ℂ → ℂ,
    AnalyticAt ℂ r c ∧ ∀ᶠ z in 𝓝[≠] c, (z - c) ^ m * F z p = r z := by
  obtain ⟨n, f, v, hf, -, hr⟩ := hF 0
  choose k hk using hf
  refine ⟨∑ j, k j, fun p hp => ?_⟩
  obtain ⟨r, hr, h1⟩ := hr p hp
  refine ⟨fun z => ∑ j, (z - c) ^ (∑ i ∈ Finset.univ.erase j, k i) * ((z - c) ^ k j • f j z) *
    v j p + (z - c) ^ (∑ j, k j) * r z, (Finset.analyticAt_fun_sum _ fun j _ =>
      ((by fun_prop : AnalyticAt ℂ _ c).fun_mul (hk j)).fun_mul analyticAt_const).fun_add
        ((by fun_prop : AnalyticAt ℂ _ c).fun_mul hr), ?_⟩
  filter_upwards [h1] with z h2
  rw [h2, pow_zero, one_mul, mul_add, Finset.mul_sum]
  refine congrArg (· + _) (Finset.sum_congr rfl fun j _ => ?_)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), pow_add, smul_eq_mul]
  ring

/-- Products. -/
theorem mul (hF : HasExpansion A V c F) (hG : HasExpansion A W c G) :
    HasExpansion A (V * W) c fun z p => F z p * G z p := fun N => by
  obtain ⟨k, hk⟩ := hF.exists_pole_bound
  obtain ⟨l, hl⟩ := hG.exists_pole_bound
  obtain ⟨m, f, v, hf, hv, hr⟩ := hF (N + l)
  obtain ⟨n, g, w, hg, hw, hs⟩ := hG (N + k)
  refine ⟨m * n, fun j => fun z => f (finProdFinEquiv.symm j).1 z * g (finProdFinEquiv.symm j).2 z,
    fun j => v (finProdFinEquiv.symm j).1 * w (finProdFinEquiv.symm j).2,
    fun j => (hf _).fun_mul (hg _), fun j => Submodule.mul_mem_mul (hv _) (hw _), fun p hp => ?_⟩
  obtain ⟨r, hr, h1⟩ := hr p hp
  obtain ⟨s, hs, h2⟩ := hs p hp
  obtain ⟨t, ht, h3⟩ := hk p hp
  obtain ⟨u, hu, h4⟩ := hl p hp
  refine ⟨fun z => r z * u z + t z * s z - (z - c) ^ (N + k + l) * r z * s z,
    ((hr.fun_mul hu).fun_add (ht.fun_mul hs)).fun_sub
      (((by fun_prop : AnalyticAt ℂ _ c).fun_mul hr).fun_mul hs), ?_⟩
  filter_upwards [h1, h2, h3, h4] with z h5 h6 h7 h8
  have h9 : ∑ j : Fin (m * n), f (finProdFinEquiv.symm j).1 z * g (finProdFinEquiv.symm j).2 z *
      (v (finProdFinEquiv.symm j).1 * w (finProdFinEquiv.symm j).2) p =
        (∑ i, f i z * v i p) * ∑ j, g j z * w j p := by
    rw [finProdFinEquiv.symm.sum_comp
      (fun x : Fin m × Fin n => f x.1 z * g x.2 z * (v x.1 * w x.2) p),
      Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.mul_apply]
    ring
  rw [h9, ← h7, ← h8, eq_sub_of_add_eq h5.symm, eq_sub_of_add_eq h6.symm, pow_add, pow_add, pow_add]
  ring

/-- A factor that does not depend on the parameters. -/
theorem mul_meromorphicAt {f : ℂ → ℂ} (hF : HasExpansion A V c F) (hf : MeromorphicAt f c) :
    HasExpansion A V c fun z p => f z * F z p :=
  ((hF.mul (of_meromorphicAt hf (v := 1) (Submodule.one_le.1 le_rfl))).mono (mul_one V).le).congr
    fun p _ => .of_forall fun z => by simp [mul_comm]

/-- **Residues**: the residue of a function with an expansion is in the space of coefficients. -/
theorem exists_residue_eq (hF : HasExpansion A V c F) :
    ∃ v ∈ V, ∀ p ∈ A, residue (fun z => F z p) c = v p := by
  obtain ⟨n, f, v, hf, hv, hr⟩ := hF 0
  refine ⟨∑ j, residue (f j) c • v j, V.sum_mem fun j _ => V.smul_mem _ (hv j), fun p hp => ?_⟩
  obtain ⟨r, hr, h1⟩ := hr p hp
  have h2 : (fun z => F z p) =ᶠ[𝓝[≠] c] fun z => ∑ j, f j z * v j p + r z := by
    filter_upwards [h1] with z h2
    rw [h2, pow_zero, one_mul]
  have h3 : ∀ j, MeromorphicAt (fun z => f j z * v j p) c := fun j => (hf j).fun_mul (.const _ c)
  rw [residue_congr h2, residue_add (MeromorphicAt.fun_sum fun j _ => h3 j) hr.meromorphicAt,
    residue_sum _ fun j _ => h3 j, residue_eq_zero_of_analyticAt hr, add_zero, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => residue_mul_const (hf j) _

end HasExpansion

end Supplements.RamifiedRoot
