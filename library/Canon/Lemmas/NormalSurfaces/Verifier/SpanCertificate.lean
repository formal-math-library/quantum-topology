/-
Certificates that a linear form vanishes wherever given forms vanish.
-/
import Canon.Lemmas.NormalSurfaces.Verifier.ListTests
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Linear combinations modulo a prime as certificates

A linear form on `N` variables modulo `p` vanishes wherever `R` given forms vanish exactly when it
is a combination of them.  The list of the factors of a combination is a certificate that is
checked in polynomial time.

## Main definitions and results

* `NormalSurfaces.isCombination`: the check, computed in polynomial time by
  `NormalSurfaces.polyTime_isCombination`.
* `NormalSurfaces.sum_mul_eq_zero_of_isCombination`: a certified form vanishes.
* `NormalSurfaces.exists_isCombination`: a form that vanishes has a certificate.

This file contains lemmas and auxiliary definitions only.
-/

namespace NormalSurfaces

open Complexity Complexity.PCode NormalSurface

/-- The list `f` of `R` factors combines the forms `rel r` to the form `tgt` modulo `p` on `N`
variables. -/
def isCombination (p N R : ℕ) (rel : ℕ → ℕ → ℕ) (tgt : ℕ → ℕ) (f : List ℕ) : Bool :=
  allBelow N fun k => sumBelow R (fun r => f.getD r 0 * rel r k) % p == tgt k % p

variable {p N R : ℕ} {rel : ℕ → ℕ → ℕ} {tgt : ℕ → ℕ} {f : List ℕ}

/-- A certified form vanishes on the vectors on which the given forms vanish. -/
theorem sum_mul_eq_zero_of_isCombination (h : isCombination p N R rel tgt f = true)
    (v : ℕ → ZMod p) (hv : ∀ r < R, ∑ k ∈ Finset.range N, (rel r k : ZMod p) * v k = 0) :
    ∑ k ∈ Finset.range N, (tgt k : ZMod p) * v k = 0 := by
  rw [isCombination, allBelow_iff] at h
  calc ∑ k ∈ Finset.range N, (tgt k : ZMod p) * v k
      = ∑ k ∈ Finset.range N, ∑ r ∈ Finset.range R,
          (f.getD r 0 : ZMod p) * ((rel r k : ZMod p) * v k) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [← (ZMod.natCast_eq_natCast_iff' _ _ p).2
          (beq_iff_eq.1 (h k (Finset.mem_range.1 hk))), sumBelow_eq, Nat.cast_sum, Finset.sum_mul]
        simp only [Nat.cast_mul, mul_assoc]
    _ = ∑ r ∈ Finset.range R, (f.getD r 0 : ZMod p) *
          ∑ k ∈ Finset.range N, (rel r k : ZMod p) * v k := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ = 0 := Finset.sum_eq_zero fun r hr => by rw [hv r (Finset.mem_range.1 hr), mul_zero]

/-- A form that vanishes on the vectors on which the given forms vanish has a certificate modulo a
prime. -/
theorem exists_isCombination [Fact p.Prime]
    (h : ∀ v : ℕ → ZMod p, (∀ r < R, ∑ k ∈ Finset.range N, (rel r k : ZMod p) * v k = 0) →
      ∑ k ∈ Finset.range N, (tgt k : ZMod p) * v k = 0) :
    ∃ f : List ℕ, f.length = R ∧ (∀ x ∈ f, x < p) ∧ isCombination p N R rel tgt f = true := by
  classical
  let row : Fin R → Fin N → ZMod p := fun r k => (rel r k : ZMod p)
  let T : Fin N → ZMod p := fun k => (tgt k : ZMod p)
  have hsum : ∀ (φ : Module.Dual (ZMod p) (Fin N → ZMod p)) (g : Fin N → ZMod p),
      φ g = ∑ k, g k * φ (Pi.single k 1) := fun φ g => by
    conv_lhs => rw [pi_eq_sum_univ' g, map_sum]
    simp
  have hT : T ∈ Submodule.span (ZMod p) (Set.range row) := by
    rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
    intro φ hφ
    rw [Submodule.mem_dualAnnihilator] at hφ
    let v : ℕ → ZMod p := fun k => if hk : k < N then φ (Pi.single ⟨k, hk⟩ 1) else 0
    have hv : ∀ g : ℕ → ℕ, ∑ k ∈ Finset.range N, (g k : ZMod p) * v k =
        φ fun k : Fin N => (g k : ZMod p) := fun g => by
      rw [hsum, Finset.sum_range]
      simp [v]
    refine (hv tgt).symm.trans (h v fun r hr => ?_)
    rw [hv]
    exact hφ _ (Submodule.subset_span ⟨⟨r, hr⟩, rfl⟩)
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod p)).1 hT
  refine ⟨List.ofFn fun r => (a r).val, by simp, fun x hx => ?_, ?_⟩
  · obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hx
    exact ZMod.val_lt _
  · rw [isCombination, allBelow_iff_forall_fin]
    intro k
    rw [beq_iff_eq, ← ZMod.natCast_eq_natCast_iff', sumBelow_eq, Finset.sum_range, Nat.cast_sum]
    refine Eq.trans ?_ (congrFun ha k)
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    simp [row]

/-- The check of a combination is computed in polynomial time. -/
theorem polyTime_isCombination {α : Type} [PCode α] (p : ℕ) {N R : α → ℕ}
    {rel : α → ℕ → ℕ → ℕ} {tgt : α → ℕ → ℕ} {f : α → List ℕ}
    (hN : PolyTime fun x => List.replicate (N x) ())
    (hR : PolyTime fun x => List.replicate (R x) ())
    (hrel : PolyTime fun q : (α × ℕ) × ℕ => rel q.1.1 q.2 q.1.2)
    (htgt : PolyTime fun q : α × ℕ => tgt q.1 q.2) (hf : PolyTime f) :
    PolyTime fun x => isCombination p (N x) (R x) (rel x) (tgt x) (f x) := by
  have hf' : PolyTime fun q : (α × ℕ) × ℕ => f q.1.1 :=
    hf.comp (PolyTime.fst'.comp PolyTime.fst')
  have hterm := (polyTime_getD_nat (d := 0) hf' PolyTime.snd').mul hrel
  exact polyTime_allBelow hN (polyTime_natBeq
    ((polyTime_sumBelow (hR.comp PolyTime.fst') hterm).natMod (polyTime_const p))
    (htgt.natMod (polyTime_const p)))

end NormalSurfaces
