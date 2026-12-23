/-
The cellular cycles below a cell of regular cells.
-/
import Canon.Lemmas.Topology.RegularCells.BoundaryExact
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# The cycles below a cell

For an integral incidence of regular cells the cellular cycles in the top dimension of the boundary
of a cell are the multiples of the boundary of the cell, with values in any torsion-free group.

* `Topology.RegularCells.exists_eq_mul_incidence`: integral cycles.
* `Topology.RegularCells.exists_eq_smul_incidence`: cycles with values in a torsion-free group.
-/

open Metric Set

noncomputable section

namespace Topology.RegularCells

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C : Type*} [Fintype C] [DecidableEq C]
  {R : RegularCells X C} {ε : C → C → ℤ}

omit [T2Space X] [DecidableEq C] in
/-- The cells can be numbered by increasing dimension. -/
theorem exists_equiv_fin_monotone (R : RegularCells X C) :
    ∃ (n : ℕ) (e : C ≃ Fin n), ∀ a b, R.dim a < R.dim b → e a < e b := by
  let e₀ := Fintype.equivFin C
  let σ := Tuple.sort fun i => R.dim (e₀.symm i)
  refine ⟨_, e₀.trans σ.symm, fun a b hab => lt_of_not_ge fun hle => ?_⟩
  have h : R.dim (e₀.symm (σ (σ.symm (e₀ b)))) ≤ R.dim (e₀.symm (σ (σ.symm (e₀ a)))) :=
    Tuple.monotone_sort (fun i => R.dim (e₀.symm i)) hle
  simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at h
  omega

/-- **Integral cycles below a cell** are multiples of its boundary. -/
theorem exists_eq_mul_incidence (hε : R.IsIncidence ε) {c : C} (hc : R.dim c ≠ 0) (z : C → ℤ)
    (hz : ∀ f, z f ≠ 0 → R.dim f + 1 = R.dim c ∧ R.Below f c)
    (hcyc : ∀ g, ∑ f, ε g f * z f = 0) (hedge : R.dim c = 1 → ∑ f, z f = 0) :
    ∃ a, ∀ f, z f = a * ε f c := by
  classical
  obtain ⟨n, e, he⟩ := R.exists_equiv_fin_monotone
  obtain ⟨q, hq⟩ : ∃ q, R.dim c = q + 1 := ⟨R.dim c - 1, by omega⟩
  have hread : ∀ (w : C → ℤ), (∀ f, w f ≠ 0 → R.dim f = q) → ∀ (f : C) (s : Finset (Fin n)),
      R.fundamentalChain e ε q f s ≠ 0 →
        ∑ g, w g * R.fundamentalChain e ε q g s = w f * R.fundamentalChain e ε q f s := by
    intro w _ f s hs
    refine Finset.sum_eq_single f (fun g _ hg => ?_) (by simp)
    by_contra h
    obtain ⟨-, hfs, hfle, -⟩ := of_fundamentalChain_ne_zero hε he q f s hs
    obtain ⟨-, hgs, hgle, -⟩ := of_fundamentalChain_ne_zero hε he q g s (right_ne_zero_of_mul h)
    exact hg (e.injective (le_antisymm (hfle _ hgs) (hgle _ hfs)))
  have hflag : ∀ s, ∑ f, z f * R.fundamentalChain e ε q f s ≠ 0 →
      IsBoundaryFlag R e c (q + 1) s := by
    intro s h
    obtain ⟨f, -, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨-, -, -, h4, h5, h6⟩ :=
      of_fundamentalChain_ne_zero hε he q f s (right_ne_zero_of_mul hf)
    have hfc := (hz f (left_ne_zero_of_mul hf)).2
    refine ⟨h4, fun v hv => ?_, fun a ha b hb hne => ?_⟩
    · by_cases hvf : v = e f
      · rwa [hvf, e.symm_apply_apply]
      · exact (h6 v hv hvf).trans hfc
    · exact h5.2 _ (Finset.mem_map_of_mem e.symm.toEmbedding ha) _
        (Finset.mem_map_of_mem e.symm.toEmbedding hb) fun h => hne (e.symm.injective h)
  obtain ⟨a, ha⟩ := exists_eq_mul_boundaryChain hε he hq
      (fun s => ∑ f, z f * R.fundamentalChain e ε q f s) hflag fun t ht => by
    rw [flagBoundary_sum]
    rcases q with _ | q
    · refine (Finset.sum_congr rfl fun f _ => ?_).trans (hedge hq)
      obtain rfl : t = ∅ := Finset.card_eq_zero.1 ht.1
      rcases eq_or_ne (z f) 0 with hf | hf
      · simp [hf]
      · have hdim : R.dim f = 0 := by have := (hz f hf).1; omega
        rw [flagBoundary, Finset.sum_eq_single (e f)]
        · simp [fundamentalChain, hdim, flagSign, Finset.filter_singleton]
        · intro v _ hv
          simp [fundamentalChain, hv]
        · simp
    · rw [Finset.sum_congr rfl fun f _ =>
        congrArg (z f * ·) (flagBoundary_fundamentalChain hε he q f t ht.1)]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun g _ => ?_
      calc ∑ f, z f * (ε g f * R.fundamentalChain e ε q g t) =
          (∑ f, ε g f * z f) * R.fundamentalChain e ε q g t := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun f _ => by ring
        _ = 0 := by rw [hcyc, zero_mul]
  refine ⟨a, fun f => ?_⟩
  by_cases hf : R.dim f = q
  · obtain ⟨s, hs⟩ := exists_fundamentalChain_eq_unit hε he q f hf
    have hs0 : R.fundamentalChain e ε q f s ≠ 0 := fun h => by simp [h] at hs
    have h := ha s
    simp only [Finset.mul_sum, ← mul_assoc] at h
    have hdimz : ∀ g, z g ≠ 0 → R.dim g = q := fun g hg => by have := (hz g hg).1; omega
    have hdimε : ∀ g, a * ε g c ≠ 0 → R.dim g = q := fun g hg => by
      have := (hε.support g c (right_ne_zero_of_mul hg)).1; omega
    rw [hread z hdimz f s hs0, hread (fun g => a * ε g c) hdimε f s hs0] at h
    exact mul_right_cancel₀ hs0 h
  · have h1 : z f = 0 := by_contra fun h => hf (by have := (hz f h).1; omega)
    have h2 : ε f c = 0 := by_contra fun h => hf (by have := (hε.support f c h).1; omega)
    simp [h1, h2]

/-- **Cycles below a cell with values in a torsion-free group** are multiples of its boundary. -/
theorem exists_eq_smul_incidence {V : Type*} [AddCommGroup V] [IsAddTorsionFree V]
    (hε : R.IsIncidence ε) {c : C} (hc : R.dim c ≠ 0) (z : C → V)
    (hz : ∀ f, z f ≠ 0 → R.dim f + 1 = R.dim c ∧ R.Below f c)
    (hcyc : ∀ g, ∑ f, ε g f • z f = 0) (hedge : R.dim c = 1 → ∑ f, z f = 0) :
    ∃ K : V, ∀ f, z f = ε f c • K := by
  classical
  let G : Submodule ℤ V := Submodule.span ℤ (Set.range z)
  have : Module.Finite ℤ G := Module.Finite.span_of_finite ℤ (Set.finite_range z)
  let z' : C → G := fun f => ⟨z f, Submodule.subset_span (Set.mem_range_self f)⟩
  let b := Module.Free.chooseBasis ℤ G
  have hz' : ∀ f, z f = (z' f : V) := fun _ => rfl
  have key : ∀ i, ∃ a, ∀ f, b.repr (z' f) i = a * ε f c := fun i => by
    refine exists_eq_mul_incidence hε hc (fun f => b.repr (z' f) i) (fun f hf => hz f fun h => ?_)
      (fun g => ?_) fun h1 => ?_
    · exact hf (by simp [show z' f = 0 from Subtype.ext h])
    · have h : ∑ f, ε g f • z' f = 0 := Subtype.ext (by simpa [hz'] using hcyc g)
      have := congrArg (fun x => b.repr x i) h
      simpa using this
    · have h : ∑ f, z' f = 0 := Subtype.ext (by simpa [hz'] using hedge h1)
      have := congrArg (fun x => b.repr x i) h
      simpa using this
  choose a ha using key
  refine ⟨((∑ i, a i • b i : G) : V), fun f => ?_⟩
  rw [hz', ← b.sum_repr (z' f), ← Submodule.coe_smul]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ha, smul_smul, mul_comm]

end Topology.RegularCells
