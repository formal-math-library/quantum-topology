/-
The bundle of homomorphisms between two bundles on a projective scheme.
-/
import Canon.Lemmas.StatementNotions.GenusOne.ChartFamily
import Canon.Lemmas.StatementNotions.GenusOne.ChartRing
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Homomorphisms of bundles on charts

Two bundles on a projective scheme with the homogeneous coordinates `x i` are given by their
sections on the charts `x i ≠ 0`, which are lattices over the functions there.  If the first ones
are finitely generated, then the maps that bring them into the second ones are a bundle, and its
sections on the common part of some charts are the homomorphisms there.

## Main results

* `StatementNotions.GenusOne.IsChartFamily.homLattice`: the bundle of homomorphisms.
* `StatementNotions.GenusOne.IsChartFamily.mem_sections_homLattice_iff`: its sections.
-/

universe u

namespace StatementNotions.GenusOne

variable {R K : Type u} [CommRing R] [Field K] [Algebra R K] {ι : Type} {x : ι → K}
  {V W : Type u} [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
  [AddCommGroup W] [Module R W] [Module K W] [IsScalarTower R K W]

omit [Module R V] [IsScalarTower R K V] [Module R W] [IsScalarTower R K W] in
/-- One power brings the images of a finitely generated lattice into another one. -/
private theorem exists_forall_pow_smul_mem {A : Subalgebra R K} {Q : Submodule A V} (hQ : Q.FG)
    {P : Submodule A W} {f : K} (hf : ∀ w ∈ P, f • w ∈ P) {φ : V →ₗ[K] W}
    (h : ∀ v ∈ Q, ∃ k : ℕ, f ^ k • φ v ∈ P) : ∃ k : ℕ, ∀ v ∈ Q, f ^ k • φ v ∈ P := by
  obtain ⟨s, rfl⟩ := hQ
  choose! k hk using fun v (hv : v ∈ s) => h v (Submodule.subset_span hv)
  have hf' (n : ℕ) : ∀ w ∈ P, f ^ n • w ∈ P := by
    intro w hw
    induction n with
    | zero => rwa [pow_zero, one_smul]
    | succ n ih =>
      rw [pow_succ', mul_smul]
      exact hf _ ih
  refine ⟨s.sup k, fun v hv => ?_⟩
  induction hv using Submodule.span_induction with
  | mem v hv =>
    rw [← Nat.sub_add_cancel (Finset.le_sup (f := k) hv), pow_add, mul_smul]
    exact hf' _ _ (hk v hv)
  | zero =>
    rw [map_zero, smul_zero]
    exact zero_mem _
  | add v w _ _ hv hw =>
    rw [map_add, smul_add]
    exact add_mem hv hw
  | smul a v _ hv =>
    have h : φ (a • v) = a • φ v := φ.map_smul (a : K) v
    rw [h, smul_comm]
    exact P.smul_mem a hv

variable {C : ∀ i, Submodule (chartRing R x i) V} {C' : ∀ i, Submodule (chartRing R x i) W}

/-- The homomorphisms between two bundles are a bundle. -/
theorem IsChartFamily.homLattice (hC : IsChartFamily x fun i => (C i).restrictScalars R)
    (hfg : ∀ i, (C i).FG) (hC' : IsChartFamily x fun i => (C' i).restrictScalars R) :
    IsChartFamily x fun i =>
      homLattice K ((C i).restrictScalars R) ((C' i).restrictScalars R) where
  ne_zero := hC.ne_zero
  smul_mem i j _ hφ v hv := hC'.smul_mem i j _ (hφ v hv)
  exists_smul_mem i j φ hφ := by
    refine exists_forall_pow_smul_mem (hfg j) (hC'.smul_mem j i) fun v hv => ?_
    obtain ⟨k, hk⟩ := hC.exists_smul_mem j i v hv
    obtain ⟨l, hl⟩ := hC'.exists_smul_mem i j _ (hφ _ hk)
    refine ⟨l, ?_⟩
    have h := hC'.pow_div_smul_mem (Submodule.subset_span ⟨i, rfl⟩) j k hl
    rw [map_smul, smul_comm (_ ^ l), smul_smul, ← mul_pow, div_mul_div_cancel₀ (hC.ne_zero j),
      div_self (hC.ne_zero i), one_pow, one_smul] at h
    exact h

variable [Finite ι]

/-- The sections of the bundle of homomorphisms on the common part of some charts. -/
theorem IsChartFamily.mem_sections_homLattice_iff
    (hC : IsChartFamily x fun i => (C i).restrictScalars R) (hfg : ∀ i, (C i).FG)
    (hC' : IsChartFamily x fun i => (C' i).restrictScalars R) {t : Finset ι} (ht : t.Nonempty)
    {φ : V →ₗ[K] W} :
    φ ∈ sections x (fun i =>
        GenusOne.homLattice K ((C i).restrictScalars R) ((C' i).restrictScalars R)) x t ↔
      ∀ v ∈ sections x (fun i => (C i).restrictScalars R) x t,
        φ v ∈ sections x (fun i => (C' i).restrictScalars R) x t := by
  let : LinearOrder ι := .lift' _ (Finite.equivFin ι).injective
  have hx (b : ι) : x b ∈ Submodule.span R (Set.range x) := Submodule.subset_span ⟨b, rfl⟩
  rw [(hC.homLattice hfg hC').mem_sections_iff hx]
  simp only [hC.mem_sections_iff hx, hC'.mem_sections_iff hx]
  refine ⟨fun h v hv i => ?_, fun h i => ?_⟩
  · obtain ⟨k, hk⟩ := h i
    obtain ⟨l, hl⟩ := hv i
    refine ⟨k + l, ?_⟩
    have h := hk _ hl
    rwa [LinearMap.smul_apply, map_smul, smul_smul, ← pow_add] at h
  · obtain ⟨b, hb⟩ := ht
    refine exists_forall_pow_smul_mem (hfg i) (fun w hw => ?_) fun v hv => ?_
    · have h := hC'.prod_smul_mem hx t i 1 hw
      rwa [pow_one] at h
    obtain ⟨k, hk⟩ := hC.exists_smul_mem i b v hv
    obtain ⟨l, hl⟩ := h _ (fun j => by
      obtain ⟨l, hl⟩ := hC.exists_smul_mem b j _ hk
      refine ⟨l, ?_⟩
      rw [← Finset.prod_erase_mul t _ hb, mul_pow, mul_smul]
      exact hC.prod_smul_mem hx _ j l hl) i
    refine ⟨l, ?_⟩
    have h := hC'.pow_div_smul_mem (hx b) i k hl
    rw [map_smul, smul_comm (_ ^ l), smul_smul, ← mul_pow, div_mul_div_cancel₀ (hC.ne_zero i),
      div_self (hC.ne_zero b), one_pow, one_smul] at h
    exact h

end StatementNotions.GenusOne
