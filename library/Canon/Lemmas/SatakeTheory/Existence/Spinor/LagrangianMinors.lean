import Canon.Lemmas.SatakeTheory.Existence.Spinor.LagrangianMoves
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Localization.Module

/-!
# The minors of the position of two Lagrangian submodules

Two Lagrangian submodules that differ by vectors of finite rank have, at every prime ideal, a minor
of their position outside the prime: one exchanges the vectors of a dual system on which the second
submodule has independent pairings with their partners.

## Main results

* `SatakeTheory.exists_det_ne_zero_of_linearIndependent`: points where independent functions have a
  determinant other than zero.
* `SatakeTheory.exists_det_notMem`: the minor outside a prime ideal.
-/

open CliffordAlgebra QuadraticMap

namespace SatakeTheory

/-- Linearly independent functions have a determinant other than zero at some points. -/
theorem exists_det_ne_zero_of_linearIndependent {K S : Type*} [Field K] {n : ℕ} {g : Fin n → S → K}
    (hg : LinearIndependent K g) : ∃ l : Fin n → S, (Matrix.of fun a i => g i (l a)).det ≠ 0 := by
  let T : Set (Fin n → K) := Set.range fun l i => g i l
  have hT : Submodule.span K T = ⊤ := by
    by_contra h
    obtain ⟨φ, hφ, hφ'⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
    refine hφ ((Pi.basisFun K (Fin n)).ext fun i => ?_)
    refine Fintype.linearIndependent_iff.1 hg (fun i => φ (Pi.basisFun K _ i))
      (funext fun l => ?_) i
    have : φ (fun i => g i l) = 0 := hφ' (Submodule.subset_span ⟨l, rfl⟩)
    rw [← (Pi.basisFun K (Fin n)).sum_repr fun i => g i l, map_sum] at this
    simpa [mul_comm] using this
  obtain ⟨v, hv, -, hv'⟩ := Submodule.exists_fun_fin_finrank_span_eq K T
  have hn : n = Module.finrank K (Submodule.span K T) := by
    rw [hT, finrank_top, Module.finrank_fin_fun]
  choose l hl using hv
  have hl' : (Matrix.of fun a i => g i (l (Fin.cast hn a))).row = v ∘ Fin.cast hn :=
    funext fun i => hl _
  refine ⟨fun i => l (Fin.cast hn i), ((Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.linearIndependent_rows_iff_isUnit.1 ?_)).ne_zero⟩
  rw [hl']
  exact hv'.comp _ (Fin.cast_injective hn)

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {Q : QuadraticForm R V}
  {L₀ L₁ : Submodule R V}

/-- Half of the vectors of a dual system of one Lagrangian submodule, exchanged with their partners,
have independent pairings with another at a prime ideal. -/
theorem IsDualSystem.exists_det_notMem {n : ℕ} {e f : Fin n → V} (h : IsDualSystem Q L₀ e f)
    (h₀ : ∀ x ∈ L₀, Q x = 0) (h₁ : IsLagrangian Q L₁) (p : Ideal R) [p.IsPrime] :
    ∃ (J : Finset (Fin n)) (l : Fin n → V), (∀ a, l a ∈ L₁) ∧
      (Matrix.of fun a i => polar Q (l a) (if i ∈ J then e i else f i)).det ∉ p := by
  classical
  let K := p.ResidueField
  let g (v : V) (l : L₁) : K := algebraMap R K (polar Q l v)
  have hg (v : V) (l : L₁) : g v l = 0 ↔ polar Q l v ∈ p := Ideal.algebraMap_residueField_eq_zero
  obtain ⟨J, hJ, hJ'⟩ : ∃ J : Finset (Fin n), (∀ i, g (e i) ∈ Submodule.span K ((g ∘ e) '' J)) ∧
      LinearIndepOn K (g ∘ e) J := by
    obtain ⟨J, -, -, hJ, hJ'⟩ := exists_linearIndepOn_extension (v := g ∘ e)
      (linearIndepOn_empty K _) (Set.subset_univ ∅)
    exact ⟨J.toFinset, fun i => by simpa using hJ ⟨i, Set.mem_univ i, rfl⟩, by simpa using hJ'⟩
  suffices LinearIndependent K fun i => g (if i ∈ J then e i else f i) by
    obtain ⟨l, hl⟩ := exists_det_ne_zero_of_linearIndependent this
    refine ⟨J, fun i => l i, fun i => (l i).2, fun h' => hl ?_⟩
    rw [← Ideal.algebraMap_residueField_eq_zero, RingHom.map_det] at h'
    exact h'
  -- a relation comes from a vector that lies in the second submodule at the prime
  rw [← LinearIndependent.iff_fractionRing (R ⧸ p) K, Fintype.linearIndependent_iff]
  intro c hc
  obtain ⟨C, rfl⟩ : ∃ C : Fin n → R, (fun i => Ideal.Quotient.mk p (C i)) = c :=
    ⟨fun i => (c i).out, funext fun i => Ideal.Quotient.mk_out _⟩
  obtain ⟨l, hl, hvl⟩ := h₁.exists_sub_mem (p := p) (v := ∑ i, C i • if i ∈ J then e i else f i)
    fun l hl => by
      rw [polar_sum_smul_right, ← Ideal.algebraMap_residueField_eq_zero, map_sum]
      refine Eq.trans ?_ (congrFun hc ⟨l, hl⟩)
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => map_mul _ _ _
  have hle (j : Fin n) : (if j ∈ J then 0 else C j) - polar Q l (e j) ∈ p := by
    have hee (i : Fin n) : polar Q (e j) (e i) = 0 :=
      polar_eq_zero_of_isotropic h₀ (h.mem j) (h.mem i)
    have hp : polar Q (e j) ((∑ i, C i • if i ∈ J then e i else f i) - l) ∈ p :=
      Submodule.smul_induction_on hvl
        (fun r hr v _ => by rw [polar_smul_right]; exact p.mul_mem_right _ hr)
        fun x y hx hy => by rw [polar_add_right]; exact add_mem hx hy
    rw [polar_sub_right, polar_sum_smul_right, polar_comm Q _ l, Finset.sum_eq_single j] at hp
    · by_cases hj : j ∈ J <;> simpa [hj, hee, h.polar_eq] using hp
    · intro i _ hij
      by_cases hi : i ∈ J <;> simp [hi, hee, h.polar_eq, hij.symm]
    · simp
  have hle' (j : Fin n) : polar Q l (e j) ∈ p := by
    have : Submodule.span K ((g ∘ e) '' J) ≤ LinearMap.ker (LinearMap.proj ⟨l, hl⟩) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, hi, rfl⟩
      refine (hg _ _).2 ?_
      simpa [Finset.mem_coe.1 hi] using hle i
    exact (hg _ _).1 (this (hJ j))
  have hcJ (j : Fin n) (hj : j ∉ J) : Ideal.Quotient.mk p (C j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (by simpa [hj] using add_mem (hle j) (hle' j))
  intro i
  by_cases hi : i ∈ J
  · have hJR : LinearIndepOn (R ⧸ p) (g ∘ e) J :=
      (LinearIndependent.iff_fractionRing (R ⧸ p) K).2 hJ'
    refine linearIndepOn_finset_iff.1 hJR (fun i => Ideal.Quotient.mk p (C i)) ?_ i hi
    refine (Finset.sum_subset_zero_on_sdiff (Finset.subset_univ J) (fun i hi => ?_)
      fun i hi => ?_).trans hc
    · beta_reduce
      rw [hcJ i (Finset.mem_sdiff.1 hi).2, zero_smul]
    · rw [if_pos hi, Function.comp_apply]
  · exact hcJ i hi

/-- **The minors of the position of two Lagrangian submodules** that differ by vectors of finite
rank: at every prime ideal some minor is outside it, for dual systems that reach given vectors. -/
theorem exists_det_notMem (h₀ : IsLagrangian Q L₀) (h₁ : IsLagrangian Q L₁)
    (hF : ∃ F : Finset V, ∀ x ∈ L₀, (∀ y ∈ F, polar Q x y = 0) → x ∈ L₁) (p : Ideal R) [p.IsPrime]
    (F' : Finset V) :
    ∃ (n : ℕ) (e f : Fin n → V), IsDualSystem Q L₀ e f ∧ deepPart Q L₀ f ≤ L₁ ∧
      (∀ x ∈ F', x ∈ L₀ ⊔ Submodule.span R (Set.range f)) ∧
      ∃ (J : Finset (Fin n)) (l : Fin n → V), (∀ a, l a ∈ L₁) ∧
        (Matrix.of fun a i => polar Q (l a) (if i ∈ J then e i else f i)).det ∉ p := by
  classical
  obtain ⟨F, hF⟩ := hF
  obtain ⟨n, e, f, h, hf⟩ := h₀.exists_isDualSystem (F ∪ F')
  exact ⟨n, e, f, h, fun x hx => hF x hx.1 fun y hy =>
    polar_eq_zero_of_mem_deepPart h₀.isotropic hx (hf y (Finset.mem_union_left _ hy)),
    fun x hx => hf x (Finset.mem_union_right _ hx), h.exists_det_notMem h₀.isotropic h₁ p⟩

end SatakeTheory
