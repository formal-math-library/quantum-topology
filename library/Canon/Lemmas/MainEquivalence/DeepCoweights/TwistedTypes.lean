import Canon.Lemmas.MainEquivalence.DeepCoweights.CentralCoweights
import Canon.Lemmas.MainEquivalence.DeepCoweights.DeepSequence
import Canon.Lemmas.MainEquivalence.Reduced.HighestWeights
import Canon.MainEquivalence.DegreePart
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Types of bundles up to twists

A coweight that vanishes on some simple roots moves the bounds of a type of bundles. The degrees of
the moved type are those of the type, moved by the coweight. Up to such moves the types of a deep
sequence are finitely many.

## Main results

* `HopfAlgebra.CellDatum.sub_mem_degreeSet`
* `HopfAlgebra.CellDatum.exists_deepSequence`
-/

noncomputable section

universe u

open MainEquivalence

namespace HopfAlgebra.CellDatum

variable {k H Λ : Type u} {ι Y : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  [AddCommGroup Y] [Finite ι] {D : CellDatum k H ι Λ Y} {b : D.P.Base} {n : b.support → ℕ}
  (V : ∀ i : b.support, D.FundamentalRep b i (n i)) {r : ℕ} {χ : Fin r → Λ} {δ : ℕ}

/-- **Degrees of a type and of its twists.** -/
theorem sub_mem_degreeSet {g : ℕ} {J : Set b.support} {θ : b.support → ℤ} {d : Fin r → ℤ}
    (hθ : ∀ i, 0 ≤ ∑ j, weightMatrix V i j * θ j) {ν μ : Λ →+ ℤ}
    (hν : ∀ j ∉ J, ν (D.P.root j) = 0) (hμ : μ ∈ D.degreeSet V χ g J
      (fun i ↦ θ i + δ * ν ((V i).weight 0)) fun a ↦ d a + δ * ν (χ a)) :
    μ - δ • ν ∈ D.degreeSet V χ g J θ d := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hμ
  have h₂' i : (μ - δ • ν) ((V i).weight 0) ≤ θ i := by
    simpa [sub_le_iff_le_add] using h₂ i
  have h₃' j (hj : j ∈ J) : (μ - δ • ν) ((V j).weight 0) = θ j := by
    simpa [sub_eq_iff_eq_add] using h₃ j hj
  refine ⟨fun i hi ↦ ?_, h₂', h₃', fun a ↦ by simpa [sub_eq_iff_eq_add] using h₄ a⟩
  by_cases hJ : ⟨i, hi⟩ ∈ J
  · have h : (0 : ℚ) ≤ (μ - δ • ν) (D.P.root i) := by
      rw [eq_sum_weightMatrix V _ ⟨i, hi⟩]
      refine (hθ ⟨i, hi⟩).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      by_cases hj : ⟨i, hi⟩ = j
      · rw [← hj, h₃' _ hJ]
      · exact mul_le_mul_of_nonpos_left (by exact_mod_cast h₂' j) (weightMatrix_nonpos V hj)
    have h' : (0 : ℤ) ≤ (μ - δ • ν) (D.P.root i) := by exact_mod_cast h
    omega
  · simpa [hν _ hJ] using h₁ i hi

/-- Coweights that vanish on the roots and are dual to independent characters, up to a factor. -/
theorem exists_dual_characters [Module.Finite ℤ Λ] (b : D.P.Base) (hχ : ∀ x : Λ, ∃ N : ℕ, 0 < N ∧
      N • x ∈ AddSubgroup.closure (Set.range D.P.root ∪ Set.range χ))
    (hχ₀ : ∀ a i, D.P.coroot' i (χ a) = 0) (hχ₁ : LinearIndependent ℤ χ) :
    ∃ (M : ℕ) (g : Λ →ₗ[ℤ] Fin r → ℤ), 0 < M ∧ (∀ i, g (D.P.root i) = 0) ∧
      ∀ a, g (χ a) = M • Pi.single a 1 := by
  let f : D.P.rootSpan ℤ × (Fin r → ℤ) →ₗ[ℤ] Λ :=
    (Submodule.subtype _).coprod (Fintype.linearCombination ℤ χ)
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun ⟨y, c⟩ h ↦ ?_
    have h' : (y : Λ) + Fintype.linearCombination ℤ χ c = 0 := h
    have hχ₀' a i : D.P.toLinearMap (χ a) (D.P.coroot i) = 0 := hχ₀ a i
    have hy : (y : Λ) = 0 := b.eq_zero_of_forall_coroot'_eq_zero y.2 fun i hi ↦ by
      simpa [Fintype.linearCombination_apply, hχ₀'] using congrArg (D.P.coroot' i) h'
    rw [hy, zero_add] at h'
    exact Prod.ext (Subtype.ext hy)
      (hχ₁.fintypeLinearCombination_injective (h'.trans (map_zero _).symm))
  have hx (x : Λ) : ∃ N : ℕ, 0 < N ∧ N • x ∈ f.range := by
    obtain ⟨N, hN, h⟩ := hχ x
    refine ⟨N, hN, (AddSubgroup.closure_le f.range.toAddSubgroup).2 ?_ h⟩
    rintro _ (⟨i, rfl⟩ | ⟨a, rfl⟩)
    · exact ⟨(⟨_, Submodule.subset_span ⟨i, rfl⟩⟩, 0), by simp [f]⟩
    · exact ⟨(0, Pi.single a 1), by simp [f]⟩
  have : Finite (Λ ⧸ f.range) := Module.finite_of_fg_torsion _ fun x ↦ by
    obtain ⟨x, rfl⟩ := f.range.mkQ_surjective x
    obtain ⟨N, hN, h⟩ := hx x
    exact ⟨⟨N, mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hN.ne')⟩,
      (Submodule.Quotient.mk_eq_zero _).2 (by simpa using h)⟩
  have hM (x : Λ) : Nat.card (Λ ⧸ f.range) • x ∈ f.range :=
    (Submodule.Quotient.mk_eq_zero _).1 (card_nsmul_eq_zero' (x := f.range.mkQ x))
  let e := LinearEquiv.ofInjective f hf
  let g : Λ →ₗ[ℤ] Fin r → ℤ := LinearMap.snd ℤ _ _ ∘ₗ e.symm.toLinearMap ∘ₗ
    (Nat.card (Λ ⧸ f.range) • LinearMap.id).codRestrict f.range hM
  have hg {x : Λ} {p} (h : Nat.card (Λ ⧸ f.range) • x = f p) : g x = p.2 :=
    congrArg Prod.snd ((e.symm_apply_eq).2 (Subtype.ext h))
  refine ⟨Nat.card (Λ ⧸ f.range), g, Nat.card_pos, fun i ↦ ?_, fun a ↦ ?_⟩
  · exact hg (p := (Nat.card (Λ ⧸ f.range) • ⟨_, Submodule.subset_span ⟨i, rfl⟩⟩, 0)) (by simp [f])
  · exact hg (x := χ a) (p := Nat.card (Λ ⧸ f.range) • (0, Pi.single a 1)) (by
      rw [map_nsmul]
      simp [f])

/-- **Deep sequences with finitely many types up to twists.** -/
theorem exists_deepSequence [Module.Finite ℤ Λ] (hδ : 0 < δ)
    (hχ : ∀ x : Λ, ∃ N : ℕ, 0 < N ∧
      N • x ∈ AddSubgroup.closure (Set.range D.P.root ∪ Set.range χ))
    (hχ₀ : ∀ a i, D.P.coroot' i (χ a) = 0) (hχ₁ : LinearIndependent ℤ χ) (N : ℚ) :
    ∃ q : DeepSequence (weightMatrix V) N r, q.HasFiniteTypes V δ χ := by
  obtain ⟨M, g, hM, hg, hgχ⟩ := exists_dual_characters b hχ hχ₀ hχ₁
  choose y hy hy₁ hy₂ using fun l : b.support ↦ exists_coweight b l.2
  let p (l : b.support) : Λ →+ ℤ := (D.P.toLinearMap.flip (y l)).toAddMonoidHom
  have hp l (a : Fin r) : p l (χ a) = 0 := by
    refine (AddSubgroup.closure_le (D.P.toLinearMap (χ a)).toAddMonoidHom.ker).2 ?_ (hy l)
    rintro _ ⟨i, rfl⟩
    exact hχ₀ a i
  have hp₂ {l i : b.support} (h : i ≠ l) : p l (D.P.root i) = 0 :=
    hy₂ l i i.2 fun h' ↦ h (Subtype.ext h')
  have hw l i : ∑ j, weightMatrix V i j * ((δ * p l ((V j).weight 0) : ℤ) : ℚ) =
      δ * p l (D.P.root i) := by
    rw [eq_sum_weightMatrix V, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
  obtain ⟨q, F, hq⟩ := MainEquivalence.exists_deepSequence (A := weightMatrix V)
    (fun i j h ↦ weightMatrix_nonpos V h) (fun v h ↦ nonneg_of_weightMatrix V h) N
    (fun l i ↦ δ * p l ((V i).weight 0))
    (fun l i h ↦ (hw l i).trans (by simp [hp₂ h]))
    (fun l ↦ (show (0 : ℚ) < δ * p l (D.P.root l) by
      have := hy₁ l
      positivity).trans_eq (hw l l).symm) r (Nat.mul_pos hδ hM)
  have hgω i : g ((V i).weight 0) = 0 := by
    obtain ⟨N, hN, h⟩ := (V i).exists_nsmul_mem
    have h' := (AddSubgroup.closure_le g.toAddMonoidHom.ker).2 (by rintro _ ⟨i, rfl⟩; exact hg i) h
    exact (smul_eq_zero.1 ((map_nsmul g N _).symm.trans h')).resolve_left hN.ne'
  refine ⟨q, F, fun m hm ↦ ?_⟩
  obtain ⟨m₀, hF, hS, hJ, ⟨c, hc, hθ⟩, c', hd⟩ := hq m hm
  refine ⟨m₀, hF, hS, hJ, ∑ l, c l • p l + ∑ a, c' a • ((LinearMap.proj a).comp g).toAddMonoidHom,
    fun j hj ↦ ?_, fun j ↦ ?_, fun i ↦ ?_, fun a ↦ ?_⟩
  · have h l : c l * p l (D.P.root j) = 0 := by
      by_cases h : j = l
      · simp [← h, hc j hj]
      · simp [hp₂ h]
    simp [hg, h]
  · have h l : 0 ≤ c l * p l (D.P.root j) := by
      by_cases h : j = l
      · exact mul_nonneg (by positivity) (h ▸ (hy₁ j).le)
      · simp [hp₂ h]
    simpa [hg] using Finset.sum_nonneg fun l _ ↦ h l
  · simp [hθ, hgω, Finset.mul_sum, mul_left_comm]
  · simp [hd, hp, hgχ, Pi.single_apply]
    ring

end HopfAlgebra.CellDatum
