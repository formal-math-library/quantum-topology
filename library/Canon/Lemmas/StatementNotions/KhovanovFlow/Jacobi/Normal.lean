/-
Normal vectors of the space of Jacobi matrices with a given spectrum.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.Jacobi.Immersion
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Normal vectors of the space of Jacobi matrices with a given spectrum

The Jacobi matrices with the eigenvalues `lam c` are a manifold of dimension `|S| - 1` in a space of
dimension `2 |S| - 1`; the gradients of the eigenvalues are `|S|` normal vectors.

## Main results

* `StatementNotions.KhovanovFlow.sum_jacobi_mul_fderiv`: they are normal.
* `StatementNotions.KhovanovFlow.exists_fderiv_jacobi_eq`: a vector that is orthogonal to all of them
  is tangent.
-/

open Finset

namespace StatementNotions.KhovanovFlow

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {lam p x δ : ι → ℝ} {S : Finset ι} {c : ι}
  {i j : ℕ}

/-- The gradients of the eigenvalues are normal to the space of Jacobi matrices. -/
theorem sum_row_sq_mul_fderiv (hlam : StrictMonoOn lam S) (hp : IsPermutohedral p S)
    (hδ : ∑ i ∈ S, δ i = 0) (hc : c ∈ S) :
    ∑ i ∈ range S.card, row (unitCoord lam S p) S i c ^ 2 *
        fderiv ℝ (fun p => jacobi lam (unitCoord lam S p) S i i) p δ +
      ∑ i ∈ range (S.card - 1), 2 * (row (unitCoord lam S p) S i c *
        row (unitCoord lam S p) S (i + 1) c) *
          fderiv ℝ (fun p => jacobi lam (unitCoord lam S p) S i (i + 1)) p δ = 0 := by
  simp_rw [fderiv_jacobi hlam hp]
  refine sum_sq_mul_variation (D := fun i c => fderiv ℝ (fun p => row (unitCoord lam S p) S i c) p
      δ)
    (fun i hi j hj => sum_row_unitCoord hlam hp hi hj)
    (fun c hc d hd => sum_fderiv_row hlam hp hδ hc hd) hc fun i j hij hj => ?_
  rw [← fderiv_jacobi hlam hp]
  exact hp.fderiv_eq_zero ((contDiffAt_jacobi hlam hp i j).differentiableAt (by simp))
    (fun q hq => jacobi_unitCoord_eq_zero hlam hq hij hj) hδ

/-- The combinations of the gradients of the eigenvalues are normal to the space of Jacobi
matrices. -/
theorem sum_jacobi_mul_fderiv (hlam : StrictMonoOn lam S) (hp : IsPermutohedral p S)
    (hδ : ∑ i ∈ S, δ i = 0) (x : ι → ℝ) :
    ∑ i ∈ range S.card, jacobi x (unitCoord lam S p) S i i *
        fderiv ℝ (fun p => jacobi lam (unitCoord lam S p) S i i) p δ +
      ∑ i ∈ range (S.card - 1), 2 * jacobi x (unitCoord lam S p) S i (i + 1) *
        fderiv ℝ (fun p => jacobi lam (unitCoord lam S p) S i (i + 1)) p δ = 0 := by
  refine Eq.trans ?_ (sum_eq_zero fun c hc => (congrArg (x c * ·)
    (sum_row_sq_mul_fderiv hlam hp hδ hc)).trans (mul_zero _))
  simp_rw [mul_add, sum_add_distrib, jacobi, mul_sum, sum_mul]
  rw [sum_comm, sum_comm (s := range (S.card - 1))]
  exact congrArg₂ _ (sum_congr rfl fun c _ => sum_congr rfl fun i _ => by ring)
    (sum_congr rfl fun c _ => sum_congr rfl fun i _ => by ring)

/-- A vector that is orthogonal to the gradients of all eigenvalues is tangent to the space of
Jacobi matrices. -/
theorem exists_fderiv_jacobi_eq (hlam : ∀ c ∈ S, ∀ t ∈ S, t < c → lam t + 1 ≤ lam c)
    (hp : IsPermutohedral p S) {α β : ℕ → ℝ}
    (h : ∀ c ∈ S, ∑ i ∈ range S.card, row (unitCoord lam S p) S i c ^ 2 * α i +
      ∑ i ∈ range (S.card - 1), 2 * (row (unitCoord lam S p) S i c *
        row (unitCoord lam S p) S (i + 1) c) * β i = 0) :
    ∃ δ : ι → ℝ, (∀ i ∉ S, δ i = 0) ∧ ∑ i ∈ S, δ i = 0 ∧
      (∀ i < S.card, fderiv ℝ (fun p => jacobi lam (unitCoord lam S p) S i i) p δ = α i) ∧
        ∀ i, i + 1 < S.card →
          fderiv ℝ (fun p => jacobi lam (unitCoord lam S p) S i (i + 1)) p δ = β i := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp⟩
  have hmono := strictMonoOn_of_add_one_le hlam
  let ext : (S → ℝ) →ₗ[ℝ] ι → ℝ :=
    { toFun v i := if h : i ∈ S then v ⟨i, h⟩ else 0
      map_add' v w := by
        funext i
        by_cases h : i ∈ S <;> simp [h]
      map_smul' r v := by
        funext i
        by_cases h : i ∈ S <;> simp [h] }
  let σ : (S → ℝ) →ₗ[ℝ] ℝ := ∑ i, LinearMap.proj i
  let Φ : (S → ℝ) →ₗ[ℝ] (Fin S.card → ℝ) × (Fin (S.card - 1) → ℝ) :=
    (LinearMap.pi fun i : Fin S.card => (fderiv ℝ (fun p => jacobi lam (unitCoord lam S p) S i i)
      p).toLinearMap ∘ₗ ext).prod
    (LinearMap.pi fun i : Fin (S.card - 1) => (fderiv ℝ (fun p => jacobi lam (unitCoord lam S p) S
      i (i + 1)) p).toLinearMap ∘ₗ ext)
  let ν : (Fin S.card → ℝ) × (Fin (S.card - 1) → ℝ) →ₗ[ℝ] S → ℝ :=
    LinearMap.pi fun c =>
      (∑ i : Fin S.card, row (unitCoord lam S p) S i c ^ 2 • LinearMap.proj i) ∘ₗ
        LinearMap.fst ℝ _ _ +
      (∑ i : Fin (S.card - 1), (2 * (row (unitCoord lam S p) S i c *
        row (unitCoord lam S p) S (i + 1) c)) • LinearMap.proj i) ∘ₗ LinearMap.snd ℝ _ _
  have hσ (v) : σ v = ∑ i ∈ S, ext v i := by
    rw [← sum_coe_sort S (ext v)]
    simp [σ, ext]
  have hext (v) (i : S) : ext v i = v i := by simp [ext]
  have hΦ (v) (hv : σ v = 0) (hv' : Φ v = 0) : v = 0 := by
    funext i
    refine (hext v i).symm.trans (eq_zero_of_fderiv_jacobi hlam hp ((hσ v).symm.trans hv)
      (fun i hi => ?_) (fun i hi => ?_) i.2)
    · exact congrFun (congrArg Prod.fst hv') ⟨i, hi⟩
    · exact congrFun (congrArg Prod.snd hv') ⟨i, by omega⟩
  have hν : LinearMap.range ν = ⊤ := by
    by_contra hν
    obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hν)
    have hfw (w : S → ℝ) : f w = ∑ c ∈ S, ext (fun c => f (Pi.single c 1)) c * ext w c := by
      rw [← sum_coe_sort S fun c => ext (fun c => f (Pi.single c 1)) c * ext w c,
        LinearMap.pi_apply_eq_sum_univ f w]
      refine sum_congr rfl fun c _ => ?_
      rw [hext, hext, smul_eq_mul, mul_comm]
      congr 2
      funext j
      rw [Pi.single_apply]
      exact if_congr eq_comm rfl rfl
    refine hf (LinearMap.ext fun w => ?_)
    rw [hfw]
    refine sum_eq_zero fun c hc => mul_eq_zero_of_left ?_ _
    refine eq_zero_of_sum_mul_row (fun i hi j hj => sum_row_unitCoord hmono hp hi hj) hmono.injOn
      (fun i j hij hj => jacobi_unitCoord_eq_zero hmono hp hij hj) (fun i hi => ?_) (fun i hi => ?_)
          hc
    · have h := hle ⟨(Pi.single ⟨i, hi⟩ 1, 0), rfl⟩
      rw [LinearMap.mem_ker, hfw] at h
      refine Eq.trans (sum_congr rfl fun c hc => congrArg _ ?_) h
      simp [ext, hc, ν, Pi.single_apply, sq]
    · have h := hle ⟨(0, Pi.single ⟨i, by omega⟩ 1), rfl⟩
      rw [LinearMap.mem_ker, hfw] at h
      refine (mul_eq_zero.mp (Eq.trans ?_ h)).resolve_left (two_ne_zero (α := ℝ))
      rw [mul_sum]
      refine sum_congr rfl fun c hc => (mul_left_comm _ _ _).trans (congrArg _ ?_)
      simp [ext, hc, ν, Pi.single_apply]
  have hνΦ (v) (hv : σ v = 0) : ν (Φ v) = 0 := by
    funext c
    refine Eq.trans ?_ (sum_row_sq_mul_fderiv hmono hp ((hσ v).symm.trans hv) c.2)
    simp [ν, Φ, sum_range]
  have hfin : Module.finrank ℝ (LinearMap.ker ν) ≤ Module.finrank ℝ (LinearMap.ker σ) := by
    have h₁ := LinearMap.finrank_range_add_finrank_ker ν
    have h₂ := LinearMap.finrank_range_add_finrank_ker σ
    have h₃ := Submodule.finrank_le (LinearMap.range σ)
    rw [hν, finrank_top, Module.finrank_prod] at h₁
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_fin,
      Module.finrank_self] at h₁ h₂ h₃
    omega
  have hle : (LinearMap.ker σ).map Φ ≤ LinearMap.ker ν := by
    rintro _ ⟨v, hv, rfl⟩
    exact hνΦ v hv
  have hmap : (LinearMap.ker σ).map Φ = LinearMap.ker ν := by
    refine Submodule.eq_of_le_of_finrank_le hle (hfin.trans ?_)
    rw [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj]
    refine (injective_iff_map_eq_zero _).mpr fun v hv => Subtype.ext (hΦ v v.2 hv)
  have hαβ : ((fun i : Fin S.card => α i), fun i : Fin (S.card - 1) => β i) ∈ LinearMap.ker ν := by
    funext c
    refine Eq.trans ?_ (h c c.2)
    simp [ν, sum_range]
  rw [← hmap] at hαβ
  obtain ⟨v, hv, hv'⟩ := hαβ
  refine ⟨ext v, fun i hi => by simp [ext, hi], (hσ v).symm.trans hv, fun i hi => ?_, fun i hi =>
      ?_⟩
  · exact congrFun (congrArg Prod.fst hv') ⟨i, hi⟩
  · exact congrFun (congrArg Prod.snd hv') ⟨i, by omega⟩

/-- On a face, the unit vector of the entry that is zero there is tangent to the space of Jacobi
matrices. -/
theorem exists_fderiv_jacobi_eq_single (hlam : ∀ c ∈ S, ∀ t ∈ S, t < c → lam t + 1 ≤ lam c)
    (hp : IsPermutohedral p S) {m : ℕ} (hm : m + 1 < S.card)
    (h : jacobi lam (unitCoord lam S p) S m (m + 1) = 0) :
    ∃ δ : ι → ℝ, (∀ i ∉ S, δ i = 0) ∧ ∑ i ∈ S, δ i = 0 ∧
      (∀ i < S.card, fderiv ℝ (fun p => jacobi lam (unitCoord lam S p) S i i) p δ = 0) ∧
        ∀ i, i + 1 < S.card → fderiv ℝ (fun p => jacobi lam (unitCoord lam S p) S i (i + 1)) p δ =
          if i = m then 1 else 0 := by
  have hmono := strictMonoOn_of_add_one_le hlam
  refine exists_fderiv_jacobi_eq hlam hp (α := fun _ => 0) (β := fun i => if i = m then 1 else 0)
    fun c hc => ?_
  rw [sum_eq_zero fun i _ => mul_zero _, zero_add, sum_eq_single m]
  · rw [if_pos rfl, mul_one, mul_eq_zero_of_cut (fun i hi j hj => sum_row_unitCoord hmono hp hi hj)
      hmono.injOn (fun i j hij hj => jacobi_unitCoord_eq_zero hmono hp hij hj) h le_rfl
          m.lt_succ_self
        hm hc, mul_zero]
  · intro i _ hi
    rw [if_neg hi, mul_zero]
  · intro h
    rw [mem_range] at h
    omega

/-- The squares of the entries of the rows do not change to first order if only the entry changes
that is zero on a face. -/
theorem row_mul_fderiv_row_eq_zero (hlam : StrictMonoOn lam S) (hp : IsPermutohedral p S)
    (hδ : ∑ i ∈ S, δ i = 0) {m : ℕ} (hm : m + 1 < S.card)
    (h : jacobi lam (unitCoord lam S p) S m (m + 1) = 0)
    (h₀ : ∀ i < S.card, fderiv ℝ (fun p => jacobi lam (unitCoord lam S p) S i i) p δ = 0)
    (h₁ : ∀ i, i + 1 < S.card → i ≠ m →
      fderiv ℝ (fun p => jacobi lam (unitCoord lam S p) S i (i + 1)) p δ = 0)
    (hi : i < S.card) (hc : c ∈ S) : row (unitCoord lam S p) S i c *
      fderiv ℝ (fun p => row (unitCoord lam S p) S i c) p δ = 0 := by
  refine mul_eq_zero_of_variation_eq_single
    (D := fun i c => fderiv ℝ (fun p => row (unitCoord lam S p) S i c) p δ)
    (fun i hi j hj => sum_row_unitCoord hlam hp hi hj)
    (fun c hc d hd => sum_fderiv_row hlam hp hδ hc hd) hlam.injOn hm
    (fun i hi j hj hjS c hc => mul_eq_zero_of_cut
      (fun i hi j hj => sum_row_unitCoord hlam hp hi hj) hlam.injOn
        (fun i j hij hj => jacobi_unitCoord_eq_zero hlam hp hij hj) h hi hj hjS hc)
    (fun i j hij hj hne => ?_) hi hc
  rw [← fderiv_jacobi hlam hp]
  obtain rfl | rfl | hij : i = j ∨ i + 1 = j ∨ i + 2 ≤ j := by omega
  · exact h₀ i hj
  · exact h₁ i hj fun e => hne ⟨e, e ▸ rfl⟩
  · exact hp.fderiv_eq_zero ((contDiffAt_jacobi hlam hp i j).differentiableAt (by simp))
      (fun q hq => jacobi_unitCoord_eq_zero hlam hq hij hj) hδ

end StatementNotions.KhovanovFlow
