/-
The product of the edge one-forms of one horizontal component of a cluster.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaussianSector.Vanishing
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-!
# From the edge forms of a component to the forms of the cycles

In one horizontal direction an edge `e` carries `d (√s_e (B u)_e)`, that is
`√s_e ∑ B e a du_a + (B u)_e / (2 √s_e) ds_e`.  A change of basis of the edges to vertices and
cycles turns their product into a constant times `∏ (du_a + α_a) * ∏ θ_j`, with `α_a` free of `du`
and `θ_j` the one-forms of the cycles whose Gaussian integral is `horizontalSector`.  The identity
is exact, so integration over `u` only sees `du_1 ⋯ du_m`.

## Main results

* `QuantisationTheory.BVBFV.GaussianSector.prod_ofFn_sum_smul_eq_det`: anticommuting elements and
  a determinant.
* `QuantisationTheory.BVBFV.GaussianSector.exists_prod_edgeForms_eq`: the factorisation.

This file contains lemmas and auxiliary definitions only.
-/

open Matrix

noncomputable section

namespace QuantisationTheory.BVBFV.GaussianSector

variable {E : Type*} [Ring E] [Algebra ℝ E]

/-- An ordered product of combinations of anticommuting elements is the determinant times their
ordered product. -/
theorem prod_ofFn_sum_smul_eq_det {n : ℕ} {z : Fin n → E}
    (hz : ∀ k k', z k * z k' = -(z k' * z k)) (T : Matrix (Fin n) (Fin n) ℝ) :
    (List.ofFn fun i => ∑ k, T i k • z k).prod = T.det • (List.ofFn z).prod := by
  let g : (Fin n → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ z
  have hg : ∀ x, g x * g x = 0 := fun x => by
    have h : g x * g x = -(g x * g x) := sum_smul_mul_sum_smul hz x x
    rw [eq_neg_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero] at h
    exact h.resolve_left two_ne_zero
  let G : (Fin n → ℝ) [⋀^Fin n]→ₗ[ℝ] E :=
    (ExteriorAlgebra.lift ℝ ⟨g, hg⟩).toLinearMap.compAlternatingMap (ExteriorAlgebra.ιMulti ℝ n)
  have hG : ∀ v, G v = (List.ofFn fun i => g (v i)).prod := fun v => by
    simp only [G, LinearMap.compAlternatingMap_apply, AlgHom.toLinearMap_apply,
      ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn, Function.comp_def,
      ExteriorAlgebra.lift_ι_apply]
  have hdet : G = (LinearMap.toSpanSingleton ℝ E (G (Pi.basisFun ℝ (Fin n)))).compAlternatingMap
      (Pi.basisFun ℝ (Fin n)).det := by
    refine Module.Basis.ext_alternating (Pi.basisFun ℝ (Fin n)) fun v hv => ?_
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective v (Finite.injective_iff_bijective.1 hv)
    have hσ : (fun i => Pi.basisFun ℝ (Fin n) (v i)) = ⇑(Pi.basisFun ℝ (Fin n)) ∘ σ := rfl
    rw [hσ, AlternatingMap.map_perm, AlternatingMap.map_perm]
    simp [Module.Basis.det_self, -Pi.basisFun_det]
  have h := (hG fun i => T i).symm.trans (DFunLike.congr_fun hdet _)
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.toSpanSingleton_apply, hG,
    Pi.basisFun_det, g, Fintype.linearCombination_apply, Pi.basisFun_apply, Pi.single_apply, ite_smul,
    one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  exact h

variable {m l : ℕ}

/-- The one-form of an edge in one horizontal component. -/
def edgeForm (B : Matrix (Fin (m + l)) (Fin m) ℝ) (s : Fin (m + l) → ℝ) (du : Fin m → E)
    (ω : Fin (m + l) → E) (u : Fin m → ℝ) (e : Fin (m + l)) : E :=
  √(s e) • ∑ a, B e a • du a + ((B *ᵥ u) e / (2 * √(s e))) • ω e

/-- **The product of the edge forms factors through the forms of the cycles.** -/
theorem exists_prod_edgeForms_eq {B : Matrix (Fin (m + l)) (Fin m) ℝ}
    {C : Matrix (Fin (m + l)) (Fin l) ℝ} {s : Fin (m + l) → ℝ} (hs : ∀ e, 0 < s e)
    (hB : Function.Injective B.mulVec) (hC : Function.Injective C.mulVec) (hBC : Bᵀ * C = 0)
    (hspan : ∀ y, Bᵀ *ᵥ y = 0 → ∃ x, C *ᵥ x = y) {du : Fin m → E} {ω : Fin (m + l) → E}
    (hω : ∀ e e', ω e * ω e' = -(ω e' * ω e)) (hdu : ∀ a b, du a * du b = -(du b * du a))
    (hmix : ∀ a e, du a * ω e = -(ω e * du a)) :
    ∃ c : ℝ, ∀ u : Fin m → ℝ, ∃ α : Fin m → E,
      (∀ a, α a ∈ Submodule.span ℝ (Set.range ω)) ∧
        (List.ofFn (edgeForm B s du ω u)).prod =
          c • ((List.ofFn fun a => du a + α a).prod *
            (List.ofFn fun j => ∑ a, u a • clusterForm B C s ω j a).prod) := by
  set A' : Matrix (Fin m) (Fin (m + l)) ℝ := (Bᵀ * diagonal s * B)⁻¹ * Bᵀ with hA'
  set N : Matrix (Fin l) (Fin l) ℝ := (Cᵀ * diagonal s⁻¹ * C)⁻¹ with hN
  let T : Matrix (Fin (m + l)) (Fin (m + l)) ℝ :=
    Matrix.of fun e => Fin.append (fun a => √(s e) * B e a) fun j => C e j / √(s e)
  refine ⟨T.det * ((2 : ℝ)⁻¹ • N).det, fun u => ?_⟩
  set x : Fin (m + l) → ℝ := B *ᵥ u with hx
  let α : Fin m → E := fun a => ∑ f, (A' a f * (x f / 2)) • ω f
  let θ : Fin l → E := fun j => ∑ f, (C f j * x f / s f) • ω f
  let β : Fin l → E := fun i => ∑ j, ((2 : ℝ)⁻¹ • N) i j • θ j
  have hθ : (fun j => ∑ a, u a • clusterForm B C s ω j a) = θ := by
    funext j
    simp only [θ, clusterForm, hx, Finset.smul_sum, smul_smul, mulVec, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.sum_smul, Finset.mul_sum, Finset.sum_div]
    exact congrArg (· • ω f) (Finset.sum_congr rfl fun a _ => by ring)
  refine ⟨α, fun a => Submodule.sum_mem _ fun f _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, rfl⟩), ?_⟩
  -- the edge forms are combinations of the new ones
  have hedge : edgeForm B s du ω u =
      fun e => ∑ k, T e k • Fin.append (fun a => du a + α a) β k := by
    funext e
    rw [Fin.sum_univ_add]
    simp only [T, Matrix.of_apply, Fin.append_left, Fin.append_right, smul_add,
      Finset.sum_add_distrib, edgeForm, Finset.smul_sum, smul_smul, α, β, θ, add_assoc,
      Matrix.smul_apply, smul_eq_mul, ← hx]
    rw [add_right_inj]
    refine Eq.trans ?_ (congrArg₂ (· + ·) Finset.sum_comm Finset.sum_comm_cycle.symm)
    rw [← Finset.sum_add_distrib]
    simp only [← Finset.sum_smul, ← add_smul]
    have hse : √(s e) ^ 2 = s e := Real.sq_sqrt (hs e).le
    have hne : √(s e) ≠ 0 := (Real.sqrt_pos.2 (hs e)).ne'
    have h0 : ∀ f, (∑ a, √(s e) * B e a * (A' a f * (x f / 2))) +
        (∑ i, ∑ j, C e i / √(s e) * (2⁻¹ * N i j * (C f j * x f / s f))) =
        if f = e then x f / (2 * √(s e)) else 0 := fun f => by
      have h := congrFun (congrFun (projection_identity hs hB hC hBC hspan) e) f
      rw [Matrix.mul_assoc B, ← hA', ← hN,
        show diagonal s⁻¹ * C * N * Cᵀ * diagonal s⁻¹ =
          diagonal s⁻¹ * (C * N * Cᵀ) * diagonal s⁻¹ by simp only [Matrix.mul_assoc],
        Matrix.sub_apply, mul_diagonal, diagonal_mul] at h
      have hCN : ∑ i, ∑ j, C e i / √(s e) * (2⁻¹ * N i j * (C f j * x f / s f)) =
          (C * N * Cᵀ) e f * (x f / (2 * √(s e) * s f)) := by
        simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hBA : ∑ a, √(s e) * B e a * (A' a f * (x f / 2)) =
          √(s e) * (x f / 2) * (B * A') e f := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [hCN, hBA, h, Pi.inv_apply, Pi.inv_apply, diagonal_apply]
      rcases eq_or_ne e f with rfl | hef
      · rw [if_pos rfl, if_pos rfl, Pi.inv_apply]
        field_simp [(hs e).ne']
        rw [hse]
        field_simp [(hs e).ne']
        ring
      · rw [if_neg hef, if_neg hef.symm]
        field_simp [(hs e).ne', (hs f).ne']
        rw [hse]
        field_simp [(hs e).ne', (hs f).ne']
        ring
    simp only [h0, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hα : ∀ a, ∃ c : Fin (m + l) → ℝ, α a = ∑ f, c f • ω f := fun a => ⟨_, rfl⟩
  have hβ : ∀ i, ∃ c : Fin (m + l) → ℝ, β i = ∑ f, c f • ω f := fun i => by
    refine ⟨fun f => ∑ j, ((2 : ℝ)⁻¹ • N) i j * (C f j * x f / s f), ?_⟩
    simp only [β, θ, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
  have hdω : ∀ (a : Fin m) (c : Fin (m + l) → ℝ),
      du a * (∑ f, c f • ω f) = -((∑ f, c f • ω f) * du a) := fun a c => by
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, hmix, smul_neg,
      Finset.sum_neg_distrib]
  -- the new forms anticommute
  have hz : ∀ k k', Fin.append (fun a => du a + α a) β k * Fin.append (fun a => du a + α a) β k' =
      -(Fin.append (fun a => du a + α a) β k' * Fin.append (fun a => du a + α a) β k) := by
    intro k k'
    induction k using Fin.addCases with
    | left a =>
      obtain ⟨c, hc⟩ := hα a
      induction k' using Fin.addCases with
      | left b =>
        obtain ⟨c', hc'⟩ := hα b
        simp only [Fin.append_left, add_mul, mul_add, hc, hc']
        rw [hdu a b, hdω a c', sum_smul_mul_sum_smul hω c c', hdω b c]
        abel
      | right j =>
        obtain ⟨c', hc'⟩ := hβ j
        simp only [Fin.append_left, Fin.append_right, add_mul, mul_add, hc, hc']
        rw [hdω a c', sum_smul_mul_sum_smul hω c c']
        abel
    | right i =>
      obtain ⟨c, hc⟩ := hβ i
      induction k' using Fin.addCases with
      | left b =>
        obtain ⟨c', hc'⟩ := hα b
        simp only [Fin.append_left, Fin.append_right, add_mul, mul_add, hc, hc']
        rw [hdω b c, sum_smul_mul_sum_smul hω c c']
        abel
      | right j =>
        obtain ⟨c', hc'⟩ := hβ j
        simp only [Fin.append_right, hc, hc', sum_smul_mul_sum_smul hω c c']
  have hθanti : ∀ i j, θ i * θ j = -(θ j * θ i) := fun i j => sum_smul_mul_sum_smul hω _ _
  rw [hedge, prod_ofFn_sum_smul_eq_det hz, List.ofFn_fin_append, List.prod_append, hθ,
    show (List.ofFn β).prod = ((2 : ℝ)⁻¹ • N).det • (List.ofFn θ).prod from
      prod_ofFn_sum_smul_eq_det hθanti _,
    mul_smul_comm, smul_smul]

end QuantisationTheory.BVBFV.GaussianSector

end
