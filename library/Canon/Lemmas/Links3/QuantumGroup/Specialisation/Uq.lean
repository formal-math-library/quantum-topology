/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Links3.QuantumGroup.Specialisation.Words
import Canon.Lemmas.QuantumGroup.PBW.TriangularBasis
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The value of an element of the quantum group at a parameter

By the triangular decomposition the products `F_w K_μ E_w'`, for words `w` and `w'` in the simple
roots, span the quantum group.  An element `∑ c F_w K_μ E_w'` of the quantum group over a field of
rational functions has the value `∑ c(q) F_w K_μ E_w'` at `q`, if the coefficients `c` have values.
If `q` is not a root of unity, the value does not depend on the choice of the coefficients: the form
on words gives functionals that separate the elements of the quantum group at `q`.

## Main definitions and results

* `QuantumGroup.Uq.valueAt`: the partially defined map that takes an element to its value.
* `QuantumGroup.Uq.mem_graph_valueAt`: the pairs of an element and its value.
-/

noncomputable section

namespace QuantumGroup

open Finsupp TensorProduct Triangular

/-- Functionals that separate the vectors of two spaces separate the vectors of their tensor
product. -/
private theorem eq_zero_of_forall_lift_eq_zero {K A B ι κ : Type*} [Field K] [AddCommGroup A]
    [Module K A] [AddCommGroup B] [Module K B] {f : ι → A →ₗ[K] K} {g : κ → B →ₗ[K] K}
    (hf : ∀ a, (∀ i, f i a = 0) → a = 0) (hg : ∀ b, (∀ j, g j b = 0) → b = 0) {t : A ⊗[K] B}
    (h : ∀ i j, lift ((LinearMap.mul K K).compl₁₂ (f i) (g j)) t = 0) : t = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace K B
  refine (equivFinsuppOfBasisRight b).map_eq_zero_iff.1 (Finsupp.ext fun l => hf _ fun i => ?_)
  have h1 : lift ((LinearMap.lsmul K B).comp (f i)) t = 0 := hg _ fun j => by
    rw [← h i j, ← LinearMap.comp_apply]
    exact LinearMap.congr_fun (TensorProduct.ext' fun a b => by simp) t
  have h2 : f i ∘ₗ lapply l ∘ₗ (equivFinsuppOfBasisRight b).toLinearMap =
      b.coord l ∘ₗ lift ((LinearMap.lsmul K B).comp (f i)) :=
    TensorProduct.ext' fun a b => by simp [mul_comm]
  exact (LinearMap.congr_fun h2 t).trans (by rw [LinearMap.comp_apply, h1, map_zero])

section Functionals

variable {I : Type*} [DecidableEq I] {C : CartanDatum I} {K : Type*} [Field K] {u : Kˣ}

omit [DecidableEq I] in
/-- The words in generators of an algebra span the algebra. -/
private theorem eval_surjective {A : Type*} [Ring A] [Algebra K A] {a : I → A}
    (ha : Algebra.adjoin K (Set.range a) = ⊤) : Function.Surjective (Words.eval (k := K) a) := by
  intro y
  have hy : y ∈ Algebra.adjoin K (Set.range a) := ha ▸ Algebra.mem_top
  suffices h : ∀ z ∈ LinearMap.range (Words.eval (k := K) a),
      y * z ∈ LinearMap.range (Words.eval (k := K) a) by
    simpa using h 1 ⟨single [] 1, by simp⟩
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    rintro _ ⟨z, rfl⟩
    exact ⟨Words.consL i z, Words.eval_consL a i z⟩
  | algebraMap r =>
    intro z hz
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ r hz
  | add y y' _ _ hy hy' =>
    intro z hz
    rw [add_mul]
    exact add_mem (hy z hz) (hy' z hz)
  | mul y y' _ _ hy hy' =>
    intro z hz
    rw [mul_assoc]
    exact hy _ (hy' z hz)

/-- If the relations between the words in generators of an algebra are the elements of the radical,
the form on words gives functionals on the algebra that separate its elements. -/
private theorem exists_functionals {A : Type*} [Ring A] [Algebra K A] {a : I → A}
    (ha : Algebra.adjoin K (Set.range a) = ⊤)
    (hker : ∀ y, Words.eval a y = 0 ↔ y ∈ Words.radical u C) :
    ∃ f : List I → A →ₗ[K] K, (∀ y, (∀ t, f t y = 0) → y = 0) ∧
      ∀ w t, f t (w.map a).prod = Words.form u C (single w 1) (single t 1) := by
  obtain ⟨σ, hσ⟩ := (Words.eval (k := K) a).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (eval_surjective ha))
  have hσ' : ∀ y, Words.eval a (σ y) = y := LinearMap.congr_fun hσ
  refine ⟨fun t => (Words.form u C).flip (single t 1) ∘ₗ σ, fun y hy => ?_, fun w t => ?_⟩
  · rw [← hσ' y, hker]
    exact Finsupp.lhom_ext fun t c => by
      rw [← mul_one c, ← smul_eq_mul, ← smul_single, map_smul, map_smul]
      exact congrArg (c • ·) (hy t)
  · have h : σ (w.map a).prod - single w 1 ∈ Words.radical u C := by
      rw [← hker, map_sub, hσ', Words.eval_single, one_smul, sub_self]
    have h1 := (Words.mem_radical u C).1 h (single t 1)
    rwa [map_sub, LinearMap.sub_apply, sub_eq_zero] at h1

variable {Λ : Type*} [AddCommGroup Λ] (R : LatticeDatum C Λ)

/-- The Serre relations between words are the elements of the radical of the form. -/
private theorem mem_serreSub_iff (hu : ∀ n : ℕ, n ≠ 0 → u ^ n ≠ 1) (y : List I →₀ K) :
    y ∈ serreSub (Uq.serreDatum K u R) K ↔ y ∈ Words.radical u C := by
  refine ⟨fun h => ?_, fun h => Words.radical_le_serreSub u R hu h⟩
  rw [Words.serreSub_serreDatum_eq u R (RootDatum.rootLattice C)] at h
  exact Words.serreSub_le_radical u _ hu (LatticeDatum.exists_weight_root_ne_zero C) h

/-- If `u` is not a root of unity, the form on words gives functionals on the quantum group that
separate its elements. -/
private theorem exists_functionals_uq (hu : ∀ n : ℕ, n ≠ 0 → u ^ n ≠ 1) :
    ∃ f : List I × Λ × List I → Uq K u R →ₗ[K] K, (∀ y, (∀ t, f t y = 0) → y = 0) ∧
      ∀ s t : List I × Λ × List I, f t ((s.1.map (Uq.F K u R)).prod * Uq.K K u R s.2.1 *
          (s.2.2.map (Uq.E K u R)).prod) =
        Words.form u C (single s.1 1) (single t.1 1) * single s.2.1 1 t.2.1 *
          Words.form u C (single s.2.2 1) (single t.2.2 1) := by
  obtain ⟨φ, hφ⟩ := Uq.exists_triangular_equiv K u R
  obtain ⟨b, hb⟩ := Uq.exists_basis_adjoin_K K u R
  have hF : ∀ y, Words.eval (Uq.negGen K u R) y = 0 ↔ y ∈ Words.radical u C := by
    intro y
    rw [← mem_serreSub_iff R hu, ← Words.eval_F_eq_zero_iff, ← map_eq_zero_iff
      (Algebra.adjoin K (Set.range (Uq.F K u R))).val Subtype.val_injective, Words.map_eval]
    rfl
  have hE : ∀ y, Words.eval (Uq.posGen K u R) y = 0 ↔ y ∈ Words.radical u C := by
    intro y
    rw [← mem_serreSub_iff R hu, ← Words.eval_E_eq_zero_iff, ← map_eq_zero_iff
      (Algebra.adjoin K (Set.range (Uq.E K u R))).val Subtype.val_injective, Words.map_eval]
    rfl
  obtain ⟨f, hf, hf'⟩ := exists_functionals (Uq.adjoin_range_negGen K u R) hF
  obtain ⟨e, he, he'⟩ := exists_functionals (Uq.adjoin_range_posGen K u R) hE
  refine ⟨fun t => lift ((LinearMap.mul K K).compl₁₂
    (lift ((LinearMap.mul K K).compl₁₂ (f t.1) (b.coord t.2.1))) (e t.2.2)) ∘ₗ φ.symm.toLinearMap,
    fun y hy => ?_, fun s t => ?_⟩
  · refine φ.symm.map_eq_zero_iff.1 (eq_zero_of_forall_lift_eq_zero
      (f := fun t : List I × Λ => lift ((LinearMap.mul K K).compl₁₂ (f t.1) (b.coord t.2)))
      (fun a ha => eq_zero_of_forall_lift_eq_zero hf (fun c hc => b.forall_coord_eq_zero_iff.1 hc)
        fun i j => ha (i, j)) he fun t s => hy (t.1, t.2, s))
  · have h : (s.1.map (Uq.F K u R)).prod * Uq.K K u R s.2.1 * (s.2.2.map (Uq.E K u R)).prod =
        φ (((s.1.map (Uq.negGen K u R)).prod ⊗ₜ b s.2.1) ⊗ₜ
          (s.2.2.map (Uq.posGen K u R)).prod) := by
      rw [hφ, hb, SubmonoidClass.coe_list_prod, SubmonoidClass.coe_list_prod, List.map_map,
        List.map_map]
      rfl
    rw [h, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, lift.tmul,
      LinearMap.compl₁₂_apply, lift.tmul, LinearMap.compl₁₂_apply, hf', he', b.coord_apply,
      b.repr_self]
    rfl

end Functionals

section Value

variable {I : Type*} {C : CartanDatum I} {Λ : Type*} [AddCommGroup Λ] {F k : Type*} [Field F]
  [Field k]

/-- The combination `∑ c F_w K_μ E_w'` of products of the generators of the quantum group with given
coefficients `c`. -/
def Uq.triangularSum (q : kˣ) (R : LatticeDatum C Λ) : (List I × Λ × List I →₀ k) →ₗ[k] Uq k q R :=
  Finsupp.linearCombination k fun t =>
    (t.1.map (Uq.F k q R)).prod * Uq.K k q R t.2.1 * (t.2.2.map (Uq.E k q R)).prod

/-- The pairs of an element `∑ c F_w K_μ E_w'` of the quantum group at `x`, where the coefficients
`c` are rational functions of `x`, and of the element `∑ c(q) F_w K_μ E_w'` at `q`. -/
def Uq.valueGraph (x : Fˣ) (q : kˣ) (R : LatticeDatum C Λ) :
    Submodule ℤ (Uq F x R × Uq k q R) :=
  AddSubgroup.toIntSubmodule ((coeffGraph x q (List I × Λ × List I)).map
    ((Uq.triangularSum x R).toAddMonoidHom.prodMap (Uq.triangularSum q R).toAddMonoidHom))

/-- If `q` is not a root of unity, the element `0` has the value `0`. -/
theorem Uq.eq_zero_of_mem_valueGraph {x : Fˣ} {q : kˣ} (hx : Transcendental ℤ (x : F))
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (R : LatticeDatum C Λ) {z : Uq F x R × Uq k q R}
    (hz : z ∈ Uq.valueGraph x q R) (h : z.1 = 0) : z.2 = 0 := by
  classical
  obtain ⟨z, hz, rfl⟩ := hz
  obtain ⟨f, -, hf⟩ := exists_functionals_uq R
    (pow_ne_one_of_mem_valueGraph hx (by simpa using zpow_mem_valueGraph (x := x) (q := q) 1) hq)
  obtain ⟨g, hg, hg'⟩ := exists_functionals_uq R hq
  refine hg _ fun t => ?_
  have h1 := map_mem_of_mem_coeffGraph (N := (QuantumGroup.valueGraph x q).toAddSubgroup)
    (fun c hc z hz => mul_mem hc hz) (f t ∘ₗ Uq.triangularSum x R) (g t ∘ₗ Uq.triangularSum q R)
    (fun s => ?_) hz
  · exact QuantumGroup.eq_zero_of_mem_valueGraph hx h1 ((congrArg (f t) h).trans (map_zero _))
  · have hform (a b : List I) := form_mem_valueGraph (C := C) zpow_mem_valueGraph hx
      (Words.cst_ne_zero hq) (single_mem_coeffGraph (x := x) (q := q) a (one_mem _))
      (single_mem_coeffGraph b (one_mem _))
    have h2 := mul_mem (mul_mem (hform s.1 t.1)
      (single_mem_coeffGraph s.2.1 (one_mem (QuantumGroup.valueGraph x q)) t.2.1))
      (hform s.2.2 t.2.2)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Uq.triangularSum, Uq.triangularSum,
      linearCombination_single, linearCombination_single, one_smul, one_smul, hf, hg']
    exact h2

variable {x : Fˣ} {q : kˣ} {R : LatticeDatum C Λ}

/-- Multiples of an element with a value by a rational function. -/
theorem Uq.smul_mem_valueGraph {c : F × k} (hc : c ∈ QuantumGroup.valueGraph x q)
    {z : Uq F x R × Uq k q R} (hz : z ∈ Uq.valueGraph x q R) :
    (c.1 • z.1, c.2 • z.2) ∈ Uq.valueGraph x q R := by
  obtain ⟨z, hz, rfl⟩ := hz
  exact ⟨_, smul_mem_coeffGraph hc hz, Prod.ext (map_smul (Uq.triangularSum x R) _ _)
    (map_smul (Uq.triangularSum q R) _ _)⟩

variable (x q R) in
/-- The products `F_w K_μ E_w'` have a value. -/
private theorem Uq.prod_mem_valueGraph (w : List I) (μ : Λ) (w' : List I) :
    ((w.map (Uq.F F x R)).prod * Uq.K F x R μ * (w'.map (Uq.E F x R)).prod,
      (w.map (Uq.F k q R)).prod * Uq.K k q R μ * (w'.map (Uq.E k q R)).prod) ∈
        Uq.valueGraph x q R :=
  ⟨_, single_mem_coeffGraph (w, μ, w') (one_mem _), Prod.ext
    ((linearCombination_single ..).trans (one_smul ..))
    ((linearCombination_single ..).trans (one_smul ..))⟩

/-- Products of combinations of words in the `F_i`, of a `K_μ` and of combinations of words in the
`E_i` have a value. -/
theorem Uq.eval_mul_K_mul_eval_mem_valueGraph {z z' : (List I →₀ F) × (List I →₀ k)}
    (hz : z ∈ coeffGraph x q (List I)) (hz' : z' ∈ coeffGraph x q (List I)) (μ : Λ) :
    (Words.eval (Uq.F F x R) z.1 * Uq.K F x R μ * Words.eval (Uq.E F x R) z'.1,
      Words.eval (Uq.F k q R) z.2 * Uq.K k q R μ * Words.eval (Uq.E k q R) z'.2) ∈
        Uq.valueGraph x q R := by
  refine map_mem_of_mem_coeffGraph (N := (Uq.valueGraph x q R).toAddSubgroup)
    (fun c hc z hz => Uq.smul_mem_valueGraph hc hz)
    (LinearMap.mulRight F (Words.eval (Uq.E F x R) z'.1) ∘ₗ LinearMap.mulRight F (Uq.K F x R μ) ∘ₗ
      Words.eval (Uq.F F x R))
    (LinearMap.mulRight k (Words.eval (Uq.E k q R) z'.2) ∘ₗ LinearMap.mulRight k (Uq.K k q R μ) ∘ₗ
      Words.eval (Uq.F k q R)) (fun w => ?_) hz
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, Words.eval_single, one_smul]
  refine map_mem_of_mem_coeffGraph (N := (Uq.valueGraph x q R).toAddSubgroup)
    (fun c hc z hz => Uq.smul_mem_valueGraph hc hz)
    (LinearMap.mulLeft F ((w.map (Uq.F F x R)).prod * Uq.K F x R μ) ∘ₗ Words.eval (Uq.E F x R))
    (LinearMap.mulLeft k ((w.map (Uq.F k q R)).prod * Uq.K k q R μ) ∘ₗ Words.eval (Uq.E k q R))
    (fun w' => ?_) hz'
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, Words.eval_single, one_smul]
  exact Uq.prod_mem_valueGraph x q R w μ w'

variable (x q R) in
/-- **Specialisation at `q`.** The additive map that takes an element `∑ c F_w K_μ E_w'` of the
quantum group at `x`, where the coefficients `c` are rational functions of `x` with a value `c(q)`,
to the element `∑ c(q) F_w K_μ E_w'` of the quantum group at `q`.  It is well defined if `x` is
transcendental and `q` is not a root of unity, see `Uq.mem_graph_valueAt`. -/
def Uq.valueAt : Uq F x R →ₗ.[ℤ] Uq k q R := (Uq.valueGraph x q R).toLinearPMap

/-- The pairs of an element and its value. -/
theorem Uq.mem_graph_valueAt (hx : Transcendental ℤ (x : F))
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {z : Uq F x R × Uq k q R} :
    z ∈ (Uq.valueAt x q R).graph ↔ z ∈ Uq.valueGraph x q R := by
  rw [Uq.valueAt, Submodule.toLinearPMap_graph_eq _ fun _ hz h =>
    Uq.eq_zero_of_mem_valueGraph hx hq R hz h]

end Value

end QuantumGroup
