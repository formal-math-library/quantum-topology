/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LinearAlgebra.KernelDistance
import Canon.Lemmas.Subfactor.Connection.FieldKernel

/-!
# The finite-dimensional estimate for the two-cell defect

For two biunitary connections `γ`, `γ'` and a class of the bipartition of the upper graph, the
distance of a field `c` to the flat fields, measured on the vertical edges out of the vertices of
the class, is bounded by a constant times the two-cell defect of `c` against any second field
`c₂`. The defect is linear in the pair `(c, c₂)`; its kernel consists of the pairs whose first
component agrees with a flat field on the class (`exists_flat_of_defectNorm_eq_zero`); and the
distance to the kernel of a linear map in finite dimension is bounded by the size of the image
(`LinearMap.exists_forall_exists_mem_ker_sum_mul_normSq_le`).

## Main results

* `Subfactor.Connection.defect_add`, `Subfactor.Connection.defect_smul`: linearity of the defect.
* `Subfactor.Connection.exists_fieldNorm_le_defectNorm`: the estimate.
-/

open Matrix
open scoped ComplexConjugate

namespace Subfactor

namespace Connection

variable {K L : StringGraph} (γ γ' : Connection K L)

/-- The two-cell defect is additive in the pair of fields. -/
theorem defect_add (c d c₂ d₂ : Matrix γ'.E γ.E ℂ) (v u w u' w' : K.V) (f : γ'.E) (e : γ.E) :
    defect γ γ' (c + d) (c₂ + d₂) v u w u' w' f e =
      defect γ γ' c c₂ v u w u' w' f e + defect γ γ' d d₂ v u w u' w' f e := by
  unfold defect
  have h1 : ∀ (p : Prop) [Decidable p] (x y : ℂ),
      (if p then x + y else 0) = (if p then x else 0) + (if p then y else 0) :=
    fun p _ x y => by split_ifs <;> simp
  simp only [Matrix.add_apply, h1, mul_add, add_mul, Finset.sum_add_distrib]
  ring

/-- The two-cell defect is homogeneous in the pair of fields. -/
theorem defect_smul (a : ℂ) (c c₂ : Matrix γ'.E γ.E ℂ) (v u w u' w' : K.V) (f : γ'.E) (e : γ.E) :
    defect γ γ' (a • c) (a • c₂) v u w u' w' f e = a * defect γ γ' c c₂ v u w u' w' f e := by
  unfold defect
  have h2 : ∀ (p : Prop) [Decidable p] (x : ℂ),
      (if p then a * x else 0) = a * (if p then x else 0) :=
    fun p _ x => by split_ifs <;> simp
  have h3 : ∀ x y : ℂ, x * (a * y) = a * (x * y) := fun x y => by ring
  have h4 : ∀ x y : ℂ, a * x * y = a * (x * y) := fun x y => by ring
  simp only [Matrix.smul_apply, smul_eq_mul, h2, h3, h4, ← Finset.mul_sum, ← mul_sub]

/-- The pairs of matrices on the vertical edges that are both supported on the pairs of parallel
edges. -/
private def parallelPairs : Submodule ℂ (Matrix γ'.E γ.E ℂ × Matrix γ'.E γ.E ℂ) where
  carrier := {x | (∀ f e, ¬ (γ'.s f = γ.s e ∧ γ'.t f = γ.t e) → x.1 f e = 0) ∧
    ∀ f e, ¬ (γ'.s f = γ.s e ∧ γ'.t f = γ.t e) → x.2 f e = 0}
  add_mem' := by
    rintro x y ⟨h1, h2⟩ ⟨h1', h2'⟩
    exact ⟨fun f e h => by rw [Prod.fst_add, Matrix.add_apply, h1 f e h, h1' f e h, add_zero],
      fun f e h => by rw [Prod.snd_add, Matrix.add_apply, h2 f e h, h2' f e h, add_zero]⟩
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  smul_mem' := by
    rintro a x ⟨h1, h2⟩
    exact ⟨fun f e h => by rw [Prod.smul_fst, Matrix.smul_apply, h1 f e h, smul_zero],
      fun f e h => by rw [Prod.smul_snd, Matrix.smul_apply, h2 f e h, smul_zero]⟩

/-- The defects of a pair of matrices over the two-step paths out of the vertices of a class of
the bipartition, as a linear map. -/
private noncomputable def defectMap (P : Prop) [Decidable P] :
    (Matrix γ'.E γ.E ℂ × Matrix γ'.E γ.E ℂ) →ₗ[ℂ]
      (K.V × K.V × K.V × K.V × K.V × γ'.E × γ.E → ℂ) where
  toFun x j :=
    if (K.start j.1 ↔ P) ∧ K.adj j.1 j.2.1 ∧ K.adj j.2.1 j.2.2.1 ∧ K.adj j.1 j.2.2.2.1 ∧
        K.adj j.2.2.2.1 j.2.2.2.2.1 then
      defect γ γ' x.1 x.2 j.1 j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2.1 j.2.2.2.2.2.1 j.2.2.2.2.2.2
    else 0
  map_add' x y := by
    funext j
    rw [Pi.add_apply, Prod.fst_add, Prod.snd_add, defect_add]
    split_ifs <;> simp
  map_smul' a x := by
    funext j
    rw [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, defect_smul, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> simp

/-- The entries of the first matrix of a pair, repeated over the vertices, as a linear map. -/
private def entryMap :
    (Matrix γ'.E γ.E ℂ × Matrix γ'.E γ.E ℂ) →ₗ[ℂ] (K.V × γ'.E × γ.E → ℂ) where
  toFun x i := x.1 i.2.1 i.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The weighted sum of the squares of the defects is the sum of the defect norms over the class. -/
private theorem sum_normSq_defectMap (P : Prop) [Decidable P] (c c₂ : Matrix γ'.E γ.E ℂ) :
    ∑ j : K.V × K.V × K.V × K.V × K.V × γ'.E × γ.E,
        K.μ j.1 * L.μ (γ.t j.2.2.2.2.2.2) * Complex.normSq (defectMap γ γ' P (c, c₂) j) =
      ∑ v, (if (K.start v ↔ P) then K.μ v * defectNorm γ γ' c c₂ v else 0) := by
  simp only [Fintype.sum_prod_type, defectMap, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : (K.start v ↔ P)
  · rw [if_pos hv, defectNorm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w' _ => ?_
    by_cases h : K.adj v u ∧ K.adj u w ∧ K.adj v u' ∧ K.adj u' w'
    · rw [if_pos h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [if_pos ⟨hv, h⟩, mul_assoc]
    · rw [if_neg h, mul_zero]
      refine Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun e _ => ?_
      rw [if_neg fun hh => h hh.2, Complex.normSq_zero, mul_zero]
  · rw [if_neg hv]
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero
      fun u' _ => Finset.sum_eq_zero fun w' _ => Finset.sum_eq_zero fun f _ =>
      Finset.sum_eq_zero fun e _ => ?_
    rw [if_neg fun hh => hv hh.1, Complex.normSq_zero, mul_zero]

/-- **The finite-dimensional estimate.** For each class of the bipartition of the upper graph
there is a constant `C` such that every field `c` has a flat field `g` with the norm of `c - g`
over the vertical edges out of the class at most `C` times the two-cell defect of `c` against any
second field `c₂`. -/
theorem exists_fieldNorm_le_defectNorm (γ γ' : Connection K L) (P : Prop) [Decidable P] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c c₂ : Matrix γ'.E γ.E ℂ,
      (∀ f e, ¬ (γ'.s f = γ.s e ∧ γ'.t f = γ.t e) → c f e = 0) →
      (∀ f e, ¬ (γ'.s f = γ.s e ∧ γ'.t f = γ.t e) → c₂ f e = 0) →
      ∃ g ∈ Flat γ γ',
        ∑ v, (if (K.start v ↔ P) then K.μ v * fieldNorm γ γ' (c - g) v else 0) ≤
          C * ∑ v, (if (K.start v ↔ P) then K.μ v * defectNorm γ γ' c c₂ v else 0) := by
  obtain ⟨C, hC, h⟩ := LinearMap.exists_forall_exists_mem_ker_sum_mul_normSq_le
    ((defectMap γ γ' P).comp (parallelPairs γ γ').subtype)
    ((entryMap γ γ').comp (parallelPairs γ γ').subtype) LinearMap.id Function.injective_id
    (fun i : K.V × γ'.E × γ.E => if (K.start i.1 ↔ P) ∧ γ'.s i.2.1 = i.1 ∧ γ.s i.2.2 = i.1 then
      K.μ i.1 * L.μ (γ.t i.2.2) else 0)
    (fun j : K.V × K.V × K.V × K.V × K.V × γ'.E × γ.E => K.μ j.1 * L.μ (γ.t j.2.2.2.2.2.2))
    (fun j => mul_pos (K.μ_pos _) (L.μ_pos _))
  refine ⟨C, hC, fun c c₂ hc hc₂ => ?_⟩
  obtain ⟨y, hy, hxy⟩ := h ⟨(c, c₂), hc, hc₂⟩
  -- the kernel: the defect norms of `y` vanish over the class
  have hy0 : ∀ v, (K.start v ↔ P) → defectNorm γ γ' y.1.1 y.1.2 v = 0 := by
    intro v hv
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero
      fun u' _ => Finset.sum_eq_zero fun w' _ => ?_
    split_ifs with hadj
    · refine Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun e _ => ?_
      have h0 := congrFun (LinearMap.mem_ker.mp hy) (v, u, w, u', w', f, e)
      have h1 : defect γ γ' y.1.1 y.1.2 v u w u' w' f e = 0 :=
        (if_pos (show (K.start v ↔ P) ∧ _ from ⟨hv, hadj⟩)).symm.trans h0
      rw [h1, Complex.normSq_zero, mul_zero]
    · rfl
  obtain ⟨g, hg, hgy⟩ := exists_flat_of_defectNorm_eq_zero P y.2.1 y.2.2 hy0
  refine ⟨g, hg, ?_⟩
  have hl : ∑ v, (if (K.start v ↔ P) then K.μ v * fieldNorm γ γ' (c - g) v else 0) =
      ∑ i : K.V × γ'.E × γ.E,
        (if (K.start i.1 ↔ P) ∧ γ'.s i.2.1 = i.1 ∧ γ.s i.2.2 = i.1 then
            K.μ i.1 * L.μ (γ.t i.2.2) else 0) *
          Complex.normSq (c i.2.1 i.2.2 - y.1.1 i.2.1 i.2.2) := by
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : (K.start v ↔ P)
    · rw [if_pos hv, fieldNorm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hfe : γ'.s f = v ∧ γ.s e = v
      · rw [if_pos hfe, if_pos ⟨hv, hfe⟩, Matrix.sub_apply, hgy f e (hfe.2 ▸ hv), mul_assoc]
      · rw [if_neg hfe, if_neg fun hh => hfe hh.2, mul_zero, zero_mul]
    · rw [if_neg hv]
      refine (Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun e _ => ?_).symm
      rw [if_neg fun hh => hv hh.1, zero_mul]
  rw [hl, ← sum_normSq_defectMap]
  exact hxy

end Connection

end Subfactor
