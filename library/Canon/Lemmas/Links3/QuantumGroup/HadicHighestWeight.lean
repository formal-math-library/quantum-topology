import Canon.Lemmas.QuantumGroup.UhCyclicVector
import Canon.Lemmas.QuantumGroup.UhWeightVector
import Canon.Published3.QuantumGroup.HadicHighestWeight
import Canon.RootSystem.Basic

/-!
# Highest weight modules of the h-adic quantum group are spanned by words

The generators `F_i` of `U_h(𝔤)` lower the weights of a module by the simple roots.  A highest
weight module of finite rank is spanned by the words in the `F_i` applied to a highest weight
vector.

## Main results

* `Published3.QuantumGroup.HadicHighestWeight.map_word_mem`: the weight of a word.
* `Published3.QuantumGroup.HadicHighestWeight.span_words_eq_top`: the words span.
-/

namespace Published3.QuantumGroup.HadicHighestWeight

open PowerSeries _root_.QuantumGroup

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {C : CartanDatum I} {t : k⟦X⟧}
  {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V] (ρ : UhB k C t →ₐ[k⟦X⟧] Module.End k⟦X⟧ V)

/-- `F_i` lowers the weights by `α_i`. -/
theorem map_F_mem {μ : I → ℤ} {v : V} (hv : v ∈ hadicWeightSpace ρ μ) (i : I) :
    ρ (UhB.F k C t i) v ∈ hadicWeightSpace ρ (μ - C.simpleRoot i) := fun j => by
  have h := congrArg (fun x => ρ x v) (UhB.H_mul_F_sub k C t j i)
  simp only [map_sub, map_mul, LinearMap.sub_apply, Module.End.mul_apply, hv j, map_smul] at h
  rw [sub_eq_iff_eq_add.1 h, Pi.sub_apply, CartanDatum.simpleRoot]
  rw [Int.cast_sub, sub_smul, map_neg, LinearMap.neg_apply, map_zsmul, LinearMap.smul_apply,
    Int.cast_smul_eq_zsmul k⟦X⟧ (C.cartan j i)]
  abel

/-- A word in the `F_i` applied to a vector of weight `μ` has the weight `μ - ∑ α_i`. -/
theorem map_word_mem {μ : I → ℤ} {e : V} (he : e ∈ hadicWeightSpace ρ μ) (w : List I) :
    ρ (w.map (UhB.F k C t)).prod e ∈ hadicWeightSpace ρ (μ - (w.map C.simpleRoot).sum) := by
  induction w with
  | nil => simpa using he
  | cons i w ih =>
    rw [List.map_cons (f := C.simpleRoot), List.sum_cons, add_comm, ← sub_sub,
      List.map_cons (f := UhB.F k C t), List.prod_cons, map_mul, Module.End.mul_apply]
    exact map_F_mem ρ ih i

/-- The words in the `F_i` applied to a vector. -/
noncomputable def words (e : V) : Submodule k⟦X⟧ V :=
  Submodule.span k⟦X⟧ (Set.range fun w : List I => ρ (w.map (UhB.F k C t)).prod e)

/-- A word applied to a vector lies in the span of the words. -/
theorem word_mem (e : V) (w : List I) : ρ (w.map (UhB.F k C t)).prod e ∈ words ρ e :=
  Submodule.subset_span ⟨w, rfl⟩

/-- An endomorphism that maps every word into the span of the words keeps this span. -/
theorem map_mem_words {e : V} {x : UhB k C t}
    (hx : ∀ w : List I, ρ x (ρ (w.map (UhB.F k C t)).prod e) ∈ words ρ e) :
    ∀ v ∈ words ρ e, ρ x v ∈ words ρ e := fun _ hv =>
  (Submodule.span_le (p := (words ρ e).comap (ρ x))).2 (by rintro _ ⟨w, rfl⟩; exact hx w) hv

/-- The span of the words is stable under the `F_i`. -/
theorem map_F_mem_words (e : V) (i : I) : ∀ v ∈ words ρ e, ρ (UhB.F k C t i) v ∈ words ρ e :=
  map_mem_words ρ fun w => by simpa using word_mem ρ e (i :: w)

/-- The span of the words at a vector of weight `μ` killed by the `E_i` is stable under the
`E_i`. -/
theorem map_E_word_mem [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) V] {μ : I → ℤ} {e : V}
    (he : e ∈ hadicWeightSpace ρ μ) (hE : ∀ i, ρ (UhB.E k C t i) e = 0) (i : I) (w : List I) :
    ρ (UhB.E k C t i) (ρ (w.map (UhB.F k C t)).prod e) ∈ words ρ e := by
  induction w with
  | nil =>
    rw [List.map_nil, List.prod_nil, map_one, Module.End.one_apply, hE]
    exact zero_mem _
  | cons j w ih =>
    have hF := map_F_mem_words ρ e j _ ih
    rw [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply]
    by_cases hij : i = j
    · subst hij
      have h := congrArg (fun x => ρ x (ρ (w.map (UhB.F k C t)).prod e)) (UhB.E_mul_F_sub k C t i)
      simp only [map_sub, map_mul, LinearMap.sub_apply, Module.End.mul_apply] at h
      rw [sub_eq_iff_eq_add.1 h, UhB.cartan_eq_cartanEval,
        UhB.cartanEval_apply_eq_smul ρ (map_word_mem ρ he w i)]
      exact add_mem (Submodule.smul_mem _ _ (word_mem ρ e w)) hF
    · rw [← Module.End.mul_apply, ← map_mul, UhB.E_mul_F_of_ne k C t hij, map_mul,
        Module.End.mul_apply]
      exact hF

/-- **Words in the `F_i` span**: a highest weight module of finite rank is spanned by the words in
the `F_i` applied to a highest weight vector. -/
theorem span_words_eq_top [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) V] [Module.Finite k⟦X⟧ V]
    {μ : I → ℤ} {e : V} (he : IsHadicHighestWeightVector ρ μ e) : words ρ e = ⊤ := by
  refine UhB.eq_top_of_generator_mem ρ
    (fun i => map_mem_words ρ fun w => map_E_word_mem ρ he.mem_weightSpace he.map_E i w)
    (fun i => map_F_mem_words ρ e i) (fun i => map_mem_words ρ fun w => ?_) (v₀ := e) ?_
    he.exists_map_eq
  · rw [map_word_mem ρ he.mem_weightSpace w i]
    exact Submodule.smul_mem _ _ (word_mem ρ e w)
  · simpa using word_mem ρ e []

end Published3.QuantumGroup.HadicHighestWeight
