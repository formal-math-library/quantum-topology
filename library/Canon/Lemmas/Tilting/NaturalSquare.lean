/-
The tensor square of the natural module in rank one, as a module over the quantum group.
-/
import Canon.Lemmas.Tilting.RankOneTensor
import Canon.Lemmas.Tilting.WeightSeparation
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# The tensor square of the natural module as a module, in rank one

Weight vectors and idempotent endomorphisms of `W ⊗ W`, for `W` the Weyl module of highest
weight `1` of a quantum group of rank one.  Nothing here depends on the category of tilting
modules.

* `QuantumGroup.RestrictedUq.weightSpace_le_span_image`: in a representation spanned by
  finitely many weight vectors, each weight space is spanned by the vectors of that weight.
* `Tilting.eq_zero_or_eq_id_of_idempotent_tensorSquare`: when `q ^ 2 = -1` the only idempotent
  endomorphisms of `W ⊗ W` are `0` and the identity.
-/

namespace QuantumGroup.RestrictedUq

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {ζ : kˣ}
  {V : Type*} [AddCommGroup V] [Module k V]
  (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V)

/-- In a representation spanned by finitely many weight vectors `u i`, of weights `wt i`, the
weight space of a weight `z` is spanned by the `u i` with `wt i = z`. -/
theorem weightSpace_le_span_image {ι : Type*} [Fintype ι] (u : ι → V) (wt : ι → I → ℤ)
    (hu : ∀ i, u i ∈ weightSpace ρ (wt i)) (hspan : Submodule.span k (Set.range u) = ⊤)
    (z : I → ℤ) : weightSpace ρ z ≤ Submodule.span k (u '' {i | wt i = z}) := by
  classical
  intro v hv
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1
    (hspan ▸ Submodule.mem_top : v ∈ Submodule.span k (Set.range u))
  have hsplit : ∑ i with wt i = z, c i • u i + ∑ i with ¬ wt i = z, c i • u i = v := by
    rw [Finset.sum_filter_add_sum_filter_not, hc]
  have h1 : ∑ i with ¬ wt i = z, c i • u i ∈ ⨆ y, ⨆ (_ : y ≠ z), weightSpace ρ y :=
    Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
      (Submodule.mem_iSup_of_mem (wt i)
        (Submodule.mem_iSup_of_mem (Finset.mem_filter.1 hi).2 (hu i)))
  have h3 : ∑ i with wt i = z, c i • u i ∈ weightSpace ρ z :=
    Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ((Finset.mem_filter.1 hi).2 ▸ hu i)
  have h2 : ∑ i with ¬ wt i = z, c i • u i ∈ weightSpace ρ z := by
    rw [← eq_sub_iff_add_eq'] at hsplit
    rw [hsplit]
    exact Submodule.sub_mem _ hv h3
  have h0 := Submodule.disjoint_def.1 (iSupIndep_weightSpace ρ z) _ h2 h1
  rw [h0, add_zero] at hsplit
  rw [← hsplit]
  exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨i, (Finset.mem_filter.1 hi).2, rfl⟩)

end QuantumGroup.RestrictedUq

namespace Tilting

open QuantumGroup Module Finset
open scoped TensorProduct

section Square

variable {I : Type*} [Unique I] (C : CartanDatum I) {k : Type*} [Field k] [Algebra ℚ k] (ζ : kˣ)
  (x : I → ℤ) (hx : x default = ((1 : ℕ) : ℤ))

omit [Algebra ℚ k] in
include hx in
/-- The tensor square of the natural module in rank one is spanned by the four vectors
`x_a ⊗ x_b`, `a, b ≤ 1`. -/
theorem span_weylTmul_natural :
    Submodule.span k (Set.range fun p : Fin 2 × Fin 2 =>
      weylTmul C ζ x x (p.1 : ℕ) (p.2 : ℕ)) = ⊤ := by
  suffices H : ∀ t, t ∈ Submodule.span k (Set.range fun p : Fin 2 × Fin 2 =>
      weylTmul C ζ x x (p.1 : ℕ) (p.2 : ℕ)) from eq_top_iff.2 fun t _ => H t
  intro t
  obtain ⟨t, rfl⟩ := (TensorModule.mk k (RestrictedUq (RootDatum.rootLattice C) k ζ)
    (WeylModule C k ζ x) (WeylModule C k ζ x)).surjective t
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | tmul v w =>
    rw [eq_sum_smul_weylVec C k ζ x 1 hx v, eq_sum_smul_weylVec C k ζ x 1 hx w,
      TensorProduct.sum_tmul, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [TensorProduct.tmul_sum, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [TensorProduct.smul_tmul_smul, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)

omit [Algebra ℚ k] in
include hx in
/-- The vector `x_0 ⊗ x_0` of the tensor square of the natural module is not zero: the four
vectors `x_a ⊗ x_b` span a space of dimension four. -/
theorem weylTmul_zero_zero_ne_zero : weylTmul C ζ x x 0 0 ≠ 0 :=
  (linearIndependent_of_top_le_span_of_card_eq_finrank (span_weylTmul_natural C ζ x hx).ge
    (by rw [finrank_tensorModule_weylModule C ζ x x 1 1 hx hx]; rfl)).ne_zero (0, 0)

include hx in
/-- The vector `x_a ⊗ x_b` of the tensor square of the natural module has weight
`2 - 2 a - 2 b`. -/
theorem weylTmul_natural_mem_weightSpace (p : Fin 2 × Fin 2) :
    weylTmul C ζ x x (p.1 : ℕ) (p.2 : ℕ) ∈ RestrictedUq.weightSpace
      (Algebra.lsmul k k (TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ)
        (WeylModule C k ζ x) (WeylModule C k ζ x)) :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k _)
      (fun _ => 2 - 2 * ((p.1 : ℕ) : ℤ) - 2 * ((p.2 : ℕ) : ℤ)) := by
  have h := weylTmul_mem_weightSpace C ζ x x 1 1 hx hx (p.1 : ℕ) (p.2 : ℕ)
  have e : (fun _ : I => ((1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) - 2 * ((p.1 : ℕ) : ℤ) -
      2 * ((p.2 : ℕ) : ℤ)) = fun _ => 2 - 2 * ((p.1 : ℕ) : ℤ) - 2 * ((p.2 : ℕ) : ℤ) := by
    funext i
    norm_num
  rw [e] at h
  exact h

omit [Algebra ℚ k] in
include hx in
/-- The vector `x_a ⊗ x_b` of the tensor square of the natural module vanishes for `a > 1`. -/
theorem weylTmul_natural_eq_zero_left {a : ℕ} (ha : 1 < a) (b : ℕ) :
    weylTmul C ζ x x a b = 0 := by
  rw [weylTmul, weylVec_eq_zero C k ζ x 1 hx ha, TensorProduct.zero_tmul, map_zero]

omit [Algebra ℚ k] in
include hx in
/-- The vector `x_a ⊗ x_b` of the tensor square of the natural module vanishes for `b > 1`. -/
theorem weylTmul_natural_eq_zero_right (a : ℕ) {b : ℕ} (hb : 1 < b) :
    weylTmul C ζ x x a b = 0 := by
  rw [weylTmul, weylVec_eq_zero C k ζ x 1 hx hb, TensorProduct.tmul_zero, map_zero]

include hx in
/-- In the tensor square of the natural module, `F (x_0 ⊗ x_0) = q⁻¹ x_0 ⊗ x_1 + x_1 ⊗ x_0`. -/
theorem F_smul_weylTmul_natural_zero_zero :
    RestrictedUq.F (RootDatum.rootLattice C) k ζ default 1 • weylTmul C ζ x x 0 0 =
      (((ζ ^ C.d default)⁻¹ : kˣ) : k) • weylTmul C ζ x x 0 1 + weylTmul C ζ x x 1 0 := by
  have h := F_smul_weylTmul C ζ x x 1 hx 1 0 0
  rw [sum_range_succ, sum_range_one] at h
  simpa using h

include hx in
/-- In the tensor square of the natural module, `F^(2) (x_0 ⊗ x_0) = x_1 ⊗ x_1`. -/
theorem F_two_smul_weylTmul_natural_zero_zero :
    RestrictedUq.F (RootDatum.rootLattice C) k ζ default 2 • weylTmul C ζ x x 0 0 =
      weylTmul C ζ x x 1 1 := by
  have h := F_smul_weylTmul C ζ x x 1 hx 2 0 0
  rw [sum_range_succ, sum_range_succ, sum_range_one,
    weylTmul_natural_eq_zero_right C ζ x hx _ (by norm_num : 1 < 2 - 0 + 0),
    weylTmul_natural_eq_zero_left C ζ x hx (by norm_num : 1 < 2 + 0)] at h
  simpa using h

include hx in
/-- In the tensor square of the natural module, `E (x_0 ⊗ x_1) = x_0 ⊗ x_0`. -/
theorem E_smul_weylTmul_natural_zero_one :
    RestrictedUq.E (RootDatum.rootLattice C) k ζ default 1 • weylTmul C ζ x x 0 1 =
      weylTmul C ζ x x 0 0 := by
  have h := E_smul_weylTmul_zero_left C ζ x x 1 hx 1 1
  have e : qBinomialInt (ζ ^ C.d default) (((1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) 1 =
      (1 : k) := by
    rw [add_sub_cancel_right, qBinomialInt_natCast, qBinomial_self]
  rw [if_pos le_rfl, e, one_smul, Nat.sub_self] at h
  exact h

include hx in
/-- In the tensor square of the natural module, `E (x_1 ⊗ x_0) = q x_0 ⊗ x_0`. -/
theorem E_smul_weylTmul_natural_one_zero :
    RestrictedUq.E (RootDatum.rootLattice C) k ζ default 1 • weylTmul C ζ x x 1 0 =
      ((ζ ^ C.d default : kˣ) : k) • weylTmul C ζ x x 0 0 := by
  have e : qBinomialInt (ζ ^ C.d default) (((1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) 1 =
      (1 : k) := by
    rw [add_sub_cancel_right, qBinomialInt_natCast, qBinomial_self]
  rw [weylTmul, E_smul_mk_tmul, sum_eq_single 1]
  · rw [Nat.sub_self, Nat.mul_zero, pow_zero, one_smul, RestrictedUq.E_zero, one_smul,
      K_root_pow_smul_weylVec C k ζ x 1 hx, E_smul_weylVec C k ζ x 1 hx, if_pos le_rfl, e,
      one_smul, Nat.sub_self, TensorProduct.tmul_smul, map_smul, weylTmul]
    congr 1
    simp
  · intro s hs hsr
    have hs' := mem_range.1 hs
    rw [weylVec_zero, WeylModule.E_smul_highestWeightVector C k ζ x default (by omega),
      smul_zero, TensorProduct.tmul_zero, smul_zero]
  · intro h
    exact absurd (mem_range.2 (Nat.lt_succ_self 1)) h

include hx in
/-- A vector of weight `0` of the tensor square of the natural module is a combination of
`x_0 ⊗ x_1` and `x_1 ⊗ x_0`. -/
theorem exists_eq_of_mem_weightSpace_zero
    {v : TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ) (WeylModule C k ζ x)
      (WeylModule C k ζ x)}
    (hv : v ∈ RestrictedUq.weightSpace
      (Algebra.lsmul k k (TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ)
        (WeylModule C k ζ x) (WeylModule C k ζ x)) :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k _) (fun _ => 0)) :
    ∃ a b : k, a • weylTmul C ζ x x 0 1 + b • weylTmul C ζ x x 1 0 = v := by
  have h := RestrictedUq.weightSpace_le_span_image _ _ _ (weylTmul_natural_mem_weightSpace C ζ x hx)
    (span_weylTmul_natural C ζ x hx) _ hv
  refine Submodule.mem_span_pair.1 (Submodule.span_mono ?_ h)
  rintro _ ⟨⟨a, b⟩, hp, rfl⟩
  have h0 := congrFun hp default
  fin_cases a <;> fin_cases b <;> simp at h0 ⊢

include hx in
/-- A vector of weight `2` of the tensor square of the natural module is a multiple of
`x_0 ⊗ x_0`. -/
theorem exists_eq_of_mem_weightSpace_two
    {v : TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ) (WeylModule C k ζ x)
      (WeylModule C k ζ x)}
    (hv : v ∈ RestrictedUq.weightSpace
      (Algebra.lsmul k k (TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ)
        (WeylModule C k ζ x) (WeylModule C k ζ x)) :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k _) (fun _ => 2)) :
    ∃ c : k, c • weylTmul C ζ x x 0 0 = v := by
  have h := RestrictedUq.weightSpace_le_span_image _ _ _ (weylTmul_natural_mem_weightSpace C ζ x hx)
    (span_weylTmul_natural C ζ x hx) _ hv
  refine Submodule.mem_span_singleton.1 (Submodule.span_mono ?_ h)
  rintro _ ⟨⟨a, b⟩, hp, rfl⟩
  have h0 := congrFun hp default
  fin_cases a <;> fin_cases b <;> simp at h0 ⊢

include hx in
/-- When `q ^ 2 = -1`, an idempotent endomorphism of the tensor square of the natural module
that kills `x_0 ⊗ x_0` is zero. -/
theorem eq_zero_of_idempotent_of_apply_weylTmul_eq_zero
    (hq : ((ζ ^ C.d default : kˣ) : k) ^ 2 = -1)
    (f : TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ) (WeylModule C k ζ x)
        (WeylModule C k ζ x) →ₗ[k]
      TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ) (WeylModule C k ζ x)
        (WeylModule C k ζ x))
    (hf : ∀ (a : RestrictedUq (RootDatum.rootLattice C) k ζ) t, f (a • t) = a • f t)
    (hff : ∀ t, f (f t) = f t) (h0 : f (weylTmul C ζ x x 0 0) = 0) : f = 0 := by
  have hrep : Hopf.IsRepHom
      (Algebra.lsmul k k (TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ)
        (WeylModule C k ζ x) (WeylModule C k ζ x)) :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k _)
      (Algebra.lsmul k k (TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ)
        (WeylModule C k ζ x) (WeylModule C k ζ x))) f :=
    fun a => LinearMap.ext fun t => hf a t
  have h11 : f (weylTmul C ζ x x 1 1) = 0 := by
    rw [← F_two_smul_weylTmul_natural_zero_zero C ζ x hx, hf, h0, smul_zero]
  have h10 : f (weylTmul C ζ x x 1 0) =
      -((((ζ ^ C.d default)⁻¹ : kˣ) : k) • f (weylTmul C ζ x x 0 1)) := by
    have h := congrArg f (F_smul_weylTmul_natural_zero_zero C ζ x hx)
    rw [hf, h0, smul_zero, map_add, map_smul] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  obtain ⟨α, β, hu⟩ : ∃ α β : k, α • weylTmul C ζ x x 0 1 + β • weylTmul C ζ x x 1 0 =
      f (weylTmul C ζ x x 0 1) :=
    exists_eq_of_mem_weightSpace_zero C ζ x hx (RestrictedUq.map_weightSpace_le hrep _
      ⟨_, weylTmul_natural_mem_weightSpace C ζ x hx (0, 1), rfl⟩)
  have hE : (α + β * ((ζ ^ C.d default : kˣ) : k)) • weylTmul C ζ x x 0 0 = 0 := by
    have h : RestrictedUq.E (RootDatum.rootLattice C) k ζ default 1 •
          (α • weylTmul C ζ x x 0 1 + β • weylTmul C ζ x x 1 0) =
        RestrictedUq.E (RootDatum.rootLattice C) k ζ default 1 • f (weylTmul C ζ x x 0 1) :=
      congrArg _ hu
    rw [smul_add, smul_comm _ α, smul_comm _ β, E_smul_weylTmul_natural_zero_one C ζ x hx,
      E_smul_weylTmul_natural_one_zero C ζ x hx, ← hf,
      E_smul_weylTmul_natural_zero_one C ζ x hx, h0, smul_smul, ← add_smul] at h
    exact h
  have hαβ : α + β * ((ζ ^ C.d default : kˣ) : k) = 0 :=
    (smul_eq_zero.1 hE).resolve_right (weylTmul_zero_zero_ne_zero C ζ x hx)
  have hqi : (((ζ ^ C.d default)⁻¹ : kˣ) : k) = -((ζ ^ C.d default : kˣ) : k) := by
    have h1 : ((ζ ^ C.d default : kˣ) : k) * (((ζ ^ C.d default)⁻¹ : kˣ) : k) = 1 :=
      Units.mul_inv _
    linear_combination (((ζ ^ C.d default)⁻¹ : kˣ) : k) * hq - ((ζ ^ C.d default : kˣ) : k) * h1
  have h01 : f (weylTmul C ζ x x 0 1) = 0 := by
    have h := hff (weylTmul C ζ x x 0 1)
    nth_rewrite 1 [← hu] at h
    rw [map_add, map_smul, map_smul, h10, smul_neg, smul_smul, ← sub_eq_add_neg, ← sub_smul,
      hqi, mul_neg, sub_neg_eq_add, hαβ, zero_smul] at h
    exact h.symm
  refine LinearMap.ext_on_range (span_weylTmul_natural C ζ x hx) ?_
  rintro ⟨a, b⟩
  fin_cases a <;> fin_cases b
  · exact h0
  · exact h01
  · exact h10.trans (by rw [h01, smul_zero, neg_zero]; rfl)
  · exact h11

include hx in
/-- When `q ^ 2 = -1` the only idempotent endomorphisms of the tensor square of the natural
module in rank one are `0` and the identity: the tensor square is indecomposable. -/
theorem eq_zero_or_eq_id_of_idempotent_tensorSquare
    (hq : ((ζ ^ C.d default : kˣ) : k) ^ 2 = -1)
    (f : TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ) (WeylModule C k ζ x)
        (WeylModule C k ζ x) →ₗ[k]
      TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ) (WeylModule C k ζ x)
        (WeylModule C k ζ x))
    (hf : ∀ (a : RestrictedUq (RootDatum.rootLattice C) k ζ) t, f (a • t) = a • f t)
    (hff : ∀ t, f (f t) = f t) : f = 0 ∨ f = LinearMap.id := by
  have hrep : Hopf.IsRepHom
      (Algebra.lsmul k k (TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ)
        (WeylModule C k ζ x) (WeylModule C k ζ x)) :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k _)
      (Algebra.lsmul k k (TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ)
        (WeylModule C k ζ x) (WeylModule C k ζ x))) f :=
    fun a => LinearMap.ext fun t => hf a t
  obtain ⟨c, hc⟩ : ∃ c : k, c • weylTmul C ζ x x 0 0 = f (weylTmul C ζ x x 0 0) :=
    exists_eq_of_mem_weightSpace_two C ζ x hx (RestrictedUq.map_weightSpace_le hrep _
      ⟨_, weylTmul_natural_mem_weightSpace C ζ x hx (0, 0), rfl⟩)
  have hc2 : c * (c - 1) = 0 := by
    have h := hff (weylTmul C ζ x x 0 0)
    rw [← hc, map_smul, ← hc, smul_smul] at h
    have h' : (c * (c - 1)) • weylTmul C ζ x x 0 0 = 0 := by
      rw [mul_sub, mul_one, sub_smul, h, sub_self]
    exact (smul_eq_zero.1 h').resolve_right (weylTmul_zero_zero_ne_zero C ζ x hx)
  rcases mul_eq_zero.1 hc2 with h | h
  · left
    refine eq_zero_of_idempotent_of_apply_weylTmul_eq_zero C ζ x hx hq f hf hff ?_
    rw [← hc, h, zero_smul]
  · right
    have h1 := eq_zero_of_idempotent_of_apply_weylTmul_eq_zero C ζ x hx hq (LinearMap.id - f)
      (fun a t => by
        rw [LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.id_apply, hf,
          smul_sub])
      (fun t => by
        simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub, hff, sub_self, sub_zero])
      (by rw [LinearMap.sub_apply, LinearMap.id_apply, ← hc, sub_eq_zero.1 h, one_smul,
        sub_self])
    exact (sub_eq_zero.1 h1).symm

include hx in
/-- Every weight of the tensor square of the natural module is `2 - 2 a - 2 b` for some
`a, b ≤ 1`. -/
theorem exists_eq_of_weightSpace_tensorSquare_ne_bot {y : I → ℤ}
    (hy : RestrictedUq.weightSpace
      (Algebra.lsmul k k (TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ)
        (WeylModule C k ζ x) (WeylModule C k ζ x)) :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k _) y ≠ ⊥) :
    ∃ p : Fin 2 × Fin 2, (fun _ => 2 - 2 * ((p.1 : ℕ) : ℤ) - 2 * ((p.2 : ℕ) : ℤ)) = y := by
  by_contra hcon
  push Not at hcon
  refine hy (eq_bot_iff.2 fun v hv => ?_)
  have h := RestrictedUq.weightSpace_le_span_image _ _ _
    (weylTmul_natural_mem_weightSpace C ζ x hx) (span_weylTmul_natural C ζ x hx) _ hv
  have hempty : {p : Fin 2 × Fin 2 |
      (fun _ : I => 2 - 2 * ((p.1 : ℕ) : ℤ) - 2 * ((p.2 : ℕ) : ℤ)) = y} = ∅ :=
    Set.eq_empty_of_forall_notMem fun p hp => hcon p hp
  rw [hempty, Set.image_empty, Submodule.span_empty] at h
  exact h

include hx in
/-- The weight `2` is a weight of the tensor square of the natural module. -/
theorem weightSpace_tensorSquare_two_ne_bot :
    RestrictedUq.weightSpace
      (Algebra.lsmul k k (TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ)
        (WeylModule C k ζ x) (WeylModule C k ζ x)) :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k _) (fun _ => 2) ≠ ⊥ := by
  intro hbot
  have h := weylTmul_natural_mem_weightSpace C ζ x hx (0, 0)
  have e : (fun _ : I => (2 : ℤ) - 2 * (((0, 0) : Fin 2 × Fin 2).1 : ℕ) -
      2 * (((0, 0) : Fin 2 × Fin 2).2 : ℕ)) = fun _ => 2 := by
    funext i
    norm_num
  rw [e, hbot] at h
  exact weylTmul_zero_zero_ne_zero C ζ x hx h

end Square

end Tilting
