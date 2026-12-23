/-
The dual of a finitely generated object of `Rep_q(G)`: grading and action.
-/
import Canon.Lemmas.LinearAlgebra.ProjectiveCoevaluation
import Canon.Lemmas.QuantumGroup.IntegerBinomial
import Canon.Lemmas.QuantumGroup.LusztigRep.Antipode
import Canon.Lemmas.QuantumGroup.LusztigRep.Grading
import Canon.Lemmas.QuantumGroup.RestrictedRelations

/-!
# The dual of a finitely generated object of `Rep_q(G)`

Let `V` be an object of `Rep_q(G)`.  The quantum group acts on the dual module `V*` through the
antipode, `(a • f) v = f (S a • v)` (`RestrictedUq.contragredient`), and `V*` has the submodules
`V.dualWeight x` of the linear forms that vanish on the graded pieces of `V` of every degree but
`-x`.  This file proves that these data satisfy the conditions asked of an object of
`Rep_q(G)`; the dual module is the sum of the `V.dualWeight x` when `V` is finitely generated.
-/

universe u

namespace QuantumGroup

/-- The reflection formula for Gaussian binomial coefficients with an integer upper argument:
`[t - 1 - m choose t] = (-1)^t [m choose t]`. -/
theorem qBinomialInt_sub_one_sub {R : Type*} [CommRing R] (v : Rˣ) (m : ℤ) (t : ℕ) :
    qBinomialInt v ((t : ℤ) - 1 - m) t = (-1) ^ t * qBinomialInt v m t := by
  rcases lt_or_ge m 0 with hm | hm
  · obtain ⟨p, rfl⟩ : ∃ p : ℕ, m = -((p : ℤ) + 1) := ⟨(-m - 1).toNat, by omega⟩
    have e : (t : ℤ) - 1 - -((p : ℤ) + 1) = ((p + t : ℕ) : ℤ) := by push_cast; ring
    rw [e, qBinomialInt_natCast, qBinomialInt_neg_succ, ← mul_assoc, ← mul_pow, neg_one_mul,
      neg_neg, one_pow, one_mul]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n := ⟨m.toNat, by omega⟩
    rw [qBinomialInt_natCast]
    rcases lt_or_ge n t with hn | hn
    · have e : (t : ℤ) - 1 - n = ((t - 1 - n : ℕ) : ℤ) := by omega
      rw [e, qBinomialInt_natCast, qBinomial_eq_zero_of_lt v (by omega),
        qBinomial_eq_zero_of_lt v hn, mul_zero]
    · have e : (t : ℤ) - 1 - n = -(((n - t : ℕ) : ℤ) + 1) := by omega
      rw [e, qBinomialInt_neg_succ, Nat.sub_add_cancel hn]

namespace LusztigRep

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}
  (V : LusztigRep G k q)

/-- The graded piece of degree `x` of the dual of an object `V` of `Rep_q(G)`: the linear forms
on `V` that vanish on the graded piece of `V` of every degree other than `-x`. -/
def dualWeight (x : Λ) : Submodule k (Module.Dual k V.V) where
  carrier := {f | ∀ y, y ≠ -x → ∀ v ∈ V.weight y, f v = 0}
  add_mem' hf hg y hy v hv := by
    rw [LinearMap.add_apply, hf y hy v hv, hg y hy v hv, add_zero]
  zero_mem' _ _ _ _ := rfl
  smul_mem' c f hf y hy v hv := by
    rw [LinearMap.smul_apply, hf y hy v hv, smul_zero]

/-- A linear form of degree `x` on `V` is determined by its values on the vectors of degree
`-x`. -/
theorem dualWeight_ext {x : Λ} {f g : Module.Dual k V.V} (hf : f ∈ V.dualWeight x)
    (hg : g ∈ V.dualWeight x) (h : ∀ v ∈ V.weight (-x), f v = g v) : f = g := by
  refine V.linearMap_ext fun y v hv => ?_
  by_cases hy : y = -x
  · subst hy
    exact h v hv
  · rw [hf y hy v hv, hg y hy v hv]

/-- The graded pieces of the dual are independent. -/
theorem iSupIndep_dualWeight : iSupIndep V.dualWeight := by
  intro x
  rw [Submodule.disjoint_def]
  intro f hf hf'
  have hzero : ∀ g ∈ ⨆ (y) (_ : y ≠ x), V.dualWeight y, ∀ v ∈ V.weight (-x), g v = 0 := by
    intro g hg v hv
    have hle : (⨆ (y) (_ : y ≠ x), V.dualWeight y) ≤
        LinearMap.ker (LinearMap.applyₗ (R := k) (M₂ := k) v) :=
      iSup₂_le fun y hy g' hg' => hg' (-x) (fun h => hy (neg_injective h).symm) v hv
    exact hle hg
  exact V.dualWeight_ext hf (V.dualWeight x).zero_mem fun v hv => hzero f hf' v hv

/-- The composite of a linear form with the projection onto the graded piece of degree `y` is
a linear form of degree `-y`. -/
theorem comp_proj_mem_dualWeight (f : Module.Dual k V.V) (y : Λ) :
    f ∘ₗ V.proj y ∈ V.dualWeight (-y) := by
  intro z hz v hv
  rw [neg_neg] at hz
  rw [LinearMap.comp_apply, V.proj_of_mem_of_ne hv hz, map_zero]

/-- The dual of a finitely generated object of `Rep_q(G)` is the sum of its graded pieces. -/
theorem iSup_dualWeight [Module.Finite k V.V] : ⨆ x, V.dualWeight x = ⊤ := by
  obtain ⟨S, hS⟩ := V.exists_finset_weight
  refine top_le_iff.1 fun f _ => ?_
  have hf : f = ∑ y ∈ S, f ∘ₗ V.proj y := by
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.sum_apply]
    simp_rw [LinearMap.comp_apply]
    rw [← map_sum, ← LinearMap.sum_apply, V.sum_proj hS, LinearMap.id_apply]
  rw [hf]
  exact Submodule.sum_mem _ fun y _ =>
    Submodule.mem_iSup_of_mem (-y) (V.comp_proj_mem_dualWeight f y)

/-- On the dual, `K_μ` multiplies the linear forms of degree `x` by `q ^ ⟨x, μ⟩`. -/
theorem contragredient_K_apply (μ : Λ →+ ℤ) (x : Λ) (f : Module.Dual k V.V)
    (hf : f ∈ V.dualWeight x) :
    RestrictedUq.contragredient V.ρ (RestrictedUq.K G.latticeDatum k q μ) f =
      ((q ^ μ x : kˣ) : k) • f := by
  refine V.linearMap_ext fun y v hv => ?_
  rw [RestrictedUq.contragredient_apply_apply, RestrictedUq.antipodeHom_K,
    MulOpposite.unop_op, V.K_apply (-μ) y v hv, map_smul, LinearMap.smul_apply]
  by_cases hy : y = -x
  · subst hy
    rw [AddMonoidHom.neg_apply, map_neg, neg_neg]
  · rw [hf y hy v hv, smul_zero, smul_zero]

/-- On the dual, `[K_i; c choose t]` multiplies the linear forms of degree `x` by the Gaussian
binomial coefficient `[⟨x, α_i^∨⟩ + c choose t]`. -/
theorem contragredient_kBinomial_apply (i : I) (c : ℤ) (t : ℕ) (x : Λ)
    (f : Module.Dual k V.V) (hf : f ∈ V.dualWeight x) :
    RestrictedUq.contragredient V.ρ (RestrictedUq.kBinomial G.latticeDatum k q i c t) f =
      qBinomialInt (q ^ G.cartan.d i) (G.coroot i x + c) t • f := by
  refine V.linearMap_ext fun y v hv => ?_
  rw [RestrictedUq.contragredient_apply_apply, RestrictedUq.antipodeHom_kBinomial,
    MulOpposite.unop_op, map_zsmul, LinearMap.smul_apply, V.kBinomial_apply i _ t y v hv,
    map_zsmul, map_smul, LinearMap.smul_apply]
  by_cases hy : y = -x
  · subst hy
    have e : G.coroot i (-x) + ((t : ℤ) - 1 - c) = (t : ℤ) - 1 - (G.coroot i x + c) := by
      rw [map_neg]; ring
    rw [e, qBinomialInt_sub_one_sub, ← Int.cast_smul_eq_zsmul k, smul_smul, smul_eq_mul,
      smul_eq_mul, ← mul_assoc]
    push_cast
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  · rw [hf y hy v hv, smul_zero, smul_zero, smul_zero]

/-- A power of `K_μ` preserves the graded pieces. -/
theorem rho_K_pow_mem (μ : Λ →+ ℤ) (n : ℕ) (y : Λ) (v : V.V) (hv : v ∈ V.weight y) :
    V.ρ (RestrictedUq.K G.latticeDatum k q μ ^ n) v ∈ V.weight y := by
  induction n with
  | zero => rwa [pow_zero, map_one]
  | succ n ih =>
    rw [pow_succ, map_mul, Module.End.mul_apply, V.K_apply μ y v hv, map_smul]
    exact (V.weight y).smul_mem _ ih

/-- On the dual, `E_i^(r)` raises the degree by `r α_i`. -/
theorem contragredient_E_mem (i : I) (r : ℕ) (x : Λ) (f : Module.Dual k V.V)
    (hf : f ∈ V.dualWeight x) :
    RestrictedUq.contragredient V.ρ (RestrictedUq.E G.latticeDatum k q i r) f ∈
      V.dualWeight (x + r • G.root i) := by
  intro y hy v hv
  rw [RestrictedUq.contragredient_apply_apply, RestrictedUq.antipodeHom_E, MulOpposite.unop_op,
    map_smul, LinearMap.smul_apply, map_smul, map_mul, Module.End.mul_apply]
  have h1 := V.E_mem i r y _ (V.rho_K_pow_mem (-G.latticeDatum.root i) r y v hv)
  rw [hf (y + r • G.root i) (fun h => hy (by rw [neg_add, ← h]; abel)) _ h1, smul_zero]

/-- On the dual, `F_i^(r)` lowers the degree by `r α_i`. -/
theorem contragredient_F_mem (i : I) (r : ℕ) (x : Λ) (f : Module.Dual k V.V)
    (hf : f ∈ V.dualWeight x) :
    RestrictedUq.contragredient V.ρ (RestrictedUq.F G.latticeDatum k q i r) f ∈
      V.dualWeight (x - r • G.root i) := by
  intro y hy v hv
  rw [RestrictedUq.contragredient_apply_apply, RestrictedUq.antipodeHom_F, MulOpposite.unop_op,
    map_smul, LinearMap.smul_apply, map_smul, map_mul, Module.End.mul_apply]
  have h1 := V.rho_K_pow_mem (G.latticeDatum.root i) r _ _ (V.F_mem i r y v hv)
  rw [hf (y - r • G.root i) (fun h => hy (by rw [neg_sub, sub_eq_add_neg, ← h]; abel)) _ h1,
    smul_zero]

/-- On the dual of a finitely generated object, only finitely many divided powers of `E_i` do
not kill a given linear form. -/
theorem finite_contragredient_E [Module.Finite k V.V] (i : I) (f : Module.Dual k V.V) :
    {r : ℕ | RestrictedUq.contragredient V.ρ (RestrictedUq.E G.latticeDatum k q i r) f ≠
      0}.Finite := by
  refine (V.finite_rho_E i).subset fun r hr h0 => hr (LinearMap.ext fun v => ?_)
  rw [RestrictedUq.contragredient_apply_apply, RestrictedUq.antipodeHom_E, MulOpposite.unop_op,
    map_smul, LinearMap.smul_apply, map_mul, h0, zero_mul, LinearMap.zero_apply, smul_zero,
    map_zero, LinearMap.zero_apply]

/-- On the dual of a finitely generated object, only finitely many divided powers of `F_i` do
not kill a given linear form. -/
theorem finite_contragredient_F [Module.Finite k V.V] (i : I) (f : Module.Dual k V.V) :
    {r : ℕ | RestrictedUq.contragredient V.ρ (RestrictedUq.F G.latticeDatum k q i r) f ≠
      0}.Finite := by
  refine (V.finite_rho_F i).subset fun r hr h0 => hr (LinearMap.ext fun v => ?_)
  rw [RestrictedUq.contragredient_apply_apply, RestrictedUq.antipodeHom_F, MulOpposite.unop_op,
    map_smul, LinearMap.smul_apply, map_mul, h0, mul_zero, LinearMap.zero_apply, smul_zero,
    map_zero, LinearMap.zero_apply]

/-- A linear form of degree `a` vanishes on the vectors of degree `b` unless `a + b = 0`: the
evaluation `V* ⊗ V → k` preserves the grading. -/
theorem apply_eq_zero_of_mem_dualWeight {a b : Λ} (hab : a + b ≠ 0) {f : Module.Dual k V.V}
    (hf : f ∈ V.dualWeight a) {v : V.V} (hv : v ∈ V.weight b) : f v = 0 :=
  hf b (fun h => hab (by rw [h, add_neg_cancel])) v hv

open TensorProduct in
/-- The coevaluation element of a finitely generated projective object `V` of `Rep_q(G)` lies in
every submodule of `V ⊗ V*` that contains the tensors `v ⊗ f` with `v` of degree `a` and `f` of
degree `-a`: the coevaluation `k → V ⊗ V*` preserves the grading. -/
theorem projectiveCoevaluationElement_mem [Module.Finite k V.V] [Module.Projective k V.V]
    {P : Submodule k (V.V ⊗[k] Module.Dual k V.V)}
    (hP : ∀ a, ∀ v ∈ V.weight a, ∀ f ∈ V.dualWeight (-a), v ⊗ₜ[k] f ∈ P) :
    Module.projectiveCoevaluationElement k V.V ∈ P := by
  obtain ⟨S, hS⟩ := V.exists_finset_weight
  rw [Module.projectiveCoevaluationElement_eq_sum k V.V S V.proj
    (fun y _ => V.proj_comp_proj y) (V.sum_proj hS)]
  refine Submodule.sum_mem _ fun y _ => ?_
  generalize Module.projectiveCoevaluationElement k V.V = t
  induction t using TensorProduct.induction_on with
  | zero =>
    rw [map_zero]
    exact P.zero_mem
  | tmul v f =>
    rw [TensorProduct.map_tmul]
    exact hP y _ (V.proj_mem y v) _ (V.comp_proj_mem_dualWeight f y)
  | add s s' hs hs' =>
    rw [map_add]
    exact P.add_mem hs hs'

end LusztigRep

end QuantumGroup
