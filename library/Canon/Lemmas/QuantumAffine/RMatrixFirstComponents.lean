import Canon.Lemmas.QuantumAffine.NodeZeroPairs
import Canon.Lemmas.QuantumAffine.RaisingIntertwiner

/-!
# The first components of an R-matrix family

For `C` indecomposable of finite type and `q` generic, the component of an R-matrix family at the
simple root of any node `o` of the affine diagram, the node `0` included, is
`-(q_o - q_o⁻¹) e_o ⊗ f_o`.

## Main statements

* `QuantumGroup.QuantumAffine.IsRaisingIntertwiner.apply_single`.
-/

open TensorProduct

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- The parameter `q_o` of a node of the affine diagram. -/
noncomputable abbrev nodeParameter (C : CartanDatum I) (q : ℂˣ) : Option I → ℂˣ
  | none => q ^ (C.rootNorm C.highestRoot / 2)
  | some i => qPow C q i

/-- The commutator, and the nonvanishing, at every node of the affine diagram. -/
theorem IsNodeZeroPair.node_relations (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) {e₀ : borel C q} {f₀ : QuantumLoop C q}
    (h : IsNodeZeroPair C q e₀ f₀) (o : Option I) :
    ((nodeE C q e₀ o : QuantumLoop C q) * nodeF C q f₀ o -
        nodeF C q f₀ o * (nodeE C q e₀ o : QuantumLoop C q) =
      ((nodeParameter C q o : ℂ) - ((nodeParameter C q o)⁻¹ : ℂˣ))⁻¹ •
        ((nodeK C q 1 o : QuantumLoop C q) - (nodeK C q (-1) o : QuantumLoop C q))) ∧
      (nodeE C q e₀ o : QuantumLoop C q) ≠ 0 ∧
      (nodeK C q 1 o : QuantumLoop C q) ≠ (nodeK C q (-1) o : QuantumLoop C q) ∧
      (nodeParameter C q o : ℂ) - ((nodeParameter C q o)⁻¹ : ℂˣ) ≠ 0 := by
  have hqi : ∀ i, ¬ IsOfFinOrder (qPow C q i) := fun i h => hq (h.of_pow (C.d_pos i).ne')
  cases o with
  | some i =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · show toLoop C q (x C q 1 i 0) * toLoop C q (x C q (-1) i 0) -
          toLoop C q (x C q (-1) i 0) * toLoop C q (x C q 1 i 0) = _
      rw [← map_mul, ← map_mul, ← map_sub, x_zero_commutator, map_smul, map_sub]
      rfl
    · simpa [nodeE, Borel.e] using toLoop_x_pos_pow_ne_zero hC hq i 0 1
    · show toLoop C q (k C q 1 i) ≠ toLoop C q (k C q (-1) i)
      have hne := toLoop_kWeight_ne hC hq (ν := Pi.single i 1) (i := i)
        (by simp [C.toWeight_single, CartanDatum.simpleRoot, C.cartan_diag])
      rw [← Pi.single_neg, kWeight_single, kWeight_single, zpow_neg_one, zpow_one] at hne
      exact hne.symm
    · rw [Units.val_inv_eq_inv_val]; exact sub_inv_ne_zero_of_not_isOfFinOrder (hqi i)
  | none =>
    obtain ⟨l, j, hpath, -, -, hcom⟩ := h
    obtain ⟨i, hi, -⟩ := C.exists_rootNorm_eq_and_dvd_form (hC.isGreatest_highestRoot hind).1
    have hk : (Borel.kZero C q 1 : QuantumLoop C q) ≠ (Borel.kZero C q (-1) : QuantumLoop C q) := by
      rw [coe_kZero hpath, coe_kZero hpath, neg_neg]
      exact toLoop_kTheta_ne hC hind hq hpath
    have hv : (nodeParameter C q none : ℂ) - ((nodeParameter C q none)⁻¹ : ℂˣ) ≠ 0 := by
      simp only [nodeParameter]
      rw [hi, Int.mul_ediv_cancel_left _ two_ne_zero, zpow_natCast, Units.val_inv_eq_inv_val]
      exact sub_inv_ne_zero_of_not_isOfFinOrder (hqi i)
    rw [← eq_inv_smul_iff₀ (by simpa only [nodeParameter] using hv)] at hcom
    refine ⟨hcom, fun h0 => ?_, hk, hv⟩
    simp only [nodeE] at h0
    rw [h0, zero_mul, mul_zero, sub_zero, eq_comm, smul_eq_zero, sub_eq_zero] at hcom
    exact hcom.elim (inv_ne_zero hv) hk

/-- **`Θ_{α_o} = -(q_o - q_o⁻¹) e_o ⊗ f_o`** at every node of the affine diagram. -/
theorem IsRaisingIntertwiner.apply_single (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) {e₀ : borel C q} {f₀ : QuantumLoop C q}
    {Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q} (h : IsRaisingIntertwiner C q e₀ f₀ Θ)
    (o : Option I) :
    Θ (Pi.single o 1) = (-((nodeParameter C q o : ℂ) - ((nodeParameter C q o)⁻¹ : ℂˣ))) •
      (nodeE C q e₀ o ⊗ₜ[ℂ] nodeF C q f₀ o) := by
  obtain ⟨hpair, hone, hspan, hrel⟩ := h
  obtain ⟨hcom, he, hk, hv⟩ := hpair.node_relations hC hind hq o
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c • (nodeE C q e₀ o ⊗ₜ[ℂ] nodeF C q f₀ o) = Θ (Pi.single o 1) := by
    refine Submodule.mem_span_singleton.1 ((Submodule.span_le.2 ?_) (hspan _))
    rintro _ ⟨l, l', hl, hl', rfl⟩
    have key : ∀ l : List (Option I),
        (∀ p, l.count p = (Pi.single o 1 : Option I → ℕ) p) → l = [o] := by
      intro l hl
      have hmem : ∀ p ∈ l, p = o := fun p hp => by
        by_contra hne
        have := List.count_pos_iff.2 hp
        rw [hl, Pi.single_eq_of_ne hne] at this
        omega
      have hlen := hl o
      rw [Pi.single_eq_same, List.count_eq_length.2 fun p hp => (hmem p hp).symm] at hlen
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hlen
      rw [hmem a (List.mem_singleton_self a)]
    rw [key l hl, key l' hl']
    simp [Submodule.mem_span_singleton_self]
  have e := hrel (Pi.single o 1) o
  rw [IntertwinesCoproduct, if_neg (by simp), show (Pi.single o 1 - Pi.single o 1 : Option I → ℕ) = 0 from
    funext fun p => Nat.sub_self _, hone, ← hc] at e
  simp only [one_mul, mul_one, smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
    mul_smul_comm, ← tmul_smul, ← tmul_add] at e
  set E : QuantumLoop C q := (nodeE C q e₀ o : QuantumLoop C q)
  set F := nodeF C q f₀ o
  set w := (nodeParameter C q o : ℂ) - ((nodeParameter C q o)⁻¹ : ℂˣ)
  have hy : c • (F * E) + (nodeK C q (-1) o : QuantumLoop C q) -
      (c • (E * F) + (nodeK C q 1 o : QuantumLoop C q)) = 0 := by
    by_contra hy
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℂ
      (x := nodeE C q e₀ o) fun h => he (congrArg Subtype.val h)
    refine hy ?_
    have := congrArg ((TensorProduct.lid ℂ (QuantumLoop C q)).toLinearMap ∘ₗ
      LinearMap.rTensor (QuantumLoop C q) φ) e
    simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
      TensorProduct.lid_tmul, hφ, one_smul] at this
    exact sub_eq_zero.2 this
  have hneg : F * E = E * F - w⁻¹ • ((nodeK C q 1 o : QuantumLoop C q) -
      (nodeK C q (-1) o : QuantumLoop C q)) := by
    rw [← hcom, sub_sub_cancel]
  rw [hneg] at hy
  have h2 : (-(c * w⁻¹) - 1) • ((nodeK C q 1 o : QuantumLoop C q) -
      (nodeK C q (-1) o : QuantumLoop C q)) = 0 := by
    linear_combination (norm := module) hy
  have h3 := (smul_eq_zero.1 h2).resolve_right (sub_ne_zero.2 hk)
  rw [← hc]
  congr 1
  field_simp at h3
  linear_combination -h3

end QuantumGroup.QuantumAffine
