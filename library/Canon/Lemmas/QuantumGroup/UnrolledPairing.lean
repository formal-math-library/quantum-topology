/-
The modules `σ ^ t` of the unrolled quantum group of `sl(2)`: their degree, and their double
braiding with a homogeneous weight module.
-/
import Canon.QuantumGroup.UnrolledBraiding
import Canon.QuantumGroup.UnrolledSimple
import Canon.Lemmas.QuantumGroup.UnrolledSimplicity
import Canon.RelativeModular.SmallSet

/-!
# The pairing of the degrees of weight modules of `U_q^H sl(2)` with the modules `σ ^ t`

At `q = exp (π i / r)` the one-dimensional module `σ ^ t` has weight `ω_t = 2 t r'`, where
`r' = r` for odd `r` and `r' = r / 2` for even `r`; it is a multiple of `r` and an even integer.
Hence `σ ^ t` has degree `0` in `ℂ / 2ℤ`, and the double braiding of `σ ^ t` with a weight module
`V` of degree `g` is the scalar `ψ (g, t) = q ^ (μ ω_t)`, for any `μ` in the class `g`.

## Main definitions and results

* `QuantumGroup.UnrolledSl2.WeightModuleB.isSmallSymmetric_range_intCast`: the classes of the
  integers form a small symmetric subset of `ℂ / 2ℤ`.
* `QuantumGroup.UnrolledSl2.WeightModuleB.hasDegree_sigmaModule`: `σ ^ t` has degree `0`.
* `QuantumGroup.UnrolledSl2.WeightModuleB.sigmaPairing`: the pairing `ψ`.
* `QuantumGroup.UnrolledSl2.WeightModuleB.braiding_comp_braiding_sigmaModule`: the double braiding
  `c_{σ ^ t, V} ∘ c_{V, σ ^ t}` is `ψ (g, t)` on a module `V` of degree `g`.
* `QuantumGroup.UnrolledSl2.WeightModuleB.exists_pairing`: the pairing is multiplicative in each
  argument and gives the double braidings.
-/

open scoped TensorProduct Pointwise
open CategoryTheory MonoidalCategory

namespace QuantumGroup

namespace UnrolledSl2

namespace WeightModuleB

/-- The classes of the integers form a small symmetric subset of `ℂ / 2ℤ`: the set is stable
under negation, and finitely many of its translates do not cover `ℂ / 2ℤ`, because two of the
classes of `0, i, 2 i, …` would lie in one translate. -/
theorem isSmallSymmetric_range_intCast :
    RelativeModular.IsSmallSymmetric
      (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) := by
  classical
  refine ⟨?_, fun s hs => ?_⟩
  · ext x
    rw [Set.mem_neg]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨-n, ?_⟩
      show (((-n : ℤ) : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = x
      rw [Int.cast_neg, QuotientAddGroup.mk_neg]
      exact neg_eq_iff_eq_neg.mpr hn
    · rintro ⟨n, rfl⟩
      refine ⟨-n, ?_⟩
      show (((-n : ℤ) : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = -((n : ℂ) : ℂ ⧸ _)
      rw [Int.cast_neg, QuotientAddGroup.mk_neg]
  · have hmem : ∀ j : Fin (s.card + 1), ∃ g ∈ s, ∃ n : ℤ,
        g + ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) =
          (((j : ℕ) * Complex.I : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
      intro j
      have h1 : ((((j : ℕ) * Complex.I : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) ∈
          ⋃ g ∈ s, g +ᵥ Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :=
        hs ▸ Set.mem_univ _
      obtain ⟨g, hg, y, ⟨n, rfl⟩, hy⟩ : ∃ g ∈ s, ∃ y ∈ Set.range fun n : ℤ =>
          ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)), g +ᵥ y = _ := by
        simpa only [Set.mem_iUnion, Set.mem_vadd_set, exists_prop] using h1
      exact ⟨g, hg, n, hy⟩
    choose f hf n hn using hmem
    obtain ⟨j, j', hjj, hff⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun j => (⟨f j, hf j⟩ : s)) (by simp)
    have hfeq : f j = f j' := congrArg Subtype.val hff
    have h3 : ((((j : ℕ) * Complex.I - (j' : ℕ) * Complex.I - ((n j : ℂ) - n j') : ℂ)) :
        ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = 0 := by
      rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, ← hn j,
        ← hn j', hfeq]
      abel
    rw [QuotientAddGroup.eq_zero_iff] at h3
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp h3
    have h4 := congrArg Complex.im hk
    simp at h4
    exact hjj (Fin.ext (by exact_mod_cast (sub_eq_zero.mp h4.symm)))

variable {r : ℕ} [NeZero r]

/-- On the one-dimensional module `ℂ^H_(k r)` the generator `E` acts by zero. -/
theorem oneDimModule_E_apply (k : ℤ) (v : (oneDimModule r k).obj.V) :
    (oneDimModule r k).obj.ρ E v = 0 := by
  funext i
  rw [highestWeightRep_E_apply, dif_neg (by omega)]
  rfl

/-- On the one-dimensional module `ℂ^H_(k r)` the generator `F` acts by zero. -/
theorem oneDimModule_F_apply (k : ℤ) (v : (oneDimModule r k).obj.V) :
    (oneDimModule r k).obj.ρ F v = 0 := by
  funext i
  rw [highestWeightRep_F_apply, if_neg (by omega)]
  rfl

/-- On the one-dimensional module `ℂ^H_(k r)` the generator `H` acts by the scalar `k r`. -/
theorem oneDimModule_H_apply (k : ℤ) (v : (oneDimModule r k).obj.V) :
    (oneDimModule r k).obj.ρ H v = ((k : ℂ) * r) • v := by
  funext i
  rw [highestWeightRep_H_apply]
  simp

/-- The module `σ ^ t` has degree `0`: its weight `2 t r'` is an even integer. -/
theorem hasDegree_sigmaModule (t : ℤ) : hasDegree r 0 (sigmaModule r t) := by
  intro μ hμ
  obtain ⟨j, rfl⟩ := (hasEigenvalue_highestWeightRep_H_iff _ μ).1 hμ
  rw [QuotientAddGroup.eq_zero_iff]
  have hj : ((j : Fin 1) : ℕ) = 0 := by omega
  rw [hj]
  by_cases hr : Even r
  · rw [if_pos hr]
    obtain ⟨s, hs⟩ := hr
    refine AddSubgroup.mem_zmultiples_iff.2 ⟨t * s, ?_⟩
    rw [hs, zsmul_eq_mul]
    push_cast
    ring
  · rw [if_neg hr]
    refine AddSubgroup.mem_zmultiples_iff.2 ⟨t * r, ?_⟩
    rw [zsmul_eq_mul]
    push_cast
    ring

/-- The power `q ^ (μ k r)`, for an integer `k`, depends only on the class of `μ` in
`ℂ / 2ℤ`. -/
theorem qPow_mul_intCast_mul_eq {μ μ' : ℂ}
    (h : (μ : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = μ') (k : ℤ) :
    CGP.qPow r (μ * ((k : ℂ) * r)) = CGP.qPow r (μ' * ((k : ℂ) * r)) := by
  rw [QuotientAddGroup.eq] at h
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp h
  rw [zsmul_eq_mul] at hm
  have h1 : μ' * ((k : ℂ) * r) = μ * ((k : ℂ) * r) + ((2 * m * k : ℤ) : ℂ) * r := by
    push_cast
    linear_combination (-(k : ℂ) * r) * hm
  rw [h1, CGP.QPow.add, qPow_intCast_mul_cast_self (NeZero.ne r),
    Even.neg_one_zpow ⟨m * k, by ring⟩, mul_one]

/-- The pairing `ψ (g, t) = q ^ (μ ω_t)` of a degree `g` of `ℂ / 2ℤ`, with representative `μ`,
and an integer `t`, where `ω_t = 2 t r'` is the weight of `σ ^ t`: the scalar by which the double
braiding with `σ ^ t` acts on the weight modules of degree `g`. -/
noncomputable def sigmaPairing (r : ℕ) (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (t : ℤ) : ℂˣ :=
  Units.mk0 (CGP.qPow r (Quotient.out g * (((if Even r then t else 2 * t : ℤ) : ℂ) * r)))
    (CGP.QPow.ne_zero _ _)

/-- The pairing `ψ (g, t)` is `q ^ (μ ω_t)` for every `μ` in the class `g`. -/
theorem sigmaPairing_mk (μ : ℂ) (t : ℤ) :
    (sigmaPairing r (μ : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) t : ℂ) =
      CGP.qPow r (μ * (((if Even r then t else 2 * t : ℤ) : ℂ) * r)) :=
  qPow_mul_intCast_mul_eq (QuotientAddGroup.out_eq' _) _

/-- The pairing is multiplicative in the degree. -/
theorem sigmaPairing_add_left (g h : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (t : ℤ) :
    sigmaPairing r (g + h) t = sigmaPairing r g t * sigmaPairing r h t := by
  obtain ⟨μ, rfl⟩ := QuotientAddGroup.mk_surjective g
  obtain ⟨ν, rfl⟩ := QuotientAddGroup.mk_surjective h
  refine Units.ext ?_
  rw [Units.val_mul, ← QuotientAddGroup.mk_add, sigmaPairing_mk, sigmaPairing_mk,
    sigmaPairing_mk, ← CGP.QPow.add]
  congr 1
  ring

/-- The pairing is multiplicative in the integer. -/
theorem sigmaPairing_add_right (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (s t : ℤ) :
    sigmaPairing r g (s + t) = sigmaPairing r g s * sigmaPairing r g t := by
  obtain ⟨μ, rfl⟩ := QuotientAddGroup.mk_surjective g
  refine Units.ext ?_
  rw [Units.val_mul, sigmaPairing_mk, sigmaPairing_mk, sigmaPairing_mk, ← CGP.QPow.add]
  congr 1
  split_ifs <;> push_cast <;> ring

/-- **The double braiding with `σ ^ t`.**  On a weight module `V` of degree `g` the double
braiding `c_{σ ^ t, V} ∘ c_{V, σ ^ t}` is the scalar `ψ (g, t)`. -/
theorem braiding_comp_braiding_sigmaModule {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {V : WeightModuleB r} (hV : hasDegree r g V) (t : ℤ) :
    (β_ V (sigmaModule r t)).hom ≫ (β_ (sigmaModule r t) V).hom =
      (sigmaPairing r g t : ℂ) • 𝟙 (V ⊗ sigmaModule r t) := by
  ext1
  refine Subtype.ext (Module.End.ext_tmul_of_iSup_eigenspace V.iSup_eigenspace
    (sigmaModule r t).iSup_eigenspace fun μ ν v w hv hw => ?_)
  have hw' : (sigmaModule r t).obj.ρ H w =
      (((if Even r then t else 2 * t : ℤ) : ℂ) * r) • w := oneDimModule_H_apply _ w
  have h1 : (β_ V (sigmaModule r t)).hom.hom.1 (v ⊗ₜ[ℂ] w) =
      CGP.qPow r (μ * (((if Even r then t else 2 * t : ℤ) : ℂ) * r) / 2) • (w ⊗ₜ[ℂ] v) := by
    change (TensorProduct.comm ℂ V.obj.V (sigmaModule r t).obj.V)
      (rOperator V (sigmaModule r t) (v ⊗ₜ[ℂ] w)) = _
    rw [rOperator_apply_tmul_of_F_apply_eq_zero hv hw' (oneDimModule_F_apply _ w), map_smul,
      TensorProduct.comm_tmul]
  have h2 : (β_ (sigmaModule r t) V).hom.hom.1 (w ⊗ₜ[ℂ] v) =
      CGP.qPow r ((((if Even r then t else 2 * t : ℤ) : ℂ) * r) * μ / 2) • (v ⊗ₜ[ℂ] w) := by
    change (TensorProduct.comm ℂ (sigmaModule r t).obj.V V.obj.V)
      (rOperator (sigmaModule r t) V (w ⊗ₜ[ℂ] v)) = _
    rw [rOperator_apply_tmul_of_E_apply_eq_zero hw' hv (oneDimModule_E_apply _ w), map_smul,
      TensorProduct.comm_tmul]
  show (β_ (sigmaModule r t) V).hom.hom.1 ((β_ V (sigmaModule r t)).hom.hom.1 (v ⊗ₜ[ℂ] w)) =
    (sigmaPairing r g t : ℂ) • (v ⊗ₜ[ℂ] w)
  rw [h1, map_smul, h2, smul_smul, ← CGP.QPow.add]
  by_cases hv0 : v = 0
  · rw [hv0, TensorProduct.zero_tmul, smul_zero, smul_zero]
  · have hg : (μ : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g :=
      hV μ (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr hv, hv0⟩)
    rw [← hg, sigmaPairing_mk]
    congr 2
    ring

/-- **The pairing of the degrees with the modules `σ ^ t`.**  There is a pairing
`ψ : ℂ / 2ℤ × ℤ → ℂˣ`, multiplicative in each argument, such that the double braiding
`c_{σ ^ t, V} ∘ c_{V, σ ^ t}` is `ψ (g, t)` times the identity for every weight module `V` of
degree `g`. -/
theorem exists_pairing : ∃ ψ : (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) → ℤ → ℂˣ,
    (∀ g h t, ψ (g + h) t = ψ g t * ψ h t) ∧ (∀ g s t, ψ g (s + t) = ψ g s * ψ g t) ∧
      ∀ (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (V : WeightModuleB r), hasDegree r g V →
        ∀ t : ℤ, (β_ V (sigmaModule r t)).hom ≫ (β_ (sigmaModule r t) V).hom =
          (ψ g t : ℂ) • 𝟙 (V ⊗ sigmaModule r t) :=
  ⟨sigmaPairing r, sigmaPairing_add_left, sigmaPairing_add_right,
    fun _ _ hV t => braiding_comp_braiding_sigmaModule hV t⟩

end WeightModuleB

end UnrolledSl2

end QuantumGroup
