import Canon.YangBaxter.Invariant
import Canon.Braid.Stabilisation
import Canon.Lemmas.YangBaxter.Stabilisation

/-!
# Invariance of Turaev's braid invariant under Markov moves

For an enhanced Yang–Baxter operator `E = (R, μ, a, b)` the number
`E.invariant β = a^{-w(β)} b^{-n} Tr (Φ (β) ∘ μ^{⊗ n})` does not change when the braid `β` is
conjugated, stabilised or destabilised; hence it is constant on the classes of Markov
equivalence. This is the algebraic half of Turaev's theorem on link invariants from enhanced
Yang–Baxter operators (Murakami, Theorem 2.8).

## Main results

* `YangBaxter.EnhancedYangBaxterOperator.braidRep_commute_map_μ`: `μ^{⊗ n}` commutes with `Φ (β)`.
* `YangBaxter.EnhancedYangBaxterOperator.invariant_conj`: invariance under conjugation.
* `YangBaxter.EnhancedYangBaxterOperator.invariant_stabilise`, `invariant_stabilise_inv`:
  invariance under the two stabilisations.
* `YangBaxter.EnhancedYangBaxterOperator.invariant_eq_of_markovEquiv`: Markov equivalent braids
  have the same invariant.
-/

open TensorProduct

namespace YangBaxter

section Commute

variable {ι : Type*} [DecidableEq ι] {k : Type*} [CommRing k] {V : Type*} [AddCommGroup V]
  [Module k V]

/-- `oneSite` as a tensor product of maps: `A` at the index `i`, the identity elsewhere. -/
theorem oneSite_eq_map (i : ι) (A : Module.End k V) :
    oneSite k V i A = PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i A) :=
  rfl

/-- Two operators on distinct factors followed by a tensor product of maps. -/
theorem oneSite_mul_oneSite_mul_map {i j : ι} (h : i ≠ j) (A B : Module.End k V)
    (g : ι → Module.End k V) :
    oneSite k V i A * oneSite k V j B * PiTensorProduct.map g =
      PiTensorProduct.map (Function.update (Function.update g j (B ∘ₗ g j)) i (A ∘ₗ g i)) := by
  rw [oneSite_eq_map, oneSite_eq_map, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    ← PiTensorProduct.map_comp, ← PiTensorProduct.map_comp]
  congr 1
  funext l
  by_cases hi : l = i
  · subst hi
    simp [h]
  · by_cases hj : l = j
    · subst hj
      simp [hi]
    · simp [hi, hj]

/-- A tensor product of maps followed by two operators on distinct factors. -/
theorem map_mul_oneSite_mul_oneSite {i j : ι} (h : i ≠ j) (A B : Module.End k V)
    (g : ι → Module.End k V) :
    PiTensorProduct.map g * (oneSite k V i A * oneSite k V j B) =
      PiTensorProduct.map (Function.update (Function.update g j (g j ∘ₗ B)) i (g i ∘ₗ A)) := by
  rw [oneSite_eq_map, oneSite_eq_map, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    ← PiTensorProduct.map_comp, ← PiTensorProduct.map_comp]
  congr 1
  funext l
  by_cases hi : l = i
  · subst hi
    simp [h]
  · by_cases hj : l = j
    · subst hj
      simp [hi]
    · simp [hi, hj]

variable [Module.Free k V] [Module.Finite k V]

/-- An operator on two factors followed by the tensor power of `f`: the two copies of `f` on
these factors are absorbed into the operator. -/
theorem twoSite_mul_map {i j : ι} (h : i ≠ j) (X : Module.End k (V ⊗[k] V)) (f : Module.End k V) :
    twoSite k V h X * PiTensorProduct.map (fun _ : ι => f) =
      twoSite k V h (X * TensorProduct.map f f) *
        PiTensorProduct.map
          (Function.update (Function.update (fun _ : ι => f) j LinearMap.id) i LinearMap.id) := by
  induction X using end_tensor_induction with
  | hmap A B =>
    rw [Module.End.mul_eq_comp (TensorProduct.map A B), ← TensorProduct.map_comp, twoSite_map,
      twoSite_map, oneSite_mul_oneSite_mul_map h, oneSite_mul_oneSite_mul_map h]
    congr 1
    funext l
    by_cases hi : l = i
    · subst hi
      simp
    · by_cases hj : l = j
      · subst hj
        simp [hi]
      · simp [hi, hj]
  | hadd X Y hX hY =>
    rw [map_add, add_mul, hX, hY, add_mul, map_add, add_mul]

/-- The tensor power of `f` followed by an operator on two factors: the two copies of `f` on
these factors are absorbed into the operator. -/
theorem map_mul_twoSite {i j : ι} (h : i ≠ j) (X : Module.End k (V ⊗[k] V)) (f : Module.End k V) :
    PiTensorProduct.map (fun _ : ι => f) * twoSite k V h X =
      twoSite k V h (TensorProduct.map f f * X) *
        PiTensorProduct.map
          (Function.update (Function.update (fun _ : ι => f) j LinearMap.id) i LinearMap.id) := by
  induction X using end_tensor_induction with
  | hmap A B =>
    rw [Module.End.mul_eq_comp (TensorProduct.map f f), ← TensorProduct.map_comp, twoSite_map,
      twoSite_map, map_mul_oneSite_mul_oneSite h, oneSite_mul_oneSite_mul_map h]
    congr 1
    funext l
    by_cases hi : l = i
    · subst hi
      simp
    · by_cases hj : l = j
      · subst hj
        simp [hi]
      · simp [hi, hj]
  | hadd X Y hX hY =>
    rw [map_add, mul_add, hX, hY, mul_add, map_add, add_mul]

/-- An operator `X` on `V ⊗ V` that commutes with `f ⊗ f`, acting on two factors of a tensor
product, commutes with the tensor power of `f`. -/
theorem twoSite_commute_map {i j : ι} (h : i ≠ j) (X : Module.End k (V ⊗[k] V))
    (f : Module.End k V) (hX : X ∘ₗ TensorProduct.map f f = TensorProduct.map f f ∘ₗ X) :
    Commute (twoSite k V h X) (PiTensorProduct.map fun _ : ι => f) := by
  change _ * _ = _ * _
  rw [twoSite_mul_map, map_mul_twoSite, Module.End.mul_eq_comp X, hX]
  rfl

end Commute

namespace EnhancedYangBaxterOperator

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (E : EnhancedYangBaxterOperator V)

/-- The representation `Φ` sends the generator `σ i` to the `R`-matrix acting on the tensor
factors `i` and `i + 1`. -/
theorem braidRep_σ (n : ℕ) (i : Fin (n - 1)) :
    ((E.braidRep n (Braid.BraidGroup.σ i) : LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^n V)) :
      Module.End ℂ (⨂[ℂ]^n V)) = adjacentSite ℂ V n i E.R.toLinearMap := by
  rw [braidRep, Braid.BraidGroup.lift_σ]
  rfl

/-- The representation `Φ` sends the inverse of the generator `σ i` to the inverse of the
`R`-matrix acting on the tensor factors `i` and `i + 1`. -/
theorem braidRep_σ_inv (n : ℕ) (i : Fin (n - 1)) :
    ((E.braidRep n (Braid.BraidGroup.σ i)⁻¹ : LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^n V)) :
      Module.End ℂ (⨂[ℂ]^n V)) = adjacentSite ℂ V n i E.R.symm.toLinearMap := by
  rw [map_inv, braidRep, Braid.BraidGroup.lift_σ]
  rfl

/-- The tensor power `μ^{⊗ n}` commutes with the operator `Φ (β)` of every braid `β`. -/
theorem braidRep_commute_map_μ (n : ℕ) (β : Braid.BraidGroup n) :
    Commute ((E.braidRep n β : LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^n V)) :
      Module.End ℂ (⨂[ℂ]^n V)) (PiTensorProduct.map fun _ : Fin n => E.μ.toLinearMap) := by
  have hβ : β ∈ Subgroup.closure (Set.range (Braid.BraidGroup.σ : Fin (n - 1) → _)) := by
    rw [Braid.BraidGroup.closure_range_σ]
    trivial
  induction hβ using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [braidRep_σ]
    exact twoSite_commute_map _ _ _ E.comm
  | one => simp
  | mul x y _ _ hx hy =>
    rw [map_mul, Units.val_mul]
    exact hx.mul_left hy
  | inv x _ hx =>
    rw [map_inv]
    exact hx.units_inv_left

/-- The number `T` is invariant under conjugation. -/
theorem invariant_conj {n : ℕ} (α γ : Braid.BraidGroup n) :
    E.invariant (α⁻¹ * γ * α) = E.invariant γ := by
  unfold invariant
  have hw : Braid.BraidGroup.exponentSum n (α⁻¹ * γ * α) = Braid.BraidGroup.exponentSum n γ := by
    rw [map_mul, map_mul, map_inv, mul_comm, ← mul_assoc, mul_inv_cancel, one_mul]
  have ht : (E.braidRep n (α⁻¹ * γ * α) : Module.End ℂ (⨂[ℂ]^n V)) ∘ₗ
        (PiTensorProduct.map fun _ : Fin n => E.μ.toLinearMap) =
      ((E.braidRep n α)⁻¹ : LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^n V)) *
        ((E.braidRep n γ : Module.End ℂ (⨂[ℂ]^n V)) ∘ₗ
          (PiTensorProduct.map fun _ : Fin n => E.μ.toLinearMap)) *
        (E.braidRep n α : LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^n V)) := by
    rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, ← Module.End.mul_eq_comp,
      ← Module.End.mul_eq_comp, mul_assoc, mul_assoc, mul_assoc,
      (E.braidRep_commute_map_μ n α).eq, mul_assoc]
  rw [hw, ht]
  congr 1
  have h := LinearMap.trace_conj (R := ℂ) ((E.braidRep n γ : Module.End ℂ (⨂[ℂ]^n V)) ∘ₗ
          (PiTensorProduct.map fun _ : Fin n => E.μ.toLinearMap)) (E.braidRep n α)⁻¹
  rw [inv_inv] at h
  exact h

/-- The homomorphism `F ↦ F ⊗ id` from the endomorphisms of `V^{⊗ n}` to those of
`V^{⊗ (n + 1)}`, through the isomorphism `joinLast`. -/
noncomputable def stabiliseEnd (V : Type*) [AddCommGroup V] [Module ℂ V] (n : ℕ) :
    Module.End ℂ (⨂[ℂ]^n V) →* Module.End ℂ (⨂[ℂ]^(n + 1) V) :=
  (((joinLast ℂ V n).conjAlgEquiv ℂ).toAlgHom.comp
    (Module.End.rTensorAlgHom (R := ℂ) (M := ⨂[ℂ]^n V) (N := V))).toMonoidHom

omit [FiniteDimensional ℂ V] in
/-- The value of `stabiliseEnd`. -/
theorem stabiliseEnd_apply (n : ℕ) (F : Module.End ℂ (⨂[ℂ]^n V)) :
    stabiliseEnd V n F = (joinLast ℂ V n).conj (LinearMap.rTensor V F) :=
  rfl

/-- The representations `Φ` of `B_n` and `B_{n+1}` are compatible with the inclusion
`B_n → B_{n+1}`: the operator of an included braid is `Φ (γ) ⊗ id`. -/
theorem braidRep_inclSucc (n : ℕ) (γ : Braid.BraidGroup n) :
    ((E.braidRep (n + 1) (Braid.BraidGroup.inclSucc n γ) :
        LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^(n + 1) V)) : Module.End ℂ (⨂[ℂ]^(n + 1) V)) =
      (joinLast ℂ V n).conj (LinearMap.rTensor V
        ((E.braidRep n γ : LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^n V)) :
          Module.End ℂ (⨂[ℂ]^n V))) := by
  have h : (E.braidRep (n + 1)).comp (Braid.BraidGroup.inclSucc n) =
      (Units.map (stabiliseEnd V n)).comp (E.braidRep n) := by
    refine Braid.BraidGroup.hom_ext fun i => Units.ext ?_
    simp only [MonoidHom.comp_apply, Units.coe_map, stabiliseEnd_apply, braidRep_σ]
    rw [Braid.BraidGroup.inclSucc, Braid.BraidGroup.lift_σ, braidRep_σ]
    unfold adjacentSite
    rw [joinLast_conj_rTensor_twoSite]
  have h' := congrArg (fun φ => ((φ γ : LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^(n + 1) V)) :
    Module.End ℂ (⨂[ℂ]^(n + 1) V))) h
  exact h'

omit [FiniteDimensional ℂ V] in
/-- The tensor power `f^{⊗ (n + 1)}` is `f` on the last factor times `f^{⊗ n} ⊗ id`. -/
theorem map_succ_eq (n : ℕ) (f : Module.End ℂ V) :
    (PiTensorProduct.map fun _ : Fin (n + 1) => f) =
      oneSite ℂ V (Fin.last n) f *
        (joinLast ℂ V n).conj (LinearMap.rTensor V (PiTensorProduct.map fun _ : Fin n => f)) := by
  rw [← joinLast_conj_map, ← joinLast_conj_lTensor, Module.End.mul_eq_comp,
    ← LinearEquiv.conj_comp, LinearMap.lTensor, LinearMap.rTensor, ← TensorProduct.map_comp,
    LinearMap.id_comp, LinearMap.comp_id]

/-- The trace identity for a stabilisation: if the partial trace of `X ∘ (id ⊗ μ)` is the
scalar `c`, then inserting `X` on the last two strands multiplies the trace by `c`. -/
theorem trace_stabilise (n : ℕ) (γ : Braid.BraidGroup n) (i : Fin n) (hi : i.val + 1 = n)
    (X : Module.End ℂ (V ⊗[ℂ] V)) (c : ℂ)
    (hX : partialTraceRight ℂ V V (X ∘ₗ LinearMap.lTensor V E.μ.toLinearMap) =
      c • LinearMap.id) :
    LinearMap.trace ℂ (⨂[ℂ]^(n + 1) V)
        (((E.braidRep (n + 1) (Braid.BraidGroup.inclSucc n γ) :
            LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^(n + 1) V)) : Module.End ℂ (⨂[ℂ]^(n + 1) V)) *
          adjacentSite ℂ V (n + 1) i X *
          PiTensorProduct.map fun _ : Fin (n + 1) => E.μ.toLinearMap) =
      c * LinearMap.trace ℂ (⨂[ℂ]^n V)
        (((E.braidRep n γ : LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^n V)) :
            Module.End ℂ (⨂[ℂ]^n V)) *
          PiTensorProduct.map fun _ : Fin n => E.μ.toLinearMap) := by
  have hadj : adjacentSite ℂ V (n + 1) i X =
      twoSite ℂ V (i := i.castSucc) (j := Fin.last n) (Fin.castSucc_lt_last i).ne X := by
    unfold adjacentSite
    congr 2
    simp [Fin.ext_iff, hi]
  have hlast : oneSite ℂ V (Fin.last n) E.μ.toLinearMap =
      twoSite ℂ V (i := i.castSucc) (j := Fin.last n) (Fin.castSucc_lt_last i).ne
        (LinearMap.lTensor V E.μ.toLinearMap) := by
    rw [LinearMap.lTensor, twoSite_map, ← Module.End.one_eq_id, map_one, one_mul]
  rw [braidRep_inclSucc, map_succ_eq, hadj, hlast, ← mul_assoc, mul_assoc _ (twoSite ℂ V _ X),
    ← map_mul, trace_rTensor_mul_twoSite_mul_rTensor, Module.End.mul_eq_comp X, hX, map_smul,
    ← Module.End.one_eq_id, map_one, mul_smul_comm, mul_one, smul_mul_assoc, map_smul,
    smul_eq_mul]

/-- The exponent sum is compatible with the inclusion `B_n → B_{n+1}`. -/
theorem exponentSum_inclSucc (n : ℕ) (γ : Braid.BraidGroup n) :
    Braid.BraidGroup.exponentSum (n + 1) (Braid.BraidGroup.inclSucc n γ) =
      Braid.BraidGroup.exponentSum n γ := by
  have h : (Braid.BraidGroup.exponentSum (n + 1)).comp (Braid.BraidGroup.inclSucc n) =
      Braid.BraidGroup.exponentSum n := by
    refine Braid.BraidGroup.hom_ext fun i => ?_
    simp [Braid.BraidGroup.inclSucc, Braid.BraidGroup.exponentSum]
  exact congrArg (fun φ => φ γ) h

/-- The number `T` is invariant under a positive stabilisation `γ ↦ γ σ_n`. -/
theorem invariant_stabilise (n : ℕ) (γ : Braid.BraidGroup n) (i : Fin n) (hi : i.val + 1 = n) :
    E.invariant (Braid.BraidGroup.inclSucc n γ * Braid.BraidGroup.σ (n := n + 1) i) =
      E.invariant γ := by
  unfold invariant
  have ht := E.trace_stabilise n γ i hi E.R.toLinearMap ((E.a : ℂ) * (E.b : ℂ)) E.trace_R
  have h1 : ((E.braidRep (n + 1) (Braid.BraidGroup.inclSucc n γ *
        Braid.BraidGroup.σ (n := n + 1) i) : LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^(n + 1) V)) :
        Module.End ℂ (⨂[ℂ]^(n + 1) V)) ∘ₗ
        (PiTensorProduct.map fun _ : Fin (n + 1) => E.μ.toLinearMap) =
      ((E.braidRep (n + 1) (Braid.BraidGroup.inclSucc n γ) :
          LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^(n + 1) V)) : Module.End ℂ (⨂[ℂ]^(n + 1) V)) *
        adjacentSite ℂ V (n + 1) i E.R.toLinearMap *
        PiTensorProduct.map fun _ : Fin (n + 1) => E.μ.toLinearMap := by
    rw [map_mul, Units.val_mul, braidRep_σ]
    rfl
  have h2 : Multiplicative.toAdd (Braid.BraidGroup.exponentSum (n + 1)
        (Braid.BraidGroup.inclSucc n γ * Braid.BraidGroup.σ (n := n + 1) i)) =
      Multiplicative.toAdd (Braid.BraidGroup.exponentSum n γ) + 1 := by
    rw [map_mul, exponentSum_inclSucc]
    simp [Braid.BraidGroup.exponentSum]
  have ha : (E.a : ℂ) ≠ 0 := E.a.ne_zero
  have hb : (E.b : ℂ) ≠ 0 := E.b.ne_zero
  rw [h1, h2, ht, ← Module.End.mul_eq_comp, neg_add, zpow_add₀ ha, Nat.cast_add, Nat.cast_one,
    neg_add, zpow_add₀ hb, zpow_neg_one, zpow_neg_one]
  field_simp

/-- The number `T` is invariant under a negative stabilisation `γ ↦ γ σ_n⁻¹`. -/
theorem invariant_stabilise_inv (n : ℕ) (γ : Braid.BraidGroup n) (i : Fin n)
    (hi : i.val + 1 = n) :
    E.invariant (Braid.BraidGroup.inclSucc n γ * (Braid.BraidGroup.σ (n := n + 1) i)⁻¹) =
      E.invariant γ := by
  unfold invariant
  have ht := E.trace_stabilise n γ i hi E.R.symm.toLinearMap ((E.a : ℂ)⁻¹ * (E.b : ℂ))
    E.trace_R_symm
  have h1 : ((E.braidRep (n + 1) (Braid.BraidGroup.inclSucc n γ *
        (Braid.BraidGroup.σ (n := n + 1) i)⁻¹) :
        LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^(n + 1) V)) :
        Module.End ℂ (⨂[ℂ]^(n + 1) V)) ∘ₗ
        (PiTensorProduct.map fun _ : Fin (n + 1) => E.μ.toLinearMap) =
      ((E.braidRep (n + 1) (Braid.BraidGroup.inclSucc n γ) :
          LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^(n + 1) V)) : Module.End ℂ (⨂[ℂ]^(n + 1) V)) *
        adjacentSite ℂ V (n + 1) i E.R.symm.toLinearMap *
        PiTensorProduct.map fun _ : Fin (n + 1) => E.μ.toLinearMap := by
    rw [map_mul, Units.val_mul, braidRep_σ_inv]
    rfl
  have h2 : Multiplicative.toAdd (Braid.BraidGroup.exponentSum (n + 1)
        (Braid.BraidGroup.inclSucc n γ * (Braid.BraidGroup.σ (n := n + 1) i)⁻¹)) =
      Multiplicative.toAdd (Braid.BraidGroup.exponentSum n γ) - 1 := by
    rw [map_mul, exponentSum_inclSucc]
    simp [Braid.BraidGroup.exponentSum, sub_eq_add_neg]
  have ha : (E.a : ℂ) ≠ 0 := E.a.ne_zero
  have hb : (E.b : ℂ) ≠ 0 := E.b.ne_zero
  rw [h1, h2, ht, ← Module.End.mul_eq_comp, neg_sub, sub_eq_add_neg, zpow_add₀ ha, zpow_one,
    Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ hb, zpow_neg_one]
  field_simp

/-- A stabilisation does not change the number `T`. -/
theorem invariant_eq_of_isStabilisation {x y : Σ n, Braid.BraidGroup n}
    (h : Braid.IsStabilisation x y) : E.invariant x.2 = E.invariant y.2 := by
  obtain ⟨n, γ⟩ := x
  obtain ⟨i, hi, rfl | rfl⟩ := h
  · exact (E.invariant_stabilise n γ i hi).symm
  · exact (E.invariant_stabilise_inv n γ i hi).symm

/-- A Markov move does not change the number `T`. -/
theorem invariant_eq_of_markovMove {x y : Σ n, Braid.BraidGroup n} (h : Braid.MarkovMove x y) :
    E.invariant x.2 = E.invariant y.2 := by
  rcases h with ⟨α, rfl⟩ | h | h
  · exact (E.invariant_conj α x.2).symm
  · exact E.invariant_eq_of_isStabilisation h
  · exact (E.invariant_eq_of_isStabilisation h).symm

/-- Markov equivalent braids have the same number `T`: the algebraic half of Turaev's theorem. -/
theorem invariant_eq_of_markovEquiv {x y : Σ n, Braid.BraidGroup n} (h : Braid.MarkovEquiv x y) :
    E.invariant x.2 = E.invariant y.2 := by
  induction h with
  | rel x y h => exact E.invariant_eq_of_markovMove h
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

end EnhancedYangBaxterOperator

end YangBaxter
