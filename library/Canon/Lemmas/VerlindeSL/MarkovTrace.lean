/-
The Markov property of the quantum trace on the tensor powers of the vector comodule of
`O_q(SL_n)`, against all endomorphisms of comodules.
-/
import Canon.Lemmas.VerlindeSL.PartialTrace
import Canon.Lemmas.KazhdanWenzl.WordComoduleTower
import Canon.Lemmas.Hecke.ConditionalExpectation

/-!
# The Markov property of the quantum trace

Let `V` be the vector comodule of `O_q(SL_n)` over `ℂ`, with quantum dimension
`d = ∑ i, q ^ (n - 1 - 2 i)`, and let the Hecke algebras with parameter `q ^ 2` act on the tensor
powers of `V` (`QuantumGroup.OqSL.lpowHecke`).

* `VerlindeSL.quantumTrace_whiskerRight_comp`: the quantum trace of `(f ⊗ V) ≫ g`, for
  endomorphisms `f` of a comodule `X` and `g` of `X ⊗ V`, is the trace of `f` against the sum of
  the diagonal blocks of `g` weighted by the pivot.
* `VerlindeSL.quantumTrace_whiskerRight`: `tr_q (f ⊗ V) = d * tr_q f`.
* `VerlindeSL.quantumTrace_whiskerRight_comp_lastTwo`: for every endomorphism `g` of `X ⊗ V`,
  `tr_q ((g ⊗ V) ≫ E) = q ^ (n + 1) * tr_q g`, where `E` is the exchange operator on the last
  two factors of `(X ⊗ V) ⊗ V`. The partial trace of the exchange operator is the scalar
  `q ^ (n + 1)`.
* `VerlindeSL.quantumTrace_whiskerRight_comp_lpowHecke`: **the Markov property.** For every
  endomorphism `f` of the comodule `V^(m+1)`, not only for those in the image of the Hecke
  algebra, and every element `x` of the Hecke algebra on `m + 2` strands,
  `tr_q ((f ⊗ V) ≫ x) = d * tr_q (f ≫ ε x)`, where `ε` is the conditional expectation
  (`HeckeAlgebraB.Induced.eps`) with parameter `q ^ (n + 1) / d`.
-/

open scoped TensorProduct

open CategoryTheory MonoidalCategory QuantumGroup

namespace VerlindeSL

variable {q : ℂˣ} {n : ℕ}

/-- The quantum trace of `(f ⊗ V) ≫ g`, for endomorphisms `f` of a comodule `X` and `g` of
`X ⊗ V`, is the trace of the pivot composed with `f` and with the sum of the diagonal blocks of
`g` weighted by the weights of the pivot. -/
theorem quantumTrace_whiskerRight_comp (X : FDComod ℂ (OqSL ℂ q n).1) (f : X ⟶ X)
    (g : X ⊗ OqSL.vectorComodule q n ⟶ X ⊗ OqSL.vectorComodule q n) :
    quantumTraceB (X ⊗ OqSL.vectorComodule q n) (f ▷ OqSL.vectorComodule q n ≫ g) =
      LinearMap.trace ℂ X (pivotMap X ∘ₗ
        (∑ k, pivotWeight q n k •
          (coeffRight X k ∘ₗ FDComod.Hom.toLinearMap g ∘ₗ inclRight X k)) ∘ₗ
        FDComod.Hom.toLinearMap f) := by
  have hblock : ∀ k : Fin n, coeffRight X k ∘ₗ
      (pivotMap (X ⊗ OqSL.vectorComodule q n) ∘ₗ FDComod.Hom.toLinearMap g ∘ₗ
        (FDComod.Hom.toLinearMap f).rTensor (Fin n → ℂ)) ∘ₗ inclRight X k =
      pivotWeight q n k • (pivotMap X ∘ₗ
        (coeffRight X k ∘ₗ FDComod.Hom.toLinearMap g ∘ₗ inclRight X k) ∘ₗ
          FDComod.Hom.toLinearMap f) := by
    intro k
    have h1 : coeffRight X k ∘ₗ pivotMap (X ⊗ OqSL.vectorComodule q n) =
        pivotWeight q n k • (pivotMap X ∘ₗ coeffRight X k) := by
      rw [pivotMap_tensor]
      apply TensorProduct.ext'
      intro x v
      change coeffRight X k (pivotMap X x ⊗ₜ[ℂ] pivotMap (OqSL.vectorComodule q n) v) =
        pivotWeight q n k • pivotMap X (coeffRight X k (x ⊗ₜ[ℂ] v))
      rw [coeffRight_tmul, coeffRight_tmul, pivotMap_vectorComodule_apply, map_smul, smul_smul]
    ext x
    exact LinearMap.congr_fun h1 (FDComod.Hom.toLinearMap g
      (FDComod.Hom.toLinearMap f x ⊗ₜ[ℂ] (Pi.single k 1 : Fin n → ℂ)))
  calc quantumTraceB (X ⊗ OqSL.vectorComodule q n) (f ▷ OqSL.vectorComodule q n ≫ g)
      = LinearMap.trace ℂ (X ⊗[ℂ] (Fin n → ℂ))
          (pivotMap (X ⊗ OqSL.vectorComodule q n) ∘ₗ FDComod.Hom.toLinearMap g ∘ₗ
            (FDComod.Hom.toLinearMap f).rTensor (Fin n → ℂ)) := rfl
    _ = ∑ k, pivotWeight q n k • LinearMap.trace ℂ X (pivotMap X ∘ₗ
          (coeffRight X k ∘ₗ FDComod.Hom.toLinearMap g ∘ₗ inclRight X k) ∘ₗ
            FDComod.Hom.toLinearMap f) := by
        rw [trace_eq_sum_trace_coeffRight]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hblock, map_smul]
    _ = _ := by
        have e : pivotMap X ∘ₗ (∑ k, pivotWeight q n k • (coeffRight X k ∘ₗ
            FDComod.Hom.toLinearMap g ∘ₗ inclRight X k)) ∘ₗ FDComod.Hom.toLinearMap f =
            ∑ k, pivotWeight q n k • (pivotMap X ∘ₗ (coeffRight X k ∘ₗ
              FDComod.Hom.toLinearMap g ∘ₗ inclRight X k) ∘ₗ FDComod.Hom.toLinearMap f) := by
          ext x
          simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
            map_smul]
        rw [e, map_sum]
        exact Finset.sum_congr rfl fun k _ => (map_smul _ _ _).symm

/-- The quantum trace of `f ⊗ V` is the quantum dimension of the vector comodule times the
quantum trace of `f`. -/
theorem quantumTrace_whiskerRight {X : FDComod ℂ (OqSL ℂ q n).1} (f : X ⟶ X) :
    quantumTraceB (X ⊗ OqSL.vectorComodule q n) (f ▷ OqSL.vectorComodule q n) =
      (∑ i, pivotWeight q n i) * quantumTraceB X f := by
  rw [← tensorHom_id, quantumTrace_tensorHom, quantumTrace_id_vectorComodule, mul_comm]

/-- The weights of the pivot against the diagonal coefficients of the exchange operator:
`q ^ 2 * w a + (q ^ 2 - 1) * ∑ k < a, w k = q ^ (n + 1)` for every `a`. -/
theorem sum_pivotWeight_mul_alpha (a : Fin n) :
    ∑ k, pivotWeight q n k *
        HeckeAlgebraB.TensorRep.alpha ((q : ℂ) ^ 2) (fun _ : Fin n => (q : ℂ) ^ 2) a k =
      (q : ℂ) ^ (n + 1) := by
  have hq : (q : ℂ) ≠ 0 := q.ne_zero
  set w : ℕ → ℂ := fun k => (q : ℂ) ^ (n - 1 - k) / (q : ℂ) ^ k with hw
  have key : ∀ j : ℕ, j < n →
      ∑ k ∈ Finset.range (j + 1), w k * (if j = k then (q : ℂ) ^ 2 else (q : ℂ) ^ 2 - 1) =
        (q : ℂ) ^ (n + 1) := by
    intro j
    induction j with
    | zero =>
      intro h0
      rw [Finset.sum_range_one, if_pos rfl, hw]
      simp only [Nat.sub_zero, pow_zero, div_one]
      rw [← pow_add]
      congr 1
      omega
    | succ j ih =>
      intro hj
      have ih' := ih (by omega)
      rw [Finset.sum_range_succ, if_pos rfl]
      have e1 : ∑ k ∈ Finset.range (j + 1),
          w k * (if j + 1 = k then (q : ℂ) ^ 2 else (q : ℂ) ^ 2 - 1) =
          ∑ k ∈ Finset.range (j + 1), w k * (if j = k then (q : ℂ) ^ 2 else (q : ℂ) ^ 2 - 1) -
            w j := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, if_pos rfl, if_neg (by omega)]
        have e2 : ∑ k ∈ Finset.range j,
            w k * (if j + 1 = k then (q : ℂ) ^ 2 else (q : ℂ) ^ 2 - 1) =
            ∑ k ∈ Finset.range j, w k * (if j = k then (q : ℂ) ^ 2 else (q : ℂ) ^ 2 - 1) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk' := Finset.mem_range.1 hk
          rw [if_neg (by omega), if_neg (by omega)]
        rw [e2]
        ring
      have e3 : w (j + 1) * (q : ℂ) ^ 2 = w j := by
        simp only [hw]
        have e4 : n - 1 - j = (n - 1 - (j + 1)) + 1 := by omega
        rw [e4]
        field_simp
        ring
      rw [e1, ih', e3]
      ring
  have hsum : ∑ k : Fin n, pivotWeight q n k *
      HeckeAlgebraB.TensorRep.alpha ((q : ℂ) ^ 2) (fun _ : Fin n => (q : ℂ) ^ 2) a k =
      ∑ k ∈ Finset.range n, w k * (if (a : ℕ) = k then (q : ℂ) ^ 2
        else if (a : ℕ) < k then 0 else (q : ℂ) ^ 2 - 1) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => w k * (if (a : ℕ) = k then (q : ℂ) ^ 2
      else if (a : ℕ) < k then 0 else (q : ℂ) ^ 2 - 1)) n]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold HeckeAlgebraB.TensorRep.alpha pivotWeight
    simp only [hw, Fin.ext_iff, Fin.lt_def]
  rw [hsum, ← key a a.isLt]
  have hsplit : Finset.range n = Finset.range ((a : ℕ) + 1) ∪
      (Finset.range n \ Finset.range ((a : ℕ) + 1)) := by
    rw [Finset.union_sdiff_of_subset]
    exact Finset.range_subset_range.2 a.isLt
  rw [hsplit, Finset.sum_union Finset.disjoint_sdiff]
  have hz : ∑ k ∈ Finset.range n \ Finset.range ((a : ℕ) + 1),
      w k * (if (a : ℕ) = k then (q : ℂ) ^ 2
        else if (a : ℕ) < k then 0 else (q : ℂ) ^ 2 - 1) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hk
    rw [if_neg (by omega), if_pos (by omega), mul_zero]
  rw [hz, add_zero]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  by_cases hak : (a : ℕ) = k
  · rw [if_pos hak, if_pos hak]
  · rw [if_neg hak, if_neg hak, if_neg (by omega)]

/-- The exchange operator on the last two factors of `(X ⊗ V) ⊗ V`, on a vector
`(x ⊗ e_a) ⊗ e_b`. -/
theorem toLinearMap_lastTwo_vectorExchange (X : FDComod ℂ (OqSL ℂ q n).1) (x : X)
    (a b : Fin n) :
    FDComod.Hom.toLinearMap (KazhdanWenzl.lastTwo (OqSL.vectorExchange q n) X)
        ((x ⊗ₜ[ℂ] (Pi.single a 1 : Fin n → ℂ)) ⊗ₜ[ℂ] (Pi.single b 1 : Fin n → ℂ)) =
      HeckeAlgebraB.TensorRep.alpha ((q : ℂ) ^ 2) (fun _ : Fin n => (q : ℂ) ^ 2) a b •
          ((x ⊗ₜ[ℂ] (Pi.single a 1 : Fin n → ℂ)) ⊗ₜ[ℂ] (Pi.single b 1 : Fin n → ℂ)) +
        HeckeAlgebraB.TensorRep.beta (q : ℂ) a b •
          ((x ⊗ₜ[ℂ] (Pi.single b 1 : Fin n → ℂ)) ⊗ₜ[ℂ] (Pi.single a 1 : Fin n → ℂ)) := by
  change (TensorProduct.assoc ℂ _ _ _).symm
    (TensorProduct.map LinearMap.id (FDComod.Hom.toLinearMap (OqSL.vectorExchange q n))
      (TensorProduct.assoc ℂ _ _ _
        ((x ⊗ₜ[ℂ] (Pi.single a 1 : Fin n → ℂ)) ⊗ₜ[ℂ] (Pi.single b 1 : Fin n → ℂ)))) = _
  rw [TensorProduct.assoc_tmul, TensorProduct.map_tmul, OqSL.toLinearMap_vectorExchange_single,
    LinearMap.id_apply, TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
    map_add, map_smul, map_smul, TensorProduct.assoc_symm_tmul, TensorProduct.assoc_symm_tmul]

/-- The partial trace of the exchange operator: the sum of the diagonal blocks of the exchange
operator on the last two factors of `(X ⊗ V) ⊗ V`, weighted by the pivot, is the scalar
`q ^ (n + 1)`. -/
theorem sum_pivotWeight_smul_block_lastTwo (X : FDComod ℂ (OqSL ℂ q n).1) :
    ∑ k, pivotWeight q n k • (coeffRight (X ⊗ OqSL.vectorComodule q n : FDComod ℂ _) k ∘ₗ
        FDComod.Hom.toLinearMap (KazhdanWenzl.lastTwo (OqSL.vectorExchange q n) X) ∘ₗ
          inclRight (X ⊗ OqSL.vectorComodule q n : FDComod ℂ _) k) =
      (q : ℂ) ^ (n + 1) • LinearMap.id := by
  refine TensorProduct.ext (LinearMap.ext fun x => (Pi.basisFun ℂ (Fin n)).ext fun a => ?_)
  have hblock : ∀ k : Fin n,
      coeffRight (X ⊗ OqSL.vectorComodule q n : FDComod ℂ _) k
        (FDComod.Hom.toLinearMap (KazhdanWenzl.lastTwo (OqSL.vectorExchange q n) X)
          ((x ⊗ₜ[ℂ] (Pi.single a 1 : Fin n → ℂ)) ⊗ₜ[ℂ] (Pi.single k 1 : Fin n → ℂ))) =
        HeckeAlgebraB.TensorRep.alpha ((q : ℂ) ^ 2) (fun _ : Fin n => (q : ℂ) ^ 2) a k •
          (x ⊗ₜ[ℂ] (Pi.single a 1 : Fin n → ℂ)) := by
    intro k
    rw [toLinearMap_lastTwo_vectorExchange, map_add, map_smul, map_smul]
    change _ • coeffRight (X ⊗[ℂ] (Fin n → ℂ)) k
        ((x ⊗ₜ[ℂ] (Pi.single a 1 : Fin n → ℂ)) ⊗ₜ[ℂ] (Pi.single k 1 : Fin n → ℂ)) +
      _ • coeffRight (X ⊗[ℂ] (Fin n → ℂ)) k
        ((x ⊗ₜ[ℂ] (Pi.single k 1 : Fin n → ℂ)) ⊗ₜ[ℂ] (Pi.single a 1 : Fin n → ℂ)) = _
    rw [coeffRight_tmul, coeffRight_tmul, Pi.single_eq_same, one_smul]
    by_cases hak : a = k
    · subst hak
      simp [HeckeAlgebraB.TensorRep.beta]
    · rw [Pi.single_eq_of_ne (Ne.symm hak), zero_smul, smul_zero, add_zero]
  simp only [LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply, Pi.basisFun_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.id_apply]
  change ∑ k, pivotWeight q n k • coeffRight (X ⊗ OqSL.vectorComodule q n : FDComod ℂ _) k
    (FDComod.Hom.toLinearMap (KazhdanWenzl.lastTwo (OqSL.vectorExchange q n) X)
      ((x ⊗ₜ[ℂ] (Pi.single a 1 : Fin n → ℂ)) ⊗ₜ[ℂ] (Pi.single k 1 : Fin n → ℂ))) = _
  simp only [hblock, smul_smul]
  rw [← Finset.sum_smul, sum_pivotWeight_mul_alpha]

/-- **The Markov property of the exchange operator.** For every endomorphism `g` of the
comodule `X ⊗ V`, the quantum trace of `g ⊗ V` followed by the exchange operator on the last two
factors of `(X ⊗ V) ⊗ V` is `q ^ (n + 1)` times the quantum trace of `g`. -/
theorem quantumTrace_whiskerRight_comp_lastTwo (X : FDComod ℂ (OqSL ℂ q n).1)
    (g : X ⊗ OqSL.vectorComodule q n ⟶ X ⊗ OqSL.vectorComodule q n) :
    quantumTraceB ((X ⊗ OqSL.vectorComodule q n) ⊗ OqSL.vectorComodule q n)
        (g ▷ OqSL.vectorComodule q n ≫
          KazhdanWenzl.lastTwo (OqSL.vectorExchange q n) X) =
      (q : ℂ) ^ (n + 1) * quantumTraceB (X ⊗ OqSL.vectorComodule q n) g := by
  rw [quantumTrace_whiskerRight_comp]
  have h := sum_pivotWeight_smul_block_lastTwo (q := q) X
  have h' : pivotMap (X ⊗ OqSL.vectorComodule q n) ∘ₗ
      (∑ k, pivotWeight q n k • (coeffRight (X ⊗ OqSL.vectorComodule q n : FDComod ℂ _) k ∘ₗ
        FDComod.Hom.toLinearMap (KazhdanWenzl.lastTwo (OqSL.vectorExchange q n) X) ∘ₗ
          inclRight (X ⊗ OqSL.vectorComodule q n : FDComod ℂ _) k)) ∘ₗ FDComod.Hom.toLinearMap g =
      (q : ℂ) ^ (n + 1) • (pivotMap (X ⊗ OqSL.vectorComodule q n) ∘ₗ
        FDComod.Hom.toLinearMap g) := by
    rw [h, LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.id_comp]
  exact (congrArg (LinearMap.trace ℂ _) h').trans (map_smul _ _ _)

/-- The Markov property for a pair of actions of the Hecke algebras on `X ⊗ V` and on
`(X ⊗ V) ⊗ V` that are compatible with the inclusion and send the top generator to the
exchange operator on the last two factors. -/
theorem quantumTrace_whiskerRight_comp_of_tower {z : ℂ}
    (hz : (∑ i, pivotWeight q n i) * z = (q : ℂ) ^ (n + 1)) (m : ℕ)
    (X : FDComod ℂ (OqSL ℂ q n).1)
    (ρ₁ : HeckeAlgebraB ℂ ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) (m + 1) →ₐ[ℂ]
      End (X ⊗ OqSL.vectorComodule q n))
    (ρ₂ : HeckeAlgebraB ℂ ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) (m + 1 + 1) →ₐ[ℂ]
      End ((X ⊗ OqSL.vectorComodule q n) ⊗ OqSL.vectorComodule q n))
    (hup : ∀ a, ρ₂ (HeckeAlgebraB.Induced.up m a) = ρ₁ a ▷ OqSL.vectorComodule q n)
    (hgen : ρ₂ (HeckeAlgebraB.Induced.gen (m + 1) m) =
      KazhdanWenzl.lastTwo (OqSL.vectorExchange q n) X)
    (f : End (X ⊗ OqSL.vectorComodule q n))
    (x : HeckeAlgebraB ℂ ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) (m + 1 + 1)) :
    quantumTraceB ((X ⊗ OqSL.vectorComodule q n) ⊗ OqSL.vectorComodule q n)
        (f ▷ OqSL.vectorComodule q n ≫ ρ₂ x) =
      (∑ i, pivotWeight q n i) *
        quantumTraceB (X ⊗ OqSL.vectorComodule q n)
          (f ≫ ρ₁ (HeckeAlgebraB.Induced.eps z m x)) := by
  induction x using HeckeAlgebraB.Induced.induction_up with
  | hup a =>
    rw [hup, HeckeAlgebraB.Induced.eps_up, ← comp_whiskerRight]
    exact quantumTrace_whiskerRight _
  | hmid a b =>
    have h4 : ρ₂ (HeckeAlgebraB.Induced.up m a * HeckeAlgebraB.Induced.gen (m + 1) m *
          HeckeAlgebraB.Induced.up m b) =
        ρ₁ b ▷ OqSL.vectorComodule q n ≫
          KazhdanWenzl.lastTwo (OqSL.vectorExchange q n) X ≫
          ρ₁ a ▷ OqSL.vectorComodule q n := by
      rw [map_mul, map_mul, hup, hup, hgen]
      rfl
    have h5 : ρ₁ (a * b) = ρ₁ b ≫ ρ₁ a := by
      rw [map_mul]
      rfl
    rw [h4, HeckeAlgebraB.Induced.eps_mid, map_smul, Linear.comp_smul, map_smul, smul_eq_mul,
      ← mul_assoc, hz, h5]
    calc quantumTraceB ((X ⊗ OqSL.vectorComodule q n) ⊗ OqSL.vectorComodule q n)
          (f ▷ OqSL.vectorComodule q n ≫ ρ₁ b ▷ OqSL.vectorComodule q n ≫
            KazhdanWenzl.lastTwo (OqSL.vectorExchange q n) X ≫
            ρ₁ a ▷ OqSL.vectorComodule q n)
        = quantumTraceB ((X ⊗ OqSL.vectorComodule q n) ⊗ OqSL.vectorComodule q n)
          ((ρ₁ a ≫ f ≫ ρ₁ b) ▷ OqSL.vectorComodule q n ≫
            KazhdanWenzl.lastTwo (OqSL.vectorExchange q n) X) := by
          have e1 : f ▷ OqSL.vectorComodule q n ≫ ρ₁ b ▷ OqSL.vectorComodule q n ≫
              KazhdanWenzl.lastTwo (OqSL.vectorExchange q n) X ≫
              ρ₁ a ▷ OqSL.vectorComodule q n =
              (f ▷ OqSL.vectorComodule q n ≫ ρ₁ b ▷ OqSL.vectorComodule q n ≫
                KazhdanWenzl.lastTwo (OqSL.vectorExchange q n) X) ≫
              ρ₁ a ▷ OqSL.vectorComodule q n := by
            simp only [Category.assoc]
          rw [e1, quantumTrace_comp_comm, comp_whiskerRight, comp_whiskerRight, Category.assoc,
            Category.assoc]
      _ = (q : ℂ) ^ (n + 1) *
          quantumTraceB (X ⊗ OqSL.vectorComodule q n) (ρ₁ a ≫ f ≫ ρ₁ b) :=
          quantumTrace_whiskerRight_comp_lastTwo X _
      _ = (q : ℂ) ^ (n + 1) *
          quantumTraceB (X ⊗ OqSL.vectorComodule q n) (f ≫ ρ₁ b ≫ ρ₁ a) := by
          rw [quantumTrace_comp_comm, Category.assoc]
  | hadd x y hx hy =>
    rw [map_add, Preadditive.comp_add, map_add, hx, hy, map_add, map_add, Preadditive.comp_add,
      map_add, mul_add]

/-- **The Markov property of the quantum trace against all endomorphisms of comodules.** Let
`d` be the quantum dimension of the vector comodule `V` and `z` a scalar with
`d * z = q ^ (n + 1)`. For every endomorphism `f` of the comodule `V^(m+1)` and every element `x`
of the Hecke algebra on `m + 2` strands,
`tr_q ((f ⊗ V) ≫ x) = d * tr_q (f ≫ ε x)`, where `ε` is the conditional expectation with
parameter `z` onto the Hecke algebra on `m + 1` strands. -/
theorem quantumTrace_whiskerRight_comp_lpowHecke {z : ℂ}
    (hz : (∑ i, pivotWeight q n i) * z = (q : ℂ) ^ (n + 1)) (m : ℕ)
    (f : End (KazhdanWenzl.lpow (OqSL.vectorComodule q n) (m + 1)))
    (x : HeckeAlgebraB ℂ ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) (m + 1 + 1)) :
    quantumTraceB (KazhdanWenzl.lpow (OqSL.vectorComodule q n) (m + 1 + 1))
        (f ▷ OqSL.vectorComodule q n ≫ OqSL.lpowHecke q n (m + 1 + 1) x) =
      (∑ i, pivotWeight q n i) *
        quantumTraceB (KazhdanWenzl.lpow (OqSL.vectorComodule q n) (m + 1))
          (f ≫ OqSL.lpowHecke q n (m + 1) (HeckeAlgebraB.Induced.eps z m x)) :=
  quantumTrace_whiskerRight_comp_of_tower hz m
    (KazhdanWenzl.lpow (OqSL.vectorComodule q n) m) (OqSL.lpowHecke q n (m + 1))
    (OqSL.lpowHecke q n (m + 1 + 1)) (fun a => OqSL.lpowHecke_incl q n (m + 1) a)
    (by
      rw [HeckeAlgebraB.Induced.gen_of_lt (Nat.lt_succ_self m)]
      exact OqSL.lpowHecke_T_last q n m) f x

end VerlindeSL
