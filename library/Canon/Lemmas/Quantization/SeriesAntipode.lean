import Canon.Lemmas.Quantization.SeriesCalculus

/-!
# Antipodes of deformed bialgebras, in coefficients

A bialgebra structure on `U⟦h⟧`, given by sequences of linear maps, whose reduction modulo `h`
has an antipode has an antipode: for the convolution product the identity is invertible, because
its product with the antipode of the reduction is the convolution unit plus a multiple of `h`.

## Main definitions

* `FormalLinearMap.seriesConvolution`: the convolution product of sequences.

## Main results

* `FormalLinearMap.exists_seriesAntipode`: the antipode of a deformed bialgebra.
-/

noncomputable section

open scoped TensorProduct
open TensorProduct (assoc lid rid)

namespace FormalLinearMap

/-- A self-map of sequences whose term of index `n` depends only on the terms of index less than
`n` has a fixed point. -/
theorem exists_fixedPoint_of_causal {M : Type*} [Zero M] (Φ : (ℕ → M) → ℕ → M)
    (h : ∀ f f' : ℕ → M, ∀ n, (∀ j < n, f j = f' j) → Φ f n = Φ f' n) :
    ∃ L : ℕ → M, Φ L = L := by
  have key : ∀ n N, n < N → Φ^[N] 0 n = Φ^[n + 1] 0 n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro N hN
      obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_lt hN
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      refine h _ _ n fun j hj => ?_
      rw [ih j hj (n + N) (by omega), ih j hj n hj]
  refine ⟨fun n => Φ^[n + 1] 0 n, funext fun n => ?_⟩
  rw [Function.iterate_succ_apply']
  exact h _ _ n fun j hj => (key j n hj).symm

variable {k : Type*} [CommRing k] {U : Type*} [AddCommGroup U] [Module k U]
  {mul : ℕ → U ⊗[k] U →ₗ[k] U} {unit : ℕ → k →ₗ[k] U} {comul : ℕ → U →ₗ[k] U ⊗[k] U}
  {counit : ℕ → U →ₗ[k] k}

/-- The convolution product `mul ∘ (f ⊗ g) ∘ comul` of two sequences of endomorphisms. -/
def seriesConvolution (mul : ℕ → U ⊗[k] U →ₗ[k] U) (comul : ℕ → U →ₗ[k] U ⊗[k] U)
    (f g : ℕ → U →ₗ[k] U) : ℕ → U →ₗ[k] U :=
  (seriesComp mul (seriesComp (seriesTensor f g) comul))

/-- The convolution product is associative. -/
theorem seriesConvolution_assoc (hmul : (seriesComp mul (seriesTensor mul (seriesConst
      LinearMap.id))) = (seriesComp mul (seriesComp (seriesTensor (seriesConst LinearMap.id)
          mul) (seriesConst (LinearEquiv.toLinearMap (assoc k U U U))))))
    (hco : (seriesComp (seriesConst (LinearEquiv.toLinearMap (assoc k U U U))) (seriesComp
        (seriesTensor comul (seriesConst LinearMap.id)) comul)) = (seriesComp (seriesTensor
            (seriesConst LinearMap.id) comul) comul))
    (f g h : ℕ → U →ₗ[k] U) :
    seriesConvolution mul comul (seriesConvolution mul comul f g) h =
      seriesConvolution mul comul f (seriesConvolution mul comul g h) := by
  have e1 : (seriesTensor (seriesComp mul (seriesComp (seriesTensor f g) comul)) h) =
      (seriesComp (seriesTensor mul (seriesConst LinearMap.id)) (seriesComp (seriesTensor
          (seriesTensor f g) h) (seriesTensor comul (seriesConst LinearMap.id)))) := by
    rw [seriesTensor_comp_seriesTensor, seriesTensor_comp_seriesTensor, seriesComp_id,
      id_seriesComp]
  have e2 : (seriesTensor f (seriesComp mul (seriesComp (seriesTensor g h) comul))) =
      (seriesComp (seriesTensor (seriesConst LinearMap.id) mul) (seriesComp (seriesTensor f
          (seriesTensor g h)) (seriesTensor (seriesConst LinearMap.id) comul))) := by
    rw [seriesTensor_comp_seriesTensor, seriesTensor_comp_seriesTensor, seriesComp_id,
      id_seriesComp]
  simp only [seriesConvolution, e1, e2, seriesComp_assoc]
  rw [← seriesComp_assoc mul, hmul, seriesComp_assoc, seriesComp_assoc,
    ← seriesComp_assoc (seriesConst (LinearEquiv.toLinearMap (assoc k U U U))),
        assoc_seriesTensor, seriesComp_assoc, hco]

/-- The unit after the counit is a left unit for convolution. -/
theorem seriesConvolution_unit_left (h1 : (seriesComp mul (seriesTensor unit (seriesConst
      LinearMap.id))) = (seriesConst (LinearEquiv.toLinearMap (lid k U))))
    (h2 : (seriesComp (seriesTensor counit (seriesConst LinearMap.id)) comul) = (seriesConst
        (LinearEquiv.toLinearMap ((lid k U).symm)))) (f : ℕ → U →ₗ[k] U) :
    seriesConvolution mul comul (seriesComp unit counit) f = f := by
  have e : (seriesTensor (seriesComp unit counit) f) = (seriesComp (seriesTensor unit
        (seriesConst LinearMap.id)) (seriesComp (seriesTensor (seriesConst LinearMap.id) f)
            (seriesTensor counit (seriesConst LinearMap.id)))) := by
    rw [seriesTensor_comp_seriesTensor, seriesTensor_comp_seriesTensor, seriesComp_id,
      id_seriesComp, id_seriesComp]
  simp only [seriesConvolution, e, seriesComp_assoc]
  rw [h2, ← seriesComp_assoc mul, h1, ← seriesComp_assoc, lid_seriesTensor, seriesComp_assoc,
    seriesConst_seriesComp_seriesConst, ← LinearEquiv.coe_trans, LinearEquiv.symm_trans_self,
    LinearEquiv.refl_toLinearMap, seriesComp_id]

/-- The unit after the counit is a right unit for convolution. -/
theorem seriesConvolution_unit_right (h1 : (seriesComp mul (seriesTensor (seriesConst
      LinearMap.id) unit)) = (seriesConst (LinearEquiv.toLinearMap (rid k U))))
    (h2 : (seriesComp (seriesTensor (seriesConst LinearMap.id) counit) comul) = (seriesConst
        (LinearEquiv.toLinearMap ((rid k U).symm)))) (f : ℕ → U →ₗ[k] U) :
    seriesConvolution mul comul f (seriesComp unit counit) = f := by
  have e : (seriesTensor f (seriesComp unit counit)) = (seriesComp (seriesTensor (seriesConst
        LinearMap.id) unit) (seriesComp (seriesTensor f (seriesConst LinearMap.id))
            (seriesTensor (seriesConst LinearMap.id) counit))) := by
    rw [seriesTensor_comp_seriesTensor, seriesTensor_comp_seriesTensor, seriesComp_id,
      id_seriesComp, id_seriesComp]
  simp only [seriesConvolution, e, seriesComp_assoc]
  rw [h2, ← seriesComp_assoc mul, h1, ← seriesComp_assoc, rid_seriesTensor, seriesComp_assoc,
    seriesConst_seriesComp_seriesConst, ← LinearEquiv.coe_trans, LinearEquiv.symm_trans_self,
    LinearEquiv.refl_toLinearMap, seriesComp_id]

/-- Convolution is subtractive in the left factor. -/
theorem sub_seriesConvolution (f f' g : ℕ → U →ₗ[k] U) :
    seriesConvolution mul comul (f - f') g =
      seriesConvolution mul comul f g - seriesConvolution mul comul f' g := by
  simp only [seriesConvolution, sub_seriesTensor, sub_seriesComp, seriesComp_sub]

/-- Convolution is subtractive in the right factor. -/
theorem seriesConvolution_sub (f g g' : ℕ → U →ₗ[k] U) :
    seriesConvolution mul comul f (g - g') =
      seriesConvolution mul comul f g - seriesConvolution mul comul f g' := by
  simp only [seriesConvolution, seriesTensor_sub, sub_seriesComp, seriesComp_sub]

/-- The term of index `n` of a convolution product depends only on the terms of index less
than `n` of one factor when the other factor has no term of index `0`. -/
theorem seriesConvolution_congr {D f f' : ℕ → U →ₗ[k] U} (hD : D 0 = 0) {n : ℕ}
    (h : ∀ j < n, f j = f' j) :
    seriesConvolution mul comul f D n = seriesConvolution mul comul f' D n ∧
      seriesConvolution mul comul D f n = seriesConvolution mul comul D f' n := by
  constructor
  all_goals
    simp only [seriesConvolution, seriesComp, seriesTensor]
    refine Finset.sum_congr rfl fun p hp => congrArg _ (Finset.sum_congr rfl fun q hq =>
      congrArg (fun u => u ∘ₗ _) (Finset.sum_congr rfl fun s hs => ?_))
    rw [Finset.mem_antidiagonal] at hp hq hs
  · rcases Nat.eq_zero_or_pos s.2 with h0 | h0
    · simp [h0, hD]
    · rw [h s.1 (by omega)]
  · rcases Nat.eq_zero_or_pos s.1 with h0 | h0
    · simp [h0, hD]
    · rw [h s.2 (by omega)]

/-- A bialgebra structure in coefficients whose reduction modulo `h` has an antipode `S₀` has an
antipode. -/
theorem exists_seriesAntipode
    (hmul : (seriesComp mul (seriesTensor mul (seriesConst LinearMap.id))) = (seriesComp mul
        (seriesComp (seriesTensor (seriesConst LinearMap.id) mul) (seriesConst
            (LinearEquiv.toLinearMap (assoc k U U U))))))
    (hco : (seriesComp (seriesConst (LinearEquiv.toLinearMap (assoc k U U U))) (seriesComp
        (seriesTensor comul (seriesConst LinearMap.id)) comul)) = (seriesComp (seriesTensor
            (seriesConst LinearMap.id) comul) comul))
    (h1l : (seriesComp mul (seriesTensor unit (seriesConst LinearMap.id))) = (seriesConst
        (LinearEquiv.toLinearMap (lid k U)))) (h1r : (seriesComp mul (seriesTensor (seriesConst
            LinearMap.id) unit)) = (seriesConst (LinearEquiv.toLinearMap (rid k U))))
    (h2l : (seriesComp (seriesTensor counit (seriesConst LinearMap.id)) comul) = (seriesConst
        (LinearEquiv.toLinearMap ((lid k U).symm))))
    (h2r : (seriesComp (seriesTensor (seriesConst LinearMap.id) counit) comul) = (seriesConst
        (LinearEquiv.toLinearMap ((rid k U).symm))))
    (S₀ : U →ₗ[k] U)
    (hl : mul 0 ∘ₗ TensorProduct.map S₀ LinearMap.id ∘ₗ comul 0 = unit 0 ∘ₗ counit 0)
    (hr : mul 0 ∘ₗ TensorProduct.map LinearMap.id S₀ ∘ₗ comul 0 = unit 0 ∘ₗ counit 0) :
    ∃ S : ℕ → U →ₗ[k] U, (seriesComp mul (seriesComp (seriesTensor S (seriesConst LinearMap.id))
        comul)) = (seriesComp unit counit) ∧
      (seriesComp mul (seriesComp (seriesTensor (seriesConst LinearMap.id) S) comul)) =
          (seriesComp unit counit) := by
  set e : ℕ → U →ₗ[k] U := (seriesComp unit counit)
  have hassoc := seriesConvolution_assoc hmul hco
  have hel : ∀ f, seriesConvolution mul comul e f = f := seriesConvolution_unit_left h1l h2l
  have her : ∀ f, seriesConvolution mul comul f e = f := seriesConvolution_unit_right h1r h2r
  have h0 : ∀ f g : ℕ → U →ₗ[k] U, seriesConvolution mul comul f g 0 =
      mul 0 ∘ₗ TensorProduct.map (f 0) (g 0) ∘ₗ comul 0 := fun f g => by
    simp [seriesConvolution, seriesComp, seriesTensor]
  have he0 : e 0 = unit 0 ∘ₗ counit 0 := by simp [e, seriesComp]
  obtain ⟨L, hL⟩ : ∃ L, seriesConvolution mul comul L (seriesConst LinearMap.id) = e := by
    set D : ℕ → U →ₗ[k] U := e - seriesConvolution mul comul (seriesConst S₀) (seriesConst
        LinearMap.id) with hD
    have hD0 : D 0 = 0 := by
      simp [hD, h0, he0, seriesConst, hl]
    obtain ⟨P, hP⟩ := exists_fixedPoint_of_causal (fun f => e + seriesConvolution mul comul f D)
      fun f f' n h => congrArg (e n + ·) (seriesConvolution_congr hD0 h).1
    refine ⟨seriesConvolution mul comul P (seriesConst S₀), ?_⟩
    have hE : seriesConvolution mul comul (seriesConst S₀) (seriesConst LinearMap.id) = e - D :=
          by rw [hD, sub_sub_self]
    rw [hassoc, hE, seriesConvolution_sub, her]
    conv_lhs => arg 1; rw [← hP]
    exact add_sub_cancel_right _ _
  obtain ⟨R, hR⟩ : ∃ R, seriesConvolution mul comul (seriesConst LinearMap.id) R = e := by
    set D : ℕ → U →ₗ[k] U := e - seriesConvolution mul comul (seriesConst LinearMap.id)
        (seriesConst S₀) with hD
    have hD0 : D 0 = 0 := by
      simp [hD, h0, he0, seriesConst, hr]
    obtain ⟨P, hP⟩ := exists_fixedPoint_of_causal (fun f => e + seriesConvolution mul comul D f)
      fun f f' n h => congrArg (e n + ·) (seriesConvolution_congr hD0 h).2
    refine ⟨seriesConvolution mul comul (seriesConst S₀) P, ?_⟩
    have hE : seriesConvolution mul comul (seriesConst LinearMap.id) (seriesConst S₀) = e - D :=
          by rw [hD, sub_sub_self]
    rw [← hassoc, hE, sub_seriesConvolution, hel]
    conv_lhs => arg 1; rw [← hP]
    exact add_sub_cancel_right _ _
  have hLR : L = R := by
    rw [← her L, ← hR, ← hassoc, hL, hel]
  exact ⟨L, hL, hLR ▸ hR⟩

end FormalLinearMap

end
