import Canon.Lemmas.Soergel.BlockBimodule.ConjugateLetter
import Canon.Lemmas.Soergel.BlockBimodule.LeftSplit
import Canon.Lemmas.Soergel.BlockBimodule.RightSplit

/-!
# `R ⊗_{R^P} R` is a retract of a Bott–Samelson bimodule

When the colours are intervals there is a word inside them whose Bott–Samelson bimodule has
`R ⊗_{R^P} R` as a retract (`Soergel.exists_retract_bsBimodule`).  On either side, a
Bott–Samelson bimodule of a word inside the colours acts on `R ⊗_{R^P} R` by shifts of it
(`Soergel.factorsThrough_bsBimodule_tensor_blockBimodule`,
`Soergel.factorsThrough_blockBimodule_tensor_bsBimodule`).
-/

open TensorProduct MvPolynomial

noncomputable section

namespace Soergel

open BimoduleComplex

/-- The differential of a tensor product of complexes without differential vanishes. -/
theorem BimoduleComplex.tensor_d_eq_zero {k : Type} [CommRing k] {n : ℕ}
    (M N : BimoduleComplex k n) (hM : ∀ m, M.d m = 0) (hN : ∀ m, N.d m = 0)
    (u : (M.tensor N).carrier) : (M.tensor N).d u = 0 := by
  induction u using tensor_induction with
  | tmul t x => rw [tensor_d_tmul, hM, hN, BimoduleComplex.zero_tmul, BimoduleComplex.tmul_zero,
      add_zero]
  | add x z hx hz => rw [map_add, hx, hz, add_zero]

variable {k : Type} [Field k] {n : ℕ} {ι : Type*} {c : Fin n → ι}

variable (k n) in
/-- The element `1 ⊗ ⋯ ⊗ 1` of a Bott–Samelson bimodule. -/
def bsBottom : (s : List (Fin (n - 1))) → (bsBimodule k n s).carrier
  | [] => ofPoly 1
  | i :: s => BimoduleComplex.tmul (soergel k n i) (bsBimodule k n s)
      (ofTensor i (1 ⊗ₜ[invariants k n i] 1)) (bsBottom s)

/-- The element `1 ⊗ ⋯ ⊗ 1` sits in the degree minus the length. -/
theorem bsBottom_mem_piece (s : List (Fin (n - 1))) :
    bsBottom k n s ∈ (bsBimodule k n s).piece (-(s.length : ℤ)) 0 := by
  induction s with
  | nil =>
    simp only [List.length_nil, CharP.cast_eq_zero, neg_zero]
    exact ofPoly_one_mem_piece
  | cons i s ih =>
    have h := tmul_mem_piece (soergel k n i) (bsBimodule k n s) (ofTensor_one_mem_piece i) ih
    rw [List.length_cons]
    push_cast
    rwa [show (-1 : ℤ) + -(s.length : ℤ) = -((s.length : ℤ) + 1) by ring, add_zero] at h

/-- The differential of a Bott–Samelson bimodule vanishes. -/
theorem bsBimodule_d_apply (s : List (Fin (n - 1))) (u : (bsBimodule k n s).carrier) :
    (bsBimodule k n s).d u = 0 := by
  induction s with
  | nil => rfl
  | cons i s ih => exact tensor_d_eq_zero _ _ (fun _ => rfl) ih u

/-- A Bott–Samelson bimodule has nothing below the degree of `1 ⊗ ⋯ ⊗ 1`. -/
theorem eq_zero_of_mem_bsBimodule_piece (s : List (Fin (n - 1))) {a b : ℤ}
    (ha : a < -(s.length : ℤ)) {u : (bsBimodule k n s).carrier}
    (hu : u ∈ (bsBimodule k n s).piece a b) : u = 0 := by
  induction s generalizing a b with
  | nil =>
    obtain ⟨f, rfl⟩ := ofPoly.surjective u
    change f ∈ (if b = 0 then polyPiece k n a else ⊥) at hu
    have ha' : a < 0 := by simpa using ha
    by_cases hb : b = 0
    · rw [if_pos hb] at hu
      rw [eq_zero_of_mem_neg ha' hu]
      rfl
    · rw [if_neg hb, Submodule.mem_bot] at hu
      rw [hu]
      exact map_zero _
  | cons i s ih =>
    refine tensor_piece_induction (soergel k n i) (bsBimodule k n s)
      (motive := fun u => u = 0) ?_ rfl ?_ ?_ u hu
    · intro p q t x ht hx
      rw [List.length_cons] at ha
      push_cast at ha
      by_cases hp : p < -1
      · have h0 : t = 0 := by
          obtain ⟨t, rfl⟩ := (ofTensor i).surjective t
          change t ∈ (if q = 0 then soergelPiece k n i (p + 1) else ⊥) at ht
          by_cases hq : q = 0
          · rw [if_pos hq] at ht
            refine (ofTensor i).map_eq_zero_iff.2 ?_
            induction ht using Submodule.span_induction with
            | mem t ht =>
              obtain ⟨d, f, g, hf, hg, rfl⟩ := ht
              by_cases hd : d < 0
              · rw [eq_zero_of_mem_neg hd hf, TensorProduct.zero_tmul]
              · rw [eq_zero_of_mem_neg (show p + 1 - d < 0 by omega) hg, TensorProduct.tmul_zero]
            | zero => rfl
            | add x z _ _ hx hz => rw [hx, hz, add_zero]
            | smul r x _ hx => rw [hx, smul_zero]
          · rw [if_neg hq, Submodule.mem_bot] at ht
            rw [ht, map_zero]
        rw [h0, BimoduleComplex.zero_tmul]
      · rw [ih (a := a - p) (by omega) hx, BimoduleComplex.tmul_zero]
    · intro x z hx hz
      rw [hx, hz, add_zero]
    · intro r x hx
      rw [hx, smul_zero]

/-- The polynomials symmetric in the colours act on `1 ⊗ ⋯ ⊗ 1` in the same way from both sides,
for a word inside the colours. -/
theorem lact_bsBottom {s : List (Fin (n - 1))} (hs : ∀ i ∈ s, c (lo n i) = c (hi n i))
    {f : MvPolynomial (Fin n) k} (hf : f ∈ blockInvariants k c) :
    lact (bsBimodule k n s) f (bsBottom k n s) = ract (bsBimodule k n s) f (bsBottom k n s) := by
  induction s with
  | nil => exact LinearMap.congr_fun (lact_eq_ract_regular k n f) (ofPoly 1)
  | cons i s ih =>
    have hf' : f ∈ invariants k n i := by
      rw [mem_invariants, swapVar]
      exact hf _ _ (hs i List.mem_cons_self)
    change lact ((soergel k n i).tensor (bsBimodule k n s)) f (BimoduleComplex.tmul _ _ _ _) =
      ract ((soergel k n i).tensor (bsBimodule k n s)) f (BimoduleComplex.tmul _ _ _ _)
    rw [lact_tensor_tmul, ract_tensor_tmul, lact_soergel, tmul_one_eq_one_tmul k n i f hf',
      ← ract_soergel, ract_tmul, ih fun j hj => hs j (List.mem_cons_of_mem i hj)]

/-- A product of differences of the two systems of variables is homogeneous. -/
theorem blockDiagonal_mem_piece (c : Fin n → ι) :
    ofBlock c (blockDiagonal k c) ∈
      (blockBimodule k c).piece (2 * ((colourPairs c).card : ℤ)) 0 := by
  classical
  unfold blockDiagonal
  induction (colourPairs c) using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, CharP.cast_eq_zero, mul_zero]
    rw [Algebra.TensorProduct.one_def]
    exact subalgebraOne_mem_piece _
  | insert q s hq ih =>
    rw [Finset.prod_insert hq, sub_mul, map_sub, Finset.card_insert_of_notMem hq]
    push_cast
    have h1 := (blockBimodule k c).xl_mem q.1 _ _ _ ih
    have h2 := (blockBimodule k c).xr_mem q.2 _ _ _ ih
    rw [show 2 * (s.card : ℤ) + 2 = 2 * ((s.card : ℤ) + 1) by ring] at h1 h2
    exact sub_mem h1 h2

/-- The divided differences of a word send the Bott–Samelson bimodule of the word to
`R ⊗_{R^P} R`, taking `1 ⊗ ⋯ ⊗ 1` to their value on the diagonal class. -/
theorem exists_bsToBlock (s : List (Fin (n - 1))) (hs : ∀ i ∈ s, c (lo n i) = c (hi n i)) :
    ∃ ψ : (bsBimodule k n s).carrier →ₗ[k] (blockBimodule k c).carrier,
      IsChainMap (bsBimodule k n s) (blockBimodule k c)
        (2 * ((colourPairs c).card : ℤ) - s.length) 0 ψ ∧
      ψ (bsBottom k n s) =
        ofBlock c (s.foldr (fun i t => blockDemazure k c i t) (blockDiagonal k c)) := by
  induction s with
  | nil =>
    have hΔ : ∀ p, (blockBimodule k c).xl p (ofBlock c (blockDiagonal k c)) =
        (blockBimodule k c).xr p (ofBlock c (blockDiagonal k c)) := xl_blockDiagonal c
    have hb := (isBimodHom_tmul (blockBimodule k c) (regular k n) hΔ (blockDiagonal_mem_piece c))
    have hc : IsChainMap (regular k n) ((blockBimodule k c).tensor (regular k n))
        (2 * ((colourPairs c).card : ℤ)) 0
        (tmulₗ (blockBimodule k c) (regular k n) (ofBlock c (blockDiagonal k c))) :=
      IsChainMap.of_comm hb fun m => by
        change BimoduleComplex.tmul (blockBimodule k c) (regular k n)
            (ofBlock c (blockDiagonal k c)) ((regular k n).d m) =
          ((blockBimodule k c).tensor (regular k n)).d
            (BimoduleComplex.tmul (blockBimodule k c) (regular k n)
              (ofBlock c (blockDiagonal k c)) m)
        have h0 : (regular k n).d m = 0 := rfl
        have h1 : (blockBimodule k c).d (ofBlock c (blockDiagonal k c)) = 0 := rfl
        rw [tensor_d_tmul, h0, h1, BimoduleComplex.zero_tmul, BimoduleComplex.tmul_zero,
          BimoduleComplex.tmul_zero, add_zero]
    refine ⟨_, ((HtpyData.rightUnit (blockBimodule k c)).isChainMap_f.comp hc).congr_deg
      (by simp) (add_zero 0), ?_⟩
    change (rightUnitEquiv (blockBimodule k c)).symm
      (BimoduleComplex.tmul (blockBimodule k c) (regular k n) (ofBlock c (blockDiagonal k c))
        (ofPoly 1)) = _
    rw [← rightUnitEquiv_apply, LinearEquiv.symm_apply_apply]
    rfl
  | cons i s ih =>
    obtain ⟨ψ, hψ, hψb⟩ := ih fun j hj => hs j (List.mem_cons_of_mem i hj)
    have hD := isDescent_blockDemazure (k := k) (hs i List.mem_cons_self)
    obtain ⟨T, hT, hTv⟩ : ∃ T : ((soergel k n i).tensor (blockBimodule k c)).carrier →ₗ[k]
        (blockBimodule k c).carrier,
        IsChainMap ((soergel k n i).tensor (blockBimodule k c)) (blockBimodule k c) (-1) 0 T ∧
        ∀ y, T (BimoduleComplex.tmul (soergel k n i) (blockBimodule k c)
          (ofTensor i (1 ⊗ₜ[invariants k n i] 1)) y) = blockDemazure k c i y := by
      obtain ⟨D, hDeq⟩ : ∃ D : (blockBimodule k c).carrier →ₗ[k] (blockBimodule k c).carrier,
          D = blockDemazure k c i := ⟨_, rfl⟩
      rw [← hDeq] at hD
      refine ⟨Bfun.homOut (lo n i) (hi n i) D ∘ₗ
        (soergelTensorEquiv i (blockBimodule k c)).symm.toLinearMap, ?_, fun y => ?_⟩
      · refine IsChainMap.of_comm
          ((((hD.isSymHom (lo_ne_hi n i)).isBimodHom_homOut (lo_ne_hi n i)).comp
            (IsBimodHom.symm _ (soergelTensorEquiv_isBimodHom i _))).congr_deg
              (by norm_num) (add_zero 0)) fun u => ?_
        have hd : ((soergel k n i).tensor (blockBimodule k c)).d u = 0 :=
          tensor_d_eq_zero _ _ (fun _ => rfl) (fun _ => rfl) u
        rw [hd, map_zero]
        rfl
      · rw [LinearMap.comp_apply, LinearEquiv.coe_coe, soergelTensorEquiv_symm_tmul,
          kappaZero_one, kappaOne_one, map_one, map_zero, Module.End.one_apply,
          LinearMap.zero_apply, map_zero, add_zero, Bfun.homOut_inl]
        exact LinearMap.congr_fun hDeq y
    refine ⟨T ∘ₗ tensorMap LinearMap.id ψ (fun _ _ => rfl) hψ.xl,
      (hT.comp (hψ.tensorLeft (soergel k n i))).congr_deg (by
        rw [List.length_cons]; push_cast; ring) (add_zero 0), ?_⟩
    change T (tensorMap LinearMap.id ψ (fun _ _ => rfl) hψ.xl
      (BimoduleComplex.tmul (soergel k n i) (bsBimodule k n s)
        (ofTensor i (1 ⊗ₜ[invariants k n i] 1)) (bsBottom k n s))) = _
    rw [tensorMap_tmul, LinearMap.id_apply, hTv, hψb, List.foldr_cons]
    rfl

/-- When the colours are intervals, `R ⊗_{R^P} R` is a retract of the shift of a Bott–Samelson
bimodule of a word inside the colours by the length of the word. -/
theorem exists_retract_bsBimodule (hc : HasIntervalFibres c) :
    ∃ s : List (Fin (n - 1)), (∀ i ∈ s, c (lo n i) = c (hi n i)) ∧
      ∃ (φ : (blockBimodule k c).carrier →ₗ[k] (bsBimodule k n s).carrier)
        (ψ : (bsBimodule k n s).carrier →ₗ[k] (blockBimodule k c).carrier),
        IsChainMap (blockBimodule k c) (bsBimodule k n s) (-(s.length : ℤ)) 0 φ ∧
        IsChainMap (bsBimodule k n s) (blockBimodule k c) (s.length : ℤ) 0 ψ ∧
        ψ ∘ₗ φ = LinearMap.id := by
  obtain ⟨s, hs, hlen, hfold⟩ := exists_foldr_blockDemazure_blockDiagonal (k := k) hc
  obtain ⟨ψ, hψ, hψb⟩ := exists_bsToBlock (k := k) s hs
  have hψ' : IsChainMap (bsBimodule k n s) (blockBimodule k c) (s.length : ℤ) 0 ψ :=
    hψ.congr_deg (by rw [hlen]; ring) rfl
  obtain ⟨φ, hφ, hφ1⟩ : ∃ φ : (blockBimodule k c).carrier →ₗ[k] (bsBimodule k n s).carrier,
      IsChainMap (blockBimodule k c) (bsBimodule k n s) (-(s.length : ℤ)) 0 φ ∧
      φ (subalgebraOne (isGradedSubalgebra_blockInvariants k c)) = bsBottom k n s :=
    ⟨subalgebraLift _ _ fun f hf => lact_bsBottom hs hf,
      isChainMap_subalgebraLift _ (bsBottom_mem_piece s) (bsBimodule_d_apply s _),
      subalgebraLift_one⟩
  have hcomp : IsBimodHom (blockBimodule k c) (blockBimodule k c) 0 0 (ψ ∘ₗ φ) :=
    (hψ'.comp hφ).toIsBimodHom.congr_deg (by ring) (add_zero 0)
  refine ⟨s, hs, φ, ψ, hφ, hψ', ?_⟩
  have hsub : IsBimodHom (blockBimodule k c) (blockBimodule k c) 0 0
      (ψ ∘ₗ φ - (LinearMap.id : (blockBimodule k c).carrier →ₗ[k] (blockBimodule k c).carrier)) :=
    hcomp.sub (IsBimodHom.id (blockBimodule k c))
  refine sub_eq_zero.1 (eq_zero_of_isBimodHom (isGradedSubalgebra_blockInvariants k c) hsub ?_)
  have h1 : ψ (φ (subalgebraOne (isGradedSubalgebra_blockInvariants k c))) =
      subalgebraOne (isGradedSubalgebra_blockInvariants k c) := by
    refine (congrArg ψ hφ1).trans (hψb.trans ?_)
    rw [hfold]
    rfl
  exact sub_eq_zero.2 h1

/-- A complex that is unchanged up to sums of shifts by each letter of a word is unchanged by its
Bott–Samelson bimodule on the left. -/
theorem factorsThrough_bsBimodule_tensor {X : BimoduleComplex k n} (s : List (Fin (n - 1)))
    (h : ∀ i ∈ s, FactorsThrough ((soergel k n i).tensor X) X) :
    FactorsThrough ((bsBimodule k n s).tensor X) X := by
  induction s with
  | nil => exact FactorsThrough.of_htpyEquiv (HtpyEquiv.leftUnit X)
  | cons i s ih =>
    exact ((FactorsThrough.of_htpyEquiv (HtpyEquiv.assoc _ _ _)).trans
      ((ih fun j hj => h j (List.mem_cons_of_mem i hj)).tensorLeft _)).trans
        (h i List.mem_cons_self)

/-- A Bott–Samelson bimodule of a word inside the colours acts on `R ⊗_{R^P} R` from the left by
shifts of it. -/
theorem factorsThrough_bsBimodule_tensor_blockBimodule (s : List (Fin (n - 1)))
    (hs : ∀ i ∈ s, c (lo n i) = c (hi n i)) :
    FactorsThrough ((bsBimodule k n s).tensor (blockBimodule k c)) (blockBimodule k c) :=
  factorsThrough_bsBimodule_tensor s fun i hi =>
    (isDescent_blockDemazure (hs i hi)).factorsThrough_soergel_tensor

/-- A Bott–Samelson bimodule of a word inside the colours acts on `R ⊗_{R^P} R` from the right by
shifts of it. -/
theorem factorsThrough_blockBimodule_tensor_bsBimodule (s : List (Fin (n - 1)))
    (hs : ∀ i ∈ s, c (lo n i) = c (hi n i)) :
    FactorsThrough ((blockBimodule k c).tensor (bsBimodule k n s)) (blockBimodule k c) := by
  induction s with
  | nil => exact FactorsThrough.of_htpyEquiv (HtpyEquiv.rightUnit _)
  | cons i s ih =>
    exact ((FactorsThrough.of_htpyEquiv (HtpyEquiv.assoc _ _ _).symm).trans
      ((factorsThrough_blockBimodule_tensor_soergel (hs i List.mem_cons_self)).tensorRight _)).trans
        (ih fun j hj => hs j (List.mem_cons_of_mem i hj))

end Soergel
