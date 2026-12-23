/-
The entries of the monodromy on the vector representation generate the small quantum group of GL_N.
-/
import Canon.Lemmas.Hopf.RMatrix
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.GlBraiding
import Canon.Lemmas.QuantumGroup.ReflectionCoend.Monodromy
import Canon.Lemmas.ShortProofs.CharacterVariety.Finite.Entries
import Canon.Lemmas.StatementNotions.SmallHopf.Monodromy
import Canon.Lemmas.StatementNotions.SmallHopf.Torus

/-!
# The monodromy on the vector representation generates the small quantum group

Let `R` be the R-matrix of the small quantum group of `GL_N` at a root of unity of odd order.  On
the vector representation the matrices of `R₂₁` and `R`, with entries in the small quantum group,
are triangular in opposite senses, with the same torus elements on their diagonals.  So the entries
of their product, the monodromy, generate the entries of both factors.  The entries next to the
diagonals are multiples of the generators `E_p` and `F_p`, up to torus elements.

* `QuantumGroup.ReflectionCoend.adjoin_monodromyMatrix_eq_top`: the entries of the monodromy
  generate the small quantum group.
-/

noncomputable section

open TensorProduct QuantumGroup.ReductiveDatum QuantumGroup.QuiverFrobenius ChainFactorization
  ShortProofs StatementNotions StatementNotions.SmallHopf Supplements.SmallHopf
  FurtherNotions.ModuliAlgebra

namespace QuantumGroup.ReflectionCoend

/-- A triangular decomposition: a subalgebra that contains the entries of `U L`, for matrices `U`
and `L` that are triangular in the opposite senses and have the same diagonal `K`, contains the
entries of both, if it contains with `(K i)²` also `K i` and its inverse. -/
theorem mem_of_triangular {H : Type*} [Ring H] [Algebra ℂ H] {N : ℕ} (A : Subalgebra ℂ H)
    {U L : Fin N → Fin N → H} (hU : ∀ i j, j < i → U i j = 0) (hL : ∀ i j, i < j → L i j = 0)
    (hd : ∀ i, U i i * L i i ∈ A → ∃ x ∈ A, U i i * x = 1 ∧ x * U i i = 1 ∧ L i i = U i i)
    (hA : ∀ i j, ∑ c, U i c * L c j ∈ A) (c : Fin N) :
    (∀ i, U i c ∈ A) ∧ ∀ j, L c j ∈ A := by
  induction c using WellFoundedGT.induction with
  | ind c ih =>
    have key (i j : Fin N) (hij : i = c ∨ j = c) : U i c * L c j ∈ A := by
      have h := hA i j
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)] at h
      refine (A.toSubring.toAddSubgroup.add_mem_cancel_right ?_).1 h
      refine sum_mem fun d hd => ?_
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hd) with hdc | hdc
      · have h0 : U i d * L d j = 0 := by
          rcases hij with rfl | rfl
          · rw [hU _ _ hdc, zero_mul]
          · rw [hL _ _ hdc, mul_zero]
        exact h0 ▸ zero_mem _
      · exact A.mul_mem ((ih d hdc).1 i) ((ih d hdc).2 j)
    obtain ⟨x, hx, h1, h2, h3⟩ := hd c (key c c (Or.inl rfl))
    constructor
    · intro i
      have h := A.mul_mem (key i c (Or.inr rfl)) hx
      rwa [h3, mul_assoc, h1, mul_one] at h
    · intro j
      have h := A.mul_mem hx (key c j (Or.inl rfl))
      rwa [← mul_assoc, h2, one_mul] at h

section Entries

variable {H : Type*} [Ring H] [Algebra ℂ H] {N : ℕ} (ρ : H →ₐ[ℂ] Module.End ℂ (Fin N → ℂ))

/-- An entry of the matrix of an element of `H ⊗ H` on a representation of `H` with a basis. -/
abbrev matrixEntry (X : H ⊗[ℂ] H) (i j : Fin N) : H :=
  coef (Algebra.TensorProduct.map ρ (AlgHom.id ℂ H) X) (Pi.single j 1)
    (LinearMap.proj i : (Fin N → ℂ) →ₗ[ℂ] ℂ)

/-- The entries of a pure tensor. -/
theorem matrixEntry_tmul (x y : H) (i j : Fin N) :
    matrixEntry ρ (x ⊗ₜ[ℂ] y) i j = ρ x (Pi.single j 1) i • y := by
  rw [matrixEntry, Algebra.TensorProduct.map_tmul, coef_tmul]
  rfl

/-- The entries of a sum. -/
theorem matrixEntry_add (X Y : H ⊗[ℂ] H) (i j : Fin N) :
    matrixEntry ρ (X + Y) i j = matrixEntry ρ X i j + matrixEntry ρ Y i j := by
  simp only [matrixEntry, coef, map_add, LinearMap.add_apply]

/-- The entries of a product. -/
theorem matrixEntry_mul (X Y : H ⊗[ℂ] H) (i j : Fin N) :
    matrixEntry ρ (X * Y) i j = ∑ c, matrixEntry ρ X i c * matrixEntry ρ Y c j := by
  have h (c : Fin N) : (Pi.basisFun ℂ (Fin N)).coord c = LinearMap.proj c :=
    LinearMap.ext fun _ => rfl
  rw [matrixEntry, map_mul, coef_mul _ _ _ _ (Pi.basisFun ℂ (Fin N))]
  simp only [h, Pi.basisFun_apply]

/-- The action of an entry on another representation. -/
theorem apply_matrixEntry {W : Type*} [AddCommGroup W] [Module ℂ W] (σ : H →ₐ[ℂ] Module.End ℂ W)
    (X : H ⊗[ℂ] H) (i j : Fin N) (w : W) : σ (matrixEntry ρ X i j) w =
      TensorProduct.lid ℂ W ((LinearMap.proj i : (Fin N → ℂ) →ₗ[ℂ] ℂ).rTensor W
        (pairRep ρ σ X (Pi.single j 1 ⊗ₜ[ℂ] w))) := by
  induction X using TensorProduct.induction_on with
  | zero => simp [matrixEntry, coef]
  | add x y hx hy =>
    rw [matrixEntry_add, map_add, LinearMap.add_apply, hx, hy]
    simp only [map_add, LinearMap.add_apply]
  | tmul x y =>
    rw [matrixEntry_tmul, map_smul]
    rfl

end Entries

variable {N : ℕ} {q : ℂˣ}

/-- The weights of the vector representation increase with the index along the negative roots. -/
theorem single_ne_single_sub {ν : Fin (N - 1) →₀ ℤ} (h0 : 0 ≤ ν) (h1 : ν ≠ 0) {i j : Fin N}
    (hij : i ≤ j) : (Pi.single i 1 : Fin N → ℤ) ≠
      Pi.single j 1 - Finsupp.linearCombination ℤ (gl N).root ν := by
  intro h
  let f : (Fin N → ℤ) →ₗ[ℤ] ℤ := ∑ a : Fin N, (a.val : ℤ) • LinearMap.proj a
  have hf (a : Fin N) : f (Pi.single a 1) = a.val := by
    simp [f, LinearMap.sum_apply, Pi.single_apply]
  have hr (p : Fin (N - 1)) : f ((gl N).root p) = -1 := by
    rw [gl_root, map_sub, hf, hf]
    simp [lowIdx, highIdx]
  have h := congrArg f h
  rw [map_sub, hf, hf, Finsupp.linearCombination_apply,
    Finsupp.sum_fintype ν (fun p a => a • (gl N).root p) fun p => zero_smul _ _, map_sum] at h
  simp only [map_smul, hr, smul_eq_mul, mul_neg, mul_one, Finset.sum_neg_distrib,
    sub_neg_eq_add] at h
  obtain ⟨p, hp⟩ := Finsupp.ne_iff.1 h1
  have h2 : 0 < ∑ p, ν p := Finset.sum_pos' (fun p _ => h0 p)
    ⟨p, Finset.mem_univ _, lt_of_le_of_ne (h0 p) hp.symm⟩
  have h3 : i.val ≤ j.val := hij
  omega

/-- The value of the torus element on the diagonal on a vector of a given weight. -/
private theorem smul_single_smul (P : FreeLusztigRep (gl N) ℂ q) {y : Fin N → ℤ} {w : P.obj.V}
    (hw : w ∈ P.obj.weight y) {c : ℂˣ} {i j : Fin N} (hc : c = q ^ (-y j)) :
    (c : ℂ) • (Pi.single j 1 : Fin N → ℂ) i • w =
      rep P (if i = j then K (gl N) q (-Pi.evalAddMonoidHom (fun _ => ℤ) i) else 0) w := by
  split_ifs with hij
  · rw [hij, Pi.single_eq_same, one_smul, hc]
    exact (P.obj.K_apply (-Pi.evalAddMonoidHom (fun _ => ℤ) j) y w hw).symm
  · rw [Pi.single_eq_of_ne hij, zero_smul, smul_zero, map_zero, LinearMap.zero_apply]

variable (N q) in
/-- The action of the small quantum group on the vector representation. -/
abbrev smallVectorRep : SmallHopf (gl N) q →ₐ[ℂ] Module.End ℂ (Fin N → ℂ) :=
  rep (glVector N q)

/-- The raising operators of the vector representation. -/
theorem smallVectorRep_E (p : Fin (N - 1)) (a : Fin N) :
    smallVectorRep N q (E (gl N) q p) (Pi.single a 1) =
      if a = highIdx p then Pi.single (lowIdx p) 1 else 0 := by
  have h : (vectorRep N q (RestrictedUq.E (gl N).latticeDatum ℂ q p 1)).mulVec
      (Pi.single a 1 : Fin N → ℂ) = if a = highIdx p then Pi.single (lowIdx p) 1 else 0 := by
    rw [vectorRep_E, eMat, Matrix.single_mulVec_eq, Pi.single_apply]
    simp [eq_comm]
  exact h

/-- The lowering operators of the vector representation. -/
theorem smallVectorRep_F (p : Fin (N - 1)) (a : Fin N) :
    smallVectorRep N q (F (gl N) q p) (Pi.single a 1) =
      if a = lowIdx p then Pi.single (highIdx p) 1 else 0 :=
  rho_F_basisVec N q p a

/-- The torus of the vector representation. -/
theorem smallVectorRep_K (μ : (Fin N → ℤ) →+ ℤ) (a : Fin N) :
    smallVectorRep N q (K (gl N) q μ) (Pi.single a 1) =
      ((q ^ μ (Pi.single a 1) : ℂˣ) : ℂ) • Pi.single a 1 :=
  (glVector N q).obj.K_apply μ _ _ (basisVec_mem_weight N q a)

/-- The simple roots have the value one on the coordinate of their lower basis vector. -/
private theorem eval_root (p : Fin (N - 1)) :
    Pi.evalAddMonoidHom (fun _ => ℤ) (lowIdx p) ((gl N).root p) = 1 := by
  have hlt : lowIdx p ≠ highIdx p := Fin.ne_of_lt (Nat.lt_succ_self p.val)
  rw [gl_root]
  simp [hlt]

variable {R : SmallHopf (gl N) q ⊗[ℂ] SmallHopf (gl N) q}
  (hR : ∀ V W : FreeLusztigRep (gl N) ℂ q, Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
    (Algebra.TensorProduct.map (rep V) (rep W) R) = rMatrix (glData N q) V W)
  [hq : Fact ((gl N).IsFrobeniusOrder q)]
include hR

/-- The matrix of the R-matrix on the vector representation is triangular, with torus elements on
its diagonal. -/
theorem matrixEntry_of_le {i j : Fin N} (hij : i ≤ j) :
    matrixEntry (smallVectorRep N q) R i j =
      if i = j then K (gl N) q (-Pi.evalAddMonoidHom (fun _ => ℤ) i) else 0 := by
  obtain ⟨P, hP⟩ := exists_injective_rep hq.1
  refine hP (P.obj.linearMap_ext fun y w hw => ?_)
  have h := apply_rMatrix_tmul (glData N q) (glVector N q) P (basisVec_mem_weight N q j) hw
    ((TensorProduct.lid ℂ P.obj.V).toLinearMap ∘ₗ
      (LinearMap.proj i : (Fin N → ℂ) →ₗ[ℂ] ℂ).rTensor P.obj.V) fun ν h0 h1 v' hv' w' _ =>
        (congrArg (· • w') (hv' i (single_ne_single_sub h0 h1 hij))).trans (zero_smul _ _)
  rw [apply_matrixEntry]
  refine ((congrArg _ (LinearMap.congr_fun (hR _ P) _)).trans h).trans (smul_single_smul P hw ?_)
  simp [RibbonDatum.bicharacter, glData, Pi.single_apply]

/-- The matrix of the R-matrix with exchanged legs is triangular in the opposite sense, with the
same diagonal. -/
theorem matrixEntry_comm_of_le {i j : Fin N} (hij : j ≤ i) :
    matrixEntry (smallVectorRep N q) (TensorProduct.comm ℂ _ _ R) i j =
      if i = j then K (gl N) q (-Pi.evalAddMonoidHom (fun _ => ℤ) i) else 0 := by
  obtain ⟨P, hP⟩ := exists_injective_rep hq.1
  refine hP (P.obj.linearMap_ext fun y w hw => ?_)
  have h := apply_rMatrix_tmul (glData N q) P (glVector N q) hw (basisVec_mem_weight N q j)
    ((TensorProduct.rid ℂ P.obj.V).toLinearMap ∘ₗ
      (LinearMap.proj i : (Fin N → ℂ) →ₗ[ℂ] ℂ).lTensor P.obj.V) fun ν h0 h1 w' _ v' hv' =>
        (congrArg (· • w') (hv' i fun h => single_ne_single_sub h0 h1 hij
          (eq_sub_of_add_eq h.symm))).trans (zero_smul _ _)
  rw [apply_matrixEntry, ← rid_lTensor_pairRep_comm (rep P) (rep (glVector N q)),
    TensorProduct.comm_comm]
  refine ((congrArg _ (LinearMap.congr_fun (hR P _) _)).trans h).trans (smul_single_smul P hw ?_)
  simp [RibbonDatum.bicharacter, glData, Pi.single_apply]

/-- The entry of the R-matrix next to the diagonal is a multiple of `E_p K`. -/
theorem matrixEntry_high_low (p : Fin (N - 1)) :
    matrixEntry (smallVectorRep N q) R (highIdx p) (lowIdx p) = ((q : ℂ)⁻¹ - q) •
      (E (gl N) q p * K (gl N) q (-Pi.evalAddMonoidHom (fun _ => ℤ) (lowIdx p))) := by
  have h := congrArg (fun X => matrixEntry (smallVectorRep N q) X (lowIdx p) (lowIdx p))
    ((isUniversalRMatrix hR).mul_comul (E (gl N) q p))
  have hlt : lowIdx p ≠ highIdx p := Fin.ne_of_lt (Nat.lt_succ_self p.val)
  simp only [comul_E, map_add, TensorProduct.comm_tmul, mul_add, add_mul, matrixEntry_add,
    matrixEntry_mul, matrixEntry_tmul] at h
  simp only [smallVectorRep_E, smallVectorRep_K, map_one, Module.End.one_apply, if_neg hlt,
    Pi.zero_apply, Pi.smul_apply, Pi.single_apply, ite_apply, zero_smul, mul_zero, smul_eq_mul,
    mul_ite, ite_smul, ite_mul, zero_mul, one_smul, mul_one, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, zero_add, one_mul,
    smul_mul_assoc, latticeDatum_gl_root, coroot_single, sub_zero, zpow_one] at h
  rw [matrixEntry_of_le hR le_rfl, if_pos rfl, K_mul_E, AddMonoidHom.neg_apply, eval_root,
    zpow_neg_one, Units.val_inv_eq_inv_val] at h
  rw [sub_smul, eq_sub_iff_add_eq, add_comm]
  exact h.symm

/-- The entry of the R-matrix with exchanged legs next to the diagonal is a multiple of a torus
element and `F_p`. -/
theorem matrixEntry_comm_low_high (p : Fin (N - 1)) :
    matrixEntry (smallVectorRep N q) (TensorProduct.comm ℂ _ _ R) (lowIdx p) (highIdx p) *
        K (gl N) q (-(gl N).coroot p) = ((q : ℂ)⁻¹ - q) •
      (F (gl N) q p * K (gl N) q (-Pi.evalAddMonoidHom (fun _ => ℤ) (lowIdx p))) := by
  have h := congrArg (fun X => matrixEntry (smallVectorRep N q)
      (TensorProduct.comm ℂ _ _ X) (lowIdx p) (lowIdx p))
    ((isUniversalRMatrix hR).mul_comul (F (gl N) q p))
  have hlt : lowIdx p ≠ highIdx p := Fin.ne_of_lt (Nat.lt_succ_self p.val)
  simp only [Hopf.comm_mul, comul_F, map_add, TensorProduct.comm_tmul, mul_add, add_mul,
    matrixEntry_add, matrixEntry_mul, matrixEntry_tmul] at h
  simp only [smallVectorRep_F, smallVectorRep_K, map_one, Module.End.one_apply, if_pos,
    Pi.zero_apply, Pi.smul_apply, Pi.single_apply, ite_apply, zero_smul, mul_zero, smul_eq_mul,
    mul_ite, ite_smul, ite_mul, zero_mul, one_smul, mul_one, if_neg hlt, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, zero_add, smul_mul_assoc, AddMonoidHom.neg_apply,
    latticeDatum_gl_root, coroot_single, sub_zero] at h
  rw [matrixEntry_comm_of_le hR le_rfl, if_pos rfl, K_mul_F, AddMonoidHom.neg_apply, eval_root,
    neg_neg, zpow_one, zpow_neg_one, Units.val_inv_eq_inv_val] at h
  rw [sub_smul, eq_sub_iff_add_eq, add_comm]
  exact h

/-- **The entries of the monodromy on the vector representation generate the small quantum group of
`GL_N`.** -/
theorem adjoin_monodromyMatrix_eq_top :
    Algebra.adjoin ℂ (Set.range (entriesOf (monodromyMatrix R (glVector N q)))) = ⊤ := by
  set A := Algebra.adjoin ℂ (Set.range (entriesOf (monodromyMatrix R (glVector N q)))) with hA
  let ev (a : Fin N) : (Fin N → ℤ) →+ ℤ := Pi.evalAddMonoidHom (fun _ => ℤ) a
  have hneg (μ : (Fin N → ℤ) →+ ℤ) (h : K (gl N) q μ ∈ A) : K (gl N) q (-μ) ∈ A := by
    have h1 : K (gl N) q μ * K (gl N) q μ ^ (orderOf q - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel hq.1.one_lt.le, K_pow_orderOf]
    have h2 : K (gl N) q (-μ) * K (gl N) q μ = 1 := by
      rw [← K_add, neg_add_cancel, K_zero]
    exact left_inv_eq_right_inv h2 h1 ▸ A.pow_mem h _
  have hsq (μ : (Fin N → ℤ) →+ ℤ) (h : K (gl N) q μ * K (gl N) q μ ∈ A) : K (gl N) q μ ∈ A := by
    obtain ⟨m, hm⟩ := hq.1.odd
    have h1 : (K (gl N) q μ * K (gl N) q μ) ^ (m + 1) = K (gl N) q μ := by
      rw [← pow_two, ← pow_mul, show 2 * (m + 1) = orderOf q + 1 by omega, pow_succ,
        K_pow_orderOf, one_mul]
    exact h1 ▸ A.pow_mem h _
  have hdiag (i : Fin N) : matrixEntry (smallVectorRep N q) (TensorProduct.comm ℂ _ _ R) i i =
        K (gl N) q (-ev i) ∧ matrixEntry (smallVectorRep N q) R i i = K (gl N) q (-ev i) :=
    ⟨(matrixEntry_comm_of_le hR le_rfl).trans (if_pos rfl),
      (matrixEntry_of_le hR le_rfl).trans (if_pos rfl)⟩
  have key := mem_of_triangular A
    (fun i j h => (matrixEntry_comm_of_le hR h.le).trans (if_neg h.ne'))
    (fun i j h => (matrixEntry_of_le hR h.le).trans (if_neg h.ne))
    (fun i h => by
      rw [(hdiag i).1, (hdiag i).2] at h ⊢
      refine ⟨K (gl N) q (ev i), neg_neg (ev i) ▸ hneg _ (hsq _ h), ?_, ?_, rfl⟩
      · rw [← K_add, neg_add_cancel, K_zero]
      · rw [← K_add, add_neg_cancel, K_zero])
    (fun i j => matrixEntry_mul (smallVectorRep N q) (TensorProduct.comm ℂ _ _ R) R i j ▸
      Algebra.subset_adjoin ⟨_, rfl⟩)
  have hev (a : Fin N) : K (gl N) q (ev a) ∈ A :=
    neg_neg (ev a) ▸ hneg _ ((hdiag a).2 ▸ (key a).2 a)
  have hK (μ : (Fin N → ℤ) →+ ℤ) : K (gl N) q μ ∈ A := by
    let S : AddSubgroup ((Fin N → ℤ) →+ ℤ) :=
      { carrier := {μ | K (gl N) q μ ∈ A}
        zero_mem' := (congrArg (· ∈ A) K_zero).mpr A.one_mem
        add_mem' := fun {μ ν} h h' => (congrArg (· ∈ A) (K_add μ ν)).mpr (A.mul_mem h h')
        neg_mem' := fun {μ} h => hneg μ h }
    have h : μ = ∑ a, μ (Pi.single a 1) • ev a := by
      refine AddMonoidHom.functions_ext' _ _ _ fun a => AddMonoidHom.ext_int ?_
      simp [ev, Pi.single_apply]
    exact h ▸ S.sum_mem fun a _ => S.zsmul_mem (hev a) _
  have hc : (q : ℂ)⁻¹ - q ≠ 0 := fun h => by
    have h1 : q ^ 2 = 1 := Units.ext (by
      rw [Units.val_pow_eq_pow_val, pow_two, Units.val_one]
      nth_rw 1 [← sub_eq_zero.1 h]
      exact inv_mul_cancel₀ q.ne_zero)
    have h2 := Nat.le_of_dvd two_pos (orderOf_dvd_of_pow_eq_one h1)
    have h3 := hq.1.odd
    have h4 := hq.1.one_lt
    rw [show orderOf q = 2 by omega] at h3
    exact absurd h3 (by decide)
  have hdiv (p : Fin (N - 1)) (x : SmallHopf (gl N) q)
      (h : ((q : ℂ)⁻¹ - q) • (x * K (gl N) q (-ev (lowIdx p))) ∈ A) : x ∈ A := by
    have h1 := A.mul_mem (A.smul_mem h ((q : ℂ)⁻¹ - q)⁻¹) (hev (lowIdx p))
    rwa [inv_smul_smul₀ hc, mul_assoc, ← K_add, neg_add_cancel, K_zero, mul_one] at h1
  exact eq_top_of_generators
    (fun p => hdiv p _ (matrixEntry_high_low hR p ▸ (key (highIdx p)).2 _))
    (fun p => hdiv p _ (matrixEntry_comm_low_high hR p ▸ A.mul_mem ((key (highIdx p)).1 _) (hK _)))
    hK

end QuantumGroup.ReflectionCoend

end
