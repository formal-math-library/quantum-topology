/-
The quantum Weyl element on a tensor product of two modules of a quantum group.
-/
import Canon.Lemmas.Hopf.Representation
import Canon.Lemmas.QuantumGroup.HopfAlgebra
import Canon.Lemmas.QuantumGroup.HighestWeight.TensorCharacter
import Canon.Lemmas.QuantumGroup.SmallModules
import Canon.Lemmas.SharedLemmas.Switch.QuantumWeyl.RankOne
import Canon.Lemmas.SharedLemmas.Switch.QuantumWeyl.SlTwoRMatrix

/-!
# `(w_i ⊗ w_i) R_i` intertwines the operators of `w_i`

Let `M`, `N`, `L` be finite-dimensional modules over `U_q(𝔤)` at `q = s ^ 4`, the sums of their
weight spaces, with `s` not a root of unity.  Every homomorphism `φ : L → M ⊗ N` intertwines the
operator of `w_i` on `L` with `(w_i ⊗ w_i) R_i` on `M ⊗ N`.

* `isTensorRMatrix_tensorRep`: the operators on `M ⊗ N` form a tensor product of quantum `sl₂` with
  its R-matrix.
* `slTwoRMatrix_comp_intertwiner`: the theorem.
-/

open scoped TensorProduct

namespace SharedLemmas.QuantumWeyl

open QuantumGroup QuantumGroup.Uq

open Crystal (IsSl2 IsStringReversal dividedPowerInt)

variable {I : Type*} {C : CartanDatum I} {K : Type*} [Field K] {s : Kˣ}
variable {M : Type*} [AddCommGroup M] [Module K M]
  [Module (Uq K (s ^ 4) (RootDatum.rootLattice C)) M]
  [IsScalarTower K (Uq K (s ^ 4) (RootDatum.rootLattice C)) M]
variable {N : Type*} [AddCommGroup N] [Module K N]
  [Module (Uq K (s ^ 4) (RootDatum.rootLattice C)) N]
  [IsScalarTower K (Uq K (s ^ 4) (RootDatum.rootLattice C)) N]
variable {L : Type*} [AddCommGroup L] [Module K L]
  [Module (Uq K (s ^ 4) (RootDatum.rootLattice C)) L]
  [IsScalarTower K (Uq K (s ^ 4) (RootDatum.rootLattice C)) L]

/-- `E_i` acts on `x ⊗ y` by `E_i x ⊗ K_i y + x ⊗ E_i y`. -/
theorem tensorRep_lsmul_E_tmul (i : I) (x : M) (y : N) :
    (Hopf.tensorRep (A := Uq K (s ^ 4) (RootDatum.rootLattice C)) (Algebra.lsmul K K M)
        (Algebra.lsmul K K N)) (E K (s ^ 4) (RootDatum.rootLattice C) i) (x ⊗ₜ[K] y) =
      (E K (s ^ 4) (RootDatum.rootLattice C) i • x) ⊗ₜ[K]
          (Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) • y) +
        x ⊗ₜ[K] (E K (s ^ 4) (RootDatum.rootLattice C) i • y) := by
  rw [Hopf.tensorRep_eq_extTensorRep, comul_apply, comul_E, map_add, Hopf.extTensorRep_tmul,
    Hopf.extTensorRep_tmul, map_one, LinearMap.add_apply, TensorProduct.map_tmul,
    TensorProduct.map_tmul, Module.End.one_apply, Algebra.lsmul_coe, Algebra.lsmul_coe,
    Algebra.lsmul_coe]

/-- `F_i` acts on `x ⊗ y` by `F_i x ⊗ y + K_i⁻¹ x ⊗ F_i y`. -/
theorem tensorRep_lsmul_F_tmul (i : I) (x : M) (y : N) :
    (Hopf.tensorRep (A := Uq K (s ^ 4) (RootDatum.rootLattice C)) (Algebra.lsmul K K M)
        (Algebra.lsmul K K N)) (F K (s ^ 4) (RootDatum.rootLattice C) i) (x ⊗ₜ[K] y) =
      (F K (s ^ 4) (RootDatum.rootLattice C) i • x) ⊗ₜ[K] y +
        (Uq.K K (s ^ 4) (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i) • x) ⊗ₜ[K]
          (F K (s ^ 4) (RootDatum.rootLattice C) i • y) := by
  rw [Hopf.tensorRep_eq_extTensorRep, comul_apply, comul_F, map_add, Hopf.extTensorRep_tmul,
    Hopf.extTensorRep_tmul, map_one, LinearMap.add_apply, TensorProduct.map_tmul,
    TensorProduct.map_tmul, Module.End.one_apply, Algebra.lsmul_coe, Algebra.lsmul_coe,
    Algebra.lsmul_coe]

/-- `E_i` on `x ⊗ y` for `y` of weight `n`. -/
theorem tensorRep_lsmul_E_tmul_of_weight (i : I) (x : M) {y : N} {n : ℤ}
    (hy : toEnd (s ^ 4) (RootDatum.rootLattice C) N
        (Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)) y =
      ((((s ^ C.d i) ^ 4) ^ n : Kˣ) : K) • y) :
    (Hopf.tensorRep (A := Uq K (s ^ 4) (RootDatum.rootLattice C)) (Algebra.lsmul K K M)
        (Algebra.lsmul K K N)) (E K (s ^ 4) (RootDatum.rootLattice C) i) (x ⊗ₜ[K] y) =
      ((((s ^ C.d i) ^ 4) ^ n : Kˣ) : K) •
          (toEnd (s ^ 4) (RootDatum.rootLattice C) M (E K (s ^ 4) (RootDatum.rootLattice C) i) x
              ⊗ₜ[K] y) +
        x ⊗ₜ[K] toEnd (s ^ 4) (RootDatum.rootLattice C) N (E K (s ^ 4) (RootDatum.rootLattice C) i)
            y := by
  rw [toEnd_apply] at hy
  rw [tensorRep_lsmul_E_tmul, hy, TensorProduct.tmul_smul]
  rfl

/-- `K_i⁻¹` on a vector of weight `m`. -/
theorem K_neg_root_smul_of_weight (i : I) {x : M} {m : ℤ}
    (hx : toEnd (s ^ 4) (RootDatum.rootLattice C) M
        (Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)) x =
      ((((s ^ C.d i) ^ 4) ^ m : Kˣ) : K) • x) :
    Uq.K K (s ^ 4) (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i) • x =
      ((((s ^ C.d i) ^ 4) ^ (-m) : Kˣ) : K) • x := by
  have h : Uq.K K (s ^ 4) (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i) •
      Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) • x = x := by
    rw [← mul_smul, K_mul_K, neg_add_cancel, K_zero, one_smul]
  rw [toEnd_apply] at hx
  rw [hx, smul_comm] at h
  conv_rhs => rw [← h, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
    Units.val_one, one_smul]

/-- `F_i` on `x ⊗ y` for `x` of weight `m`. -/
theorem tensorRep_lsmul_F_tmul_of_weight (i : I) {x : M} {m : ℤ}
    (hx : toEnd (s ^ 4) (RootDatum.rootLattice C) M
        (Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)) x =
      ((((s ^ C.d i) ^ 4) ^ m : Kˣ) : K) • x) (y : N) :
    (Hopf.tensorRep (A := Uq K (s ^ 4) (RootDatum.rootLattice C)) (Algebra.lsmul K K M)
        (Algebra.lsmul K K N)) (F K (s ^ 4) (RootDatum.rootLattice C) i) (x ⊗ₜ[K] y) =
      toEnd (s ^ 4) (RootDatum.rootLattice C) M (F K (s ^ 4) (RootDatum.rootLattice C) i) x ⊗ₜ[K] y
          +
        ((((s ^ C.d i) ^ 4) ^ (-m) : Kˣ) : K) •
          (x ⊗ₜ[K] toEnd (s ^ 4) (RootDatum.rootLattice C) N (F K (s ^ 4) (RootDatum.rootLattice C)
              i) y) := by
  rw [tensorRep_lsmul_F_tmul, K_neg_root_smul_of_weight i hx, ← TensorProduct.smul_tmul']
  rfl

/-- The tensor product of two sums of weight spaces is one. -/
theorem iSup_weightSpace_repModule_tensor
    (hM : ⨆ wt, weightSpace (s ^ 4) (RootDatum.rootLattice C) M wt = ⊤)
    (hN : ⨆ wt, weightSpace (s ^ 4) (RootDatum.rootLattice C) N wt = ⊤) :
    ⨆ wt, weightSpace (s ^ 4) (RootDatum.rootLattice C) (RepModule (Hopf.tensorRep
        (A := Uq K (s ^ 4) (RootDatum.rootLattice C)) (Algebra.lsmul K K M) (Algebra.lsmul K K N)))
        wt = ⊤ := by
  rw [eq_top_iff]
  rintro z -
  induction z using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | add z z' hz hz' => exact Submodule.add_mem _ hz hz'
  | tmul x y =>
    refine Submodule.iSup_induction _
      (motive := fun x =>
          RepModule.of (Hopf.tensorRep (A := Uq K (s ^ 4) (RootDatum.rootLattice C)) (Algebra.lsmul
          K K M) (Algebra.lsmul K K N)) (x ⊗ₜ[K] y) ∈ ⨆ wt, weightSpace (s ^ 4) _ _ wt)
      (hM ▸ Submodule.mem_top : x ∈ _) (fun wt u hu => ?_)
      (by rw [TensorProduct.zero_tmul, map_zero]; exact Submodule.zero_mem _)
      (fun a b ha hb => by rw [TensorProduct.add_tmul, map_add]; exact Submodule.add_mem _ ha hb)
    refine Submodule.iSup_induction _
      (motive := fun y =>
          RepModule.of (Hopf.tensorRep (A := Uq K (s ^ 4) (RootDatum.rootLattice C)) (Algebra.lsmul
          K K M) (Algebra.lsmul K K N)) (u ⊗ₜ[K] y) ∈ ⨆ wt, weightSpace (s ^ 4) _ _ wt)
      (hN ▸ Submodule.mem_top : y ∈ _) (fun wt' u' hu' => ?_)
      (by rw [TensorProduct.tmul_zero, map_zero]; exact Submodule.zero_mem _)
      (fun a b ha hb => by rw [TensorProduct.tmul_add, map_add]; exact Submodule.add_mem _ ha hb)
    exact Submodule.mem_iSup_of_mem (wt + wt') (tmul_mem_weightSpace_tensorRep hu hu')

variable [FiniteDimensional K M] [FiniteDimensional K N] [FiniteDimensional K L]

omit [FiniteDimensional K L] in
/-- The operators of `E_i`, `F_i`, `K_i` on `M ⊗ N` and an operator of `R_i` are those of a tensor
product of two modules of quantum `sl₂` with its R-matrix. -/
theorem isTensorRMatrix_tensorRep (hs : ∀ n : ℕ, n ≠ 0 → (s ^ 4) ^ n ≠ 1)
    (hM : ⨆ wt, weightSpace (s ^ 4) (RootDatum.rootLattice C) M wt = ⊤)
    (hN : ⨆ wt, weightSpace (s ^ 4) (RootDatum.rootLattice C) N wt = ⊤) {i : I}
    {Rm : Module.End K (M ⊗[K] N)} (hR : IsSlTwoRMatrix (C := C) s M N i Rm) :
    ∃ c : ℕ → K, IsTensorRMatrix (s ^ C.d i) c
      (toEnd (s ^ 4) (RootDatum.rootLattice C) M (E K (s ^ 4) (RootDatum.rootLattice C) i))
      (toEnd (s ^ 4) (RootDatum.rootLattice C) M (F K (s ^ 4) (RootDatum.rootLattice C) i))
      (toEnd (s ^ 4) (RootDatum.rootLattice C) M
        (Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)))
      (toEnd (s ^ 4) (RootDatum.rootLattice C) N (E K (s ^ 4) (RootDatum.rootLattice C) i))
      (toEnd (s ^ 4) (RootDatum.rootLattice C) N (F K (s ^ 4) (RootDatum.rootLattice C) i))
      (toEnd (s ^ 4) (RootDatum.rootLattice C) N
        (Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)))
      (Hopf.tensorRep (A := Uq K (s ^ 4) (RootDatum.rootLattice C)) (Algebra.lsmul K K M)
        (Algebra.lsmul K K N) (E K (s ^ 4) (RootDatum.rootLattice C) i))
      (Hopf.tensorRep (A := Uq K (s ^ 4) (RootDatum.rootLattice C)) (Algebra.lsmul K K M)
        (Algebra.lsmul K K N) (F K (s ^ 4) (RootDatum.rootLattice C) i))
      (Hopf.tensorRep (A := Uq K (s ^ 4) (RootDatum.rootLattice C)) (Algebra.lsmul K K M)
        (Algebra.lsmul K K N)
        (Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i))) Rm :=
  ⟨_, by simp [qFactorial_zero], coeff_recursion (isSl2_pow_four hs hM i).not_root,
    fun x _ _ hy => tensorRep_lsmul_E_tmul_of_weight i x hy,
    fun _ y _ hx => tensorRep_lsmul_F_tmul_of_weight i hx y, fun x y => tensorRep_K_tmul _ x y,
    fun x y m n L hx hy hL => slTwoRMatrix_apply_tmul hs hM hN hR x y m n L hx hy hL⟩

/-- A homomorphism `φ : L → M ⊗ N` intertwines the operator of `w_i` on `L` with the map
`(w_i ⊗ w_i) R_i` on `M ⊗ N`. -/
theorem slTwoRMatrix_comp_intertwiner (hs : ∀ n : ℕ, n ≠ 0 → (s ^ 4) ^ n ≠ 1)
    (hM : ⨆ wt, weightSpace (s ^ 4) (RootDatum.rootLattice C) M wt = ⊤)
    (hN : ⨆ wt, weightSpace (s ^ 4) (RootDatum.rootLattice C) N wt = ⊤)
    (hL : ⨆ wt, weightSpace (s ^ 4) (RootDatum.rootLattice C) L wt = ⊤) {i : I}
    {WM : Module.End K M} {WN : Module.End K N} {WL : Module.End K L}
    {Rm : Module.End K (M ⊗[K] N)}
    (hWM : IsStringReversal (s ^ C.d i)
      (toEnd (s ^ 4) (RootDatum.rootLattice C) M (E K (s ^ 4) (RootDatum.rootLattice C) i))
      (toEnd (s ^ 4) (RootDatum.rootLattice C) M (F K (s ^ 4) (RootDatum.rootLattice C) i))
      (toEnd (s ^ 4) (RootDatum.rootLattice C) M
        (Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i))) WM)
    (hWN : IsStringReversal (s ^ C.d i)
      (toEnd (s ^ 4) (RootDatum.rootLattice C) N (E K (s ^ 4) (RootDatum.rootLattice C) i))
      (toEnd (s ^ 4) (RootDatum.rootLattice C) N (F K (s ^ 4) (RootDatum.rootLattice C) i))
      (toEnd (s ^ 4) (RootDatum.rootLattice C) N
        (Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i))) WN)
    (hWL : IsStringReversal (s ^ C.d i)
      (toEnd (s ^ 4) (RootDatum.rootLattice C) L (E K (s ^ 4) (RootDatum.rootLattice C) i))
      (toEnd (s ^ 4) (RootDatum.rootLattice C) L (F K (s ^ 4) (RootDatum.rootLattice C) i))
      (toEnd (s ^ 4) (RootDatum.rootLattice C) L
        (Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i))) WL)
    (hR : IsSlTwoRMatrix (C := C) s M N i Rm) {φ : L →ₗ[K] M ⊗[K] N}
    (hφ : Hopf.IsRepHom (A := Uq K (s ^ 4) (RootDatum.rootLattice C)) (Algebra.lsmul K K L)
        (Hopf.tensorRep (A := Uq K (s ^ 4) (RootDatum.rootLattice C)) (Algebra.lsmul K K M)
        (Algebra.lsmul K K N)) φ) :
    (TensorProduct.map WM WN ∘ₗ Rm) ∘ₗ φ = φ ∘ₗ WL := by
  set r := s ^ C.d i
  set e := E K (s ^ 4) (RootDatum.rootLattice C) i with he
  set f := F K (s ^ 4) (RootDatum.rootLattice C) i with hf
  set t := Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) with ht
  have hP := iSup_weightSpace_repModule_tensor (C := C) hM hN
  have : FiniteDimensional K (RepModule (Hopf.tensorRep (A := Uq K (s ^ 4) (RootDatum.rootLattice
      C)) (Algebra.lsmul K K M) (Algebra.lsmul K K N))) :=
    inferInstanceAs (FiniteDimensional K (M ⊗[K] N))
  obtain ⟨wP, hwP⟩ : ∃ w : Module.End K (M ⊗[K] N),
      IsStringReversal r ((Hopf.tensorRep (A := Uq K (s ^ 4) (RootDatum.rootLattice C))
      (Algebra.lsmul K K M) (Algebra.lsmul K K N)) e) ((Hopf.tensorRep (A := Uq K (s ^ 4)
      (RootDatum.rootLattice C)) (Algebra.lsmul K K M) (Algebra.lsmul K K N)) f) ((Hopf.tensorRep (A
      := Uq K (s ^ 4) (RootDatum.rootLattice C)) (Algebra.lsmul K K M) (Algebra.lsmul K K N)) t) w
      :=
    exists_isStringReversal (M := RepModule (Hopf.tensorRep (A := Uq K (s ^ 4)
        (RootDatum.rootLattice C)) (Algebra.lsmul K K M) (Algebra.lsmul K K N))) hs hP i
  have hP2 : IsSl2 (r ^ 4) ((Hopf.tensorRep (A := Uq K (s ^ 4) (RootDatum.rootLattice C))
      (Algebra.lsmul K K M) (Algebra.lsmul K K N)) e) ((Hopf.tensorRep (A := Uq K (s ^ 4)
      (RootDatum.rootLattice C)) (Algebra.lsmul K K M) (Algebra.lsmul K K N)) f) ((Hopf.tensorRep (A
      := Uq K (s ^ 4) (RootDatum.rootLattice C)) (Algebra.lsmul K K M) (Algebra.lsmul K K N)) t)
      := isSl2_pow_four (M := RepModule (Hopf.tensorRep (A := Uq K (s ^ 4) (RootDatum.rootLattice
      C)) (Algebra.lsmul K K M) (Algebra.lsmul K K N))) hs hP i
  have hM2 := isSl2_pow_four (C := C) hs hM i
  have hN2 := isSl2_pow_four (C := C) hs hN i
  obtain ⟨c, hR'⟩ : ∃ c : ℕ → K, IsTensorRMatrix r c
      (toEnd (s ^ 4) _ M e) (toEnd (s ^ 4) _ M f) (toEnd (s ^ 4) _ M t)
      (toEnd (s ^ 4) _ N e) (toEnd (s ^ 4) _ N f) (toEnd (s ^ 4) _ N t)
      ((Hopf.tensorRep (A := Uq K (s ^ 4) (RootDatum.rootLattice C)) (Algebra.lsmul K K M)
          (Algebra.lsmul K K N)) e) ((Hopf.tensorRep (A := Uq K (s ^ 4) (RootDatum.rootLattice C))
          (Algebra.lsmul K K M) (Algebra.lsmul K K N)) f) ((Hopf.tensorRep (A := Uq K (s ^ 4)
          (RootDatum.rootLattice C)) (Algebra.lsmul K K M) (Algebra.lsmul K K N)) t) Rm :=
    isTensorRMatrix_tensorRep hs hM hN hR
  have hkey : wP = TensorProduct.map WM WN ∘ₗ Rm :=
    hR'.eq_map_comp hM2 hN2 hWM hWN hP2 hwP
  rw [← hkey]
  refine (isSl2_pow_four hs hL i).ext_strings fun n a u ha hu hTu => ?_
  have hcomm : ∀ (a : ℕ) (z : L), φ (dividedPowerInt (r ^ 4) (toEnd (s ^ 4) _ L f) a z) =
      dividedPowerInt (r ^ 4) ((Hopf.tensorRep (A := Uq K (s ^ 4) (RootDatum.rootLattice C))
          (Algebra.lsmul K K M) (Algebra.lsmul K K N)) f) a (φ z) := by
    intro a z
    have h := LinearMap.congr_fun (hφ (f ^ a)) z
    rw [Crystal.dividedPowerInt_natCast, Crystal.dividedPowerInt_natCast, LinearMap.smul_apply,
      LinearMap.smul_apply, map_smul, toEnd_pow_apply, ← map_pow]
    exact congrArg _ h
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    hWL n a u ha hu hTu, map_smul, hcomm, hcomm,
    hwP n a (φ u) ha]
  · exact (LinearMap.congr_fun (hφ e) u).symm.trans ((congrArg φ hu).trans (map_zero φ))
  · exact (LinearMap.congr_fun (hφ t) u).symm.trans ((congrArg φ hTu).trans (map_smul φ _ _))

end SharedLemmas.QuantumWeyl
