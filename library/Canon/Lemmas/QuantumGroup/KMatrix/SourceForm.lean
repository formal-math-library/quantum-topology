/-
The exchange of the legs of the universal R-matrix.
-/
import Canon.Lemmas.QuantumGroup.KMatrix.Hexagon
import Canon.Lemmas.QuantumGroup.KMatrix.RMatrixExists

/-!
# `Θ κ⁻¹` and its exchange of legs

An element `X` of `𝒰⁽²⁾` and its exchange of legs `Y`, `Y_{M,N} = flip ∘ X_{N,M} ∘ flip`, carry
the same information.  If `X` is the R-matrix with its quasi-R-matrix in `U⁺ ⊗ U⁻`, then `Y` is
`Θ κ⁻¹` for the quasi-R-matrix `Θ` in `U⁻ ⊗ U⁺`, and the properties of `X` translate.

## Main results

* `QuantumGroup.OIntRep.exists_comm_conj`: the exchange of legs exists in `𝒰⁽²⁾`.
* `QuantumGroup.OIntRep.exists_isKasselRMatrix_comm_conj_apply`: the exchange of the R-matrix is
  `q ^ (-(x, y)) ∑ Θ_ν` on vectors of weights `x` and `y`.
* `QuantumGroup.OIntRep.IntertwinesOp.mul_comm_conj`,
  `QuantumGroup.OIntRep.HexagonIdentities.legs_left`,
  `QuantumGroup.OIntRep.HexagonIdentities.legs_right`: the properties of the exchange.
-/

universe u

open scoped TensorProduct

namespace QuantumGroup.OIntRep

section LegsExchange

variable {k A B D : Type*} [CommRing k] [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
  [Module k A] [Module k B] [Module k D]

/-- The first hexagon identity, with every operator exchanged. -/
theorem comm_conj_legs_left {f : Module.End k (D ⊗[k] (A ⊗[k] B))} {g : Module.End k (D ⊗[k] A)}
    {h : Module.End k (D ⊗[k] B)}
    (hf : (TensorProduct.comm k D (A ⊗[k] B)).toLinearMap ∘ₗ f =
      (TensorProduct.assoc k A B D).symm.toLinearMap ∘ₗ
        ((TensorProduct.comm k D B).toLinearMap ∘ₗ h).lTensor A ∘ₗ
          (TensorProduct.assoc k A D B).toLinearMap ∘ₗ
            ((TensorProduct.comm k D A).toLinearMap ∘ₗ g).rTensor B ∘ₗ
              (TensorProduct.assoc k D A B).symm.toLinearMap) :
    (TensorProduct.comm k D (A ⊗[k] B)).toLinearMap ∘ₗ
        f ∘ₗ (TensorProduct.comm k (A ⊗[k] B) D).toLinearMap =
      ((TensorProduct.assoc k A B D).symm.toLinearMap ∘ₗ ((TensorProduct.comm k D B).toLinearMap ∘ₗ
          h ∘ₗ (TensorProduct.comm k B D).toLinearMap).lTensor A ∘ₗ
        (TensorProduct.assoc k A B D).toLinearMap) ∘ₗ
      ((TensorProduct.rightComm k A D B).toLinearMap ∘ₗ ((TensorProduct.comm k D A).toLinearMap ∘ₗ
          g ∘ₗ (TensorProduct.comm k A D).toLinearMap).rTensor B ∘ₗ
        (TensorProduct.rightComm k A B D).toLinearMap) := by
  refine TensorProduct.ext_threefold fun a b d => ?_
  have h' := LinearMap.congr_fun hf (d ⊗ₜ[k] (a ⊗ₜ[k] b))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul,
    LinearMap.rTensor_tmul] at h'
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
    TensorProduct.rightComm_tmul, LinearMap.rTensor_tmul, h']
  generalize g (d ⊗ₜ[k] a) = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, TensorProduct.add_tmul, hu, hv]
  | tmul u v => simp

/-- The second hexagon identity, with every operator exchanged. -/
theorem comm_conj_legs_right {f : Module.End k ((B ⊗[k] D) ⊗[k] A)} {g : Module.End k (D ⊗[k] A)}
    {h : Module.End k (B ⊗[k] A)}
    (hf : (TensorProduct.comm k (B ⊗[k] D) A).toLinearMap ∘ₗ f =
      (TensorProduct.assoc k A B D).toLinearMap ∘ₗ
        ((TensorProduct.comm k B A).toLinearMap ∘ₗ h).rTensor D ∘ₗ
          (TensorProduct.assoc k B A D).symm.toLinearMap ∘ₗ
            ((TensorProduct.comm k D A).toLinearMap ∘ₗ g).lTensor B ∘ₗ
              (TensorProduct.assoc k B D A).toLinearMap) :
    (TensorProduct.assoc k A B D).symm.toLinearMap ∘ₗ
        ((TensorProduct.comm k (B ⊗[k] D) A).toLinearMap ∘ₗ f ∘ₗ
          (TensorProduct.comm k A (B ⊗[k] D)).toLinearMap) ∘ₗ
        (TensorProduct.assoc k A B D).toLinearMap =
      ((TensorProduct.comm k B A).toLinearMap ∘ₗ h ∘ₗ
            (TensorProduct.comm k A B).toLinearMap).rTensor D ∘ₗ
        ((TensorProduct.rightComm k A D B).toLinearMap ∘ₗ ((TensorProduct.comm k D A).toLinearMap ∘ₗ
            g ∘ₗ (TensorProduct.comm k A D).toLinearMap).rTensor B ∘ₗ
          (TensorProduct.rightComm k A B D).toLinearMap) := by
  refine TensorProduct.ext_threefold fun a b d => ?_
  have h' := LinearMap.congr_fun hf ((b ⊗ₜ[k] d) ⊗ₜ[k] a)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
    LinearMap.lTensor_tmul] at h'
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
    TensorProduct.comm_tmul, TensorProduct.rightComm_tmul, LinearMap.rTensor_tmul, h',
    LinearEquiv.symm_apply_apply]
  generalize g (d ⊗ₜ[k] a) = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul, hu, hv]
  | tmul u v => simp

end LegsExchange

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  {s : kˣ} [Fact C.IsFiniteType] [Fact (∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)]
  {X Y : completionTwo C (s ^ C.index)}

/-- The exchange of the legs of an element of `𝒰⁽²⁾` lies in `𝒰⁽²⁾`. -/
theorem exists_comm_conj (X : completionTwo C (s ^ C.index)) :
    ∃ Y : completionTwo C (s ^ C.index), ∀ M N : OIntRep C (s ^ C.index),
      Y.1 M N = (TensorProduct.comm k N.V M.V).toLinearMap ∘ₗ X.1 N M ∘ₗ
        (TensorProduct.comm k M.V N.V).toLinearMap := by
  refine ⟨⟨fun M N => (TensorProduct.comm k N.V M.V).toLinearMap ∘ₗ X.1 N M ∘ₗ
      (TensorProduct.comm k M.V N.V).toLinearMap, fun M N M' N' f g hf hg => ?_⟩,
    fun _ _ => rfl⟩
  refine TensorProduct.ext' fun v w => ?_
  have h := LinearMap.congr_fun (X.2 N M N' M' g f hg hf) (w ⊗ₜ[k] v)
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul] at h
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
    TensorProduct.comm_tmul, ← h]
  generalize X.1 N M (w ⊗ₜ[k] v) = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b => rfl

/-- The exchange of the acting element and of the vector. -/
theorem comm_tensorAct (M N : OIntRep C (s ^ C.index))
    (a : Uq k (s ^ C.index) (RootDatum.rootLattice C) ⊗[k]
      Uq k (s ^ C.index) (RootDatum.rootLattice C)) (t : M.V ⊗[k] N.V) :
    TensorProduct.comm k M.V N.V (tensorAct M N (Algebra.TensorProduct.comm k _ _ a) t) =
      tensorAct N M a (TensorProduct.comm k M.V N.V t) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul a b =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t t' ht ht' => simp only [map_add, ht, ht']
    | tmul v w => rfl

/-- **The R-matrix with its legs exchanged is `Θ κ⁻¹`**: on vectors of weights `x` and `y` it is
`q ^ (-(x, y)) ∑ Θ_ν`, finitely many terms being not zero. -/
theorem exists_isKasselRMatrix_comm_conj_apply [CharZero k] :
    ∃ X : completionTwo C (s ^ C.index), IsKasselRMatrix X ∧
      ∀ (M N : OIntRep C (s ^ C.index)) (x y : I → ℤ), ∀ v ∈ M.weightPiece x,
        ∀ w ∈ N.weightPiece y,
        {ν | tensorAct M N (Uq.quasiFamily (s ^ C.index) C ν) (v ⊗ₜ[k] w) ≠ 0}.Finite ∧
          TensorProduct.comm k N.V M.V (X.1 N M (w ⊗ₜ[k] v)) =
            ((s ^ (-C.scaledWeightForm x y) : kˣ) : k) •
              ∑ᶠ ν, tensorAct M N (Uq.quasiFamily (s ^ C.index) C ν) (v ⊗ₜ[k] w) := by
  obtain ⟨X, hX, hfin, hval⟩ := exists_isBasicRMatrix_quasiFamily (C := C) (s := s)
  refine ⟨X, hX.isKasselRMatrix, fun M N x y v hv w hw => ⟨?_, ?_⟩⟩
  · refine (hfin N M (w ⊗ₜ[k] v)).subset fun ν hν h0 => hν ?_
    rw [← TensorProduct.comm_tmul k N.V M.V w v, ← comm_tensorAct, h0, map_zero]
  rw [hval N M y x w hw v hv, map_smul, CartanDatum.scaledWeightForm_comm]
  refine congrArg _ ?_
  refine ((TensorProduct.comm k N.V M.V).toAddEquiv.map_finsum _).trans (finsum_congr fun ν => ?_)
  exact comm_tensorAct N M _ _

/-- An element that on vectors of weights `x` and `y` is `q ^ (-(x, y)) ∑ Θ_ν`, for some
quasi-R-matrix `Θ`, is the exchange of the legs of the R-matrix. -/
theorem IsKasselRMatrix.eq_comm_conj [CharZero k] (hX : IsKasselRMatrix X)
    {Θ : (I →₀ ℤ) → Uq k (s ^ C.index) (RootDatum.rootLattice C) ⊗[k]
      Uq k (s ^ C.index) (RootDatum.rootLattice C)}
    (hΘ : Uq.IsQuasiRMatrix k (s ^ C.index) C Θ)
    (hY : ∀ (M N : OIntRep C (s ^ C.index)) (x y : I → ℤ), ∀ v ∈ M.weightPiece x,
      ∀ w ∈ N.weightPiece y, Y.1 M N (v ⊗ₜ[k] w) = ((s ^ (-C.scaledWeightForm x y) : kˣ) : k) •
        ∑ᶠ ν, tensorAct M N (Θ ν) (v ⊗ₜ[k] w))
    (M N : OIntRep C (s ^ C.index)) :
    Y.1 M N = (TensorProduct.comm k N.V M.V).toLinearMap ∘ₗ X.1 N M ∘ₗ
      (TensorProduct.comm k M.V N.V).toLinearMap := by
  obtain ⟨X', hX', hval⟩ := exists_isKasselRMatrix_comm_conj_apply (C := C) (s := s)
  have hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1 := Fact.out
  rw [hX.eq hX', Uq.IsQuasiRMatrix.eq Fact.out hq hΘ
    (Uq.isQuasiRMatrix_quasiFamily Fact.out hq)] at *
  exact ext_tmul fun x y v hv w hw => (hY M N x y v hv w hw).trans
    (hval M N x y v hv w hw).2.symm

/-- The exchange of the legs of an invertible element is invertible. -/
theorem isUnit_comm_conj (hX : IsUnit X)
    (hY : ∀ M N : OIntRep C (s ^ C.index), Y.1 M N = (TensorProduct.comm k N.V M.V).toLinearMap ∘ₗ
      X.1 N M ∘ₗ (TensorProduct.comm k M.V N.V).toLinearMap) : IsUnit Y := by
  obtain ⟨u, rfl⟩ := hX
  obtain ⟨Z, hZ⟩ := exists_comm_conj (u⁻¹.1)
  have key : ∀ (a b : completionTwo C (s ^ C.index)) (M N : OIntRep C (s ^ C.index)),
      a * b = 1 → a.1 M N * b.1 M N = 1 := fun a b M N h =>
    congrArg (fun e : completionTwo C (s ^ C.index) => e.1 M N) h
  refine isUnit_iff_exists.2 ⟨Z, ?_, ?_⟩ <;>
    refine Subtype.ext (funext fun M => funext fun N => LinearMap.ext fun t => ?_)
  · change Y.1 M N (Z.1 M N t) = t
    simp only [hY, hZ, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_comm]
    rw [← Module.End.mul_apply, key _ _ N M u.mul_inv, Module.End.one_apply,
      TensorProduct.comm_comm]
  · change Z.1 M N (Y.1 M N t) = t
    simp only [hY, hZ, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_comm]
    rw [← Module.End.mul_apply, key _ _ N M u.inv_mul, Module.End.one_apply,
      TensorProduct.comm_comm]

/-- `Δ(u)` commutes past the exchange of the legs into `Δᵒᵖ(u)`. -/
theorem IntertwinesOp.mul_comm_conj (hX : IntertwinesOp X)
    (hY : ∀ M N : OIntRep C (s ^ C.index), Y.1 M N = (TensorProduct.comm k N.V M.V).toLinearMap ∘ₗ
      X.1 N M ∘ₗ (TensorProduct.comm k M.V N.V).toLinearMap)
    (M N : OIntRep C (s ^ C.index)) (u : Uq k (s ^ C.index) (RootDatum.rootLattice C)) :
    tensorRho M.ρ N.ρ u * Y.1 M N = Y.1 M N *
      ((TensorProduct.comm k N.V M.V).toLinearMap ∘ₗ tensorRho N.ρ M.ρ u ∘ₗ
        (TensorProduct.comm k M.V N.V).toLinearMap) := by
  refine LinearMap.ext fun t => ?_
  rw [hY]
  simp only [Module.End.mul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [TensorProduct.comm_comm,
    show X.1 N M (tensorRho N.ρ M.ρ u (TensorProduct.comm k M.V N.V t)) =
        Hopf.tensorRep N.ρ M.ρ u (X.1 N M (TensorProduct.comm k M.V N.V t)) from
      LinearMap.congr_fun (hX N M u) _]
  exact (LinearMap.congr_fun (comm_comp_tensorRep N M u) _).symm

/-- `(Δ ⊗ id) Y = Y₂₃ Y₁₃` for the exchange `Y` of the legs of `X`. -/
theorem HexagonIdentities.legs_left (hX : HexagonIdentities X)
    (hY : ∀ M N : OIntRep C (s ^ C.index), Y.1 M N = (TensorProduct.comm k N.V M.V).toLinearMap ∘ₗ
      X.1 N M ∘ₗ (TensorProduct.comm k M.V N.V).toLinearMap)
    (M N P : OIntRep C (s ^ C.index)) :
    Y.1 (M.tensor N) P =
      ((TensorProduct.assoc k M.V N.V P.V).symm.toLinearMap ∘ₗ (Y.1 N P).lTensor M.V ∘ₗ
          (TensorProduct.assoc k M.V N.V P.V).toLinearMap) ∘ₗ
        ((TensorProduct.rightComm k M.V P.V N.V).toLinearMap ∘ₗ (Y.1 M P).rTensor N.V ∘ₗ
          (TensorProduct.rightComm k M.V N.V P.V).toLinearMap) := by
  rw [hY (M.tensor N) P, hY N P, hY M P]
  exact comm_conj_legs_left (hX.2 P M N)

/-- `(id ⊗ Δ) Y = Y₁₂ Y₁₃` for the exchange `Y` of the legs of `X`. -/
theorem HexagonIdentities.legs_right (hX : HexagonIdentities X)
    (hY : ∀ M N : OIntRep C (s ^ C.index), Y.1 M N = (TensorProduct.comm k N.V M.V).toLinearMap ∘ₗ
      X.1 N M ∘ₗ (TensorProduct.comm k M.V N.V).toLinearMap)
    (M N P : OIntRep C (s ^ C.index)) :
    (TensorProduct.assoc k M.V N.V P.V).symm.toLinearMap ∘ₗ Y.1 M (N.tensor P) ∘ₗ
        (TensorProduct.assoc k M.V N.V P.V).toLinearMap =
      (Y.1 M N).rTensor P.V ∘ₗ
        ((TensorProduct.rightComm k M.V P.V N.V).toLinearMap ∘ₗ (Y.1 M P).rTensor N.V ∘ₗ
          (TensorProduct.rightComm k M.V N.V P.V).toLinearMap) := by
  rw [hY M (N.tensor P), hY M N, hY M P]
  exact comm_conj_legs_right (hX.1 N P M)

end QuantumGroup.OIntRep
