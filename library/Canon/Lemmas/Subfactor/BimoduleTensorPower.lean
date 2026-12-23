import Canon.Lemmas.Subfactor.BimoduleTensor
import Canon.Lemmas.Subfactor.TensorPower
import Canon.Lemmas.Subfactor.TensorPowerSnoc

/-!
# The tensor product of bimodules and the tensor powers over a subalgebra

For a subalgebra `N` of a complex algebra `M`, the tensor product over `N` of `M` with itself,
taken as the tensor product of bimodules `Subfactor.bimodTensor`, is the tensor power
`Subfactor.TensorPowerSucc N 1`, the bimodule `M ⊗_N M`. The outer actions may be restricted along
any algebra maps into `M`. More generally the tensor product over `N` of the tensor power with
`k + 1` factors and of `M` is the tensor power with `k + 2` factors, so the tensor powers are
iterated tensor products of bimodules.

## Main definitions

* `Subfactor.bimodTensor.powerEquiv N f h`: the isomorphism
  `M ⊗_N M ≃ TensorPowerSucc N 1`, `[x ⊗ y] ↦ [x ⊗ y]`, where the first factor is a left module over
  an algebra `A` along `f : A → M` and the second a right module over `C` along `h : C → M`.
* `Subfactor.bimodTensor.powerSuccEquiv N Q e he`: the isomorphism
  `TensorPowerSucc N k ⊗_N M ≃ TensorPowerSucc N (k + 1)`,
  `[m 0 ⊗ ⋯ ⊗ m k] ⊗ y ↦ [m 0 ⊗ ⋯ ⊗ m k ⊗ y]`, where the tensor power is a bimodule over
  subalgebras `P` and `N` of `M`, and `M` one over `N` and `Q`.
-/

open CategoryTheory TensorProduct MulOpposite ModuleCat.Algebra

universe u

namespace Subfactor

namespace FreePower

theorem update_zero_pair {α : Type u} (x y z : α) : Function.update ![x, y] 0 z = ![z, y] := by
  ext i
  fin_cases i <;> simp

theorem update_one_pair {α : Type u} (x y z : α) : Function.update ![x, y] 1 z = ![x, z] := by
  ext i
  fin_cases i <;> simp

end FreePower

variable {M : Type u} [Ring M] [Algebra ℂ M]

namespace FreePower

theorem tprod_pair_add_left (x x' y : M) :
    FreePower.tprod 1 ![x + x', y] = FreePower.tprod 1 ![x, y] + FreePower.tprod 1 ![x', y] := by
  have h := (PiTensorProduct.tprod ℂ).map_update_add ![x, y] 0 x x'
  rwa [update_zero_pair, update_zero_pair, update_zero_pair] at h

theorem tprod_pair_smul_left (c : ℂ) (x y : M) :
    FreePower.tprod 1 ![c • x, y] = c • FreePower.tprod 1 ![x, y] := by
  have h := (PiTensorProduct.tprod ℂ).map_update_smul ![x, y] 0 c x
  rwa [update_zero_pair, update_zero_pair] at h

theorem tprod_pair_add_right (x y y' : M) :
    FreePower.tprod 1 ![x, y + y'] = FreePower.tprod 1 ![x, y] + FreePower.tprod 1 ![x, y'] := by
  have h := (PiTensorProduct.tprod ℂ).map_update_add ![x, y] 1 y y'
  rwa [update_one_pair, update_one_pair, update_one_pair] at h

theorem tprod_pair_smul_right (c : ℂ) (x y : M) :
    FreePower.tprod 1 ![x, c • y] = c • FreePower.tprod 1 ![x, y] := by
  have h := (PiTensorProduct.tprod ℂ).map_update_smul ![x, y] 1 c y
  rwa [update_one_pair, update_one_pair] at h

end FreePower

namespace bimodTensor

variable (N : Subalgebra ℂ M) {A C : Type u} [Ring A] [Ring C] [Algebra ℂ A] [Algebra ℂ C]
  (f : A →ₐ[ℂ] M) (h : C →ₐ[ℂ] M)

/-- The bilinear map `(x, y) ↦ [x ⊗ y]` from `M × M` to the tensor power `M ⊗_N M`. -/
noncomputable def toPowerAux :
    algBimod f N.val →ₗ[ℂ] algBimod N.val h →ₗ[ℂ] TensorPowerSucc N 1 :=
  LinearMap.mk₂ ℂ
    (fun x y => TensorPowerSucc.mk N 1 (FreePower.tprod 1
      ![(algBimod.equiv f N.val).symm x, (algBimod.equiv N.val h).symm y]))
    (fun x x' y => by rw [map_add, FreePower.tprod_pair_add_left, map_add])
    (fun c x y => by
      rw [algBimod.equiv_symm_base_smul, FreePower.tprod_pair_smul_left]
      exact LinearMap.map_smul_of_tower _ c _)
    (fun x y y' => by rw [map_add, FreePower.tprod_pair_add_right, map_add])
    (fun c x y => by
      rw [algBimod.equiv_symm_base_smul, FreePower.tprod_pair_smul_right]
      exact LinearMap.map_smul_of_tower _ c _)

@[simp] theorem toPowerAux_apply (x : algBimod f N.val) (y : algBimod N.val h) :
    toPowerAux N f h x y = TensorPowerSucc.mk N 1 (FreePower.tprod 1
      ![(algBimod.equiv f N.val).symm x, (algBimod.equiv N.val h).symm y]) := rfl

theorem toPowerAux_balanced (x : algBimod f N.val) (n : N) (y : algBimod N.val h) :
    toPowerAux N f h (((1 : A) ⊗ₜ[ℂ] op n) • x) y =
      toPowerAux N f h x ((n ⊗ₜ[ℂ] (1 : Cᵐᵒᵖ)) • y) := by
  have key := TensorPowerSucc.mk_tprod_update_mul N 1
    ![(algBimod.equiv f N.val).symm x, (algBimod.equiv N.val h).symm y] 0 n
  have h0 : ∀ a b : M, Function.update ![a, b] (Fin.castSucc (0 : Fin 1))
      (![a, b] (Fin.castSucc 0) * n) = ![a * n, b] := fun a b => by
    ext i
    fin_cases i <;> simp
  have h1 : ∀ a b : M, Function.update ![a, b] (Fin.succ (0 : Fin 1))
      (n * ![a, b] (Fin.succ 0)) = ![a, n * b] := fun a b => by
    ext i
    fin_cases i <;> simp
  rw [h0, h1] at key
  simpa [algBimod.equiv_symm_smul] using key

/-- The multilinear map `(x, y) ↦ [x ⊗ y]` from `M × M` to the tensor product of bimodules. -/
noncomputable def ofPowerAux : MultilinearMap ℂ (fun _ : Fin 2 => M)
    (bimodTensor (algBimod f N.val) (algBimod N.val h)) where
  toFun m := tmul (algBimod.equiv f N.val (m 0)) (algBimod.equiv N.val h (m 1))
  map_update_add' := by
    intro _ m i x y
    fin_cases i
    · simp [add_tmul]
    · simp [tmul_add]
  map_update_smul' := by
    intro _ m i c x
    fin_cases i
    · simp [algBimod.equiv_base_smul, base_smul_tmul]
    · simp [algBimod.equiv_base_smul, tmul_base_smul]

theorem ofPowerAux_balanced (m : Fin 2 → M) (i : Fin 1) (n : N) :
    ofPowerAux N f h (Function.update m i.castSucc (m i.castSucc * n)) =
      ofPowerAux N f h (Function.update m i.succ (n * m i.succ)) := by
  fin_cases i
  have key := tmul_balanced (A := A) (C := C) (algBimod.equiv f N.val (m 0)) n
    (algBimod.equiv N.val h (m 1))
  simpa [ofPowerAux, algBimod.smul_equiv] using key

theorem liftK_toPowerAux_tmul (x y : M) :
    liftK (toPowerAux N f h) (toPowerAux_balanced N f h)
        (tmul (algBimod.equiv f N.val x) (algBimod.equiv N.val h y)) =
      TensorPowerSucc.mk N 1 (FreePower.tprod 1 ![x, y]) := by
  rw [liftK_tmul, toPowerAux_apply, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]

/-- The tensor product over `N` of `M` with itself, as a tensor product of bimodules, is the
tensor power `M ⊗_N M`: the class of `x ⊗ y` goes to the class of `x ⊗ y`. -/
noncomputable def powerEquiv :
    bimodTensor (algBimod f N.val) (algBimod N.val h) ≃ₗ[ℂ] TensorPowerSucc N 1 :=
  LinearEquiv.ofLinearMap (liftK (toPowerAux N f h) (toPowerAux_balanced N f h))
    (TensorPowerSucc.lift N 1 (ofPowerAux N f h) (ofPowerAux_balanced N f h))
    (by
      ext t
      induction t using TensorPowerSucc.induction_on with
      | tprod m =>
        rw [LinearMap.comp_apply, TensorPowerSucc.lift_mk_tprod, LinearMap.id_apply]
        refine (liftK_toPowerAux_tmul N f h (m 0) (m 1)).trans ?_
        congr 2
        ext i
        fin_cases i <;> simp
      | add x y hx hy => rw [map_add, hx, hy, map_add])
    (ext_k fun x y => by
      obtain ⟨x, rfl⟩ := (algBimod.equiv f N.val).surjective x
      obtain ⟨y, rfl⟩ := (algBimod.equiv N.val h).surjective y
      rw [LinearMap.comp_apply, liftK_toPowerAux_tmul, TensorPowerSucc.lift_mk_tprod,
        LinearMap.id_apply]
      rfl)

theorem powerEquiv_tmul (x y : M) :
    powerEquiv N f h (tmul (algBimod.equiv f N.val x) (algBimod.equiv N.val h y)) =
      TensorPowerSucc.mk N 1 (FreePower.tprod 1 ![x, y]) :=
  liftK_toPowerAux_tmul N f h x y

/-- The isomorphism with the tensor power respects the outer actions. -/
theorem powerEquiv_smul (a : A) (c : C)
    (t : bimodTensor (algBimod f N.val) (algBimod N.val h)) :
    powerEquiv N f h ((a ⊗ₜ[ℂ] op c) • t) = (f a ⊗ₜ[ℂ] op (h c)) • powerEquiv N f h t := by
  induction t using induction with
  | h x y =>
    obtain ⟨x, rfl⟩ := (algBimod.equiv f N.val).surjective x
    obtain ⟨y, rfl⟩ := (algBimod.equiv N.val h).surjective y
    rw [smul_tmul, algBimod.smul_equiv, algBimod.smul_equiv, powerEquiv_tmul, powerEquiv_tmul,
      TensorPowerSucc.tmul_smul_mk_tprod]
    simp [FreePower.update_zero_pair, FreePower.update_one_pair]
  | hadd s t hs ht => rw [smul_add, map_add, hs, ht, map_add, smul_add]

end bimodTensor

/-! ### The tensor power with one more factor -/

namespace TensorPowerSucc

variable (N : Subalgebra ℂ M)

/-- The scalars act on a tensor power, seen as a bimodule over subalgebras, through the
enveloping algebra. -/
theorem algebraMap_smul' (P Q : Subalgebra ℂ M) (k : ℕ) (c : ℂ) (t : TensorPowerSucc N k) :
    (algebraMap ℂ (↥P ⊗[ℂ] (↥Q)ᵐᵒᵖ) c) • t = c • t := by
  rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]

end TensorPowerSucc

namespace bimodTensor

variable (N : Subalgebra ℂ M) {P : Subalgebra ℂ M} (Q : Subalgebra ℂ M) {k : ℕ}
  {X : ModuleCat.{u} (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ)} (e : TensorPowerSucc N k ≃+ X)

/-- An identification of a tensor power with a bimodule that respects the two actions respects
the scalars. -/
theorem powerObj_base_smul
    (he : ∀ (p : P) (n : N) (t : TensorPowerSucc N k),
      e ((p ⊗ₜ[ℂ] op n) • t) = (p ⊗ₜ[ℂ] op n) • e t) (c : ℂ) (t : TensorPowerSucc N k) :
    e (c • t) = c • e t := by
  rw [base_smul_def (c := c) (x := e t), Algebra.TensorProduct.algebraMap_apply,
    ← MulOpposite.op_one, ← he, MulOpposite.op_one, ← Algebra.TensorProduct.algebraMap_apply,
    TensorPowerSucc.algebraMap_smul']

theorem powerObj_symm_base_smul
    (he : ∀ (p : P) (n : N) (t : TensorPowerSucc N k),
      e ((p ⊗ₜ[ℂ] op n) • t) = (p ⊗ₜ[ℂ] op n) • e t) (c : ℂ) (x : X) :
    e.symm (c • x) = c • e.symm x := by
  apply e.injective
  rw [powerObj_base_smul N e he, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

/-- The bilinear map `([m 0 ⊗ ⋯ ⊗ m k], y) ↦ [m 0 ⊗ ⋯ ⊗ m k ⊗ y]`. -/
noncomputable def powerSuccAux
    (he : ∀ (p : P) (n : N) (t : TensorPowerSucc N k),
      e ((p ⊗ₜ[ℂ] op n) • t) = (p ⊗ₜ[ℂ] op n) • e t) :
    X →ₗ[ℂ] algBimod N.val Q.val →ₗ[ℂ] TensorPowerSucc N (k + 1) :=
  LinearMap.mk₂ ℂ
    (fun x y => TensorPowerSucc.snoc N k (e.symm x) ((algBimod.equiv N.val Q.val).symm y))
    (fun x x' y => by rw [map_add, map_add, LinearMap.add_apply])
    (fun c x y => by
      rw [powerObj_symm_base_smul N e he, map_smul, LinearMap.smul_apply])
    (fun x y y' => by rw [map_add, map_add])
    (fun c x y => by rw [algBimod.equiv_symm_base_smul, map_smul])

theorem powerSuccAux_apply
    (he : ∀ (p : P) (n : N) (t : TensorPowerSucc N k),
      e ((p ⊗ₜ[ℂ] op n) • t) = (p ⊗ₜ[ℂ] op n) • e t) (x : X) (y : algBimod N.val Q.val) :
    powerSuccAux N Q e he x y =
      TensorPowerSucc.snoc N k (e.symm x) ((algBimod.equiv N.val Q.val).symm y) := rfl

theorem powerSuccAux_balanced
    (he : ∀ (p : P) (n : N) (t : TensorPowerSucc N k),
      e ((p ⊗ₜ[ℂ] op n) • t) = (p ⊗ₜ[ℂ] op n) • e t) (x : X) (n : N)
    (y : algBimod N.val Q.val) :
    powerSuccAux N Q e he (((1 : P) ⊗ₜ[ℂ] op n) • x) y =
      powerSuccAux N Q e he x ((n ⊗ₜ[ℂ] (1 : (↥Q)ᵐᵒᵖ)) • y) := by
  obtain ⟨t, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := (algBimod.equiv N.val Q.val).surjective y
  rw [powerSuccAux_apply, powerSuccAux_apply, ← he, AddEquiv.symm_apply_apply,
    AddEquiv.symm_apply_apply, algBimod.equiv_symm_smul, AddEquiv.symm_apply_apply,
    MulOpposite.unop_one, map_one, mul_one]
  induction t using TensorPowerSucc.induction_on with
  | tprod m =>
    rw [TensorPowerSucc.subalgebra_tmul_smul, OneMemClass.coe_one,
      TensorPowerSucc.one_tmul_smul_mk_tprod, TensorPowerSucc.snoc_mk_tprod,
      TensorPowerSucc.snoc_mk_tprod, Fin.snoc_update]
    have key := TensorPowerSucc.mk_tprod_update_mul N (k + 1)
      (Fin.snoc m y : Fin (k + 2) → M) (Fin.last k) n
    rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, Fin.update_snoc_last] at key
    exact key
  | add s t hs ht =>
    rw [smul_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hs, ht]

/-- The forward map `[t ⊗ y] ↦ [t ⊗ y]` from the tensor product of bimodules to the next tensor
power. -/
noncomputable def toPowerSucc
    (he : ∀ (p : P) (n : N) (t : TensorPowerSucc N k),
      e ((p ⊗ₜ[ℂ] op n) • t) = (p ⊗ₜ[ℂ] op n) • e t) :
    bimodTensor X (algBimod N.val Q.val) →ₗ[ℂ] TensorPowerSucc N (k + 1) :=
  liftK (powerSuccAux N Q e he) (powerSuccAux_balanced N Q e he)

theorem toPowerSucc_tmul
    (he : ∀ (p : P) (n : N) (t : TensorPowerSucc N k),
      e ((p ⊗ₜ[ℂ] op n) • t) = (p ⊗ₜ[ℂ] op n) • e t) (m : Fin (k + 1) → M) (y : M) :
    toPowerSucc N Q e he (tmul (e (TensorPowerSucc.mk N k (FreePower.tprod k m)))
        (algBimod.equiv N.val Q.val y)) =
      TensorPowerSucc.mk N (k + 1) (FreePower.tprod (k + 1) (Fin.snoc m y)) := by
  rw [toPowerSucc, liftK_tmul, powerSuccAux_apply, AddEquiv.symm_apply_apply,
    AddEquiv.symm_apply_apply, TensorPowerSucc.snoc_mk_tprod]

/-- The bilinear map `(x, y) ↦ [x ⊗ y]` into the tensor product of bimodules, with the second
variable in `M`. -/
noncomputable def ofPowerSuccAux₁ :
    X →ₗ[ℂ] M →ₗ[ℂ] bimodTensor X (algBimod N.val Q.val) :=
  LinearMap.mk₂ ℂ (fun x y => tmul x (algBimod.equiv N.val Q.val y))
    (fun x x' y => add_tmul x x' _)
    (fun c x y => (base_smul_tmul c x _).symm)
    (fun x y y' => by rw [map_add, tmul_add])
    (fun c x y => by rw [algBimod.equiv_base_smul, tmul_base_smul])

/-- An identification of a tensor power with a bimodule that respects the two actions, as a
linear map. -/
noncomputable def powerObjₗ
    (he : ∀ (p : P) (n : N) (t : TensorPowerSucc N k),
      e ((p ⊗ₜ[ℂ] op n) • t) = (p ⊗ₜ[ℂ] op n) • e t) : TensorPowerSucc N k →ₗ[ℂ] X where
  toFun := e
  map_add' := map_add e
  map_smul' := powerObj_base_smul N e he

/-- The multilinear map `(m 0, …, m (k + 1)) ↦ [[m 0 ⊗ ⋯ ⊗ m k] ⊗ m (k + 1)]` into the tensor
product of bimodules. -/
noncomputable def ofPowerSuccAux
    (he : ∀ (p : P) (n : N) (t : TensorPowerSucc N k),
      e ((p ⊗ₜ[ℂ] op n) • t) = (p ⊗ₜ[ℂ] op n) • e t) :
    MultilinearMap ℂ (fun _ : Fin (k + 2) => M) (bimodTensor X (algBimod N.val Q.val)) :=
  (((ofPowerSuccAux₁ N Q).comp ((powerObjₗ N e he).comp
    ((TensorPowerSucc.mk N k).restrictScalars ℂ))).compMultilinearMap
      (PiTensorProduct.tprod ℂ : MultilinearMap ℂ (fun _ : Fin (k + 1) => M)
        (FreePower M k))).uncurryRight

theorem ofPowerSuccAux_apply
    (he : ∀ (p : P) (n : N) (t : TensorPowerSucc N k),
      e ((p ⊗ₜ[ℂ] op n) • t) = (p ⊗ₜ[ℂ] op n) • e t) (m : Fin (k + 2) → M) :
    ofPowerSuccAux N Q e he m =
      tmul (e (TensorPowerSucc.mk N k (FreePower.tprod k (Fin.init m))))
        (algBimod.equiv N.val Q.val (m (Fin.last (k + 1)))) := rfl

theorem ofPowerSuccAux_balanced
    (he : ∀ (p : P) (n : N) (t : TensorPowerSucc N k),
      e ((p ⊗ₜ[ℂ] op n) • t) = (p ⊗ₜ[ℂ] op n) • e t) (m : Fin (k + 2) → M)
    (i : Fin (k + 1)) (n : N) :
    ofPowerSuccAux N Q e he (Function.update m i.castSucc (m i.castSucc * n)) =
      ofPowerSuccAux N Q e he (Function.update m i.succ (n * m i.succ)) := by
  rw [ofPowerSuccAux_apply, ofPowerSuccAux_apply]
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.succ_last, Fin.init_update_castSucc, Fin.init_update_last,
      Function.update_self, Function.update_of_ne (Fin.castSucc_lt_last _).ne']
    have h1 : TensorPowerSucc.mk N k (FreePower.tprod k
        (Function.update (Fin.init m) (Fin.last k) (m (Fin.last k).castSucc * n))) =
        ((1 : P) ⊗ₜ[ℂ] op n) • TensorPowerSucc.mk N k (FreePower.tprod k (Fin.init m)) := by
      rw [TensorPowerSucc.subalgebra_tmul_smul, OneMemClass.coe_one,
        TensorPowerSucc.one_tmul_smul_mk_tprod]
      rfl
    rw [h1, he, tmul_balanced, algBimod.smul_equiv, MulOpposite.unop_one, map_one, mul_one]
    rfl
  | cast j =>
    rw [Fin.succ_castSucc, Fin.init_update_castSucc, Fin.init_update_castSucc,
      Function.update_of_ne (Fin.castSucc_lt_last _).ne',
      Function.update_of_ne (Fin.castSucc_lt_last _).ne']
    have key := TensorPowerSucc.mk_tprod_update_mul N k (Fin.init m) j n
    rw [show Fin.init m j.castSucc = m j.castSucc.castSucc from rfl,
      show Fin.init m j.succ = m j.succ.castSucc from rfl] at key
    rw [key]

/-- The backward map `[m 0 ⊗ ⋯ ⊗ m (k + 1)] ↦ [[m 0 ⊗ ⋯ ⊗ m k] ⊗ m (k + 1)]`. -/
noncomputable def ofPowerSucc
    (he : ∀ (p : P) (n : N) (t : TensorPowerSucc N k),
      e ((p ⊗ₜ[ℂ] op n) • t) = (p ⊗ₜ[ℂ] op n) • e t) :
    TensorPowerSucc N (k + 1) →ₗ[ℂ] bimodTensor X (algBimod N.val Q.val) :=
  TensorPowerSucc.lift N (k + 1) (ofPowerSuccAux N Q e he) (ofPowerSuccAux_balanced N Q e he)

/-- The tensor product over `N` of the tensor power `M ⊗_N ⋯ ⊗_N M` with `k + 1` factors, as a
`P`-`N` bimodule, and `M`, as an `N`-`Q` bimodule, is the tensor power with `k + 2` factors: the
class of `[m 0 ⊗ ⋯ ⊗ m k] ⊗ y` goes to the class of `m 0 ⊗ ⋯ ⊗ m k ⊗ y`. The tensor power enters
through any identification `e` with a bimodule that respects the two actions. -/
noncomputable def powerSuccEquiv
    (he : ∀ (p : P) (n : N) (t : TensorPowerSucc N k),
      e ((p ⊗ₜ[ℂ] op n) • t) = (p ⊗ₜ[ℂ] op n) • e t) :
    bimodTensor X (algBimod N.val Q.val) ≃ₗ[ℂ] TensorPowerSucc N (k + 1) :=
  LinearEquiv.ofLinearMap (toPowerSucc N Q e he) (ofPowerSucc N Q e he)
    (by
      ext t
      induction t using TensorPowerSucc.induction_on with
      | tprod m =>
        rw [LinearMap.comp_apply, ofPowerSucc, TensorPowerSucc.lift_mk_tprod,
          ofPowerSuccAux_apply, toPowerSucc_tmul, Fin.snoc_init_self, LinearMap.id_apply]
      | add x y hx hy => rw [map_add, hx, hy, map_add])
    (ext_k fun x y => by
      obtain ⟨t, rfl⟩ := e.surjective x
      obtain ⟨y, rfl⟩ := (algBimod.equiv N.val Q.val).surjective y
      rw [LinearMap.id_apply]
      induction t using TensorPowerSucc.induction_on with
      | tprod m =>
        rw [LinearMap.comp_apply, toPowerSucc_tmul, ofPowerSucc, TensorPowerSucc.lift_mk_tprod,
          ofPowerSuccAux_apply, Fin.init_snoc, Fin.snoc_last]
      | add s t hs ht => rw [map_add, add_tmul, map_add, hs, ht])

theorem powerSuccEquiv_tmul
    (he : ∀ (p : P) (n : N) (t : TensorPowerSucc N k),
      e ((p ⊗ₜ[ℂ] op n) • t) = (p ⊗ₜ[ℂ] op n) • e t) (m : Fin (k + 1) → M) (y : M) :
    powerSuccEquiv N Q e he (tmul (e (TensorPowerSucc.mk N k (FreePower.tprod k m)))
        (algBimod.equiv N.val Q.val y)) =
      TensorPowerSucc.mk N (k + 1) (FreePower.tprod (k + 1) (Fin.snoc m y)) :=
  toPowerSucc_tmul N Q e he m y

/-- The isomorphism with the next tensor power respects the outer actions. -/
theorem powerSuccEquiv_smul
    (he : ∀ (p : P) (n : N) (t : TensorPowerSucc N k),
      e ((p ⊗ₜ[ℂ] op n) • t) = (p ⊗ₜ[ℂ] op n) • e t) (p : P) (q : Q)
    (t : bimodTensor X (algBimod N.val Q.val)) :
    powerSuccEquiv N Q e he ((p ⊗ₜ[ℂ] op q) • t) = (p ⊗ₜ[ℂ] op q) • powerSuccEquiv N Q e he t := by
  induction t using induction with
  | h x y =>
    obtain ⟨t, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := (algBimod.equiv N.val Q.val).surjective y
    induction t using TensorPowerSucc.induction_on with
    | tprod m =>
      have h1 : ∀ t, (p ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ)) • e t = e ((p ⊗ₜ[ℂ] op (1 : N)) • t) :=
        fun t => (he p 1 t).symm
      rw [smul_tmul, algBimod.smul_equiv, h1, TensorPowerSucc.subalgebra_tmul_smul,
        OneMemClass.coe_one, TensorPowerSucc.tmul_one_smul_mk_tprod, powerSuccEquiv_tmul,
        powerSuccEquiv_tmul, TensorPowerSucc.subalgebra_tmul_smul,
        TensorPowerSucc.tmul_smul_mk_tprod]
      congr 2
      ext i
      induction i using Fin.lastCases with
      | last => simp
      | cast j =>
        rcases eq_or_ne j 0 with rfl | hj
        · simp
        · simp [hj]
    | add s t hs ht =>
      rw [map_add e s t, add_tmul, smul_add, map_add, map_add, smul_add, hs, ht]
  | hadd s t hs ht => rw [smul_add, map_add, hs, ht, map_add, smul_add]

end bimodTensor

end Subfactor
