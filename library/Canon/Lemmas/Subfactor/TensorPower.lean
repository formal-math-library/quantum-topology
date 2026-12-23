import Canon.Subfactor.Bimodule

/-!
# Lemmas on tensor powers over a subalgebra

Working rules for `Subfactor.TensorPowerSucc N k`, the bimodule `M ⊗_N ⋯ ⊗_N M` with `k + 1`
factors, and for `Subfactor.TensorPower N k`, the same bimodule with `k` factors: the classes of
pure tensors, the relation between neighbouring factors, the action of the enveloping algebra on
pure tensors, an induction principle and the universal property.
-/

namespace Subfactor

open scoped TensorProduct
open MulOpposite

universe u v

variable {M : Type u} [Ring M] [Algebra ℂ M]

namespace FreePower

/-- Pure tensors multiply factor by factor. -/
theorem tprod_mul_tprod (k : ℕ) (f g : Fin (k + 1) → M) :
    FreePower.tprod k f * FreePower.tprod k g = FreePower.tprod k (f * g) :=
  PiTensorProduct.tprod_mul_tprod f g

/-- The element `1 ⊗ ⋯ ⊗ a ⊗ ⋯ ⊗ 1` is a pure tensor. -/
theorem single_apply (k : ℕ) (i : Fin (k + 1)) (a : M) :
    FreePower.single k i a = FreePower.tprod k (Pi.mulSingle i a) :=
  rfl

/-- The action of `a ⊗ₜ op b` is left multiplication by `a` in the factor of index `0` and right
multiplication by `b` in the last factor. -/
theorem tmul_smul (k : ℕ) (a b : M) (t : FreePower M k) :
    (a ⊗ₜ[ℂ] op b) • t = FreePower.single k 0 a * (t * FreePower.single k (Fin.last k) b) :=
  rfl

/-- Multiplying one factor of a pure tensor on the right. -/
theorem tprod_update_mul (k : ℕ) (m : Fin (k + 1) → M) (j : Fin (k + 1)) (n : M) :
    FreePower.tprod k (Function.update m j (m j * n)) =
      FreePower.tprod k m * FreePower.single k j n := by
  rw [single_apply, tprod_mul_tprod]
  congr 1
  funext i
  by_cases h : i = j
  · subst h
    simp
  · simp [Function.update_of_ne h, Pi.mulSingle_eq_of_ne h]

/-- Multiplying one factor of a pure tensor on the left. -/
theorem tprod_update_mul_left (k : ℕ) (m : Fin (k + 1) → M) (j : Fin (k + 1)) (n : M) :
    FreePower.tprod k (Function.update m j (n * m j)) =
      FreePower.single k j n * FreePower.tprod k m := by
  rw [single_apply, tprod_mul_tprod]
  congr 1
  funext i
  by_cases h : i = j
  · subst h
    simp
  · simp [Function.update_of_ne h, Pi.mulSingle_eq_of_ne h]

/-- Elements placed in different factors commute. -/
theorem single_mul_single_comm (k : ℕ) {i j : Fin (k + 1)} (h : i ≠ j) (a b : M) :
    FreePower.single k i a * FreePower.single k j b =
      FreePower.single k j b * FreePower.single k i a := by
  rw [single_apply, single_apply, tprod_mul_tprod, tprod_mul_tprod]
  congr 1
  exact Pi.mulSingle_commute (f := fun _ : Fin (k + 1) => M) h a b

/-- The enveloping algebra acts on a pure tensor by multiplying the factor of index `0` on the
left and then the factor of the last index on the right. -/
theorem tmul_smul_tprod (k : ℕ) (a b : M) (m : Fin (k + 1) → M) :
    (a ⊗ₜ[ℂ] op b) • FreePower.tprod k m =
      FreePower.tprod k (Function.update (Function.update m 0 (a * m 0)) (Fin.last k)
        (Function.update m 0 (a * m 0) (Fin.last k) * b)) := by
  rw [tprod_update_mul, tprod_update_mul_left, tmul_smul, mul_assoc]

/-- A property of the elements of `M ⊗ ⋯ ⊗ M` holds for all of them when it holds for pure
tensors and is kept by sums. -/
theorem induction_on {k : ℕ} {C : FreePower M k → Prop} (t : FreePower M k)
    (tprod : ∀ m, C (FreePower.tprod k m)) (add : ∀ x y, C x → C y → C (x + y)) : C t := by
  refine PiTensorProduct.induction_on t (fun r f => ?_) add
  have h : r • PiTensorProduct.tprod ℂ f =
      FreePower.tprod k (Function.update f 0 (r • f 0)) := by
    rw [FreePower.tprod, MultilinearMap.map_update_smul, Function.update_eq_self]
  rw [h]
  exact tprod _

/-- The enveloping algebra carries a generator of the relations over `N` to a generator. -/
theorem tmul_smul_tprod_sub (k : ℕ) (a b : M) (m : Fin (k + 1) → M) (i : Fin k) (n : M) :
    ∃ m' : Fin (k + 1) → M,
      (a ⊗ₜ[ℂ] op b) •
        (FreePower.tprod k (Function.update m i.castSucc (m i.castSucc * n)) -
          FreePower.tprod k (Function.update m i.succ (n * m i.succ))) =
        FreePower.tprod k (Function.update m' i.castSucc (m' i.castSucc * n)) -
          FreePower.tprod k (Function.update m' i.succ (n * m' i.succ)) := by
  refine ⟨Function.update (Function.update m 0 (a * m 0)) (Fin.last k)
    (Function.update m 0 (a * m 0) (Fin.last k) * b), ?_⟩
  have h1 : FreePower.single k i.castSucc n * FreePower.single k (Fin.last k) b =
      FreePower.single k (Fin.last k) b * FreePower.single k i.castSucc n :=
    single_mul_single_comm k (Fin.castSucc_lt_last i).ne n b
  have h2 : FreePower.single k 0 a * FreePower.single k i.succ n =
      FreePower.single k i.succ n * FreePower.single k 0 a :=
    single_mul_single_comm k (Fin.succ_ne_zero i).symm a n
  have key : ∀ m₀ : Fin (k + 1) → M,
      FreePower.tprod k (Function.update m₀ i.castSucc (m₀ i.castSucc * n)) -
          FreePower.tprod k (Function.update m₀ i.succ (n * m₀ i.succ)) =
        FreePower.tprod k m₀ * FreePower.single k i.castSucc n -
          FreePower.single k i.succ n * FreePower.tprod k m₀ := fun m₀ => by
    rw [tprod_update_mul, tprod_update_mul_left]
  rw [key, key, ← tmul_smul_tprod, tmul_smul, tmul_smul]
  simp only [mul_sub, sub_mul, mul_assoc]
  rw [h1, ← mul_assoc (FreePower.single k 0 a) (FreePower.single k i.succ n), h2, mul_assoc]

end FreePower

namespace TensorPowerSucc

variable (N : Subalgebra ℂ M)

/-- Every element of the tensor power is the class of a tensor. -/
theorem mk_surjective (k : ℕ) : Function.Surjective (TensorPowerSucc.mk N k) :=
  Submodule.mkQ_surjective _

/-- The relation that defines the tensor power over `N`: an element of `N` moves from the right
of one factor to the left of the next one. -/
theorem mk_tprod_update_mul (k : ℕ) (m : Fin (k + 1) → M) (i : Fin k) (n : N) :
    TensorPowerSucc.mk N k (FreePower.tprod k (Function.update m i.castSucc (m i.castSucc * n))) =
      TensorPowerSucc.mk N k (FreePower.tprod k (Function.update m i.succ (n * m i.succ))) := by
  rw [← sub_eq_zero, ← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨m, i, n, rfl⟩)

/-- The enveloping algebra acts on the class of a pure tensor through the first and the last
factor. -/
theorem tmul_smul_mk_tprod (k : ℕ) (a b : M) (m : Fin (k + 1) → M) :
    (a ⊗ₜ[ℂ] op b) • TensorPowerSucc.mk N k (FreePower.tprod k m) =
      TensorPowerSucc.mk N k (FreePower.tprod k (Function.update (Function.update m 0 (a * m 0))
        (Fin.last k) (Function.update m 0 (a * m 0) (Fin.last k) * b))) := by
  rw [← map_smul, FreePower.tmul_smul_tprod]

/-- A property of the elements of the tensor power holds for all of them when it holds for the
classes of pure tensors and is kept by sums. -/
theorem induction_on {k : ℕ} {C : TensorPowerSucc N k → Prop} (x : TensorPowerSucc N k)
    (tprod : ∀ m, C (TensorPowerSucc.mk N k (FreePower.tprod k m)))
    (add : ∀ x y, C x → C y → C (x + y)) : C x := by
  obtain ⟨t, rfl⟩ := mk_surjective N k x
  induction t using FreePower.induction_on with
  | tprod m => exact tprod m
  | add x y hx hy =>
    rw [map_add]
    exact add _ _ hx hy

/-- A `ℂ`-linear map out of `M ⊗ ⋯ ⊗ M` that takes the same value on the two sides of every
relation over `N` vanishes on the sub-bimodule that these relations generate. -/
theorem map_eq_zero_of_mem_balancing {X : Type v} [AddCommGroup X] [Module ℂ X] (k : ℕ)
    (g : FreePower M k →ₗ[ℂ] X)
    (hg : ∀ (m : Fin (k + 1) → M) (i : Fin k) (n : N),
      g (FreePower.tprod k (Function.update m i.castSucc (m i.castSucc * n))) =
        g (FreePower.tprod k (Function.update m i.succ (n * m i.succ))))
    {x : FreePower M k} (hx : x ∈ balancing N k) : g x = 0 := by
  let K : Submodule (M ⊗[ℂ] Mᵐᵒᵖ) (FreePower M k) :=
    { carrier := {x | ∀ e : M ⊗[ℂ] Mᵐᵒᵖ, g (e • x) = 0}
      add_mem' := fun {x y} hx hy e => by rw [smul_add, map_add, hx e, hy e, add_zero]
      zero_mem' := fun e => by rw [smul_zero, map_zero]
      smul_mem' := fun c x hx e => by rw [smul_smul]; exact hx (e * c) }
  have hK : balancing N k ≤ K := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨m, i, n, rfl⟩ e
    induction e using TensorProduct.induction_on with
    | zero =>
      have h0 := zero_smul (M ⊗[ℂ] Mᵐᵒᵖ)
        (FreePower.tprod k (Function.update m i.castSucc (m i.castSucc * (n : M))) -
          FreePower.tprod k (Function.update m i.succ ((n : M) * m i.succ)))
      rw [h0, map_zero]
    | tmul a b =>
      obtain ⟨m', hm'⟩ := FreePower.tmul_smul_tprod_sub k a (unop b) m i (n : M)
      rw [op_unop] at hm'
      rw [hm', map_sub, hg m' i n, sub_self]
    | add e₁ e₂ h₁ h₂ =>
      have h0 := add_smul e₁ e₂
        (FreePower.tprod k (Function.update m i.castSucc (m i.castSucc * (n : M))) -
          FreePower.tprod k (Function.update m i.succ ((n : M) * m i.succ)))
      rw [h0, map_add, h₁, h₂, add_zero]
  have h1 := hK hx 1
  rwa [one_smul] at h1

/-- The universal property of the tensor power over `N`: a `ℂ`-multilinear map on `k + 1`
elements of `M` that takes the same value on the two sides of every relation over `N` induces a
`ℂ`-linear map on `TensorPowerSucc N k`. -/
noncomputable def lift {X : Type v} [AddCommGroup X] [Module ℂ X] (k : ℕ)
    (f : MultilinearMap ℂ (fun _ : Fin (k + 1) => M) X)
    (hf : ∀ (m : Fin (k + 1) → M) (i : Fin k) (n : N),
      f (Function.update m i.castSucc (m i.castSucc * n)) =
        f (Function.update m i.succ (n * m i.succ))) :
    TensorPowerSucc N k →ₗ[ℂ] X :=
  (((balancing N k).restrictScalars ℂ).liftQ (PiTensorProduct.lift f) (fun _ hx =>
      map_eq_zero_of_mem_balancing N k (PiTensorProduct.lift f)
        (fun m i n => (PiTensorProduct.lift.tprod _).trans
          ((hf m i n).trans (PiTensorProduct.lift.tprod _).symm)) hx)).comp
    (Submodule.Quotient.restrictScalarsEquiv ℂ (balancing N k)).symm.toLinearMap

/-- The induced map takes the class of a pure tensor to the value of the multilinear map. -/
theorem lift_mk_tprod {X : Type v} [AddCommGroup X] [Module ℂ X] (k : ℕ)
    (f : MultilinearMap ℂ (fun _ : Fin (k + 1) => M) X)
    (hf : ∀ (m : Fin (k + 1) → M) (i : Fin k) (n : N),
      f (Function.update m i.castSucc (m i.castSucc * n)) =
        f (Function.update m i.succ (n * m i.succ)))
    (m : Fin (k + 1) → M) :
    lift N k f hf (TensorPowerSucc.mk N k (FreePower.tprod k m)) = f m :=
  PiTensorProduct.lift.tprod m

/-- The relation over `N` for arbitrary tensors: right multiplication by `n` in one factor has
the same class as left multiplication by `n` in the next factor. -/
theorem mk_mul_single (k : ℕ) (t : FreePower M k) (i : Fin k) (n : N) :
    TensorPowerSucc.mk N k (t * FreePower.single k i.castSucc (n : M)) =
      TensorPowerSucc.mk N k (FreePower.single k i.succ (n : M) * t) := by
  induction t using FreePower.induction_on with
  | tprod m =>
    rw [← FreePower.tprod_update_mul, ← FreePower.tprod_update_mul_left]
    exact mk_tprod_update_mul N k m i n
  | add x y hx hy => rw [add_mul, mul_add, map_add, map_add, hx, hy]

/-- The map `x ↦ x ⊗ 1 ⊗ ⋯ ⊗ 1` from `M` to the tensor power. -/
noncomputable def incl (k : ℕ) : M →ₗ[ℂ] TensorPowerSucc N k :=
  ((TensorPowerSucc.mk N k).restrictScalars ℂ).comp (FreePower.single k 0).toLinearMap

/-- The value of `incl` is the class of `x ⊗ 1 ⊗ ⋯ ⊗ 1`. -/
theorem incl_apply (k : ℕ) (x : M) :
    incl N k x = TensorPowerSucc.mk N k (FreePower.single k 0 x) :=
  rfl

/-- The class of `1 ⊗ ⋯ ⊗ 1` is the image of `1`. -/
theorem incl_one (k : ℕ) : incl N k 1 = TensorPowerSucc.mk N k 1 := by
  rw [incl_apply, map_one]

/-- Left multiplication on the image of `incl`. -/
theorem tmul_one_smul_incl (k : ℕ) (a x : M) :
    (a ⊗ₜ[ℂ] op (1 : M)) • incl N k x = incl N k (a * x) := by
  have h : (a ⊗ₜ[ℂ] op (1 : M)) • FreePower.single k 0 x = FreePower.single k 0 (a * x) := by
    rw [FreePower.tmul_smul, map_one (FreePower.single k (Fin.last k)), mul_one, ← map_mul]
  rw [incl_apply, incl_apply, ← map_smul, h]

/-! ### Restriction to subalgebras -/

/-- The action of `P ⊗ Qᵐᵒᵖ` on a tensor power is the action of `M ⊗ Mᵐᵒᵖ` through the
inclusions of `P` and `Q`. -/
theorem subalgebra_tmul_smul (P Q : Subalgebra ℂ M) (k : ℕ) (p : P) (q : Q)
    (x : TensorPowerSucc N k) :
    (p ⊗ₜ[ℂ] op q : ↥P ⊗[ℂ] (↥Q)ᵐᵒᵖ) • x = ((p : M) ⊗ₜ[ℂ] op (q : M)) • x :=
  rfl

/-- A `P`-`Q` sub-bimodule of a tensor power is stable under multiplication by elements of `P`
on the left and of `Q` on the right. -/
theorem tmul_smul_mem (P Q : Subalgebra ℂ M) {k : ℕ}
    (S : Submodule (↥P ⊗[ℂ] (↥Q)ᵐᵒᵖ) (TensorPowerSucc N k)) {a b : M} (ha : a ∈ P) (hb : b ∈ Q)
    {x : TensorPowerSucc N k} (hx : x ∈ S) : (a ⊗ₜ[ℂ] op b) • x ∈ S :=
  S.smul_mem ((⟨a, ha⟩ : P) ⊗ₜ[ℂ] op (⟨b, hb⟩ : Q)) hx

/-- A map of `M`-`M` bimodules between tensor powers is a map of `P`-`Q` bimodules, for all
subalgebras `P` and `Q`. -/
noncomputable def restrictEnv (P Q : Subalgebra ℂ M) {N' : Subalgebra ℂ M} {k l : ℕ}
    (f : TensorPowerSucc N k →ₗ[M ⊗[ℂ] Mᵐᵒᵖ] TensorPowerSucc N' l) :
    TensorPowerSucc N k →ₗ[↥P ⊗[ℂ] (↥Q)ᵐᵒᵖ] TensorPowerSucc N' l where
  toFun := f
  map_add' := f.map_add
  map_smul' e x := f.map_smul (Algebra.TensorProduct.map P.val (AlgHom.op Q.val) e) x

/-- `restrictEnv` does not change the underlying map. -/
theorem restrictEnv_apply (P Q : Subalgebra ℂ M) {N' : Subalgebra ℂ M} {k l : ℕ}
    (f : TensorPowerSucc N k →ₗ[M ⊗[ℂ] Mᵐᵒᵖ] TensorPowerSucc N' l) (x : TensorPowerSucc N k) :
    restrictEnv N P Q f x = f x :=
  rfl

/-- A `ℂ`-linear map between tensor powers that commutes with multiplication on both sides is a
map of `M`-`M` bimodules. -/
noncomputable def ofTmulSMul {N' : Subalgebra ℂ M} {k l : ℕ}
    (f : TensorPowerSucc N k →ₗ[ℂ] TensorPowerSucc N' l)
    (hf : ∀ (a b : M) (x : TensorPowerSucc N k), f ((a ⊗ₜ[ℂ] op b) • x) = (a ⊗ₜ[ℂ] op b) • f x) :
    TensorPowerSucc N k →ₗ[M ⊗[ℂ] Mᵐᵒᵖ] TensorPowerSucc N' l where
  toFun := f
  map_add' := f.map_add
  map_smul' e x := by
    induction e using TensorProduct.induction_on with
    | zero =>
      have h1 := zero_smul (M ⊗[ℂ] Mᵐᵒᵖ) x
      have h2 := zero_smul (M ⊗[ℂ] Mᵐᵒᵖ) (f x)
      simp only [RingHom.id_apply]
      rw [h1, h2, map_zero]
    | tmul a b =>
      have h := hf a (unop b) x
      rwa [op_unop] at h
    | add e₁ e₂ h₁ h₂ =>
      have h3 := add_smul e₁ e₂ x
      have h4 := add_smul e₁ e₂ (f x)
      simp only [RingHom.id_apply] at h₁ h₂ ⊢
      rw [h3, h4, map_add, h₁, h₂]

/-- `ofTmulSMul` does not change the underlying map. -/
theorem ofTmulSMul_apply {N' : Subalgebra ℂ M} {k l : ℕ}
    (f : TensorPowerSucc N k →ₗ[ℂ] TensorPowerSucc N' l)
    (hf : ∀ (a b : M) (x : TensorPowerSucc N k), f ((a ⊗ₜ[ℂ] op b) • x) = (a ⊗ₜ[ℂ] op b) • f x)
    (x : TensorPowerSucc N k) : ofTmulSMul N f hf x = f x :=
  rfl

/-! ### One factor -/

/-- The tensor power with one factor is `M`: the class of the tensor `m 0` goes to `m 0`. -/
noncomputable def zeroEquiv : TensorPowerSucc N 0 ≃ₗ[ℂ] M :=
  LinearEquiv.ofLinearMap
    (lift N 0 (MultilinearMap.ofSubsingleton ℂ M M (0 : Fin 1) LinearMap.id)
      (fun _ i _ => i.elim0))
    (incl N 0)
    (by
      ext x
      have h : FreePower.single 0 0 x = FreePower.tprod 0 (fun _ => x) := by
        rw [FreePower.single_apply]
        congr 1
        funext j
        have hj : j = 0 := Fin.ext (by omega)
        rw [hj, Pi.mulSingle_eq_same]
      simp only [LinearMap.comp_apply, LinearMap.id_apply, incl_apply]
      rw [h, lift_mk_tprod]
      rfl)
    (by
      ext x
      induction x using TensorPowerSucc.induction_on with
      | tprod m =>
        have h : FreePower.single 0 0 (m 0) = FreePower.tprod 0 m := by
          rw [FreePower.single_apply]
          congr 1
          funext j
          have hj : j = 0 := Fin.ext (by omega)
          rw [hj, Pi.mulSingle_eq_same]
        simp only [LinearMap.comp_apply, LinearMap.id_apply, lift_mk_tprod, incl_apply]
        exact congrArg (TensorPowerSucc.mk N 0) h
      | add x y hx hy =>
        rw [map_add, hx, hy, map_add])

/-- `zeroEquiv` on the class of a pure tensor. -/
theorem zeroEquiv_mk_tprod (m : Fin 1 → M) :
    zeroEquiv N (TensorPowerSucc.mk N 0 (FreePower.tprod 0 m)) = m 0 :=
  lift_mk_tprod N 0 _ (fun _ i _ => i.elim0) m

/-- The inverse of `zeroEquiv` is `incl`. -/
theorem zeroEquiv_symm_apply (x : M) : (zeroEquiv N).symm x = incl N 0 x :=
  rfl

/-- `zeroEquiv` on the class of `1`. -/
theorem zeroEquiv_mk_one : zeroEquiv N (TensorPowerSucc.mk N 0 1) = 1 := by
  rw [← incl_one, ← zeroEquiv_symm_apply, LinearEquiv.apply_symm_apply]

/-- Under `zeroEquiv` the enveloping algebra acts by multiplication on both sides. -/
theorem zeroEquiv_tmul_smul (a b : M) (x : TensorPowerSucc N 0) :
    zeroEquiv N ((a ⊗ₜ[ℂ] op b) • x) = a * zeroEquiv N x * b := by
  induction x using TensorPowerSucc.induction_on with
  | tprod m =>
    rw [tmul_smul_mk_tprod, zeroEquiv_mk_tprod, zeroEquiv_mk_tprod]
    simp
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, mul_add, add_mul]

end TensorPowerSucc

/-! ### The tensor power with a positive number of factors -/

namespace TensorPower

variable (N : Subalgebra ℂ M)

/-- Every positive integer is a successor. -/
theorem exists_eq_succPNat (k : ℕ+) : ∃ j : ℕ, k = j.succPNat :=
  ⟨k.natPred, (PNat.succPNat_natPred k).symm⟩

/-- An element of `N` moves from the right of one factor to the left of the next one. -/
theorem tprod_update_mul (k : ℕ+) (m : Fin k → M) (i j : Fin k) (h : (i : ℕ) + 1 = j) (n : N) :
    TensorPower.tprod N k (Function.update m i (m i * n)) =
      TensorPower.tprod N k (Function.update m j (n * m j)) := by
  obtain ⟨k, rfl⟩ := exists_eq_succPNat k
  have hi : (i : ℕ) < k := by
    have hj : (j : ℕ) < k + 1 := j.isLt
    omega
  obtain ⟨i, rfl⟩ : ∃ i' : Fin k, i = i'.castSucc := ⟨⟨i, hi⟩, rfl⟩
  obtain rfl : j = i.succ := Fin.ext h.symm
  exact TensorPowerSucc.mk_tprod_update_mul N k m i n

end TensorPower

end Subfactor
