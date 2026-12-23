/-
Lattices in tensor products of modules of a quantum group and the R-matrix.
-/
import Canon.Lemmas.QuantumGroup.RepFd.ROperator
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Flat.Basic

/-!
# The R-matrix and lattices

Let `L` be a field over a commutative ring `k`, and let `V_L`, `W_L` be graded modules of the
quantum group over `L`, with maps `V → V_L` and `W → W_L` from graded `k`-modules (for example
`V_L = L ⊗ V`).  The image of `V ⊗ W` in `V_L ⊗ W_L` is a lattice, and this file shows that the
braiding of `V_L` and `W_L` restricts to a `k`-linear map `V ⊗ W → W ⊗ V` as soon as the
homogeneous parts of the quasi-R-matrix preserve this lattice.

## Main definitions

* `QuantumGroup.stableSubalgebra L P`: the endomorphisms of an `L`-module that map a
  `k`-submodule `P` into itself.
* `QuantumGroup.latticeTensor L j j'`: the map `V ⊗ W → V_L ⊗ W_L`, `v ⊗ w ↦ j v ⊗ j' w`.
* `QuantumGroup.latticeLift L j j'`: its `L`-linear extension `L ⊗ (V ⊗ W) → V_L ⊗ W_L`.

## Main results

* `QuantumGroup.ringInverse_finsum_mem_of_mem_filtration`: the inverse of a unipotent sum of
  elements of a subring lies in the subring.
* `QuantumGroup.assoc_latticeTensor`, `QuantumGroup.latticeTensor_latticeTensor_mk_injective`,
  `QuantumGroup.latticeTensor_mk_latticeTensor_injective`: the maps `latticeTensor` of three
  modules commute with the associativity isomorphisms and are injective for flat modules.
* `QuantumGroup.Uq.diagOp_latticeTensor`: the diagonal factor of the R-matrix restricts to the
  diagonal operator of `V ⊗ W`.
* `QuantumGroup.Uq.rOp_mem_stableSubalgebra`: the R-matrix preserves the lattice if the parts of
  the quasi-R-matrix do.
* `QuantumGroup.Uq.exists_braidOp_latticeTensor`,
  `QuantumGroup.Uq.exists_braidOpInv_latticeTensor`: the braiding and its inverse restrict to
  linear maps between the lattices.
-/

open scoped TensorProduct

namespace QuantumGroup

section ring

variable {T : Type*} [Ring T]

/-- Let `J` be a decreasing sequence of additive subgroups of a ring with `J i * J j ⊆ J (i + j)`
and `J N = 0`, and let `θ 0 = 1` and `θ m` lie in `J m` for all `m`.  If all the `θ m` lie in a
subring `S`, then so does the inverse of their sum: it is a geometric series in a nilpotent
element of `S`. -/
theorem ringInverse_finsum_mem_of_mem_filtration {θ : ℕ → T} {J : ℕ → AddSubgroup T} {N : ℕ}
    (hJ : Antitone J) (hmul : ∀ i j, ∀ x ∈ J i, ∀ y ∈ J j, x * y ∈ J (i + j)) (hN : J N = ⊥)
    (h0 : θ 0 = 1) (hθ : ∀ m, θ m ∈ J m) (S : Subring T) (hS : ∀ m, θ m ∈ S) :
    Ring.inverse (∑ᶠ m, θ m) ∈ S := by
  have hvan : ∀ m, N + 1 ≤ m → θ m = 0 := fun m hm => by
    have h := hJ (by omega : N ≤ m) (hθ m)
    rwa [hN, AddSubgroup.mem_bot] at h
  rw [finsum_eq_sum_range hvan, Finset.sum_range_succ', h0]
  set X := ∑ m ∈ Finset.range N, θ (m + 1) with hXdef
  have hXS : X ∈ S := sum_mem fun m _ => hS (m + 1)
  have hX : X ∈ J 1 := sum_mem fun m _ => hJ (by omega : 1 ≤ m + 1) (hθ (m + 1))
  have hpow : ∀ j : ℕ, X ^ (j + 1) ∈ J (j + 1) := by
    intro j
    induction j with
    | zero => rwa [zero_add, pow_one]
    | succ j ih =>
      rw [pow_succ]
      exact hmul _ _ _ ih _ hX
  have hnil : (-X) ^ (N + 1) = 0 := by
    have h := hJ (by omega : N ≤ N + 1) (hpow N)
    rw [hN, AddSubgroup.mem_bot] at h
    rw [neg_pow, h, mul_zero]
  have h1 : (X + 1) * ∑ j ∈ Finset.range (N + 1), (-X) ^ j = 1 := by
    have h := mul_neg_geom_sum (-X) (N + 1)
    rwa [hnil, sub_zero, sub_neg_eq_add, add_comm (1 : T) X] at h
  have h2 : (∑ j ∈ Finset.range (N + 1), (-X) ^ j) * (X + 1) = 1 := by
    have h := geom_sum_mul_neg (-X) (N + 1)
    rwa [hnil, sub_zero, sub_neg_eq_add, add_comm (1 : T) X] at h
  have h3 : Ring.inverse (X + 1) = ∑ j ∈ Finset.range (N + 1), (-X) ^ j :=
    Ring.inverse_unit ⟨X + 1, _, h1, h2⟩
  rw [h3]
  exact sum_mem fun j _ => pow_mem (neg_mem hXS) j

end ring

section stable

variable {k : Type*} [CommRing k] (L : Type*) [CommRing L] [Algebra k L] {M : Type*}
  [AddCommMonoid M] [Module L M] [Module k M] [IsScalarTower k L M]

/-- The subalgebra of the `L`-linear endomorphisms of a module `M` that map a `k`-submodule `P`
of `M` into itself. -/
def stableSubalgebra (P : Submodule k M) : Subalgebra k (Module.End L M) where
  carrier := {A | ∀ t ∈ P, A t ∈ P}
  mul_mem' := fun {_ _} hA hB t ht => hA _ (hB t ht)
  one_mem' := fun _ ht => ht
  add_mem' := fun {_ _} hA hB t ht => P.add_mem (hA t ht) (hB t ht)
  zero_mem' := fun _ _ => P.zero_mem
  algebraMap_mem' := fun c t ht => by
    rw [Module.algebraMap_end_apply]
    exact P.smul_mem c ht

variable {L}

/-- An endomorphism lies in the subalgebra of a `k`-submodule `P` if and only if it maps `P`
into itself. -/
theorem mem_stableSubalgebra {P : Submodule k M} {A : Module.End L M} :
    A ∈ stableSubalgebra L P ↔ ∀ t ∈ P, A t ∈ P :=
  Iff.rfl

end stable

section tensor

variable {k : Type*} [CommRing k] (L : Type*) [CommRing L] [Algebra k L] {V W VL WL : Type*}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup VL] [Module k VL]
  [Module L VL] [IsScalarTower k L VL] [AddCommGroup WL] [Module k WL] [Module L WL]
  [IsScalarTower k L WL]

/-- The map `V ⊗ W → V_L ⊗ W_L`, `v ⊗ w ↦ j v ⊗ j' w`, from the tensor product over `k` of two
`k`-modules to the tensor product over `L` of two `L`-modules, for `k`-linear maps `j : V → V_L`
and `j' : W → W_L`.  Its image is the `k`-span of the tensors of elements of the images of `j`
and `j'`. -/
noncomputable def latticeTensor (jV : V →ₗ[k] VL) (jW : W →ₗ[k] WL) :
    V ⊗[k] W →ₗ[k] VL ⊗[L] WL :=
  TensorProduct.mapOfCompatibleSMul L k k VL WL ∘ₗ TensorProduct.map jV jW

variable (jV : V →ₗ[k] VL) (jW : W →ₗ[k] WL)

/-- The map `latticeTensor` sends `v ⊗ w` to `j v ⊗ j' w`. -/
@[simp]
theorem latticeTensor_tmul (v : V) (w : W) :
    latticeTensor L jV jW (v ⊗ₜ[k] w) = jV v ⊗ₜ[L] jW w :=
  rfl

/-- The maps `latticeTensor` commute with the exchange of the factors. -/
theorem comm_latticeTensor (t : V ⊗[k] W) :
    TensorProduct.comm L VL WL (latticeTensor L jV jW t) =
      latticeTensor L jW jV (TensorProduct.comm k V W t) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | tmul v w => rfl
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, map_add]

/-- The maps `latticeTensor` commute with tensor products of linear maps. -/
theorem map_latticeTensor {V' W' VL' WL' : Type*} [AddCommGroup V'] [Module k V']
    [AddCommGroup W'] [Module k W'] [AddCommGroup VL'] [Module k VL'] [Module L VL']
    [IsScalarTower k L VL'] [AddCommGroup WL'] [Module k WL'] [Module L WL']
    [IsScalarTower k L WL'] {jV' : V' →ₗ[k] VL'} {jW' : W' →ₗ[k] WL'} {f : V →ₗ[k] V'}
    {g : W →ₗ[k] W'} {fL : VL →ₗ[L] VL'} {gL : WL →ₗ[L] WL'}
    (hf : ∀ v, fL (jV v) = jV' (f v)) (hg : ∀ w, gL (jW w) = jW' (g w)) (t : V ⊗[k] W) :
    TensorProduct.map fL gL (latticeTensor L jV jW t) =
      latticeTensor L jV' jW' (TensorProduct.map f g t) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | tmul v w =>
    rw [latticeTensor_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul, latticeTensor_tmul,
      hf, hg]
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, map_add]

variable (k) (V W) in
/-- The canonical map `V ⊗ W → (L ⊗ V) ⊗ (L ⊗ W)`, `v ⊗ w ↦ (1 ⊗ v) ⊗ (1 ⊗ w)`, is injective
if `V ⊗ W` is flat and `k` acts faithfully on `L`. -/
theorem latticeTensor_mk_injective [FaithfulSMul k L] [Module.Flat k (V ⊗[k] W)] :
    Function.Injective
      (latticeTensor L (TensorProduct.mk k L V 1) (TensorProduct.mk k L W 1)) := by
  have h : latticeTensor L (TensorProduct.mk k L V 1) (TensorProduct.mk k L W 1) =
      (TensorProduct.AlgebraTensorModule.distribBaseChange k L V W).toLinearMap.restrictScalars
        k ∘ₗ TensorProduct.mk k L (V ⊗[k] W) 1 :=
    TensorProduct.ext' fun v w => rfl
  rw [h]
  exact (TensorProduct.AlgebraTensorModule.distribBaseChange k L V W).injective.comp
    (Module.Flat.tensorProduct_mk_injective k (V ⊗[k] W) L)

/-- The `L`-linear map `L ⊗ (V ⊗ W) → V_L ⊗ W_L`, `a ⊗ (v ⊗ w) ↦ a • (j v ⊗ j' w)`, that
extends `latticeTensor`. -/
noncomputable def latticeLift : L ⊗[k] (V ⊗[k] W) →ₗ[L] VL ⊗[L] WL :=
  (latticeTensor L jV jW).liftBaseChange L

/-- The map `latticeLift` sends `a ⊗ t` to `a` times the image of `t` under `latticeTensor`. -/
@[simp]
theorem latticeLift_tmul (a : L) (t : V ⊗[k] W) :
    latticeLift L jV jW (a ⊗ₜ[k] t) = a • latticeTensor L jV jW t :=
  rfl

/-- The map `latticeLift` sends `1 ⊗ t` to the image of `t` under `latticeTensor`. -/
theorem latticeLift_one_tmul (t : V ⊗[k] W) :
    latticeLift L jV jW ((1 : L) ⊗ₜ[k] t) = latticeTensor L jV jW t := by
  rw [latticeLift_tmul, one_smul]

/-- For the canonical maps `V → L ⊗ V` and `W → L ⊗ W`, the map `latticeLift` is the
isomorphism `L ⊗ (V ⊗ W) ≃ (L ⊗ V) ⊗ (L ⊗ W)`. -/
theorem latticeLift_mk (s : L ⊗[k] (V ⊗[k] W)) :
    latticeLift L (TensorProduct.mk k L V 1) (TensorProduct.mk k L W 1) s =
      TensorProduct.AlgebraTensorModule.distribBaseChange k L V W s := by
  induction s using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul a t =>
    induction t using TensorProduct.induction_on with
    | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero]
    | tmul v w =>
      rw [latticeLift_tmul, latticeTensor_tmul]
      have h : a ⊗ₜ[k] (v ⊗ₜ[k] w) = a • ((1 : L) ⊗ₜ[k] (v ⊗ₜ[k] w)) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [h, map_smul]
      rfl
    | add s t hs ht => rw [TensorProduct.tmul_add, map_add, hs, ht, map_add]
  | add s t hs ht => rw [map_add, hs, ht, map_add]

variable (k) (V W) in
/-- For the canonical maps `V → L ⊗ V` and `W → L ⊗ W`, the map `latticeLift` is injective. -/
theorem latticeLift_mk_injective :
    Function.Injective (latticeLift L (TensorProduct.mk k L V 1) (TensorProduct.mk k L W 1)) := by
  intro s s' h
  rw [latticeLift_mk, latticeLift_mk] at h
  exact (TensorProduct.AlgebraTensorModule.distribBaseChange k L V W).injective h

variable {X XL : Type*} [AddCommGroup X] [Module k X] [AddCommGroup XL] [Module k XL]
  [Module L XL] [IsScalarTower k L XL]

/-- The maps `latticeTensor` commute with the associativity isomorphisms. -/
theorem assoc_latticeTensor (jX : X →ₗ[k] XL) (t : (X ⊗[k] V) ⊗[k] W) :
    TensorProduct.assoc L XL VL WL (latticeTensor L (latticeTensor L jX jV) jW t) =
      latticeTensor L jX (latticeTensor L jV jW) (TensorProduct.assoc k X V W t) := by
  have h : (TensorProduct.assoc L XL VL WL).toLinearMap.restrictScalars k ∘ₗ
      latticeTensor L (latticeTensor L jX jV) jW =
      latticeTensor L jX (latticeTensor L jV jW) ∘ₗ (TensorProduct.assoc k X V W).toLinearMap :=
    TensorProduct.ext_threefold fun x y z => rfl
  exact LinearMap.congr_fun h t

variable (k) (W) in
/-- The map `X ⊗ W → X_L ⊗ (L ⊗ W)` of an injective `k`-linear map `X → X_L` is injective if
`W` is flat. -/
theorem latticeTensor_mk_injective_of_injective [Module.Flat k W] {j : X →ₗ[k] XL}
    (hj : Function.Injective j) :
    Function.Injective (latticeTensor L j (TensorProduct.mk k L W 1)) := by
  have h : latticeTensor L j (TensorProduct.mk k L W 1) =
      (TensorProduct.AlgebraTensorModule.cancelBaseChange k L L XL
        W).symm.toLinearMap.restrictScalars k ∘ₗ j.rTensor W :=
    TensorProduct.ext' fun x z => rfl
  rw [h]
  intro s s' hss
  exact Module.Flat.rTensor_preserves_injective_linearMap j hj
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange k L L XL W).symm.injective hss)

variable (k) (X V W) in
/-- The canonical map `(X ⊗ V) ⊗ W → ((L ⊗ X) ⊗ (L ⊗ V)) ⊗ (L ⊗ W)` is injective if `X ⊗ V`
and `W` are flat and `k` acts faithfully on `L`. -/
theorem latticeTensor_latticeTensor_mk_injective [FaithfulSMul k L] [Module.Flat k (X ⊗[k] V)]
    [Module.Flat k W] :
    Function.Injective (latticeTensor L
      (latticeTensor L (TensorProduct.mk k L X 1) (TensorProduct.mk k L V 1))
      (TensorProduct.mk k L W 1)) :=
  latticeTensor_mk_injective_of_injective k L W (latticeTensor_mk_injective k L X V)

variable (k) (X V W) in
/-- The canonical map `X ⊗ (V ⊗ W) → (L ⊗ X) ⊗ ((L ⊗ V) ⊗ (L ⊗ W))` is injective if `X ⊗ V`
and `W` are flat and `k` acts faithfully on `L`. -/
theorem latticeTensor_mk_latticeTensor_injective [FaithfulSMul k L] [Module.Flat k (X ⊗[k] V)]
    [Module.Flat k W] :
    Function.Injective (latticeTensor L (TensorProduct.mk k L X 1)
      (latticeTensor L (TensorProduct.mk k L V 1) (TensorProduct.mk k L W 1))) := by
  intro s s' h
  refine (TensorProduct.assoc k X V W).symm.injective
    (latticeTensor_latticeTensor_mk_injective (k := k) (L := L) (X := X) (V := V) (W := W)
      ((TensorProduct.assoc L (L ⊗[k] X) (L ⊗[k] V) (L ⊗[k] W)).injective ?_))
  rw [assoc_latticeTensor, assoc_latticeTensor, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, h]

end tensor

/-- A linear map that carries the image of a linear map `j` into the image of an injective
linear map `j'` restricts to a linear map between their sources. -/
theorem exists_linearMap_comp_eq {k : Type*} [CommRing k] {N N' M M' : Type*} [AddCommGroup N]
    [Module k N] [AddCommGroup N'] [Module k N'] [AddCommGroup M] [Module k M]
    [AddCommGroup M'] [Module k M'] (j : N →ₗ[k] M) {j' : N' →ₗ[k] M'}
    (hj' : Function.Injective j') (B : M →ₗ[k] M')
    (h : ∀ s, B (j s) ∈ LinearMap.range j') : ∃ c : N →ₗ[k] N', j' ∘ₗ c = B ∘ₗ j := by
  refine ⟨(LinearEquiv.ofInjective j' hj').symm.toLinearMap ∘ₗ
    (B ∘ₗ j).codRestrict (LinearMap.range j') h, LinearMap.ext fun s => ?_⟩
  have h1 := (LinearEquiv.ofInjective j' hj').apply_symm_apply ⟨B (j s), h s⟩
  exact congrArg Subtype.val h1

namespace Words

variable {I : Type*} {k : Type*} [Field k] {T : Type*} [Ring T] [Algebra k T] [DecidableEq I]
  [Finite I] {q : kˣ} {C : CartanDatum I}

/-- If the long words in the first family vanish and the parts of the quasi-R-matrix of two
families that commute with each other lie in a subring, then so does the inverse of their
sum. -/
theorem ringInverse_finsum_quasiLevel_mem {a a' : I → T} (hcomm : ∀ i j, Commute (a i) (a' j))
    {N : ℕ} (hN : ∀ w : List I, N ≤ w.length → (w.map a).prod = 0) (S : Subring T)
    (hS : ∀ m, quasiLevel q C a a' m ∈ S) : Ring.inverse (∑ᶠ m, quasiLevel q C a a' m) ∈ S := by
  refine ringInverse_finsum_mem_of_mem_filtration
    (J := fun j => (wordFiltration (k := k) a j).toAddSubgroup) (N := N)
    (fun i j hij => Submodule.toAddSubgroup_mono (wordFiltration_antitone a hij))
    (fun i j x hx y hy => mul_mem_wordFiltration hx hy) ?_ (quasiLevel_zero a a')
    (fun m => quasiLevel_mem_wordFiltration hcomm m) S hS
  rw [wordFiltration_eq_bot hN]
  rfl

end Words

namespace Uq

section diag

variable {Λ : Type*} [DecidableEq Λ] {k : Type*} [CommRing k] {L : Type*} [Field L]
  [Algebra k L] {V W VL WL : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup VL] [Module k VL] [Module L VL] [IsScalarTower k L VL] [AddCommGroup WL]
  [Module k WL] [Module L WL] [IsScalarTower k L WL] {wV : Λ → Submodule k V}
  {wW : Λ → Submodule k W} {wVL : Λ → Submodule L VL} {wWL : Λ → Submodule L WL}
  {χ : Λ → Λ → kˣ} {χL : Λ → Λ → Lˣ} {jV : V →ₗ[k] VL} {jW : W →ₗ[k] WL}

/-- The diagonal factor of the R-matrix of two graded `L`-modules restricts to the diagonal
operator of `V ⊗ W`, for graded `k`-modules `V` and `W` with maps to the two modules that
preserve the degrees. -/
theorem diagOp_latticeTensor (hV : DirectSum.IsInternal wV) (hW : DirectSum.IsInternal wW)
    (hVL : DirectSum.IsInternal wVL) (hWL : DirectSum.IsInternal wWL)
    (hjV : ∀ x, ∀ v ∈ wV x, jV v ∈ wVL x) (hjW : ∀ y, ∀ w ∈ wW y, jW w ∈ wWL y)
    (hχ : ∀ x y, ((χL x y : Lˣ) : L) = algebraMap k L (χ x y)) (t : V ⊗[k] W) :
    diagOp χL hVL hWL (latticeTensor L jV jW t) =
      latticeTensor L jV jW (hV.tensorDiag hW (fun x y => ((χ x y : kˣ) : k)) t) := by
  have h : (diagOp χL hVL hWL).restrictScalars k ∘ₗ latticeTensor L jV jW =
      latticeTensor L jV jW ∘ₗ hV.tensorDiag hW (fun x y => ((χ x y : kˣ) : k)) :=
    DirectSum.IsInternal.tensor_ext (N := VL ⊗[L] WL) hV hW fun x y v hv w hw => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply,
        DirectSum.IsInternal.tensorDiag_tmul _ _ _ hv hw, map_smul, latticeTensor_tmul,
        LinearMap.restrictScalars_apply, diagOp_tmul χL _ _ (hjV x v hv) (hjW y w hw), hχ,
        algebraMap_smul]
  exact LinearMap.congr_fun h t

/-- The diagonal factor of the R-matrix of two graded `L`-modules maps the image of `V ⊗ W`
into itself. -/
theorem diagOp_mem_stableSubalgebra (hV : DirectSum.IsInternal wV) (hW : DirectSum.IsInternal wW)
    (hVL : DirectSum.IsInternal wVL) (hWL : DirectSum.IsInternal wWL)
    (hjV : ∀ x, ∀ v ∈ wV x, jV v ∈ wVL x) (hjW : ∀ y, ∀ w ∈ wW y, jW w ∈ wWL y)
    (hχ : ∀ x y, ((χL x y : Lˣ) : L) = algebraMap k L (χ x y)) :
    diagOp χL hVL hWL ∈ stableSubalgebra L (LinearMap.range (latticeTensor L jV jW)) := by
  rintro _ ⟨t, rfl⟩
  exact ⟨_, (diagOp_latticeTensor hV hW hVL hWL hjV hjW hχ t).symm⟩

end diag

variable {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [DecidableEq Λ] {G : ReductiveDatum I Λ} {k : Type*} [CommRing k]
  {L : Type*} [Field L] [Algebra k L] {qL : Lˣ} {V W VL WL : Type*}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup VL] [Module k VL]
  [Module L VL] [IsScalarTower k L VL] [AddCommGroup WL] [Module k WL] [Module L WL]
  [IsScalarTower k L WL] {wV : Λ → Submodule k V} {wW : Λ → Submodule k W}
  {wVL : Λ → Submodule L VL} {wWL : Λ → Submodule L WL}
  {ρ : Uq L qL G.latticeDatum →ₐ[L] Module.End L VL}
  {σ : Uq L qL G.latticeDatum →ₐ[L] Module.End L WL} {χ : Λ → Λ → kˣ} {χL : Λ → Λ → Lˣ}
  {jV : V →ₗ[k] VL} {jW : W →ₗ[k] WL}

/-- **The R-matrix preserves lattices.**  Let `V_L` and `W_L` be graded modules of the quantum
group over a field `L`, with `V_L` of finite dimension, and `V → V_L`, `W → W_L` maps from
graded modules over a subring `k` that preserve the degrees.  If the parts of the quasi-R-matrix
map the image of `V ⊗ W` into itself, then so does the R-matrix: the inverse of the
quasi-R-matrix is a finite geometric series in its parts. -/
theorem rOp_mem_stableSubalgebra [FiniteDimensional L VL] (hq : ∀ n : ℕ, n ≠ 0 → qL ^ n ≠ 1)
    (hV : DirectSum.IsInternal wV) (hW : DirectSum.IsInternal wW)
    (hVL : DirectSum.IsInternal wVL) (hWL : DirectSum.IsInternal wWL)
    (hjV : ∀ x, ∀ v ∈ wV x, jV v ∈ wVL x) (hjW : ∀ y, ∀ w ∈ wW y, jW w ∈ wWL y)
    (hχ : ∀ x y, ((χL x y : Lˣ) : L) = algebraMap k L (χ x y))
    (hΘ : ∀ m, legQuasi (legL ρ WL) (legR VL σ) m ∈
      stableSubalgebra L (LinearMap.range (latticeTensor L jV jW))) :
    rOp χL ρ σ hVL hWL ∈ stableSubalgebra L (LinearMap.range (latticeTensor L jV jW)) := by
  obtain ⟨N, hN⟩ := exists_forall_prod_map_legL_eq_zero G.isFiniteType hq ρ WL
  refine Subalgebra.mul_mem _ (diagOp_mem_stableSubalgebra hV hW hVL hWL hjV hjW hχ) ?_
  exact Words.ringInverse_finsum_quasiLevel_mem (fun i j => commute_legL_legR ρ σ _ _) hN
    (stableSubalgebra L (LinearMap.range (latticeTensor L jV jW))).toSubring hΘ

/-- **The braiding restricts to lattices**: in the situation of `rOp_mem_stableSubalgebra`, if
`W ⊗ V → W_L ⊗ V_L` is injective, the braiding `V_L ⊗ W_L → W_L ⊗ V_L` is the extension of a
linear map `V ⊗ W → W ⊗ V`. -/
theorem exists_braidOp_latticeTensor [FiniteDimensional L VL]
    (hq : ∀ n : ℕ, n ≠ 0 → qL ^ n ≠ 1)
    (hV : DirectSum.IsInternal wV) (hW : DirectSum.IsInternal wW)
    (hVL : DirectSum.IsInternal wVL) (hWL : DirectSum.IsInternal wWL)
    (hjV : ∀ x, ∀ v ∈ wV x, jV v ∈ wVL x) (hjW : ∀ y, ∀ w ∈ wW y, jW w ∈ wWL y)
    (hχ : ∀ x y, ((χL x y : Lˣ) : L) = algebraMap k L (χ x y))
    (hinj : Function.Injective (latticeTensor L jW jV))
    (hΘ : ∀ m, legQuasi (legL ρ WL) (legR VL σ) m ∈
      stableSubalgebra L (LinearMap.range (latticeTensor L jV jW))) :
    ∃ c : V ⊗[k] W →ₗ[k] W ⊗[k] V, ∀ t,
      latticeTensor L jW jV (c t) = braidOp χL ρ σ hVL hWL (latticeTensor L jV jW t) := by
  obtain ⟨c, hc⟩ := exists_linearMap_comp_eq (latticeTensor L jV jW) hinj
    ((braidOp χL ρ σ hVL hWL).restrictScalars k) fun t => by
      obtain ⟨s, hs⟩ := rOp_mem_stableSubalgebra hq hV hW hVL hWL hjV hjW hχ hΘ _ ⟨t, rfl⟩
      refine ⟨TensorProduct.comm k V W s, ?_⟩
      rw [← comm_latticeTensor, hs]
      rfl
  exact ⟨c, fun t => LinearMap.congr_fun hc t⟩

/-- **The inverse braiding restricts to lattices**: in the situation of
`rOp_mem_stableSubalgebra`, for `V_L` of any dimension, if `V ⊗ W → V_L ⊗ W_L` is injective,
the inverse braiding `W_L ⊗ V_L → V_L ⊗ W_L` is the extension of a linear map
`W ⊗ V → V ⊗ W`. -/
theorem exists_braidOpInv_latticeTensor (hV : DirectSum.IsInternal wV)
    (hW : DirectSum.IsInternal wW) (hVL : DirectSum.IsInternal wVL) (hWL : DirectSum.IsInternal wWL)
    (hjV : ∀ x, ∀ v ∈ wV x, jV v ∈ wVL x) (hjW : ∀ y, ∀ w ∈ wW y, jW w ∈ wWL y)
    (hχ : ∀ x y, ((χL x y : Lˣ) : L) = algebraMap k L (χ x y))
    (hinj : Function.Injective (latticeTensor L jV jW))
    (hΘ : ∀ m, legQuasi (legL ρ WL) (legR VL σ) m ∈
      stableSubalgebra L (LinearMap.range (latticeTensor L jV jW))) :
    ∃ c : W ⊗[k] V →ₗ[k] V ⊗[k] W, ∀ t,
      latticeTensor L jV jW (c t) = braidOpInv χL ρ σ hVL hWL (latticeTensor L jW jV t) := by
  have hχ' : ∀ x y, (((χL x y)⁻¹ : Lˣ) : L) = algebraMap k L (((χ x y)⁻¹ : kˣ) : k) := by
    intro x y
    have h : χL x y = Units.map (algebraMap k L : k →* L) (χ x y) := Units.ext (hχ x y)
    rw [h, ← map_inv]
    rfl
  have hmem : quasiOp ρ σ * diagOp (fun x y => (χL x y)⁻¹) hVL hWL ∈
      stableSubalgebra L (LinearMap.range (latticeTensor L jV jW)) := by
    refine Subalgebra.mul_mem _ ?_ (diagOp_mem_stableSubalgebra hV hW hVL hWL hjV hjW hχ')
    exact finsum_induction (· ∈ stableSubalgebra L (LinearMap.range (latticeTensor L jV jW)))
      (Subalgebra.zero_mem _) (fun _ _ => Subalgebra.add_mem _) hΘ
  obtain ⟨c, hc⟩ := exists_linearMap_comp_eq (latticeTensor L jW jV) hinj
    ((braidOpInv χL ρ σ hVL hWL).restrictScalars k) fun t => by
      have h1 : (TensorProduct.comm L VL WL).symm (latticeTensor L jW jV t) =
          latticeTensor L jV jW (TensorProduct.comm k W V t) := by
        rw [LinearEquiv.symm_apply_eq, comm_latticeTensor]
        exact congrArg _ ((TensorProduct.comm k V W).apply_symm_apply t).symm
      obtain ⟨s, hs⟩ := hmem _ ⟨TensorProduct.comm k W V t, rfl⟩
      refine ⟨s, ?_⟩
      rw [hs, ← h1]
      rfl
  exact ⟨c, fun t => LinearMap.congr_fun hc t⟩

end Uq

end QuantumGroup
