import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeBimodules.Overfactor
import Canon.Lemmas.Subfactor.TensorPowerSnoc
import Canon.Subfactor.TensorPowerToTower

/-!
# The map from the tensor square of a subfactor to the basic construction

For subalgebras `N ⊆ P` of an algebra `B` and an element `e` of `B` that commutes with `N`, the
proof of the relation between the two factors of a composite subfactor uses the map
`P ⊗_N P → B`, `x ⊗ y ↦ x e y`, written `FarTopology.Subfactor.inducedIncl`. The official map is
Jones's `θ`, `Subfactor.tensorPowerToTower`; on two factors it is the map
`M ⊗_N M → M_1`, `x ⊗ y ↦ x E₁ y`, of a Jones tower of `N ⊆ M`, where `E₁ = δ e₁` is the
renormalised Jones projection.

* `squareMap`, `squareMap_levelIncl_bijective`: the tensor square of an algebra `P` between `N` and
  `M`, as the proof forms it, maps to the official tensor square of `M`; for `P = M` the two are the
  same.
* `tensorPowerToTower_squareMap`: in a Jones tower, the map of the proof for `e = E₁` is `θ` on
  two factors, for `P = M` and more generally for every algebra `P` between `N` and `M`.
* `tensorPowerToTower_squareMap_jones`: `θ` is `δ` times the map of the proof for `e = e₁`, the
  element that the proof takes.
-/

open TensorProduct MulOpposite Subfactor ModuleCat.Algebra FarTopology.Subfactor

universe u

namespace Published3.Links.TensorSquareTower

section Square

variable {A A' : Type u} [Ring A] [Algebra ℂ A] [Ring A'] [Algebra ℂ A'] (ι : A' →ₐ[ℂ] A)
  (N : Subalgebra ℂ A)

/-- The class of `x ⊗ y` in the tensor power with two factors, as a bilinear map. -/
noncomputable def pair : A →ₗ[ℂ] A →ₗ[ℂ] TensorPowerSucc N 1 :=
  (TensorPowerSucc.snoc N 0).comp (TensorPowerSucc.incl N 0)

/-- The value of `pair` is the class of the pure tensor `x ⊗ y`. -/
theorem pair_apply (x y : A) :
    pair N x y = TensorPowerSucc.mk N 1 (FreePower.tprod 1 ![x, y]) := by
  have h : FreePower.single 0 0 x = FreePower.tprod 0 ![x] := by
    rw [FreePower.single_apply]
    congr 1
    ext i
    fin_cases i
    rfl
  have h' : (Fin.snoc ![x] y : Fin 2 → A) = ![x, y] := by
    ext i
    fin_cases i <;> rfl
  rw [pair, LinearMap.comp_apply, TensorPowerSucc.incl_apply, h, TensorPowerSucc.snoc_mk_tprod]
  exact congrArg (fun m => TensorPowerSucc.mk N 1 (FreePower.tprod 1 m)) h'

/-- An element of `N` passes from the first factor to the second. -/
theorem pair_mul (x y : A) (n : N) : pair N (x * n) y = pair N x (n * y) := by
  have h := TensorPowerSucc.mk_tprod_update_mul N 1 ![x, y] 0 n
  rw [pair_apply, pair_apply]
  convert h using 3 <;>
  · ext i
    fin_cases i <;> rfl

/-- The map `x ⊗ y ↦ ι x ⊗ ι y` from the tensor square of `A'` over the preimage of `N`, as the
proof forms it, to the official tensor square of `A` over `N`, for a map of algebras `ι` from `A'`
to `A`. -/
noncomputable def squareMap : inducedModule (N.comap ι) →+ TensorPowerSucc N 1 :=
  inducedBimod.lift (N.comap ι)
    (AddMonoidHom.mk' (fun x => (pair N (ι x)).toAddMonoidHom.comp ι.toRingHom.toAddMonoidHom)
      fun x x' => AddMonoidHom.ext fun y => by simp)
    fun x n hn y => by simpa using pair_mul N (ι x) (ι y) ⟨ι n, hn⟩

/-- The value of `squareMap` on a pure tensor. -/
theorem squareMap_tmul (x y : A') :
    squareMap ι N (inducedBimod.tmul (N.comap ι) x y) = pair N (ι x) (ι y) :=
  inducedBimod.lift_tmul _ _ _ x y

/-- The two models of the tensor square are the same: along an isomorphism of algebras `squareMap`
is bijective. -/
theorem squareMap_bijective (hι : Function.Bijective ι) : Function.Bijective (squareMap ι N) := by
  let j : A' ≃ₐ[ℂ] A := AlgEquiv.ofBijective ι hι
  have hj : ∀ x, ι (j.symm x) = x := j.apply_symm_apply
  let f : A →ₗ[ℂ] A →ₗ[ℂ] inducedModule (N.comap ι) := LinearMap.mk₂ ℂ
    (fun x y => inducedBimod.tmul (N.comap ι) (j.symm x) (j.symm y))
    (fun x x' y => by rw [map_add, inducedBimod.add_tmul])
    (fun c x y => by
      rw [map_smul, inducedBimod.tmul, algBimod.equiv_base_smul]
      exact (bimodTensor.base_smul_tmul _ _ _).symm)
    (fun x y y' => by rw [map_add, inducedBimod.tmul_add])
    (fun c x y => by
      rw [map_smul, inducedBimod.tmul, algBimod.equiv_base_smul]
      exact bimodTensor.tmul_base_smul _ _ _)
  let g : TensorPowerSucc N 1 →ₗ[ℂ] inducedModule (N.comap ι) :=
    TensorPowerSucc.snocLift N 0 (f.comp (TensorPowerSucc.zeroEquiv N).toLinearMap)
      fun n y x => by
        have hn : j.symm n ∈ N.comap ι := by
          rw [Subalgebra.mem_comap, hj]
          exact n.2
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorPowerSucc.zeroEquiv_tmul_smul,
          one_mul, f, LinearMap.mk₂_apply, map_mul, inducedBimod.tmul_mul_mem _ _ _ hn]
  refine ⟨Function.LeftInverse.injective (g := g) fun t => ?_, fun t => ?_⟩
  · induction t using inducedBimod.induction with
    | h x y =>
      rw [squareMap_tmul]
      refine (TensorPowerSucc.snocLift_snoc N 0 _ _ _ _).trans ?_
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, ← TensorPowerSucc.zeroEquiv_symm_apply,
        LinearEquiv.apply_symm_apply, LinearMap.mk₂_apply]
      exact congrArg₂ _ (j.symm_apply_apply x) (j.symm_apply_apply y)
    | hadd s t hs ht => rw [map_add, map_add, hs, ht]
  · induction t using TensorPowerSucc.snoc_induction with
    | snoc y x =>
      refine ⟨inducedBimod.tmul (N.comap ι) (j.symm (TensorPowerSucc.zeroEquiv N y)) (j.symm x), ?_⟩
      rw [squareMap_tmul, hj, hj, pair, LinearMap.comp_apply,
        ← TensorPowerSucc.zeroEquiv_symm_apply, LinearEquiv.symm_apply_apply]
    | add s t hs ht =>
      obtain ⟨s, rfl⟩ := hs
      obtain ⟨t, rfl⟩ := ht
      exact ⟨s + t, map_add _ _ _⟩

end Square

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- The inclusion of a subalgebra of the level `T 1`, the copy of `M` in a Jones tower. -/
def levelIncl {P : Subalgebra ℂ B} (hP : P ≤ (T 1).toSubalgebra) : ↥P →ₐ[ℂ] ↥(T 1) :=
  Subalgebra.inclusion hP

/-- For `P = M` the two models of the tensor square over `N` are the same. -/
theorem squareMap_levelIncl_bijective (T : ℕ → StarSubalgebra ℂ B) :
    Function.Bijective (squareMap (levelIncl (le_refl (T 1).toSubalgebra)) (baseLevel T)) :=
  squareMap_bijective _ _ ⟨fun _ _ h => Subtype.ext (congrArg Subtype.val h), fun x => ⟨x, rfl⟩⟩

/-- The map `θ` on a pure tensor with two factors. -/
theorem coe_tensorPowerToTower_pair (h : IsJonesTower N M T e tr) (x y : T 1) :
    (tensorPowerToTower h 1 (pair (baseLevel T) x y) : B) =
      (x : B) * renormalizedProduct h 1 * (y : B) := by
  have h1 : tensorPowerToTower h 1 (pair (baseLevel T) x y) = towerWord h 1 ![x, y] := by
    rw [pair_apply]
    exact TensorPowerSucc.lift_mk_tprod (baseLevel T) 1 _ _ _
  have h2 : (towerWord h 1 ![x, y] : B) =
      1 * (x : B) * (renormalizedProduct h 1 * (y : B)) := by
    rw [towerWord, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebraFin_apply,
      List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_cons,
      List.prod_nil, mul_one]
    rfl
  rw [h1, h2, one_mul, mul_assoc]

/-- For an element `E` with `c E = E₁`, the map `θ` is `c` times the map `x ⊗ y ↦ x E y`. -/
theorem tensorPowerToTower_squareMap_smul (h : IsJonesTower N M T e tr) {P : Subalgebra ℂ B}
    (hP : P ≤ (T 1).toSubalgebra) {c : ℂ} {E : B} (hE : c • E = renormalizedProduct h 1)
    (hEN : ∀ n ∈ (baseLevel T).comap (levelIncl hP), (n : B) * E = E * (n : B))
    (t : inducedModule ((baseLevel T).comap (levelIncl hP))) :
    (tensorPowerToTower h 1 (squareMap (levelIncl hP) (baseLevel T) t) : B) =
      c • (inclusionBimodule.equiv P).symm ((inducedIncl hEN).hom t) := by
  induction t using inducedBimod.induction with
  | h x y =>
    rw [squareMap_tmul, coe_tensorPowerToTower_pair, inducedIncl_tmul, AddEquiv.symm_apply_apply,
      ← hE, mul_smul_comm, smul_mul_assoc]
    rfl
  | hadd s t hs ht =>
    rw [map_add, map_add, map_add, map_add, smul_add, ← hs, ← ht]
    rfl

/-- **The map `θ` on two factors.** In a Jones tower of `N ⊆ M`, for an algebra `P` between `N` and
`M`, the map `x ⊗ y ↦ x E₁ y` of the proof is the official map `θ` on the tensor square of `P`
over `N`. -/
theorem tensorPowerToTower_squareMap (h : IsJonesTower N M T e tr) {P : Subalgebra ℂ B}
    (hP : P ≤ (T 1).toSubalgebra) (t : inducedModule ((baseLevel T).comap (levelIncl hP))) :
    (tensorPowerToTower h 1 (squareMap (levelIncl hP) (baseLevel T) t) : B) =
      (inclusionBimodule.equiv P).symm ((inducedIncl (e := (renormalizedProduct h 1 : B))
        fun _ hn => (renormalizedProduct_mul_comm h 1 hn).symm).hom t) :=
  (tensorPowerToTower_squareMap_smul h hP (one_smul ℂ _) _ t).trans (one_smul ℂ _)

/-- For the Jones projection `e₁` itself, which the proof takes, the official map `θ` is `δ` times
the map `x ⊗ y ↦ x e₁ y` of the proof. -/
theorem tensorPowerToTower_squareMap_jones (h : IsJonesTower N M T e tr) {P : Subalgebra ℂ B}
    (hP : P ≤ (T 1).toSubalgebra) (t : inducedModule ((baseLevel T).comap (levelIncl hP))) :
    (tensorPowerToTower h 1 (squareMap (levelIncl hP) (baseLevel T) t) : B) =
      (jonesDelta N M : ℂ) • (inclusionBimodule.equiv P).symm ((inducedIncl (e := e 1)
        fun _ hn => (h.isAlgebraic.e_commute_of_le le_rfl hn).symm).hom t) :=
  tensorPowerToTower_squareMap_smul h hP (mul_one _).symm _ t

end Published3.Links.TensorSquareTower
