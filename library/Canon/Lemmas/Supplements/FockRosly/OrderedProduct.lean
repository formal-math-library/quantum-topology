/-
Ordered products of maps into an algebra, on tensor powers with crossed products.
-/
import Canon.AGS.Monodromy
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# Ordered products on a tensor power

Linear maps `x 0, x 1, …` of a module `F` into an algebra have an ordered product on each tensor
power of `F`. It respects the crossed product `GluingPattern.tensorPowMul` when each map respects
the product of its factor and the maps are exchanged by the crossings.

## Main definitions

* `Supplements.FockRosly.orderedProduct x k`: the ordered product of the first `k` maps.

## Main results

* `Supplements.FockRosly.orderedProduct_tensorPowMul`: it is multiplicative.
* `Supplements.FockRosly.exists_equiv_tensorPow`: its values on elementary tensors.
-/

open CategoryTheory MonoidalCategory GluingPattern TensorProduct

noncomputable section

universe u

namespace Supplements.FockRosly

variable {R : Type u} [CommRing R] {F : ModuleCat.{u} R} {A : Type*} [Ring A] [Algebra R A]

section Products

variable {M N P M' N' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']

/-- The products of the values of two linear maps into an algebra. -/
def mulMap (f : M →ₗ[R] A) (g : N →ₗ[R] A) : M ⊗[R] N →ₗ[R] A :=
  LinearMap.mul' R A ∘ₗ TensorProduct.map f g

/-- The product of three maps, in either grouping. -/
theorem mulMap_assoc (f : M →ₗ[R] A) (g : N →ₗ[R] A) (h : P →ₗ[R] A) (z : (M ⊗[R] N) ⊗[R] P) :
    mulMap (mulMap f g) h z = mulMap f (mulMap g h) (TensorProduct.assoc R M N P z) :=
  LinearMap.congr_fun (f := mulMap (mulMap f g) h)
    (g := mulMap f (mulMap g h) ∘ₗ (TensorProduct.assoc R M N P).toLinearMap)
    (TensorProduct.ext_threefold fun a b c => mul_assoc (f a) (g b) (h c)) z

theorem mulMap_comp (f : M →ₗ[R] A) (g : N →ₗ[R] A) (p : M' →ₗ[R] M) (q : N' →ₗ[R] N) :
    mulMap (f ∘ₗ p) (g ∘ₗ q) = mulMap f g ∘ₗ TensorProduct.map p q :=
  TensorProduct.ext' fun _ _ => rfl

end Products

section Steps

variable {T : ModuleCat.{u} R} {P : T →ₗ[R] A} {q y : F →ₗ[R] A} {τ : F ⊗ T ⟶ T ⊗ F}

/-- A factor that is exchanged with two maps is exchanged with their product. -/
theorem mulMap_extend {κ : F ⊗ F ⟶ F ⊗ F} (hτ : mulMap y P = mulMap P y ∘ₗ τ.hom)
    (hκ : mulMap y q = mulMap q y ∘ₗ κ.hom) :
    mulMap y (mulMap P q) = mulMap (mulMap P q) y ∘ₗ
      ((α_ F T F).inv ≫ τ ▷ F ≫ (α_ T F F).hom ≫ T ◁ κ ≫ (α_ T F F).inv).hom := by
  refine LinearMap.ext fun z => ?_
  let z' : (F ⊗[R] T) ⊗[R] F := (TensorProduct.assoc R F T F).symm z
  let w : (T ⊗[R] F) ⊗[R] F := TensorProduct.map τ.hom LinearMap.id z'
  let w' : T ⊗[R] (F ⊗[R] F) := TensorProduct.map LinearMap.id κ.hom (TensorProduct.assoc R T F F w)
  calc
    mulMap y (mulMap P q) z = mulMap (mulMap y P) q z' := by
      rw [mulMap_assoc, LinearEquiv.apply_symm_apply]
    _ = mulMap (mulMap P y) q w := by
      rw [hτ]
      exact LinearMap.congr_fun (mulMap_comp (mulMap P y) q τ.hom LinearMap.id) z'
    _ = mulMap P (mulMap q y) w' := by
      rw [mulMap_assoc, hκ]
      exact LinearMap.congr_fun (mulMap_comp P (mulMap q y) LinearMap.id κ.hom) _
    _ = mulMap (mulMap P q) y ((TensorProduct.assoc R T F F).symm w') := by
      rw [mulMap_assoc, LinearEquiv.apply_symm_apply]
    _ = _ := rfl

/-- The product of two maps is multiplicative for the crossed product of their sources. -/
theorem mulMap_crossed {p : T ⊗ T ⟶ T} {μ : F ⊗ F ⟶ F} (hP : P ∘ₗ p.hom = mulMap P P)
    (hq : q ∘ₗ μ.hom = mulMap q q) (hτ : mulMap q P = mulMap P q ∘ₗ τ.hom) :
    mulMap P q ∘ₗ ((α_ T F (T ⊗ F)).hom ≫ T ◁ ((α_ F T F).inv ≫ τ ▷ F ≫ (α_ T F F).hom) ≫
      (α_ T T (F ⊗ F)).inv ≫ (p ⊗ₘ μ)).hom = mulMap (mulMap P q) (mulMap P q) := by
  have h : mulMap q (mulMap P q) = mulMap P (mulMap q q) ∘ₗ
      ((α_ F T F).inv ≫ τ ▷ F ≫ (α_ T F F).hom).hom := by
    refine LinearMap.ext fun z => ?_
    let z' : (F ⊗[R] T) ⊗[R] F := (TensorProduct.assoc R F T F).symm z
    let w : (T ⊗[R] F) ⊗[R] F := TensorProduct.map τ.hom LinearMap.id z'
    calc
      mulMap q (mulMap P q) z = mulMap (mulMap q P) q z' := by
        rw [mulMap_assoc, LinearEquiv.apply_symm_apply]
      _ = mulMap (mulMap P q) q w := by
        rw [hτ]
        exact LinearMap.congr_fun (mulMap_comp (mulMap P q) q τ.hom LinearMap.id) z'
      _ = _ := mulMap_assoc P q q w
  refine LinearMap.ext fun z => ?_
  let z' : T ⊗[R] (F ⊗[R] (T ⊗[R] F)) := TensorProduct.assoc R T F (T ⊗[R] F) z
  let w : T ⊗[R] (T ⊗[R] (F ⊗[R] F)) := TensorProduct.map LinearMap.id
    ((α_ F T F).inv ≫ τ ▷ F ≫ (α_ T F F).hom).hom z'
  let w' : (T ⊗[R] T) ⊗[R] (F ⊗[R] F) := (TensorProduct.assoc R T T (F ⊗[R] F)).symm w
  calc
    _ = mulMap (P ∘ₗ p.hom) (q ∘ₗ μ.hom) w' :=
      (LinearMap.congr_fun (mulMap_comp P q p.hom μ.hom) w').symm
    _ = mulMap P (mulMap P (mulMap q q)) w := by
      rw [hP, hq]
      exact (mulMap_assoc P P (mulMap q q) w').trans (congrArg (mulMap P (mulMap P (mulMap q q)))
        ((TensorProduct.assoc R T T (F ⊗[R] F)).apply_symm_apply w))
    _ = mulMap P (mulMap q (mulMap P q)) z' := by
      rw [h]
      exact (LinearMap.congr_fun (mulMap_comp P (mulMap P (mulMap q q)) LinearMap.id _) z').symm
    _ = _ := (mulMap_assoc P q (mulMap P q) z).symm

end Steps

/-- The ordered product of linear maps into an algebra, on a tensor power. -/
def orderedProduct (x : ℕ → F →ₗ[R] A) : (k : ℕ) → (tensorPow F k : ModuleCat R) →ₗ[R] A
  | 0 => Algebra.linearMap R A
  | k + 1 => mulMap (orderedProduct x k) (x k)

variable {x : ℕ → F →ₗ[R] A} {m : ℕ → (F ⊗ F ⟶ F)} {c : ℕ → ℕ → (F ⊗ F ⟶ F ⊗ F)}

/-- A factor that is exchanged with each of the maps is exchanged with their ordered product. -/
theorem mulMap_passAcross (j : ℕ) : ∀ k,
    (∀ i < k, mulMap (x j) (x i) = mulMap (x i) (x j) ∘ₗ (c i j).hom) →
      mulMap (x j) (orderedProduct x k) =
        mulMap (orderedProduct x k) (x j) ∘ₗ (passAcross c j k).hom
  | 0, _ => by
    refine TensorProduct.ext' fun u (r : R) => ?_
    change x j u * algebraMap R A r = algebraMap R A 1 * x j (r • u)
    rw [map_one, one_mul, map_smul, Algebra.smul_def, Algebra.commutes]
  | k + 1, h =>
    mulMap_extend (mulMap_passAcross j k fun i hi => h i (by omega)) (h k (Nat.lt_succ_self k))

/-- **The ordered product is multiplicative** for the crossed product of the tensor power when each
map is and the maps are exchanged by the crossings. -/
theorem orderedProduct_tensorPowMul : ∀ k, (∀ i < k, x i ∘ₗ (m i).hom = mulMap (x i) (x i)) →
    (∀ i j, i < j → j < k → mulMap (x j) (x i) = mulMap (x i) (x j) ∘ₗ (c i j).hom) →
      orderedProduct x k ∘ₗ (tensorPowMul m c k).hom =
        mulMap (orderedProduct x k) (orderedProduct x k)
  | 0, _, _ => TensorProduct.ext' fun (r : R) (s : R) => map_mul (algebraMap R A) r s
  | k + 1, hm, hc =>
    mulMap_crossed (orderedProduct_tensorPowMul k (fun i hi => hm i (by omega))
      fun i j hij hj => hc i j hij (by omega)) (hm k (Nat.lt_succ_self k))
      (mulMap_passAcross k k fun i hi => hc i k hi (Nat.lt_succ_self k))

/-- The ordered product of unital maps is unital. -/
theorem orderedProduct_tensorPowUnit {η : 𝟙_ (ModuleCat.{u} R) ⟶ F} : ∀ k,
    (∀ i < k, x i (η.hom (1 : R)) = 1) → orderedProduct x k ((tensorPowUnit η k).hom (1 : R)) = 1
  | 0, _ => map_one (algebraMap R A)
  | k + 1, h => by
    have ih := orderedProduct_tensorPowUnit k fun i hi => h i (by omega)
    exact (congrArg₂ (· * ·) ih (h k (Nat.lt_succ_self k))).trans (one_mul 1)

/-- The ordered product of unital maps takes each factor to the values of its map. -/
theorem orderedProduct_factorIncl {η : 𝟙_ (ModuleCat.{u} R) ⟶ F} : ∀ k,
    (∀ i < k, x i (η.hom (1 : R)) = 1) → ∀ (i : Fin k) (a : F),
      orderedProduct x k ((AGS.factorIncl η k i).hom a) = x i a
  | 0, _, i => i.elim0
  | k + 1, h, i => by
    refine Fin.lastCases (fun a => ?_) (fun i a => ?_) i
    · have hu := orderedProduct_tensorPowUnit k fun i hi => h i (by omega)
      have e : AGS.factorIncl η (k + 1) (Fin.last k) = (λ_ F).inv ≫ tensorPowUnit η k ▷ F := by
        simp only [AGS.factorIncl, Fin.lastCases_last, tensorPow]
      rw [e]
      exact (congrArg (· * x k a) hu).trans (one_mul _)
    · have hi := orderedProduct_factorIncl k (fun i hi => h i (by omega)) i a
      have e : AGS.factorIncl η (k + 1) i.castSucc = (ρ_ F).inv ≫ (AGS.factorIncl η k i ⊗ₘ η) := by
        simp only [AGS.factorIncl, Fin.lastCases_castSucc, tensorPow]
      rw [e]
      exact (congrArg₂ (· * ·) hi (h k (Nat.lt_succ_self k))).trans (mul_one _)

/-- The tensor power is that of the underlying module, and the ordered product takes an elementary
tensor to the product of the values on its factors. -/
theorem exists_equiv_tensorPow : ∀ k,
    ∃ θ : (⨂[R] _ : Fin k, F) ≃ₗ[R] (tensorPow F k : ModuleCat R),
      ∀ (x : ℕ → F →ₗ[R] A) (f : Fin k → F),
        orderedProduct x k (θ (⨂ₜ[R] i, f i)) = (List.ofFn fun i => x i (f i)).prod
  | 0 => by
    let θ : (⨂[R] _ : Fin 0, F) ≃ₗ[R] R := PiTensorProduct.isEmptyEquiv (Fin 0)
    refine ⟨θ, fun x f => ?_⟩
    have h : θ (⨂ₜ[R] i, f i) = 1 := PiTensorProduct.isEmptyEquiv_apply_tprod (Fin 0) f
    exact (congrArg (algebraMap R A) h).trans (map_one _)
  | k + 1 => by
    obtain ⟨θ, hθ⟩ := exists_equiv_tensorPow k
    let θ' : (⨂[R] _ : Fin (k + 1), F) ≃ₗ[R] (tensorPow F k : ModuleCat R) ⊗[R] F :=
      PiTensorProduct.reindex R (fun _ => F) (finSumFinEquiv (m := k) (n := 1)).symm ≪≫ₗ
        (PiTensorProduct.tmulEquiv R F).symm ≪≫ₗ
          TensorProduct.congr θ (PiTensorProduct.subsingletonEquiv (0 : Fin 1))
    refine ⟨θ', fun x f => ?_⟩
    have h : θ' (⨂ₜ[R] i, f i) = θ (⨂ₜ[R] i, f (finSumFinEquiv (.inl i))) ⊗ₜ[R]
        f (finSumFinEquiv (.inr (0 : Fin 1))) := by
      simp only [θ', LinearEquiv.trans_apply, PiTensorProduct.reindex_tprod,
        PiTensorProduct.tmulEquiv_symm_apply, TensorProduct.congr_tmul,
        PiTensorProduct.subsingletonEquiv_apply_tprod, Equiv.symm_symm]
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
    exact (congrArg (orderedProduct x (k + 1)) h).trans
      (congrArg (· * x k (f (Fin.last k))) (hθ x fun i => f i.castSucc))

end Supplements.FockRosly
