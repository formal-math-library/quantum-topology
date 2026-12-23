import Canon.Other.Proofs.FiniteType.DrinfeldQuantization.Braided
import Canon.Other.Proofs.FiniteType.DrinfeldQuantization.Twist
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldQuantization.LinearSeries
import Mathlib.CategoryTheory.Monoidal.Transport
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp

/-!
# Braided monoidal pairs: actions in legs, necessary relations and twisting

An associator and an `R`-matrix making the topologically free modules braided monoidal are
invariant and satisfy the pentagon, and twisting by a symmetric normalised invariant series
commuting with `R` gives a new pair.
-/

open scoped TensorProduct
open CategoryTheory
attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Canon.FiniteType.BraidedPair

open Canon.FiniteType.EnvelopingPower Canon.FiniteType.TopologicallyFreeModule
open LinearSeries (ser ser_mul const_comp_const const_comp_const_assoc const_whisker)

universe u

section Series

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g] {n : ℕ}
  {A B : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]

theorem adjoin_leg :
    Algebra.adjoin k (Set.range fun p : Fin n × g ↦ leg (k := k) p.1 p.2) = ⊤ := by
  set S := Algebra.adjoin k (Set.range fun p : Fin n × g ↦ leg (k := k) p.1 p.2)
  have hm : ∀ i x, leg (k := k) i x ∈ S := fun i x ↦ Algebra.subset_adjoin ⟨(i, x), rfl⟩
  let α : Fin n → g →ₗ⁅k⁆ S := fun i ↦
    { toLinearMap := (leg i).toLinearMap.codRestrict (Subalgebra.toSubmodule S) (hm i)
      map_lie' := fun {x y} ↦ Subtype.ext ((leg i).map_lie x y) }
  have hc : ∀ i j, i ≠ j → ∀ x y, Commute (α i x) (α j y) := fun i j h x y ↦
    Subtype.ext (commute_leg h x y).eq
  let φ := lift α hc
  have hφ : S.val.comp φ = AlgHom.id k (EnvelopingPower k g n) :=
    PiTensorProduct.algHom_ext fun i ↦ UniversalEnvelopingAlgebra.hom_ext k <| LieHom.ext fun x ↦
      congrArg Subtype.val (lift_leg α hc i x)
  refine top_unique fun u _ ↦ ?_
  have h : S.val (φ u) = u := AlgHom.congr_fun hφ u
  exact h ▸ (φ u).2

theorem intertwine_of_legs {a : EnvelopingPower k g n →ₐ[k] PowerSeries (Module.End k A)}
    {b : EnvelopingPower k g n →ₐ[k] PowerSeries (Module.End k B)} (F : ℕ → A →ₗ[k] B)
    (h : ∀ i x, LinearSeries.comp (ser (a (leg i x))) F = LinearSeries.comp F (ser (b (leg i x))))
    (u : EnvelopingPower k g n) :
    LinearSeries.comp (ser (a u)) F = LinearSeries.comp F (ser (b u)) := by
  have hu : u ∈ Algebra.adjoin k (Set.range fun p : Fin n × g ↦ leg (k := k) p.1 p.2) := by
    rw [adjoin_leg]; trivial
  induction hu using Algebra.adjoin_induction with
  | mem _ hp => obtain ⟨⟨i, x⟩, rfl⟩ := hp; exact h i x
  | algebraMap r =>
    have hc : ∀ {C : Type _} [AddCommGroup C] [Module k C]
        (c : EnvelopingPower k g n →ₐ[k] PowerSeries (Module.End k C)),
        ser (c (algebraMap k _ r)) = LinearSeries.const (r • LinearMap.id) := fun c ↦ by
      funext N
      rw [ser, AlgHom.commutes, PowerSeries.algebraMap_apply, PowerSeries.coeff_C,
        LinearSeries.const]
      rfl
    rw [hc a, LinearSeries.const_comp]
    have : ser (b (algebraMap k _ r)) = LinearSeries.const (r • LinearMap.id) := by
      funext N
      rw [ser, AlgHom.commutes, PowerSeries.algebraMap_apply, PowerSeries.coeff_C,
        LinearSeries.const]
      rfl
    rw [this, LinearSeries.comp_const]
    funext N
    ext v
    simp
  | add u v _ _ hu hv =>
    have : ∀ {C : Type _} [AddCommGroup C] [Module k C]
        (c : EnvelopingPower k g n →ₐ[k] PowerSeries (Module.End k C)),
        ser (c (u + v)) = ser (c u) + ser (c v) := fun c ↦ funext fun N ↦ by simp [ser]
    rw [this a, LinearSeries.add_comp, hu, hv]
    have : ser (b (u + v)) = ser (b u) + ser (b v) := funext fun N ↦ by simp [ser]
    rw [this, LinearSeries.comp_add]
  | mul u v _ _ hu hv =>
    rw [map_mul, map_mul, ser_mul, ser_mul, LinearSeries.comp_assoc, hu, ← LinearSeries.comp_assoc,
      hv, LinearSeries.comp_assoc]

theorem actSeries_one (a : EnvelopingPower k g n →ₐ[k] PowerSeries (Module.End k A)) :
    actSeries a 1 = LinearSeries.const LinearMap.id := by
  funext N
  rw [actSeries, LinearSeries.const, Finset.sum_eq_single (0, N)]
  · simp [PowerSeries.coeff_one]
    rfl
  · intro p hp hne
    have : p.1 ≠ 0 := fun h ↦ hne (Prod.ext h (by simpa [h] using Finset.mem_antidiagonal.1 hp))
    simp [PowerSeries.coeff_one, this]
  · simp

theorem actSeries_C (a : EnvelopingPower k g n →ₐ[k] PowerSeries (Module.End k A))
    (c : EnvelopingPower k g n) : actSeries a (PowerSeries.C c) = ser (a c) := by
  funext N
  rw [actSeries, Finset.sum_eq_single (0, N)]
  · simp [ser]
  · intro p hp hne
    have : p.1 ≠ 0 := fun h ↦ hne (Prod.ext h (by simpa [h] using Finset.mem_antidiagonal.1 hp))
    simp [PowerSeries.coeff_C, this]
  · simp

theorem actSeries_mul (a : EnvelopingPower k g n →ₐ[k] PowerSeries (Module.End k A))
    (u v : PowerSeries (EnvelopingPower k g n)) :
    actSeries a (u * v) = LinearSeries.comp (actSeries a v) (actSeries a u) := by
  funext N
  simp only [actSeries, LinearSeries.comp, PowerSeries.coeff_mul, map_sum, map_mul,
    Finset.mul_sum, Finset.sum_mul, ← Module.End.mul_eq_comp, Finset.sum_sigma']
  apply Finset.sum_nbij'
    (fun ⟨_, ⟨⟨p, q⟩, ⟨i, j⟩⟩⟩ ↦ ⟨(p + i, q + j), ⟨(q, j), (p, i)⟩⟩)
    (fun ⟨_, ⟨⟨q, j⟩, ⟨p, i⟩⟩⟩ ↦ ⟨(p + q, i + j), ⟨(p, q), (i, j)⟩⟩) <;>
    aesop (add simp [add_assoc, add_left_comm, add_comm])

theorem actSeries_intertwine {a : EnvelopingPower k g n →ₐ[k] PowerSeries (Module.End k A)}
    {b : EnvelopingPower k g n →ₐ[k] PowerSeries (Module.End k B)} (F : ℕ → A →ₗ[k] B)
    (h : ∀ i x, LinearSeries.comp (ser (a (leg i x))) F = LinearSeries.comp F (ser (b (leg i x))))
    (u : PowerSeries (EnvelopingPower k g n)) :
    LinearSeries.comp (actSeries a u) F = LinearSeries.comp F (actSeries b u) := by
  funext N
  ext v
  have key := fun i j ↦ LinearMap.congr_fun
    (congrFun (intertwine_of_legs F h (PowerSeries.coeff i u)) j) v
  simp only [LinearSeries.comp, ser, LinearMap.sum_apply, LinearMap.comp_apply] at key
  simp only [LinearSeries.comp, actSeries, LinearMap.sum_apply, LinearMap.comp_apply, map_sum,
    Finset.sum_sigma']
  trans ∑ x ∈ (Finset.antidiagonal N).sigma fun p ↦ Finset.antidiagonal p.2,
    F x.2.1 (PowerSeries.coeff x.2.2 (a (PowerSeries.coeff x.1.1 u)) v)
  · apply Finset.sum_nbij' (fun ⟨⟨i, _⟩, ⟨p, q⟩⟩ ↦ ⟨(p, i + q), (i, q)⟩)
      (fun ⟨⟨p, _⟩, ⟨i, q⟩⟩ ↦ ⟨(i, p + q), (p, q)⟩) <;>
      aesop (add simp [add_assoc, add_left_comm, add_comm])
  · rw [Finset.sum_sigma]
    simp only [key]
    rw [Finset.sum_sigma']
    apply Finset.sum_nbij' (fun ⟨⟨i, _⟩, ⟨p, q⟩⟩ ↦ ⟨(i + p, q), (i, p)⟩)
      (fun ⟨⟨_, q⟩, ⟨i, p⟩⟩ ↦ ⟨(i, p + q), (p, q)⟩) <;>
      aesop (add simp [add_assoc, add_left_comm, add_comm])

theorem actSeries_intertwine_const {a : EnvelopingPower k g n →ₐ[k] PowerSeries (Module.End k A)}
    {b : EnvelopingPower k g n →ₐ[k] PowerSeries (Module.End k B)} (φ : A →ₗ[k] B)
    (h : ∀ i x N v, φ (ser (a (leg i x)) N v) = ser (b (leg i x)) N (φ v))
    (u : PowerSeries (EnvelopingPower k g n)) :
    LinearSeries.comp (actSeries a u) (LinearSeries.const φ) =
      LinearSeries.comp (LinearSeries.const φ) (actSeries b u) :=
  actSeries_intertwine _ (fun i x ↦ by
    rw [LinearSeries.comp_const, LinearSeries.const_comp]
    exact funext fun N ↦ LinearMap.ext (h i x N)) u

end Series

section Pair

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]
  (X Y Z : TopologicallyFreeModule k g) {X' Y' Z' : TopologicallyFreeModule k g}

theorem pairAction_leg (x : g) :
    pairAction X Y (leg 0 x) = actionFirst X Y x ∧
      pairAction X Y (leg 1 x) = actionSecond X Y x :=
  ⟨lift_leg _ _ 0 x, lift_leg _ _ 1 x⟩

theorem tripleAction_leg (x : g) :
    ser (tripleAction X Y Z (leg 0 x)) =
        (fun N ↦ ((X.actionSeries x N).rTensor Y.space).rTensor Z.space) ∧
      ser (tripleAction X Y Z (leg 1 x)) =
        (fun N ↦ ((Y.actionSeries x N).lTensor X.space).rTensor Z.space) ∧
      ser (tripleAction X Y Z (leg 2 x)) =
        fun N ↦ (Z.actionSeries x N).lTensor (X.space ⊗[k] Y.space) := by
  refine ⟨?_, ?_, ?_⟩ <;> funext N <;>
    · rw [ser, show tripleAction X Y Z = lift (tripleLegs X Y Z) _ from rfl, lift_leg]
      simp [tripleLegs, PowerSeries.mapAlgHom_apply, coeff_actionFirst, coeff_actionSecond]
      rfl

theorem ser_pairAction_leg (x : g) :
    ser (pairAction X Y (leg 0 x)) = (fun N ↦ (X.actionSeries x N).rTensor Y.space) ∧
      ser (pairAction X Y (leg 1 x)) = fun N ↦ (Y.actionSeries x N).lTensor X.space :=
  ⟨funext fun N ↦ by rw [ser, (pairAction_leg X Y x).1, coeff_actionFirst],
    funext fun N ↦ by rw [ser, (pairAction_leg X Y x).2, coeff_actionSecond]⟩

/-- The associativity isomorphism of modules. -/
def assocIso : tensor (tensor X Y) Z ≅ tensor X (tensor Y Z) :=
  isoOfLinearEquiv (TensorProduct.assoc k X.space Y.space Z.space) fun x N ↦ by
    exact TensorProduct.ext_threefold fun a b c ↦ by
      change TensorProduct.assoc k X.space Y.space Z.space
        ((X.actionSeries x N a ⊗ₜ b + a ⊗ₜ Y.actionSeries x N b) ⊗ₜ c +
          (a ⊗ₜ b) ⊗ₜ Z.actionSeries x N c) =
        X.actionSeries x N a ⊗ₜ (b ⊗ₜ c) +
          a ⊗ₜ (Y.actionSeries x N b ⊗ₜ c + b ⊗ₜ Z.actionSeries x N c)
      simp [TensorProduct.add_tmul, TensorProduct.tmul_add, add_assoc]

/-- The flip of modules. -/
def flipIso : tensor X Y ≅ tensor Y X :=
  isoOfLinearEquiv (TensorProduct.comm k X.space Y.space) fun x N ↦ by
    exact TensorProduct.ext' fun a b ↦ by
      change TensorProduct.comm k X.space Y.space
        (X.actionSeries x N a ⊗ₜ b + a ⊗ₜ Y.actionSeries x N b) =
        Y.actionSeries x N b ⊗ₜ a + b ⊗ₜ X.actionSeries x N a
      simp [add_comm]

variable (k g) in
/-- The monoidal category with the usual associativity. -/
@[implicit_reducible]
def monoidal : MonoidalCategory (TopologicallyFreeModule k g) :=
  { tensorStruct (assocIso (k := k) (g := g)) with
    tensorHom_def := fun _ _ ↦ rfl
    id_tensorHom_id := fun X Y ↦ hom_ext <| by
      change LinearSeries.comp (fun N ↦ (LinearSeries.const LinearMap.id N).rTensor Y.space)
        (fun N ↦ (LinearSeries.const LinearMap.id N).lTensor X.space) =
          LinearSeries.const LinearMap.id
      funext N
      simp only [LinearSeries.comp, LinearSeries.const]
      rw [Finset.sum_eq_single (0, N)]
      · rcases eq_or_ne N 0 with rfl | hN
        · simp
        · simp [hN]
      · intro p hp hne
        have : p.1 ≠ 0 := fun h ↦ hne (Prod.ext h (by simpa [h] using Finset.mem_antidiagonal.1 hp))
        simp [this]
      · simp
    tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ ↦ hom_ext <| by
      change LinearSeries.comp (LinearSeries.comp (fun N ↦ (f₁.series N).rTensor _)
          (fun N ↦ (f₂.series N).lTensor _))
          (LinearSeries.comp (fun N ↦ (g₁.series N).rTensor _) (fun N ↦ (g₂.series N).lTensor _)) =
        LinearSeries.comp (fun N ↦ (LinearSeries.comp f₁.series g₁.series N).rTensor _)
          (fun N ↦ (LinearSeries.comp f₂.series g₂.series N).lTensor _)
      rw [← LinearSeries.comp_rTensor, ← LinearSeries.comp_lTensor]
      simp only [LinearSeries.comp_assoc]
      rw [← LinearSeries.comp_assoc (fun N ↦ (f₂.series N).lTensor _)
          (fun N ↦ (g₁.series N).rTensor _),
        LinearSeries.comp_lTensor_rTensor, LinearSeries.comp_assoc]
    whiskerLeft_id := fun X Y ↦ hom_ext <| funext fun N ↦ by
      change (LinearSeries.const LinearMap.id N).lTensor X.space =
        LinearSeries.const LinearMap.id N
      simp only [LinearSeries.const]
      split_ifs <;> simp
    id_whiskerRight := fun X Y ↦ hom_ext <| funext fun N ↦ by
      change (LinearSeries.const LinearMap.id N).rTensor Y.space =
        LinearSeries.const LinearMap.id N
      simp only [LinearSeries.const]
      split_ifs <;> simp
    associator_naturality := fun {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ ↦ hom_ext <| by
      change LinearSeries.comp (LinearSeries.comp
          (fun N ↦ (LinearSeries.comp (fun M ↦ (f₁.series M).rTensor X₂.space)
            (fun M ↦ (f₂.series M).lTensor Y₁.space) N).rTensor X₃.space)
          (fun N ↦ (f₃.series N).lTensor (Y₁.space ⊗[k] Y₂.space)))
          (LinearSeries.const (TensorProduct.assoc k Y₁.space Y₂.space Y₃.space).toLinearMap) =
        LinearSeries.comp
          (LinearSeries.const (TensorProduct.assoc k X₁.space X₂.space X₃.space).toLinearMap)
          (LinearSeries.comp (fun N ↦ (f₁.series N).rTensor (X₂.space ⊗[k] X₃.space))
            (fun N ↦ (LinearSeries.comp (fun M ↦ (f₂.series M).rTensor X₃.space)
              (fun M ↦ (f₃.series M).lTensor Y₂.space) N).lTensor Y₁.space))
      rw [← LinearSeries.comp_rTensor, ← LinearSeries.comp_lTensor]
      simp only [LinearSeries.comp_assoc]
      have e₁ : LinearSeries.comp (fun N ↦ (f₃.series N).lTensor (Y₁.space ⊗[k] Y₂.space))
          (LinearSeries.const (TensorProduct.assoc k Y₁.space Y₂.space Y₃.space).toLinearMap) =
          LinearSeries.comp
            (LinearSeries.const (TensorProduct.assoc k Y₁.space Y₂.space X₃.space).toLinearMap)
            (fun N ↦ ((f₃.series N).lTensor Y₂.space).lTensor Y₁.space) := by
        rw [LinearSeries.comp_const, LinearSeries.const_comp]
        exact funext fun N ↦ TensorProduct.ext_threefold fun a b c ↦ rfl
      have e₂ : LinearSeries.comp
            (fun N ↦ ((f₂.series N).lTensor Y₁.space).rTensor X₃.space)
            (LinearSeries.const (TensorProduct.assoc k Y₁.space Y₂.space X₃.space).toLinearMap) =
          LinearSeries.comp
            (LinearSeries.const (TensorProduct.assoc k Y₁.space X₂.space X₃.space).toLinearMap)
            (fun N ↦ ((f₂.series N).rTensor X₃.space).lTensor Y₁.space) := by
        rw [LinearSeries.comp_const, LinearSeries.const_comp]
        exact funext fun N ↦ TensorProduct.ext_threefold fun a b c ↦ rfl
      have e₃ : LinearSeries.comp
            (fun N ↦ ((f₁.series N).rTensor X₂.space).rTensor X₃.space)
            (LinearSeries.const (TensorProduct.assoc k Y₁.space X₂.space X₃.space).toLinearMap) =
          LinearSeries.comp
            (LinearSeries.const (TensorProduct.assoc k X₁.space X₂.space X₃.space).toLinearMap)
            (fun N ↦ (f₁.series N).rTensor (X₂.space ⊗[k] X₃.space)) := by
        rw [LinearSeries.comp_const, LinearSeries.const_comp]
        exact funext fun N ↦ TensorProduct.ext_threefold fun a b c ↦ rfl
      rw [e₁, ← LinearSeries.comp_assoc (fun N ↦ ((f₂.series N).lTensor Y₁.space).rTensor X₃.space),
        e₂, LinearSeries.comp_assoc, ← LinearSeries.comp_assoc
          (fun N ↦ ((f₁.series N).rTensor X₂.space).rTensor X₃.space), e₃,
        LinearSeries.comp_assoc]
    leftUnitor_naturality := fun {X Y} f ↦ hom_ext <| by
      change LinearSeries.comp (fun N ↦ (f.series N).lTensor k)
          (LinearSeries.const (TensorProduct.lid k Y.space).toLinearMap) =
        LinearSeries.comp (LinearSeries.const (TensorProduct.lid k X.space).toLinearMap) f.series
      rw [LinearSeries.comp_const, LinearSeries.const_comp]
      exact funext fun N ↦ TensorProduct.ext' fun a b ↦ by simp
    rightUnitor_naturality := fun {X Y} f ↦ hom_ext <| by
      change LinearSeries.comp (fun N ↦ (f.series N).rTensor k)
          (LinearSeries.const (TensorProduct.rid k Y.space).toLinearMap) =
        LinearSeries.comp (LinearSeries.const (TensorProduct.rid k X.space).toLinearMap) f.series
      rw [LinearSeries.comp_const, LinearSeries.const_comp]
      exact funext fun N ↦ TensorProduct.ext' fun a b ↦ by simp
    pentagon := fun W X Y Z ↦ hom_ext <| by
      change LinearSeries.comp (A := ((W.space ⊗[k] X.space) ⊗[k] Y.space) ⊗[k] Z.space)
          (B := (W.space ⊗[k] (X.space ⊗[k] Y.space)) ⊗[k] Z.space) (fun N ↦ (LinearSeries.const
          (TensorProduct.assoc k W.space X.space Y.space).toLinearMap N).rTensor Z.space)
          (LinearSeries.comp (LinearSeries.const
            (TensorProduct.assoc k W.space (X.space ⊗[k] Y.space) Z.space).toLinearMap)
            (fun N ↦ (LinearSeries.const
              (TensorProduct.assoc k X.space Y.space Z.space).toLinearMap N).lTensor W.space)) =
        LinearSeries.comp (A := ((W.space ⊗[k] X.space) ⊗[k] Y.space) ⊗[k] Z.space)
          (B := (W.space ⊗[k] X.space) ⊗[k] (Y.space ⊗[k] Z.space)) (LinearSeries.const
            (TensorProduct.assoc k (W.space ⊗[k] X.space) Y.space Z.space).toLinearMap)
          (LinearSeries.const
            (TensorProduct.assoc k W.space X.space (Y.space ⊗[k] Z.space)).toLinearMap)
      rw [LinearSeries.const_comp]
      funext N
      simp only [LinearSeries.comp, LinearSeries.const]
      rw [Finset.sum_eq_single (N, 0), Finset.sum_eq_single (N, 0)]
      · rcases eq_or_ne N 0 with rfl | hN
        · simp only [if_true]
          exact TensorProduct.ext_fourfold fun a b c d ↦ rfl
        · simp [hN]
      all_goals first
        | (intro p hp hne
           have : p.2 ≠ 0 := fun h ↦
             hne (Prod.ext (by simpa [h] using Finset.mem_antidiagonal.1 hp) h)
           simp [this])
        | simp
    triangle := fun X Y ↦ hom_ext <| by
      change LinearSeries.comp
          (LinearSeries.const (TensorProduct.assoc k X.space k Y.space).toLinearMap)
          (fun N ↦ (LinearSeries.const (TensorProduct.lid k Y.space).toLinearMap N).lTensor
            X.space) =
        fun N ↦ (LinearSeries.const (TensorProduct.rid k X.space).toLinearMap N).rTensor Y.space
      rw [LinearSeries.const_comp]
      funext N
      simp only [LinearSeries.const]
      split_ifs
      · exact TensorProduct.ext_threefold fun a r b ↦ by simp [TensorProduct.smul_tmul]
      · simp }

theorem pairAction_tensor_right (u : PowerSeries (EnvelopingPower k g 2)) :
    LinearSeries.comp (B := X.space ⊗[k] (tensor Y Z).space)
        (LinearSeries.const (TensorProduct.assoc k X.space Y.space Z.space).toLinearMap)
        (actSeries (B := Module.End k (X.space ⊗[k] (tensor Y Z).space))
          (pairAction X (tensor Y Z)) u) =
      LinearSeries.comp
        (actSeries (tripleAction X Y Z)
          (PowerSeries.map (legMap ![some 0, some 1, some 1]).toRingHom u))
        (LinearSeries.const (TensorProduct.assoc k X.space Y.space Z.space).toLinearMap) := by
  refine ((actSeries_intertwine_const
    (a := (tripleAction X Y Z).comp (legMap ![some 0, some 1, some 1]))
    (b := pairAction X (tensor Y Z)) (TensorProduct.assoc k X.space Y.space Z.space).toLinearMap
    (fun i x N ↦ LinearMap.congr_fun (TensorProduct.ext_threefold
      (g := (TensorProduct.assoc k X.space Y.space Z.space).toLinearMap.comp
        (ser ((tripleAction X Y Z).comp (legMap ![some 0, some 1, some 1]) (leg i x)) N))
      (h := (ser (pairAction X (tensor Y Z) (leg i x)) N).comp
        (TensorProduct.assoc k X.space Y.space Z.space).toLinearMap) fun a b c ↦ ?_)) u).symm.trans
    rfl)
  fin_cases i
  · have h₁ : ser ((tripleAction X Y Z).comp (legMap ![some 0, some 1, some 1])
        (leg (0 : Fin 2) x)) N
        ((a ⊗ₜ b) ⊗ₜ c) = (X.actionSeries x N a ⊗ₜ b) ⊗ₜ c := by
      simp [legMap, legFibre_apply, Finset.sum_filter, Fin.sum_univ_three,
        congrFun (tripleAction_leg X Y Z x).1 N]
    exact (congrArg (TensorProduct.assoc k X.space Y.space Z.space) h₁).trans (LinearMap.congr_fun
      (congrFun (ser_pairAction_leg X (tensor Y Z) x).1 N) (a ⊗ₜ (b ⊗ₜ c))).symm
  · have h₁ : ser ((tripleAction X Y Z).comp (legMap ![some 0, some 1, some 1])
        (leg (1 : Fin 2) x)) N
        ((a ⊗ₜ b) ⊗ₜ c) =
          (a ⊗ₜ Y.actionSeries x N b) ⊗ₜ c + (a ⊗ₜ b) ⊗ₜ Z.actionSeries x N c := by
      simp [legMap, legFibre_apply, Finset.sum_filter, Fin.sum_univ_three, ser, map_add]
      rw [show PowerSeries.coeff N (tripleAction X Y Z (leg 1 x)) = _ from
          congrFun (tripleAction_leg X Y Z x).2.1 N,
        show PowerSeries.coeff N (tripleAction X Y Z (leg 2 x)) = _ from
          congrFun (tripleAction_leg X Y Z x).2.2 N]
      rfl
    have h₂ : (tensor Y Z).actionSeries x N (b ⊗ₜ[k] c) =
        Y.actionSeries x N b ⊗ₜ c + b ⊗ₜ Z.actionSeries x N c :=
      LinearMap.congr_fun (congrFun (actionSeries_tensor Y Z x) N) (b ⊗ₜ c)
    refine ((congrArg (TensorProduct.assoc k X.space Y.space Z.space) h₁).trans
      (by simp [TensorProduct.tmul_add] : _ = a ⊗ₜ[k] (Y.actionSeries x N b ⊗ₜ c +
        b ⊗ₜ Z.actionSeries x N c))).trans ?_
    exact (congrArg (fun w : (tensor Y Z).space ↦ a ⊗ₜ[k] w) h₂.symm).trans (LinearMap.congr_fun
      (congrFun (ser_pairAction_leg X (tensor Y Z) x).2 N) (a ⊗ₜ (b ⊗ₜ c))).symm

theorem actSeries_mapAlgHom {A B : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B]
    [Module k B] {n : ℕ} (a : EnvelopingPower k g n →ₐ[k] PowerSeries (Module.End k A))
    (h : Module.End k A →ₐ[k] Module.End k B) (u : PowerSeries (EnvelopingPower k g n)) (N : ℕ) :
    actSeries ((PowerSeries.mapAlgHom h).comp a) u N = h (actSeries a u N) := by
  simp [actSeries, PowerSeries.mapAlgHom_apply, map_sum]

theorem actSeries_legMap {A : Type*} [AddCommGroup A] [Module k A] {m n : ℕ}
    (a : EnvelopingPower k g n →ₐ[k] PowerSeries (Module.End k A)) (f : Fin n → Option (Fin m))
    (u : PowerSeries (EnvelopingPower k g m)) :
    actSeries (a.comp (legMap f)) u = actSeries a (PowerSeries.map (legMap f).toRingHom u) :=
  rfl

theorem algHom_ext {n : ℕ} {B : Type*} [Ring B] [Algebra k B]
    {φ ψ : EnvelopingPower k g n →ₐ[k] B} (h : ∀ i x, φ (leg i x) = ψ (leg i x)) : φ = ψ :=
  PiTensorProduct.algHom_ext fun i ↦ UniversalEnvelopingAlgebra.hom_ext k
    (LieHom.ext fun x ↦ h i x)

theorem pairAction_tensor_left (u : PowerSeries (EnvelopingPower k g 2)) :
    actSeries (pairAction (tensor X Y) Z) u =
      actSeries (tripleAction X Y Z)
        (PowerSeries.map (legMap ![some 0, some 0, some 1]).toRingHom u) := by
  rw [← actSeries_legMap]
  refine congrArg (actSeries · u) (algHom_ext (n := 2) fun i x ↦ PowerSeries.ext fun N ↦ ?_)
  fin_cases i
  · have h₁ : ser (tripleAction X Y Z (legMap ![some 0, some 0, some 1] (leg (0 : Fin 2) x))) N =
        ((X.actionSeries x N).rTensor Y.space + (Y.actionSeries x N).lTensor X.space).rTensor
          Z.space := by
      simp [legMap, legFibre_apply, Finset.sum_filter, Fin.sum_univ_three, ser, map_add,
        LinearMap.rTensor_add,
        show PowerSeries.coeff N (tripleAction X Y Z (leg 0 x)) = _ from
          congrFun (tripleAction_leg X Y Z x).1 N,
        show PowerSeries.coeff N (tripleAction X Y Z (leg 1 x)) = _ from
          congrFun (tripleAction_leg X Y Z x).2.1 N]
    refine ((congrFun (ser_pairAction_leg (tensor X Y) Z x).1 N).trans ?_).trans h₁.symm
    exact congrArg (LinearMap.rTensor Z.space) (congrFun (actionSeries_tensor X Y x) N)
  · have h₁ : ser (tripleAction X Y Z (legMap ![some 0, some 0, some 1] (leg (1 : Fin 2) x))) N =
        (Z.actionSeries x N).lTensor (X.space ⊗[k] Y.space) := by
      simp [legMap, legFibre_apply, Finset.sum_filter, Fin.sum_univ_three, ser,
        show PowerSeries.coeff N (tripleAction X Y Z (leg 2 x)) = _ from
          congrFun (tripleAction_leg X Y Z x).2.2 N]
    exact (congrFun (ser_pairAction_leg (tensor X Y) Z x).2 N).trans h₁.symm

theorem pairAction_whiskerRight (u : PowerSeries (EnvelopingPower k g 2)) :
    (fun N ↦ (actSeries (pairAction X Y) u N).rTensor Z.space) =
      actSeries (tripleAction X Y Z)
        (PowerSeries.map (legMap ![some 0, some 1, none]).toRingHom u) := by
  rw [← actSeries_legMap]
  have h : (PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k (X.space ⊗[k] Y.space) Z.space)).comp
      (pairAction X Y) = (tripleAction X Y Z).comp (legMap ![some 0, some 1, none]) :=
    algHom_ext (n := 2) (B := PowerSeries (Module.End k ((X.space ⊗[k] Y.space) ⊗[k] Z.space)))
      fun i x ↦ PowerSeries.ext fun N ↦ by
      fin_cases i
      · simp [legMap, legFibre_apply, Finset.sum_filter, Fin.sum_univ_three,
          PowerSeries.mapAlgHom_apply, (pairAction_leg X Y x).1, coeff_actionFirst]
        exact (congrFun (tripleAction_leg X Y Z x).1 N).symm
      · simp [legMap, legFibre_apply, Finset.sum_filter, Fin.sum_univ_three,
          PowerSeries.mapAlgHom_apply, (pairAction_leg X Y x).2, coeff_actionSecond]
        exact (congrFun (tripleAction_leg X Y Z x).2.1 N).symm
  rw [← h]
  funext N
  rw [actSeries_mapAlgHom]
  rfl

theorem pairAction_first (u : PowerSeries (EnvelopingPower k g 2)) :
    LinearSeries.comp
        (actSeries (tripleAction X Y Z)
          (PowerSeries.map (legMap ![none, some 0, some 1]).toRingHom u))
        (LinearSeries.const (TensorProduct.assoc k X.space Y.space Z.space).toLinearMap) =
      LinearSeries.comp
        (LinearSeries.const (TensorProduct.assoc k X.space Y.space Z.space).toLinearMap)
        (fun N ↦ (actSeries (pairAction Y Z) u N).lTensor X.space) := by
  rw [← actSeries_legMap, show (fun N ↦ (actSeries (pairAction Y Z) u N).lTensor X.space) =
      actSeries ((PowerSeries.mapAlgHom
        (Module.End.lTensorAlgHom k (Y.space ⊗[k] Z.space) X.space)).comp (pairAction Y Z)) u from
    funext fun N ↦ (actSeries_mapAlgHom (pairAction Y Z)
      (Module.End.lTensorAlgHom k (Y.space ⊗[k] Z.space) X.space) u N).symm]
  refine actSeries_intertwine_const _ (fun i x N ↦ LinearMap.congr_fun
    (TensorProduct.ext_threefold (g := (TensorProduct.assoc k X.space Y.space Z.space).toLinearMap
      ∘ₗ ser ((tripleAction X Y Z).comp (legMap ![none, some 0, some 1]) (leg i x)) N)
      (h := ser (((PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k (Y.space ⊗[k] Z.space)
        X.space)).comp (pairAction Y Z)) (leg i x)) N ∘ₗ
        (TensorProduct.assoc k X.space Y.space Z.space).toLinearMap) fun a b c ↦ ?_)) u
  fin_cases i
  · simp [legMap, legFibre_apply, Finset.sum_filter, Fin.sum_univ_three, ser,
      PowerSeries.mapAlgHom_apply, (pairAction_leg Y Z x).1, coeff_actionFirst,
      show PowerSeries.coeff N (tripleAction X Y Z (leg 1 x)) = _ from
        congrFun (tripleAction_leg X Y Z x).2.1 N]
    rfl
  · simp [legMap, legFibre_apply, Finset.sum_filter, Fin.sum_univ_three, ser,
      PowerSeries.mapAlgHom_apply, (pairAction_leg Y Z x).2, coeff_actionSecond,
      show PowerSeries.coeff N (tripleAction X Y Z (leg 2 x)) = _ from
        congrFun (tripleAction_leg X Y Z x).2.2 N]
    rfl

/-- `(U ⊗ V) ⊗ W → V ⊗ (U ⊗ W)`. -/
def moveFirst : (X.space ⊗[k] Y.space) ⊗[k] Z.space →ₗ[k] Y.space ⊗[k] (X.space ⊗[k] Z.space) :=
  (TensorProduct.assoc k Y.space X.space Z.space).toLinearMap ∘ₗ
    (TensorProduct.comm k X.space Y.space).toLinearMap.rTensor Z.space

/-- `(U ⊗ V) ⊗ W → (U ⊗ W) ⊗ V`. -/
def moveLast : (X.space ⊗[k] Y.space) ⊗[k] Z.space →ₗ[k] (X.space ⊗[k] Z.space) ⊗[k] Y.space :=
  (TensorProduct.assoc k X.space Z.space Y.space).symm.toLinearMap ∘ₗ
    (TensorProduct.comm k Y.space Z.space).toLinearMap.lTensor X.space ∘ₗ
      (TensorProduct.assoc k X.space Y.space Z.space).toLinearMap

theorem pairAction_outer (u : PowerSeries (EnvelopingPower k g 2)) :
    LinearSeries.comp
        (actSeries (tripleAction X Y Z)
          (PowerSeries.map (legMap ![some 0, none, some 1]).toRingHom u))
        (LinearSeries.const (moveFirst X Y Z)) =
      LinearSeries.comp (LinearSeries.const (moveFirst X Y Z))
        (fun N ↦ (actSeries (pairAction X Z) u N).lTensor Y.space) ∧
    LinearSeries.comp
        (actSeries (tripleAction X Y Z)
          (PowerSeries.map (legMap ![some 0, none, some 1]).toRingHom u))
        (LinearSeries.const (moveLast X Y Z)) =
      LinearSeries.comp (LinearSeries.const (moveLast X Y Z))
        (fun N ↦ (actSeries (pairAction X Z) u N).rTensor Y.space) := by
  constructor
  · rw [← actSeries_legMap, show (fun N ↦ (actSeries (pairAction X Z) u N).lTensor Y.space) =
        actSeries ((PowerSeries.mapAlgHom
          (Module.End.lTensorAlgHom k (X.space ⊗[k] Z.space) Y.space)).comp (pairAction X Z)) u from
      funext fun N ↦ (actSeries_mapAlgHom (pairAction X Z)
        (Module.End.lTensorAlgHom k (X.space ⊗[k] Z.space) Y.space) u N).symm]
    refine actSeries_intertwine_const _ (fun i x N ↦ LinearMap.congr_fun
      (TensorProduct.ext_threefold (g := moveFirst X Y Z
        ∘ₗ ser ((tripleAction X Y Z).comp (legMap ![some 0, none, some 1]) (leg i x)) N)
        (h := ser (((PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k (X.space ⊗[k] Z.space)
          Y.space)).comp (pairAction X Z)) (leg i x)) N ∘ₗ moveFirst X Y Z) fun a b c ↦ ?_)) u
    fin_cases i
    · simp [legMap, legFibre_apply, Finset.sum_filter, Fin.sum_univ_three, ser,
        PowerSeries.mapAlgHom_apply, (pairAction_leg X Z x).1, coeff_actionFirst,
        show PowerSeries.coeff N (tripleAction X Y Z (leg 0 x)) = _ from
          congrFun (tripleAction_leg X Y Z x).1 N]
      rfl
    · simp [legMap, legFibre_apply, Finset.sum_filter, Fin.sum_univ_three, ser,
        PowerSeries.mapAlgHom_apply, (pairAction_leg X Z x).2, coeff_actionSecond,
        show PowerSeries.coeff N (tripleAction X Y Z (leg 2 x)) = _ from
          congrFun (tripleAction_leg X Y Z x).2.2 N]
      rfl
  · rw [← actSeries_legMap, show (fun N ↦ (actSeries (pairAction X Z) u N).rTensor Y.space) =
        actSeries ((PowerSeries.mapAlgHom
          (Module.End.rTensorAlgHom k (X.space ⊗[k] Z.space) Y.space)).comp (pairAction X Z)) u from
      funext fun N ↦ (actSeries_mapAlgHom (pairAction X Z)
        (Module.End.rTensorAlgHom k (X.space ⊗[k] Z.space) Y.space) u N).symm]
    refine actSeries_intertwine_const _ (fun i x N ↦ LinearMap.congr_fun
      (TensorProduct.ext_threefold (g := moveLast X Y Z
        ∘ₗ ser ((tripleAction X Y Z).comp (legMap ![some 0, none, some 1]) (leg i x)) N)
        (h := ser (((PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k (X.space ⊗[k] Z.space)
          Y.space)).comp (pairAction X Z)) (leg i x)) N ∘ₗ moveLast X Y Z) fun a b c ↦ ?_)) u
    fin_cases i
    · simp [legMap, legFibre_apply, Finset.sum_filter, Fin.sum_univ_three, ser,
        PowerSeries.mapAlgHom_apply, (pairAction_leg X Z x).1, coeff_actionFirst,
        show PowerSeries.coeff N (tripleAction X Y Z (leg 0 x)) = _ from
          congrFun (tripleAction_leg X Y Z x).1 N]
      rfl
    · simp [legMap, legFibre_apply, Finset.sum_filter, Fin.sum_univ_three, ser,
        PowerSeries.mapAlgHom_apply, (pairAction_leg X Z x).2, coeff_actionSecond,
        show PowerSeries.coeff N (tripleAction X Y Z (leg 2 x)) = _ from
          congrFun (tripleAction_leg X Y Z x).2.2 N]
      rfl

theorem pairAction_natural_left (f : X ⟶ X') (u : PowerSeries (EnvelopingPower k g 2)) :
    LinearSeries.comp (actSeries (pairAction X Z) u) (fun N ↦ (f.series N).rTensor Z.space) =
      LinearSeries.comp (fun N ↦ (f.series N).rTensor Z.space)
        (actSeries (pairAction X' Z) u) := by
  refine actSeries_intertwine _ (fun i x ↦ ?_) u
  fin_cases i
  · simp only [Fin.zero_eta, (ser_pairAction_leg _ _ x).1, LinearSeries.comp_rTensor,
      show LinearSeries.comp (X.actionSeries x) f.series = _ from f.comm x]
  · simp only [Fin.mk_one, (ser_pairAction_leg _ _ x).2]
    exact LinearSeries.comp_lTensor_rTensor f.series (Z.actionSeries x)

theorem pairAction_natural_right (f : Y ⟶ Y') (u : PowerSeries (EnvelopingPower k g 2)) :
    LinearSeries.comp (actSeries (pairAction X Y) u) (fun N ↦ (f.series N).lTensor X.space) =
      LinearSeries.comp (fun N ↦ (f.series N).lTensor X.space)
        (actSeries (pairAction X Y') u) := by
  refine actSeries_intertwine _ (fun i x ↦ ?_) u
  fin_cases i
  · simp only [Fin.zero_eta, (ser_pairAction_leg _ _ x).1]
    exact (LinearSeries.comp_lTensor_rTensor (X.actionSeries x) f.series).symm
  · simp only [Fin.mk_one, (ser_pairAction_leg _ _ x).2, LinearSeries.comp_lTensor,
      show LinearSeries.comp (Y.actionSeries x) f.series = _ from f.comm x]

theorem actionSeries_tensor_eq (x : g) :
    (tensor X Y).actionSeries x =
      actSeries (pairAction X Y) (PowerSeries.C (∑ i, leg i x)) := by
  rw [actSeries_C, Fin.sum_univ_two]
  funext N
  rw [ser, map_add, map_add, (pairAction_leg X Y x).1, (pairAction_leg X Y x).2]
  exact map_add (PowerSeries.coeff N) _ _

theorem commute_C_of_invariant {n : ℕ} {R : PowerSeries (EnvelopingPower k g n)}
    (h : ∀ i, IsInvariant (PowerSeries.coeff i R)) (x : g) :
    Commute (PowerSeries.C (∑ i, leg (k := k) i x)) R :=
  PowerSeries.ext fun N ↦ by
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C]; exact h N x

/-- The automorphism of a module given by an invertible invariant series, for an action of
`U(g)^{⊗n}` which restricts along the diagonal to the action of `g`. -/
def invariantIso {n : ℕ} (P : TopologicallyFreeModule k g)
    (a : EnvelopingPower k g n →ₐ[k] PowerSeries (Module.End k P.space))
    (ha : ∀ x, P.actionSeries x = actSeries a (PowerSeries.C (∑ i, leg i x)))
    (R : (PowerSeries (EnvelopingPower k g n))ˣ)
    (h : ∀ i, IsInvariant (PowerSeries.coeff i R.val)) : P ≅ P where
  hom := ⟨actSeries a R.val, fun x ↦ by
    rw [ha]
    exact ((actSeries_mul _ _ _).symm.trans
      (congrArg (actSeries _) (commute_C_of_invariant h x).eq.symm)).trans (actSeries_mul _ _ _)⟩
  inv := ⟨actSeries a (R⁻¹).val, fun x ↦ by
    rw [ha]
    exact ((actSeries_mul _ _ _).symm.trans (congrArg (actSeries _)
      (commute_C_of_invariant h x).units_inv_right.eq.symm)).trans (actSeries_mul _ _ _)⟩
  hom_inv_id := hom_ext (((actSeries_mul a _ _).symm.trans
    (congrArg (actSeries _) R.inv_mul)).trans (actSeries_one _))
  inv_hom_id := hom_ext (((actSeries_mul a _ _).symm.trans
    (congrArg (actSeries _) R.mul_inv)).trans (actSeries_one _))

/-- The action of an invertible invariant series on a tensor product. -/
def pairIso (R : (PowerSeries (EnvelopingPower k g 2))ˣ)
    (h : ∀ i, IsInvariant (PowerSeries.coeff i R.val)) : tensor X Y ≅ tensor X Y :=
  invariantIso _ (pairAction X Y) (actionSeries_tensor_eq X Y) R h

/-- The action of `R` on `U ⊗ (V ⊗ W)` for the two factors `U` and `V ⊗ W`. -/
def pairRight (u : PowerSeries (EnvelopingPower k g 2)) :
    ℕ → Module.End k (X.space ⊗[k] (Y.space ⊗[k] Z.space)) := fun N ↦
  (actSeries (B := Module.End k (X.space ⊗[k] (tensor Y Z).space))
    (pairAction X (tensor Y Z)) u N :)

/-- The action of `R` on `(U ⊗ V) ⊗ W` for the two factors `U ⊗ V` and `W`. -/
def pairLeft (u : PowerSeries (EnvelopingPower k g 2)) :
    ℕ → Module.End k ((X.space ⊗[k] Y.space) ⊗[k] Z.space) := fun N ↦
  (actSeries (B := Module.End k ((tensor X Y).space ⊗[k] Z.space))
    (pairAction (tensor X Y) Z) u N :)

theorem pairRight_eq (u : PowerSeries (EnvelopingPower k g 2)) :
    LinearSeries.comp
        (LinearSeries.const (TensorProduct.assoc k X.space Y.space Z.space).toLinearMap)
        (pairRight X Y Z u) =
      LinearSeries.comp
        (actSeries (tripleAction X Y Z)
          (PowerSeries.map (legMap ![some 0, some 1, some 1]).toRingHom u))
        (LinearSeries.const (TensorProduct.assoc k X.space Y.space Z.space).toLinearMap) :=
  pairAction_tensor_right X Y Z u

theorem pairLeft_eq (u : PowerSeries (EnvelopingPower k g 2)) :
    pairLeft X Y Z u = actSeries (tripleAction X Y Z)
      (PowerSeries.map (legMap ![some 0, some 0, some 1]).toRingHom u) :=
  pairAction_tensor_left X Y Z u

end Pair

section HalfExp

variable {k : Type u} [CommRing k] [Algebra ℚ k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-- The exponential series of an element. -/
def expOf {B : Type*} [Ring B] [Algebra k B] (a : B) : PowerSeries B :=
  PowerSeries.mk fun m ↦ algebraMap ℚ k (((1 : ℚ) / 2) ^ m / m.factorial) • a ^ m

theorem expOf_add {B : Type*} [Ring B] [Algebra k B] {a b : B} (h : Commute a b) :
    (expOf (k := k) (a + b)) = expOf (k := k) a * expOf (k := k) b := by
  refine PowerSeries.ext fun m ↦ ?_
  simp only [expOf, PowerSeries.coeff_mk, PowerSeries.coeff_mul, h.add_pow', Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  subst hp
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← map_mul, ← Nat.cast_smul_eq_nsmul k, smul_smul,
    ← map_natCast (algebraMap ℚ k), ← map_mul]
  congr 2
  have hc : (((p.1 + p.2).choose p.1 : ℕ) : ℚ) * p.1.factorial * p.2.factorial =
      (p.1 + p.2).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right p.1 p.2)
    rw [Nat.add_sub_cancel_left] at this
    exact_mod_cast this
  rw [← hc, pow_add]
  have := (Nat.choose_pos (Nat.le_add_right p.1 p.2)).ne'
  field_simp

theorem map_halfExp {n : ℕ} (f : Fin n → Option (Fin 2)) (t : g ⊗[k] g) :
    PowerSeries.map (legMap f).toRingHom (halfExp t) =
      expOf (k := k) (legMap f (placeTwo 0 1 t)) :=
  PowerSeries.ext fun m ↦ by
    simp only [halfExp, expOf, PowerSeries.coeff_map, PowerSeries.coeff_mk, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, map_smul, map_pow]

omit [Algebra ℚ k] in
theorem legMap_placeTwo (t : g ⊗[k] g) :
    legMap ![some (0 : Fin 2), some 1, some 1] (placeTwo 0 1 t) =
        placeTwo 0 2 t + placeTwo 0 1 t ∧
      legMap ![some (0 : Fin 2), some 0, some 1] (placeTwo 0 1 t) =
        placeTwo 0 2 t + placeTwo 1 2 t ∧
      legMap ![some (0 : Fin 2), none, some 1] (placeTwo 0 1 t) = placeTwo 0 2 t ∧
      legMap ![some (0 : Fin 2), some 1, none] (placeTwo 0 1 t) = placeTwo 0 1 t ∧
      legMap ![none, some (0 : Fin 2), some 1] (placeTwo 0 1 t) = placeTwo 1 2 t := by
  induction t with
  | zero => simp
  | add a b ha hb =>
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := ha
    obtain ⟨h₁', h₂', h₃', h₄', h₅'⟩ := hb
    simp only [map_add, h₁, h₂, h₃, h₄, h₅, h₁', h₂', h₃', h₄', h₅', and_self, and_true]
    constructor <;> abel
  | tmul x y =>
    simp [legMap, legFibre_apply, Finset.sum_filter, Fin.sum_univ_three, mul_add, add_mul,
      add_comm]

omit [Algebra ℚ k] in
theorem commute_of_abelian [IsLieAbelian g] {n : ℕ} (u v : EnvelopingPower k g n) :
    Commute u v := by
  have hleg : ∀ i j (x y : g), Commute (leg (k := k) (n := n) i x) (leg j y) := fun i j x y ↦ by
    rcases eq_or_ne i j with rfl | h
    · exact sub_eq_zero.1 (by
        rw [← LieRing.of_associative_ring_bracket, ← LieHom.map_lie, trivial_lie_zero, map_zero])
    · exact commute_leg h x y
  have h : ∀ w, w ∈ Subalgebra.centralizer k
      (Set.range fun p : Fin n × g ↦ leg (k := k) p.1 p.2) := fun w ↦ by
    have hw : w ∈ Algebra.adjoin k (Set.range fun p : Fin n × g ↦ leg (k := k) p.1 p.2) := by
      rw [adjoin_leg]; trivial
    refine Algebra.adjoin_le ?_ hw
    rintro _ ⟨p, rfl⟩
    exact (Subalgebra.mem_centralizer_iff k).2 fun _ ⟨q, hq⟩ ↦ hq ▸ hleg q.1 p.1 q.2 p.2
  have hu : u ∈ Subalgebra.centralizer k {v} := by
    have hw : u ∈ Algebra.adjoin k (Set.range fun p : Fin n × g ↦ leg (k := k) p.1 p.2) := by
      rw [adjoin_leg]; trivial
    refine Algebra.adjoin_le ?_ hw
    rintro _ ⟨p, rfl⟩
    exact (Subalgebra.mem_centralizer_iff k).2 fun _ hz ↦ by
      rw [Set.mem_singleton_iff.1 hz]
      exact ((Subalgebra.mem_centralizer_iff k).1 (h v) _ ⟨p, rfl⟩).symm
  exact ((Subalgebra.mem_centralizer_iff k).1 hu v rfl).symm

end HalfExp

section Constraints

variable {k : Type u} [Field k] [CharZero k] {g : Type u} [LieRing g] [LieAlgebra k g]
  (W X Y Z : TopologicallyFreeModule k g)

theorem pentagon_and_hexagon {Φ : PowerSeries (EnvelopingPower k g 3)}
    {R : PowerSeries (EnvelopingPower k g 2)} (h : IsBraidedMonoidalPair Φ R) :
    LinearSeries.comp (fun N ↦ (associatorSeries W X Y Φ N).rTensor Z.space)
        (LinearSeries.comp (associatorSeries W (tensor X Y) Z Φ)
          fun N ↦ (associatorSeries X Y Z Φ N).lTensor W.space) =
      LinearSeries.comp (associatorSeries (tensor W X) Y Z Φ)
        (associatorSeries W X (tensor Y Z) Φ) ∧
    LinearSeries.comp (associatorSeries X Y Z Φ)
        (LinearSeries.comp (braidingSeries X (tensor Y Z) R) (associatorSeries Y Z X Φ)) =
      LinearSeries.comp (fun N ↦ (braidingSeries X Y R N).rTensor Z.space)
        (LinearSeries.comp (associatorSeries Y X Z Φ)
          fun N ↦ (braidingSeries X Z R N).lTensor Y.space) := by
  obtain ⟨α, c, M, B, hα, hc, hM, hB⟩ := h
  have hp := @MonoidalCategory.pentagon _ _ M W X Y Z
  have hh := @BraidedCategory.hexagon_forward _ _ M B X Y Z
  obtain @⟨S, _, _, _, _, _, _, _, _, _, _⟩ := M
  change S = tensorStruct α at hM
  subst hM
  have hβ : ∀ P Q, B.braiding P Q = c P Q := fun P Q ↦ eq_of_heq (hB P Q)
  have h₁ := congrArg TopologicallyFreeModule.Hom.series hp
  have h₂ := congrArg TopologicallyFreeModule.Hom.series hh
  constructor
  · change LinearSeries.comp (fun N ↦ ((α W X Y).hom.series N).rTensor Z.space)
        (LinearSeries.comp (α W (tensor X Y) Z).hom.series
          fun N ↦ ((α X Y Z).hom.series N).lTensor W.space) =
      LinearSeries.comp (α (tensor W X) Y Z).hom.series (α W X (tensor Y Z)).hom.series at h₁
    simp only [hα] at h₁
    exact h₁
  · change LinearSeries.comp (α X Y Z).hom.series
        (LinearSeries.comp (B.braiding X (tensor Y Z)).hom.series (α Y Z X).hom.series) =
      LinearSeries.comp (fun N ↦ ((B.braiding X Y).hom.series N).rTensor Z.space)
        (LinearSeries.comp (α Y X Z).hom.series
          fun N ↦ ((B.braiding X Z).hom.series N).lTensor Y.space) at h₂
    simp only [hβ, hc, hα] at h₂
    exact h₂

end Constraints

section Realisation

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

variable (k g) in
/-- The enveloping algebra as a module with constant action by left multiplication. -/
abbrev regular : TopologicallyFreeModule k g where
  space := UniversalEnvelopingAlgebra k g
  action :=
    { toFun := fun x ↦ PowerSeries.C
        (Algebra.lmul k (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra.ι k x))
      map_add' := fun x y ↦ by simp
      map_smul' := fun r x ↦ by
        refine PowerSeries.ext fun N ↦ ?_
        rcases N with _ | N <;> simp [PowerSeries.coeff_C]
      map_lie' := fun {x y} ↦ by
        simp only [LieHom.map_lie, LieRing.of_associative_ring_bracket, map_sub, map_mul] }

/-- The multiplication `U(g) ⊗ U(g) → U(g)^{⊗2}`. -/
def outer : (regular k g).space ⊗[k] (regular k g).space →ₗ[k] EnvelopingPower k g 2 :=
  TensorProduct.lift ((LinearMap.mul k (EnvelopingPower k g 2)).compl₁₂
    (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ UniversalEnvelopingAlgebra k g)
      0).toLinearMap
    (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ UniversalEnvelopingAlgebra k g)
      1).toLinearMap)

theorem regular_actionSeries (x : g) (a : (regular k g).space) :
    (regular k g).actionSeries x 0 a = UniversalEnvelopingAlgebra.ι k x * a :=
  LinearMap.congr_fun ((PowerSeries.coeff_C _ _).trans (if_pos rfl)) a

theorem outer_tmul (a b : UniversalEnvelopingAlgebra k g) :
    outer (k := k) (g := g) (a ⊗ₜ b) =
      PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 2 ↦ UniversalEnvelopingAlgebra k g) 0 a *
        PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 2 ↦ UniversalEnvelopingAlgebra k g) 1 b :=
  rfl

theorem outer_regular (u : EnvelopingPower k g 2)
    (v : (regular k g).space ⊗[k] (regular k g).space) :
    outer (ser (pairAction (regular k g) (regular k g) u) 0 v) = u * outer v := by
  have hu : u ∈ Algebra.adjoin k (Set.range fun p : Fin 2 × g ↦ leg (k := k) p.1 p.2) := by
    rw [adjoin_leg]; trivial
  induction hu using Algebra.adjoin_induction generalizing v with
  | mem _ hp =>
    obtain ⟨⟨i, x⟩, rfl⟩ := hp
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · dsimp only
      rw [congrFun (ser_pairAction_leg _ _ x).1 0]
      induction v with
      | zero => simp
      | add a b ha hb => simp only [map_add, mul_add, ha, hb]
      | tmul a b =>
        rw [LinearMap.rTensor_tmul, regular_actionSeries, outer_tmul, outer_tmul, map_mul,
          mul_assoc]
        rfl
    · dsimp only
      rw [congrFun (ser_pairAction_leg _ _ x).2 0]
      induction v with
      | zero => simp
      | add a b ha hb => simp only [map_add, mul_add, ha, hb]
      | tmul a b =>
        have hc : Commute
            (PiTensorProduct.singleAlgHom (R := k)
              (A := fun _ : Fin 2 ↦ UniversalEnvelopingAlgebra k g) 0 a)
            (PiTensorProduct.singleAlgHom (R := k)
              (A := fun _ : Fin 2 ↦ UniversalEnvelopingAlgebra k g) 1
              (UniversalEnvelopingAlgebra.ι k x)) :=
          Commute.tprod (Pi.mulSingle_commute (by decide) _ _)
        rw [LinearMap.lTensor_tmul, regular_actionSeries, outer_tmul, outer_tmul, map_mul,
          ← mul_assoc, hc.eq, mul_assoc]
        rfl
  | algebraMap r => simp [ser, Algebra.algebraMap_eq_smul_one]
  | add u w _ _ hu hw =>
    simp only [ser, map_add, LinearMap.add_apply, add_mul] at hu hw ⊢
    rw [hu, hw]
  | mul u w _ _ hu hw =>
    simp only [ser, map_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Module.End.mul_apply] at hu hw ⊢
    rw [hu, hw, mul_assoc]

section Pentagon

variable {n : ℕ}

/-- The copy of `U(g)` in the `j`-th factor. -/
abbrev single (j : Fin n) : UniversalEnvelopingAlgebra k g →ₐ[k] EnvelopingPower k g n :=
  PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin n ↦ UniversalEnvelopingAlgebra k g) j

/-- The product of two maps into the tensor power. -/
def tensorMul {A B : Type u} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    (p : A →ₗ[k] EnvelopingPower k g n) (q : B →ₗ[k] EnvelopingPower k g n) :
    A ⊗[k] B →ₗ[k] EnvelopingPower k g n :=
  TensorProduct.lift ((LinearMap.mul k (EnvelopingPower k g n)).compl₁₂ p q)

theorem tensorMul_tmul {A B : Type u} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    (p : A →ₗ[k] EnvelopingPower k g n) (q : B →ₗ[k] EnvelopingPower k g n) (a : A) (b : B) :
    tensorMul p q (a ⊗ₜ b) = p a * q b :=
  rfl

theorem commute_tensorMul {A B : Type u} [AddCommGroup A] [Module k A] [AddCommGroup B]
    [Module k B] {p : A →ₗ[k] EnvelopingPower k g n} {q : B →ₗ[k] EnvelopingPower k g n}
    {z : EnvelopingPower k g n} (hp : ∀ a, Commute z (p a)) (hq : ∀ b, Commute z (q b))
    (v : A ⊗[k] B) : Commute z (tensorMul p q v) := by
  induction v with
  | zero => rw [map_zero]; exact Commute.zero_right z
  | add a b ha hb => rw [map_add]; exact ha.add_right hb
  | tmul a b => exact (hp a).mul_right (hq b)

theorem commute_leg_single {c j : Fin n} (h : c ≠ j) (x : g)
    (a : UniversalEnvelopingAlgebra k g) : Commute (leg (k := k) c x) (single j a) :=
  Commute.tprod (Pi.mulSingle_commute h _ _)

theorem commute_legMap_single {m : ℕ} (f : Fin n → Option (Fin m)) {j : Fin n} (hj : f j = none)
    (u : EnvelopingPower k g m) (a : UniversalEnvelopingAlgebra k g) :
    Commute (legMap f u) (single j a) := by
  have hu : u ∈ Algebra.adjoin k (Set.range fun p : Fin m × g ↦ leg (k := k) p.1 p.2) := by
    rw [adjoin_leg]; trivial
  induction hu using Algebra.adjoin_induction with
  | mem _ hp =>
    obtain ⟨⟨i, x⟩, rfl⟩ := hp
    simp only [legMap, lift_leg, legFibre_apply]
    refine Commute.sum_left _ _ _ fun c hc ↦ commute_leg_single ?_ x a
    rintro rfl
    exact Option.some_ne_none i ((Finset.mem_filter.1 hc).2.symm.trans hj)
  | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commutes r _
  | add u w _ _ hu hw => rw [map_add]; exact hu.add_left hw
  | mul u w _ _ hu hw => rw [map_mul]; exact hu.mul_left hw

/-- A map out of a module which turns the action into left multiplication by `d`. -/
def Realises (P : TopologicallyFreeModule k g) (o : P.space →ₗ[k] EnvelopingPower k g n)
    (d : g → EnvelopingPower k g n) : Prop :=
  ∀ x N v, o (P.actionSeries x N v) = if N = 0 then d x * o v else 0

theorem realises_regular (j : Fin n) :
    Realises (regular k g) (single j).toLinearMap (leg (k := k) j) := fun x N v ↦ by
  split_ifs with hN
  · subst hN
    rw [regular_actionSeries, AlgHom.toLinearMap_apply, map_mul]
    rfl
  · rw [show (regular k g).actionSeries x N = 0 from (PowerSeries.coeff_C _ _).trans (if_neg hN)]
    exact map_zero _

theorem realises_tensor {P Q : TopologicallyFreeModule k g}
    {p : P.space →ₗ[k] EnvelopingPower k g n} {q : Q.space →ₗ[k] EnvelopingPower k g n}
    {d e : g → EnvelopingPower k g n} (hp : Realises P p d) (hq : Realises Q q e)
    (h : ∀ x a, Commute (e x) (p a)) :
    Realises (tensor P Q) (tensorMul p q) fun x ↦ d x + e x := fun x N v ↦ by
  refine (congrArg (tensorMul p q) (LinearMap.congr_fun
    (congrFun (actionSeries_tensor P Q x) N) v)).trans ?_
  refine LinearMap.congr_fun
    (f := (tensorMul p q).comp
      ((P.actionSeries x N).rTensor Q.space + (Q.actionSeries x N).lTensor P.space))
    (g := if N = 0 then (LinearMap.mulLeft k (d x + e x)).comp (tensorMul p q) else 0) ?_ v
    |>.trans (by split_ifs <;> rfl)
  refine TensorProduct.ext' fun a b ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.rTensor_tmul,
    LinearMap.lTensor_tmul, map_add, tensorMul_tmul, hp x N a, hq x N b]
  split_ifs
  · simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, tensorMul_tmul, add_mul, mul_assoc]
    rw [← mul_assoc (e x), (h x a).eq, mul_assoc]
  · simp

theorem tensorMul_associatorSeries {P Q R : TopologicallyFreeModule k g}
    (f : Fin n → Option (Fin 3)) {p : P.space →ₗ[k] EnvelopingPower k g n}
    {q : Q.space →ₗ[k] EnvelopingPower k g n} {r : R.space →ₗ[k] EnvelopingPower k g n}
    (hp : Realises P p (legFibre f 0)) (hq : Realises Q q (legFibre f 1))
    (hr : Realises R r (legFibre f 2)) (h₁ : ∀ x a, Commute (legFibre f 1 x) (p a))
    (h₂ : ∀ x a, Commute (legFibre f 2 x) (p a)) (h₃ : ∀ x b, Commute (legFibre f 2 x) (q b))
    (Φ : PowerSeries (EnvelopingPower k g 3)) (N : ℕ)
    (v : (P.space ⊗[k] Q.space) ⊗[k] R.space) :
    tensorMul p (tensorMul q r) (associatorSeries P Q R Φ N v) =
      PowerSeries.coeff N (legMapSeries f Φ) * tensorMul (tensorMul p q) r v := by
  have hre : ∀ w, tensorMul p (tensorMul q r) (TensorProduct.assoc k P.space Q.space R.space w) =
      tensorMul (tensorMul p q) r w := fun w ↦ by
    refine LinearMap.congr_fun (f := (tensorMul p (tensorMul q r)).comp
      (TensorProduct.assoc k P.space Q.space R.space).toLinearMap) ?_ w
    exact TensorProduct.ext_threefold fun a b c ↦ (mul_assoc _ _ _).symm
  have key : ∀ u N w, tensorMul (tensorMul p q) r (ser (tripleAction P Q R u) N w) =
      if N = 0 then legMap f u * tensorMul (tensorMul p q) r w else 0 := fun u ↦ by
    have hu : u ∈ Algebra.adjoin k (Set.range fun i : Fin 3 × g ↦ leg (k := k) i.1 i.2) := by
      rw [adjoin_leg]; trivial
    induction hu using Algebra.adjoin_induction with
    | mem _ hi =>
      obtain ⟨⟨i, x⟩, rfl⟩ := hi
      intro N w
      simp only [legMap, lift_leg]
      obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      · rw [congrFun (tripleAction_leg P Q R x).1 N]
        induction w with
        | zero => simp
        | add a b ha hb => split_ifs at ha hb ⊢ <;> simp [ha, hb, mul_add]
        | tmul ab c =>
          induction ab with
          | zero => simp
          | add a b ha hb =>
            simp only [TensorProduct.add_tmul, map_add] at ha hb ⊢
            rw [ha, hb]
            split_ifs <;> simp [mul_add]
          | tmul a b =>
            simp only [LinearMap.rTensor_tmul, tensorMul_tmul, hp x N a]
            split_ifs <;> simp [mul_assoc]
      · rw [congrFun (tripleAction_leg P Q R x).2.1 N]
        induction w with
        | zero => simp
        | add a b ha hb => split_ifs at ha hb ⊢ <;> simp [ha, hb, mul_add]
        | tmul ab c =>
          induction ab with
          | zero => simp
          | add a b ha hb =>
            simp only [TensorProduct.add_tmul, map_add] at ha hb ⊢
            rw [ha, hb]
            split_ifs <;> simp [mul_add]
          | tmul a b =>
            simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, tensorMul_tmul, hq x N b]
            split_ifs
            · simp only [← mul_assoc]
              rw [(h₁ x a).eq]
            · simp
      · rw [congrFun (tripleAction_leg P Q R x).2.2 N]
        induction w with
        | zero => simp
        | add a b ha hb => split_ifs at ha hb ⊢ <;> simp [ha, hb, mul_add]
        | tmul ab c =>
          simp only [LinearMap.lTensor_tmul, tensorMul_tmul, hr x N c]
          split_ifs
          · rw [← mul_assoc, ← (commute_tensorMul (h₂ x) (h₃ x) ab).eq, mul_assoc]
          · simp
    | algebraMap a =>
      intro N w
      simp only [ser, AlgHom.commutes, PowerSeries.algebraMap_apply, PowerSeries.coeff_C]
      split_ifs <;> simp [Algebra.algebraMap_eq_smul_one]
    | add u u' _ _ hu hu' =>
      intro N w
      simp only [ser, map_add, LinearMap.add_apply] at hu hu' ⊢
      rw [hu, hu']
      split_ifs <;> simp [add_mul]
    | mul u u' _ _ hu hu' =>
      intro N w
      rw [map_mul, ser_mul, LinearSeries.comp, LinearMap.sum_apply, map_sum,
        Finset.sum_eq_single (0, N)]
      · rw [LinearMap.comp_apply, hu, if_pos rfl, hu', map_mul]
        split_ifs <;> simp [mul_assoc]
      · intro i hi hne
        have : i.1 ≠ 0 := fun h ↦
          hne (Prod.ext h (by simpa [h] using Finset.mem_antidiagonal.1 hi))
        rw [LinearMap.comp_apply, hu, if_neg this]
      · simp
  rw [associatorSeries, LinearMap.comp_apply, LinearEquiv.coe_coe, hre, actSeries,
    LinearMap.sum_apply, map_sum, Finset.sum_eq_single (N, 0)]
  · refine (key _ 0 v).trans ?_
    rw [if_pos rfl, legMapSeries, PowerSeries.coeff_map]
    rfl
  · intro i hi hne
    have : i.2 ≠ 0 := fun h ↦ hne (Prod.ext (by simpa [h] using Finset.mem_antidiagonal.1 hi) h)
    exact (key _ i.2 v).trans (if_neg this)
  · simp

theorem comp_evaluate {A B C : Type u} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    [AddCommGroup C] [Module k C] {F : ℕ → A →ₗ[k] B} {G : ℕ → B →ₗ[k] C}
    {o : B →ₗ[k] EnvelopingPower k g n} {o' : C →ₗ[k] EnvelopingPower k g n}
    {o₀ : A →ₗ[k] EnvelopingPower k g n} {u w : PowerSeries (EnvelopingPower k g n)}
    (hF : ∀ i a, o (F i a) = PowerSeries.coeff i u * o₀ a)
    (hG : ∀ j b, o' (G j b) = PowerSeries.coeff j w * o b) (N : ℕ) (a : A) :
    o' (LinearSeries.comp F G N a) = PowerSeries.coeff N (w * u) * o₀ a := by
  rw [LinearSeries.comp, LinearMap.sum_apply, map_sum, PowerSeries.coeff_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ (hG _ _).trans (by rw [hF, mul_assoc])

section Field

variable {k : Type u} [Field k] [CharZero k] {g : Type u} [LieRing g] [LieAlgebra k g]

theorem pentagon_of_realises {Φ : PowerSeries (EnvelopingPower k g 3)}
    {R : PowerSeries (EnvelopingPower k g 2)} (h : IsBraidedMonoidalPair Φ R)
    {U : TopologicallyFreeModule k g} {o : Fin 4 → U.space →ₗ[k] EnvelopingPower k g 4}
    (hr : ∀ j, Realises U (o j) (leg (k := k) j))
    (hc : ∀ c j, c ≠ j → ∀ x a, Commute (leg (k := k) c x) (o j a))
    (h₀ : ∀ u a, Commute (legMap ![none, some (0 : Fin 3), some 1, some 2] u) (o 0 a))
    (e₀ : U.space) (he₀ : ∀ j, o j e₀ = 1) :
    legMapSeries ![none, some 0, some 1, some 2] Φ *
        legMapSeries ![some 0, some 1, some 1, some 2] Φ *
        legMapSeries ![some 0, some 1, some 2, none] Φ =
      legMapSeries ![some 0, some 1, some 2, some 2] Φ *
        legMapSeries ![some 0, some 0, some 1, some 2] Φ := by
  let oo (i j : Fin 4) : (tensor U U).space →ₗ[k] EnvelopingPower k g 4 := tensorMul (o i) (o j)
  have hd : ∀ i j : Fin 4, i ≠ j →
      Realises (tensor U U) (oo i j) fun x ↦ leg (k := k) i x + leg j x := fun i j hij ↦
    realises_tensor (hr i) (hr j) fun x a ↦ hc j i hij.symm x a
  have e₁ := fun N v ↦ tensorMul_associatorSeries (P := U) (Q := U) (R := U)
    ![some 0, some 1, some 2, none] (p := o 0) (q := o 1) (r := o 2)
    (by simpa [Realises, legFibre_apply, Finset.sum_filter, Fin.sum_univ_four] using hr 0)
    (by simpa [Realises, legFibre_apply, Finset.sum_filter, Fin.sum_univ_four] using hr 1)
    (by simpa [Realises, legFibre_apply, Finset.sum_filter, Fin.sum_univ_four] using hr 2)
    (fun x a ↦ by
      simpa [legFibre_apply, Finset.sum_filter, Fin.sum_univ_four] using
        hc 1 0 (by decide) x a)
    (fun x a ↦ by
      simpa [legFibre_apply, Finset.sum_filter, Fin.sum_univ_four] using
        hc 2 0 (by decide) x a)
    (fun x a ↦ by
      simpa [legFibre_apply, Finset.sum_filter, Fin.sum_univ_four] using
        hc 2 1 (by decide) x a) Φ N v
  have e₂ := fun N v ↦ tensorMul_associatorSeries (P := U) (Q := U) (R := U)
    ![none, some 0, some 1, some 2] (p := o 1) (q := o 2) (r := o 3)
    (by simpa [Realises, legFibre_apply, Finset.sum_filter, Fin.sum_univ_four] using hr 1)
    (by simpa [Realises, legFibre_apply, Finset.sum_filter, Fin.sum_univ_four] using hr 2)
    (by simpa [Realises, legFibre_apply, Finset.sum_filter, Fin.sum_univ_four] using hr 3)
    (fun x a ↦ by
      simpa [legFibre_apply, Finset.sum_filter, Fin.sum_univ_four] using
        hc 2 1 (by decide) x a)
    (fun x a ↦ by
      simpa [legFibre_apply, Finset.sum_filter, Fin.sum_univ_four] using
        hc 3 1 (by decide) x a)
    (fun x a ↦ by
      simpa [legFibre_apply, Finset.sum_filter, Fin.sum_univ_four] using
        hc 3 2 (by decide) x a) Φ N v
  have e₃ := fun N v ↦ tensorMul_associatorSeries (P := U) (Q := tensor U U) (R := U)
    ![some 0, some 1, some 1, some 2] (p := o 0) (q := oo 1 2) (r := o 3)
    (by simpa [Realises, legFibre_apply, Finset.sum_filter, Fin.sum_univ_four] using hr 0)
    (by
      simpa [Realises, legFibre_apply, Finset.sum_filter, Fin.sum_univ_four] using
        hd 1 2 (by decide))
    (by simpa [Realises, legFibre_apply, Finset.sum_filter, Fin.sum_univ_four] using hr 3)
    (fun x a ↦ by
      simpa [legFibre_apply, Finset.sum_filter, Fin.sum_univ_four] using
        (hc 1 0 (by decide) x a).add_left (hc 2 0 (by decide) x a))
    (fun x a ↦ by
      simpa [legFibre_apply, Finset.sum_filter, Fin.sum_univ_four] using
        hc 3 0 (by decide) x a)
    (fun x a ↦ by
      rw [show legFibre _ _ x = leg (k := k) 3 x by
        simp [legFibre_apply, Finset.sum_filter, Fin.sum_univ_four]]
      exact
        commute_tensorMul (hc 3 1 (by decide) x) (hc 3 2 (by decide) x) a) Φ N v
  have e₄ := fun N v ↦ tensorMul_associatorSeries (P := tensor U U) (Q := U) (R := U)
    ![some 0, some 0, some 1, some 2] (p := oo 0 1) (q := o 2) (r := o 3)
    (by
      simpa [Realises, legFibre_apply, Finset.sum_filter, Fin.sum_univ_four] using
        hd 0 1 (by decide))
    (by simpa [Realises, legFibre_apply, Finset.sum_filter, Fin.sum_univ_four] using hr 2)
    (by simpa [Realises, legFibre_apply, Finset.sum_filter, Fin.sum_univ_four] using hr 3)
    (fun x a ↦ by
      rw [show legFibre _ _ x = leg (k := k) 2 x by
        simp [legFibre_apply, Finset.sum_filter, Fin.sum_univ_four]]
      exact
        commute_tensorMul (hc 2 0 (by decide) x) (hc 2 1 (by decide) x) a)
    (fun x a ↦ by
      rw [show legFibre _ _ x = leg (k := k) 3 x by
        simp [legFibre_apply, Finset.sum_filter, Fin.sum_univ_four]]
      exact
        commute_tensorMul (hc 3 0 (by decide) x) (hc 3 1 (by decide) x) a)
    (fun x a ↦ by
      simpa [legFibre_apply, Finset.sum_filter, Fin.sum_univ_four] using
        hc 3 2 (by decide) x a) Φ N v
  have e₅ := fun N v ↦ tensorMul_associatorSeries (P := U) (Q := U) (R := tensor U U)
    ![some 0, some 1, some 2, some 2] (p := o 0) (q := o 1) (r := oo 2 3)
    (by simpa [Realises, legFibre_apply, Finset.sum_filter, Fin.sum_univ_four] using hr 0)
    (by simpa [Realises, legFibre_apply, Finset.sum_filter, Fin.sum_univ_four] using hr 1)
    (by
      simpa [Realises, legFibre_apply, Finset.sum_filter, Fin.sum_univ_four] using
        hd 2 3 (by decide))
    (fun x a ↦ by
      simpa [legFibre_apply, Finset.sum_filter, Fin.sum_univ_four] using
        hc 1 0 (by decide) x a)
    (fun x a ↦ by
      simpa [legFibre_apply, Finset.sum_filter, Fin.sum_univ_four] using
        (hc 2 0 (by decide) x a).add_left (hc 3 0 (by decide) x a))
    (fun x a ↦ by
      simpa [legFibre_apply, Finset.sum_filter, Fin.sum_univ_four] using
        (hc 2 1 (by decide) x a).add_left (hc 3 1 (by decide) x a)) Φ N v
  have hp := (pentagon_and_hexagon U U U U h).1
  refine PowerSeries.ext fun N ↦ ?_
  have h₁ : ∀ i v, tensorMul (tensorMul (o 0) (oo 1 2)) (o 3)
      ((associatorSeries U U U Φ i).rTensor U.space v) =
        PowerSeries.coeff i (legMapSeries ![some 0, some 1, some 2, none] Φ) *
          tensorMul (tensorMul (oo 0 1) (o 2)) (o 3) v := fun i ↦ LinearMap.congr_fun
    (f := (tensorMul (tensorMul (o 0) (oo 1 2)) (o 3)).comp
      ((associatorSeries U U U Φ i).rTensor U.space))
    (g := (LinearMap.mulLeft k
      (PowerSeries.coeff i (legMapSeries ![some 0, some 1, some 2, none] Φ))).comp
        (tensorMul (tensorMul (oo 0 1) (o 2)) (o 3)))
    (TensorProduct.ext' fun a b ↦
      (congrArg (fun z ↦ z * o 3 b) (e₁ i a)).trans (mul_assoc _ _ _))
  have h₂ : ∀ l v, tensorMul (o 0) (tensorMul (o 1) (oo 2 3))
      ((associatorSeries U U U Φ l).lTensor U.space v) =
        PowerSeries.coeff l (legMapSeries ![none, some 0, some 1, some 2] Φ) *
          tensorMul (o 0) (tensorMul (oo 1 2) (o 3)) v := fun l ↦ LinearMap.congr_fun
    (f := (tensorMul (o 0) (tensorMul (o 1) (oo 2 3))).comp
      ((associatorSeries U U U Φ l).lTensor U.space))
    (g := (LinearMap.mulLeft k
      (PowerSeries.coeff l (legMapSeries ![none, some 0, some 1, some 2] Φ))).comp
        (tensorMul (o 0) (tensorMul (oo 1 2) (o 3))))
    (TensorProduct.ext' fun a b ↦ by
      refine (congrArg (fun z ↦ o 0 a * z) (e₂ l b)).trans ?_
      rw [← mul_assoc, legMapSeries, PowerSeries.coeff_map]
      exact (congrArg (· * _) (h₀ _ a).eq.symm).trans (mul_assoc _ _ _))
  let e : ((U.space ⊗[k] U.space) ⊗[k] U.space) ⊗[k] U.space :=
    ((e₀ ⊗ₜ[k] e₀) ⊗ₜ[k] e₀) ⊗ₜ[k] e₀
  have he : tensorMul (tensorMul (oo 0 1) (o 2)) (o 3) e = 1 := by
    change o 0 e₀ * o 1 e₀ * o 2 e₀ * o 3 e₀ = 1
    simp [he₀]
  have hl := comp_evaluate h₁ (fun j b ↦ comp_evaluate e₃ h₂ j b) N e
  have hr' := comp_evaluate e₄ e₅ N e
  exact ((congrArg (_ * ·) he).trans (mul_one _)).symm.trans (hl.symm.trans
    ((congrArg _ (LinearMap.congr_fun (congrFun hp N) e)).trans
      (hr'.trans ((congrArg (_ * ·) he).trans (mul_one _)))))

theorem pentagon_of_isBraidedMonoidalPair {Φ : PowerSeries (EnvelopingPower k g 3)}
    {R : PowerSeries (EnvelopingPower k g 2)} (h : IsBraidedMonoidalPair Φ R) :
    legMapSeries ![none, some 0, some 1, some 2] Φ *
        legMapSeries ![some 0, some 1, some 1, some 2] Φ *
        legMapSeries ![some 0, some 1, some 2, none] Φ =
      legMapSeries ![some 0, some 1, some 2, some 2] Φ *
        legMapSeries ![some 0, some 0, some 1, some 2] Φ :=
  pentagon_of_realises h (U := regular k g) (o := fun j ↦ (single j).toLinearMap) realises_regular
    (fun _ _ hcj ↦ commute_leg_single hcj) (fun u a ↦ commute_legMap_single _ rfl u a)
    (1 : UniversalEnvelopingAlgebra k g) fun j ↦ map_one (single j)

end Field

/-- On the regular module a series in three legs acts by left multiplication. -/
theorem tensorMul_associatorSeries_regular (Φ : PowerSeries (EnvelopingPower k g 3)) (N : ℕ)
    (v : ((regular k g).space ⊗[k] (regular k g).space) ⊗[k] (regular k g).space) :
    tensorMul (single 0).toLinearMap (tensorMul (single 1).toLinearMap (single 2).toLinearMap)
        (associatorSeries (regular k g) (regular k g) (regular k g) Φ N v) =
      PowerSeries.coeff N Φ *
        tensorMul (tensorMul (single 0).toLinearMap (single 1).toLinearMap)
          (single 2).toLinearMap v := by
  let U := regular k g
  let o (j : Fin 3) : U.space →ₗ[k] EnvelopingPower k g 3 := (single j).toLinearMap
  have hr : ∀ j, Realises U (o j) (leg (k := k) j) := realises_regular
  have hc : ∀ c j, c ≠ j → ∀ x a, Commute (leg (k := k) c x) (o j a) := fun _ _ hcj ↦
    commute_leg_single hcj
  have hid : legMap ![some 0, some 1, some 2] = AlgHom.id k (EnvelopingPower k g 3) :=
    algHom_ext fun c y ↦ by
      fin_cases c <;> simp [legMap, legFibre_apply, Finset.sum_filter, Fin.sum_univ_three]
  refine (tensorMul_associatorSeries (P := U) (Q := U) (R := U) ![some 0, some 1, some 2]
    (p := o 0) (q := o 1) (r := o 2)
    (by simpa [Realises, legFibre_apply, Finset.sum_filter, Fin.sum_univ_three] using hr 0)
    (by simpa [Realises, legFibre_apply, Finset.sum_filter, Fin.sum_univ_three] using hr 1)
    (by simpa [Realises, legFibre_apply, Finset.sum_filter, Fin.sum_univ_three] using hr 2)
    (fun x a ↦ by
      simpa [legFibre_apply, Finset.sum_filter, Fin.sum_univ_three] using hc 1 0 (by decide) x a)
    (fun x a ↦ by
      simpa [legFibre_apply, Finset.sum_filter, Fin.sum_univ_three] using hc 2 0 (by decide) x a)
    (fun x a ↦ by
      simpa [legFibre_apply, Finset.sum_filter, Fin.sum_univ_three] using hc 2 1 (by decide) x a)
    Φ N v).trans ?_
  rw [legMapSeries, PowerSeries.coeff_map, hid]
  rfl

/-- Invariance follows from the constraint being a morphism of modules. -/
theorem isInvariantSeries_of_associatorSeries {Φ : PowerSeries (EnvelopingPower k g 3)}
    (α : ∀ X Y Z : TopologicallyFreeModule k g, tensor (tensor X Y) Z ≅ tensor X (tensor Y Z))
    (hα : ∀ X Y Z, (α X Y Z).hom.series = associatorSeries X Y Z Φ) :
    IsInvariantSeries Φ := fun N x ↦ by
  let U := regular k g
  let o (j : Fin 3) : U.space →ₗ[k] EnvelopingPower k g 3 := (single j).toLinearMap
  have hr : ∀ j, Realises U (o j) (leg (k := k) j) := realises_regular
  have hc : ∀ c j, c ≠ j → ∀ x a, Commute (leg (k := k) c x) (o j a) := fun _ _ hcj ↦
    commute_leg_single hcj
  set src := tensorMul (tensorMul (o 0) (o 1)) (o 2)
  set tgt := tensorMul (o 0) (tensorMul (o 1) (o 2))
  have hA : ∀ i v, tgt (associatorSeries U U U Φ i v) = PowerSeries.coeff i Φ * src v :=
    tensorMul_associatorSeries_regular Φ
  have hsrc := realises_tensor (realises_tensor (hr 0) (hr 1) fun y a ↦ hc 1 0 (by decide) y a)
    (hr 2) fun y a ↦ commute_tensorMul (hc 2 0 (by decide) y) (hc 2 1 (by decide) y) a
  have htgt := realises_tensor (hr 0) (realises_tensor (hr 1) (hr 2) fun y a ↦
    hc 2 1 (by decide) y a) fun y a ↦ (hc 1 0 (by decide) y a).add_left (hc 2 0 (by decide) y a)
  let e : ((U.space ⊗[k] U.space) ⊗[k] U.space) := ((1 : UniversalEnvelopingAlgebra k g) ⊗ₜ[k]
    (1 : UniversalEnvelopingAlgebra k g)) ⊗ₜ[k] (1 : UniversalEnvelopingAlgebra k g)
  have he : src e = 1 := by
    change single 0 1 * single 1 1 * single 2 1 = 1
    rw [map_one, map_one, map_one, one_mul, one_mul]
  set d := ∑ i : Fin 3, leg (k := k) i x with hd
  have hd' : d = leg 0 x + leg 1 x + leg 2 x := Fin.sum_univ_three _
  have h₁ := congrArg tgt (LinearMap.congr_fun (congrFun ((α U U U).hom.comm x) N) e)
  rw [hα] at h₁
  have hF : ∀ i a, src ((tensor (tensor U U) U).actionSeries x i a) =
      PowerSeries.coeff i (PowerSeries.C d) * src a := fun i a ↦ (hsrc x i a).trans (by
    rw [PowerSeries.coeff_C]
    split_ifs
    · simp only [hd']; rfl
    · simp)
  have hG : ∀ i a, tgt ((tensor U (tensor U U)).actionSeries x i a) =
      PowerSeries.coeff i (PowerSeries.C d) * tgt a := fun i a ↦ (htgt x i a).trans (by
    rw [PowerSeries.coeff_C]
    split_ifs
    · simp only [hd', add_assoc]; rfl
    · simp)
  have hL : tgt (LinearSeries.comp ((tensor (tensor U U) U).actionSeries x)
      (associatorSeries U U U Φ) N e) = PowerSeries.coeff N Φ * d :=
    (comp_evaluate hF hA N e).trans (((congrArg (_ * ·) he).trans (mul_one _)).trans
      (PowerSeries.coeff_mul_C _ _ _))
  have hR : tgt (LinearSeries.comp (associatorSeries U U U Φ)
      ((tensor U (tensor U U)).actionSeries x) N e) = d * PowerSeries.coeff N Φ :=
    (comp_evaluate hA hG N e).trans (((congrArg (_ * ·) he).trans (mul_one _)).trans
      (PowerSeries.coeff_C_mul _ _ _))
  exact (hL.symm.trans (h₁.trans hR)).symm

/-- A braided pair has an invariant associator. -/
theorem isInvariantSeries_of_isBraidedMonoidalPair {k : Type u} [Field k] [CharZero k] {g : Type u}
    [LieRing g] [LieAlgebra k g] {Φ : PowerSeries (EnvelopingPower k g 3)}
    {R : PowerSeries (EnvelopingPower k g 2)} (h : IsBraidedMonoidalPair Φ R) :
    IsInvariantSeries Φ :=
  let ⟨α, _, _, _, hα, _⟩ := h
  isInvariantSeries_of_associatorSeries α hα

end Pentagon

end Realisation

section Twisted

open scoped MonoidalCategory

variable {k : Type u} [Field k] [CharZero k] {g : Type u} [LieRing g] [LieAlgebra k g]
  (X Y Z : TopologicallyFreeModule k g)

/-- The action of `U(g)` on one module. -/
def oneAction : EnvelopingPower k g 1 →ₐ[k] PowerSeries (Module.End k X.space) :=
  lift (fun _ ↦ X.action) fun i j h ↦ (h (Subsingleton.elim i j)).elim

omit [CharZero k] in
theorem actSeries_counit {F : PowerSeries (EnvelopingPower k g 2)}
    (hl : legMapSeries ![some (1 : Fin 2)] F = 1)
    (hr : legMapSeries ![some (0 : Fin 2)] F = 1) :
    LinearSeries.comp (actSeries (pairAction (unit k g) X) F)
        (LinearSeries.const (TensorProduct.lid k X.space).toLinearMap) =
      LinearSeries.const (TensorProduct.lid k X.space).toLinearMap ∧
    LinearSeries.comp (actSeries (pairAction X (unit k g)) F)
        (LinearSeries.const (TensorProduct.rid k X.space).toLinearMap) =
      LinearSeries.const (TensorProduct.rid k X.space).toLinearMap := by
  constructor
  · refine (actSeries_intertwine_const (b := (oneAction X).comp (legMap ![some (1 : Fin 2)]))
      (TensorProduct.lid k X.space).toLinearMap (fun i x N ↦ LinearMap.congr_fun
      (f := (TensorProduct.lid k X.space).toLinearMap ∘ₗ
        ser (pairAction (unit k g) X (leg i x)) N)
      (g := ser (((oneAction X).comp (legMap ![some (1 : Fin 2)])) (leg i x)) N ∘ₗ
        (TensorProduct.lid k X.space).toLinearMap)
      (TensorProduct.ext' fun r v ↦ ?_)) F).trans ?_
    · fin_cases i
      · refine (congrArg (TensorProduct.lid k X.space) (LinearMap.congr_fun
          (congrFun (ser_pairAction_leg (unit k g) X x).1 N) (r ⊗ₜ v))).trans ?_
        rw [actionSeries_unit]
        simp [oneAction, legMap, legFibre_apply, ser]
        exact map_zero _
      · refine (congrArg (TensorProduct.lid k X.space) (LinearMap.congr_fun
          (congrFun (ser_pairAction_leg (unit k g) X x).2 N) (r ⊗ₜ v))).trans ?_
        simp [oneAction, legMap, legFibre_apply, ser]
        rfl
    · change LinearSeries.comp _ (actSeries (oneAction X) (legMapSeries ![some (1 : Fin 2)] F)) = _
      rw [hl, actSeries_one, LinearSeries.comp_const]
      refine funext fun N ↦ ?_
      simp only [LinearSeries.const]
      split_ifs <;> simp
  · refine (actSeries_intertwine_const (b := (oneAction X).comp (legMap ![some (0 : Fin 2)]))
      (TensorProduct.rid k X.space).toLinearMap (fun i x N ↦ LinearMap.congr_fun
      (f := (TensorProduct.rid k X.space).toLinearMap ∘ₗ
        ser (pairAction X (unit k g) (leg i x)) N)
      (g := ser (((oneAction X).comp (legMap ![some (0 : Fin 2)])) (leg i x)) N ∘ₗ
        (TensorProduct.rid k X.space).toLinearMap)
      (TensorProduct.ext' fun v r ↦ ?_)) F).trans ?_
    · fin_cases i
      · refine (congrArg (TensorProduct.rid k X.space) (LinearMap.congr_fun
          (congrFun (ser_pairAction_leg X (unit k g) x).1 N) (v ⊗ₜ r))).trans ?_
        simp [oneAction, legMap, legFibre_apply, ser]
        rfl
      · refine (congrArg (TensorProduct.rid k X.space) (LinearMap.congr_fun
          (congrFun (ser_pairAction_leg X (unit k g) x).2 N) (v ⊗ₜ r))).trans ?_
        rw [actionSeries_unit]
        simp [oneAction, legMap, legFibre_apply, ser]
        exact map_zero _
    · change LinearSeries.comp _ (actSeries (oneAction X) (legMapSeries ![some (0 : Fin 2)] F)) = _
      rw [hr, actSeries_one, LinearSeries.comp_const]
      refine funext fun N ↦ ?_
      simp only [LinearSeries.const]
      split_ifs <;> simp

omit [CharZero k] in
theorem actSeries_flip (u : PowerSeries (EnvelopingPower k g 2)) :
    LinearSeries.comp (actSeries (pairAction X Y) (legMapSeries ![some 1, some 0] u))
        (LinearSeries.const (TensorProduct.comm k X.space Y.space).toLinearMap) =
      LinearSeries.comp (LinearSeries.const (TensorProduct.comm k X.space Y.space).toLinearMap)
        (actSeries (pairAction Y X) u) := by
  rw [legMapSeries, ← actSeries_legMap]
  refine actSeries_intertwine_const _ (fun i x N ↦ LinearMap.congr_fun
    (f := (TensorProduct.comm k X.space Y.space).toLinearMap ∘ₗ
      ser ((pairAction X Y).comp (legMap ![some 1, some 0]) (leg i x)) N)
    (g := ser (pairAction Y X (leg i x)) N ∘ₗ (TensorProduct.comm k X.space Y.space).toLinearMap)
    (TensorProduct.ext' fun a b ↦ ?_)) u
  fin_cases i
  · rw [Fin.zero_eta, congrFun (ser_pairAction_leg Y X x).1 N]
    simp [legMap, legFibre_apply, Finset.sum_filter, Fin.sum_univ_two, ser,
      show PowerSeries.coeff N (pairAction X Y (leg 1 x)) = _ from
        congrFun (ser_pairAction_leg X Y x).2 N]
  · rw [Fin.mk_one, congrFun (ser_pairAction_leg Y X x).2 N]
    simp [legMap, legFibre_apply, Finset.sum_filter, Fin.sum_univ_two, ser,
      show PowerSeries.coeff N (pairAction X Y (leg 0 x)) = _ from
        congrFun (ser_pairAction_leg X Y x).1 N]

omit [CharZero k] in
theorem comp_conjugate {A B : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    (f f' φ : ℕ → A →ₗ[k] A) {a : ℕ → A →ₗ[k] B} {r l : ℕ → A →ₗ[k] A} {r' l' : ℕ → B →ₗ[k] B}
    (hr : LinearSeries.comp a r' = LinearSeries.comp r a)
    (hl : LinearSeries.comp a l' = LinearSeries.comp l a) :
    LinearSeries.comp f (LinearSeries.comp f' (LinearSeries.comp (LinearSeries.comp φ a)
        (LinearSeries.comp r' l'))) =
      LinearSeries.comp (LinearSeries.comp f (LinearSeries.comp f' (LinearSeries.comp φ
        (LinearSeries.comp r l)))) a := by
  simp only [LinearSeries.comp_assoc]
  rw [← LinearSeries.comp_assoc a r', hr, LinearSeries.comp_assoc, hl]

theorem conjugate_assoc {C : Type*} [Category C] [MonoidalCategory C]
    (μ : ∀ P Q : C, P ⊗ Q ≅ P ⊗ Q)
    (natR : ∀ (P : C) {Q Q' : C} (f : Q ⟶ Q'), (μ P Q).hom ≫ P ◁ f = (P ◁ f) ≫ (μ P Q').hom)
    (natL : ∀ {P P' : C} (f : P ⟶ P') (Q : C), (μ P Q).inv ≫ f ▷ Q = (f ▷ Q) ≫ (μ P' Q).inv)
    (P Q T : C) :
    (MonoidalCategory.whiskerRightIso (μ P Q).symm T ≪≫ (μ (P ⊗ Q) T).symm ≪≫ α_ P Q T ≪≫
        μ P (Q ⊗ T) ≪≫ MonoidalCategory.whiskerLeftIso P (μ Q T)).hom =
      (((μ (P ⊗ Q) T).symm ≪≫ MonoidalCategory.tensorIso (μ P Q).symm (Iso.refl T)) ≪≫ α_ P Q T ≪≫
        (MonoidalCategory.tensorIso (Iso.refl P) (μ Q T) ≪≫ μ P (Q ⊗ T))).hom := by
  simp [← natR, reassoc_of% natL]

/-- The comparison `U ⊗ V ≅ U ⊗ V` of a twist: the action of `F⁻¹`. -/
def twistIso {F : (PowerSeries (EnvelopingPower k g 2))ˣ} (hF : IsInvariantSeries F.val) :
    tensor X Y ≅ tensor X Y :=
  (pairIso X Y F hF).symm

omit [CharZero k] in
theorem actSeries_braiding {u R : PowerSeries (EnvelopingPower k g 2)} (hR : Commute u R)
    (hs : legMapSeries ![some 1, some 0] u = u) :
    LinearSeries.comp (actSeries (pairAction X Y) u) (braidingSeries X Y R) =
      LinearSeries.comp (braidingSeries X Y R) (actSeries (pairAction Y X) u) := by
  have hb : braidingSeries X Y R = LinearSeries.comp (actSeries (pairAction X Y) R)
      (LinearSeries.const (TensorProduct.comm k X.space Y.space).toLinearMap) :=
    (LinearSeries.comp_const _ _).symm
  rw [hb, LinearSeries.comp_assoc, ← actSeries_flip, hs, ← LinearSeries.comp_assoc,
    ← LinearSeries.comp_assoc, ← actSeries_mul, ← actSeries_mul, hR.eq]

theorem isBraidedMonoidalPair_twist {Φ : PowerSeries (EnvelopingPower k g 3)}
    {R : PowerSeries (EnvelopingPower k g 2)} (h : IsBraidedMonoidalPair Φ R)
    {F : (PowerSeries (EnvelopingPower k g 2))ˣ} (hF : IsInvariantSeries F.val)
    (hsymm : legMapSeries ![some 1, some 0] F.val = F.val)
    (hl : legMapSeries ![some (1 : Fin 2)] F.val = 1)
    (hr : legMapSeries ![some (0 : Fin 2)] F.val = 1)
    (hR : Commute F.val R) : IsBraidedMonoidalPair (twistSeries F Φ) R := by
  obtain ⟨α, c, M, B, hα, hc, hM, hB⟩ := h
  obtain @⟨S, _, _, _, _, _, _, _, _, _, _⟩ := M
  change S = tensorStruct α at hM
  subst hM
  let M₀ : MonoidalCategory (TopologicallyFreeModule k g) :=
    (fun {M} (_ : @BraidedCategory (TopologicallyFreeModule k g) _ M) ↦ M) B
  let B₀ : BraidedCategory (TopologicallyFreeModule k g) := B
  have hβ : ∀ P Q, β_ P Q = c P Q := fun P Q ↦ eq_of_heq (hB P Q)
  let μ (P Q : TopologicallyFreeModule k g) : tensor P Q ≅ tensor P Q := twistIso P Q hF
  have natR : ∀ (P : TopologicallyFreeModule k g) {Q Q' : TopologicallyFreeModule k g}
      (f : Q ⟶ Q'), (μ P Q).hom ≫ P ◁ f = (P ◁ f) ≫ (μ P Q').hom := fun P _ _ f ↦
    hom_ext (pairAction_natural_right P _ f F⁻¹.val)
  have natL : ∀ {P P' : TopologicallyFreeModule k g} (f : P ⟶ P')
      (Q : TopologicallyFreeModule k g), (μ P Q).hom ≫ f ▷ Q = (f ▷ Q) ≫ (μ P' Q).hom :=
    fun f Q ↦ hom_ext (pairAction_natural_left _ Q f F⁻¹.val)
  have natL' : ∀ {P P' : TopologicallyFreeModule k g} (f : P ⟶ P')
      (Q : TopologicallyFreeModule k g), (μ P Q).inv ≫ f ▷ Q = (f ▷ Q) ≫ (μ P' Q).inv :=
    fun f Q ↦ hom_ext (pairAction_natural_left _ Q f F.val)
  let α' (P Q T : TopologicallyFreeModule k g) :
      tensor (tensor P Q) T ≅ tensor P (tensor Q T) :=
    MonoidalCategory.whiskerRightIso (μ P Q).symm T ≪≫ (μ (tensor P Q) T).symm ≪≫ α P Q T ≪≫
      μ P (tensor Q T) ≪≫ MonoidalCategory.whiskerLeftIso P (μ Q T)
  have hα' : ∀ P Q T, (α' P Q T).hom.series = associatorSeries P Q T (twistSeries F Φ) := by
    intro P Q T
    change LinearSeries.comp (fun N ↦ (actSeries (pairAction P Q) F.val N).rTensor T.space)
      (LinearSeries.comp (pairLeft P Q T F.val) (LinearSeries.comp (α P Q T).hom.series
        (LinearSeries.comp (pairRight P Q T F⁻¹.val)
          fun N ↦ (actSeries (pairAction Q T) F⁻¹.val N).lTensor P.space))) = _
    have hΦ : ∀ u, associatorSeries P Q T u = LinearSeries.comp (actSeries (tripleAction P Q T) u)
        (LinearSeries.const (TensorProduct.assoc k P.space Q.space T.space).toLinearMap) :=
      fun u ↦ (LinearSeries.comp_const _ _).symm
    rw [hα, hΦ, hΦ, pairAction_whiskerRight, pairLeft_eq]
    refine (comp_conjugate _ _ _ (pairRight_eq P Q T F⁻¹.val)
      (pairAction_first P Q T F⁻¹.val).symm).trans ?_
    simp only [twistSeries, legMapSeries, actSeries_mul]
  let D := @Monoidal.InducingFunctorData.mk _ _ M₀ (TopologicallyFreeModule k g) _
    (tensorStruct α') (𝟭 _)
    μ
    (fun P {Q Q'} f ↦ (Iso.eq_inv_comp _).2 (natR P f))
    (fun {P P'} f Q ↦ (Iso.eq_inv_comp _).2 (natL f Q))
    (fun {P P' Q Q'} f f' ↦ (Iso.eq_inv_comp _).2 <| by
        change (μ P Q).hom ≫ (f ▷ Q ≫ P' ◁ f') = (f ▷ Q ≫ P' ◁ f') ≫ (μ P' Q').hom
        rw [← Category.assoc, natL, Category.assoc, natR, Category.assoc])
    (Iso.refl _)
    (fun P Q T ↦ conjugate_assoc μ natR natL' P Q T)
    (fun P ↦ by
        change (leftUnitor P).hom = (((μ (unit k g) P).symm ≪≫
          MonoidalCategory.tensorIso (Iso.refl (unit k g)) (Iso.refl P)) ≪≫ leftUnitor P).hom
        simp only [Iso.trans_hom, Iso.symm_hom, MonoidalCategory.tensorIso_hom, Iso.refl_hom,
          MonoidalCategory.id_tensorHom_id]
        refine Eq.trans ?_ (congrArg (· ≫ _) (Category.comp_id _)).symm
        exact hom_ext (actSeries_counit P hl hr).1.symm)
    (fun P ↦ by
        change (rightUnitor P).hom = (((μ P (unit k g)).symm ≪≫
          MonoidalCategory.tensorIso (Iso.refl P) (Iso.refl (unit k g))) ≪≫ rightUnitor P).hom
        simp only [Iso.trans_hom, Iso.symm_hom, MonoidalCategory.tensorIso_hom, Iso.refl_hom,
          MonoidalCategory.id_tensorHom_id]
        refine Eq.trans ?_ (congrArg (· ≫ _) (Category.comp_id _)).symm
        exact hom_ext (actSeries_counit P hl hr).2.symm)
  let M' := @Monoidal.induced _ _ M₀ (TopologicallyFreeModule k g) _ (tensorStruct α') (𝟭 _) _ D
  refine ⟨α', c, M', @BraidedCategory.ofFaithful _ _ _ _ M' M₀ (𝟭 _)
    (@Monoidal.fromInducedMonoidal _ _ M₀ (TopologicallyFreeModule k g) _ (tensorStruct α') (𝟭 _) _
      D) _ B₀ c fun P Q ↦ ?_, hα', hc, rfl, fun _ _ ↦ HEq.rfl⟩
  change (μ P Q).hom ≫ (c P Q).hom =
    (@BraidedCategory.braiding _ _ M₀ B₀ P Q).hom ≫ (μ Q P).hom
  rw [hβ]
  refine hom_ext ?_
  have hs : legMapSeries ![some 1, some 0] F⁻¹.val = F⁻¹.val := by
    have h₁ : legMapSeries ![some 1, some 0] F⁻¹.val * F.val = 1 := by
      conv_lhs => rw [← hsymm, ← map_mul, Units.inv_mul, map_one]
    exact Units.mul_eq_one_iff_eq_inv.1 h₁
  have h₂ := actSeries_braiding P Q hR.units_inv_left hs
  rw [← hc P Q] at h₂
  exact h₂

end Twisted

end Canon.FiniteType.BraidedPair
