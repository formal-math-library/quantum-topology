import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.Cocycle
import Canon.Other.Proofs.Lemmas.QuantumGroup.TensorPower

/-!
# Path coordinates on a tensor power

For `l` deep enough the fusion maps, iterated from the left, are coordinates on `Z^{⊗n}`, in which
a morphism at one factor is itself and a morphism at two neighbouring factors acts only on these
two, by its exchange at the weight of the factors to their left. Vectors are listed from the last
factor to the first.

## Main definitions

* `Canon.WeightRepresentation.IsDeep`: the weight is big enough to fuse `n` factors.
* `Canon.WeightRepresentation.powerVec`: the tensor product of a list of vectors.
* `Canon.WeightRepresentation.pairInsert`: the insertion of two neighbouring factors.
* `Canon.WeightRepresentation.prefixProj`: the projection on a weight of the first factors.
* `Canon.WeightRepresentation.pathMap`: the iterated fusion.
-/

noncomputable section

open Finsupp CategoryTheory
open scoped TensorProduct

namespace Canon

universe u

variable {I : Type} {D : CartanDatum I} {k : Type u} [Field k] {q : kˣ}

namespace WeightRepresentation

variable (Z : WeightRepresentation D.weightLattice q)

/-- `l` is big enough to fuse `n` factors `Z` one after the other. -/
structure IsDeep (n : ℕ) (l : I → ℤ) : Prop where
  step : ∀ m < n, IsFusible (Z.tensorPower m) Z l
  pair : ∀ m, m + 1 < n → IsFusible (Z.tensorPower m) (Z.tensor Z) l
  inner : ∀ m, m + 1 < n → ∀ μ, (Z.tensorPower m).weightSpace μ ≠ ⊥ → IsFusible Z Z (l + μ)
  pos : ∀ m ≤ n, ∀ μ, (Z.tensorPower m).weightSpace μ ≠ ⊥ → ∀ i, 0 < (l + μ) i

/-- The tensor product of a list of vectors, the last factor first. -/
def powerVec : ∀ n, List Z.space → (Z.tensorPower n).space
  | 0, _ => (1 : k)
  | n + 1, [] => (0 : (Z.tensorPower n).space ⊗[k] Z.space)
  | n + 1, x :: xs => (powerVec n xs ⊗ₜ x : (Z.tensorPower n).space ⊗[k] Z.space)

/-- The product of a list splits off its first entry as the last factor. -/
theorem powerVec_cons (n : ℕ) (x : Z.space) (xs : List Z.space) :
    powerVec Z (n + 1) (x :: xs) = powerVec Z n xs ⊗ₜ[k] x := rfl

/-- The tensor product of a list is additive in each vector. -/
theorem powerVec_add (B A : List Z.space) (x y : Z.space) :
    powerVec Z (B.length + (A.length + 1)) (B ++ (x + y) :: A) =
      powerVec Z (B.length + (A.length + 1)) (B ++ x :: A) +
        powerVec Z (B.length + (A.length + 1)) (B ++ y :: A) := by
  induction B with
  | nil =>
    rw [List.length_nil, Nat.zero_add]
    exact TensorProduct.tmul_add _ _ _
  | cons b B ih =>
    rw [List.length_cons, Nat.succ_add]
    exact (congrArg (· ⊗ₜ[k] b) ih).trans (TensorProduct.add_tmul _ _ _)

/-- The tensor product of a list is homogeneous in each vector. -/
theorem powerVec_smul (B A : List Z.space) (r : k) (x : Z.space) :
    powerVec Z (B.length + (A.length + 1)) (B ++ (r • x) :: A) =
      r • powerVec Z (B.length + (A.length + 1)) (B ++ x :: A) := by
  induction B with
  | nil =>
    rw [List.length_nil, Nat.zero_add]
    exact TensorProduct.tmul_smul r _ _
  | cons b B ih =>
    rw [List.length_cons, Nat.succ_add]
    exact (congrArg (· ⊗ₜ[k] b) ih).trans (TensorProduct.smul_tmul' r _ b).symm

/-- The insertion of two neighbouring factors between lists of vectors. -/
def pairInsert : ∀ (n : ℕ), List Z.space → List Z.space →
    Z.space ⊗[k] Z.space →ₗ[k] (Z.tensorPower n).space
  | 0, _, _ => 0
  | 1, _, _ => 0
  | n + 2, [], A => (TensorProduct.assoc k (Z.tensorPower n).space Z.space Z.space).symm.toLinearMap
      ∘ₗ TensorProduct.mk k _ _ (powerVec Z n A)
  | n + 2, b :: B, A => (TensorProduct.mk k (Z.tensorPower (n + 1)).space Z.space).flip b
      ∘ₗ pairInsert (n + 1) B A

/-- A pair inserted after all the other factors. -/
theorem pairInsert_nil (n : ℕ) (A : List Z.space) (w : Z.space ⊗[k] Z.space) :
    pairInsert Z (n + 2) [] A w =
      (TensorProduct.assoc k (Z.tensorPower n).space Z.space Z.space).symm (powerVec Z n A ⊗ₜ w) :=
  rfl

/-- A pair inserted before a last factor. -/
theorem pairInsert_cons (n : ℕ) (b : Z.space) (B A : List Z.space) (w : Z.space ⊗[k] Z.space) :
    pairInsert Z (n + 2) (b :: B) A w = pairInsert Z (n + 1) B A w ⊗ₜ[k] b :=
  rfl

/-- An inserted product of two vectors is the product of the list. -/
theorem pairInsert_tmul (B A : List Z.space) (y z : Z.space) {n : ℕ}
    (hn : n = B.length + (A.length + 2)) :
    pairInsert Z n B A (y ⊗ₜ z) = powerVec Z n (B ++ z :: y :: A) := by
  induction B generalizing n with
  | nil =>
    obtain rfl : n = A.length + 2 := by simpa using hn
    rfl
  | cons b B ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    simp only [List.length_cons] at hn
    rw [pairInsert_cons]
    exact congrArg (· ⊗ₜ[k] b) (ih (by omega))

/-- The projection on the weight `ν` of the first `m` of `n` factors. -/
def prefixProj (m : ℕ) (ν : I → ℤ) : ∀ n, Module.End k (Z.tensorPower n).space
  | 0 => if m = 0 then (Z.tensorPower 0).weightProj ν else 1
  | n + 1 => if m = n + 1 then (Z.tensorPower (n + 1)).weightProj ν
      else if m ≤ n then (prefixProj m ν n).rTensor Z.space else 1

/-- The projection on a weight of all the factors is the weight projection. -/
theorem prefixProj_self (ν : I → ℤ) : ∀ n, prefixProj Z n ν n = (Z.tensorPower n).weightProj ν
  | 0 => by simp [prefixProj]
  | n + 1 => by simp [prefixProj]

/-- The projection on a weight of the first factors ignores a further factor. -/
theorem prefixProj_succ {m n : ℕ} (hm : m ≤ n) (ν : I → ℤ) :
    prefixProj Z m ν (n + 1) = (prefixProj Z m ν n).rTensor Z.space := by
  simp [prefixProj, hm, show m ≠ n + 1 by omega]
  rfl

variable {Z}

/-- A product of weight vectors has the sum of their weights. -/
theorem powerVec_mem {xs : List Z.space} {μs : List (I → ℤ)}
    (h : List.Forall₂ (fun x μ => x ∈ Z.weightSpace μ) xs μs) :
    powerVec Z xs.length xs ∈ (Z.tensorPower xs.length).weightSpace μs.sum := by
  induction h with
  | nil =>
    change (1 : k) ∈ ⨆ _ : (0 : I → ℤ) = 0, (⊤ : Submodule k k)
    simp
  | cons hx _ ih =>
    rw [List.sum_cons, add_comm]
    exact (Z.tensorPower _).tmul_mem_tensorWeightSpace Z ih hx

/-- A projection on a weight of a product whose first factor is a weight vector. -/
theorem weightProj_tmul {U V : WeightRepresentation D.weightLattice q} {μ : I → ℤ} {p : U.space}
    (hp : p ∈ U.weightSpace μ) (ρ : I → ℤ) (y : V.space) :
    (U.tensor V).weightProj (μ + ρ) (p ⊗ₜ[k] y) = p ⊗ₜ[k] V.weightProj ρ y := by
  refine LinearMap.congr_fun (f := (U.tensor V).weightProj (μ + ρ) ∘ₗ TensorProduct.mk k _ _ p)
    (g := TensorProduct.mk k _ _ p ∘ₗ V.weightProj ρ) (V.ext_weight fun ν z hz => ?_) y
  have hpz := U.tmul_mem_tensorWeightSpace V hp hz
  rcases eq_or_ne ν ρ with rfl | hne
  · simp [V.weightProj_self hz, (U.tensor V).weightProj_self (μ := μ + ν) hpz]
  · simp [V.weightProj_ne hne hz,
      (U.tensor V).weightProj_ne (fun e => hne (add_left_cancel e)) hpz]

/-- An endomorphism at one factor acts on that vector of the list. -/
theorem powerSingle_powerVec (g : Z ⟶ Z) (A : List Z.space) (x : Z.space) :
    ∀ (B : List Z.space) {n} (_ : n = B.length + (A.length + 1)) (hi : A.length < n),
      (powerSingle g n A.length hi).toLinearMap (powerVec Z n (B ++ x :: A)) =
        powerVec Z n (B ++ g.toLinearMap x :: A)
  | [], n, hn, hi => by
    obtain rfl : n = A.length + 1 := by simpa using hn
    rw [show powerSingle g (A.length + 1) A.length hi = tensorHom (𝟙 (Z.tensorPower A.length)) g
      from dif_pos rfl]
    rfl
  | b :: B, n, hn, hi => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [List.length_cons] at hn
    rw [show powerSingle g (m + 1) A.length hi =
        tensorHom (powerSingle g m A.length (by omega)) (𝟙 Z)
      from dif_neg (by omega)]
    exact congrArg (· ⊗ₜ[k] b) (powerSingle_powerVec g A x B (by omega) _)

/-- A projection on a weight of the first factors acts on the last of them. -/
theorem prefixProj_powerVec {A : List Z.space} {μ : I → ℤ}
    (hA : powerVec Z A.length A ∈ (Z.tensorPower A.length).weightSpace μ) (x : Z.space)
    (ρ : I → ℤ) :
    ∀ (B : List Z.space) {n} (_ : n = B.length + (A.length + 1)),
      prefixProj Z (A.length + 1) (μ + ρ) n (powerVec Z n (B ++ x :: A)) =
        powerVec Z n (B ++ Z.weightProj ρ x :: A)
  | [], n, hn => by
    obtain rfl : n = A.length + 1 := by simpa using hn
    rw [prefixProj_self]
    exact weightProj_tmul hA ρ x
  | b :: B, n, hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [List.length_cons] at hn
    rw [prefixProj_succ Z (by omega)]
    exact congrArg (· ⊗ₜ[k] b) (prefixProj_powerVec hA x ρ B (by omega))

variable (J : ∀ m, Module.End k ((Z.tensorPower m).space ⊗[k] Z.space))

/-- The iterated fusion. -/
def pathMap : ∀ n, Module.End k (Z.tensorPower n).space
  | 0 => 1
  | n + 1 => J n ∘ₗ (pathMap n).rTensor Z.space

/-- The recursion of the path coordinates on pure tensors. -/
theorem pathMap_tmul (n : ℕ) (p : (Z.tensorPower n).space) (b : Z.space) :
    pathMap J (n + 1) (p ⊗ₜ[k] b) = J n (pathMap J n p ⊗ₜ b) := rfl

namespace IsDeep

variable {L : WeightRepresentation D.weightLattice q} {l : I → ℤ} {v : L.space}
  {φ : L.space →ₗ[k] k} {n : ℕ}

/-- A smaller number of factors needs less depth. -/
theorem mono (hd : Z.IsDeep n l) {m : ℕ} (hm : m ≤ n) : Z.IsDeep m l :=
  ⟨fun j hj => hd.step j (by omega), fun j hj => hd.pair j (by omega),
    fun j hj => hd.inner j (by omega), fun j hj => hd.pos j (by omega)⟩

variable (hD : D.IsFiniteType) (hq : ∀ j : ℕ, 0 < j → q ^ j ≠ 1) (h : IsHighest L l v φ)
  (hd : Z.IsDeep n l) (hJ : ∀ m < n, IsFusion L (Z.tensorPower m) Z l φ (J m))

include hD hq h hd hJ

/-- The iterated fusion preserves weights. -/
theorem pathMap_mem {μ : I → ℤ} : ∀ {m}, m ≤ n → ∀ x ∈ (Z.tensorPower m).weightSpace μ,
    pathMap J m x ∈ (Z.tensorPower m).weightSpace μ
  | 0, _, x, hx => hx
  | m + 1, hm, x, hx => by
    refine IsHighest.IsFusion.map_mem h hD hq (hd.step m (by omega)) (hJ m (by omega)) _ ?_
    exact map_tensorWeightSpace (f := pathMap J m) (g := LinearMap.id)
      (fun ρ y hy => pathMap_mem (by omega) y hy) (fun _ _ hy => hy) μ x hx

/-- The iterated fusion is bijective. -/
theorem pathMap_bijective : ∀ {m}, m ≤ n → Function.Bijective (pathMap J m)
  | 0, _ => Function.bijective_id
  | m + 1, hm => by
    let e := LinearEquiv.ofBijective (pathMap J m) (pathMap_bijective (by omega))
    exact (IsHighest.IsFusion.bijective h hD hq (hd.step m (by omega)) (hJ m (by omega))).comp
      (LinearEquiv.rTensor Z.space e).bijective

/-- A morphism at one factor is itself in path coordinates. -/
theorem pathMap_powerSingle (g : Z ⟶ Z) : ∀ {m}, m ≤ n → ∀ (i : ℕ) (hi : i < m) x,
    (powerSingle g m i hi).toLinearMap (pathMap J m x) =
      pathMap J m ((powerSingle g m i hi).toLinearMap x)
  | m + 1, hm, i, hi, x => by
    have hl := hd.step m (by omega)
    have hj := hJ m (by omega)
    rcases eq_or_ne i m with rfl | e
    · have hdef : powerSingle g (i + 1) i hi = tensorHom (𝟙 (Z.tensorPower i)) g := dif_pos rfl
      rw [hdef]
      refine ((IsFusion.map_lTensor hD hq h hl hj g hj _).symm.trans ?_)
      refine congrArg (J i) ?_
      change _ = (pathMap J i).rTensor Z.space (g.toLinearMap.lTensor _ x)
      exact LinearMap.congr_fun ((LinearMap.lTensor_comp_rTensor ..).trans
        (LinearMap.rTensor_comp_lTensor ..).symm) x
    · have hi' : i < m := by omega
      have hdef : powerSingle g (m + 1) i hi = tensorHom (powerSingle g m i hi') (𝟙 Z) :=
        dif_neg e
      rw [hdef]
      refine ((IsFusion.map_rTensor hD hq h hl hj (powerSingle g m i hi') hl hj _).symm.trans ?_)
      refine congrArg (J m) (LinearMap.congr_fun (f := (powerSingle g m i hi').toLinearMap.rTensor _
        ∘ₗ (pathMap J m).rTensor Z.space) (g := (pathMap J m).rTensor Z.space ∘ₗ
          (powerSingle g m i hi').toLinearMap.rTensor _) ?_ x)
      exact TensorProduct.ext' fun p b => congrArg (· ⊗ₜ[k] b)
        (pathMap_powerSingle g (by omega) i hi' p)

/-- In path coordinates a morphism at two neighbours is its exchange at the weight of the factors
to their left. -/
theorem pathMap_powerPair (c : Z.tensor Z ⟶ Z.tensor Z) {A : List Z.space} {μ : I → ℤ}
    (hA : powerVec Z A.length A ∈ (Z.tensorPower A.length).weightSpace μ)
    (hμ : (Z.tensorPower A.length).weightSpace μ ≠ ⊥) {L' : WeightRepresentation D.weightLattice q}
    {v' : L'.space} {φ' : L'.space →ₗ[k] k} (h' : IsHighest L' (l + μ) v' φ')
    {J' : Module.End k (Z.space ⊗[k] Z.space)} (hJ' : IsFusion L' Z Z (l + μ) φ' J')
    {y z : Z.space} {w : Z.space ⊗[k] Z.space} (hw : J' w = c.toLinearMap (J' (y ⊗ₜ z))) :
    ∀ (B : List Z.space) {m}, m = B.length + (A.length + 2) → m ≤ n → ∀ hi : A.length + 1 < m,
      (powerPair c m A.length hi).toLinearMap (pathMap J m (powerVec Z m (B ++ z :: y :: A))) =
        pathMap J m (pairInsert Z m B A w) := by
  intro B
  induction B with
  | nil =>
    intro m hm hmn hi
    obtain rfl : m = A.length + 2 := by simpa using hm
    set p := powerVec Z A.length A
    obtain ⟨Jr, hJr⟩ := h.exists_isFusion (U := Z.tensorPower A.length) (U' := Z.tensor Z) hD hq
      (hd.pair _ (by omega))
    have key : ∀ t : Z.space ⊗[k] Z.space, pathMap J (A.length + 2)
        ((TensorProduct.assoc k (Z.tensorPower A.length).space Z.space Z.space).symm (p ⊗ₜ t)) =
        (TensorProduct.assoc k (Z.tensorPower A.length).space Z.space Z.space).symm
          (Jr (pathMap J A.length p ⊗ₜ J' t)) := fun t => by
      rw [← IsFusion.cocycle hD hq h (hd.step _ (by omega)) (hJ _ (by omega)) hμ h'
        (hd.inner _ (by omega) μ hμ) hJ' (hJ (A.length + 1) (by omega)) hJr
        (pathMap_mem J hD hq h hd hJ (by omega) p hA) t, LinearEquiv.symm_apply_apply]
      exact LinearMap.congr_fun
        (f := pathMap J (A.length + 2) ∘ₗ (TensorProduct.assoc k (Z.tensorPower A.length).space
          Z.space Z.space).symm.toLinearMap ∘ₗ TensorProduct.mk k _ _ p)
        (g := J (A.length + 1) ∘ₗ (J A.length ∘ₗ TensorProduct.mk k (Z.tensorPower A.length).space
          Z.space (pathMap J A.length p)).rTensor Z.space)
        (TensorProduct.ext' fun a b => rfl) t
    have hdef : powerPair c (A.length + 2) A.length hi =
        (associator (Z.tensorPower A.length) Z Z).hom ≫
          tensorHom (𝟙 (Z.tensorPower A.length)) c ≫
            (associator (Z.tensorPower A.length) Z Z).inv := dif_pos rfl
    rw [hdef, pairInsert_nil, List.nil_append, show powerVec Z (A.length + 2) (z :: y :: A) =
      (TensorProduct.assoc k (Z.tensorPower A.length).space Z.space Z.space).symm
        (p ⊗ₜ (y ⊗ₜ z)) from rfl, key, key]
    change (TensorProduct.assoc k (Z.tensorPower A.length).space Z.space Z.space).symm
      (c.toLinearMap.lTensor _ (TensorProduct.assoc k (Z.tensorPower A.length).space Z.space Z.space
        ((TensorProduct.assoc k (Z.tensorPower A.length).space Z.space Z.space).symm _))) = _
    rw [LinearEquiv.apply_symm_apply, hw]
    refine congrArg _ ?_
    rw [← LinearMap.lTensor_tmul]
    exact (IsFusion.map_lTensor hD hq h (hd.pair _ (by omega)) hJr c hJr _).symm
  | cons b B ih =>
    intro m hm hmn hi
    obtain ⟨m, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
    simp only [List.length_cons] at hm
    have hi' : A.length + 1 < m + 1 := by omega
    have hdef : powerPair c (m + 2) A.length hi =
        tensorHom (powerPair c (m + 1) A.length hi') (𝟙 Z) := dif_neg (by omega)
    rw [hdef, List.cons_append, powerVec_cons, pathMap_tmul, pairInsert_cons, pathMap_tmul,
      ← ih (by omega) (by omega) hi']
    exact (IsFusion.map_rTensor hD hq h (hd.step _ (by omega)) (hJ _ (by omega))
      (powerPair c (m + 1) A.length hi') (hd.step _ (by omega)) (hJ _ (by omega))
      (pathMap J (m + 1) (powerVec Z (m + 1) (B ++ z :: y :: A)) ⊗ₜ b)).symm

end IsDeep

end WeightRepresentation

end Canon
