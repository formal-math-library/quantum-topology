import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.Path
import Mathlib.RingTheory.Flat.Basic

/-!
# Singular vectors over a shifted highest weight

A morphism `f : L' ⟶ L ⊗ Z^{⊗e}` extends to `L' ⊗ Z^{⊗j} ⟶ L ⊗ Z^{⊗(e+j)}`, commuting with the
morphisms at neighbouring factors. When `f` sends the highest vector to a singular vector with
path coordinates `a`, the extension appends `a` in path coordinates.

## Main definitions

* `Canon.WeightRepresentation.powerAppend`: the product with a vector of the first factors.
* `Canon.WeightRepresentation.powerShift`: the extension of `f`.

## Main results

* `Canon.WeightRepresentation.powerShift_comp_pair`, `powerShift_pair`
* `Canon.WeightRepresentation.IsDeep.slice_powerShift`
-/

noncomputable section

open Finsupp CategoryTheory
open scoped TensorProduct

namespace Canon

universe u

variable {I : Type} {D : CartanDatum I} {k : Type u} [Field k] {q : kˣ}

namespace WeightRepresentation

variable {Z L L' : WeightRepresentation D.weightLattice q} {e : ℕ}

variable (Z e) in
/-- The product of a vector of `Z^{⊗e}`, as the first factors, with one of `Z^{⊗j}`. -/
def powerAppend : ∀ j,
    (Z.tensorPower e).space →ₗ[k] (Z.tensorPower j).space →ₗ[k] (Z.tensorPower (e + j)).space
  | 0 => (LinearMap.lsmul k (Z.tensorPower e).space).flip
  | j + 1 => LinearMap.rTensorHom Z.space ∘ₗ powerAppend j

/-- Appending does not touch the last factor. -/
theorem powerAppend_tmul (j : ℕ) (a : (Z.tensorPower e).space) (p : (Z.tensorPower j).space)
    (b : Z.space) : powerAppend Z e (j + 1) a (p ⊗ₜ[k] b) = powerAppend Z e j a p ⊗ₜ[k] b :=
  rfl

/-- Appending products of lists concatenates them. -/
theorem powerAppend_powerVec (A : List Z.space) : ∀ {j} (xs : List Z.space), xs.length = j →
    powerAppend Z e j (powerVec Z e A) (powerVec Z j xs) = powerVec Z (e + j) (xs ++ A)
  | 0, [], _ => one_smul k _
  | j + 1, x :: xs, h => congrArg (· ⊗ₜ[k] x) (powerAppend_powerVec A xs (by simpa using h))

/-- Appending a nonzero vector is injective. -/
theorem powerAppend_injective {a : (Z.tensorPower e).space} (ha : a ≠ 0) :
    ∀ j, Function.Injective (powerAppend Z e j a)
  | 0 => smul_left_injective k ha
  | j + 1 => Module.Flat.rTensor_preserves_injective_linearMap (powerAppend Z e j a)
      (powerAppend_injective ha j)

/-- Appending to a product of nonzero vectors is injective in the appended vector. -/
theorem powerAppend_powerVec_injective : ∀ {j} (xs : List Z.space), xs.length = j →
    (∀ x ∈ xs, x ≠ 0) → Function.Injective fun a => powerAppend Z e j a (powerVec Z j xs)
  | 0, [], _, _ => fun a b h => by
    exact (one_smul k a).symm.trans (h.trans (one_smul k b))
  | j + 1, x :: xs, hlen, hne => fun a b h => by
    refine powerAppend_powerVec_injective xs (by simpa using hlen)
      (fun y hy => hne y (List.mem_cons_of_mem _ hy)) ?_
    have hx : Function.Injective
        ((TensorProduct.mk k (Z.tensorPower (e + j)).space Z.space).flip x) := by
      obtain ⟨χ, hχ⟩ := Module.Projective.exists_dual_ne_zero k (hne x List.mem_cons_self)
      refine Function.Injective.of_comp
        (f := (TensorProduct.rid k _).toLinearMap ∘ₗ χ.lTensor _) fun y z hyz => ?_
      simpa [smul_right_injective _ hχ |>.eq_iff] using hyz
    exact hx h

/-- Appending a vector of weight `ξ` raises weights by `ξ`. -/
theorem powerAppend_mem {ξ : I → ℤ} {a : (Z.tensorPower e).space}
    (ha : a ∈ (Z.tensorPower e).weightSpace ξ) :
    ∀ {j} {μ : I → ℤ}, ∀ x ∈ (Z.tensorPower j).weightSpace μ,
    powerAppend Z e j a x ∈ (Z.tensorPower (e + j)).weightSpace (ξ + μ)
  | 0, μ, x, hx => by
    rcases eq_or_ne μ 0 with rfl | hμ
    · change (show k from x) • a ∈ (Z.tensorPower e).weightSpace (ξ + 0)
      rw [add_zero]
      exact Submodule.smul_mem _ (show k from x) ha
    · rw [show x = 0 from (Submodule.mem_bot k).1 (unit_weightSpace_eq_bot _ q hμ ▸ hx)]
      simp
  | j + 1, μ, x, hx => by
    refine (Z.tensorPower j).tensorWeightSpace_le Z
      (N := ((Z.tensorPower (e + (j + 1))).weightSpace (ξ + μ)).comap (powerAppend Z e (j + 1) a))
      (fun μ₁ ρ hμ p hp b hb => ?_) hx
    subst hμ
    rw [← add_assoc ξ μ₁ ρ]
    exact (Z.tensorPower (e + j)).tmul_mem_tensorWeightSpace Z (powerAppend_mem ha p hp) hb

variable (f : L' ⟶ L.tensor (Z.tensorPower e))

/-- The extension of `f` by `j` further factors. -/
def powerShift : ∀ j, L'.tensor (Z.tensorPower j) ⟶ L.tensor (Z.tensorPower (e + j))
  | 0 => (rightUnitor L').hom ≫ f
  | j + 1 => (associator L' (Z.tensorPower j) Z).inv ≫ tensorHom (powerShift j) (𝟙 Z) ≫
      (associator L (Z.tensorPower (e + j)) Z).hom

/-- The extension on a product with a last factor. -/
theorem powerShift_tmul (j : ℕ) (a : L'.space) (p : (Z.tensorPower j).space) (y : Z.space) :
    (powerShift f (j + 1)).toLinearMap (a ⊗ₜ[k] (p ⊗ₜ[k] y)) =
      ((TensorProduct.mk k (Z.tensorPower (e + j)).space Z.space).flip y).lTensor L.space
        ((powerShift f j).toLinearMap (a ⊗ₜ[k] p)) := by
  change TensorProduct.assoc k L.space _ Z.space
    ((powerShift f j).toLinearMap (a ⊗ₜ[k] p) ⊗ₜ[k] y) = _
  exact LinearMap.congr_fun
    (f := (TensorProduct.assoc k L.space _ Z.space).toLinearMap ∘ₗ
      (TensorProduct.mk k (L.space ⊗[k] (Z.tensorPower (e + j)).space) Z.space).flip y)
    (g := ((TensorProduct.mk k (Z.tensorPower (e + j)).space Z.space).flip y).lTensor L.space)
    (TensorProduct.ext' fun _ _ => rfl) _

variable (c : Z.tensor Z ⟶ Z.tensor Z)

/-- A morphism at two factors before the last leaves the last alone. -/
theorem powerPair_tmul {M i : ℕ} (h : i + 1 < M) (h' : i + 1 < M + 1)
    (r : (Z.tensorPower M).space) (y : Z.space) :
    (powerPair c (M + 1) i h').toLinearMap (r ⊗ₜ[k] y) =
      (powerPair c M i h).toLinearMap r ⊗ₜ[k] y := by
  obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  rw [show powerPair c (M + 1 + 1) i h' = tensorHom (powerPair c (M + 1) i h) (𝟙 Z) from
    dif_neg (by omega)]
  rfl

/-- A morphism at two of the first factors can be composed with `f`. -/
theorem powerShift_comp_pair {i : ℕ} (hi : i + 1 < e) : ∀ (j : ℕ) (h : i + 1 < e + j)
    (s : (L'.tensor (Z.tensorPower j)).space),
    (powerPair c (e + j) i h).toLinearMap.lTensor L.space ((powerShift f j).toLinearMap s) =
      (powerShift (f ≫ tensorHom (𝟙 L) (powerPair c e i hi)) j).toLinearMap s
  | 0, _, s => rfl
  | j + 1, h, s => by
    refine LinearMap.congr_fun (f := (powerPair c (e + (j + 1)) i h).toLinearMap.lTensor L.space
        ∘ₗ (powerShift f (j + 1)).toLinearMap)
      (g := (powerShift (f ≫ tensorHom (𝟙 L) (powerPair c e i hi)) (j + 1)).toLinearMap)
      (TensorProduct.ext (LinearMap.ext fun a => TensorProduct.ext' fun p y => ?_)) s
    change (powerPair c (e + (j + 1)) i h).toLinearMap.lTensor L.space
        ((powerShift f (j + 1)).toLinearMap (a ⊗ₜ[k] (p ⊗ₜ[k] y))) =
      (powerShift (f ≫ tensorHom (𝟙 L) (powerPair c e i hi)) (j + 1)).toLinearMap
        (a ⊗ₜ[k] (p ⊗ₜ[k] y))
    rw [powerShift_tmul, powerShift_tmul,
      ← powerShift_comp_pair hi j (by omega) (a ⊗ₜ[k] p)]
    exact LinearMap.congr_fun
      (f := (powerPair c (e + (j + 1)) i h).toLinearMap.lTensor L.space ∘ₗ
        ((TensorProduct.mk k (Z.tensorPower (e + j)).space Z.space).flip y).lTensor L.space)
      (g := ((TensorProduct.mk k (Z.tensorPower (e + j)).space Z.space).flip y).lTensor L.space ∘ₗ
        (powerPair c (e + j) i (by omega)).toLinearMap.lTensor L.space)
      (TensorProduct.ext' fun b r => congrArg (b ⊗ₜ[k] ·) (powerPair_tmul c _ _ r y)) _

/-- A morphism at two of the further factors commutes with the extension. -/
theorem powerShift_pair : ∀ (j i : ℕ) (hi : i + 1 < j) (h : e + i + 1 < e + j)
    (s : (L'.tensor (Z.tensorPower j)).space),
    (powerPair c (e + j) (e + i) h).toLinearMap.lTensor L.space
        ((powerShift f j).toLinearMap s) =
      (powerShift f j).toLinearMap ((powerPair c j i hi).toLinearMap.lTensor L'.space s)
  | 0, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | 1, _, hi, _, _ => absurd hi (by omega)
  | j + 2, i, hi, h, s => by
    refine LinearMap.congr_fun (f := (powerPair c (e + (j + 2)) (e + i) h).toLinearMap.lTensor
        L.space ∘ₗ (powerShift f (j + 2)).toLinearMap)
      (g := (powerShift f (j + 2)).toLinearMap ∘ₗ
        (powerPair c (j + 2) i hi).toLinearMap.lTensor L'.space)
      (TensorProduct.ext (LinearMap.ext fun a => ?_)) s
    rcases eq_or_ne i j with rfl | hne
    · refine TensorProduct.ext (TensorProduct.ext' fun p y => LinearMap.ext fun z => ?_)
      let ins : Z.space ⊗[k] Z.space →ₗ[k]
          (Z.tensorPower (e + i)).space →ₗ[k] (Z.tensorPower (e + (i + 2))).space :=
        (TensorProduct.mk k (Z.tensorPower (e + i)).space (Z.space ⊗[k] Z.space)).flip.compr₂
          (TensorProduct.assoc k (Z.tensorPower (e + i)).space Z.space Z.space).symm.toLinearMap
      set w := (powerShift f i).toLinearMap (a ⊗ₜ[k] p) with hw
      have hr : ∀ t : Z.space ⊗[k] Z.space,
          (powerShift f (i + 2)).toLinearMap
            (a ⊗ₜ[k] (TensorProduct.assoc k (Z.tensorPower i).space Z.space Z.space).symm
              (p ⊗ₜ[k] t)) = (ins t).lTensor L.space w := fun t => by
        refine LinearMap.congr_fun
          (f := (powerShift f (i + 2)).toLinearMap ∘ₗ TensorProduct.mk k L'.space _ a ∘ₗ
            (TensorProduct.assoc k (Z.tensorPower i).space Z.space Z.space).symm.toLinearMap ∘ₗ
              TensorProduct.mk k _ _ p)
          (g := LinearMap.applyₗ w ∘ₗ LinearMap.lTensorHom L.space ∘ₗ ins)
          (TensorProduct.ext' fun y' z' => ?_) t
        change (powerShift f (i + 2)).toLinearMap (a ⊗ₜ[k] ((p ⊗ₜ[k] y') ⊗ₜ[k] z')) = _
        refine (powerShift_tmul f (i + 1) a (p ⊗ₜ[k] y') z').trans ?_
        refine (congrArg _ (powerShift_tmul f i a p y')).trans ?_
        rw [← hw]
        exact LinearMap.congr_fun
          (f := ((TensorProduct.mk k (Z.tensorPower (e + (i + 1))).space Z.space).flip z').lTensor
            L.space ∘ₗ
              ((TensorProduct.mk k (Z.tensorPower (e + i)).space Z.space).flip y').lTensor L.space)
          (g := (ins (y' ⊗ₜ[k] z')).lTensor L.space) (TensorProduct.ext' fun b r => rfl) _
      change (powerPair c (e + (i + 2)) (e + i) h).toLinearMap.lTensor L.space
          ((powerShift f (i + 2)).toLinearMap
            (a ⊗ₜ[k] (TensorProduct.assoc k (Z.tensorPower i).space Z.space Z.space).symm
              (p ⊗ₜ[k] (y ⊗ₜ[k] z)))) =
        (powerShift f (i + 2)).toLinearMap (a ⊗ₜ[k]
          (powerPair c (i + 2) i hi).toLinearMap ((p ⊗ₜ[k] y) ⊗ₜ[k] z))
      rw [show powerPair c (i + 2) i hi = _ from dif_pos rfl,
        show powerPair c (e + (i + 2)) (e + i) h = _ from dif_pos rfl, hr]
      change _ = (powerShift f (i + 2)).toLinearMap (a ⊗ₜ[k]
        (TensorProduct.assoc k (Z.tensorPower i).space Z.space Z.space).symm
          (p ⊗ₜ[k] c.toLinearMap (y ⊗ₜ[k] z)))
      rw [hr]
      generalize w = w'
      exact LinearMap.congr_fun
        (f := ((associator (Z.tensorPower (e + i)) Z Z).hom ≫
          tensorHom (𝟙 (Z.tensorPower (e + i))) c ≫
            (associator (Z.tensorPower (e + i)) Z Z).inv).toLinearMap.lTensor L.space ∘ₗ
              (ins (y ⊗ₜ[k] z)).lTensor L.space)
        (g := (ins (c.toLinearMap (y ⊗ₜ[k] z))).lTensor L.space)
        (TensorProduct.ext' fun b r => rfl) w'
    · refine TensorProduct.ext' fun p y => ?_
      change (powerPair c (e + (j + 2)) (e + i) h).toLinearMap.lTensor L.space
          ((powerShift f (j + 2)).toLinearMap (a ⊗ₜ[k] (p ⊗ₜ[k] y))) =
        (powerShift f (j + 2)).toLinearMap (a ⊗ₜ[k]
          (powerPair c (j + 2) i hi).toLinearMap (p ⊗ₜ[k] y))
      rw [powerPair_tmul c (by omega) hi p y, powerShift_tmul, powerShift_tmul]
      refine Eq.trans ?_ (congrArg _ (powerShift_pair (j + 1) i (by omega) (by omega) (a ⊗ₜ[k] p)))
      exact LinearMap.congr_fun
        (f := (powerPair c (e + (j + 2)) (e + i) h).toLinearMap.lTensor L.space ∘ₗ
          ((TensorProduct.mk k (Z.tensorPower (e + (j + 1))).space Z.space).flip y).lTensor L.space)
        (g := ((TensorProduct.mk k (Z.tensorPower (e + (j + 1))).space Z.space).flip y).lTensor
            L.space ∘ₗ
          (powerPair c (e + (j + 1)) (e + i) (by omega)).toLinearMap.lTensor L.space)
        (TensorProduct.ext' fun b r => congrArg (b ⊗ₜ[k] ·) (powerPair_tmul c _ _ r y)) _

namespace IsDeep

variable {l ξ : I → ℤ} {v : L.space} {φ : L.space →ₗ[k] k} {n : ℕ}
  {J J' : ∀ m, Module.End k ((Z.tensorPower m).space ⊗[k] Z.space)}
  {v' : L'.space} {φ' : L'.space →ₗ[k] k}
  (hD : D.IsFiniteType) (hq : ∀ j : ℕ, 0 < j → q ^ j ≠ 1) (h : IsHighest L l v φ)
  (hJ : ∀ m < n, IsFusion L (Z.tensorPower m) Z l φ (J m))
  (h' : IsHighest L' (l + ξ) v' φ') {N : ℕ} (hd' : Z.IsDeep N (l + ξ))
  (hJ' : ∀ m < N, IsFusion L' (Z.tensorPower m) Z (l + ξ) φ' (J' m))
  {a : (Z.tensorPower e).space} (ha : a ∈ (Z.tensorPower e).weightSpace ξ)
  (hf : slice (Z.tensorPower e) φ (f.toLinearMap v') = pathMap J e a)

include hD hq h hJ h' hd' hJ' ha hf

/-- The extension appends the path coordinates. -/
theorem slice_powerShift : ∀ j, e + j ≤ n → j ≤ N → ∀ (μ : I → ℤ),
    ∀ x ∈ (Z.tensorPower j).weightSpace μ,
      ∀ s ∈ singular (L'.tensor (Z.tensorPower j)) (l + ξ + μ),
        slice (Z.tensorPower j) φ' s = pathMap J' j x →
          slice (Z.tensorPower (e + j)) φ ((powerShift f j).toLinearMap s) =
            pathMap J (e + j) (powerAppend Z e j a x) := by
  intro j
  induction j with
  | zero =>
    intro _ _ μ x _ s hs es
    obtain rfl : s = v' ⊗ₜ[k] x := h'.eq_of_lead (mem_singular.1 hs).2
      (fun i => by simp [tensorE_tmul, h'.E_eq_zero, show (Z.tensorPower 0).E i x = 0 from rfl])
      (es.trans (by simp [h'.apply_self, pathMap]))
    change slice (Z.tensorPower e) φ (f.toLinearMap ((show k from x) • v')) =
      pathMap J e ((show k from x) • a)
    rw [map_smul, map_smul, map_smul, hf]
  | succ j ih =>
    intro hjn hjN μ x hx s hs es
    suffices hex : ∃ s₀ ∈ singular (L'.tensor (Z.tensorPower (j + 1))) (l + ξ + μ),
        slice (Z.tensorPower (j + 1)) φ' s₀ = pathMap J' (j + 1) x ∧
          slice (Z.tensorPower (e + (j + 1))) φ ((powerShift f (j + 1)).toLinearMap s₀) =
            pathMap J (e + (j + 1)) (powerAppend Z e (j + 1) a x) by
      obtain ⟨s₀, hs₀, e₀, he⟩ := hex
      rwa [h'.eq_of_lead (mem_singular.1 hs).2 (mem_singular.1 hs₀).2 (es.trans e₀.symm)]
    refine (Z.tensorPower j).tensorWeightSpace_le Z (N :=
      { carrier := {x | ∃ s₀ ∈ singular (L'.tensor (Z.tensorPower (j + 1))) (l + ξ + μ),
          slice (Z.tensorPower (j + 1)) φ' s₀ = pathMap J' (j + 1) x ∧
            slice (Z.tensorPower (e + (j + 1))) φ ((powerShift f (j + 1)).toLinearMap s₀) =
              pathMap J (e + (j + 1)) (powerAppend Z e (j + 1) a x)}
        zero_mem' := ⟨0, zero_mem _, (map_zero _).trans (map_zero (pathMap J' (j + 1))).symm,
          ((congrArg _ (map_zero _)).trans (map_zero _)).trans
            (map_zero (pathMap J (e + (j + 1)) ∘ₗ powerAppend Z e (j + 1) a)).symm⟩
        add_mem' := fun {b b'} ⟨s₁, h₁, e₁, f₁⟩ ⟨s₂, h₂, e₂, f₂⟩ =>
          ⟨s₁ + s₂, add_mem h₁ h₂, by
            rw [map_add, e₁, e₂]; exact (map_add (pathMap J' (j + 1)) b b').symm, by
            rw [map_add, map_add, f₁, f₂]
            exact (map_add (pathMap J (e + (j + 1)) ∘ₗ powerAppend Z e (j + 1) a) b b').symm⟩
        smul_mem' := fun t b ⟨s₁, h₁, e₁, f₁⟩ =>
          ⟨t • s₁, Submodule.smul_mem _ t h₁, by
            rw [map_smul, e₁]; exact (map_smul (pathMap J' (j + 1)) t b).symm, by
            rw [map_smul, map_smul, f₁]
            exact (map_smul (pathMap J (e + (j + 1)) ∘ₗ powerAppend Z e (j + 1) a) t b).symm⟩ })
      (fun μ₁ ρ hμ p hp b hb => ?_) hx
    subst hμ
    by_cases hμ₁ : (Z.tensorPower j).weightSpace μ₁ = ⊥
    · rw [hμ₁, Submodule.mem_bot] at hp
      have h0 : p ⊗ₜ[k] b = (0 : (Z.tensorPower (j + 1)).space) := by
        rw [hp]; exact TensorProduct.zero_tmul _ b
      rw [h0]
      exact zero_mem _
    have hd₁ := hd'.step j (by omega)
    obtain ⟨L'', v'', φ'', h''⟩ := exists_isHighest (q := q) hD hq (hd₁.isDominant μ₁ hμ₁)
    obtain ⟨g, hg⟩ := (h'.bijective_lead hD hd₁.isBig_fst h'').2 (pathMap J' j p)
      (pathMap_mem J' hD hq h' hd' hJ' (by omega) p hp)
    obtain ⟨s', hs', hb'⟩ := h''.exists_singular hD (hd₁.isBig_snd μ₁ hμ₁) hb
    have hgs : g.toLinearMap v'' ∈ singular (L'.tensor (Z.tensorPower j)) (l + ξ + μ₁) :=
      map_singular g (mem_singular.2 ⟨h''.mem, h''.E_eq_zero⟩)
    have hG : slice (Z.tensorPower (e + j)) φ ((g ≫ powerShift f j).toLinearMap v'') =
        pathMap J (e + j) (powerAppend Z e j a p) :=
      ih (by omega) (by omega) μ₁ p hp _ hgs hg
    refine ⟨(tensorHom g (𝟙 Z) ≫ (associator L' (Z.tensorPower j) Z).hom).toLinearMap s',
      by rw [← add_assoc]; exact map_singular _ hs', ?_, ?_⟩
    · refine (slice_composite g s').trans ?_
      rw [← hJ' j (by omega) μ₁ ρ L'' v'' φ'' hμ₁ h'' g s' hs', hg, hb']
      rfl
    have hcomp : (tensorHom g (𝟙 Z) ≫ (associator L' (Z.tensorPower j) Z).hom) ≫
        powerShift f (j + 1) = tensorHom (g ≫ powerShift f j) (𝟙 Z) ≫
          (associator L (Z.tensorPower (e + j)) Z).hom := by
      refine WeightRepresentation.hom_ext (TensorProduct.ext' fun x y => ?_)
      simp only [comp_toLinearMap]
      change (powerShift f (j + 1)).toLinearMap
        (TensorProduct.assoc k _ _ _ (g.toLinearMap x ⊗ₜ y)) = _
      exact LinearMap.congr_fun
        (f := (powerShift f (j + 1)).toLinearMap ∘ₗ
          (TensorProduct.assoc k L'.space (Z.tensorPower j).space Z.space).toLinearMap ∘ₗ
            (TensorProduct.mk k (L'.space ⊗[k] (Z.tensorPower j).space) Z.space).flip y)
        (g := (TensorProduct.assoc k L.space (Z.tensorPower (e + j)).space Z.space).toLinearMap ∘ₗ
            (TensorProduct.mk k (L.space ⊗[k] (Z.tensorPower (e + j)).space) Z.space).flip y ∘ₗ
              (powerShift f j).toLinearMap)
        (TensorProduct.ext' fun b r => rfl) (g.toLinearMap x)
    refine (congrArg (slice (Z.tensorPower (e + (j + 1))) φ)
      (LinearMap.congr_fun (congrArg (fun g => g.toLinearMap) hcomp) s')).trans ?_
    refine (slice_composite (g ≫ powerShift f j) s').trans ?_
    by_cases hν : (Z.tensorPower (e + j)).weightSpace (ξ + μ₁) = ⊥
    · have h0 : powerAppend Z e j a p = 0 :=
        (Submodule.mem_bot k).1 (hν ▸ powerAppend_mem ha p hp)
      have hG0 : g ≫ powerShift f j = 0 := h''.hom_ext _ _ _
        (h.eq_of_lead (fun i => ((g ≫ powerShift f j).comm_E i v'').symm.trans
            (by rw [h''.E_eq_zero, map_zero]))
          (fun i => map_zero _) (by rw [hG, h0, map_zero]; exact (map_zero _).symm))
      rw [hG0, powerAppend_tmul, h0, TensorProduct.zero_tmul]
      refine Eq.trans ?_ (map_zero (pathMap J (e + (j + 1)))).symm
      rw [show slice (Z.tensorPower (e + j)) φ ∘ₗ
        (0 : L'' ⟶ L.tensor (Z.tensorPower (e + j))).toLinearMap = 0 from
          LinearMap.comp_zero _, LinearMap.rTensor_zero]
      rfl
    · have h3 : IsHighest L'' (l + (ξ + μ₁)) v'' φ'' := by rw [← add_assoc]; exact h''
      rw [← hJ (e + j) (by omega) (ξ + μ₁) ρ L'' v'' φ'' hν h3 (g ≫ powerShift f j) s'
        (by rw [← add_assoc]; exact hs'), hG, hb']
      rfl

end IsDeep

end WeightRepresentation

end Canon
