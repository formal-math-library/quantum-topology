/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Algebra.Homology.MatrixFactorization.ExteriorKoszul
import Canon.Lemmas.OblomkovRozansky.StabilisationOperators
import Canon.MatrixFactorization.Equivariant.Strict
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-!
# The factorization of a Koszul matrix with equivariant rows

If the group acts on the generators of a Koszul matrix so that both columns are invariant, up to the
degree `t`, then the exterior algebra on the generators with the Koszul differential is an
equivariant factorization without corrections.

## Main definitions

* `FurtherTheory.strictKoszul`: the factorization of such a matrix.
-/

noncomputable section

open MatrixFactorization OblomkovRozansky

namespace FurtherTheory

section Exterior

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- Contractions are natural. -/
theorem contractLeft_map (g : M →ₗ[ℂ] M) (β : M →ₗ[ℂ] ℂ) (v : ExteriorAlgebra ℂ M) :
    CliffordAlgebra.contractLeft β (ExteriorAlgebra.map g v) =
      ExteriorAlgebra.map g (CliffordAlgebra.contractLeft (β ∘ₗ g) v) := by
  induction v using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [AlgHom.commutes, CliffordAlgebra.contractLeft_algebraMap,
      CliffordAlgebra.contractLeft_algebraMap, map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | ι_mul x m hx =>
    have h1 : ExteriorAlgebra.map g (CliffordAlgebra.ι _ m) = CliffordAlgebra.ι _ (g m) :=
      ExteriorAlgebra.map_apply_ι g m
    rw [map_mul, h1, CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι_mul, hx,
      map_sub, map_smul, map_mul, h1, LinearMap.comp_apply]

/-- Contractions are odd. -/
theorem involute_contractLeft (β : M →ₗ[ℂ] ℂ) (v : ExteriorAlgebra ℂ M) :
    CliffordAlgebra.involute (CliffordAlgebra.contractLeft β v) =
      -CliffordAlgebra.contractLeft β (CliffordAlgebra.involute v) := by
  induction v using CliffordAlgebra.left_induction with
  | algebraMap r => simp [CliffordAlgebra.contractLeft_algebraMap]
  | add x y hx hy => simp only [map_add, hx, hy, neg_add]
  | ι_mul x m hx =>
    rw [CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul, map_mul, map_mul,
      CliffordAlgebra.involute_ι, hx, neg_mul, neg_mul, map_neg (CliffordAlgebra.contractLeft β),
      CliffordAlgebra.contractLeft_ι_mul, mul_neg, neg_neg, neg_neg]

/-- The parity commutes with maps of the generators. -/
theorem involute_map (g : M →ₗ[ℂ] M) (v : ExteriorAlgebra ℂ M) :
    CliffordAlgebra.involute (ExteriorAlgebra.map g v) =
      ExteriorAlgebra.map g (CliffordAlgebra.involute v) :=
  AlgHom.congr_fun (ExteriorAlgebra.hom_ext (f := CliffordAlgebra.involute.comp
    (ExteriorAlgebra.map g)) (g := (ExteriorAlgebra.map g).comp CliffordAlgebra.involute)
      (LinearMap.ext fun x => by simp)) v

end Exterior

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} {ι : Type} [Fintype ι]

/-- The action on an exterior algebra that extends an action on its generators. -/
def exteriorAction {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ρ : Representation ℂ (EquivGroup G n ℓ) M) :
    Representation ℂ (EquivGroup G n ℓ) (ExteriorAlgebra ℂ M) where
  toFun h := (ExteriorAlgebra.map (ρ h)).toLinearMap
  map_one' := by
    have h : ρ 1 = LinearMap.id := map_one ρ
    rw [h, ExteriorAlgebra.map_id]
    rfl
  map_mul' g h := by
    have e : ρ (g * h) = ρ g ∘ₗ ρ h := map_mul ρ g h
    rw [e, ← ExteriorAlgebra.map_comp_map]
    rfl

theorem exteriorAction_rational {M : Type*} [AddCommGroup M] [Module ℂ M]
    {ρ : Representation ℂ (EquivGroup G n ℓ) M} (hρ : IsRationalRep R₀ ρ) :
    IsRationalRep R₀ (exteriorAction ρ) := fun v => by
  induction v using CliffordAlgebra.left_induction with
  | algebraMap r =>
    simpa [exteriorAction] using const_mem_regularMaps (R := equivGroupRing R₀ n ℓ)
      (algebraMap ℂ (ExteriorAlgebra ℂ M) r)
  | add x y hx hy => simpa only [map_add, Pi.add_def] using add_mem hx hy
  | ι_mul x m hx =>
    refine (congrArg (· ∈ regularMaps (equivGroupRing R₀ n ℓ) (ExteriorAlgebra ℂ M))
      (funext fun h => ?_)).mp (bilinear_mem_regularMaps (LinearMap.mul ℂ (ExteriorAlgebra ℂ M))
        (linearMap_comp_mem_regularMaps (ExteriorAlgebra.ι ℂ) (hρ m)) hx)
    have h1 : ExteriorAlgebra.map (ρ h) (CliffordAlgebra.ι 0 m) = ExteriorAlgebra.ι ℂ (ρ h m) :=
      ExteriorAlgebra.map_apply_ι _ m
    exact ((map_mul (ExteriorAlgebra.map _) _ x).trans (congrArg (· * _) h1)).symm

/-- The action by characters of the generators. -/
def characterAction (c : ι → EquivGroup G n ℓ →* ℂˣ) :
    Representation ℂ (EquivGroup G n ℓ) (ι → ℂ) where
  toFun h := LinearMap.mulLeft ℂ fun k => (c k h : ℂ)
  map_one' := by
    ext
    simp
  map_mul' g h := by
    ext
    simp [mul_assoc]

theorem characterAction_rational {c : ι → EquivGroup G n ℓ →* ℂˣ}
    (hc : ∀ k, (fun h => (c k h : ℂ)) ∈ equivGroupRing R₀ n ℓ) :
    IsRationalRep R₀ (characterAction c) := fun v => by
  classical
  rw [show (fun h => characterAction c h v) = ∑ k, fun h => (c k h : ℂ) • Pi.single k (v k) by
    funext h k
    simp [characterAction, Pi.single_apply]]
  exact sum_mem fun k _ => smul_vec_mem_regularMaps (hc k) _

/-- The action on an exterior algebra by characters of the generators. -/
abbrev exteriorRep (c : ι → EquivGroup G n ℓ →* ℂˣ) :
    Representation ℂ (EquivGroup G n ℓ) (ExteriorAlgebra ℂ (ι → ℂ)) :=
  exteriorAction (characterAction c)

theorem exteriorRep_rational {c : ι → EquivGroup G n ℓ →* ℂˣ}
    (hc : ∀ k, (fun h => (c k h : ℂ)) ∈ equivGroupRing R₀ n ℓ) :
    IsRationalRep R₀ (exteriorRep c) :=
  exteriorAction_rational (characterAction_rational hc)

/-- The Koszul differential with the columns `a` and `b`. -/
def koszulMap (a b : ι → ℂ) : ExteriorAlgebra ℂ (ι → ℂ) →ₗ[ℂ] ExteriorAlgebra ℂ (ι → ℂ) :=
  LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ a) +
    CliffordAlgebra.contractLeft (∑ k, b k • LinearMap.proj k)

/-- It is the differential of the Koszul factorization of the two columns. -/
theorem exteriorKoszul_apply (a b : ι → ℂ) :
    let K := Duplex.exteriorKoszulFactorization (LinearMap.toSpanSingleton ℂ (ι → ℂ) a)
      (∑ k, b k • LinearMap.proj k)
    (∀ v, (K.d₀ v).1 = koszulMap a b v.1) ∧ ∀ v, (K.d₁ v).1 = koszulMap a b v.1 :=
  ⟨fun v => congrArg (koszulMap · b v.1) (one_smul ℂ a),
    fun v => congrArg (koszulMap · b v.1) (one_smul ℂ a)⟩

/-- A change of the generators that multiplies the columns by `μ` does so with the differential. -/
theorem koszulMap_map {a b a' b' : ι → ℂ} {g : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)} {μ : ℂ}
    (ha : a' = μ • g a) (hb : ∀ v, ∑ k, b' k * g v k = μ * ∑ k, b k * v k)
    (v : ExteriorAlgebra ℂ (ι → ℂ)) :
    koszulMap a' b' (ExteriorAlgebra.map g v) = μ • ExteriorAlgebra.map g (koszulMap a b v) := by
  have h1 : ExteriorAlgebra.ι ℂ a' = μ • ExteriorAlgebra.map g (ExteriorAlgebra.ι ℂ a) := by
    rw [ExteriorAlgebra.map_apply_ι, ← map_smul, ha]
  have h2 : (∑ k, b' k • LinearMap.proj k : (ι → ℂ) →ₗ[ℂ] ℂ) ∘ₗ g =
      μ • ∑ k, b k • LinearMap.proj k := LinearMap.ext fun x => by
    simpa only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, smul_eq_mul] using hb x
  rw [koszulMap, LinearMap.add_apply, LinearMap.mulLeft_apply, contractLeft_map, h1, h2,
    koszulMap, LinearMap.add_apply, LinearMap.mulLeft_apply, map_add, map_mul, smul_add,
    smul_mul_assoc, map_smul, LinearMap.smul_apply, map_smul]

theorem koszulMap_exteriorRep {a b a' b' : ι → ℂ} {c : ι → EquivGroup G n ℓ →* ℂˣ}
    {h : EquivGroup G n ℓ} {μ : ℂ} (ha : ∀ k, a' k = μ * c k h * a k)
    (hb : ∀ k, c k h * b' k = μ * b k) (v : ExteriorAlgebra ℂ (ι → ℂ)) :
    koszulMap a' b' (exteriorRep c h v) = μ • exteriorRep c h (koszulMap a b v) :=
  koszulMap_map (g := LinearMap.mulLeft ℂ fun k => (c k h : ℂ))
    (funext fun k => (ha k).trans (mul_assoc _ _ _)) (fun x => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      show b' k * (c k h * x k) = _
      linear_combination x k * hb k) v

theorem koszulMap_mem_regularMaps {R : Subalgebra ℂ (S.Point → ℂ)} {a b : ι → S.Point → ℂ}
    (ha : ∀ k, a k ∈ R) (hb : ∀ k, b k ∈ R) (v : ExteriorAlgebra ℂ (ι → ℂ)) :
    (fun z => koszulMap (fun k => a k z) (fun k => b k z) v) ∈
      regularMaps R (ExteriorAlgebra ℂ (ι → ℂ)) := by
  classical
  rw [show (fun z => koszulMap (fun k => a k z) (fun k => b k z) v) =
      (∑ k, fun z => a k z • (ExteriorAlgebra.ι ℂ (Pi.single k 1) * v)) +
        ∑ k, fun z => b k z • CliffordAlgebra.contractLeft (LinearMap.proj k) v by
    funext z
    have h : (fun k => a k z) = ∑ k, a k z • Pi.single k 1 := by
      funext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [koszulMap, h]
    simp [Finset.sum_apply, Finset.sum_mul]]
  exact add_mem (sum_mem fun k _ => smul_vec_mem_regularMaps (ha k) _)
    (sum_mem fun k _ => smul_vec_mem_regularMaps (hb k) _)

theorem involute_koszulMap (a b : ι → ℂ) (v : ExteriorAlgebra ℂ (ι → ℂ)) :
    CliffordAlgebra.involute (koszulMap a b v) = -koszulMap a b (CliffordAlgebra.involute v) := by
  have h : CliffordAlgebra.involute (ExteriorAlgebra.ι ℂ a) = -ExteriorAlgebra.ι ℂ a :=
    CliffordAlgebra.involute_ι a
  rw [koszulMap, LinearMap.add_apply, LinearMap.mulLeft_apply, map_add, map_mul, h,
    involute_contractLeft, neg_mul, ← neg_add]
  rfl

/-- The factorization of a free module with an action and two elements, of it and of its dual, that
the group multiplies by the degree `t`. -/
def strictKoszul {a b : ι → S.Point → ℂ} {ρ : Representation ℂ (EquivGroup G n ℓ) (ι → ℂ)}
    (hρ : IsRationalRep R₀ ρ) (ha : ∀ k, a k ∈ S.ring) (hb : ∀ k, b k ∈ S.ring)
    (hρa : ∀ h z, (fun k => a k (h • z)) = (h.2.2.2 : ℂ) • ρ h fun k => a k z)
    (hρb : ∀ h z v, ∑ k, b k (h • z) * ρ h v k = h.2.2.2 * ∑ k, b k z * v k)
    (hsum : ∀ z, ∑ k, a k z * b k z = F z) : MixedFactorization S F :=
  EquivariantFactorization.ofStrict S F (exteriorAction ρ) (exteriorAction_rational hρ)
    CliffordAlgebra.involute.toLinearMap CliffordAlgebra.involute_involute
    (fun h v => involute_map _ v) (fun z => koszulMap (fun k => a k z) fun k => b k z)
    (koszulMap_mem_regularMaps ha hb) (fun z v => involute_koszulMap _ _ v)
    (fun s z v => koszulMap_map (hρa _ z) (hρb _ z) v)
    (fun r t z v => (koszulMap_map (hρa _ z) (hρb _ z) v).trans (one_smul ℂ _))
    (fun z v => (CliffordAlgebra.wedge_add_contract_sq _ _ v).trans (by
      rw [← hsum z]
      simp [mul_comm]))

/-- Its differential. -/
theorem strictKoszul_diff {a b : ι → S.Point → ℂ}
    {ρ : Representation ℂ (EquivGroup G n ℓ) (ι → ℂ)} (hρ : IsRationalRep R₀ ρ)
    (ha : ∀ k, a k ∈ S.ring) (hb : ∀ k, b k ∈ S.ring)
    (hρa : ∀ h z, (fun k => a k (h • z)) = (h.2.2.2 : ℂ) • ρ h fun k => a k z)
    (hρb : ∀ h z v, ∑ k, b k (h • z) * ρ h v k = h.2.2.2 * ∑ k, b k z * v k)
    (hsum : ∀ z, ∑ k, a k z * b k z = F z) (z : S.Point) (v : ExteriorAlgebra ℂ (ι → ℂ)) :
    (strictKoszul hρ ha hb hρa hρb hsum).diff ∅ z v =
      koszulMap (fun k => a k z) (fun k => b k z) v := by
  show Forms.single ∅ (fun z => koszulMap (fun k => a k z) fun k => b k z) ∅ z v = _
  rw [Forms.single_apply_self]

/-- It has no corrections. -/
theorem strictKoszul_correction {a b : ι → S.Point → ℂ}
    {ρ : Representation ℂ (EquivGroup G n ℓ) (ι → ℂ)} (hρ : IsRationalRep R₀ ρ)
    (ha : ∀ k, a k ∈ S.ring) (hb : ∀ k, b k ∈ S.ring)
    (hρa : ∀ h z, (fun k => a k (h • z)) = (h.2.2.2 : ℂ) • ρ h fun k => a k z)
    (hρb : ∀ h z v, ∑ k, b k (h • z) * ρ h v k = h.2.2.2 * ∑ k, b k z * v k)
    (hsum : ∀ z, ∑ k, a k z * b k z = F z) {T : Finset (Root n ℓ)} (hT : T ≠ ∅) :
    (strictKoszul hρ ha hb hρa hρb hsum).diff T = 0 :=
  Forms.single_apply_ne hT _

end FurtherTheory
