/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.EquivariantConstantMap
import Canon.Lemmas.OblomkovRozansky.PushInvariants
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The projection formula for equivariant factorizations

A factor pulled back from the target commutes with the derived quotient along a projection: on
the left of the pushed factor with the sign of its parity, on the right with no sign.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `MatrixFactorization.BorelSpace.Projection.isConstantMap_tensorFibre`: the formula with the
  pushed factor on the left.
* `MatrixFactorization.BorelSpace.Projection.isConstantMap_tensorFibreRight`: on the right.
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

/-- Powers of an involution that commutes with a map commute with it. -/
theorem pow_apply_comm {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : W →ₗ[ℂ] W}
    {f : W →ₗ[ℂ] W} (h : ∀ w, σ (f w) = f (σ w)) (k : ℕ) (w : W) :
    (σ ^ k) (f w) = f ((σ ^ k) w) := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih => rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply, h, ih]

/-- Powers of an involution are involutions. -/
theorem pow_pow_apply {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : W →ₗ[ℂ] W}
    (hσ : ∀ w, σ (σ w) = w) (k : ℕ) (w : W) : (σ ^ k) ((σ ^ k) w) = w := by
  rw [← Module.End.mul_apply, ← pow_add,
    involution_pow_eq hσ (show (k + k) % 2 = 0 % 2 by omega), pow_zero, Module.End.one_apply]

namespace BorelSpace.Projection

variable {S' : BorelSpace G R₀ n (ℓ + 1)} {S : BorelSpace G R₀ n ℓ} (P : Projection S' S)
  {W W' : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {U : Type} [AddCommGroup U] [Module ℂ U]
  (ρ : Representation ℂ (EquivGroup G n (ℓ + 1)) W)
  {ρ' : Representation ℂ (EquivGroup G n (ℓ + 1)) W'}
  (θ : Representation ℂ (EquivGroup G n ℓ) U)

/-- The torus of the forgotten copy acts trivially on a representation of the other copies. -/
theorem pullRep_copyTorus (c : Fin n → ℂˣ) (u : U) :
    P.toMorphism.pullRep θ (strongIncl G n (ℓ + 1) (copyTorus G P.copy c)) u = u := by
  rw [MonoidHom.comp_apply, show restrictHom G n P.toMorphism.copies
      (strongIncl G n (ℓ + 1) (copyTorus G P.copy c)) = 1 from restrictHom_copyTorus P.copy c,
    map_one, Module.End.one_apply]

/-- The other copies act on a pulled back representation as they do. -/
theorem pullRep_extendHom (h : EquivGroup G n ℓ) :
    P.toMorphism.pullRep θ (extendHom G n P.copy h) = θ h := by
  rw [MonoidHom.comp_apply, show restrictHom G n P.toMorphism.copies (extendHom G n P.copy h) = h
    from restrictHom_extendHom P.copy h]

variable {ρ} in
/-- A family of intertwiners, one for each set of generators, applied to invariant forms on the
fibre. -/
def fibreFamily (e : Finset (Root n 1) → W →ₗ[ℂ] W')
    (he : ∀ V h w, e V (ρ h w) = ρ' h (e V w)) : P.fibreModule ρ →ₗ[ℂ] P.fibreModule ρ' where
  toFun w := ⟨fun V y => e V (w.1 V y), fun V => linearMap_comp_mem_regularMaps (e V) (w.2.1 V),
    fun c => funext fun V => funext fun y => by
      have h := congrFun (congrFun (w.2.2 c) V) y
      simp only [torusAction] at h ⊢
      rw [← he, ← map_smul, h]⟩
  map_add' v w := Subtype.ext (funext fun V => funext fun y => by simp)
  map_smul' r w := Subtype.ext (funext fun V => funext fun y => by simp)

/-- An invariant form on the fibre times a vector. -/
def tensorFibreMk : P.fibreModule ρ →ₗ[ℂ] U →ₗ[ℂ]
    P.fibreModule (ρ.tprod (P.toMorphism.pullRep θ)) :=
  LinearMap.mk₂ ℂ (fun w u => ⟨fun V y => w.1 V y ⊗ₜ[ℂ] u,
      fun V => linearMap_comp_mem_regularMaps ((TensorProduct.mk ℂ W U).flip u) (w.2.1 V),
      fun c => funext fun V => funext fun y => by
        have h := congrFun (congrFun (w.2.2 c) V) y
        simp only [torusAction] at h ⊢
        rw [Representation.tprod_apply, TensorProduct.map_tmul, pullRep_copyTorus,
          TensorProduct.smul_tmul', h]⟩)
    (fun w w' u => Subtype.ext (funext fun V => funext fun y => TensorProduct.add_tmul _ _ _))
    (fun r w u => Subtype.ext (funext fun V => funext fun y =>
      (TensorProduct.smul_tmul' r _ _).symm))
    (fun w u u' => Subtype.ext (funext fun V => funext fun y => TensorProduct.tmul_add _ _ _))
    (fun r w u => Subtype.ext (funext fun V => funext fun y => TensorProduct.tmul_smul r _ _))

/-- Invariant forms on the fibre times a representation of the other copies, as invariant forms
with values in the tensor product. -/
def tensorFibre : P.fibreModule ρ ⊗[ℂ] U →ₗ[ℂ] P.fibreModule (ρ.tprod (P.toMorphism.pullRep θ)) :=
  TensorProduct.lift (P.tensorFibreMk ρ θ)

@[simp] theorem tensorFibre_tmul (w : P.fibreModule ρ) (u : U) (V : Finset (Root n 1))
    (y : P.fibre.Point) : (P.tensorFibre ρ θ (w ⊗ₜ[ℂ] u)).1 V y = w.1 V y ⊗ₜ[ℂ] u :=
  rfl

/-- The coordinate of a vector of the second factor. -/
private def coordMap {ι : Type} (b : Module.Basis ι ℂ U) (j : ι) : W ⊗[ℂ] U →ₗ[ℂ] W :=
  (TensorProduct.rid ℂ W).toLinearMap ∘ₗ (b.coord j).lTensor W

theorem tensorFibre_injective : Function.Injective (P.tensorFibre ρ θ) := by
  classical
  let b := Module.Free.chooseBasis ℂ U
  refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
  obtain ⟨f, rfl⟩ := (TensorProduct.equivFinsuppOfBasisRight b).symm.surjective t
  rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply] at ht ⊢
  suffices hf : f = 0 by simp [hf]
  refine Finsupp.ext fun j => Subtype.ext (funext fun V => funext fun y => ?_)
  have h := congrArg (coordMap (W := W) b j)
    (congrFun (congrFun (congrArg Subtype.val ht) V) y)
  rw [Finsupp.sum, map_sum, Submodule.coe_sum, Finset.sum_apply, Finset.sum_apply, map_sum] at h
  simp only [tensorFibre_tmul, coordMap, LinearMap.comp_apply, LinearMap.lTensor_tmul,
    LinearEquiv.coe_coe, TensorProduct.rid_tmul, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply, ite_smul, one_smul, zero_smul] at h
  rw [Finset.sum_ite_eq'] at h
  by_cases hj : j ∈ f.support
  · simpa [hj] using h
  · simp [Finsupp.notMem_support_iff.1 hj]

theorem tensorFibre_surjective : Function.Surjective (P.tensorFibre ρ θ) := by
  classical
  intro g
  let b := Module.Free.chooseBasis ℂ U
  have hfin : ∀ V, ∃ J : Finset (Module.Free.ChooseBasisIndex ℂ U),
      ∀ y j, j ∉ J → coordMap (W := W) b j (g.1 V y) = 0 := fun V => by
    refine regularMaps_induction (P := fun f => ∃ J : Finset (Module.Free.ChooseBasisIndex ℂ U),
      ∀ y j, j ∉ J → coordMap (W := W) b j (f y) = 0) (g.2.1 V) (fun a _ v => ?_)
      fun f f' hf hf' => ?_
    · obtain ⟨c, hc⟩ := (TensorProduct.equivFinsuppOfBasisRight b).symm.surjective v
      refine ⟨c.support, fun y j hj => ?_⟩
      rw [map_smul, ← hc, TensorProduct.equivFinsuppOfBasisRight_symm_apply, Finsupp.sum, map_sum]
      refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun i hi => ?_)
      simp [coordMap, show i ≠ j from fun h => hj (h ▸ hi)]
    · obtain ⟨J, hJ⟩ := hf
      obtain ⟨J', hJ'⟩ := hf'
      refine ⟨J ∪ J', fun y j hj => ?_⟩
      rw [Finset.mem_union, not_or] at hj
      simp [hJ y j hj.1, hJ' y j hj.2]
  choose J hJ using hfin
  let K := Finset.univ.biUnion J
  let part : Module.Free.ChooseBasisIndex ℂ U → P.fibreModule ρ := fun j =>
    ⟨fun V y => coordMap (W := W) b j (g.1 V y),
      fun V => linearMap_comp_mem_regularMaps _ (g.2.1 V),
          fun c => funext fun V => funext fun y => by
        have h := congrFun (congrFun (g.2.2 c) V) y
        simp only [torusAction] at h ⊢
        conv_rhs => rw [← h]
        rw [map_smul]
        congr 1
        generalize g.1 V _ = v
        induction v using TensorProduct.induction_on with
        | zero => simp
        | tmul a u =>
          rw [Representation.tprod_apply, TensorProduct.map_tmul, pullRep_copyTorus]
          simp [coordMap]
        | add v v' hv hv' => simp only [map_add, hv, hv']⟩
  refine ⟨∑ j ∈ K, part j ⊗ₜ[ℂ] b j, Subtype.ext (funext fun V => funext fun y => ?_)⟩
  rw [map_sum, Submodule.coe_sum, Finset.sum_apply, Finset.sum_apply]
  simp only [tensorFibre_tmul]
  obtain ⟨c, hc⟩ := (TensorProduct.equivFinsuppOfBasisRight b).symm.surjective (g.1 V y)
  have hcoord : ∀ j, coordMap (W := W) b j (g.1 V y) = c j := fun j => by
    rw [← hc, TensorProduct.equivFinsuppOfBasisRight_symm_apply, Finsupp.sum, map_sum,
      Finset.sum_eq_single j (fun i _ hi => by simp [coordMap, hi])
        (fun hj => by simp [Finsupp.notMem_support_iff.1 hj])]
    simp [coordMap]
  show ∑ j ∈ K, coordMap (W := W) b j (g.1 V y) ⊗ₜ[ℂ] b j = g.1 V y
  conv_rhs => rw [← hc, TensorProduct.equivFinsuppOfBasisRight_symm_apply]
  rw [Finsupp.sum_of_support_subset c (s := K) (fun j hj => ?_) _ (fun i _ => by simp)]
  · exact Finset.sum_congr rfl fun j _ => by rw [hcoord]
  · by_contra h
    refine Finsupp.mem_support_iff.1 hj ?_
    rw [← hcoord]
    exact hJ V y j fun hV => h (Finset.mem_biUnion.2 ⟨V, Finset.mem_univ _, hV⟩)

/-- The projection formula on representations, as an equivalence. -/
def tensorFibreEquiv :
    P.fibreModule ρ ⊗[ℂ] U ≃ₗ[ℂ] P.fibreModule (ρ.tprod (P.toMorphism.pullRep θ)) :=
  LinearEquiv.ofBijective (P.tensorFibre ρ θ)
    ⟨P.tensorFibre_injective ρ θ, P.tensorFibre_surjective ρ θ⟩

/-- The exchange of the factors, with the sign of the parity of the factor that passes the
generators of the fibre. -/
def swapFibreEquiv (τ : U →ₗ[ℂ] U) (hτ : ∀ u, τ (τ u) = u)
    (hτθ : ∀ h u, τ (θ h u) = θ h (τ u)) :
    P.fibreModule (ρ.tprod (P.toMorphism.pullRep θ)) ≃ₗ[ℂ]
      P.fibreModule ((P.toMorphism.pullRep θ).tprod ρ) :=
  LinearEquiv.ofLinearMap
    (P.fibreFamily (fun V => (τ ^ V.card).rTensor W ∘ₗ (TensorProduct.comm ℂ W U).toLinearMap)
      fun V h t => by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul a u =>
          simp [Representation.tprod_apply,
            pow_apply_comm (hτθ _)]
        | add t t' ht ht' => simp only [map_add, ht, ht'])
    (P.fibreFamily (fun V => (TensorProduct.comm ℂ U W).toLinearMap ∘ₗ (τ ^ V.card).rTensor W)
      fun V h t => by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul u a =>
          simp [Representation.tprod_apply,
            pow_apply_comm (hτθ _)]
        | add t t' ht ht' => simp only [map_add, ht, ht'])
    (LinearMap.ext fun g => Subtype.ext (funext fun V => funext fun y => by
      show (τ ^ V.card).rTensor W (TensorProduct.comm ℂ W U (TensorProduct.comm ℂ U W
        ((τ ^ V.card).rTensor W (g.1 V y)))) = g.1 V y
      generalize g.1 V y = t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul u a => simp [pow_pow_apply hτ]
      | add t t' ht ht' => simp only [map_add, ht, ht']))
    (LinearMap.ext fun g => Subtype.ext (funext fun V => funext fun y => by
      show TensorProduct.comm ℂ U W ((τ ^ V.card).rTensor W ((τ ^ V.card).rTensor W
        (TensorProduct.comm ℂ W U (g.1 V y)))) = g.1 V y
      generalize g.1 V y = t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a u => simp [pow_pow_apply hτ]
      | add t t' ht ht' => simp only [map_add, ht, ht']))

/-- The projection formula on representations with the pushed factor on the right. -/
def tensorFibreRightEquiv (τ : U →ₗ[ℂ] U) (hτ : ∀ u, τ (τ u) = u)
    (hτθ : ∀ h u, τ (θ h u) = θ h (τ u)) :
    U ⊗[ℂ] P.fibreModule ρ ≃ₗ[ℂ] P.fibreModule ((P.toMorphism.pullRep θ).tprod ρ) :=
  (TensorProduct.comm ℂ U _).trans ((P.tensorFibreEquiv ρ θ).trans (P.swapFibreEquiv ρ θ τ hτ hτθ))

@[simp] theorem tensorFibreEquiv_tmul (w : P.fibreModule ρ) (u : U) (V : Finset (Root n 1))
    (y : P.fibre.Point) : (P.tensorFibreEquiv ρ θ (w ⊗ₜ[ℂ] u)).1 V y = w.1 V y ⊗ₜ[ℂ] u :=
  rfl

@[simp] theorem tensorFibreRightEquiv_tmul (τ : U →ₗ[ℂ] U) (hτ : ∀ u, τ (τ u) = u)
    (hτθ : ∀ h u, τ (θ h u) = θ h (τ u)) (u : U) (w : P.fibreModule ρ) (V : Finset (Root n 1))
    (y : P.fibre.Point) :
    (P.tensorFibreRightEquiv ρ θ τ hτ hτθ (u ⊗ₜ[ℂ] w)).1 V y =
      (τ ^ V.card) u ⊗ₜ[ℂ] w.1 V y :=
  rfl

/-! ### Flattening a product with a pulled back factor -/

variable {ρ θ}

omit [Module ℂ U] in
theorem comap_apply_join (m : Finset (Root n ℓ) → S.Point → U) (U₀ : Finset (Root n ℓ))
    (V : Finset (Root n 1)) (z : S'.Point) :
    P.toMorphism.comap m (Root.join P.copy U₀ V) z =
      if V = ∅ then m U₀ (P.equiv z).1 else 0 := by
  by_cases hV : V = ∅
  · subst hV
    rw [if_pos rfl, show Root.join P.copy U₀ ∅ = U₀.map (Root.mapCopy P.toMorphism.copies) by
      simp [Root.join]; rfl, Morphism.comap, Forms.comap_apply_map]
    rfl
  · rw [if_neg hV, Morphism.comap, Forms.comap_apply_of_forall_ne _ _ fun A hA => ?_]
    · rfl
    obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.2 hV
    have := hA ▸ (Root.inner_mem_join P.copy).2 hb
    obtain ⟨a, -, ha⟩ := Finset.mem_map.1 this
    exact Root.outer_ne_inner P.copy a b ha

theorem flattenFibre_zero : P.flattenFibre ρ (0 : Finset (Root n ℓ) → S.Point → _) = 0 :=
  P.flatten_zero

/-- Flattening an exterior product with a factor on the target. -/
theorem flattenFibre_tensor {σ : W →ₗ[ℂ] W} (hσρ : ∀ h w, σ (ρ h w) = ρ h (σ w))
    {a : Finset (Root n ℓ) → S.Point → P.fibreModule ρ}
    (ha : a ∈ S.cochains (P.fibreModule ρ)) (b : Finset (Root n ℓ) → S.Point → U) :
    P.flattenFibre (ρ.tprod (P.toMorphism.pullRep θ)) (fun T z =>
        P.tensorFibreEquiv ρ θ (Forms.tensor (P.fibreSign ρ σ hσρ) a b T z)) =
      Forms.tensor σ (P.flattenFibre ρ a) (P.toMorphism.comap b) := by
  classical
  refine cochains_induction (P := fun a => P.flattenFibre (ρ.tprod (P.toMorphism.pullRep θ))
      (fun T z => P.tensorFibreEquiv ρ θ (Forms.tensor (P.fibreSign ρ σ hσρ) a b T z)) =
      Forms.tensor σ (P.flattenFibre ρ a) (P.toMorphism.comap b)) ha ?_
    (fun x y _ _ hx hy => ?_) fun α hα w => ?_
  · rw [flattenFibre_zero, Forms.tensor, Forms.tensor, Forms.zero_mul, Forms.zero_mul]
    exact (congrArg _ (funext fun T => funext fun z =>
      (P.tensorFibreEquiv ρ θ).map_zero)).trans P.flattenFibre_zero
  · rw [flattenFibre_add, Forms.tensor, Forms.tensor, Forms.add_mul, Forms.add_mul]
    refine Eq.trans ?_ (congrArg₂ (· + ·) hx hy)
    rw [← flattenFibre_add]
    refine congrArg _ (funext fun T => funext fun z => ?_)
    simp [Forms.tensor]
  · rw [P.flattenFibre_scalarMul]
    have hassoc : ∀ {Z : Type} {M : Type} [AddCommGroup M] [Module ℂ M] {I : Type}
        [LinearOrder I] [Fintype I] (μ : M →ₗ[ℂ] M) (β : Finset I → Z → ℂ)
        (x : Finset I → Z → M) (y : Finset I → Z → U),
        Forms.tensor μ (Forms.scalarMul β x) y = Forms.scalarMul β (Forms.tensor μ x y) :=
      fun μ β x y => Forms.mul_assoc' _ _ _ _ LinearMap.id μ μ
        (fun c m u => (TensorProduct.smul_tmul' c m u).symm) (fun c m => map_smul μ c m) β x y
    rw [hassoc, hassoc]
    refine Eq.trans ?_ (congrArg _ (?_ : P.flattenFibre (ρ.tprod (P.toMorphism.pullRep θ))
      (fun T z => P.tensorFibreEquiv ρ θ
        (Forms.tensor (P.fibreSign ρ σ hσρ) (Forms.single ∅ fun _ => w) b T z)) = _))
    · rw [← P.flattenFibre_scalarMul]
      refine congrArg _ (funext fun T => funext fun z => ?_)
      simp [Forms.scalarMul, Forms.mul, map_sum]
    funext T z
    obtain ⟨U₀, V, rfl⟩ : ∃ U₀ V, Root.join P.copy U₀ V = T := ⟨_, _, Root.join_parts P.copy T⟩
    obtain ⟨⟨x, y⟩, rfl⟩ := P.equiv.symm.surjective z
    rw [P.flatten_apply_join, Forms.tensor, Forms.single_empty_mul]
    simp only [TensorProduct.mk_apply]
    rw [
      tensorFibreEquiv_tmul, Forms.tensor, Forms.mul]
    have hk : ((P.fibreSign ρ σ hσρ ^ U₀.card) w).1 V y =
        ((-1 : ℂ) ^ (V.card * U₀.card)) • (σ ^ U₀.card) (w.1 V y) := by
      induction U₀.card with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply, fibreSign_apply, ih, map_smul, smul_smul,
          pow_succ' σ, Module.End.mul_apply, ← pow_add, Nat.mul_succ, Nat.add_comm V.card]
    have hsub : V.map (Root.inner P.copy) ⊆ Root.join P.copy U₀ V := Finset.subset_union_right
    have hrest : Root.join P.copy U₀ V \ V.map (Root.inner P.copy) =
        Root.join P.copy U₀ ∅ := by
      simp only [Root.join, Finset.map_empty, Finset.union_empty]
      exact Finset.union_sdiff_cancel_right (Root.disjoint_outer_inner P.copy U₀ V)
    rw [Finset.sum_eq_single (V.map (Root.inner P.copy)) (fun A hA hne => ?_)
      fun h => absurd (Finset.mem_powerset.2 hsub) h]
    · have hV0 : V.map (Root.inner P.copy) = Root.join (ℓ := ℓ) P.copy ∅ V := by
        simp [Root.join]
      have hU0 : Root.join P.copy U₀ (∅ : Finset (Root n 1)) = U₀.map (Root.outer P.copy) := by
        simp [Root.join]
      rw [hrest, comap_apply_join, if_pos rfl, Equiv.apply_symm_apply, hU0, Finset.card_map]
      nth_rewrite 2 [hV0]
      rw [show P.flattenFibre ρ (Forms.single ∅ fun _ => w) = P.fibreConst ρ w from rfl,
        fibreConst_join, if_pos rfl, TensorProduct.mk_apply, hk, TensorProduct.smul_tmul',
        smul_smul, Root.joinSign,
        Forms.shuffle_comm (Root.disjoint_outer_inner P.copy U₀ V), Finset.card_map,
        Finset.card_map, mul_comm U₀.card, ← mul_comm (Forms.shuffle _ _),
        ← TensorProduct.smul_tmul']
    · obtain ⟨U₁, V₁, rfl⟩ : ∃ U₁ V₁, Root.join P.copy U₁ V₁ = A :=
        ⟨_, _, Root.join_parts P.copy A⟩
      obtain ⟨U₂, V₂, h₂⟩ : ∃ U₂ V₂, Root.join P.copy U₂ V₂ =
          Root.join P.copy U₀ V \ Root.join P.copy U₁ V₁ := ⟨_, _, Root.join_parts P.copy _⟩
      rw [show P.flattenFibre ρ (Forms.single ∅ fun _ => w) = P.fibreConst ρ w from rfl,
        fibreConst_join, ← h₂, comap_apply_join]
      by_cases hU₁ : U₁ = ∅
      · by_cases hV₂ : V₂ = ∅
        · refine absurd ?_ hne
          subst hU₁ hV₂
          have hsub' : V₁ ⊆ V := fun v hv => (Root.inner_mem_join P.copy).1
            ((Finset.mem_powerset.1 hA) ((Root.inner_mem_join P.copy).2 hv))
          have hV : V ⊆ V₁ := fun v hv => by
            by_contra hv'
            have : Root.inner P.copy v ∈ Root.join P.copy U₂ ∅ := by
              rw [h₂, Finset.mem_sdiff, Root.inner_mem_join, Root.inner_mem_join]
              exact ⟨hv, hv'⟩
            simp [Root.inner_mem_join] at this
          simp [Root.join, hsub'.antisymm hV]
        · simp [hV₂]
      · simp [hU₁]

/-- Flattening an exterior product with a factor on the target on the left. -/
theorem flattenFibre_tensor_right {τ : U →ₗ[ℂ] U} (hτ : ∀ u, τ (τ u) = u)
    (hτθ : ∀ h u, τ (θ h u) = θ h (τ u)) {a : Finset (Root n ℓ) → S.Point → U}
    (ha : a ∈ S.cochains U) (b : Finset (Root n ℓ) → S.Point → P.fibreModule ρ) :
    P.flattenFibre ((P.toMorphism.pullRep θ).tprod ρ) (fun T z =>
        P.tensorFibreRightEquiv ρ θ τ hτ hτθ (Forms.tensor τ a b T z)) =
      Forms.tensor τ (P.toMorphism.comap a) (P.flattenFibre ρ b) := by
  classical
  refine cochains_induction (P := fun a => P.flattenFibre ((P.toMorphism.pullRep θ).tprod ρ)
      (fun T z => P.tensorFibreRightEquiv ρ θ τ hτ hτθ (Forms.tensor τ a b T z)) =
      Forms.tensor τ (P.toMorphism.comap a) (P.flattenFibre ρ b)) ha ?_
    (fun x y _ _ hx hy => ?_) fun α hα u => ?_
  · funext T z
    rw [show P.toMorphism.comap (0 : Finset (Root n ℓ) → S.Point → U) = 0 from
      map_zero (AddMonoidHom.mk' P.toMorphism.comap (Forms.comap_add _))]
    rw [Forms.tensor, Forms.tensor, Forms.zero_mul, Forms.zero_mul]
    simp [flatten]
  · rw [Morphism.comap, Forms.comap_add, Forms.tensor, Forms.tensor, Forms.add_mul, Forms.add_mul]
    refine Eq.trans ?_ (congrArg₂ (· + ·) hx hy)
    rw [← flattenFibre_add]
    refine congrArg _ (funext fun T => funext fun z => ?_)
    simp [Forms.tensor]
  · have hassoc : ∀ {Z : Type} {M : Type} [AddCommGroup M] [Module ℂ M] {I : Type}
        [LinearOrder I] [Fintype I] (β : Finset I → Z → ℂ)
        (x : Finset I → Z → U) (y : Finset I → Z → M),
        Forms.tensor τ (Forms.scalarMul β x) y = Forms.scalarMul β (Forms.tensor τ x y) :=
      fun β x y => Forms.mul_assoc' _ _ _ _ LinearMap.id τ τ
        (fun c m u => (TensorProduct.smul_tmul' c m u).symm) (fun c m => map_smul τ c m) β x y
    rw [Morphism.comap, Forms.comap_mul P.toMorphism.toFun
        (Root.mapCopy_strictMono P.toMorphism.copies), hassoc, Forms.comap_single,
      Finset.map_empty]
    refine Eq.trans ?_ ((congrArg _ (?_ : P.flattenFibre ((P.toMorphism.pullRep θ).tprod ρ)
      (fun T z => P.tensorFibreRightEquiv ρ θ τ hτ hτθ
        (Forms.tensor τ (Forms.single ∅ fun _ => u) b T z)) =
          Forms.tensor τ (Forms.single ∅ fun _ => u) (P.flattenFibre ρ b))).trans
      (hassoc _ _ _).symm)
    · rw [← P.flattenFibre_scalarMul]
      refine congrArg _ (funext fun T => funext fun z => ?_)
      simp [Forms.scalarMul, Forms.mul, map_sum]
    funext T z
    obtain ⟨U₀, V, rfl⟩ : ∃ U₀ V, Root.join P.copy U₀ V = T := ⟨_, _, Root.join_parts P.copy T⟩
    obtain ⟨⟨x, y⟩, rfl⟩ := P.equiv.symm.surjective z
    rw [P.flatten_apply_join, Forms.tensor, Forms.single_empty_mul]
    simp only [TensorProduct.mk_apply]
    rw [
      tensorFibreRightEquiv_tmul, Forms.tensor, Forms.single_empty_mul]
    simp only [TensorProduct.mk_apply]
    rw [P.flatten_apply_join, Root.card_join, TensorProduct.tmul_smul,
      ← Module.End.mul_apply, ← pow_add, add_comm V.card]

variable {F F' : S.Point → ℂ} (X : MixedFactorization S' fun z => F (P.toMorphism.toFun z))
  (Y : MixedFactorization S F')

/-- The product with a pulled back factor on the right, over the pulled back sum. -/
abbrev tensorPull : MixedFactorization S' fun z => (F + F') (P.toMorphism.toFun z) :=
  EquivariantFactorization.ofPotentialEqObj (fun _ => rfl)
    (EquivariantFactorization.tensorObj X (P.toMorphism.pullbackObj Y))

/-- The product with a pulled back factor on the left, over the pulled back sum. -/
abbrev pullTensor : MixedFactorization S' fun z => (F' + F) (P.toMorphism.toFun z) :=
  EquivariantFactorization.ofPotentialEqObj (fun _ => rfl)
    (EquivariantFactorization.tensorObj (P.toMorphism.pullbackObj Y) X)

theorem map_total_tensorFibre_tmul {a : Finset (Root n ℓ) → S.Point → P.fibreModule X.rep}
    (ha : a ∈ S.cochains (P.fibreModule X.rep)) {b : Finset (Root n ℓ) → S.Point → Y.carrier}
    (hb : b ∈ S.cochains Y.carrier) :
    P.flattenFibre (X.rep.tprod (P.toMorphism.pullRep Y.rep)) (fun T z =>
        P.tensorFibreEquiv X.rep Y.rep (EquivariantFactorization.tensorTotal (P.pushObj X) Y
          (Forms.tensor (P.fibreSign X.rep X.sign X.sign_rep) a b) T z)) =
      EquivariantFactorization.tensorTotal X (P.toMorphism.pullbackObj Y)
        (P.flattenFibre (X.rep.tprod (P.toMorphism.pullRep Y.rep)) fun T z =>
          P.tensorFibreEquiv X.rep Y.rep
            (Forms.tensor (P.fibreSign X.rep X.sign X.sign_rep) a b T z)) := by
  have hflat := fun {a b} (ha : a ∈ S.cochains (P.fibreModule X.rep)) =>
    P.flattenFibre_tensor X.sign_rep (θ := Y.rep) ha b
  have hts := totalSign_mem_cochains (P.fibreSign X.rep X.sign X.sign_rep) ha
  refine Eq.trans ?_ ((congrArg _ (hflat ha).symm).trans rfl :
    EquivariantFactorization.tensorTotal X (P.toMorphism.pullbackObj Y)
      (Forms.tensor X.sign (P.flattenFibre X.rep a) (P.toMorphism.comap b)) = _)
  refine Eq.trans ?_ (EquivariantFactorization.totalOp_tensor X (P.toMorphism.pullbackObj Y)
    (P.flatten_mem_cochains X.rep ha) (P.toMorphism.comap_mem_cochains hb)).symm
  refine Eq.trans ?_ (congrArg₂ (· + ·)
    ((hflat ((P.pushObj X).total_mem_cochains ha)).trans
      (congrArg (fun m => Forms.tensor X.sign m _) (P.flatten_total X ha)))
    ((hflat hts).trans (congrArg₂ (Forms.tensor X.sign)
      (P.flattenFibre_totalSign X.rep X.sign X.sign_rep a)
      (P.toMorphism.comap_totalOp Y.rational _ _ hb).symm)))
  refine Eq.trans (congrArg _ (funext fun T => funext fun z => ?_)) (P.flattenFibre_add _ _ _)
  exact (congrArg (P.tensorFibreEquiv X.rep Y.rep) (congrFun (congrFun
    (EquivariantFactorization.totalOp_tensor (P.pushObj X) Y ha hb) T) z)).trans
    ((P.tensorFibreEquiv X.rep Y.rep).map_add _ _)

theorem map_total_tensorFibre (t : P.fibreModule X.rep ⊗[ℂ] Y.carrier) :
    P.flattenFibre (X.rep.tprod (P.toMorphism.pullRep Y.rep)) (fun T z =>
        P.tensorFibreEquiv X.rep Y.rep (EquivariantFactorization.tensorTotal (P.pushObj X) Y
          (Forms.single ∅ fun _ => t) T z)) =
      EquivariantFactorization.tensorTotal X (P.toMorphism.pullbackObj Y)
        (P.flattenFibre (X.rep.tprod (P.toMorphism.pullRep Y.rep))
          (Forms.single ∅ fun _ => P.tensorFibreEquiv X.rep Y.rep t)) := by
  let L := P.tensorFibreEquiv X.rep Y.rep
  let A : (Finset (Root n ℓ) → S.Point → P.fibreModule X.rep ⊗[ℂ] Y.carrier) → _ := fun m =>
    P.flattenFibre (X.rep.tprod (P.toMorphism.pullRep Y.rep)) fun T z => L (m T z)
  have hA : ∀ a b, A (a + b) = A a + A b := fun a b => by
    show P.flattenFibre _ _ = P.flattenFibre _ _ + P.flattenFibre _ _
    rw [← flattenFibre_add]
    exact congrArg _ (funext fun T => funext fun z => L.map_add _ _)
  have hA0 : A 0 = 0 :=
    (congrArg _ (funext fun T => funext fun z => L.map_zero)).trans P.flattenFibre_zero
  have hAm : ∀ m ∈ S.cochains (P.fibreModule X.rep ⊗[ℂ] Y.carrier),
      A m ∈ S'.cochains (X.carrier ⊗[ℂ] Y.carrier) := fun m hm =>
    P.flatten_mem_cochains _ fun T => linearMap_comp_mem_regularMaps L.toLinearMap (hm T)
  have hρ := isRationalRep_tprod (P.isRationalRep_fibreRep X.rep X.rational) Y.rational
  have hρ' := isRationalRep_tprod X.rational (P.toMorphism.isRationalRep_pullRep Y.rational)
  refine (eq_of_tensor_const (P.fibreSign X.rep X.sign X.sign_rep)
    (fun m => A (EquivariantFactorization.tensorTotal (P.pushObj X) Y m))
    (fun m => EquivariantFactorization.tensorTotal X (P.toMorphism.pullbackObj Y) (A m))
    ?_ ?_ (fun a b ha hb => ?_) (fun a b ha hb => ?_) (fun w u => ?_) t).trans ?_
  · exact (congrArg A (EquivariantFactorization.totalOp_zero hρ _ _)).trans hA0
  · exact (congrArg _ hA0).trans (EquivariantFactorization.totalOp_zero hρ' _ _)
  · exact (congrArg A (EquivariantFactorization.totalOp_add_of_mem hρ _ _ ha hb)).trans (hA _ _)
  · exact (congrArg _ (hA a b)).trans
      (EquivariantFactorization.totalOp_add_of_mem hρ' _ _ (hAm a ha) (hAm b hb))
  · exact P.map_total_tensorFibre_tmul X Y (const_mem_cochains w) (const_mem_cochains u)
  · refine congrArg (fun m => EquivariantFactorization.tensorTotal X (P.toMorphism.pullbackObj Y)
      (P.flattenFibre (X.rep.tprod (P.toMorphism.pullRep Y.rep)) m))
      (funext fun T => funext fun z => ?_)
    by_cases hT : T = ∅
    · subst hT
      refine (congrArg L (congrFun (Forms.single_apply_self _ _) z)).trans ?_
      exact (congrFun (Forms.single_apply_self ∅ fun _ : S.Point => L t) z).symm
    · exact ((congrArg L (congrFun (Forms.single_apply_ne hT _) z)).trans L.map_zero).trans
        (congrFun (Forms.single_apply_ne hT _) z).symm

/-- **Projection formula**, the pushed factor on the left. -/
theorem isConstantMap_tensorFibre :
    EquivariantFactorization.IsConstantMap (EquivariantFactorization.tensorObj (P.pushObj X) Y)
      (P.pushObj (P.tensorPull X Y)) (P.tensorFibreEquiv X.rep Y.rep).toLinearMap where
  map_rep h (t : P.fibreModule X.rep ⊗[ℂ] Y.carrier) := by
    induction t using TensorProduct.induction_on with
    | zero => exact (congrArg _ (map_zero _)).trans ((map_zero _).trans
        ((congrArg _ (map_zero _)).trans (map_zero _)).symm)
    | tmul w u =>
      refine Subtype.ext (funext fun V => funext fun y => ?_)
      show P.rawRep X.rep h w.1 V y ⊗ₜ[ℂ] Y.rep h u =
        P.rawRep (X.rep.tprod (P.toMorphism.pullRep Y.rep)) h
          (P.tensorFibreEquiv X.rep Y.rep (w ⊗ₜ[ℂ] u)).1 V y
      rw [rawRep_apply, rawRep_apply, tensorFibreEquiv_tmul, Representation.tprod_apply,
        TensorProduct.map_tmul, pullRep_extendHom, TensorProduct.smul_tmul']
    | add t t' ht ht' => exact (congrArg _ (map_add _ t t')).trans ((map_add _ _ _).trans
        ((congrArg₂ (· + ·) ht ht').trans ((map_add _ _ _).symm.trans
          (congrArg _ (map_add _ t t').symm))))
  map_sign (t : P.fibreModule X.rep ⊗[ℂ] Y.carrier) := by
    induction t using TensorProduct.induction_on with
    | zero => exact (congrArg _ (map_zero _)).trans ((map_zero _).trans
        ((congrArg _ (map_zero _)).trans (map_zero _)).symm)
    | tmul w u =>
      refine Subtype.ext (funext fun V => funext fun y => ?_)
      exact (TensorProduct.smul_tmul' ((-1 : ℂ) ^ V.card) (X.sign (w.1 V y)) (Y.sign u)).symm
    | add t t' ht ht' => exact (congrArg _ (map_add _ t t')).trans ((map_add _ _ _).trans
        ((congrArg₂ (· + ·) ht ht').trans ((map_add _ _ _).symm.trans
          (congrArg _ (map_add _ t t').symm))))
  map_total (t : P.fibreModule X.rep ⊗[ℂ] Y.carrier) T z := by
    refine (congrFun (congrFun (P.flattenFibre_injective _ ((P.map_total_tensorFibre X Y t).trans
      (P.flatten_total (P.tensorPull X Y) (const_mem_cochains _)).symm)) T) z :)

theorem map_total_tensorFibreRight_tmul {a : Finset (Root n ℓ) → S.Point → Y.carrier}
    (ha : a ∈ S.cochains Y.carrier) {b : Finset (Root n ℓ) → S.Point → P.fibreModule X.rep}
    (hb : b ∈ S.cochains (P.fibreModule X.rep)) :
    P.flattenFibre ((P.toMorphism.pullRep Y.rep).tprod X.rep) (fun T z =>
        P.tensorFibreRightEquiv X.rep Y.rep Y.sign Y.sign_sign Y.sign_rep
          (EquivariantFactorization.tensorTotal Y (P.pushObj X) (Forms.tensor Y.sign a b) T z)) =
      EquivariantFactorization.tensorTotal (P.toMorphism.pullbackObj Y) X
        (P.flattenFibre ((P.toMorphism.pullRep Y.rep).tprod X.rep) fun T z =>
          P.tensorFibreRightEquiv X.rep Y.rep Y.sign Y.sign_sign Y.sign_rep
            (Forms.tensor Y.sign a b T z)) := by
  have hflat := fun {a b} (ha : a ∈ S.cochains Y.carrier) =>
    P.flattenFibre_tensor_right (ρ := X.rep) (θ := Y.rep) Y.sign_sign Y.sign_rep ha b
  have hts := totalSign_mem_cochains Y.sign ha
  refine Eq.trans ?_ ((congrArg _ (hflat ha).symm).trans rfl :
    EquivariantFactorization.tensorTotal (P.toMorphism.pullbackObj Y) X
      (Forms.tensor Y.sign (P.toMorphism.comap a) (P.flattenFibre X.rep b)) = _)
  refine Eq.trans ?_ (EquivariantFactorization.totalOp_tensor (P.toMorphism.pullbackObj Y) X
    (P.toMorphism.comap_mem_cochains ha) (P.flatten_mem_cochains X.rep hb)).symm
  refine Eq.trans ?_ (congrArg₂ (· + ·)
    ((hflat (Y.total_mem_cochains ha)).trans
      (congrArg (fun m => Forms.tensor Y.sign m _)
        (P.toMorphism.comap_totalOp Y.rational _ _ ha).symm))
    ((hflat hts).trans (congrArg₂ (Forms.tensor Y.sign)
      (P.toMorphism.comap_totalSign Y.sign a) (P.flatten_total X hb))))
  refine Eq.trans (congrArg _ (funext fun T => funext fun z => ?_)) (P.flattenFibre_add _ _ _)
  exact (congrArg (P.tensorFibreRightEquiv X.rep Y.rep Y.sign Y.sign_sign Y.sign_rep)
    (congrFun (congrFun (EquivariantFactorization.totalOp_tensor Y (P.pushObj X) ha hb) T) z)).trans
    (LinearEquiv.map_add _ _ _)

theorem map_total_tensorFibreRight (t : Y.carrier ⊗[ℂ] P.fibreModule X.rep) :
    P.flattenFibre ((P.toMorphism.pullRep Y.rep).tprod X.rep) (fun T z =>
        P.tensorFibreRightEquiv X.rep Y.rep Y.sign Y.sign_sign Y.sign_rep
          (EquivariantFactorization.tensorTotal Y (P.pushObj X)
            (Forms.single ∅ fun _ => t) T z)) =
      EquivariantFactorization.tensorTotal (P.toMorphism.pullbackObj Y) X
        (P.flattenFibre ((P.toMorphism.pullRep Y.rep).tprod X.rep) (Forms.single ∅ fun _ =>
          P.tensorFibreRightEquiv X.rep Y.rep Y.sign Y.sign_sign Y.sign_rep t)) := by
  let L := P.tensorFibreRightEquiv X.rep Y.rep Y.sign Y.sign_sign Y.sign_rep
  let A : (Finset (Root n ℓ) → S.Point → Y.carrier ⊗[ℂ] P.fibreModule X.rep) → _ := fun m =>
    P.flattenFibre ((P.toMorphism.pullRep Y.rep).tprod X.rep) fun T z => L (m T z)
  have hA : ∀ a b, A (a + b) = A a + A b := fun a b => by
    show P.flattenFibre _ _ = P.flattenFibre _ _ + P.flattenFibre _ _
    rw [← flattenFibre_add]
    exact congrArg _ (funext fun T => funext fun z => L.map_add _ _)
  have hA0 : A 0 = 0 :=
    (congrArg _ (funext fun T => funext fun z => L.map_zero)).trans P.flattenFibre_zero
  have hAm : ∀ m ∈ S.cochains (Y.carrier ⊗[ℂ] P.fibreModule X.rep),
      A m ∈ S'.cochains (Y.carrier ⊗[ℂ] X.carrier) := fun m hm =>
    P.flatten_mem_cochains _ fun T => linearMap_comp_mem_regularMaps L.toLinearMap (hm T)
  have hρ := isRationalRep_tprod Y.rational (P.isRationalRep_fibreRep X.rep X.rational)
  have hρ' := isRationalRep_tprod (P.toMorphism.isRationalRep_pullRep Y.rational) X.rational
  refine (eq_of_tensor_const Y.sign
    (fun m => A (EquivariantFactorization.tensorTotal Y (P.pushObj X) m))
    (fun m => EquivariantFactorization.tensorTotal (P.toMorphism.pullbackObj Y) X (A m))
    ?_ ?_ (fun a b ha hb => ?_) (fun a b ha hb => ?_) (fun u w => ?_) t).trans ?_
  · exact (congrArg A (EquivariantFactorization.totalOp_zero hρ _ _)).trans hA0
  · exact (congrArg _ hA0).trans (EquivariantFactorization.totalOp_zero hρ' _ _)
  · exact (congrArg A (EquivariantFactorization.totalOp_add_of_mem hρ _ _ ha hb)).trans (hA _ _)
  · exact (congrArg _ (hA a b)).trans
      (EquivariantFactorization.totalOp_add_of_mem hρ' _ _ (hAm a ha) (hAm b hb))
  · exact P.map_total_tensorFibreRight_tmul X Y (const_mem_cochains u) (const_mem_cochains w)
  · refine congrArg (fun m => EquivariantFactorization.tensorTotal (P.toMorphism.pullbackObj Y) X
      (P.flattenFibre ((P.toMorphism.pullRep Y.rep).tprod X.rep) m))
      (funext fun T => funext fun z => ?_)
    by_cases hT : T = ∅
    · subst hT
      refine (congrArg L (congrFun (Forms.single_apply_self _ _) z)).trans ?_
      exact (congrFun (Forms.single_apply_self ∅ fun _ : S.Point => L t) z).symm
    · exact ((congrArg L (congrFun (Forms.single_apply_ne hT _) z)).trans L.map_zero).trans
        (congrFun (Forms.single_apply_ne hT _) z).symm

/-- **Projection formula**, the pushed factor on the right. -/
theorem isConstantMap_tensorFibreRight :
    EquivariantFactorization.IsConstantMap (EquivariantFactorization.tensorObj Y (P.pushObj X))
      (P.pushObj (P.pullTensor X Y))
      (P.tensorFibreRightEquiv X.rep Y.rep Y.sign Y.sign_sign Y.sign_rep).toLinearMap where
  map_rep h (t : Y.carrier ⊗[ℂ] P.fibreModule X.rep) := by
    induction t using TensorProduct.induction_on with
    | zero => exact (congrArg _ (map_zero _)).trans ((map_zero _).trans
        ((congrArg _ (map_zero _)).trans (map_zero _)).symm)
    | tmul u w =>
      refine Subtype.ext (funext fun V => funext fun y => ?_)
      show (Y.sign ^ V.card) (Y.rep h u) ⊗ₜ[ℂ] P.rawRep X.rep h w.1 V y =
        P.rawRep ((P.toMorphism.pullRep Y.rep).tprod X.rep) h
          (P.tensorFibreRightEquiv X.rep Y.rep Y.sign Y.sign_sign Y.sign_rep
            (u ⊗ₜ[ℂ] w)).1 V y
      rw [rawRep_apply, rawRep_apply, tensorFibreRightEquiv_tmul, Representation.tprod_apply,
        TensorProduct.map_tmul, pullRep_extendHom, TensorProduct.tmul_smul,
        pow_apply_comm (Y.sign_rep h)]
    | add t t' ht ht' => exact (congrArg _ (map_add _ t t')).trans ((map_add _ _ _).trans
        ((congrArg₂ (· + ·) ht ht').trans ((map_add _ _ _).symm.trans
          (congrArg _ (map_add _ t t').symm))))
  map_sign (t : Y.carrier ⊗[ℂ] P.fibreModule X.rep) := by
    induction t using TensorProduct.induction_on with
    | zero => exact (congrArg _ (map_zero _)).trans ((map_zero _).trans
        ((congrArg _ (map_zero _)).trans (map_zero _)).symm)
    | tmul u w =>
      refine Subtype.ext (funext fun V => funext fun y => ?_)
      show (Y.sign ^ V.card) (Y.sign u) ⊗ₜ[ℂ] ((-1 : ℂ) ^ V.card • X.sign (w.1 V y)) =
        (-1 : ℂ) ^ V.card • (Y.sign ((Y.sign ^ V.card) u) ⊗ₜ[ℂ] X.sign (w.1 V y))
      rw [TensorProduct.tmul_smul, ← Module.End.mul_apply, ← pow_succ, pow_succ',
        Module.End.mul_apply]
    | add t t' ht ht' => exact (congrArg _ (map_add _ t t')).trans ((map_add _ _ _).trans
        ((congrArg₂ (· + ·) ht ht').trans ((map_add _ _ _).symm.trans
          (congrArg _ (map_add _ t t').symm))))
  map_total (t : Y.carrier ⊗[ℂ] P.fibreModule X.rep) T z := by
    refine (congrFun (congrFun (P.flattenFibre_injective _
      ((P.map_total_tensorFibreRight X Y t).trans
        (P.flatten_total (P.pullTensor X Y) (const_mem_cochains _)).symm)) T) z :)

end BorelSpace.Projection

end MatrixFactorization
