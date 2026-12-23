import Canon.Lemmas.Comodule.Cofree
import Canon.Lemmas.MainEquivalence.Parabolic.UnipotentFunctions
import Canon.Lemmas.MainEquivalence.ParabolicComodules.FiniteSubcomodules
import Canon.Lemmas.MainEquivalence.ParabolicComodules.OpenCell
import Canon.Lemmas.MainEquivalence.ParabolicComodules.Weights

/-!
# Representations of a parabolic subgroup embed in twisted restrictions

Let `P` be the attractor of a one-parameter group `l` of a torus in an affine group `G`, let `N` be
the opposite subgroup of points with limit `1`, and let `g` be a character of `P` that extends to a
function which cuts out the open cell `N P`.  A finite-dimensional representation of `P` embeds in
the restriction of a representation of `G`, twisted by a power of `g`, in such a way that the upper
bound on the weights of `l` is kept.

The coaction, multiplied by a power of `g`, extends to functions on `G` that are invariant under
`N`.  They span a representation of `G`, whose weights are bounded because `N` does not raise them
and the open cell is dense.

## Main results

* `MainEquivalence.IsTwistedMap`: equivariant maps up to a power of a character.
* `MainEquivalence.IsCellFunction.exists_mono`: the embedding.
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic
open FDComod (act coeffMap weightFunctional weightSpace)
open scoped TensorProduct

namespace MainEquivalence

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]

section Twisted

variable {φ : H →ₐc[k] AddMonoidAlgebra k X} {l : X →+ ℤ} {d : H}
  {g : GroupLike k (ParabolicFunctions φ l)} {N : Comod.{u, u, u} k (ParabolicFunctions φ l)}
  {b : ℕ}

/-- A linear map from a representation of the attractor to one of the group that is equivariant up
to the power `g ^ b` of a character. -/
def IsTwistedMap (g : GroupLike k (ParabolicFunctions φ l)) (b : ℕ) {V : Comod.{u, u, u} k H}
    (j : N →ₗ[k] V) : Prop :=
  ∀ n, (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction φ) l)).toLinearMap.lTensor V
    (V.coact (j n)) =
      TensorProduct.map j (LinearMap.mulLeft k (g ^ b : ParabolicFunctions φ l)) (N.coact n)

/-- A twisted map with values in a subcomodule is one to the subcomodule. -/
theorem IsTwistedMap.exists_lift {V M : Comod.{u, u, u} k H} {J : N →ₗ[k] M}
    (hJ : IsTwistedMap g b J) {f : V ⟶ M} (hf : Function.Injective (Comod.Hom.toLinearMap f))
    (h : ∀ n, J n ∈ LinearMap.range (Comod.Hom.toLinearMap f)) :
    ∃ j : N →ₗ[k] V, Comod.Hom.toLinearMap f ∘ₗ j = J ∧ IsTwistedMap g b j := by
  let j : N →ₗ[k] V :=
    (LinearEquiv.ofInjective _ hf).symm.toLinearMap ∘ₗ J.codRestrict (LinearMap.range _) h
  have hj : Comod.Hom.toLinearMap f ∘ₗ j = J := LinearMap.ext fun n =>
    congrArg Subtype.val ((LinearEquiv.ofInjective _ hf).apply_symm_apply ⟨J n, h n⟩)
  refine ⟨j, hj, fun n => Module.Flat.rTensor_preserves_injective_linearMap
    (M := ParabolicFunctions φ l) _ hf ?_⟩
  rw [DerivedGeometry.ComoduleComplex.lTensor_rTensor, ← Comod.Hom.comm_apply,
    ← LinearMap.comp_apply _ j, hj, hJ n, ← hj, ← LinearMap.rTensor_comp_map, LinearMap.comp_apply]

section Weights

variable {V : FDComod k H} {N : FDComod k (ParabolicFunctions φ l)} {j : N →ₗ[k] V}
  (hj : IsTwistedMap (N := N.toComod) (V := V.toComod) g b j)
  {ψ : ParabolicFunctions φ l →ₐc[k] AddMonoidAlgebra k X}
  (hψ : ∀ a, ψ (Ideal.Quotient.mk _ a) = φ a) {m : X}
  (hg : ψ (g : ParabolicFunctions φ l) = AddMonoidAlgebra.single m 1)
include hj hψ hg

/-- Twisted maps shift the weights by those of the character. -/
theorem IsTwistedMap.mem_weightSpace {χ : X} {n : N} (hn : n ∈ weightSpace ψ N χ) :
    j n ∈ weightSpace φ V (b • m + χ) := by
  have h : φ.toCoalgHom.toLinearMap = ψ.toCoalgHom.toLinearMap ∘ₗ
      (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction φ) l)).toLinearMap :=
    LinearMap.ext fun a => (hψ a).symm
  have key : ∀ t : N.carrier ⊗[k] ParabolicFunctions φ l, ψ.toCoalgHom.toLinearMap.lTensor V
      (TensorProduct.map j (LinearMap.mulLeft k (g ^ b : ParabolicFunctions φ l)) t) =
      TensorProduct.map j (LinearMap.mulLeft k (AddMonoidAlgebra.single (b • m) 1))
        (ψ.toCoalgHom.toLinearMap.lTensor N t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x a =>
      have h1 : ψ (g ^ b * a) = AddMonoidAlgebra.single (b • m) 1 * ψ a := by
        rw [map_mul, map_pow, hg, AddMonoidAlgebra.single_pow, one_pow]
      exact congrArg (j x ⊗ₜ[k] ·) h1
  rw [FDComod.mem_weightSpace, h, LinearMap.lTensor_comp_apply, hj n, key,
    FDComod.mem_weightSpace.1 hn, TensorProduct.map_tmul, LinearMap.mulLeft_apply,
    AddMonoidAlgebra.single_mul_single, one_mul]

variable [IsDomain H] (hd : IsCellFunction φ l d g)
include hd

/-- The coefficients of a twisted map at the weights above those of its source vanish. -/
theorem IsTwistedMap.coeffMap_eq_zero {χ : X}
    (hN : ∀ μ, weightSpace ψ N μ ≠ ⊥ → l (b • m + μ) < l χ) {ξ : V →ₗ[k] k}
    (hξ : ∀ ν, ν ≠ χ → ∀ x ∈ weightSpace φ V ν, ξ x = 0) (n : N) : coeffMap V ξ (j n) = 0 := by
  let p := (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction φ) l)).toLinearMap
  let q := (Ideal.Quotient.mkₐ k (unipotentIdeal (innerAction φ) (-l))).toLinearMap
  have h0 : q ∘ₗ coeffMap V ξ ∘ₗ j = 0 := LinearMap.ext fun n => by
    obtain ⟨f, hf, rfl⟩ := FDComod.exists_finsupp_weight ψ N n
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun μ hμ => Ideal.Quotient.eq_zero_iff_mem.2
      (attractorIdeal_le_unipotentIdeal _ _ (Ideal.subset_span ⟨_, ?_,
        FDComod.coeffMap_mem_grading V hξ (hj.mem_weightSpace hψ hg (hf μ))⟩))
    have := hN μ ((Submodule.ne_bot_iff _).2 ⟨_, hf μ, Finsupp.mem_support_iff.1 hμ⟩)
    simpa using this
  refine hd.cellHom_injective (Eq.trans ?_ (map_zero _).symm)
  change TensorProduct.map q p (Coalgebra.comul (R := k) _) = 0
  rw [FDComod.comul_coeffMap, ← LinearMap.comp_apply, LinearMap.map_comp_rTensor,
    ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, hj n, ← LinearMap.comp_apply,
    LinearMap.rTensor_comp_map, LinearMap.comp_assoc, h0, TensorProduct.map_zero_left,
    LinearMap.zero_apply]

/-- A twisted map has values in a subrepresentation whose weights are bounded by those of its
source. -/
theorem IsTwistedMap.exists_weightSpace_eq_bot {w : ℤ}
    (hN : ∀ μ, weightSpace ψ N μ ≠ ⊥ → l (b • m + μ) ≤ w) :
    ∃ (W : FDComod k H) (f : W ⟶ V), Function.Injective (FDComod.Hom.toLinearMap f) ∧
      (∀ n, j n ∈ LinearMap.range (FDComod.Hom.toLinearMap f)) ∧
      ∀ χ, w < l χ → weightSpace φ W χ = ⊥ := by
  let U : Submodule k V := ⨅ (ξ : V →ₗ[k] k) (χ : X) (_ : w < l χ),
    LinearMap.ker (coeffMap V (ξ ∘ₗ act (weightFunctional φ χ) V))
  have hU : ∀ v, v ∈ U ↔ ∀ (ξ : V →ₗ[k] k) (χ : X), w < l χ →
      coeffMap V (ξ ∘ₗ act (weightFunctional φ χ) V) v = 0 := by
    simp [U]
  have hst : ∀ θ : H →ₗ[k] k, ∀ v ∈ U, act θ V v ∈ U := fun θ v hv => by
    rw [hU] at hv ⊢
    intro ξ χ hχ
    rw [FDComod.coeffMap_act, hv ξ χ hχ, map_zero]
  refine ⟨FDComod.ofStable V U hst, FDComod.ofStableι V U hst, Subtype.val_injective, fun n => ?_,
    fun χ hχ => ?_⟩
  · classical
    refine ⟨⟨j n, (hU _).2 fun ξ χ hχ => hj.coeffMap_eq_zero hψ hg hd
      (fun μ hμ => (hN μ hμ).trans_lt hχ) (fun ν hν x hx => ?_) n⟩, rfl⟩
    rw [LinearMap.comp_apply, FDComod.act_weightFunctional_eq φ V hx, if_neg hν, map_zero]
  · classical
    refine (Submodule.eq_bot_iff _).2 fun x hx => Subtype.ext ?_
    have h1 := LinearMap.congr_fun (FDComod.act_comm (weightFunctional φ χ)
      (FDComod.ofStableι V U hst)) x
    rw [LinearMap.comp_apply, FDComod.act_weightFunctional_eq φ _ hx, if_pos rfl] at h1
    refine h1.trans ((Module.forall_dual_apply_eq_zero_iff k _).1 fun ξ => ?_)
    have h2 := congrArg (Coalgebra.counit (R := k)) ((hU _).1 x.2 ξ χ hχ)
    rwa [FDComod.counit_coeffMap, map_zero] at h2

end Weights

/-- A twisted map is a map of representations of the attractor to a twisted restriction. -/
theorem IsTwistedMap.exists_hom {V : Comod.{u, u, u} k H} {j : N →ₗ[k] V}
    (hj : IsTwistedMap g b j) : ∃ i : N ⟶ twistedRestriction V (g ^ (-b : ℤ)),
      Comod.Hom.toLinearMap i = (TensorProduct.mk k V k).flip 1 ∘ₗ j := by
  have hg : (g ^ b : ParabolicFunctions φ l) * (g ^ (-b : ℤ) : GroupLike k _) = 1 := by
    rw [← GroupLike.val_pow, ← GroupLike.val_mul, zpow_neg, zpow_natCast, mul_inv_cancel,
      GroupLike.val_one]
  have key : ∀ t : N ⊗[k] ParabolicFunctions φ l, Comod.mulTensor k V k (ParabolicFunctions φ l)
      (TensorProduct.map j (LinearMap.mulLeft k (g ^ b : ParabolicFunctions φ l)) t ⊗ₜ[k]
        ((1 : k) ⊗ₜ[k] ((g ^ (-b : ℤ) : GroupLike k _) : ParabolicFunctions φ l))) =
      ((TensorProduct.mk k V k).flip 1 ∘ₗ j).rTensor _ t := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, TensorProduct.add_tmul, map_add, hx, hy, map_add]
    | tmul x a =>
      rw [TensorProduct.map_tmul, Comod.mulTensor_tmul, LinearMap.mulLeft_apply, mul_right_comm, hg,
        one_mul]
      rfl
  refine ⟨Comod.ofHom (N := twistedRestriction V (g ^ (-b : ℤ)))
    ((TensorProduct.mk k V k).flip 1 ∘ₗ j) (LinearMap.ext fun n => ?_), rfl⟩
  refine Eq.trans ?_ (key (N.coact n))
  rw [← hj n]
  rfl

end Twisted

section Main

variable {φ : H →ₐc[k] AddMonoidAlgebra k X} {l : X →+ ℤ} {d : H}
  {g : GroupLike k (ParabolicFunctions φ l)}

/-- Every finite-dimensional representation of the attractor has an injective twisted map to a
representation of the group. -/
theorem IsCellFunction.exists_isTwistedMap [IsDomain H] (hd : IsCellFunction φ l d g)
    (N : Comod.{u, u, u} k (ParabolicFunctions φ l)) [Module.Finite k N] :
    ∃ (V : FDComod k H) (b : ℕ) (j : N →ₗ[k] V), Function.Injective j ∧
      IsTwistedMap (V := V.toComod) g b j := by
  obtain ⟨b, J, hJ⟩ := hd.exists_lTensor_cellHom_eq N
  have hinj : Function.Injective J := (injective_iff_map_eq_zero _).2 fun n hn => by
    let e := LinearMap.mul' k k ∘ₗ TensorProduct.map (Coalgebra.counit (R := k)
      (A := H ⧸ unipotentIdeal (innerAction φ) (-l))) (Coalgebra.counit (R := k)
      (A := ParabolicFunctions φ l))
    have he : e ∘ₗ extendCell g b = Coalgebra.counit := LinearMap.ext fun a => by
      simp [e, extendCell, g.2.counit_eq_one]
    have h := congrArg (e.lTensor N) (LinearMap.congr_fun hJ n)
    rw [LinearMap.comp_apply, hn, map_zero, map_zero, LinearMap.comp_apply,
      ← LinearMap.lTensor_comp_apply, he, N.counit_apply] at h
    simpa using congrArg (TensorProduct.rid k N) h.symm
  let M := (Comod.cofree k H).obj (ModuleCat.of k N)
  let J' : N →ₗ[k] M := J
  obtain ⟨V, f, hf, hr⟩ := Comod.exists_fdComod_le M (F := LinearMap.range J')
    (Module.Finite.iff_fg.1 (Module.Finite.range J'))
  obtain ⟨j, hj, hjt⟩ := IsTwistedMap.exists_lift (J := J') (hd.mk_lTensor_comul_eq hJ) hf
    fun n => hr ⟨n, rfl⟩
  refine ⟨V, b, j, fun x y h => hinj ?_, hjt⟩
  change J' x = J' y
  rw [← hj, LinearMap.comp_apply, LinearMap.comp_apply, h]

variable {m : ℤ} (hm : parabolicCocharacter φ l g = AddMonoidAlgebra.single m 1)

include hm in
/-- A twisted map has values in a finite-dimensional subrepresentation whose weights are bounded by
those of its source. -/
theorem IsTwistedMap.exists_hasWeightsLE [IsDomain H] (hd : IsCellFunction φ l d g)
    {N : FDComod k (ParabolicFunctions φ l)} {w : ℤ}
    (hN : HasWeightsLE (parabolicCocharacter φ l) w N.toComod) {M : Comod.{u, u, u} k H} {b : ℕ}
    {J : N →ₗ[k] M} (hJ : IsTwistedMap (N := N.toComod) g b J) (hJi : Function.Injective J) :
    ∃ (V : FDComod k H) (j : N →ₗ[k] V), Function.Injective j ∧
      IsTwistedMap (N := N.toComod) (V := V.toComod) g b j ∧
      HasWeightsLE ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ) (w + b * m) V.toComod := by
  let ψ : ParabolicFunctions φ l →ₐc[k] AddMonoidAlgebra k X := (leviTorus φ l).comp
    (inclusionHom (k := k) (attractorIdeal_le_fixedIdeal (innerAction φ) l))
  obtain ⟨μ, hμ⟩ : ∃ μ, ψ g = AddMonoidAlgebra.single μ 1 := by
    obtain ⟨μ, hμ⟩ := AddMonoidAlgebra.isGroupLikeElem_iff_mem_range_single_one.1
      (g.isGroupLikeElem_val.map ψ)
    exact ⟨μ, hμ.symm⟩
  have hμm : l μ = m := by
    have h : AddMonoidAlgebra.mapDomain l (ψ g) = AddMonoidAlgebra.single m (1 : k) := hm
    rw [hμ, AddMonoidAlgebra.mapDomain_single] at h
    simpa [Finsupp.single_apply] using congr(AddMonoidAlgebra.coeff $h m)
  obtain ⟨V₀, f₀, hf₀, hr₀⟩ := Comod.exists_fdComod_le M (F := LinearMap.range J)
    (Module.Finite.iff_fg.1 (Module.Finite.range J))
  obtain ⟨j₀, hj₀, hjt₀⟩ := hJ.exists_lift hf₀ fun n => hr₀ ⟨n, rfl⟩
  obtain ⟨V, f, hf, hr, hV⟩ := IsTwistedMap.exists_weightSpace_eq_bot hjt₀
    (ψ := ψ) (fun a => rfl) hμ hd (w := w + b * m) fun χ hχ => by
      have h : l χ ≤ w := not_lt.1 fun h => hχ ((hasWeightsLE_comp_iff (φ := ψ) (V := N)).1 hN χ h)
      rw [map_add, map_nsmul, hμm, nsmul_eq_mul, add_comm]
      exact add_le_add_left h _
  obtain ⟨j, hj, hjt⟩ := hjt₀.exists_lift (V := V.toComod) (f := ⟨f.1, f.2⟩) hf hr
  refine ⟨V, j, fun x y h => hJi ?_, hjt, hasWeightsLE_comp_iff.2 hV⟩
  rw [← hj₀, LinearMap.comp_apply, LinearMap.comp_apply, ← hj, LinearMap.comp_apply,
    LinearMap.comp_apply, h]

include hm in
/-- **Representations of an attractor embed in twisted restrictions**, without new weights above
the old ones. -/
theorem IsCellFunction.exists_mono [IsDomain H] (hd : IsCellFunction φ l d g)
    (N : Comod.{u, u, u} k (ParabolicFunctions φ l)) [Module.Finite k N] {w : ℤ}
    (hN : HasWeightsLE (parabolicCocharacter φ l) w N) :
    ∃ (V : Comod.{u, u, u} k H) (b : ℕ) (i : N ⟶ twistedRestriction V (g ^ (-b : ℤ))),
      Module.Finite k V ∧ Mono i ∧
      HasWeightsLE ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ) (w + b * m) V := by
  obtain ⟨M, b, J, hJi, hJ⟩ := hd.exists_isTwistedMap N
  obtain ⟨V, j, hj, hjt, hV⟩ :=
    IsTwistedMap.exists_hasWeightsLE hm hd (N := { toComod := N }) hN hJ hJi
  obtain ⟨i, hi⟩ := hjt.exists_hom
  refine ⟨V.toComod, b, i, V.isFinite, Comod.mono_of_injective' i ?_, hV⟩
  rw [hi]
  exact (TensorProduct.rid k V).symm.injective.comp hj

end Main

end MainEquivalence
