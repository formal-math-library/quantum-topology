import Canon.Lemmas.MainEquivalence.ParabolicComodules.CellForms
import Canon.Lemmas.MainEquivalence.ParabolicComodules.Embedding
import Canon.Lemmas.MainEquivalence.ParabolicComodules.FunctionMaps
import Canon.Lemmas.MainEquivalence.ParabolicComodules.Induction

/-!
# The functions on the quotient of a parabolic subgroup by its Levi subgroup

Let `P` be a parabolic subgroup of a connected reductive group, `M` its Levi subgroup, and `g` a
character of `P` that extends to a function which cuts out the open cell.  Let `V n` be the
irreducible representation with a highest weight vector that `P` multiplies by `g ^ n`.  The
restrictions of the `V n` to `P`, twisted by the inverses of these characters, are an increasing
sequence of representations, and its union is the representation on the functions on `P / M`.

## Main definitions

* `MainEquivalence.finiteTwist`, `MainEquivalence.twistEquiv`: the twisted restriction.
* `MainEquivalence.leviRestriction`: the restriction of functions to the Levi subgroup.

## Main results

* `MainEquivalence.IsCellFunction.exists_hom_of_simple`: one of these representations, as functions.
* `MainEquivalence.IsCellFunction.exists_union`: the union.
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic
open FDComod (coeffMap)
open scoped TensorProduct

namespace MainEquivalence

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  {φ : H →ₐc[k] AddMonoidAlgebra k X} {l : X →+ ℤ}

section Twist

variable (V : FDComod k H) (χ : GroupLike k (ParabolicFunctions φ l))

/-- A twisted restriction of a finite-dimensional representation. -/
def finiteTwist : FDComod k (ParabolicFunctions φ l) where
  toComod := twistedRestriction V.toComod χ
  isFinite := inferInstanceAs (Module.Finite k (V ⊗[k] k))

/-- The vectors of a twisted restriction. -/
def twistEquiv : V ≃ₗ[k] finiteTwist V χ := (TensorProduct.rid k V).symm

/-- The coefficients of a twisted restriction. -/
theorem coeffMap_twistEquiv (e : finiteTwist V χ →ₗ[k] k) (w : V) :
    coeffMap (finiteTwist V χ) e (twistEquiv V χ w) =
      Ideal.Quotient.mk (attractorIdeal (innerAction φ) l)
        (coeffMap V (e ∘ₗ (twistEquiv V χ).toLinearMap) w) * χ := by
  let I := attractorIdeal (innerAction φ) l
  let e' : V ⊗[k] k →ₗ[k] k := e
  have h (t : V ⊗[k] H) : TensorProduct.lid k (H ⧸ I) (e'.rTensor _
      (Comod.mulTensor k V k (H ⧸ I)
        ((Ideal.Quotient.mkₐ k I).toLinearMap.lTensor V t ⊗ₜ[k] ((1 : k) ⊗ₜ[k] (χ : H ⧸ I))))) =
      Ideal.Quotient.mk I (TensorProduct.lid k H
        ((e' ∘ₗ (TensorProduct.rid k V).symm.toLinearMap).rTensor H t)) * χ := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy, add_mul]
    | tmul x a =>
      rw [LinearMap.lTensor_tmul, Comod.mulTensor_tmul, LinearMap.rTensor_tmul,
        TensorProduct.lid_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
        ← Ideal.Quotient.mkₐ_eq_mk k, map_smul, smul_mul_assoc]
      rfl
  exact h (V.coact w)

end Twist

section Level

variable (φ l) in
/-- The restriction of functions from an attractor to its Levi subgroup. -/
abbrev leviRestriction : ParabolicFunctions φ l →ₐc[k] H ⧸ fixedIdeal (innerAction φ) l :=
  inclusionHom (k := k) (attractorIdeal_le_fixedIdeal (innerAction φ) l)

variable {d : H} {g : GroupLike k (ParabolicFunctions φ l)} {μ : X} {n : ℕ} {V : FDComod k H}
  {ξ : V →ₗ[k] k} {v : V}

/-- The restriction to the Levi subgroup of a function with a character. -/
theorem leviRestriction_mk (hd : IsCellFunction φ l d g) {f : H}
    (hf : f ∈ oppositeFunctions φ l d n) :
    leviRestriction φ l (Ideal.Quotient.mk _ f) =
      Coalgebra.counit (R := k) f • leviRestriction φ l (g ^ n : GroupLike k _) := by
  have h := hf (q := subgroupPoints (fixedIdeal (innerAction φ) l) (universalPoint k _))
    (pointHom_eq_zero_of_fixed fun _ => subgroupPoints_vanish _ _) 1
  rw [mul_one, pointHom_one] at h
  rw [GroupLike.val_pow, map_pow, ← hd.mk_eq, inclusionHom_mk, inclusionHom_mk, Algebra.smul_def,
    mul_comm]
  exact h

/-- The map of a representation, twisted by a power of a character, to the functions on the quotient
of the attractor by its Levi subgroup. -/
theorem exists_cellMap (hd : IsCellFunction φ l d g)
    (hξ : ∀ w, coeffMap V ξ w ∈ oppositeFunctions φ l d n) :
    ∃ q : twistedRestriction V.toComod (g ^ n)⁻¹ ⟶
        functionComodule (invariantCoaction (leviRestriction φ l)),
      ∀ w, (rightInvariants (leviRestriction φ l)).val
        (Comod.Hom.toLinearMap q (twistEquiv V _ w)) = antipode k
          (Ideal.Quotient.mk (attractorIdeal (innerAction φ) l) (coeffMap V ξ w) *
            ((g ^ n)⁻¹ : GroupLike k _)) := by
  let e := ξ ∘ₗ (twistEquiv V (g ^ n)⁻¹).symm.toLinearMap
  have he (w : V) : e (twistEquiv V _ w) = ξ w :=
    congrArg ξ ((twistEquiv V (g ^ n)⁻¹).symm_apply_apply w)
  have h (w : V) := coeffMap_twistEquiv V (g ^ n)⁻¹ e w
  rw [show e ∘ₗ (twistEquiv V _).toLinearMap = ξ from LinearMap.ext he] at h
  obtain ⟨q, hq⟩ := exists_hom_functionComodule_of_form (N := finiteTwist V (g ^ n)⁻¹) (e := e)
    (π := leviRestriction φ l) fun x => by
      obtain ⟨w, rfl⟩ := (twistEquiv V (g ^ n)⁻¹).surjective x
      rw [h, map_mul, leviRestriction_mk hd (hξ w), smul_mul_assoc, ← map_mul, ← GroupLike.val_mul,
        mul_inv_cancel, GroupLike.val_one, map_one, FDComod.counit_coeffMap, he,
        Algebra.algebraMap_eq_smul_one]
  exact ⟨q, fun w => (hq _).trans (congrArg _ (h w))⟩

variable [IsDomain H]

/-- The forms on the twisted restriction that the Levi subgroup keeps are a line. -/
theorem IsCellFunction.eq_smul_of_forall (hd : IsCellFunction φ l d g) [Simple V]
    (hμ : φ d = AddMonoidAlgebra.single μ 1)
    (hξ : ∀ w, coeffMap V ξ w ∈ oppositeFunctions φ l d n) (hv : coeffMap V ξ v = d ^ n)
    {e : finiteTwist V (g ^ n)⁻¹ →ₗ[k] k}
    (he : ∀ x, leviRestriction φ l (coeffMap _ e x) = algebraMap k _ (e x)) :
    e ∘ₗ (twistEquiv V _).toLinearMap = e (twistEquiv V _ v) • ξ := by
  let η : V →ₗ[k] k := e ∘ₗ (twistEquiv V (g ^ n)⁻¹).toLinearMap
  have hη (w : V) : φ (coeffMap V η w) = η w • AddMonoidAlgebra.single (n • μ) 1 := by
    have h := congrArg (leviTorus φ l) (he (twistEquiv V _ w))
    have h₁ : leviTorus φ l (leviRestriction φ l (g ^ n : GroupLike k _)) =
        AddMonoidAlgebra.single (n • μ) 1 := by
      rw [GroupLike.val_pow, ← hd.mk_eq, ← map_pow]
      change φ (d ^ n) = _
      rw [map_pow, hμ, AddMonoidAlgebra.single_pow, one_pow]
    rw [coeffMap_twistEquiv, map_mul, map_mul, AlgHomClass.commutes] at h
    have h₂ := congrArg (· * leviTorus φ l (leviRestriction φ l (g ^ n : GroupLike k _))) h
    rw [mul_assoc, ← map_mul, ← map_mul, ← map_mul, ← GroupLike.val_mul, inv_mul_cancel,
      GroupLike.val_one, map_one, mul_one, h₁, ← Algebra.smul_def] at h₂
    exact h₂
  have hact (w : V) : FDComod.act (FDComod.weightFunctional φ (n • μ)) V w = ξ w • v := by
    refine injective_coeffMap (hv ▸ pow_ne_zero n hd.ne_zero) ?_
    rw [hd.coeffMap_act_weightFunctional hμ hξ, map_smul, hv]
  refine LinearMap.ext fun w => ?_
  have h : η (FDComod.act (FDComod.weightFunctional φ (n • μ)) V w) = η w := by
    rw [FDComod.apply_act]
    change (φ (coeffMap V η w)).coeff (n • μ) = _
    rw [hη]
    simp
  rw [hact, map_smul] at h
  exact h.symm.trans (mul_comm _ _)

/-- Every function on the quotient extends to the group after multiplication by a power of `g`. -/
theorem IsCellFunction.exists_mem_oppositeFunctions (hd : IsCellFunction φ l d g)
    (r : rightInvariants (leviRestriction φ l)) : ∃ n, ∃ f ∈ oppositeFunctions φ l d n,
      Ideal.Quotient.mk (attractorIdeal (innerAction φ) l) f =
        g ^ n * antipode k (r : ParabolicFunctions φ l) := by
  obtain ⟨n, f, hf, hN⟩ := hd.exists_mk_eq (antipode k (r : ParabolicFunctions φ l))
  refine ⟨n, f, hd.mem_oppositeFunctions hN fun {R _ _ m p} hm hp => ?_, hf⟩
  obtain ⟨m, rfl⟩ := exists_subgroupPoints_eq _ hm
  obtain ⟨p, rfl⟩ := exists_subgroupPoints_eq _ hp
  let m' : Points k (ParabolicFunctions φ l) R :=
    DerivedGeometry.pointsPrecomp (leviRestriction φ l) (.of k R) m
  have hval (x : Points k (ParabolicFunctions φ l) R) : pointHom (subgroupPoints _ x) f =
      pointHom x g ^ n * pointHom x⁻¹ r := by
    refine (congrArg (pointHom x) hf).trans ?_
    rw [map_mul, map_pow, pointHom_inv]
  have hm' : subgroupPoints (fixedIdeal (innerAction φ) l) m = subgroupPoints _ m' :=
    Units.ext (WithConv.ext (AlgHom.ext fun _ => rfl))
  have hr := mem_rightInvariants_iff_pointHom.1 r.2 p⁻¹ m⁻¹
  have hdm : pointHom (subgroupPoints (attractorIdeal (innerAction φ) l) m') d = pointHom m' g :=
    congrArg (pointHom m') hd.mk_eq
  rw [hm', ← map_mul, hval, hval, hdm, pointHom_mul_groupLike, mul_inv_rev, mul_pow, mul_assoc]
  rw [map_inv] at hr
  exact congrArg (fun t => _ * (_ * t)) hr

end Level

section Reductive

variable [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hH : IsReductive k H) (B : BorelTorus k H X)
  (hl : B.IsDominant l) {d : H} {g : GroupLike k (ParabolicFunctions B.torus l)}
  (hd : IsCellFunction B.torus l d g)

include hH hl hd

/-- An irreducible representation with a highest weight vector of weight `g ^ n`, twisted by the
inverse of this character, is the space of the functions `r` on the quotient for which the product
of `g ^ n` and `p ↦ r p⁻¹` extends to the group. -/
theorem IsCellFunction.exists_hom_of_simple {n : ℕ} {V : FDComod k H} [Simple V] {v : V}
    (hv : v ≠ 0)
    (hg : (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction B.torus) l)).toLinearMap.lTensor V
      (V.coact v) = v ⊗ₜ[k] ((g ^ n : GroupLike k _) : ParabolicFunctions B.torus l)) :
    ∃ q : twistedRestriction V.toComod (g ^ n)⁻¹ ⟶
        functionComodule (invariantCoaction (leviRestriction B.torus l)), Mono q ∧
      (∀ r : rightInvariants (leviRestriction B.torus l),
        r ∈ LinearMap.range (Comod.Hom.toLinearMap q) ↔
          ∃ f ∈ oppositeFunctions B.torus l d n,
            Ideal.Quotient.mk (attractorIdeal (innerAction B.torus) l) f =
              g ^ n * antipode k (r : ParabolicFunctions B.torus l)) ∧
      ∀ q', ∃ c : k, q' = c • q := by
  have : IsDomain H := isDomain_of_connectedSpace k H
  obtain ⟨ω, hω, -⟩ := exists_weightHom B.torus l
  have hμ := hω d g hd.mk_eq
  have hdn : (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction B.torus) l)).toLinearMap.lTensor H
      (Coalgebra.comul (d ^ n)) =
        (d ^ n) ⊗ₜ[k] ((g ^ n : GroupLike k _) : ParabolicFunctions B.torus l) := by
    refine (lTensor_comul_eq_tmul_iff (π := (Bialgebra.Quotient.mkBialgHom (R := k)
      (attractorIdeal (innerAction B.torus) l)))).2 fun x p => ?_
    rw [map_pow, (lTensor_comul_eq_tmul_iff (π := (Bialgebra.Quotient.mkBialgHom (R := k)
      (attractorIdeal (innerAction B.torus) l)))).1 hd.lTensor_comul, mul_pow, map_pow,
      GroupLike.val_pow, map_pow]
  obtain ⟨ξ, hξv, -⟩ := existsUnique_dual_eq hH B hl hv hg hdn
  replace hξv : coeffMap V ξ v = d ^ n := hξv
  have hξ := coeffMap_mem_oppositeFunctions hv (hξv ▸ hd.pow_mem_oppositeFunctions n)
  obtain ⟨q, hq⟩ := exists_cellMap hd hξ
  have hS (a : ParabolicFunctions B.torus l) := Hopf.antipode_antipode_of_comm (R := k) a
  have hmk (w : V) : Ideal.Quotient.mk (attractorIdeal (innerAction B.torus) l) (coeffMap V ξ w) =
      g ^ n * antipode k ((rightInvariants (leviRestriction B.torus l)).val
        (Comod.Hom.toLinearMap q (twistEquiv V _ w))) := by
    rw [hq, hS, mul_left_comm, ← GroupLike.val_pow, ← GroupLike.val_mul, mul_inv_cancel,
      GroupLike.val_one, mul_one]
  refine ⟨q, Comod.mono_of_injective' q ((injective_iff_map_eq_zero _).2 fun x hx => ?_),
    fun r => ⟨?_, ?_⟩, fun q' => ?_⟩
  · obtain ⟨w, rfl⟩ := (twistEquiv V (g ^ n)⁻¹).surjective x
    have h := hmk w
    rw [show (rightInvariants (leviRestriction B.torus l)).val (Comod.Hom.toLinearMap q _) = 0 from
      (congrArg (rightInvariants (leviRestriction B.torus l)).val hx).trans (map_zero _), map_zero,
      mul_zero] at h
    exact congrArg (twistEquiv V _) (injective_coeffMap (hξv ▸ pow_ne_zero n hd.ne_zero)
      ((hd.eq_zero_of_mk_eq_zero (hξ w) h).trans (map_zero _).symm)) |>.trans (map_zero _)
  · rintro ⟨x, rfl⟩
    obtain ⟨w, rfl⟩ := (twistEquiv V (g ^ n)⁻¹).surjective x
    exact ⟨_, hξ w, hmk w⟩
  · rintro ⟨f, hf, hr⟩
    obtain ⟨w, rfl⟩ := hd.mem_range_coeffMap hH hμ hξ ⟨v, hξv⟩ hf
    refine ⟨twistEquiv V _ w, Subtype.ext ?_⟩
    have h := congrArg (antipode k) ((g.2.isUnit.pow n).mul_left_cancel ((hmk w).symm.trans hr))
    rwa [hS, hS] at h
  · obtain ⟨e, he, hqe⟩ := exists_form_eq (N := finiteTwist V (g ^ n)⁻¹) q'
    have h := hd.eq_smul_of_forall hμ hξ hξv he
    refine ⟨e (twistEquiv V _ v), Comod.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)⟩
    obtain ⟨w, rfl⟩ := (twistEquiv V (g ^ n)⁻¹).surjective x
    refine (hqe _).trans ?_
    have hc (c : k) : coeffMap V (c • ξ) w = c • coeffMap V ξ w := by
      rw [FDComod.coeffMap_apply, LinearMap.rTensor_smul, LinearMap.smul_apply, map_smul]
      rfl
    rw [coeffMap_twistEquiv, h, hc, ← Ideal.Quotient.mkₐ_eq_mk k, map_smul, smul_mul_assoc,
      map_smul]
    exact congrArg (_ • ·) (hq w).symm

/-- **The functions on the quotient of a parabolic subgroup by its Levi subgroup** are the union of
irreducible representations of the group, twisted by the powers of a character. -/
theorem IsCellFunction.exists_union {V : ℕ → FDComod k H} [∀ n, Simple (V n)] {v : ∀ n, V n}
    (hv : ∀ n, v n ≠ 0)
    (hg : ∀ n, (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction B.torus) l)).toLinearMap.lTensor
      (V n) ((V n).coact (v n)) =
        v n ⊗ₜ[k] ((g ^ n : GroupLike k _) : ParabolicFunctions B.torus l)) :
    let ι := inclusionHom (k := k) (attractorIdeal_le_fixedIdeal (innerAction B.torus) l)
    let W := fun n => twistedRestriction (V n).toComod (g ^ n)⁻¹
    ∃ (q : ∀ n, W n ⟶ functionComodule (invariantCoaction ι)) (w : ∀ n, W n ⟶ W (n + 1)),
      (∀ n, Mono (q n)) ∧ (∀ n, w n ≫ q (n + 1) = q n) ∧
      (∀ r, ∃ n, r ∈ LinearMap.range (Comod.Hom.toLinearMap (q n))) ∧
      ∀ n (w' : W n ⟶ W (n + 1)), ∃ a : k, w' = a • w n := by
  intro ι W
  have : IsDomain H := isDomain_of_connectedSpace k H
  choose q hq hr hq' using fun n => hd.exists_hom_of_simple hH B hl (hv n) (hg n)
  have hle (n : ℕ) : LinearMap.range (Comod.Hom.toLinearMap (q n)) ≤
      LinearMap.range (Comod.Hom.toLinearMap (q (n + 1))) := fun r h => by
    obtain ⟨f, hf, hfr⟩ := (hr n r).1 h
    refine (hr (n + 1) r).2 ⟨d * f, mul_mem_oppositeFunctions hd.self_mem_oppositeFunctions hf, ?_⟩
    rw [map_mul, hd.mk_eq, hfr, pow_succ', mul_assoc]
  choose w hw using fun n => exists_comp_eq_of_range_le (q n) (q (n + 1)) (hle n)
  refine ⟨q, w, hq, hw, fun r => ?_, fun n w' => ?_⟩
  · obtain ⟨n, h⟩ := hd.exists_mem_oppositeFunctions r
    exact ⟨n, (hr n r).2 h⟩
  · obtain ⟨a, ha⟩ := hq' n (w' ≫ q (n + 1))
    refine ⟨a, (cancel_mono (q (n + 1))).1 ?_⟩
    rw [ha, Linear.smul_comp, hw]

end Reductive

end MainEquivalence
