/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.MatrixFactorization.Equivariant.Linear
import Canon.MatrixFactorization.Equivariant.Strict

/-!
# Subquotients of a factorisation along a map

Subspaces of the underlying space of a factorisation on `S` that the group, the parity and the
operators at the values of an equivariant map `j : S' → S` preserve give, as their quotient, a
factorisation on `S'` of the potential pulled back.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `MatrixFactorization.EquivariantFactorization.IsStableAlong`: such a subspace.
* `MatrixFactorization.EquivariantFactorization.subquotient`: the factorisation on `S'`.
-/

noncomputable section

namespace MatrixFactorization.EquivariantFactorization

open BorelSpace

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S S' : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ}

/-- A subspace preserved by the group, the parity and the operators at the values of `j`. -/
structure IsStableAlong (P : MixedFactorization S F) (j : S'.Point → S.Point)
    (A : Submodule ℂ P.carrier) : Prop where
  rep : ∀ h, ∀ w ∈ A, P.rep h w ∈ A
  sign : ∀ w ∈ A, P.sign w ∈ A
  diff : ∀ T z, ∀ w ∈ A, P.diff T (j z) w ∈ A

variable {P : MixedFactorization S F} {j : S'.Point → S.Point}
  {A B : Submodule ℂ P.carrier}

/-- A subspace as one of a larger one. -/
abbrev withinCarrier (A B : Submodule ℂ P.carrier) : Submodule ℂ A :=
  B.comap A.subtype

theorem exists_quotientExtension :
    ∃ p : P.carrier →ₗ[ℂ] A ⧸ withinCarrier A B,
      ∀ a : A, p a.1 = Submodule.Quotient.mk a := by
  obtain ⟨p, hp⟩ := (withinCarrier A B).mkQ.exists_extend
  exact ⟨p, fun a => LinearMap.congr_fun hp a⟩

/-- The action on the quotient. -/
def subquotientRep (hA : P.IsStableAlong j A) (hB : P.IsStableAlong j B) :
    Representation ℂ (EquivGroup G n ℓ) (A ⧸ withinCarrier A B) where
  toFun h := (withinCarrier A B).mapQ _ ((P.rep h).restrict (hA.rep h))
    fun a (ha : a.1 ∈ B) => hB.rep h a.1 ha
  map_one' := by
    refine LinearMap.ext fun q => ?_
    induction q using Submodule.Quotient.induction_on with
    | _ a => exact congrArg Submodule.Quotient.mk (Subtype.ext (by simp))
  map_mul' g h := by
    refine LinearMap.ext fun q => ?_
    induction q using Submodule.Quotient.induction_on with
    | _ a => exact congrArg Submodule.Quotient.mk (Subtype.ext (by simp))

theorem subquotientRep_mk (hA : P.IsStableAlong j A) (hB : P.IsStableAlong j B)
    (h : EquivGroup G n ℓ) (a : A) : subquotientRep hA hB h (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk ⟨P.rep h a.1, hA.rep h a.1 a.2⟩ :=
  rfl

/-- The parity on the quotient. -/
def subquotientSign (hA : P.IsStableAlong j A) (hB : P.IsStableAlong j B) :
    (A ⧸ withinCarrier A B) →ₗ[ℂ] A ⧸ withinCarrier A B :=
  (withinCarrier A B).mapQ _ (P.sign.restrict hA.sign) fun a (ha : a.1 ∈ B) => hB.sign a.1 ha

/-- The operators on the quotient. -/
def subquotientField (hA : P.IsStableAlong j A) (hB : P.IsStableAlong j B) :
    S'.Field (A ⧸ withinCarrier A B) (A ⧸ withinCarrier A B) := fun T z =>
  (withinCarrier A B).mapQ _ ((P.diff T (j z)).restrict (hA.diff T z))
    fun a (ha : a.1 ∈ B) => hB.diff T z a.1 ha

variable (hequiv : ∀ (h : EquivGroup G n ℓ) z, j (h • z) = h • j z)
  (hreg : ∀ a ∈ S.ring, (fun z => a (j z)) ∈ S'.ring)
  (hA : P.IsStableAlong j A) (hB : P.IsStableAlong j B)

include hA in
/-- The total operator keeps values at `j` in the subspace. -/
theorem total_mem_stable (hequiv : ∀ (h : EquivGroup G n ℓ) z, j (h • z) = h • j z)
    {x : Finset (Root n ℓ) → S.Point → P.carrier} (hx : x ∈ S.cochains P.carrier)
    (hxA : ∀ T z, x T (j z) ∈ A) (T : Finset (Root n ℓ)) (z : S'.Point) :
    P.total x T (j z) ∈ A := by
  have hlie : ∀ (a : Root n ℓ) T z, S.lie P.rep a (x T) (j z) ∈ A := fun a T z => by
    have h := curveDeriv_mem (U := A.comap (LinearMap.proj (j z) : (S.Point → P.carrier) →ₗ[ℂ] _))
      (curve_mem P.rational a (hx T)) fun t => ?_
    · exact h
    · show P.rep (rootSubgroup a t) (x T ((rootSubgroup a t)⁻¹ • j z)) ∈ A
      rw [← hequiv]
      exact hA.rep _ _ (hxA T _)
  show S.ceOn P.rep Finset.univ x T (j z) + S.act P.sign P.sign P.diff x T (j z) ∈ A
  refine add_mem ?_ ?_
  · simp only [ceOn, Finset.sum_apply, Pi.sub_apply, Forms.ext_apply, bracketForm, Forms.int,
      lieForm]
    refine sum_mem fun a _ => sub_mem ?_ ?_
    · split_ifs
      exacts [A.smul_mem _ (hlie _ _ _), zero_mem _]
    · refine sum_mem fun b _ => ?_
      repeat' first
        | exact zero_mem _
        | exact hxA _ _
        | refine A.smul_mem _ ?_
        | split_ifs
  · simp only [act, Forms.mul, LinearMap.id_apply, P.homogeneous.conjParity_pow P.sign_sign,
      LinearMap.smul_apply]
    exact sum_mem fun U _ => A.smul_mem _ (A.smul_mem _ (hA.diff _ _ _ (hxA _ _)))

theorem isRationalRep_subquotientRep : IsRationalRep R₀ (subquotientRep hA hB) := fun q => by
  induction q using Submodule.Quotient.induction_on with
  | _ a =>
    obtain ⟨p, hp⟩ := exists_quotientExtension (P := P) (A := A) (B := B)
    convert linearMap_comp_mem_regularMaps p (P.rational a.1) using 1
    funext h
    exact (hp ⟨P.rep h a.1, hA.rep h a.1 a.2⟩).symm

include hequiv hreg in
theorem isHomogeneous_subquotientField :
    S'.IsHomogeneous (subquotientRep hA hB) (subquotientSign hA hB) (subquotientRep hA hB)
      (subquotientSign hA hB) 1 (subquotientField hA hB) where
  regular T q := by
    induction q using Submodule.Quotient.induction_on with
    | _ a =>
      obtain ⟨p, hp⟩ := exists_quotientExtension (P := P) (A := A) (B := B)
      convert linearMap_comp_mem_regularMaps p
        (comp_mem_regularMaps j hreg (P.homogeneous.regular T a.1)) using 1
      funext z
      exact (hp ⟨P.diff T (j z) a.1, hA.diff T z a.1 a.2⟩).symm
  parity T z q := by
    induction q using Submodule.Quotient.induction_on with
    | _ a =>
      exact congrArg Submodule.Quotient.mk (Subtype.ext (P.homogeneous.parity T (j z) a.1))
  equivariant s T z q := by
    induction q using Submodule.Quotient.induction_on with
    | _ a =>
      refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
      show P.diff T (j (strongIncl G n ℓ s • z)) (P.rep (strongIncl G n ℓ s) a.1) = _
      rw [hequiv]
      exact P.homogeneous.equivariant s T (j z) a.1

/-- The quotient of two stable subspaces as a factorisation on `S'`. -/
def subquotient : MixedFactorization S' fun z => F (j z) where
  carrier := A ⧸ withinCarrier A B
  rep := subquotientRep hA hB
  rational := isRationalRep_subquotientRep hA hB
  sign := subquotientSign hA hB
  sign_sign q := by
    induction q using Submodule.Quotient.induction_on with
    | _ a => exact congrArg Submodule.Quotient.mk (Subtype.ext (P.sign_sign a.1))
  sign_rep h q := by
    induction q using Submodule.Quotient.induction_on with
    | _ a => exact congrArg Submodule.Quotient.mk (Subtype.ext (P.sign_rep h a.1))
  diff := subquotientField hA hB
  homogeneous := isHomogeneous_subquotientField hequiv hreg hA hB
  filtered := by
    obtain ⟨N, Φ, h0, hN, hanti, hrep, hsign, hraise⟩ := P.filtered
    refine ⟨N, fun k => ((Φ k).comap A.subtype).map (withinCarrier A B).mkQ, ?_, ?_, ?_, ?_, ?_,
      ?_⟩
    · show ((Φ 0).comap A.subtype).map (withinCarrier A B).mkQ = ⊤
      rw [h0, Submodule.comap_top, Submodule.map_top, Submodule.range_mkQ]
    · show ((Φ N).comap A.subtype).map (withinCarrier A B).mkQ = ⊥
      rw [hN, Submodule.comap_bot, A.ker_subtype, Submodule.map_bot]
    · exact fun i k hik => Submodule.map_mono (Submodule.comap_mono (hanti hik))
    · rintro k h _ ⟨a, ha, rfl⟩
      exact ⟨⟨P.rep h a.1, hA.rep h a.1 a.2⟩, hrep k h a.1 ha, rfl⟩
    · rintro k _ ⟨a, ha, rfl⟩
      exact ⟨⟨P.sign a.1, hA.sign a.1 a.2⟩, hsign k a.1 ha, rfl⟩
    · rintro T hT z k _ ⟨a, ha, rfl⟩
      exact ⟨⟨P.diff T (j z) a.1, hA.diff T z a.1 a.2⟩, hraise T hT (j z) k a.1 ha, rfl⟩
  total_total := by
    refine total_total_of_const (isRationalRep_subquotientRep hA hB) (fun q => ?_)
      (isHomogeneous_subquotientField hequiv hreg hA hB).regular
      (isHomogeneous_subquotientField hequiv hreg hA hB).parity fun q => ?_
    · induction q using Submodule.Quotient.induction_on with
      | _ a => exact congrArg Submodule.Quotient.mk (Subtype.ext (P.sign_sign a.1))
    obtain ⟨p, hp⟩ := exists_quotientExtension (P := P) (A := A) (B := B)
    let read : (Finset (Root n ℓ) → S.Point → P.carrier) →
        Finset (Root n ℓ) → S'.Point → A ⧸ withinCarrier A B := fun x T z => p (x T (j z))
    have key : ∀ {x : Finset (Root n ℓ) → S.Point → P.carrier}, x ∈ S.cochains P.carrier →
        (∀ T z, x T (j z) ∈ A) → S'.totalOp (subquotientRep hA hB) (subquotientSign hA hB)
          (subquotientField hA hB) (read x) = read (P.total x) := by
      intro x hx hxA
      funext T z
      have hmk : ∀ T z, read x T z = Submodule.Quotient.mk ⟨x T (j z), hxA T z⟩ :=
        fun T z => hp ⟨x T (j z), hxA T z⟩
      have hlie : ∀ (a : Root n ℓ) T z, S'.lie (subquotientRep hA hB) a (read x T) z =
          p (S.lie P.rep a (x T) (j z)) := fun a T z => by
        let L : (S.Point → P.carrier) →ₗ[ℂ] S'.Point → A ⧸ withinCarrier A B :=
          LinearMap.pi fun z => p ∘ₗ LinearMap.proj (j z)
        refine congrFun (Eq.trans ?_ (curveDeriv_linearMap L (curve_mem P.rational a (hx T)))) z
        refine congrArg curveDeriv (funext fun t => funext fun z => ?_)
        show subquotientRep hA hB (rootSubgroup a t) (read x T ((rootSubgroup a t)⁻¹ • z)) =
          p (P.rep (rootSubgroup a t) (x T ((rootSubgroup a t)⁻¹ • j z)))
        rw [hmk, subquotientRep_mk, ← hp]
        simp only [hequiv]
      have hdiff : ∀ U T z, subquotientField hA hB U z (read x T z) =
          p (P.diff U (j z) (x T (j z))) := fun U T z => by
        rw [hmk]
        exact (hp ⟨_, hA.diff U z _ (hxA T z)⟩).symm
      show S'.ceOn (subquotientRep hA hB) Finset.univ (read x) T z +
          S'.act (subquotientSign hA hB) (subquotientSign hA hB) (subquotientField hA hB) (read x) T z =
        p (S.ceOn P.rep Finset.univ x T (j z) + S.act P.sign P.sign P.diff x T (j z))
      rw [map_add]
      congr 1
      · simp only [ceOn, Finset.sum_apply, Pi.sub_apply, map_sum, map_sub, Forms.ext_apply,
          bracketForm, Forms.int, lieForm, hlie, apply_ite (DFunLike.coe p), map_zero, map_smul]
        rfl
      · simp only [act, Forms.mul, map_sum, map_smul, LinearMap.id_apply,
          P.homogeneous.conjParity_pow P.sign_sign,
          (isHomogeneous_subquotientField hequiv hreg hA hB).conjParity_pow (fun q => by
            induction q using Submodule.Quotient.induction_on with
            | _ a => exact congrArg Submodule.Quotient.mk (Subtype.ext (P.sign_sign a.1))),
          LinearMap.smul_apply, hdiff]
    induction q using Submodule.Quotient.induction_on with
    | _ a =>
      have hc : Forms.single (∅ : Finset (Root n ℓ)) (fun _ : S.Point => a.1) ∈
          S.cochains P.carrier := const_mem_cochains a.1
      have hcA : ∀ T z, Forms.single (∅ : Finset (Root n ℓ)) (fun _ : S.Point => a.1) T (j z) ∈ A :=
        fun T z => by
          by_cases hT : T = ∅
          · subst hT
            simp [Forms.single_apply_self]
          · simp [Forms.single_apply_ne hT]
      have e : read (Forms.single ∅ fun _ => a.1) =
          Forms.single ∅ fun _ => Submodule.Quotient.mk a := funext fun T => funext fun z => by
        by_cases hT : T = ∅
        · subst hT
          simp [read, Forms.single_apply_self, hp]
        · simp [read, Forms.single_apply_ne hT]
      rw [← e, key hc hcA, key (P.total_mem_cochains hc) (total_mem_stable hA hequiv hc hcA)]
      funext T z
      show p (P.total (P.total (Forms.single ∅ fun _ => a.1)) T (j z)) =
        F (j z) • p (Forms.single ∅ (fun _ => a.1) T (j z))
      rw [show P.total (P.total (Forms.single ∅ fun _ => a.1)) =
        S.potentialMul F (Forms.single ∅ fun _ => a.1) from P.total_total _ hc, ← map_smul]
      rfl

end MatrixFactorization.EquivariantFactorization

end
