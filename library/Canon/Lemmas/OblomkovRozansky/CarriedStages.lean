/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.QuotientObj
import Canon.Lemmas.OblomkovRozansky.FramedPresentations
import Canon.Lemmas.OblomkovRozansky.GeneratorStages
import Canon.Lemmas.OblomkovRozansky.KoszulQuotientLeft

/-!
# The stages of a generator carried to another space

A factorisation on another space that is a generator carried along a map of points has, beside a
further factor, the Čech homology of that factor on the common zeros: first of the equations
outside `P`, then of the functions paired with those in `P`.  The weights are shifted by the
character of the product of the generators of `P`.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `OblomkovRozansky.IsCarriedAlong`: a factorisation is another carried along a map.

## Main results

* `OblomkovRozansky.IsSplitBasis.exists_nonempty_homology_carried`.
-/

noncomputable section

open Matrix MatrixFactorization
open scoped TensorProduct

namespace OblomkovRozansky

attribute [local instance 1100] LinearOrder.toDecidableEq

variable {n ℓ : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι]
  {F : (configurationSpace n ℓ).Point → ℂ}
  {X : MixedFactorization (configurationSpace n ℓ) F}
  {row : ι → (configurationSpace n ℓ).Point → ℂ}
  {χ : ι → StrongGroup (GL (Fin n) ℂ) n ℓ → ℂˣ} {χ₀ : StrongGroup (GL (Fin n) ℂ) n ℓ → ℂˣ}
  {p₀ : ℕ} {P : Finset ι} {e : Module.Basis (Finset ι) ℂ X.carrier}

omit [Fintype ι] [LinearOrder ι] in
theorem widen_univ : widen (Finset.univ : Finset {a // a ∈ P}) = P := by
  ext a
  simp

theorem monomialAt_splitEquiv_empty (D : Finset {a // a ∈ P}) (s : ℂ) :
    monomialAt (splitEquiv e P) ∅ (Pi.single D s) = s • e (widen D) := by
  rw [monomialAt_splitEquiv, Finset.sum_eq_single D (fun C _ hC => by simp [hC])
    fun h => absurd (Finset.mem_univ D) h]
  simp [joined]

namespace IsSplitBasis

variable (hS : IsSplitBasis row χ χ₀ p₀ P e)
include hS

omit [Fintype ι] in
/-- The whole group preserves both degrees, as `T_sc` is central. -/
theorem coord_rep_eq_zero (g : EquivGroup (GL (Fin n) ℂ) n ℓ) {A A' : Finset ι}
    (h : A'.card ≠ A.card ∨ (A' ∩ P).card ≠ (A ∩ P).card) :
    e.coord A' (X.rep g (e A)) = 0 := by
  by_contra hne
  have key : ∀ l μ : ℂˣ, (l ^ 2) ^ (A ∩ P).card * μ ^ A.card =
      (l ^ 2) ^ (A' ∩ P).card * μ ^ A'.card := fun l μ => by
    set s := scalingPair n ℓ l μ with hs
    have hcomm : Commute (strongIncl (GL (Fin n) ℂ) n ℓ s) g := by
      refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) ?_)
      · simp [s, scalingPair, strongIncl]
      · simp [s, scalingPair, strongIncl]
      · exact mul_comm _ _
    have hcoord : ∀ v, e.coord A' (X.rep (strongIncl (GL (Fin n) ℂ) n ℓ s) v) =
        ((χ₀ s * ∏ a ∈ A', χ a s : ℂˣ) : ℂ) * e.coord A' v :=
      LinearMap.congr_fun (f := e.coord A' ∘ₗ X.rep (strongIncl (GL (Fin n) ℂ) n ℓ s))
        (g := ((χ₀ s * ∏ a ∈ A', χ a s : ℂˣ) : ℂ) • e.coord A') (e.ext fun B => by
          rcases eq_or_ne A' B with rfl | hB
          · simp [hS.rep]
          · simp [hS.rep, hB])
    have h1 := hcoord (X.rep g (e A))
    rw [← Module.End.mul_apply, ← map_mul, hcomm.eq, map_mul, Module.End.mul_apply, hS.rep,
      map_smul, map_smul, smul_eq_mul] at h1
    have h2 := mul_left_cancel (Units.ext (mul_right_cancel₀ hne h1))
    have hprod : ∀ B : Finset ι, ∏ a ∈ B, χ a s = (l ^ 2) ^ (B ∩ P).card * μ ^ B.card :=
      fun B => by
      rw [hs, Finset.prod_congr rfl fun a _ => hS.weight a l μ, Finset.prod_mul_distrib,
        Finset.prod_ite_mem, Finset.prod_const, Finset.prod_const]
    rwa [hprod, hprod] at h2
  set ν : ℂˣ := Units.mk0 2 two_ne_zero with hν
  have h₁ := congrArg (Units.val (α := ℂ)) (key 1 ν)
  have h₂ := congrArg (Units.val (α := ℂ)) (key ν 1)
  simp only [one_pow, one_mul, mul_one, Units.val_pow_eq_pow_val, hν, Units.val_mk0,
    ← pow_mul] at h₁ h₂
  have e₁ := Nat.pow_right_injective le_rfl (by exact_mod_cast h₁ : 2 ^ A.card = 2 ^ A'.card)
  have e₂ := Nat.pow_right_injective le_rfl
    (by exact_mod_cast h₂ : 2 ^ (2 * (A ∩ P).card) = 2 ^ (2 * (A' ∩ P).card))
  omega

omit [Fintype ι] in
/-- The product of the generators of `P` spans an invariant line. -/
theorem rep_apply_self (g : EquivGroup (GL (Fin n) ℂ) n ℓ) :
    X.rep g (e P) = e.coord P (X.rep g (e P)) • e P := e.ext_elem fun A' => by
  rcases eq_or_ne A' P with rfl | hne
  · simp
  · rw [map_smul, Finsupp.smul_apply, e.repr_self, Finsupp.single_eq_of_ne hne, smul_zero]
    refine hS.coord_rep_eq_zero g ?_
    by_contra hc
    simp only [ne_eq, not_or, not_not, Finset.inter_self] at hc
    have hP : A' ∩ P = P := Finset.eq_of_subset_of_card_le Finset.inter_subset_right hc.2.ge
    exact hne (Finset.eq_of_subset_of_card_le (hP ▸ Finset.inter_subset_left) hc.1.le).symm

omit [Fintype ι] in
/-- The derivative of the representation vanishes on that line. -/
theorem rootPart_self (b : Root n ℓ) : rootPart e b P P = 0 := by
  let f : EquivGroup (GL (Fin n) ℂ) n ℓ →* ℂ :=
    { toFun := fun g => e.coord P (X.rep g (e P))
      map_one' := by simp
      map_mul' := fun g h => by
        rw [map_mul, Module.End.mul_apply, hS.rep_apply_self h, map_smul, map_smul]
        simp [mul_comm] }
  have h : ∀ t, e.coord P (X.rep (rootSubgroup b t) (e P)) = 1 := fun t =>
    show ((f.toHomUnits (rootSubgroup b t) : ℂˣ) : ℂ) = 1 by
      rw [map_rootSubgroup_eq_one]
      rfl
  simp only [rootPart, h, curveDeriv_const]

end IsSplitBasis

/-- `B` is `X` carried along `ψ` by the homomorphism `θ`: the corrections may be carried along
any map of forms that keeps their degree. -/
structure IsCarriedAlong {N ℓ' : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
    {S : BorelSpace G R₀ N ℓ'} {FB : S.Point → ℂ} (B : MixedFactorization S FB)
    (X : MixedFactorization (configurationSpace n ℓ) F) (L : B.carrier ≃ₗ[ℂ] X.carrier)
    (ψ : S.Point → (configurationSpace n ℓ).Point)
    (θ : EquivGroup G N ℓ' →* EquivGroup (GL (Fin n) ℂ) n ℓ) : Prop where
  left : ∀ g : G, (θ (g, 1, 1)).2 = 1
  rep : ∀ h w, L (B.rep h w) = X.rep (θ h) (L w)
  sign : ∀ w, L (B.sign w) = X.sign (L w)
  diff_empty : ∀ z w, L (B.diff ∅ z w) = X.diff ∅ (ψ z) (L w)
  diff_card : ∀ T z (f : X.carrier →ₗ[ℂ] ℂ) w,
    (∀ T', T'.card = T.card → f (X.diff T' (ψ z) (L w)) = 0) → f (L (B.diff T z w)) = 0

variable {N ℓ' : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
  {S : BorelSpace G R₀ N ℓ'} {FB : S.Point → ℂ} {B : MixedFactorization S FB}
  {L : B.carrier ≃ₗ[ℂ] X.carrier} {ψ : S.Point → (configurationSpace n ℓ).Point}
  {θ : EquivGroup G N ℓ' →* EquivGroup (GL (Fin n) ℂ) n ℓ}

namespace IsSplitBasis

variable (hS : IsSplitBasis row χ χ₀ p₀ P e)
include hS

omit [Fintype ι] in
/-- With trivial characters the strongly acting group acts trivially. -/
theorem leftTrivial (hχ : ∀ a g, χ a (g, 1, 1) = 1) (hχ₀ : ∀ g, χ₀ (g, 1, 1) = 1) :
    X.LeftTrivial := fun g w => by
  refine LinearMap.congr_fun (f := X.rep ((g, 1, 1) : EquivGroup _ n ℓ)) (g := LinearMap.id)
    (e.ext fun A => ?_) w
  rw [← BorelSpace.strongIncl_left, hS.rep, hχ₀, Finset.prod_congr rfl fun a _ => hχ a g]
  simp

end IsSplitBasis

/-- The splitting of a carried factorisation. -/
abbrev carriedSplit (L : B.carrier ≃ₗ[ℂ] X.carrier) (e : Module.Basis (Finset ι) ℂ X.carrier)
    (P : Finset ι) : B.carrier ≃ₗ[ℂ] (Finset {a // a ∉ P} → Finset {a // a ∈ P} → ℂ) :=
  L ≪≫ₗ splitEquiv e P

theorem componentAt_carriedSplit (B₀ : Finset {a // a ∉ P}) (w : B.carrier) :
    componentAt (carriedSplit L e P) B₀ w = componentAt (splitEquiv e P) B₀ (L w) :=
  rfl

theorem map_monomialAt_carriedSplit (B₀ : Finset {a // a ∉ P}) (v : Finset {a // a ∈ P} → ℂ) :
    L (monomialAt (carriedSplit L e P) B₀ v) = monomialAt (splitEquiv e P) B₀ v := by
  simp [carriedSplit, monomialAt]

theorem componentAt_apply_monomialAt (M : X.carrier →ₗ[ℂ] X.carrier) (B₀ B₁ : Finset {a // a ∉ P})
    (v : Finset {a // a ∈ P} → ℂ) (C' : Finset {a // a ∈ P}) :
    componentAt (splitEquiv e P) B₁ (M (monomialAt (splitEquiv e P) B₀ v)) C' =
      ∑ C, v C * (Forms.shuffle (widen B₀) (widen C) * Forms.shuffle (widen B₁) (widen C') *
        e.repr (M (e (joined B₀ C))) (joined B₁ C')) := by
  simp only [componentAt_splitEquiv, monomialAt_splitEquiv, map_sum, map_smul,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun C _ => by ring

theorem componentAt_carriedSplit_empty_apply (w : B.carrier) (C : Finset {a // a ∈ P}) :
    componentAt (carriedSplit L e P) ∅ w C = e.repr (L w) (widen C) := by
  rw [componentAt_carriedSplit, componentAt_splitEquiv]
  simp [joined]

namespace IsCarriedAlong

variable (hB : IsCarriedAlong B X L ψ θ) (hS : IsSplitBasis row χ χ₀ p₀ P e)
include hB hS

/-- The field lowers the monomials outside `P` by at most one. -/
theorem componentAt_diff_eq_zero (T : Finset (Root N ℓ')) (z : S.Point)
    {B₀ B₁ : Finset {a // a ∉ P}} (hB₀ : B₁.card < B₀.card)
    (hor : T ≠ ∅ ∨ B₁.card + 1 < B₀.card) (v : Finset {a // a ∈ P} → ℂ) :
    componentAt (carriedSplit L e P) B₁ (B.diff T z (monomialAt (carriedSplit L e P) B₀ v)) = 0 :=
    funext fun C' => by
  refine hB.diff_card T z ((LinearMap.proj C') ∘ₗ componentAt (splitEquiv e P) B₁) _
    fun T' hT' => ?_
  show componentAt (splitEquiv e P) B₁
    (X.diff T' (ψ z) (L (monomialAt (carriedSplit L e P) B₀ v))) C' = 0
  rw [map_monomialAt_carriedSplit, componentAt_apply_monomialAt]
  refine Finset.sum_eq_zero fun C _ => ?_
  rw [hS.diff_eq_zero T' (ψ z), mul_zero, mul_zero]
  simp only [card_joined, joined_inter, joined_sdiff, Finset.card_map]
  rcases T.eq_empty_or_nonempty with hT | hT
  · have := hor.resolve_left (not_not.2 hT)
    omega
  · have := Finset.card_pos.2 hT
    omega

/-- The leading part is the contraction with the equations outside `P`. -/
theorem componentAt_diff_empty (hX : X.LeftTrivial) {rowB : {a // a ∉ P} → S.leftInvariants}
    (hrowB : ∀ a z, (rowB a : S.Point → ℂ) z = row a.1 (ψ z)) (z : S.Point)
    {B₀ B₁ : Finset {a // a ∉ P}} (hB₀ : B₁.card + 1 = B₀.card)
    (v : Finset {a // a ∈ P} → ℂ) :
    componentAt (carriedSplit L e P) B₁ (B.diff ∅ z (monomialAt (carriedSplit L e P) B₀ v)) =
      koszulCoeff (fun a => (rowB a : S.Point → ℂ)) z B₀ B₁ • v := by
  funext C'
  rw [componentAt_carriedSplit, hB.diff_empty, map_monomialAt_carriedSplit,
    componentAt_apply_monomialAt]
  simp only [← entry_empty hX]
  rw [Finset.sum_congr rfl fun C _ => by rw [hS.entry_joined hX hB₀ C C' ∅ (ψ z)],
    Finset.sum_eq_single C' (fun C _ hC => by rw [if_neg fun h => hC h.2, mul_zero])
      fun h => absurd (Finset.mem_univ C') h, if_pos ⟨rfl, rfl⟩, Pi.smul_apply, smul_eq_mul,
    mul_comm, koszulCoeff]
  simp only [hrowB]

/-- The group preserves the degree outside `P`. -/
theorem componentAt_rep_eq_zero (h : EquivGroup G N ℓ') {B₀ B₁ : Finset {a // a ∉ P}}
    (hne : B₀.card ≠ B₁.card) (v : Finset {a // a ∈ P} → ℂ) :
    componentAt (carriedSplit L e P) B₁ (B.rep h (monomialAt (carriedSplit L e P) B₀ v)) = 0 :=
    funext fun C' => by
  rw [componentAt_carriedSplit, hB.rep, map_monomialAt_carriedSplit, componentAt_apply_monomialAt]
  refine Finset.sum_eq_zero fun C _ => ?_
  rw [show e.repr (X.rep (θ h) (e (joined B₀ C))) (joined B₁ C') = 0 from
    hS.coord_rep_eq_zero (θ h) (by
      rw [card_joined, card_joined, joined_inter, joined_inter, Finset.card_map, Finset.card_map]
      omega), mul_zero, mul_zero]

/-- The parity is diagonal outside `P`. -/
theorem componentAt_sign_eq_zero {B₀ B₁ : Finset {a // a ∉ P}} (hne : B₀ ≠ B₁)
    (v : Finset {a // a ∈ P} → ℂ) :
    componentAt (carriedSplit L e P) B₁ (B.sign (monomialAt (carriedSplit L e P) B₀ v)) = 0 :=
    funext fun C' => by
  rw [componentAt_carriedSplit, hB.sign, map_monomialAt_carriedSplit,
    componentAt_splitEquiv_of_diagonal hS.sign, if_neg hne]
  rfl

variable (hX : X.LeftTrivial) {rowB : {a // a ∉ P} → S.leftInvariants}
  (hrowB : ∀ a z, (rowB a : S.Point → ℂ) z = row a.1 (ψ z))
  {Z₁ : SubMulAction (EquivGroup G N ℓ') S.Point}
  (hZ₁ : ∀ z ∈ Z₁, ∀ a, (rowB a : S.Point → ℂ) z = 0)

omit hB hS in
/-- A map that carries no higher monomial to the bottom keeps the kernel of the bottom. -/
theorem componentAt_empty_map_eq_zero {M : B.carrier →ₗ[ℂ] B.carrier}
    (hM : ∀ B₀ : Finset {a // a ∉ P}, B₀ ≠ ∅ → ∀ v,
      componentAt (carriedSplit L e P) ∅ (M (monomialAt (carriedSplit L e P) B₀ v)) = 0)
    (w : B.carrier) (hw : componentAt (carriedSplit L e P) ∅ w = 0) :
    componentAt (carriedSplit L e P) ∅ (M w) = 0 := by
  rw [← sum_monomialAt_componentAt (carriedSplit L e P) w, map_sum, map_sum]
  refine Finset.sum_eq_zero fun B₀ _ => ?_
  rcases eq_or_ne B₀ ∅ with rfl | hne
  · rw [hw, map_zero, map_zero, map_zero]
  · exact hM B₀ hne _

include hX hrowB hZ₁ in
theorem componentAt_empty_diff (T : Finset (Root N ℓ')) {z : S.Point} (hz : z ∈ Z₁) (w : B.carrier)
    (hw : componentAt (carriedSplit L e P) ∅ w = 0) :
    componentAt (carriedSplit L e P) ∅ (B.diff T z w) = 0 := by
  refine componentAt_empty_map_eq_zero (fun B₀ hne v => ?_) w hw
  have hpos := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hne)
  by_cases hor : T ≠ ∅ ∨ (∅ : Finset {a // a ∉ P}).card + 1 < B₀.card
  · exact componentAt_diff_eq_zero hB hS T z (by simpa using hpos) hor v
  · rw [not_or, not_not, not_lt, Finset.card_empty] at hor
    obtain ⟨rfl, hor⟩ := hor
    rw [componentAt_diff_empty hB hS hX hrowB z (by rw [Finset.card_empty]; omega), koszulCoeff,
      Finset.sum_eq_zero fun a _ => by rw [hZ₁ z hz a]; simp, zero_smul]

omit hB hS in
theorem surjective_componentAt :
    Function.Surjective (componentAt (carriedSplit L e P) (∅ : Finset {a // a ∉ P})) :=
  fun v => ⟨monomialAt _ ∅ v, componentAt_monomialAt_self _ ∅ v⟩

theorem componentAt_empty_rep (h : EquivGroup G N ℓ') (w : B.carrier)
    (hw : componentAt (carriedSplit L e P) ∅ w = 0) :
    componentAt (carriedSplit L e P) ∅ (B.rep h w) = 0 :=
  componentAt_empty_map_eq_zero (M := B.rep h) (fun B₀ hne => componentAt_rep_eq_zero hB hS h (by
    rw [Finset.card_empty]
    exact (Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hne)).ne')) w hw

theorem componentAt_empty_sign (w : B.carrier)
    (hw : componentAt (carriedSplit L e P) ∅ w = 0) :
    componentAt (carriedSplit L e P) ∅ (B.sign w) = 0 :=
  componentAt_empty_map_eq_zero (M := B.sign)
    (fun _ hne => componentAt_sign_eq_zero hB hS hne) w hw

variable [Fact (S.IsClosedLocus Z₁)]

/-- The bottom of the first stage. -/
def bottomObj : MixedFactorization (S.restrictSpace Z₁) fun z => FB z.1 :=
  (B.restrict Z₁).quotientObj surjective_componentAt
    (componentAt_empty_rep (B := B) (L := L) hB hS)
    (componentAt_empty_sign (B := B) (L := L) hB hS)
    fun T z => componentAt_empty_diff (B := B) (L := L) hB hS hX hrowB hZ₁ T z.2

theorem bottomObj_rep (h : EquivGroup G N ℓ') (w : B.carrier) :
    (bottomObj hB hS hX hrowB hZ₁).rep h (componentAt (carriedSplit L e P) ∅ w) =
      componentAt (carriedSplit L e P) ∅ (B.rep h w) :=
  (B.restrict Z₁).quotientObj_rep surjective_componentAt
    (componentAt_empty_rep (B := B) (L := L) hB hS)
    (componentAt_empty_sign (B := B) (L := L) hB hS)
    (fun T z => componentAt_empty_diff (B := B) (L := L) hB hS hX hrowB hZ₁ T z.2) h w

theorem bottomObj_sign (w : B.carrier) :
    (bottomObj hB hS hX hrowB hZ₁).sign (componentAt (carriedSplit L e P) ∅ w) =
      componentAt (carriedSplit L e P) ∅ (B.sign w) :=
  (B.restrict Z₁).quotientObj_sign surjective_componentAt
    (componentAt_empty_rep (B := B) (L := L) hB hS)
    (componentAt_empty_sign (B := B) (L := L) hB hS)
    (fun T z => componentAt_empty_diff (B := B) (L := L) hB hS hX hrowB hZ₁ T z.2) w

theorem bottomObj_diff (T : Finset (Root N ℓ')) (z : Z₁) (w : B.carrier) :
    (bottomObj hB hS hX hrowB hZ₁).diff T z (componentAt (carriedSplit L e P) ∅ w) =
      componentAt (carriedSplit L e P) ∅ (B.diff T z.1 w) :=
  (B.restrict Z₁).quotientObj_diff surjective_componentAt
    (componentAt_empty_rep (B := B) (L := L) hB hS)
    (componentAt_empty_sign (B := B) (L := L) hB hS)
    (fun T z => componentAt_empty_diff (B := B) (L := L) hB hS hX hrowB hZ₁ T z.2) T z w

/-- **First stage.** -/
theorem isKoszulQuotient_bottomObj :
    IsKoszulQuotient (Q := bottomObj hB hS hX hrowB hZ₁) (fun z : Z₁ => z.1)
      (carriedSplit L e P) rowB (componentAt (carriedSplit L e P) ∅) 1 0 where
  equivariant _ _ := rfl
  regular a ha := ⟨a, ha, rfl⟩
  lift := fun a ⟨b, hb, hba⟩ => ⟨b, hb, fun z => congrFun hba z⟩
  graded h B₀ B₁ hne := componentAt_rep_eq_zero hB hS h hne
  graded_sign B₀ B₁ hne := componentAt_sign_eq_zero hB hS fun h => hne (congrArg Finset.card h)
  low T z B₀ B₁ h hor := componentAt_diff_eq_zero hB hS T z h hor
  lead z B₀ B₁ h := componentAt_diff_empty hB hS hX hrowB z h
  surjective := surjective_componentAt
  ker _ := Iff.rfl
  left _ := rfl
  rep h w := (bottomObj_rep hB hS hX hrowB hZ₁ h w).trans (one_smul ℂ _).symm
  sign w := (bottomObj_sign hB hS hX hrowB hZ₁ w).trans (by rw [pow_zero]; exact (one_smul ℂ _).symm)
  diff T z w := (bottomObj_diff hB hS hX hrowB hZ₁ T z w).symm

/-- The complementary monomials of the bottom. -/
def bottomBasis : Module.Basis (Finset {a // a ∈ P}) ℂ (bottomObj hB hS hX hrowB hZ₁).carrier :=
  Module.Basis.ofEquivFun (complementEquiv {a // a ∈ P})

theorem bottomBasis_apply (C : Finset {a // a ∈ P}) :
    bottomBasis hB hS hX hrowB hZ₁ C =
      componentAt (carriedSplit L e P) ∅ (L.symm (complementSign Cᶜ • e (widen Cᶜ))) := by
  rw [componentAt_carriedSplit, LinearEquiv.apply_symm_apply, ← monomialAt_splitEquiv_empty,
    componentAt_monomialAt_self]
  refine ((congrFun (Module.Basis.coe_ofEquivFun (complementEquiv {a // a ∈ P})) C).trans ?_)
  refine (monomialAt_complementEquiv C (1 : ℂ)).trans ?_
  rw [mul_one]

theorem bottomBasis_repr (w : B.carrier) (C' : Finset {a // a ∈ P}) :
    (bottomBasis hB hS hX hrowB hZ₁).repr (componentAt (carriedSplit L e P) ∅ w) C' =
      complementSign C'ᶜ * e.repr (L w) (widen C'ᶜ) :=
  (show _ = complementSign C'ᶜ * componentAt (carriedSplit L e P) ∅ w C'ᶜ from rfl).trans
    (by rw [componentAt_carriedSplit_empty_apply])

theorem bottomBasis_repr_rep (h : EquivGroup G N ℓ') (C C' : Finset {a // a ∈ P}) :
    (bottomBasis hB hS hX hrowB hZ₁).repr ((bottomObj hB hS hX hrowB hZ₁).rep h
        (bottomBasis hB hS hX hrowB hZ₁ C)) C' =
      complementSign C'ᶜ * complementSign Cᶜ *
        e.repr (X.rep (θ h) (e (widen Cᶜ))) (widen C'ᶜ) := by
  rw [bottomBasis_apply, bottomObj_rep, bottomBasis_repr, hB.rep, LinearEquiv.apply_symm_apply,
    map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_assoc]

theorem bottomBasis_repr_diff_eq_zero (T : Finset (Root N ℓ')) (z : Z₁)
    (C C' : Finset {a // a ∈ P}) (h : ∀ T', T'.card = T.card →
      e.repr (X.diff T' (ψ z.1) (e (widen Cᶜ))) (widen C'ᶜ) = 0) :
    (bottomBasis hB hS hX hrowB hZ₁).repr ((bottomObj hB hS hX hrowB hZ₁).diff T z
      (bottomBasis hB hS hX hrowB hZ₁ C)) C' = 0 := by
  rw [bottomBasis_apply, bottomObj_diff, bottomBasis_repr]
  refine mul_eq_zero_of_right _ (hB.diff_card T z.1 (e.coord (widen C'ᶜ)) _ fun T' hT' => ?_)
  rw [LinearEquiv.apply_symm_apply, map_smul, map_smul, smul_eq_mul]
  exact mul_eq_zero_of_right _ (h T' hT')

omit hB hS [Fintype ι] in
theorem card_widen_compl (C : Finset {a // a ∈ P}) : (widen Cᶜ).card = Cᶜ.card ∧
    (widen Cᶜ ∩ P).card = Cᶜ.card ∧ (widen Cᶜ \ P).card = 0 :=
  ⟨Finset.card_map _, by rw [widen_inter, Finset.card_map],
    by rw [widen_sdiff, Finset.card_empty]⟩

/-- The group preserves the degree in `P`. -/
theorem bottomBasis_graded (h : EquivGroup G N ℓ') (C C' : Finset {a // a ∈ P})
    (hC : C.card ≠ C'.card) :
    (bottomBasis hB hS hX hrowB hZ₁).repr ((bottomObj hB hS hX hrowB hZ₁).rep h
      (bottomBasis hB hS hX hrowB hZ₁ C)) C' = 0 := by
  rw [bottomBasis_repr_rep, show e.repr (X.rep (θ h) (e (widen Cᶜ))) (widen C'ᶜ) = 0 from
    hS.coord_rep_eq_zero (θ h) (by
      rw [(card_widen_compl C).1, (card_widen_compl C').1]
      have := Finset.card_compl_add_card C
      have := Finset.card_compl_add_card C'
      omega), mul_zero]

theorem bottomBasis_left (g : G) :
    (bottomObj hB hS hX hrowB hZ₁).rep ((g, 1, 1) : EquivGroup G N ℓ')
      (bottomBasis hB hS hX hrowB hZ₁ ∅) = bottomBasis hB hS hX hrowB hZ₁ ∅ := by
  rw [bottomBasis_apply, bottomObj_rep]
  congr 1
  refine L.injective ?_
  rw [hB.rep, show θ ((g, 1, 1) : EquivGroup G N ℓ') =
    (((θ ((g, 1, 1) : EquivGroup G N ℓ')).1, 1, 1) : EquivGroup (GL (Fin n) ℂ) n ℓ) from
      Prod.ext rfl (hB.left g), hX]

theorem bottomBasis_sign (hp : Even (p₀ + P.card)) (C : Finset {a // a ∈ P}) :
    (bottomObj hB hS hX hrowB hZ₁).sign (bottomBasis hB hS hX hrowB hZ₁ C) =
      (-1 : ℂ) ^ (0 + C.card) • bottomBasis hB hS hX hrowB hZ₁ C := by
  rw [bottomBasis_apply, bottomObj_sign]
  refine (congrArg (componentAt (carriedSplit L e P) ∅) ?_).trans
    ((componentAt (carriedSplit L e P) ∅).map_smul _ _)
  refine L.injective ?_
  rw [hB.sign, LinearEquiv.apply_symm_apply, map_smul, hS.sign, map_smul,
    LinearEquiv.apply_symm_apply, smul_comm]
  congr 1
  rw [(card_widen_compl C).1, zero_add, neg_one_pow_eq_pow_mod_two,
    neg_one_pow_eq_pow_mod_two (n := C.card)]
  have := Finset.card_compl_add_card C
  rw [Fintype.card_coe] at this
  obtain ⟨k, hk⟩ := hp
  congr 1
  omega

/-- The leading part of the bottom is the contraction with the paired functions. -/
theorem bottomBasis_low {q : {a // a ∈ P} → (configurationSpace n ℓ).Point → ℂ}
    {qB : {a // a ∈ P} → S.leftInvariants} (hqB : ∀ a z, (qB a : S.Point → ℂ) z = q a (ψ z))
    (hq : ∀ z ∈ Z₁, HasDualAt F row P q (ψ z)) (z : Z₁) (C C' : Finset {a // a ∈ P})
    (hlt : C'.card < C.card) :
    (bottomBasis hB hS hX hrowB hZ₁).repr ((bottomObj hB hS hX hrowB hZ₁).diff ∅ z
        (bottomBasis hB hS hX hrowB hZ₁ C)) C' =
      koszulCoeff (fun a => (BorelSpace.restrictInvariant Z₁ (qB a) :
        (S.restrictSpace Z₁).Point → ℂ)) z C C' := by
  have h₁ := Finset.card_compl_add_card C
  have h₂ := Finset.card_compl_add_card C'
  rw [koszulCoeff]
  by_cases h : C'.card + 1 = C.card
  · obtain ⟨a₀, ha₀, ha₀'⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show Cᶜ.card < C'ᶜ.card by omega)
    rw [bottomBasis_apply, bottomObj_diff, bottomBasis_repr, hB.diff_empty,
      LinearEquiv.apply_symm_apply, map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul,
      ← entry_empty hX, hS.entry_raising hX (hq z.1 z.2) (by omega) ha₀ ha₀']
    simp only [BorelSpace.restrictInvariant, hqB]
    rw [sum_erase_eq_complement h (fun a => q a (ψ z.1)) ha₀ ha₀']
    ring
  · rw [Finset.sum_eq_zero fun a ha => if_neg fun h' => h ?_]
    · refine bottomBasis_repr_diff_eq_zero hB hS hX hrowB hZ₁ ∅ z C C' fun T' hT' => ?_
      refine hS.diff_eq_zero T' (ψ z.1) ?_
      rw [(card_widen_compl C).1, (card_widen_compl C').1, (card_widen_compl C).2.1,
        (card_widen_compl C).2.2, (card_widen_compl C').2.1, (card_widen_compl C').2.2, hT',
        Finset.card_empty]
      omega
    · rw [h', Finset.card_erase_of_mem ha]
      have := Finset.card_pos.2 ⟨a, ha⟩
      omega

/-- The corrections on the bottom neither lower the degree nor reach the degree `0`. -/
theorem bottomBasis_zero
    (hlie : ∀ r a, a ∈ P → ∃ c : ι → (configurationSpace n ℓ).Point → ℂ,
      c a = 0 ∧ (configurationSpace n ℓ).lie
        (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n ℓ) ℂ) r (row a) = ∑ b, c b * row b)
    (hrow : ∀ a, row a ∈ (configurationSpace n ℓ).ring)
    {q : {a // a ∈ P} → (configurationSpace n ℓ).Point → ℂ}
    (hq : ∀ z ∈ Z₁, HasDualAt F row P q (ψ z)) (T : Finset (Root N ℓ')) (hT : T ≠ ∅) (z : Z₁)
    (C C' : Finset {a // a ∈ P}) (hor : C'.card < C.card ∨ C' = ∅) :
    (bottomBasis hB hS hX hrowB hZ₁).repr ((bottomObj hB hS hX hrowB hZ₁).diff T z
      (bottomBasis hB hS hX hrowB hZ₁ C)) C' = 0 := by
  refine bottomBasis_repr_diff_eq_zero hB hS hX hrowB hZ₁ T z C C' fun T' hT' => ?_
  have hTpos := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hT)
  have h₁ := Finset.card_compl_add_card C
  have h₂ := Finset.card_compl_add_card C'
  by_cases hlt : Cᶜ.card < C'ᶜ.card ∨ 1 < T'.card ∧ Cᶜ.card = C'ᶜ.card
  · refine hS.diff_eq_zero T' (ψ z.1) ?_
    rw [(card_widen_compl C).1, (card_widen_compl C').1, (card_widen_compl C).2.1,
      (card_widen_compl C).2.2, (card_widen_compl C').2.1, (card_widen_compl C').2.2]
    omega
  · rw [not_or] at hlt
    obtain rfl : C' = ∅ := hor.resolve_left fun h => hlt.1 (by omega)
    obtain rfl : C = ∅ := Finset.card_eq_zero.1 (by rw [Finset.card_empty] at h₂; omega)
    obtain ⟨r, rfl⟩ := Finset.card_eq_one.1 (show T'.card = 1 by omega)
    rw [Finset.compl_empty]
    have h := hS.entry_diagonal hX hlie hrow (hq z.1 z.2) Finset.univ r
    rw [entry_eq, Finset.sum_eq_single r (fun b _ hb => if_neg fun h =>
      hb (Finset.singleton_injective h).symm) fun h => absurd (Finset.mem_univ r) h, if_pos rfl,
      widen_univ, hS.rootPart_self, add_zero] at h
    rwa [widen_univ]

variable {Z₂ : SubMulAction (EquivGroup G N ℓ') S.Point} [Fact (S.IsClosedLocus Z₂)]
  {FA : S.Point → ℂ}
  {A : MixedFactorization S FA}
  (hF₁ : ∀ z : Z₁, ((fun z : Z₁ => FB z.1) + fun z : Z₁ => FA z.1) z =
    (0 : (S.restrictSpace Z₁).Point → ℂ) z)

/-- The homology after the first stage. -/
theorem nonempty_homology_bottomObj (γ : StrongSection S)
    (hP₁ : IsRelativePresentation S ⊤ Z₁ rowB)
    (hF : ∀ z, (FB + FA) z = (0 : S.Point → ℂ) z) {κ : Type} [Fintype κ] [LinearOrder κ]
    (φ : S.CoverFamily κ) (d : ScaledTorus N ℓ' × ℤˣ →* ℂˣ) :
    Nonempty ((((EquivariantFactorization.ofPotentialEqObj hF
        (EquivariantFactorization.tensorObj B A)).cechModule φ).Homology Finset.univ d) ≃ₗ[ℂ]
      ((EquivariantFactorization.ofPotentialEqObj hF₁ (EquivariantFactorization.tensorObj
          (bottomObj hB hS hX hrowB hZ₁) (A.restrict Z₁))).cechModule
        (φ.along (fun z : Z₁ => z.1) (fun _ _ => rfl) fun a ha => ⟨a, ha, rfl⟩)).Homology
          Finset.univ d) := by
  exact (isKoszulQuotient_bottomObj hB hS hX hrowB hZ₁).nonempty_homology_tensorLeft hF hF₁ γ hP₁
    φ d

/-- **Second stage.** -/
theorem exists_isKoszulQuotient_bottomObj
    (hlie : ∀ r a, a ∈ P → ∃ c : ι → (configurationSpace n ℓ).Point → ℂ,
      c a = 0 ∧ (configurationSpace n ℓ).lie
        (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n ℓ) ℂ) r (row a) = ∑ b, c b * row b)
    (hrow : ∀ a, row a ∈ (configurationSpace n ℓ).ring) (hp : Even (p₀ + P.card))
    {q : {a // a ∈ P} → (configurationSpace n ℓ).Point → ℂ} {qB : {a // a ∈ P} → S.leftInvariants}
    (hqB : ∀ a z, (qB a : S.Point → ℂ) z = q a (ψ z))
    (hq : ∀ z ∈ Z₁, HasDualAt F row P q (ψ z)) (hle : Z₂ ≤ Z₁)
    (hvan : ∀ a, ∀ z ∈ Z₂, (qB a : S.Point → ℂ) z = 0)
    (hA : ∀ z : Z₂, FA z.1 = (0 : (S.restrictSpace Z₂).Point → ℂ) z) :
    ∃ π₂ : (bottomObj hB hS hX hrowB hZ₁).carrier ⊗[ℂ] A.carrier →ₗ[ℂ] A.carrier,
      ∃ c : EquivGroup G N ℓ' →* ℂˣ,
      (∀ h, X.rep (θ h) (e P) = (((c h)⁻¹ : ℂˣ) : ℂ) • e P) ∧
      IsKoszulQuotient
        (P := EquivariantFactorization.ofPotentialEqObj hF₁ (EquivariantFactorization.tensorObj
          (bottomObj hB hS hX hrowB hZ₁) (A.restrict Z₁)))
        (Q := EquivariantFactorization.ofPotentialEqObj hA (A.restrict Z₂))
        (fun z : Z₂ => (⟨z.1, hle z.2⟩ : Z₁))
        (basisSplit (bottomBasis hB hS hX hrowB hZ₁) A.carrier)
        (fun a => BorelSpace.restrictInvariant Z₁ (qB a)) π₂ c 0 := by
  have h₃ := exists_isKoszulQuotient_tensor
    (A := bottomObj hB hS hX hrowB hZ₁) (B := A.restrict Z₁) hF₁
    (Q := EquivariantFactorization.ofPotentialEqObj hA (A.restrict Z₂))
    (j := fun z : Z₂ => (⟨z.1, hle z.2⟩ : Z₁)) (fun _ _ => rfl)
    (fun a ⟨b, hb, hba⟩ => ⟨b, hb, funext fun z => congrFun hba ⟨z.1, hle z.2⟩⟩)
    (fun a ⟨b, hb, hba⟩ => ⟨_, ⟨b, hb, rfl⟩, fun z => congrFun hba z⟩)
    (row := fun a => BorelSpace.restrictInvariant Z₁ (qB a)) (bottomBasis hB hS hX hrowB hZ₁)
    (fun a z => hvan a z.1 z.2) (bottomBasis_graded hB hS hX hrowB hZ₁)
    (bottomBasis_left hB hS hX hrowB hZ₁) (bottomBasis_sign hB hS hX hrowB hZ₁ hp)
    (bottomBasis_low hB hS hX hrowB hZ₁ hqB hq) (bottomBasis_zero hB hS hX hrowB hZ₁ hlie hrow hq)
    (LinearEquiv.refl ℂ A.carrier)
  have h₄ := h₃ fun _ _ => rfl
  have h₅ := h₄ fun _ => rfl
  have h₆ := h₅ fun T z v => show A.diff T z.1 v = A.diff T z.1 v from rfl
  obtain ⟨π₂, c, hc, hQ₂⟩ := h₆
  refine ⟨π₂, c, fun h => ?_, hQ₂⟩
  have h' := congrArg (fun v => (bottomBasis hB hS hX hrowB hZ₁).repr v ∅) (hc h)
  rw [bottomBasis_repr_rep, map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same, Finset.compl_empty, complementSign_mul_self, widen_univ, one_mul,
    smul_eq_mul, mul_one] at h'
  rw [hS.rep_apply_self]
  exact congrArg (· • e P) h'

end IsCarriedAlong

open IsCarriedAlong in
/-- **The stages beside a further factor.** -/
theorem IsSplitBasis.exists_nonempty_homology_carried (hS : IsSplitBasis row χ χ₀ p₀ P e)
    (hB : IsCarriedAlong B X L ψ θ) (hχ : ∀ a g, χ a (g, 1, 1) = 1) (hχ₀ : ∀ g, χ₀ (g, 1, 1) = 1)
    (hlie : ∀ r a, a ∈ P → ∃ c : ι → (configurationSpace n ℓ).Point → ℂ,
      c a = 0 ∧ (configurationSpace n ℓ).lie
        (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n ℓ) ℂ) r (row a) = ∑ b, c b * row b)
    (hrow : ∀ a, row a ∈ (configurationSpace n ℓ).ring) (hp : Even (p₀ + P.card))
    {Z₁ Z₂ : SubMulAction (EquivGroup G N ℓ') S.Point} [Fact (S.IsClosedLocus Z₁)]
    [Fact (S.IsClosedLocus Z₂)] {rowB : {a // a ∉ P} → S.leftInvariants}
    (hrowB : ∀ a z, (rowB a : S.Point → ℂ) z = row a.1 (ψ z))
    {q : {a // a ∈ P} → (configurationSpace n ℓ).Point → ℂ} {qB : {a // a ∈ P} → S.leftInvariants}
    (hqB : ∀ a z, (qB a : S.Point → ℂ) z = q a (ψ z))
    (hq : ∀ z ∈ Z₁, HasDualAt F row P q (ψ z))
    (γ : StrongSection S) (hP₁ : IsRelativePresentation S ⊤ Z₁ rowB)
    (hP₂ : IsRelativePresentation S Z₁ Z₂ qB)
    {FA : S.Point → ℂ} {A : MixedFactorization S FA}
    (hF : ∀ z, (FB + FA) z = (0 : S.Point → ℂ) z)
    (hA : ∀ z : Z₂, FA z.1 = (0 : (S.restrictSpace Z₂).Point → ℂ) z)
    {κ : Type} [Fintype κ] [LinearOrder κ] (φ : S.CoverFamily κ)
    (d : ScaledTorus N ℓ' × ℤˣ →* ℂˣ) :
    ∃ c : EquivGroup G N ℓ' →* ℂˣ,
      (∀ h, X.rep (θ h) (e P) = (((c h)⁻¹ : ℂˣ) : ℂ) • e P) ∧
      Nonempty ((((EquivariantFactorization.ofPotentialEqObj hF
          (EquivariantFactorization.tensorObj B A)).cechModule φ).Homology Finset.univ d) ≃ₗ[ℂ]
        ((EquivariantFactorization.ofPotentialEqObj hA (A.restrict Z₂)).cechModule
          (φ.along (fun z : Z₂ => z.1) (fun _ _ => rfl) fun a ha => ⟨a, ha, rfl⟩)).Homology
            Finset.univ (d * twistCharacter (c.comp (torusIncl G N ℓ')) 0)) := by
  have hX := hS.leftTrivial hχ hχ₀
  have hZ₁ : ∀ z ∈ Z₁, ∀ a, (rowB a : S.Point → ℂ) z = 0 := fun z hz a => hP₁.vanishes a z hz
  have hF₁ : ∀ z : Z₁, ((fun z : Z₁ => FB z.1) + fun z : Z₁ => FA z.1) z =
      (0 : (S.restrictSpace Z₁).Point → ℂ) z := fun z => hF z.1
  have h₁ := nonempty_homology_bottomObj hB hS hX hrowB hZ₁ (A := A) hF₁ γ hP₁ hF φ d
  have h₂ := exists_isKoszulQuotient_bottomObj hB hS hX hrowB hZ₁ (A := A) hF₁ hlie hrow hp hqB hq
    hP₂.le hP₂.vanishes hA
  obtain ⟨e₁⟩ := h₁
  obtain ⟨π₂, c, hc, hQ₂⟩ := h₂
  have g₀ : ∀ z ∈ (S.inclusion Z₁).preimageLocus Z₂,
      ∃ z' : Z₂, (fun z : Z₂ => (⟨z.1, hP₂.le z.2⟩ : Z₁)) z' = z :=
    fun z hz => ⟨⟨z.1, hz⟩, rfl⟩
  have g₁ := IsKoszulQuotient.nonempty_homology (S' := S.restrictSpace Z₂)
    (j := fun z : Z₂ => (⟨z.1, hP₂.le z.2⟩ : Z₁)) (c := c) (p := 0) (γ.restrict Z₁)
    (hP₂.restrict γ) g₀
    (P := EquivariantFactorization.ofPotentialEqObj hF₁
      (EquivariantFactorization.tensorObj (bottomObj hB hS hX hrowB hZ₁) (A.restrict Z₁)))
    (Q := EquivariantFactorization.ofPotentialEqObj hA (A.restrict Z₂))
    (Φ := basisSplit (bottomBasis hB hS hX hrowB hZ₁) A.carrier) (π := π₂) hQ₂
    (φ.along (fun z : Z₁ => z.1) (fun _ _ => rfl) fun a ha => ⟨a, ha, rfl⟩) d
  obtain ⟨e₂⟩ := g₁
  exact ⟨c, hc, ⟨e₁.trans e₂⟩⟩

end OblomkovRozansky
