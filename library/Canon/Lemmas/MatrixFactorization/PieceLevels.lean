/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.StrictMap
import Canon.Lemmas.MatrixFactorization.TriangularLevels

/-!
# The levels of a factorisation given by numbered pieces

Let the space of a factorisation of zero be the sum of numbered pieces which the strong group and
the parity preserve and such that neither the group nor the operators have components to pieces
with smaller numbers.  The numbers give triangular levels, each level being one piece.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `MatrixFactorization.IsPieceFamily`: the hypotheses.

## Main results

* `MatrixFactorization.IsPieceFamily.isTriangularLevels`: the levels.
* `MatrixFactorization.IsPieceFamily.exists_levelEquiv`: a piece identified with a factorisation
  identifies the level.
* `MatrixFactorization.EquivariantFactorization.subsingleton_cechHomology`: the space zero has no
  homology.
-/

noncomputable section

open MatrixFactorization.BorelSpace

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}

namespace EquivariantFactorization

/-- A linear map commuting with the root subgroups and the operators, and with the parities up to
one sign, commutes with the total operators. -/
theorem map_total_of_parity {F F' : S.Point → ℂ} {X : MixedFactorization S F}
    {Y : MixedFactorization S F'} (L : X.carrier →ₗ[ℂ] Y.carrier) (a : ℕ)
    (hroot : ∀ (r : Root n ℓ) (t : ℂ) w,
      L (X.rep (rootSubgroup r t) w) = Y.rep (rootSubgroup r t) (L w))
    (hsign : ∀ w, L (X.sign w) = (-1 : ℂ) ^ a • Y.sign (L w))
    (hdiff : ∀ T z w, L (X.diff T z w) = Y.diff T z (L w))
    {x : Finset (Root n ℓ) → S.Point → X.carrier} (hx : x ∈ S.cochains X.carrier)
    (T : Finset (Root n ℓ)) (z : S.Point) :
    L (X.total x T z) = Y.total (Forms.mapValues L x) T z := by
  have hlie : ∀ (r : Root n ℓ) U y, S.lie Y.rep r (Forms.mapValues L x U) y =
      L (S.lie X.rep r (x U) y) := fun r U y =>
    congrFun (lie_pointwise X.rational (ρ' := Y.rep) (L := fun _ : S.Point => L) r
      (fun t _ w => hroot r t w) (hx U)) y
  have hcp : ∀ (k : ℕ) U y w, L ((conjParity X.sign X.sign ^ k) (X.diff U y) w) =
      (conjParity Y.sign Y.sign ^ k) (Y.diff U y) (L w) := by
    intro k U y
    induction k with
    | zero => intro w; simp [hdiff]
    | succ k ih =>
      intro w
      simp only [pow_succ', Module.End.mul_apply]
      show L (X.sign _) = Y.sign _
      rw [hsign, LinearMap.comp_apply, ih, hsign, map_smul, map_smul, smul_smul,
        ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]
      rfl
  show L (S.ceOn X.rep Finset.univ x T z + S.act X.sign X.sign X.diff x T z) =
    S.ceOn Y.rep Finset.univ (Forms.mapValues L x) T z +
      S.act Y.sign Y.sign Y.diff (Forms.mapValues L x) T z
  rw [map_add]
  congr 1
  · simp only [ceOn, Finset.sum_apply, Pi.sub_apply, map_sum, map_sub, Forms.ext_apply,
      bracketForm, Forms.int, lieForm, hlie, apply_ite (DFunLike.coe L), map_zero, map_smul,
      Forms.mapValues_apply]
  · simp only [act, Forms.mul, map_sum, map_smul, LinearMap.id_apply, hcp, Forms.mapValues_apply]

/-- A factorisation on the space zero has no homology. -/
theorem subsingleton_cechHomology {κ : Type} [Fintype κ] [LinearOrder κ]
    (P : MixedFactorization S (0 : S.Point → ℂ)) [Subsingleton P.carrier]
    (φ : S.CoverFamily κ) (c : ScaledTorus n ℓ × ℤˣ →* ℂˣ) :
    Subsingleton ((P.cechModule φ).Homology Finset.univ c) := by
  have h : Subsingleton (P.cechModule φ).carrier := ⟨fun x y =>
    Subtype.ext (funext fun T => funext fun z => Subsingleton.elim _ _)⟩
  have : ∀ J, Subsingleton ((P.cechModule φ).Local J) := fun J => ⟨fun x y => by
    induction x using LocalizedModule.induction_on with
    | h a s =>
      induction y using LocalizedModule.induction_on with
      | h b t => exact LocalizedModule.mk_eq.2 ⟨1, Subsingleton.elim _ _⟩⟩
  exact Quotient.mk''_surjective.subsingleton

end EquivariantFactorization

variable {ι : Type} [Fintype ι] {W : ι → Type} [∀ p, AddCommGroup (W p)] [∀ p, Module ℂ (W p)]

/-- The pieces `W p` of a factorisation, numbered by `lev`. -/
structure IsPieceFamily (P : MixedFactorization S (0 : S.Point → ℂ))
    (inc : ∀ p, W p →ₗ[ℂ] P.carrier) (part : ∀ p, P.carrier →ₗ[ℂ] W p) (lev : ι → ℕ) : Prop where
  part_inc : ∀ p x, part p (inc p x) = x
  part_inc_ne : ∀ p p' x, p' ≠ p → part p' (inc p x) = 0
  sum_inc_part : ∀ w, ∑ p, inc p (part p w) = w
  lev_injective : Function.Injective lev
  part_strong : ∀ s p p' x, p' ≠ p → part p' (P.rep (strongIncl G n ℓ s) (inc p x)) = 0
  part_sign : ∀ p p' x, p' ≠ p → part p' (P.sign (inc p x)) = 0
  part_rep : ∀ h p p' x, lev p' < lev p → part p' (P.rep h (inc p x)) = 0
  part_diff : ∀ T z p p' x, lev p' < lev p → part p' (P.diff T z (inc p x)) = 0

namespace IsPieceFamily

variable {P : MixedFactorization S (0 : S.Point → ℂ)} {inc : ∀ p, W p →ₗ[ℂ] P.carrier}
  {part : ∀ p, P.carrier →ₗ[ℂ] W p} {lev : ι → ℕ} (hP : IsPieceFamily P inc part lev)

/-- The projection to a number. -/
def proj (inc : ∀ p, W p →ₗ[ℂ] P.carrier) (part : ∀ p, P.carrier →ₗ[ℂ] W p) (lev : ι → ℕ)
    (k : ℕ) : P.carrier →ₗ[ℂ] P.carrier :=
  ∑ p with lev p = k, inc p ∘ₗ part p

theorem proj_apply (k : ℕ) (w : P.carrier) :
    proj inc part lev k w = ∑ p with lev p = k, inc p (part p w) := by
  simp [proj]

include hP

theorem proj_lev (p : ι) (w : P.carrier) : proj inc part lev (lev p) w = inc p (part p w) := by
  rw [proj_apply, Finset.sum_eq_single p
    (fun q hq hne => absurd (hP.lev_injective (Finset.mem_filter.1 hq).2) hne)
    fun h => (h (Finset.mem_filter.2 ⟨Finset.mem_univ p, rfl⟩)).elim]

theorem proj_inc (k : ℕ) (p : ι) (x : W p) :
    proj inc part lev k (inc p x) = if lev p = k then inc p x else 0 := by
  split_ifs with h
  · rw [← h, hP.proj_lev, hP.part_inc]
  · rw [proj_apply]
    refine Finset.sum_eq_zero fun q hq => ?_
    rw [hP.part_inc_ne p q x fun e => h (by rw [← e]; exact (Finset.mem_filter.1 hq).2), map_zero]

omit hP in
theorem proj_lower (L : P.carrier →ₗ[ℂ] P.carrier)
    (hL : ∀ p p' x, lev p' < lev p → part p' (L (inc p x)) = 0) (l k : ℕ) (hkl : k < l)
    (w : P.carrier) : proj inc part lev k (L (proj inc part lev l w)) = 0 := by
  rw [proj_apply k, proj_apply l, map_sum]
  refine Finset.sum_eq_zero fun p' hp' => ?_
  rw [map_sum, Finset.sum_eq_zero, map_zero]
  intro p hp
  refine hL p p' _ ?_
  rw [(Finset.mem_filter.1 hp).2, (Finset.mem_filter.1 hp').2]
  exact hkl

theorem proj_comm (L : P.carrier →ₗ[ℂ] P.carrier)
    (hL : ∀ p p' x, p' ≠ p → part p' (L (inc p x)) = 0) (k : ℕ) (w : P.carrier) :
    proj inc part lev k (L w) = L (proj inc part lev k w) := by
  have hd : ∀ p x, L (inc p x) = inc p (part p (L (inc p x))) := fun p x => by
    conv_lhs => rw [← hP.sum_inc_part (L (inc p x))]
    exact Finset.sum_eq_single p (fun p' _ h => by rw [hL p p' x h, map_zero])
      fun h => absurd (Finset.mem_univ _) h
  conv => enter [1, 2, 2]; rw [← hP.sum_inc_part w]
  conv => enter [2, 2, 2]; rw [← hP.sum_inc_part w]
  simp only [map_sum, hP.proj_inc]
  refine Finset.sum_congr rfl fun p _ => ?_
  conv_lhs => rw [hd p, hP.proj_inc]
  split_ifs
  · exact (hd p _).symm
  · rw [map_zero]

/-- **The numbers are levels.** -/
theorem isTriangularLevels :
    IsTriangularLevels P (proj inc part lev) (Finset.univ.sup lev + 1) where
  sum_eq w := by
    simp only [proj_apply]
    exact (Finset.sum_fiberwise_of_maps_to
      (fun p _ => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ p))))
      fun p => inc p (part p w)).trans (hP.sum_inc_part w)
  orthogonal l k w := by
    rw [proj_apply k, map_sum]
    simp only [hP.proj_inc]
    rw [proj_apply l]
    split_ifs with h
    · subst h
      exact Finset.sum_congr rfl fun p hp => if_pos (Finset.mem_filter.1 hp).2
    · exact Finset.sum_eq_zero fun p hp => if_neg fun e => h
        (e.symm.trans (Finset.mem_filter.1 hp).2)
  eq_zero k hk := LinearMap.ext fun w => by
    rw [proj_apply, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun p hp => absurd (Finset.mem_filter.1 hp).2 fun e => ?_
    have := Finset.le_sup (f := lev) (Finset.mem_univ p)
    omega
  proj_strong s := hP.proj_comm _ (hP.part_strong s)
  proj_sign := hP.proj_comm _ hP.part_sign
  rep_lower h := proj_lower _ (hP.part_rep h)
  diff_lower T z := proj_lower _ (hP.part_diff T z)

/-- A level without pieces is zero. -/
theorem subsingleton_levelObj {k : ℕ} (hk : ∀ p, lev p ≠ k) :
    Subsingleton (hP.isTriangularLevels.levelObj k).carrier := by
  refine ⟨fun u u' => ?_⟩
  have h0 : ∀ u : LinearMap.range (proj inc part lev k), u = 0 := by
    rintro ⟨_, w, rfl⟩
    refine Subtype.ext ?_
    show proj inc part lev k w = 0
    rw [proj_apply, Finset.sum_eq_zero]
    exact fun p hp => absurd (Finset.mem_filter.1 hp).2 (hk p)
  exact (h0 u).trans (h0 u').symm

/-- **A piece identified with a factorisation identifies its level**, up to a character of the
torus and a sign of the parity. -/
theorem exists_levelEquiv (p : ι) {Y : MixedFactorization S (0 : S.Point → ℂ)}
    (f : W p ≃ₗ[ℂ] Y.carrier) (c : ScaledTorus n ℓ → ℂˣ) (a : ℕ)
    (hrep : ∀ s x, f (part p (P.rep (torusIncl G n ℓ s) (inc p x))) =
      (c s : ℂ) • Y.rep (torusIncl G n ℓ s) (f x))
    (hroot : ∀ r t x, f (part p (P.rep (rootSubgroup r t) (inc p x))) =
      Y.rep (rootSubgroup r t) (f x))
    (hsign : ∀ x, f (part p (P.sign (inc p x))) = (-1 : ℂ) ^ a • Y.sign (f x))
    (hdiff : ∀ T z x, f (part p (P.diff T z (inc p x))) = Y.diff T z (f x)) :
    ∃ ν : (hP.isTriangularLevels.levelObj (lev p)).carrier ≃ₗ[ℂ] Y.carrier,
      (∀ s u, ν ((hP.isTriangularLevels.levelObj (lev p)).rep (torusIncl G n ℓ s) u) =
        (c s : ℂ) • Y.rep (torusIncl G n ℓ s) (ν u)) ∧
      (∀ u, ν ((hP.isTriangularLevels.levelObj (lev p)).sign u) =
        (-1 : ℂ) ^ a • Y.sign (ν u)) ∧
      ∀ x ∈ S.cochains (hP.isTriangularLevels.levelObj (lev p)).carrier,
        (fun T z => ν ((hP.isTriangularLevels.levelObj (lev p)).total x T z)) =
          Y.total fun T z => ν (x T z) := by
  have hL := hP.isTriangularLevels
  let ν₀ : LinearMap.range (proj inc part lev (lev p)) ≃ₗ[ℂ] W p :=
    { toFun := fun u => part p u.1
      map_add' := fun u v => map_add (part p) u.1 v.1
      map_smul' := fun r u => map_smul (part p) r u.1
      invFun := fun x => ⟨inc p x, inc p x, by rw [hP.proj_lev, hP.part_inc]⟩
      left_inv := by
        rintro ⟨_, w, rfl⟩
        refine Subtype.ext ?_
        show inc p (part p (proj inc part lev (lev p) w)) = proj inc part lev (lev p) w
        rw [hP.proj_lev, hP.part_inc]
      right_inv := hP.part_inc p }
  let ν : (hP.isTriangularLevels.levelObj (lev p)).carrier ≃ₗ[ℂ] Y.carrier := ν₀ ≪≫ₗ f
  have hv : ∀ u : LinearMap.range (proj inc part lev (lev p)), u.1 = inc p (ν₀ u) := fun u =>
    (congrArg Subtype.val (ν₀.symm_apply_apply u)).symm
  have key : ∀ (L : P.carrier →ₗ[ℂ] P.carrier) (u : LinearMap.range (proj inc part lev (lev p))),
      f (ν₀ ((proj inc part lev (lev p)).rangeRestrict (L u.1))) =
        f (part p (L (inc p (ν₀ u)))) := fun L u => by
    refine congrArg f ?_
    show part p (proj inc part lev (lev p) (L u.1)) = _
    rw [hP.proj_lev, hP.part_inc, hv u]
  have h₁ : ∀ g u, ν ((hP.isTriangularLevels.levelObj (lev p)).rep g u) =
      f (part p (P.rep g (inc p (ν₀ u)))) := fun g u =>
    (congrArg ν (hL.levelObj_rep _ g u)).trans (key (P.rep g) u)
  have h₂ : ∀ u, ν ((hP.isTriangularLevels.levelObj (lev p)).sign u) =
      f (part p (P.sign (inc p (ν₀ u)))) := fun u =>
    (congrArg ν (hL.levelObj_sign _ u)).trans (key P.sign u)
  have h₃ : ∀ T z u, ν ((hP.isTriangularLevels.levelObj (lev p)).diff T z u) =
      f (part p (P.diff T z (inc p (ν₀ u)))) := fun T z u =>
    (congrArg ν (hL.levelObj_diff _ T z u)).trans (key (P.diff T z) u)
  exact ⟨ν, fun s u => (h₁ _ u).trans (hrep s _), fun u => (h₂ u).trans (hsign _),
    fun x hx => funext fun T => funext fun z => EquivariantFactorization.map_total_of_parity
      ν.toLinearMap a (fun r t u => (h₁ _ u).trans (hroot r t _))
      (fun u => (h₂ u).trans (hsign _)) (fun T z u => (h₃ T z u).trans (hdiff T z _)) hx T z⟩

end IsPieceFamily

end MatrixFactorization
