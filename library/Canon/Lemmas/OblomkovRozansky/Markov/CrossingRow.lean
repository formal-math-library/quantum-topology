/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.Markov.CrossingThin
import Mathlib.Combinatorics.Colex

/-!
# The lines of a level of a first crossing on the row space

Weighted by an element of the torus of infinite order the monomials of a crossing have a height
that no component of the group lowers, with the identity between equal heights.  The monomials of
a level on the row space, one for each set of generators of the first column of `u`, have
different heights, and between them the components of the differential raise the height.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `OblomkovRozansky.Markov.monomialHeight`: the height.
* `OblomkovRozansky.Markov.IsCrossingRow`: the formulas of a level on the row space, those of
  `IsCrossingSlice.rowLevel`.

## Main results

* `OblomkovRozansky.Markov.monomialHeight_le_of_coord_rep_ne_zero`,
  `OblomkovRozansky.Markov.coord_closureHom_rootSubgroup_of_height_eq`.
* `OblomkovRozansky.Markov.monomialHeight_lineMonomial_injective`,
  `OblomkovRozansky.Markov.sliceEntry_eq_zero_of_height_le`.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace

namespace OblomkovRozansky.Markov

-- subsets of equations are compared through their order, as in `IsKoszulColumns`
attribute [local instance 1100] LinearOrder.toDecidableEq

variable {n : ℕ}

/-! ### The height -/

/-- The torus element defining the height. -/
def heightTorus : StrongGroup (GL (Fin (n + 1)) ℂ) (n + 1) 2 :=
  diagTorus fun j => (twoUnit ^ 2 ^ (j : ℕ))⁻¹

/-- The height of a root. -/
def rootLength {k : ℕ} (a : Root (n + 1) k) : ℕ :=
  2 ^ (a.col : ℕ) - 2 ^ (a.row : ℕ)

theorem rootLength_add_pow {k : ℕ} (a : Root (n + 1) k) :
    rootLength a + 2 ^ (a.row : ℕ) = 2 ^ (a.col : ℕ) :=
  Nat.sub_add_cancel (Nat.pow_le_pow_right two_pos (Fin.le_iff_val_le_val.1 a.row_lt_col.le))

theorem rootLength_pos {k : ℕ} (a : Root (n + 1) k) : 0 < rootLength a :=
  Nat.sub_pos_of_lt (Nat.pow_lt_pow_right one_lt_two a.row_lt_col)

theorem twoUnit_pow_rootLength {k : ℕ} (a : Root (n + 1) k) :
    (twoUnit ^ 2 ^ (a.row : ℕ))⁻¹ * ((twoUnit ^ 2 ^ (a.col : ℕ))⁻¹)⁻¹ =
      twoUnit ^ rootLength a := by
  rw [inv_inv, ← rootLength_add_pow a, pow_add, mul_comm (twoUnit ^ rootLength a), ← mul_assoc,
    inv_mul_cancel, one_mul]

theorem rootValue_heightTorus (b : Root (n + 1) 2) :
    rootValue b heightTorus = twoUnit ^ rootLength b := by
  simpa [rootValue, heightTorus, diagTorus] using twoUnit_pow_rootLength b

/-- The height of a monomial. -/
def monomialHeight (i : Fin (n + 1 - 1)) (A : Finset (Root (n + 1) 2)) : ℕ :=
  ∑ a ∈ A, if a = crossingRoot i then 0 else rootLength a

theorem prod_crossingRowWeight_heightTorus (i : Fin (n + 1 - 1))
    (A : Finset (Root (n + 1) 2)) :
    ∏ a ∈ A, crossingRowWeight i a heightTorus = twoUnit ^ monomialHeight i A := by
  rw [monomialHeight, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun a _ => ?_
  by_cases ha : a = crossingRoot i
  · simp [ha, crossingRowWeight, heightTorus, diagTorus]
  · rw [if_neg ha, ← twoUnit_pow_rootLength a]
    rcases Fin.exists_fin_two.1 ⟨a.copy, rfl⟩ with h | h <;>
      simp [crossingRowWeight, unitRowWeight, heightTorus, diagTorus, ha, h]

section Crossing

variable {i : Fin (n + 1 - 1)}
  {X : MixedFactorization (configurationSpace (n + 1) 2) (potential (n + 1))}
  {χ₀ : StrongGroup (GL (Fin (n + 1)) ℂ) (n + 1) 2 → ℂˣ} {p₀ : ℕ}
  {e : Module.Basis (Finset (Root (n + 1) 2)) ℂ X.carrier}
  (hS : IsSplitBasis (crossingRow i) (crossingRowWeight i) χ₀ p₀ (crossingRoots i) e)
include hS

/-- The height grows by a multiple of that of the root. -/
theorem exists_monomialHeight_of_coord_rootSubgroup_ne_zero {b : Root (n + 1) 2}
    {A A' : Finset (Root (n + 1) 2)} {t : ℂ}
    (h : e.coord A' (X.rep (rootSubgroup b t) (e A)) ≠ 0) :
    ∃ k, monomialHeight i A' = k * rootLength b + monomialHeight i A := by
  obtain ⟨k, hk⟩ := hS.exists_coord_rootSubgroup_weight h
  refine ⟨k, ?_⟩
  have h' := hk heightTorus
  rwa [prod_crossingRowWeight_heightTorus, prod_crossingRowWeight_heightTorus,
    rootValue_heightTorus, ← pow_mul, ← pow_add, twoUnit_pow_inj, mul_comm] at h'

/-- **No component of the group lowers the height.** -/
theorem monomialHeight_le_of_coord_rep_ne_zero
    {s : EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 2} {A A' : Finset (Root (n + 1) 2)}
    (h : e.coord A' (X.rep s (e A)) ≠ 0) : monomialHeight i A ≤ monomialHeight i A' := by
  classical
  by_contra hne
  let U : Submodule ℂ X.carrier :=
    Submodule.span ℂ (e '' {B | monomialHeight i A ≤ monomialHeight i B})
  have hU : ∀ g, (∀ B, monomialHeight i A ≤ monomialHeight i B → X.rep g (e B) ∈ U) →
      ∀ w ∈ U, X.rep g w ∈ U := fun g hg => (Submodule.span_le (p := U.comap (X.rep g))).2 (by
    rintro _ ⟨B, hB, rfl⟩
    exact hg B hB)
  refine h ?_
  have hmem : X.rep s (e A) ∈ U :=
    map_mem_of_root_mem X.rep
      (fun s' => hU _ fun B hB => by
        rw [hS.rep]
        exact U.smul_mem _ (Submodule.subset_span ⟨B, hB, rfl⟩))
      (fun a t => hU _ fun B hB => by
        rw [← e.sum_repr (X.rep _ _)]
        refine U.sum_mem fun C _ => ?_
        by_cases hC : e.coord C (X.rep (rootSubgroup a t) (e B)) = 0
        · rw [← e.coord_apply, hC, zero_smul]
          exact U.zero_mem
        · obtain ⟨k, hk⟩ := exists_monomialHeight_of_coord_rootSubgroup_ne_zero hS hC
          exact U.smul_mem _ (Submodule.subset_span
            ⟨C, show monomialHeight i A ≤ _ by omega, rfl⟩))
      s (Submodule.subset_span ⟨A, show monomialHeight i A ≤ _ from le_rfl, rfl⟩)
  exact Submodule.span_induction (p := fun w _ => e.coord A' w = 0)
    (by
      rintro _ ⟨B, hB, rfl⟩
      exact (by simp [show B ≠ A' from fun h => hne (h ▸ hB)]))
    (map_zero _) (fun _ _ _ _ ha hb => by rw [map_add, ha, hb, add_zero])
    (fun c _ _ hw => by rw [map_smul, hw, smul_zero]) hmem

/-- Between equal heights a root is the identity. -/
theorem coord_rootSubgroup_of_height_eq (b : Root (n + 1) 2) (t : ℂ)
    {A A' : Finset (Root (n + 1) 2)} (h : monomialHeight i A' = monomialHeight i A) :
    e.coord A' (X.rep (rootSubgroup b t) (e A)) = if A = A' then 1 else 0 := by
  obtain ⟨p, hp⟩ := exists_polynomial_of_mem_polyRing
    (IsSplitBasis.coord_rootSubgroup_mem (X := X) (e := e) b 1 A A')
  simp only [one_mul] at hp
  set r : ℂ := (rootValue b heightTorus : ℂ) with hr
  have hpoly : p.comp (Polynomial.C r * Polynomial.X) = p := Polynomial.funext fun x => by
    have hs := hS.coord_rootSubgroup_scale heightTorus b A A' x
    rw [prod_crossingRowWeight_heightTorus, prod_crossingRowWeight_heightTorus, h,
      mul_right_inj' (Units.ne_zero _)] at hs
    rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, ← hp,
      ← hp]
    exact hs
  have hconst : p = Polynomial.C (p.coeff 0) := Polynomial.ext fun k => by
    rcases k with _ | k
    · rw [Polynomial.coeff_C_zero]
    · rw [Polynomial.coeff_C, if_neg k.succ_ne_zero]
      by_contra hne
      have hk := congrArg (Polynomial.coeff · (k + 1)) hpoly
      simp only [Polynomial.comp_C_mul_X_coeff] at hk
      have h1 : (rootValue b heightTorus : ℂˣ) ^ (k + 1) = 1 := Units.ext (by
        rw [Units.val_pow_eq_pow_val, Units.val_one]
        exact mul_left_cancel₀ hne (hk.trans (mul_one _).symm))
      rw [rootValue_heightTorus, ← pow_mul, ← pow_zero twoUnit, twoUnit_pow_inj] at h1
      have := rootLength_pos b
      simp_all
  rw [hp t, hconst, Polynomial.eval_C, Polynomial.coeff_zero_eq_eval_zero, ← hp,
    rootSubgroup_zero, map_one, Module.End.one_apply, e.coord_apply, e.repr_self,
    Finsupp.single_apply]

/-- **Between equal heights a root of the diagonal is the identity.** -/
theorem coord_closureHom_rootSubgroup_of_height_eq (hX : X.LeftTrivial) (r : Root (n + 1) 1)
    (t : ℂ) {A A' : Finset (Root (n + 1) 2)} (h : monomialHeight i A' = monomialHeight i A) :
    e.coord A' (X.rep (closureHom (n + 1) (rootSubgroup r t)) (e A)) =
      if A = A' then 1 else 0 := by
  rw [closureHom_rootSubgroup, map_mul, Module.End.mul_apply,
    show ∀ g w, X.rep (groupIncl g) w = w from fun g w => hX g w, map_mul, Module.End.mul_apply,
    ← e.sum_repr (X.rep (rootSubgroup (r.moveTo 1) t) (e A)), map_sum, map_sum]
  simp only [map_smul, smul_eq_mul]
  rw [Finset.sum_eq_single A (fun B _ hB => ?_) fun hn => absurd (Finset.mem_univ _) hn]
  · rw [← e.coord_apply, coord_rootSubgroup_of_height_eq hS _ _ rfl, if_pos rfl, one_mul,
      coord_rootSubgroup_of_height_eq hS _ _ h]
  · by_contra hne
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 hne
    have h₁' := monomialHeight_le_of_coord_rep_ne_zero hS (A' := B) h₁
    have h₂' := monomialHeight_le_of_coord_rep_ne_zero hS h₂
    rw [← e.coord_apply, coord_rootSubgroup_of_height_eq hS _ _
      (le_antisymm (h₂'.trans h.le) h₁'), if_neg hB.symm] at h₁
    exact h₁ rfl

end Crossing

/-! ### The monomials of a level on the row space -/

variable {i : Fin (n + 1 - 1)} {v : ℕ}

/-- Its monomial on the row space: with all generators of the first column of `X̃`. -/
def lineMonomial (S : RowMonomial i v) : Finset (Root (n + 1) 2) :=
  vanX n ∪ S.1

theorem lineMonomial_sdiff (S : RowMonomial i v) :
    lineMonomial S \ crossingRoots i = S.1 := by
  rw [lineMonomial, Finset.union_sdiff_distrib,
    Finset.sdiff_eq_empty_iff_subset.2 vanX_subset_crossingRoots, Finset.empty_union,
    Finset.sdiff_eq_self_iff_disjoint.2 S.disjoint_crossingRoots]

theorem card_lineMonomial (S : RowMonomial i v) : (lineMonomial S).card = n + v := by
  rw [lineMonomial, Finset.card_union_of_disjoint S.disjoint_vanX.symm, S.2.2, card_vanX]

theorem copy_of_mem_line {S : RowMonomial i v} {a : Root (n + 1) 2} (ha : a ∈ S.1) :
    a.copy = 1 ∧ a.row = 0 ∧ a ≠ crossingRoot i := by
  obtain ⟨h, hr⟩ := mem_vanU.1 (S.2.1 ha)
  rw [mem_crossingRoots, not_or] at h
  exact ⟨Fin.eq_one_of_ne_zero _ h.1, hr, h.2⟩

/-- **Different lines have different heights.** -/
theorem monomialHeight_lineMonomial_injective :
    Function.Injective fun S : RowMonomial i v => monomialHeight i (lineMonomial S) := by
  have hcol : ∀ S : RowMonomial i v, monomialHeight i (lineMonomial S) + S.1.card =
      monomialHeight i (vanX n) + ∑ c ∈ S.1.image fun a => (a.col : ℕ), 2 ^ c := fun S => by
    have hinj : Set.InjOn (fun a : Root (n + 1) 2 => (a.col : ℕ)) ↑S.1 := fun a ha b hb e =>
      Root.ext' ((copy_of_mem_line ha).1.trans (copy_of_mem_line hb).1.symm)
        ((copy_of_mem_line ha).2.1.trans (copy_of_mem_line hb).2.1.symm) (Fin.ext e)
    rw [monomialHeight, lineMonomial, Finset.sum_union S.disjoint_vanX.symm, add_assoc,
      monomialHeight, Finset.sum_image hinj,
      Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun a ha => ?_)
    rw [if_neg (copy_of_mem_line ha).2.2]
    simpa [(copy_of_mem_line ha).2.1] using rootLength_add_pow a
  intro S S' h
  dsimp only at h
  have h' := hcol S
  rw [h, show S.1.card = S'.1.card from S.2.2.trans S'.2.2.symm, hcol S', add_left_cancel_iff] at h'
  have himg := Finset.geomSum_injective le_rfl h'
  refine Subtype.ext (Finset.ext fun a => ?_)
  constructor <;> intro ha
  · obtain ⟨b, hb, e⟩ := Finset.mem_image.1 (himg ▸ Finset.mem_image_of_mem _ ha :
      (a.col : ℕ) ∈ S'.1.image fun a => (a.col : ℕ))
    rwa [Root.ext' ((copy_of_mem_line ha).1.trans (copy_of_mem_line hb).1.symm)
      ((copy_of_mem_line ha).2.1.trans (copy_of_mem_line hb).2.1.symm) (Fin.ext e.symm)]
  · obtain ⟨b, hb, e⟩ := Finset.mem_image.1 (himg.symm ▸ Finset.mem_image_of_mem _ ha :
      (a.col : ℕ) ∈ S.1.image fun a => (a.col : ℕ))
    rwa [Root.ext' ((copy_of_mem_line ha).1.trans (copy_of_mem_line hb).1.symm)
      ((copy_of_mem_line ha).2.1.trans (copy_of_mem_line hb).2.1.symm) (Fin.ext e.symm)]

section Entries

variable {X : MixedFactorization (configurationSpace (n + 1) 2) (potential (n + 1))}
  {χ₀ : StrongGroup (GL (Fin (n + 1)) ℂ) (n + 1) 2 → ℂˣ} {p₀ : ℕ}
  {e : Module.Basis (Finset (Root (n + 1) 2)) ℂ X.carrier}
  (hS : IsSplitBasis (crossingRow i) (crossingRowWeight i) χ₀ p₀ (crossingRoots i) e)
  (hX : X.LeftTrivial)
include hS hX

/-- **Between lines the components of the differential raise the height.** -/
theorem sliceEntry_eq_zero_of_height_le (T : Finset (Root (n + 1) 1))
    (y : (columnSection n).Point) {S S' : RowMonomial i v}
    (h : monomialHeight i (lineMonomial S') ≤ monomialHeight i (lineMonomial S)) :
    sliceEntry e T y (lineMonomial S) (lineMonomial S') = 0 := by
  refine Finset.sum_eq_zero fun U _ => mul_eq_zero_of_right _ ?_
  have hout : (lineMonomial S' \ crossingRoots i).card =
      (lineMonomial S \ crossingRoots i).card := by
    rw [lineMonomial_sdiff, lineMonomial_sdiff, S.2.2, S'.2.2]
  have hc : (lineMonomial S').card = (lineMonomial S).card := by
    rw [card_lineMonomial, card_lineMonomial]
  by_contra hne
  rcases Nat.lt_or_ge U.card 2 with hU | hU
  · rcases U.eq_empty_or_nonempty with rfl | hU'
    · exact hne (by rw [← entry_empty hX, hS.entry_empty_eq_zero hX _ hc])
    · obtain ⟨r, rfl⟩ := Finset.card_eq_one.1
        (show U.card = 1 by have := hU'.card_pos; omega)
      have hw : ∏ a ∈ lineMonomial S', crossingRowWeight i a heightTorus =
          rootValue r heightTorus *
            ∏ a ∈ lineMonomial S, crossingRowWeight i a heightTorus := by
        by_cases hr : rootPart e r (lineMonomial S) (lineMonomial S') = 0
        · refine (entry_single_weight hS hX (swapPoint_g y) hout ?_ _).2
          rw [entry_eq hX, Finset.sum_eq_zero fun b _ => ?_, add_zero]
          · exact hne
          · split_ifs with hb
            · rw [← Finset.singleton_injective hb, hr]
            · rfl
        · exact hS.rootPart_weight hr _
      rw [prod_crossingRowWeight_heightTorus, prod_crossingRowWeight_heightTorus,
        rootValue_heightTorus, ← pow_add, twoUnit_pow_inj] at hw
      have := rootLength_pos r
      omega
  · refine hne (hS.diff_eq_zero U _ ?_)
    omega

end Entries

/-! ### The formulas -/

/-- A level of the trace against the crossing with basis `e` on the row space, with the factor
`M`. -/
structure IsCrossingRow {m : ℕ} {i : Fin (m + 1 + 1 - 1)} {v : ℕ}
    {X : MixedFactorization (configurationSpace (m + 2) 2) (potential (m + 2))}
    (e : Module.Basis (Finset (Root (m + 2) 2)) ℂ X.carrier)
    {M : Type} [AddCommGroup M] [Module ℂ M]
    (Q : MixedFactorization (rowSpace m) (0 : RowPoint m → ℂ))
    (Φ : Q.carrier ≃ₗ[ℂ] (RowMonomial i v → M))
    (ρ : Representation ℂ (EquivGroup Unit (m + 2) 1) M) (σ : Module.End ℂ M)
    (d : (rowSpace m).Field M M) (p₀ : ℕ) : Prop where
  sign_sign : ∀ x, σ (σ x) = x
  rep : ∀ h S S' x, Φ (Q.rep h (Φ.symm (Pi.single S x))) S' =
    e.coord (lineMonomial S') (X.rep (closureHom (m + 2) h) (e (lineMonomial S))) • ρ h x
  sign : ∀ S S' x, Φ (Q.sign (Φ.symm (Pi.single S x))) S' =
    if S = S' then (-1 : ℂ) ^ (p₀ + (lineMonomial S).card) • σ x else 0
  diff : ∀ T z S S' x, Φ (Q.diff T z (Φ.symm (Pi.single S x))) S' =
    (if S = S' then d T z x else 0) +
      sliceEntry e T (liftPoint (rowThin z) 0) (lineMonomial S) (lineMonomial S') •
        (σ ^ (1 + T.card)) x

section Level

variable {m : ℕ} {i : Fin (m + 1 + 1 - 1)} {v : ℕ} (hi : i.val = 0)
  {X : MixedFactorization (configurationSpace (m + 1 + 1) 2) (potential (m + 1 + 1))}
  {e : Module.Basis (Finset (Root (m + 1 + 1) 2)) ℂ X.carrier}
  {M : Type} [AddCommGroup M] [Module ℂ M]
  {P : MixedFactorization (columnSection (m + 1))
    (0 : (columnSection (m + 1)).Point → ℂ)}
  {Ψ : P.carrier ≃ₗ[ℂ] (LevelMonomial i v → M)}
  {ρ : Representation ℂ (EquivGroup Unit (m + 1 + 1) 1) M} {σ : Module.End ℂ M}
  {d : (thinSpace (m + 1)).Field M M} {p₀ q₀ : ℕ} (hP : IsCrossingSlice e P Ψ ρ σ d p₀)
  {χ₀ : StrongGroup (GL (Fin (m + 1 + 1)) ℂ) (m + 1 + 1) 2 → ℂˣ}
  (hS : IsSplitBasis (crossingRow i) (crossingRowWeight i) χ₀ q₀ (crossingRoots i) e)
  (hX : X.LeftTrivial)

theorem coe_fullJoin_empty (B : RowMonomial i v) :
    (fullJoin hi (∅ : Finset (ThinGen i)) B).1 = lineMonomial B := by
  simp [coe_fullJoin, lineMonomial, widen]

/-- **The level on the row space has these formulas.** -/
theorem IsCrossingSlice.isCrossingRow_rowLevel
    (hρ : ∀ h, σ ∘ₗ ρ h = ρ h ∘ₗ σ) :
    IsCrossingRow e (rowLevel hi hP hS hX) (LinearEquiv.refl ℂ _) ρ σ
      (fun T z => (σ ^ (m + 1)) ∘ₗ d T (rowThin z) ∘ₗ (σ ^ (m + 1))) p₀ where
  sign_sign := hP.sign_sign
  rep h S S' x := by
    have hc : ∀ k : ℕ, ∀ y, (σ ^ k) (ρ h y) = ρ h ((σ ^ k) y) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro y
        rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]
        exact LinearMap.congr_fun (hρ h) _
    refine (rowLevel_rep hi hP hS hX h (Pi.single S x) S').trans ?_
    rw [Finset.sum_eq_single S (fun B _ hB => by
      rw [Pi.single_eq_of_ne hB]
      simp) fun hn => absurd (Finset.mem_univ _) hn, Pi.single_eq_same, hc,
      pow_pow_self hP.sign_sign, coe_fullJoin_empty, coe_fullJoin_empty]
  sign S S' x := by
    refine (rowLevel_sign hi hP hS hX (Pi.single S x) S').trans ?_
    rw [card_lineMonomial, Pi.single_apply]
    by_cases hS' : S = S'
    · rw [if_pos hS', if_pos hS'.symm]
    · rw [if_neg hS', if_neg (Ne.symm hS'), map_zero, smul_zero]
  diff T z S S' x := by
    refine (rowLevel_diff hi hP hS hX T z (liftPoint (rowThin z) 0)
      (thinPoint_liftPoint _ _) (Pi.single S x) S').trans ?_
    rw [Finset.sum_eq_single S (fun B _ hB => by
      rw [Pi.single_eq_of_ne hB]
      simp) fun hn => absurd (Finset.mem_univ _) hn, Pi.single_eq_same, coe_fullJoin_empty,
      coe_fullJoin_empty]
    congr 1
    rw [Pi.single_apply]
    by_cases hS' : S = S'
    · rw [if_pos hS', if_pos hS'.symm]
      rfl
    · rw [if_neg hS', if_neg (Ne.symm hS')]
      simp

end Level

end OblomkovRozansky.Markov

end
