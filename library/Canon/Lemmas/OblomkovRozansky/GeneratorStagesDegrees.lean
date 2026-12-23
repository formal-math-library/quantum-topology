/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.FreeLocus
import Canon.Lemmas.OblomkovRozansky.GeneratorBidegrees
import Canon.Lemmas.OblomkovRozansky.GeneratorUniqueness

/-!
# The components of the columns of a stabilisation

When the generators of some equations `P` have weight `λ² μ` and the others `μ`, the bidegrees of
the components of the field bound those of the columns of the total operator, and show that the
components of degree zero in `X` do not depend on it. The relations of form degree zero and one
of `D² = F` are the last input of the stages.

## Main results

* `OblomkovRozansky.IsSplitBasis.entry_eq_zero`: the bounds.
* `OblomkovRozansky.IsSplitBasis.entry_congr`: independence of `X`.
* `OblomkovRozansky.sum_entry_mul_entry`,
  `OblomkovRozansky.lie_add_sum_entry`: the relations.
-/

noncomputable section

open Matrix MatrixFactorization

namespace OblomkovRozansky

variable {n ℓ : ℕ}

variable {ι : Type} [Fintype ι] [LinearOrder ι] {F : (configurationSpace n ℓ).Point → ℂ}
  {X : MixedFactorization (configurationSpace n ℓ) F}

/-- A basis of a stabilisation of the Koszul complex of `row` in which `(λ, μ)` has weight
`λ² μ` on the generators of `P` and `μ` on the others. -/
structure IsSplitBasis (row : ι → (configurationSpace n ℓ).Point → ℂ)
    (χ : ι → StrongGroup (GL (Fin n) ℂ) n ℓ → ℂˣ) (χ₀ : StrongGroup (GL (Fin n) ℂ) n ℓ → ℂˣ)
    (p₀ : ℕ) (P : Finset ι) (e : Module.Basis (Finset ι) ℂ X.carrier) : Prop where
  rep : ∀ s A, X.rep (strongIncl (GL (Fin n) ℂ) n ℓ s) (e A) =
    ((χ₀ s * ∏ a ∈ A, χ a s : ℂˣ) : ℂ) • e A
  sign : ∀ A, X.sign (e A) = (-1 : ℂ) ^ (p₀ + A.card) • e A
  contraction : ∀ z A A', A'.card < A.card →
    e.repr (X.diff ∅ z (e A)) A' = koszulCoeff row z A A'
  bottom : ∀ T, T ≠ ∅ → ∀ z A, e.repr (X.diff T z (e A)) ∅ = 0
  weight : ∀ a l μ, χ a (scalingPair n ℓ l μ) = (if a ∈ P then l ^ 2 else 1) * μ

variable {row : ι → (configurationSpace n ℓ).Point → ℂ}
  {χ : ι → StrongGroup (GL (Fin n) ℂ) n ℓ → ℂˣ} {χ₀ : StrongGroup (GL (Fin n) ℂ) n ℓ → ℂˣ}
  {p₀ : ℕ} {P : Finset ι}

omit [Fintype ι] in
/-- A stabilisation with such characters has such a basis. -/
theorem IsKoszulStabilisation.exists_isSplitBasis (hX : IsKoszulStabilisation row χ χ₀ p₀ X)
    (hχ : ∀ a l μ, χ a (scalingPair n ℓ l μ) = (if a ∈ P then l ^ 2 else 1) * μ) :
    ∃ e, IsSplitBasis row χ χ₀ p₀ P (X := X) e := by
  obtain ⟨e, h₁, h₂, h₃, h₄⟩ := hX
  exact ⟨e, h₁, h₂, h₃, fun T hT z A => h₄ T hT z A ∅ (Or.inr rfl), hχ⟩

/-- The component from `θ^A` to `θ^A'` of the derivative of the representation along a root. -/
def rootPart (e : Module.Basis (Finset ι) ℂ X.carrier) (b : Root n ℓ) (A A' : Finset ι) : ℂ :=
  curveDeriv fun t => e.coord A' (X.rep (rootSubgroup b t) (e A))

/-- The component from `θ^A` to `θ^A'` of the column of the total operator. -/
def columnEntry (hX : X.LeftTrivial) (e : Module.Basis (Finset ι) ℂ X.carrier)
    (T : Finset (Root n ℓ)) (z : (configurationSpace n ℓ).Point) (A A' : Finset ι) : ℂ :=
  e.repr (EquivariantFactorization.totalColumn X hX (e A) T z) A'

variable (hX : X.LeftTrivial) {e : Module.Basis (Finset ι) ℂ X.carrier}

omit [Fintype ι] [LinearOrder ι] in
theorem repr_lie_const (b : Root n ℓ) (z : (configurationSpace n ℓ).Point) (A A' : Finset ι) :
    e.repr ((configurationSpace n ℓ).lie X.rep b (fun _ => e A) z) A' = rootPart e b A A' := by
  have h := curveDeriv_linearMap ((e.coord A').comp (LinearMap.proj z))
    (BorelSpace.curve_mem X.rational b (const_mem_regularMaps (e A)))
  exact h.symm.trans (by simp [rootPart, BorelSpace.mapRep_apply])

omit [Fintype ι] [LinearOrder ι] in
/-- The column is the field plus, in degree one, the derivative of the representation. -/
theorem entry_eq (T : Finset (Root n ℓ)) (z : (configurationSpace n ℓ).Point) (A A' : Finset ι) :
    columnEntry hX e T z A A' = e.repr (X.diff T z (e A)) A' +
      ∑ b, if T = {b} then rootPart e b A A' else 0 := by
  rw [columnEntry, EquivariantFactorization.totalColumn_eq, EquivariantFactorization.total,
    BorelSpace.totalOp, Pi.add_apply, Pi.add_apply, BorelSpace.act_single_const, BorelSpace.ce,
    BorelSpace.ceOn_single_empty]
  simp only [Finset.sum_apply, map_add, map_sum, Finsupp.add_apply, Finsupp.finsetSum_apply]
  rw [add_comm]
  congr 1
  rw [Finset.filter_true_of_mem fun b _ => Finset.mem_univ _]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Forms.ext_single, if_neg (Finset.notMem_empty b), Finset.union_empty]
  split_ifs with h
  · subst h
    simp [Forms.single_apply_self, repr_lie_const]
  · simp [Forms.single_apply_ne h]

omit [Fintype ι] [LinearOrder ι] in
theorem entry_empty (z : (configurationSpace n ℓ).Point) (A A' : Finset ι) :
    columnEntry hX e ∅ z A A' = e.repr (X.diff ∅ z (e A)) A' := by
  rw [entry_eq, Finset.sum_eq_zero fun b _ => if_neg (Finset.singleton_ne_empty b).symm, add_zero]

namespace IsSplitBasis

variable (hS : IsSplitBasis row χ χ₀ p₀ P e)
include hS

omit [Fintype ι] in
/-- All generators have weight `μ` under the scaling of the `Y_k`. -/
theorem scaling (a : ι) (μ : ℂˣ) : χ a (scalingElement n ℓ μ) = μ :=
  (hS.weight a 1 μ).trans (by simp)

omit [Fintype ι] in
/-- The components of the derivative of the representation preserve both degrees. -/
theorem rootPart_eq_zero (b : Root n ℓ) {A A' : Finset ι}
    (h : A'.card ≠ A.card ∨ (A' ∩ P).card ≠ (A ∩ P).card) : rootPart e b A A' = 0 := by
  suffices ∀ t, e.coord A' (X.rep (rootSubgroup b t) (e A)) = 0 by
    simp only [rootPart, this, curveDeriv_const]
  intro t
  by_cases hcard : A'.card = A.card
  swap
  · exact IsKoszulStabilisation.coord_rootSubgroup hS.rep hS.scaling b t hcard
  replace h := h.resolve_left (not_not.2 hcard)
  obtain ⟨ν, hν⟩ : ∃ ν : ℂˣ, (ν : ℂ) = 2 := ⟨Units.mk0 2 two_ne_zero, rfl⟩
  set s := scalingPair n ℓ ν 1 with hs
  have hcomm : Commute (strongIncl (GL (Fin n) ℂ) n ℓ s)
      (rootSubgroup b t : EquivGroup (GL (Fin n) ℂ) n ℓ) := by
    refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) ?_) <;>
      simp [s, scalingPair, strongIncl, rootSubgroup]
  have hcoord : ∀ v, e.coord A' (X.rep (strongIncl (GL (Fin n) ℂ) n ℓ s) v) =
      ((χ₀ s * ∏ a ∈ A', χ a s : ℂˣ) : ℂ) * e.coord A' v :=
    LinearMap.congr_fun (f := e.coord A' ∘ₗ X.rep (strongIncl (GL (Fin n) ℂ) n ℓ s))
      (g := ((χ₀ s * ∏ a ∈ A', χ a s : ℂˣ) : ℂ) • e.coord A') (e.ext fun B => by
        rcases eq_or_ne A' B with rfl | hB
        · simp [hS.rep]
        · simp [hS.rep, hB])
  have h1 := hcoord (X.rep (rootSubgroup b t) (e A))
  rw [← Module.End.mul_apply, ← map_mul, hcomm.eq, map_mul, Module.End.mul_apply, hS.rep,
    map_smul, map_smul, smul_eq_mul, Units.val_mul, Units.val_mul, mul_assoc, mul_assoc] at h1
  have h2 := mul_left_cancel₀ (χ₀ s).ne_zero h1
  by_contra hne
  have h3 := mul_right_cancel₀ hne h2
  have hprod : ∀ B : Finset ι, ∏ a ∈ B, χ a s = (ν ^ 2) ^ (B ∩ P).card := fun B => by
    rw [hs, Finset.prod_congr rfl fun a _ => (hS.weight a ν 1).trans (mul_one _),
      Finset.prod_ite_mem, Finset.prod_const]
  simp only [hprod, Units.val_pow_eq_pow_val, hν, ← pow_mul] at h3
  exact h (by
    have := Nat.pow_right_injective le_rfl
      (by exact_mod_cast h3 : 2 ^ (2 * (A ∩ P).card) = 2 ^ (2 * (A' ∩ P).card))
    omega)

omit [Fintype ι] in
/-- The bounds on a component of the field. -/
theorem diff_eq_zero (T : Finset (Root n ℓ)) (z : (configurationSpace n ℓ).Point)
    {A A' : Finset ι} (h : A'.card + 1 < A.card + T.card ∨
      (A ∩ P).card + (A' \ P).card + 1 < (A' ∩ P).card + (A \ P).card + T.card) :
    e.repr (X.diff T z (e A)) A' = 0 := by
  refine (diff_component_bidegree e hS.rep hS.weight T A A').elim (fun h0 => h0 z) ?_
  rintro ⟨a, b, ha, hb, -⟩
  have := Finset.card_sdiff_add_card_inter A P
  have := Finset.card_sdiff_add_card_inter A' P
  omega

omit [Fintype ι] in
/-- A component of the column out of the bounds is zero. -/
theorem entry_eq_zero (T : Finset (Root n ℓ)) (z : (configurationSpace n ℓ).Point)
    {A A' : Finset ι} (h : A'.card + 1 < A.card + T.card ∨
      (A ∩ P).card + (A' \ P).card + 1 < (A' ∩ P).card + (A \ P).card + T.card) :
    columnEntry hX e T z A A' = 0 := by
  rw [entry_eq, hS.diff_eq_zero T z h, zero_add]
  refine Finset.sum_eq_zero fun b _ => ?_
  split_ifs with hT
  · subst hT
    refine hS.rootPart_eq_zero b ?_
    have := Finset.card_sdiff_add_card_inter A P
    have := Finset.card_sdiff_add_card_inter A' P
    rw [Finset.card_singleton] at h
    omega
  · rfl

omit [Fintype ι] in
/-- A component of even total degree in degree zero is zero. -/
theorem entry_empty_eq_zero (z : (configurationSpace n ℓ).Point) {A A' : Finset ι}
    (h : A'.card = A.card) : columnEntry hX e ∅ z A A' = 0 := by
  rw [entry_empty]
  have hpar := congrArg (fun v => e.repr v A') (X.homogeneous.parity ∅ z (e A))
  have hsgn : ∀ v, e.repr (X.sign v) A' = (-1 : ℂ) ^ (p₀ + A'.card) * e.repr v A' :=
    LinearMap.congr_fun (f := e.coord A' ∘ₗ X.sign) (g := (-1 : ℂ) ^ (p₀ + A'.card) • e.coord A')
      (e.ext fun B => by
        rcases eq_or_ne B A' with rfl | hB
        · simp [hS.sign]
        · simp [hS.sign, hB])
  simp only [hsgn, hS.sign, map_smul, Finsupp.smul_apply, smul_eq_mul, h, Finset.card_empty] at hpar
  norm_num at hpar
  have := mul_left_cancel₀ (pow_ne_zero (p₀ + A.card) (by norm_num : (-1 : ℂ) ≠ 0))
    (hpar.trans (neg_mul_eq_mul_neg _ _))
  exact self_eq_neg.1 this

omit [Fintype ι] in
/-- The contraction. -/
theorem entry_contraction (z : (configurationSpace n ℓ).Point) {A A' : Finset ι}
    (h : A'.card < A.card) : columnEntry hX e ∅ z A A' = koszulCoeff row z A A' := by
  rw [entry_empty, hS.contraction z A A' h]

omit [Fintype ι] in
/-- A component of extreme degree does not depend on `X`. -/
theorem entry_congr (T : Finset (Root n ℓ)) {A A' : Finset ι}
    (h : (A ∩ P).card + (A' \ P).card + 1 = (A' ∩ P).card + (A \ P).card + T.card)
    {z z' : (configurationSpace n ℓ).Point} (hg : z.g = z'.g) (hY : z.Y = z'.Y) :
    columnEntry hX e T z A A' = columnEntry hX e T z' A A' := by
  rw [entry_eq, entry_eq]
  congr 1
  rcases diff_component_bidegree e hS.rep hS.weight T A A' with h0 | ⟨a, b, ha, hb, hhom⟩
  · rw [h0, h0]
  obtain rfl : b = 0 := by
    have := Finset.card_sdiff_add_card_inter A P
    have := Finset.card_sdiff_add_card_inter A' P
    omega
  have key : ∀ w,
      e.repr (X.diff T w (e A)) A' = e.repr (X.diff T (scaleX 0 w) (e A)) A' := fun w => by
    have h := hhom 0 1 w
    simp only [pow_zero, one_pow, one_mul] at h
    rw [show scaleY 1 w = w from scaleY_one w] at h
    exact h.symm
  rw [key z, key z']
  rw [show scaleX 0 z = scaleX 0 z' from ConfigPoint.ext (by simp [scaleX]) hg hY]

end IsSplitBasis

/-- The total operator has square `F`: degree zero. -/
theorem sum_entry_mul_entry (z : (configurationSpace n ℓ).Point) (A A'' : Finset ι) :
    ∑ B, columnEntry hX e ∅ z A B * columnEntry hX e ∅ z B A'' = if A = A'' then F z else 0 := by
  have h0 : ∀ m, (configurationSpace n ℓ).ce X.rep m ∅ z = 0 := fun m => by
    simp [BorelSpace.ce, BorelSpace.ceOn, BorelSpace.bracketForm, Forms.ext_apply]
  have h := congrFun (congrFun (X.total_total _ (BorelSpace.const_mem_cochains (e A))) ∅) z
  rw [BorelSpace.totalOp, Pi.add_apply, Pi.add_apply, h0, zero_add, BorelSpace.act, Forms.mul,
    Finset.powerset_empty, Finset.sum_singleton] at h
  have h' := congrArg (fun v => e.repr v A'') h
  simp only [Finset.sdiff_self, Forms.shuffle_empty_left, one_smul, Finset.card_empty, pow_zero,
    Module.End.one_apply, LinearMap.id_apply, BorelSpace.totalOp, Pi.add_apply, h0, zero_add,
    BorelSpace.act_single_const, BorelSpace.potentialMul, Forms.single_apply_self, map_smul,
    Finsupp.smul_apply, smul_eq_mul, e.repr_self] at h'
  conv_lhs at h' => rw [← e.sum_repr (X.diff ∅ z (e A))]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at h'
  simp only [entry_empty, h']
  split_ifs with hA
  · simp [hA]
  · simp [Finsupp.single_eq_of_ne (Ne.symm hA)]

omit [LinearOrder ι] in
/-- The total operator has square `F`: degree one. -/
theorem lie_add_sum_entry (r : Root n ℓ) (z : (configurationSpace n ℓ).Point)
    (A A'' : Finset ι) :
    (configurationSpace n ℓ).lie (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n ℓ) ℂ) r
          (fun w => columnEntry hX e ∅ w A A'') z +
        ∑ B, columnEntry hX e ∅ z A B * columnEntry hX e {r} z B A'' -
      ∑ B, columnEntry hX e {r} z A B * columnEntry hX e ∅ z B A'' = 0 := by
  classical
  set M := X.total (Forms.single ∅ fun _ => e A) with hM
  have hentry : ∀ T w B, e.repr (M T w) B = columnEntry hX e T w A B := fun T w B => by
    rw [columnEntry, EquivariantFactorization.totalColumn_eq]
  have hreg : ∀ B, (fun w => columnEntry hX e ∅ w A B) ∈ (configurationSpace n ℓ).ring :=
      fun B => by
    simp only [entry_empty]
    exact regularMaps_complex.1 (linearMap_comp_mem_regularMaps
      ((Finsupp.lapply B).comp e.repr.toLinearMap) (X.homogeneous.regular ∅ (e A)))
  have hM0 : M ∅ = ∑ B, fun w => columnEntry hX e ∅ w A B • e B := funext fun w => by
    rw [Finset.sum_apply, ← e.sum_repr (M ∅ w)]
    simp only [hentry]
  have hlie : e.repr ((configurationSpace n ℓ).lie X.rep r (M ∅) z) A'' =
      (configurationSpace n ℓ).lie (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n ℓ) ℂ) r
          (fun w => columnEntry hX e ∅ w A A'') z +
          ∑ B, columnEntry hX e ∅ z A B * rootPart e r B A'' := by
    have hb : ∀ B, (configurationSpace n ℓ).lie X.rep r (fun w => columnEntry hX e ∅ w A B • e B) =
        (fun w => (configurationSpace n ℓ).lie
            (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n ℓ) ℂ) r
          (fun w => columnEntry hX e ∅ w A B) w • e B) +
          fun w => columnEntry hX e ∅ w A B •
            (configurationSpace n ℓ).lie X.rep r (fun _ => e B) w :=
        fun B =>
      BorelSpace.lie_bilinear (fun v => const_mem_regularMaps v) X.rational
        (LinearMap.lsmul ℂ X.carrier) (fun h c w => by simp) r (regularMaps_complex.2 (hreg B))
        (const_mem_regularMaps (e B))
    rw [hM0, BorelSpace.lie_sum X.rational r Finset.univ (fun B w => columnEntry hX e ∅ w A B • e B)
      fun B _ => smul_mem_regularMaps (hreg B) (const_mem_regularMaps (e B))]
    simp only [hb, Finset.sum_apply, Pi.add_apply, map_sum, map_add, map_smul,
      Finsupp.finsetSum_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, repr_lie_const,
      e.repr_self, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single A'' (fun B _ hB => by simp [Finsupp.single_eq_of_ne (Ne.symm hB)])
      fun h => absurd (Finset.mem_univ A'') h]
    simp
  have h := congrFun (congrFun (X.total_total _ (BorelSpace.const_mem_cochains (e A))) {r}) z
  rw [BorelSpace.totalOp, Pi.add_apply, Pi.add_apply] at h
  change (configurationSpace n ℓ).ce X.rep M {r} z +
    (configurationSpace n ℓ).act X.sign X.sign X.diff M {r} z = _ at h
  have hbr : ∀ (b : Root n ℓ) (m : Finset (Root n ℓ) → (configurationSpace n ℓ).Point → X.carrier),
      (configurationSpace n ℓ).bracketForm b m {r} z = 0 := fun b m => by
    rw [BorelSpace.bracketForm, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Forms.ext_apply]
    split_ifs with h₁
    · rw [Forms.ext_apply, if_neg, smul_zero]
      intro h₂
      rw [Finset.mem_singleton] at h₁
      rw [Finset.mem_erase, Finset.mem_singleton] at h₂
      exact h₂.1 (h₂.2.trans h₁.symm)
    · rfl
  have hce : (configurationSpace n ℓ).ce X.rep M {r} z =
      (configurationSpace n ℓ).lie X.rep r (M ∅) z := by
    rw [BorelSpace.ce, BorelSpace.ceOn, Finset.sum_apply, Finset.sum_apply,
      Finset.sum_eq_single r]
    · simp [hbr, Forms.ext_apply, BorelSpace.lieForm]
    · intro b _ hb
      simp [hbr, Forms.ext_apply, hb]
    · intro hr
      exact (hr (by simp)).elim
  have hact : (configurationSpace n ℓ).act X.sign X.sign X.diff M {r} z =
      X.diff {r} z (M ∅ z) - X.diff ∅ z (M {r} z) := by
    clear_value M
    rw [BorelSpace.act, Forms.mul, show ({r} : Finset (Root n ℓ)).powerset = {∅, {r}} from
      Finset.ext fun U => by simp, Finset.sum_pair (Finset.singleton_ne_empty r).symm,
      Finset.sdiff_empty, Finset.sdiff_self, Forms.shuffle_empty_left, Forms.shuffle_empty_right,
      Finset.card_singleton, Finset.card_empty, pow_zero,
      X.homogeneous.conjParity_pow X.sign_sign ∅ z 1, Finset.card_empty]
    simp [sub_eq_add_neg, add_comm]
  rw [hce, hact, BorelSpace.potentialMul,
    Forms.single_apply_ne (Finset.singleton_ne_empty r), Pi.zero_apply, smul_zero] at h
  have h' := congrArg (fun v => e.repr v A'') h
  have hsum : ∀ T U, e.repr (X.diff T z (M U z)) A'' =
      ∑ B, columnEntry hX e U z A B * e.repr (X.diff T z (e B)) A'' := fun T U => by
    conv_lhs => rw [← e.sum_repr (M U z)]
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, hentry]
  simp only [map_add, map_sub, Finsupp.add_apply, Finsupp.sub_apply, map_zero, Finsupp.zero_apply,
    hlie, hsum] at h'
  have h1 : ∀ B, columnEntry hX e {r} z B A'' =
      e.repr (X.diff {r} z (e B)) A'' + rootPart e r B A'' :=
    fun B => by
      rw [entry_eq, Finset.sum_eq_single r (fun b _ hb => if_neg fun e => hb
        (Finset.singleton_injective e).symm) fun h => absurd (Finset.mem_univ r) h, if_pos rfl]
  simp only [h1, mul_add, Finset.sum_add_distrib, entry_empty] at h' ⊢
  linear_combination h'

end OblomkovRozansky
