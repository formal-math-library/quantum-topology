/-
The longest divided difference of a block of variables, and the basis over the polynomials
symmetric in the block.
-/
import Canon.Lemmas.KLR.NilHeckeFactorial
import Canon.Lemmas.Soergel.DemazureRelations
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.GroupTheory.Perm.Sign

/-!
# Polynomials over the polynomials symmetric in a block of variables

For a block `g : Fin n ↪ σ` of variables of `MvPolynomial σ k` the divided differences of
neighbouring variables of the block satisfy the relations of the nilHecke ring, so the dual
families of `KLRAlgebra.IsNilHecke.exists_dual_bases` give a finite homogeneous basis `U j` over
the polynomials symmetric in the block, whose coordinates are linear maps `c j`.

## Main results

* `QuantumGroup.PositivityRoute.isWeightedHomogeneous_demazure`
* `QuantumGroup.PositivityRoute.exists_block_basis`
-/

open MvPolynomial

namespace QuantumGroup

namespace PositivityRoute

variable {σ : Type*} [DecidableEq σ] {k : Type*} [CommRing k]

/-- A divided difference lowers the degree by one. -/
theorem isWeightedHomogeneous_demazure {i j : σ} (hij : i ≠ j) {f : MvPolynomial σ k} {m : ℤ}
    (hf : IsWeightedHomogeneous (1 : σ → ℤ) f m) :
    IsWeightedHomogeneous (1 : σ → ℤ) (Soergel.demazure i j f) (m - 1) := by
  induction hf using IsWeightedHomogeneous.induction_on with
  | zero => simpa using isWeightedHomogeneous_zero k _ _
  | add a b _ _ ha hb => rw [map_add]; exact ha.add hb
  | monomial d r hd =>
    subst hd
    induction d using Finsupp.induction with
    | zero =>
      rw [show monomial (0 : σ →₀ ℕ) r = C r from rfl,
        Soergel.demazure_of_invariant hij (rename_C _ r)]
      exact isWeightedHomogeneous_zero k _ _
    | single_add a b d _ _ ih =>
      clear * - hij ih
      induction b with
      | zero => simpa using ih
      | succ b ihb =>
        have e : monomial (Finsupp.single a (b + 1) + d) r =
            monomial (Finsupp.single a b + d) r * X a := by
          rw [X, monomial_mul, mul_one, Finsupp.single_add]
          congr 1
          abel_nf
        rw [e, Soergel.demazure_mul hij]
        have hw : Finsupp.weight (1 : σ → ℤ) (Finsupp.single a (b + 1) + d) =
            Finsupp.weight (1 : σ → ℤ) (Finsupp.single a b + d) + 1 := by
          simp [Finsupp.weight_single]; ring
        rw [hw]
        refine IsWeightedHomogeneous.add ?_ ?_
        · have := ihb.mul (isWeightedHomogeneous_X k (1 : σ → ℤ) a)
          rwa [Pi.one_apply, sub_add_cancel, ← add_sub_cancel_right
            (Finsupp.weight (1 : σ → ℤ) (Finsupp.single a b + d)) 1] at this
        · have h1 : IsWeightedHomogeneous (1 : σ → ℤ)
              (rename (Equiv.swap i j) (monomial (Finsupp.single a b + d) r))
              (Finsupp.weight (1 : σ → ℤ) (Finsupp.single a b + d)) := by
            rw [rename_monomial]
            refine isWeightedHomogeneous_monomial _ _ _ ?_
            simp [Finsupp.weight_apply, Finsupp.sum_mapDomain_index_inj (Equiv.injective _)]
          have h2 : IsWeightedHomogeneous (1 : σ → ℤ)
              (Soergel.demazure i j (X a : MvPolynomial σ k))
              0 := by
            by_cases ha : a = i
            · rw [ha, Soergel.demazure_X_left hij]; exact isWeightedHomogeneous_one k _
            · by_cases hb : a = j
              · rw [hb, Soergel.demazure_X_right hij]; exact (isWeightedHomogeneous_one k _).neg
              · rw [Soergel.demazure_X_of_ne hij ha hb]; exact isWeightedHomogeneous_zero k _ _
          simpa using h1.mul h2

/-- A divided difference kills exactly the polynomials fixed by the exchange of its variables. -/
theorem demazure_eq_zero_iff {i j : σ} (hij : i ≠ j) (f : MvPolynomial σ k) :
    Soergel.demazure i j f = 0 ↔ rename (Equiv.swap i j) f = f := by
  refine ⟨fun h => ?_, Soergel.demazure_of_invariant hij⟩
  have := Soergel.demazure_spec i j f
  rw [h, mul_zero] at this
  exact (sub_eq_zero.1 this.symm).symm

section Block

variable {n : ℕ} (g : Fin n ↪ σ)

/-- The multiplication by the variables of a block, as a family indexed by `ℕ`. -/
noncomputable def blockDot (a : ℕ) : Module.End k (MvPolynomial σ k) :=
  if h : a < n then LinearMap.mulLeft k (X (g ⟨a, h⟩)) else 0

/-- The divided differences of neighbouring variables of a block, as a family indexed by `ℕ`. -/
noncomputable def blockCross (a : ℕ) : Module.End k (MvPolynomial σ k) :=
  if h : a + 1 < n then Soergel.demazure (g ⟨a, by omega⟩) (g ⟨a + 1, h⟩) else 0

omit [DecidableEq σ] in
/-- Different positions of a block give different variables. -/
theorem block_ne {a b : ℕ} (ha : a < n) (hb : b < n) (h : a ≠ b) : g ⟨a, ha⟩ ≠ g ⟨b, hb⟩ :=
  fun e => h (Fin.mk.inj_iff.1 (g.injective e))

omit [DecidableEq σ] in
theorem blockDot_apply {a : ℕ} (ha : a < n) (f : MvPolynomial σ k) :
    blockDot g a f = X (g ⟨a, ha⟩) * f := by
  simp [blockDot, ha]

theorem blockCross_apply {a : ℕ} (ha : a + 1 < n) (f : MvPolynomial σ k) :
    blockCross g a f = Soergel.demazure (g ⟨a, by omega⟩) (g ⟨a + 1, ha⟩) f := by
  simp [blockCross, ha]

/-- Multiplication and divided differences in a block satisfy the relations of the nilHecke
ring. -/
theorem isNilHecke_block :
    KLRAlgebra.IsNilHecke (blockDot (k := k) g) (blockCross (k := k) g) n where
  dot_comm a b ha hb := LinearMap.ext fun f => by
    simp [blockDot_apply g ha, blockDot_apply g hb, mul_left_comm]
  cross_sq a ha := LinearMap.ext fun f => by
    simp [blockCross_apply g ha,
      Soergel.demazure_demazure (block_ne g (a := a) (b := a + 1) (by omega) ha (by omega))]
  cross_comm a b hab hb := LinearMap.ext fun f => by
    have ha : a + 1 < n := by omega
    simp only [Module.End.mul_apply, blockCross_apply g ha, blockCross_apply g hb]
    apply Soergel.demazure_comm_of_disjoint <;> apply block_ne <;> omega
  cross_dot a b ha hb h1 h2 := LinearMap.ext fun f => by
    simp only [Module.End.mul_apply, blockCross_apply g ha, blockDot_apply g hb]
    apply Soergel.demazure_invariant_mul (block_ne g _ _ (by omega))
    rw [rename_X, Equiv.swap_apply_of_ne_of_ne] <;> apply block_ne <;> omega
  cross_dot_lo a ha := LinearMap.ext fun f => by
    have ha' : a < n := by omega
    have hne := block_ne g ha' ha (Nat.ne_of_lt (Nat.lt_succ_self a))
    simp only [Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply,
      blockCross_apply g ha, blockDot_apply g ha', blockDot_apply g ha]
    rw [Soergel.demazure_mul hne, Soergel.demazure_X_left hne, rename_X, Equiv.swap_apply_left]
    ring
  dot_cross_lo a ha := LinearMap.ext fun f => by
    have ha' : a < n := by omega
    have hne := block_ne g ha' ha (Nat.ne_of_lt (Nat.lt_succ_self a))
    simp only [Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply,
      blockCross_apply g ha, blockDot_apply g ha', blockDot_apply g ha]
    rw [Soergel.demazure_mul hne, Soergel.demazure_X_right hne, rename_X, Equiv.swap_apply_right]
    ring
  braid a ha := LinearMap.ext fun f => by
    have ha' : a + 1 < n := by omega
    simp only [Module.End.mul_apply, blockCross_apply g ha', blockCross_apply g (a := a + 1) ha]
    exact Soergel.demazure_braid (block_ne g _ _ (by omega)) (block_ne g _ _ (by omega))
      (block_ne g _ _ (by omega)) f

/-- A polynomial fixed by the exchanges of neighbouring variables of a block. -/
def IsBlockSymmetric (f : MvPolynomial σ k) : Prop :=
  ∀ (a : ℕ) (ha : a + 1 < n),
    rename (Equiv.swap (g ⟨a, by omega⟩) (g ⟨a + 1, ha⟩)) f = f

/-- The longest divided difference of a block. -/
noncomputable def blockLong : Module.End k (MvPolynomial σ k) :=
  KLRAlgebra.nilLong (blockCross g) n

/-- The values of the longest divided difference are symmetric in the block. -/
theorem isBlockSymmetric_blockLong (f : MvPolynomial σ k) :
    IsBlockSymmetric g (blockLong g f) := fun a ha => by
  rw [← demazure_eq_zero_iff (block_ne g _ _ (by omega))]
  have := (isNilHecke_block (k := k) g).cross_mul_nilLong ha le_rfl
  simpa [blockCross_apply g ha, blockLong] using congrArg (· f) this

/-- An endomorphism commuting with every divided difference of the block commutes with the
longest one. -/
theorem blockLong_comm {z : Module.End k (MvPolynomial σ k)}
    (hz : ∀ (a : ℕ) (ha : a + 1 < n) f,
      Soergel.demazure (g ⟨a, by omega⟩) (g ⟨a + 1, ha⟩) (z f) =
        z (Soergel.demazure (g ⟨a, by omega⟩) (g ⟨a + 1, ha⟩) f))
    (f : MvPolynomial σ k) : blockLong g (z f) = z (blockLong g f) :=
  LinearMap.congr_fun (KLRAlgebra.nilLong_mul_comm (blockCross (k := k) g) (m := n) (z := z)
    fun a ha => LinearMap.ext fun f => by simp [blockCross_apply g ha, hz a ha f]) f

/-- The longest divided difference is linear over the polynomials symmetric in the block. -/
theorem blockLong_mul {p : MvPolynomial σ k} (hp : IsBlockSymmetric g p)
    (f : MvPolynomial σ k) : blockLong g (p * f) = p * blockLong g f :=
  blockLong_comm g (z := LinearMap.mulLeft k p) (fun a ha h =>
    Soergel.demazure_invariant_mul (block_ne g _ _ (by omega)) (hp a ha) h) f

/-- The longest divided difference commutes with an exchange outside the block. -/
theorem blockLong_rename_swap {x y : σ} (hx : ∀ a, g a ≠ x) (hy : ∀ a, g a ≠ y)
    (f : MvPolynomial σ k) :
    blockLong g (rename (Equiv.swap x y) f) = rename (Equiv.swap x y) (blockLong g f) :=
  blockLong_comm g (z := (rename (Equiv.swap x y)).toLinearMap) (fun a ha h =>
    Soergel.rename_swap_demazure_of_disjoint (block_ne g _ _ (by omega))
      (hx _).symm (hx _).symm (hy _).symm (hy _).symm h) f

/-- Operators of multiplication by homogeneous polynomials fixed by exchanges outside a block. -/
def blockPolys (m : ℤ) : AddSubgroup (Module.End k (MvPolynomial σ k)) where
  carrier := {F | ∃ p : MvPolynomial σ k, F = LinearMap.mulLeft k p ∧
    IsWeightedHomogeneous (1 : σ → ℤ) p m ∧
    ∀ x y, (∀ a, g a ≠ x) → (∀ a, g a ≠ y) → rename (Equiv.swap x y) p = p}
  add_mem' := by
    rintro _ _ ⟨p, rfl, hp, hp'⟩ ⟨q, rfl, hq, hq'⟩
    exact ⟨p + q, by ext; simp [add_mul], hp.add hq,
      fun x y hx hy => by rw [map_add, hp' x y hx hy, hq' x y hx hy]⟩
  zero_mem' := ⟨0, by ext; simp, isWeightedHomogeneous_zero k _ _, fun _ _ _ _ => map_zero _⟩
  neg_mem' := by
    rintro _ ⟨p, rfl, hp, hp'⟩
    exact ⟨-p, by ext; simp, hp.neg, fun x y hx hy => by rw [map_neg, hp' x y hx hy]⟩

/-- The degree of a product of neighbouring divided differences. -/
theorem isWeightedHomogeneous_nilCyc {f : MvPolynomial σ k} {m : ℤ}
    (hf : IsWeightedHomogeneous (1 : σ → ℤ) f m) :
    ∀ j, j < n → IsWeightedHomogeneous (1 : σ → ℤ)
      (KLRAlgebra.nilCyc (blockCross g) j f) (m - j) := by
  intro j hj
  induction j with
  | zero => simpa using hf
  | succ j ih =>
    rw [KLRAlgebra.nilCyc_succ, Module.End.mul_apply, blockCross_apply g hj, Nat.cast_succ,
      ← sub_sub]
    exact isWeightedHomogeneous_demazure (block_ne g _ _ (by omega)) (ih (by omega))

/-- The longest divided difference lowers the degree by the number of pairs in the block. -/
theorem isWeightedHomogeneous_blockLong {f : MvPolynomial σ k} {m : ℤ}
    (hf : IsWeightedHomogeneous (1 : σ → ℤ) f m) :
    IsWeightedHomogeneous (1 : σ → ℤ) (blockLong g f) (m - n.choose 2) := by
  suffices ∀ j, j ≤ n → ∀ (f : MvPolynomial σ k) (m : ℤ), IsWeightedHomogeneous (1 : σ → ℤ) f m →
      IsWeightedHomogeneous (1 : σ → ℤ) (KLRAlgebra.nilLong (blockCross g) j f)
        (m - j.choose 2) from this n le_rfl f m hf
  intro j hj
  induction j with
  | zero => intro f m hf; simpa using hf
  | succ j ih =>
    intro f m hf
    rw [KLRAlgebra.nilLong_succ, Module.End.mul_apply, Nat.choose_succ_succ' j 1,
      Nat.choose_one_right, Nat.cast_add, ← sub_sub]
    exact ih (by omega) _ _ (isWeightedHomogeneous_nilCyc g hf j (by omega))

/-- Polynomials have a finite homogeneous basis over the polynomials symmetric in a block, with
linear coordinates: the basis is fixed by exchanges outside the block and the coordinates commute
with them. The degrees `e` of the basis have generating function `∏ (1 + ⋯ + q ^ j)`. -/
theorem exists_block_basis :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (U : ι → MvPolynomial σ k) (e : ι → ℕ)
      (c : ι → Module.End k (MvPolynomial σ k)),
      (∀ f, ∑ j, U j * c j f = f) ∧
      (∀ i j, c i (U j) = if i = j then 1 else 0) ∧
      (∀ j f, IsBlockSymmetric g (c j f)) ∧
      (∀ j p f, IsBlockSymmetric g p → c j (p * f) = p * c j f) ∧
      (∀ j x y, (∀ a, g a ≠ x) → (∀ a, g a ≠ y) → rename (Equiv.swap x y) (U j) = U j ∧
        ∀ f, c j (rename (Equiv.swap x y) f) = rename (Equiv.swap x y) (c j f)) ∧
      (∀ j, IsWeightedHomogeneous (1 : σ → ℤ) (U j) (e j)) ∧
      (∀ j f m, IsWeightedHomogeneous (1 : σ → ℤ) f m →
        IsWeightedHomogeneous (1 : σ → ℤ) (c j f) (m - e j)) ∧
      ∀ (S : Type) [CommSemiring S] (q : S),
        ∑ j, q ^ e j = ∏ j ∈ Finset.range n, ∑ s ∈ Finset.range (j + 1), q ^ s := by
  classical
  have h := isNilHecke_block (k := k) g
  obtain ⟨ι, _, _, u, v, e, ho, hs, hu, hv, hq⟩ := h.exists_dual_bases (blockPolys g) 1
    ⟨1, by ext; simp, isWeightedHomogeneous_one k _, fun _ _ _ _ => map_one _⟩
    (fun m m' F F' => by
      rintro ⟨p, rfl, hp, hp'⟩ ⟨p', rfl, hq, hq'⟩
      exact ⟨p * p', by ext; simp, hp.mul hq,
        fun x y hx hy => by rw [map_mul, hp' x y hx hy, hq' x y hx hy]⟩)
    (fun a ha => ⟨X (g ⟨a, ha⟩), by ext f; simp [blockDot_apply g ha],
      isWeightedHomogeneous_X k (1 : σ → ℤ) _, fun x y hx hy => by
        rw [rename_X, Equiv.swap_apply_of_ne_of_ne (hx _) (hy _)]⟩) le_rfl
  choose U hU1 hU2 hU3 using hu
  choose V hV1 hV2 hV3 using hv
  change (∀ i j, blockLong g * v i * u j * blockLong g = if i = j then blockLong g else 0) at ho
  change ∑ i, u i * blockLong g * v i = 1 at hs
  let c : ι → Module.End k (MvPolynomial σ k) := fun j =>
    blockLong g * LinearMap.mulLeft k (V j)
  have hc : ∀ j f, c j f = blockLong g (V j * f) := fun j f => rfl
  have hexp : ∀ f, ∑ j, U j * c j f = f := fun f => by
    have := LinearMap.congr_fun hs f
    simpa [hU1, hV1, hc, LinearMap.sum_apply] using this
  have hlong : blockLong g (KLRAlgebra.nilStair (blockDot (k := k) g) n 1) = 1 := by
    have hstair : ∀ f, KLRAlgebra.nilStair (blockDot (k := k) g) n f =
        f * KLRAlgebra.nilStair (blockDot (k := k) g) n 1 := fun f => by
      have := KLRAlgebra.nilStair_eq_prod (blockDot (k := k) g) n h.dot_comm n le_rfl
      have hm : ∀ l : List (Module.End k (MvPolynomial σ k)),
          (∀ F ∈ l, ∀ a b, F (a * b) = a * F b) → ∀ a b, l.prod (a * b) = a * l.prod b := by
        intro l hl
        induction l with
        | nil => simp
        | cons F l ih =>
          intro a b
          rw [List.prod_cons, Module.End.mul_apply, Module.End.mul_apply,
            ih (fun G hG => hl G (List.mem_cons_of_mem _ hG)), hl F List.mem_cons_self]
      rw [this]
      conv_lhs => rw [← mul_one f]
      refine hm _ (fun F hF a b => ?_) _ _
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hF
      have hi' := List.mem_range.1 hi
      induction (n - 1 - i) generalizing b with
      | zero => simp
      | succ d ihd =>
        rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, ihd, blockDot_apply g hi',
          blockDot_apply g hi', mul_left_comm]
    set s := KLRAlgebra.nilStair (blockDot (k := k) g) n 1 with hs1
    have hL : ∀ f, blockLong g s * blockLong g f = blockLong g f := fun f => by
      have := LinearMap.congr_fun
        (h.mul_nilStair_mul_nilLong le_rfl (blockLong g) fun a ha =>
          h.nilLong_mul_cross ha le_rfl) f
      change blockLong g (KLRAlgebra.nilStair (blockDot g) n (blockLong g f)) = _ at this
      rw [hstair, blockLong_mul g (isBlockSymmetric_blockLong g f)] at this
      rw [mul_comm, this]
    calc blockLong g s = blockLong g s * ∑ j, U j * c j 1 := by rw [hexp, mul_one]
      _ = ∑ j, U j * (blockLong g s * blockLong g (V j * 1)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
      _ = 1 := by simp only [hL]; exact hexp 1
  refine ⟨ι, inferInstance, inferInstance, U, e, c, hexp, fun i j => ?_,
    fun j f => isBlockSymmetric_blockLong g _, fun j p f hp => ?_, fun j x y hx hy =>
      ⟨hU3 j x y hx hy,
    fun f => ?_⟩, fun j => ?_, fun j f m hf => ?_, hq⟩
  · have := LinearMap.congr_fun (ho i j) (KLRAlgebra.nilStair (blockDot (k := k) g) n 1)
    rw [hc]
    simp only [Module.End.mul_apply, hU1, hV1, LinearMap.mulLeft_apply, hlong, mul_one] at this
    rw [this]
    split_ifs <;> simp [hlong]
  · rw [hc, hc, ← blockLong_mul g hp, mul_left_comm]
  · rw [hc, hc, ← blockLong_rename_swap g hx hy, map_mul (rename (Equiv.swap x y)), hV3 j x y hx hy]
  · simpa using hU2 j
  · have := isWeightedHomogeneous_blockLong g ((hV2 j).mul hf)
    rwa [show ((n.choose 2 : ℕ) - (e j : ℤ)) * 1 + m - (n.choose 2 : ℕ) = m - e j by ring] at this

end Block

end PositivityRoute

end QuantumGroup
