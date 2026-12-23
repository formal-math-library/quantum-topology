import Canon.LinearAlgebra.RootSystem.ParityDescent

noncomputable section

namespace ParityDescentSanity

open RootPairing

/-- The embedding `Bool ↪ ℤ`, `true ↦ a`, `false ↦ -a`.

See more: zhu-intro-affine-grassmannians, (2.1.10), pdf p. 26.
Catalogue: qt-con-parity-map-on-coweights. -/
def pmEmb (a : ℤ) (ha : a ≠ 0) : Bool ↪ ℤ :=
  ⟨fun b => bif b then a else -a, by
    intro x y hxy
    cases x <;> cases y <;> first | rfl | (simp only [cond_true, cond_false] at hxy; omega)⟩

/-- The values of `pmEmb`.

See more: zhu-intro-affine-grassmannians, (2.1.10), pdf p. 26.
Catalogue: qt-con-parity-map-on-coweights. -/
lemma pmEmb_apply (a : ℤ) (ha : a ≠ 0) (b : Bool) : pmEmb a ha b = bif b then a else -a := rfl

/-- Rank-one root datum on `ℤ`: roots `±a`, coroots `±c`, pairing `⟨x, y⟩ = x y`.

See more: zhu-intro-affine-grassmannians, (2.1.10), pdf p. 26.
Catalogue: qt-con-parity-map-on-coweights. -/
def rankOne (a c : ℤ) (h : a * c = 2) : RootPairing Bool ℤ ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  isPerfPair_toLinearMap := LinearMap.IsPerfPair.of_bijective _
    ⟨fun x y hxy => by simpa using LinearMap.congr_fun hxy 1, fun f => ⟨f 1, by ext; simp⟩⟩
  root := pmEmb a (by rintro rfl; simp at h)
  coroot := pmEmb c (by rintro rfl; simp at h)
  root_coroot_two i := by
    cases i <;> simp only [pmEmb_apply, cond_true, cond_false, LinearMap.mul_apply',
      neg_mul_neg, h]
  reflectionPerm _ := Equiv.swap true false
  reflectionPerm_root i j := by
    cases i <;> cases j <;> simp only [pmEmb_apply, cond_true, cond_false,
      LinearMap.mul_apply', smul_eq_mul, Equiv.swap_apply_left, Equiv.swap_apply_right] <;>
      first | linear_combination a * h | linear_combination (-a) * h
  reflectionPerm_coroot i j := by
    cases i <;> cases j <;> simp only [pmEmb_apply, cond_true, cond_false,
      LinearMap.mul_apply', smul_eq_mul, Equiv.swap_apply_left, Equiv.swap_apply_right] <;>
      first | linear_combination c * h | linear_combination (-c) * h

/-- The roots of `rankOne`.

See more: zhu-intro-affine-grassmannians, (2.1.10), pdf p. 26.
Catalogue: qt-con-parity-map-on-coweights. -/
lemma rankOne_root (a c : ℤ) (h : a * c = 2) (b : Bool) :
    (rankOne a c h).root b = bif b then a else -a := rfl

/-- The coroots of `rankOne`.

See more: zhu-intro-affine-grassmannians, (2.1.10), pdf p. 26.
Catalogue: qt-con-parity-map-on-coweights. -/
lemma rankOne_coroot (a c : ℤ) (h : a * c = 2) (b : Bool) :
    (rankOne a c h).coroot b = bif b then c else -c := rfl

/-- The pairing of `rankOne`.

See more: zhu-intro-affine-grassmannians, (2.1.10), pdf p. 26.
Catalogue: qt-con-parity-map-on-coweights. -/
lemma rankOne_pairing (a c : ℤ) (h : a * c = 2) (x y : ℤ) :
    (rankOne a c h).toLinearMap x y = x * y := rfl

/-- The base `{a}` of `rankOne a c h`.

See more: zhu-intro-affine-grassmannians, (2.1.10), pdf p. 26.
Catalogue: qt-con-parity-map-on-coweights. -/
def rankOneBase (a c : ℤ) (h : a * c = 2) : (rankOne a c h).Base where
  support := {true}
  linearIndepOn_root := by
    rw [Finset.coe_singleton]; exact LinearIndepOn.singleton ((rankOne a c h).ne_zero true)
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton]; exact LinearIndepOn.singleton ((rankOne a c h).ne_zero' true)
  root_mem_or_neg_mem i := by
    rw [Finset.coe_singleton, Set.image_singleton]
    cases i
    · right; rw [rankOne_root, rankOne_root, cond_false, cond_true, neg_neg]
      exact AddSubmonoid.subset_closure rfl
    · left; exact AddSubmonoid.subset_closure rfl
  coroot_mem_or_neg_mem i := by
    rw [Finset.coe_singleton, Set.image_singleton]
    cases i
    · right; rw [rankOne_coroot, rankOne_coroot, cond_false, cond_true, neg_neg]
      exact AddSubmonoid.subset_closure rfl
    · left; exact AddSubmonoid.subset_closure rfl

/-- Of the two roots of `rankOne`, exactly `a` is positive for the base `{a}`.

See more: zhu-intro-affine-grassmannians, (2.1.10), pdf p. 26.
Catalogue: qt-con-parity-map-on-coweights. -/
lemma rankOneBase_isPos (a c : ℤ) (h : a * c = 2) :
    (rankOneBase a c h).IsPos true ∧ ¬ (rankOneBase a c h).IsPos false := by
  refine ⟨Base.isPos_of_mem_support (Finset.mem_singleton_self _), ?_⟩
  have hk : (rankOne a c h).root false =
      (rankOne a c h).root true + (-2 : ℤ) • (rankOne a c h).root true := by
    rw [rankOne_root, rankOne_root, cond_false, cond_true, smul_eq_mul]; ring
  rw [Base.isPos_iff, Base.height_add_zsmul _ hk,
    Base.height_one_of_mem_support (Finset.mem_singleton_self _)]
  decide

/-- Every `rankOne` datum is reduced: its only roots are `±a`.

See more: zhu-intro-affine-grassmannians, (2.1.10), pdf p. 26.
Catalogue: qt-con-parity-map-on-coweights. -/
instance (a c : ℤ) (h : a * c = 2) : (rankOne a c h).IsReduced :=
  ⟨fun i j _ => by cases i <;> cases j <;> simp [rankOne_root]⟩

/-- `SL₂`: roots `±2`, coroots `±1`.

See more: zhu-intro-affine-grassmannians, (2.1.10), pdf p. 26.
Catalogue: qt-con-parity-map-on-coweights. -/
abbrev sl2 : RootDatum Bool ℤ ℤ := rankOne 2 1 (by norm_num)

/-- `PGL₂`: roots `±1`, coroots `±2`.

See more: zhu-intro-affine-grassmannians, (2.1.10), pdf p. 26.
Catalogue: qt-con-parity-map-on-coweights. -/
abbrev pgl2 : RootDatum Bool ℤ ℤ := rankOne 1 2 (by norm_num)

/-- The base of `SL₂`.

See more: zhu-intro-affine-grassmannians, (2.1.10), pdf p. 26.
Catalogue: qt-con-parity-map-on-coweights. -/
abbrev sl2Base : sl2.Base := rankOneBase 2 1 (by norm_num)

/-- The base of `PGL₂`.

See more: zhu-intro-affine-grassmannians, (2.1.10), pdf p. 26.
Catalogue: qt-con-parity-map-on-coweights. -/
abbrev pgl2Base : pgl2.Base := rankOneBase 1 2 (by norm_num)

/-- The lattice `ℤ²`.

See more: zhu-intro-affine-grassmannians, (2.1.10), pdf p. 26.
Catalogue: qt-con-parity-map-on-coweights. -/
abbrev V := Fin 2 → ℤ

/-- The standard pairing `⟨v, c⟩ = v₀c₀ + v₁c₁` on `ℤ²`.

See more: zhu-intro-affine-grassmannians, (2.1.10), pdf p. 26.
Catalogue: qt-con-parity-map-on-coweights. -/
def pair (v c : V) : ℤ := v 0 * c 0 + v 1 * c 1

/-- `c ∈ ℤ²` seen as the functional `v ↦ ⟨v, c⟩`.

See more: zhu-intro-affine-grassmannians, (2.1.10), pdf p. 26.
Catalogue: qt-con-parity-map-on-coweights. -/
def dual : V →ₗ[ℤ] Module.Dual ℤ V :=
  LinearMap.mk₂ ℤ (fun c v => pair v c) (by intros; simp only [pair, Pi.add_apply]; ring)
    (by intros; simp only [pair, Pi.smul_apply, smul_eq_mul]; ring)
    (by intros; simp only [pair, Pi.add_apply]; ring)
    (by intros; simp only [pair, Pi.smul_apply, smul_eq_mul]; ring)

/-- The values of `dual`.

See more: zhu-intro-affine-grassmannians, (2.1.10), pdf p. 26.
Catalogue: qt-con-parity-map-on-coweights. -/
lemma dual_apply (c v : V) : dual c v = pair v c := rfl

/-- The roots of `B₂`.

See more: zhu-intro-affine-grassmannians, (2.1.10), pdf p. 26.
Catalogue: qt-con-parity-map-on-coweights. -/
def rootB2 : Fin 8 → V :=
  ![![1, -1], ![0, 1], ![1, 0], ![1, 1], ![-1, 1], ![0, -1], ![-1, 0], ![-1, -1]]

/-- The coroots of `B₂`.

See more: zhu-intro-affine-grassmannians, (2.1.10), pdf p. 26.
Catalogue: qt-con-parity-map-on-coweights. -/
def corootB2 : Fin 8 → V :=
  ![![1, -1], ![0, 2], ![2, 0], ![1, 1], ![-1, 1], ![0, -2], ![-2, 0], ![-1, -1]]

/-- The reflection permutations of `B₂`: `reflB2 i j` indexes `s_{α_i}(α_j)`.

See more: zhu-intro-affine-grassmannians, (2.1.10), pdf p. 26.
Catalogue: qt-con-parity-map-on-coweights. -/
def reflB2 : Fin 8 → Fin 8 → Fin 8 :=
  ![![4, 2, 1, 3, 0, 6, 5, 7], ![3, 5, 2, 0, 7, 1, 6, 4], ![7, 1, 6, 4, 3, 5, 2, 0],
    ![0, 6, 5, 7, 4, 2, 1, 3], ![4, 2, 1, 3, 0, 6, 5, 7], ![3, 5, 2, 0, 7, 1, 6, 4],
    ![7, 1, 6, 4, 3, 5, 2, 0], ![0, 6, 5, 7, 4, 2, 1, 3]]

/-- The root datum of type `B₂` on `ℤ²` (the group `SO(5)`).

See more: zhu-intro-affine-grassmannians, (2.1.10), pdf p. 26.
Catalogue: qt-con-parity-map-on-coweights. -/
def B2 : RootDatum (Fin 8) V (Module.Dual ℤ V) where
  toLinearMap := Module.Dual.eval ℤ V
  root := ⟨rootB2, by decide⟩
  coroot := ⟨fun i => dual (corootB2 i), by
    have hd : Function.Injective dual := by
      intro c c' h
      have h0 := LinearMap.congr_fun h ![1, 0]
      have h1 := LinearMap.congr_fun h ![0, 1]
      simp only [dual_apply, pair, Fin.isValue, Matrix.cons_val_zero, one_mul,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, add_zero, zero_add] at h0 h1
      funext k
      revert k
      rw [Fin.forall_fin_two]
      exact ⟨h0, h1⟩
    exact hd.comp (by decide : Function.Injective corootB2)⟩
  root_coroot_two i := by
    change pair (rootB2 i) (corootB2 i) = 2
    revert i
    decide
  reflectionPerm i := Function.Involutive.toPerm (reflB2 i) (by
    have h : ∀ i x, reflB2 i (reflB2 i x) = x := by decide
    exact h i)
  reflectionPerm_root i j := by
    change rootB2 j - pair (rootB2 j) (corootB2 i) • rootB2 i = rootB2 (reflB2 i j)
    revert i j
    decide
  reflectionPerm_coroot i j := by
    change dual (corootB2 j) - pair (rootB2 i) (corootB2 j) • dual (corootB2 i) =
      dual (corootB2 (reflB2 i j))
    rw [← map_smul, ← map_sub]
    congr 1
    revert i j
    decide

/-- The roots of `B2`.

See more: zhu-intro-affine-grassmannians, (2.1.10), pdf p. 26.
Catalogue: qt-con-parity-map-on-coweights. -/
lemma B2_root_apply (i : Fin 8) : B2.root i = rootB2 i := rfl

/-- The coroots of `B2`.

See more: zhu-intro-affine-grassmannians, (2.1.10), pdf p. 26.
Catalogue: qt-con-parity-map-on-coweights. -/
lemma B2_coroot_apply (i : Fin 8) : B2.coroot i = dual (corootB2 i) := rfl

/-- Two vectors of `ℤ²` with nonzero determinant are linearly independent.

See more: zhu-intro-affine-grassmannians, (2.1.10), pdf p. 26.
Catalogue: qt-con-parity-map-on-coweights. -/
lemma linearIndependent_of_det_ne_zero (x y : V) (h : x 0 * y 1 - x 1 * y 0 ≠ 0) :
    LinearIndependent ℤ ![x, y] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h0 := congrFun hst 0
  have h1 := congrFun hst 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h1
  have hs : s * (x 0 * y 1 - x 1 * y 0) = 0 := by linear_combination y 1 * h0 - y 0 * h1
  have ht : t * (x 0 * y 1 - x 1 * y 0) = 0 := by linear_combination x 0 * h1 - x 1 * h0
  exact ⟨(mul_eq_zero.mp hs).resolve_right h, (mul_eq_zero.mp ht).resolve_right h⟩

/-- `B₂` is reduced: two of its roots are either independent or equal up to sign.

See more: zhu-intro-affine-grassmannians, (2.1.10), pdf p. 26.
Catalogue: qt-con-parity-map-on-coweights. -/
instance : B2.IsReduced := by
  refine ⟨fun i j h => ?_⟩
  have key : ∀ i j : Fin 8, rootB2 i 0 * rootB2 j 1 - rootB2 i 1 * rootB2 j 0 ≠ 0 ∨
      rootB2 i = rootB2 j ∨ rootB2 i = -rootB2 j := by decide
  rcases key i j with hd | he
  · exact absurd (linearIndependent_of_det_ne_zero _ _ hd) h
  · exact he

/-- The cone `ℕα₁ + ℕα₂ = {v | 0 ≤ v₀, 0 ≤ v₀ + v₁}`.

See more: zhu-intro-affine-grassmannians, (2.1.10), pdf p. 26.
Catalogue: qt-con-parity-map-on-coweights. -/
def coneB2 : AddSubmonoid V where
  carrier := {v | 0 ≤ v 0 ∧ 0 ≤ v 0 + v 1}
  add_mem' := by
    rintro a b ⟨ha0, ha1⟩ ⟨hb0, hb1⟩
    show 0 ≤ (a + b) 0 ∧ 0 ≤ (a + b) 0 + (a + b) 1
    simp only [Pi.add_apply]
    exact ⟨by omega, by omega⟩
  zero_mem' := by simp

/-- The base `{α₁, α₂} = {e₁ - e₂, e₂}` of `B₂`.

See more: zhu-intro-affine-grassmannians, (2.1.10), pdf p. 26.
Catalogue: qt-con-parity-map-on-coweights. -/
def bB2 : B2.Base where
  support := {0, 1}
  linearIndepOn_root := by
    rw [Finset.coe_insert, Finset.coe_singleton, LinearIndepOn.pair_iff _ (by decide)]
    intro c d h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Fin.isValue, B2_root_apply, rootB2, Int.reduceNeg, Matrix.cons_val_zero,
        Matrix.smul_cons, Int.zsmul_eq_mul, mul_one, mul_neg, Matrix.smul_empty,
        Matrix.cons_val_one, mul_zero, Pi.add_apply, add_zero, Pi.zero_apply,
        Matrix.cons_val_fin_one] at h0 h1
    exact ⟨by omega, by omega⟩
  linearIndepOn_coroot := by
    rw [Finset.coe_insert, Finset.coe_singleton, LinearIndepOn.pair_iff _ (by decide)]
    intro c d h
    have h0 := LinearMap.congr_fun h ![1, 0]
    have h1 := LinearMap.congr_fun h ![0, 1]
    simp only [Fin.isValue, B2_coroot_apply, corootB2, Int.reduceNeg, Matrix.cons_val_zero,
        Matrix.cons_val_one, LinearMap.add_apply, LinearMap.smul_apply, dual_apply, pair,
        mul_one, Matrix.cons_val_fin_one, mul_neg, neg_zero, add_zero, Int.zsmul_eq_mul,
        mul_zero, zero_mul, LinearMap.zero_apply, zero_add, one_mul] at h0 h1
    exact ⟨by omega, by omega⟩
  root_mem_or_neg_mem i := by
    have key (v : V) :
        v ∈ AddSubmonoid.closure (B2.root '' {0, 1}) ↔ 0 ≤ v 0 ∧ 0 ≤ v 0 + v 1 := by
      constructor
      · intro hv
        have hle : AddSubmonoid.closure (B2.root '' {0, 1}) ≤ coneB2 := by
          rw [AddSubmonoid.closure_le]
          rintro _ ⟨j, hj, rfl⟩
          rcases hj with rfl | rfl
          · exact (by decide : 0 ≤ rootB2 0 0 ∧ 0 ≤ rootB2 0 0 + rootB2 0 1)
          · exact (by decide : 0 ≤ rootB2 1 0 ∧ 0 ≤ rootB2 1 0 + rootB2 1 1)
        exact hle hv
      · rintro ⟨h0, h1⟩
        have hv : v = (v 0).toNat • B2.root 0 + (v 0 + v 1).toNat • B2.root 1 := by
          funext k
          revert k
          rw [Fin.forall_fin_two]
          simp only [Fin.isValue, B2_root_apply, rootB2, Int.reduceNeg, Matrix.cons_val_zero,
              Matrix.smul_cons, Int.nsmul_eq_mul, Int.toNat_of_nonneg h0, mul_one, mul_neg,
              Matrix.smul_empty, Matrix.cons_val_one, nsmul_zero, Int.toNat_of_nonneg h1,
              Pi.add_apply, add_zero, Matrix.cons_val_fin_one, neg_add_cancel_left, and_self]
        rw [hv]
        exact add_mem (nsmul_mem (AddSubmonoid.subset_closure
          (Set.mem_image_of_mem B2.root (by simp))) _)
          (nsmul_mem (AddSubmonoid.subset_closure (Set.mem_image_of_mem B2.root (by simp))) _)
    rw [Finset.coe_insert, Finset.coe_singleton, key, key, B2_root_apply]
    revert i
    decide
  coroot_mem_or_neg_mem i := by
    have key (c : V) (n m : ℕ) (h : c = n • corootB2 0 + m • corootB2 1) :
        dual c ∈ AddSubmonoid.closure (B2.coroot '' {0, 1}) := by
      rw [h, map_add, map_nsmul, map_nsmul]
      exact add_mem (nsmul_mem (AddSubmonoid.subset_closure
        (Set.mem_image_of_mem B2.coroot (by simp))) _)
        (nsmul_mem (AddSubmonoid.subset_closure (Set.mem_image_of_mem B2.coroot (by simp))) _)
    rw [Finset.coe_insert, Finset.coe_singleton, B2_coroot_apply, ← map_neg]
    fin_cases i
    · exact Or.inl (key _ 1 0 (by decide))
    · exact Or.inl (key _ 0 1 (by decide))
    · exact Or.inl (key _ 2 1 (by decide))
    · exact Or.inl (key _ 1 1 (by decide))
    · exact Or.inr (key _ 1 0 (by decide))
    · exact Or.inr (key _ 0 1 (by decide))
    · exact Or.inr (key _ 2 1 (by decide))
    · exact Or.inr (key _ 1 1 (by decide))

/-- The height of a root of `B₂` from its coefficients on `α₁, α₂`.

See more: zhu-intro-affine-grassmannians, (2.1.10), pdf p. 26.
Catalogue: qt-con-parity-map-on-coweights. -/
lemma height_bB2 (i : Fin 8) (x y : ℤ) (h : rootB2 i = x • rootB2 0 + y • rootB2 1) :
    bB2.height i = x + y := by
  have hs : bB2.support = {0, 1} := rfl
  rw [Base.height_eq_sum (f := ![x, y, 0, 0, 0, 0, 0, 0]) (by
    rw [hs, Finset.sum_pair (by decide)]; exact h), hs, Finset.sum_pair (by decide)]
  rfl

/-- The positive roots of `B₂` are those indexed `0, 1, 2, 3`.

See more: zhu-intro-affine-grassmannians, (2.1.10), pdf p. 26.
Catalogue: qt-con-parity-map-on-coweights. -/
lemma isPos_bB2 : (bB2.IsPos 0 ∧ bB2.IsPos 1 ∧ bB2.IsPos 2 ∧ bB2.IsPos 3) ∧
    (¬ bB2.IsPos 4 ∧ ¬ bB2.IsPos 5 ∧ ¬ bB2.IsPos 6 ∧ ¬ bB2.IsPos 7) := by
  simp only [Base.isPos_iff, height_bB2 0 1 0 (by decide), height_bB2 1 0 1 (by decide),
    height_bB2 2 1 1 (by decide), height_bB2 3 1 2 (by decide), height_bB2 4 (-1) 0 (by decide),
    height_bB2 5 0 (-1) (by decide), height_bB2 6 (-1) (-1) (by decide),
    height_bB2 7 (-1) (-2) (by decide)]
  decide

/-- `2ρ = 3α₁ + 4α₂ = (3, 1)` for `B₂`, computed from the positive roots.

See more: zhu-intro-affine-grassmannians, (2.1.10), pdf p. 26.
Catalogue: qt-con-parity-map-on-coweights. -/
theorem twoRho_B2 : bB2.twoRho = ![3, 1] := by
  obtain ⟨⟨h0, h1, h2, h3⟩, h4, h5, h6, h7⟩ := isPos_bB2
  rw [Base.twoRho, Finset.sum_filter, Fin.sum_univ_eight, if_pos h0, if_pos h1, if_pos h2,
    if_pos h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7]
  simp only [B2_root_apply, add_zero]
  decide

/-- `2ρ = 1` for `PGL₂`.

See more: zhu-intro-affine-grassmannians, (2.1.10), pdf p. 26.
Catalogue: qt-con-parity-map-on-coweights. -/
theorem twoRho_pgl2 : pgl2Base.twoRho = 1 := by
  obtain ⟨hT, hF⟩ := rankOneBase_isPos 1 2 (by norm_num)
  rw [Base.twoRho, Finset.sum_filter, Fintype.sum_bool, if_pos hT, if_neg hF, add_zero]
  rfl

/-- `2ρ = 2` for `SL₂`.

See more: zhu-intro-affine-grassmannians, (2.1.10), pdf p. 26.
Catalogue: qt-con-parity-map-on-coweights. -/
theorem twoRho_sl2 : sl2Base.twoRho = 2 := by
  obtain ⟨hT, hF⟩ := rankOneBase_isPos 2 1 (by norm_num)
  rw [Base.twoRho, Finset.sum_filter, Fintype.sum_bool, if_pos hT, if_neg hF, add_zero]
  rfl

/-- For `B₂`, `⟨2ρ, α₂^∨⟩ = ⟨(3, 1), (0, 2)⟩ = 2`, computed from `2ρ`. The positive roots
other than `α₂` (`α₁`, `e₁`, `e₁ + e₂`) pair to `-2 + 0 + 2 = 0` with `α₂^∨`. Would fail if `2ρ`
were the sum of the simple roots (`⟨(1, 0), (0, 2)⟩ = 0`). Agrees with the general lemma.
See more: zhu-intro-affine-grassmannians, (2.1.10), pdf p. 26.
Catalogue: qt-con-parity-map-on-coweights. -/
theorem pairing_twoRho_B2_simple :
    B2.toLinearMap bB2.twoRho (B2.coroot 1) = 2 ∧
      B2.toLinearMap bB2.twoRho (B2.coroot 0) = 2 := by
  refine ⟨?_, bB2.toLinearMap_twoRho_coroot_of_mem_support (by decide)⟩
  rw [twoRho_B2, B2_coroot_apply]
  decide

/-- A non-simple coroot of `B₂`, `(e₁)^∨ = (2, 0)`, pairs with `2ρ` to `6`: even, but not
`2`. The value `2` is special to simple coroots.
See more: zhu-intro-affine-grassmannians, (2.1.10), pdf p. 26.
Catalogue: qt-con-parity-map-on-coweights. -/
theorem pairing_twoRho_B2_coroot_two : B2.toLinearMap bB2.twoRho (B2.coroot 2) = 6 := by
  rw [twoRho_B2, B2_coroot_apply]
  decide

/-- For `B₂ = SO(5)` (`π₁ = ℤ/2`), the class of `e₂^* = (0, 1)` has component parity
`⟨(3, 1), (0, 1)⟩ = 1 mod 2`. Would fail for the zero map, or if parity paired with the sum of
the simple roots `(1, 0)`.
See more: zhu-intro-affine-grassmannians, (2.1.10), pdf p. 26.
Catalogue: qt-con-parity-map-on-coweights. -/
theorem componentParity_B2_e2 : bB2.componentParity ((B2.corootSpan ℤ).mkQ (dual ![0, 1])) = 1 := by
  rw [Base.componentParity_mkQ, Base.parity, LinearMap.comp_apply,
    AddMonoidHom.coe_toIntLinearMap, twoRho_B2]
  decide

/-- For `B₂`, the class of `e₁^* + e₂^* = (1, 1)`, a coroot, has component parity `0`
(`⟨(3, 1), (1, 1)⟩ = 4`), while `e₁^* = (1, 0)` has parity `3 mod 2 = 1`: the map separates the
two components. Would fail if the map sent every class to `1` or if it read `⟨ρ, μ⟩`.
See more: zhu-intro-affine-grassmannians, (2.1.10), pdf p. 26.
Catalogue: qt-con-parity-map-on-coweights. -/
theorem componentParity_B2_values :
    bB2.componentParity ((B2.corootSpan ℤ).mkQ (dual ![1, 1])) = 0 ∧
      bB2.componentParity ((B2.corootSpan ℤ).mkQ (dual ![1, 0])) = 1 := by
  simp only [Base.componentParity_mkQ, Base.parity, LinearMap.comp_apply,
    AddMonoidHom.coe_toIntLinearMap, twoRho_B2]
  decide

/-- The map on `π₁(SO(5))` is not zero.
See more: zhu-intro-affine-grassmannians, (2.1.10), pdf p. 26.
Catalogue: qt-con-parity-map-on-coweights. -/
theorem componentParity_B2_ne_zero : bB2.componentParity ≠ 0 := by
  intro h
  have := componentParity_B2_e2
  rw [h, LinearMap.zero_apply] at this
  exact absurd this (by decide)

/-- `π₁(PGL₂) = ℤ/2 → ℤ/2` sends the class of the generator `1` to `1`.
See more: zhu-intro-affine-grassmannians, (2.1.10), pdf p. 26.
Catalogue: qt-con-parity-map-on-coweights. -/
theorem componentParity_pgl2_one : pgl2Base.componentParity ((pgl2.corootSpan ℤ).mkQ 1) = 1 := by
  rw [Base.componentParity_mkQ, Base.parity, LinearMap.comp_apply,
    AddMonoidHom.coe_toIntLinearMap, twoRho_pgl2, rankOne_pairing]
  decide

/-- Degenerate: `SL₂` is simply connected (`2ρ = 2`), so the map on `π₁(SL₂) = 0` vanishes.
See more: zhu-intro-affine-grassmannians, (2.1.10), pdf p. 26.
Catalogue: qt-con-parity-map-on-coweights. -/
theorem componentParity_sl2 (x : sl2.DualCenterCharacters) : sl2Base.componentParity x = 0 := by
  obtain ⟨μ, rfl⟩ := Submodule.mkQ_surjective _ x
  show sl2Base.componentParity ((sl2.corootSpan ℤ).mkQ μ) = 0
  rw [Base.componentParity_mkQ, Base.parity, LinearMap.comp_apply,
    AddMonoidHom.coe_toIntLinearMap, twoRho_sl2, rankOne_pairing]
  show ((2 * μ : ℤ) : ZMod 2) = 0
  rw [Int.cast_mul, show ((2 : ℤ) : ZMod 2) = 0 by decide, zero_mul]

/-- Non-example: on `π₁(PGL₂)` the zero map does not pull back to the parity map, so the
factorisation is not met by every map.
See more: zhu-intro-affine-grassmannians, (2.1.10), pdf p. 26.
Catalogue: qt-con-parity-map-on-coweights. -/
theorem zero_not_factorisation_pgl2 :
    ¬ ∀ μ, (0 : pgl2.DualCenterCharacters →ₗ[ℤ] ZMod 2) ((pgl2.corootSpan ℤ).mkQ μ) =
      pgl2Base.parity μ := by
  intro h
  have h1 := h 1
  rw [LinearMap.zero_apply, ← Base.componentParity_mkQ, componentParity_pgl2_one]
    at h1
  exact absurd h1 (by decide)

end ParityDescentSanity
