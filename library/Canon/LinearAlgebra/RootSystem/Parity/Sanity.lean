import Canon.LinearAlgebra.RootSystem.Parity
import Canon.LinearAlgebra.RootSystem.ParityDescent
import Mathlib.Data.ZMod.QuotientRing

noncomputable section

open RootPairing

namespace ParitySanity

/-- The embedding `Bool ↪ ℤ`, `true ↦ a`, `false ↦ -a`. -/
def pmEmb (a : ℤ) (ha : a ≠ 0) : Bool ↪ ℤ :=
  ⟨fun b => bif b then a else -a, by
    intro x y hxy
    cases x <;> cases y <;> first | rfl | (simp only [cond_true, cond_false] at hxy; omega)⟩

lemma pmEmb_apply (a : ℤ) (ha : a ≠ 0) (b : Bool) : pmEmb a ha b = bif b then a else -a := rfl

/-- Rank-one root datum on `ℤ`: roots `±a`, coroots `±c`, pairing `⟨x, y⟩ = x y`. -/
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

lemma rankOne_root (a c : ℤ) (h : a * c = 2) (b : Bool) :
    (rankOne a c h).root b = bif b then a else -a := rfl

lemma rankOne_coroot (a c : ℤ) (h : a * c = 2) (b : Bool) :
    (rankOne a c h).coroot b = bif b then c else -c := rfl

lemma rankOne_pairing (a c : ℤ) (h : a * c = 2) (x y : ℤ) :
    (rankOne a c h).toLinearMap x y = x * y := rfl

/-- The base `{a}` of `rankOne a c h`. -/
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

/-- Of the two roots of `rankOne`, exactly `a` is positive for the base `{a}`. -/
lemma rankOneBase_isPos (a c : ℤ) (h : a * c = 2) :
    (rankOneBase a c h).IsPos true ∧ ¬ (rankOneBase a c h).IsPos false := by
  refine ⟨Base.isPos_of_mem_support (Finset.mem_singleton_self _), ?_⟩
  have hk : (rankOne a c h).root false =
      (rankOne a c h).root true + (-2 : ℤ) • (rankOne a c h).root true := by
    rw [rankOne_root, rankOne_root, cond_false, cond_true, smul_eq_mul]; ring
  rw [Base.isPos_iff, Base.height_add_zsmul _ hk,
    Base.height_one_of_mem_support (Finset.mem_singleton_self _)]
  decide

/-- `SL₂`: roots `±2`, coroots `±1`. -/
abbrev sl2 : RootDatum Bool ℤ ℤ := rankOne 2 1 (by norm_num)

/-- `PGL₂`: roots `±1`, coroots `±2`. -/
abbrev pgl2 : RootDatum Bool ℤ ℤ := rankOne 1 2 (by norm_num)

/-- The base of `SL₂`. -/
abbrev sl2Base : sl2.Base := rankOneBase 2 1 (by norm_num)

/-- The base of `PGL₂`. -/
abbrev pgl2Base : pgl2.Base := rankOneBase 1 2 (by norm_num)

/-- A rank-one torus: no roots. -/
def torus : RootDatum Empty ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  isPerfPair_toLinearMap := LinearMap.IsPerfPair.of_bijective _
    ⟨fun x y hxy => by simpa using LinearMap.congr_fun hxy 1, fun f => ⟨f 1, by ext; simp⟩⟩
  root := ⟨Empty.elim, fun a => a.elim⟩
  coroot := ⟨Empty.elim, fun a => a.elim⟩
  root_coroot_two i := i.elim
  reflectionPerm i := i.elim
  reflectionPerm_root i := i.elim
  reflectionPerm_coroot i := i.elim

/-- The empty base of the torus. -/
def torusBase : torus.Base where
  support := ∅
  linearIndepOn_root := by rw [Finset.coe_empty]; exact linearIndepOn_empty _ _
  linearIndepOn_coroot := by rw [Finset.coe_empty]; exact linearIndepOn_empty _ _
  root_mem_or_neg_mem i := i.elim
  coroot_mem_or_neg_mem i := i.elim

/-- The lattice `ℤ²`. -/
abbrev V := Fin 2 → ℤ

/-- The standard pairing `⟨v, c⟩ = v₀c₀ + v₁c₁` on `ℤ²`. -/
def pair (v c : V) : ℤ := v 0 * c 0 + v 1 * c 1

/-- `c ∈ ℤ²` seen as the functional `v ↦ ⟨v, c⟩`. -/
def dual : V →ₗ[ℤ] Module.Dual ℤ V :=
  LinearMap.mk₂ ℤ (fun c v => pair v c) (by intros; simp only [pair, Pi.add_apply]; ring)
    (by intros; simp only [pair, Pi.smul_apply, smul_eq_mul]; ring)
    (by intros; simp only [pair, Pi.add_apply]; ring)
    (by intros; simp only [pair, Pi.smul_apply, smul_eq_mul]; ring)

lemma dual_apply (c v : V) : dual c v = pair v c := rfl

/-- The roots of `B₂`. -/
def rootB2 : Fin 8 → V :=
  ![![1, -1], ![0, 1], ![1, 0], ![1, 1], ![-1, 1], ![0, -1], ![-1, 0], ![-1, -1]]

/-- The coroots of `B₂`. -/
def corootB2 : Fin 8 → V :=
  ![![1, -1], ![0, 2], ![2, 0], ![1, 1], ![-1, 1], ![0, -2], ![-2, 0], ![-1, -1]]

/-- The reflection permutations of `B₂`: `reflB2 i j` indexes `s_{α_i}(α_j)`. -/
def reflB2 : Fin 8 → Fin 8 → Fin 8 :=
  ![![4, 2, 1, 3, 0, 6, 5, 7], ![3, 5, 2, 0, 7, 1, 6, 4], ![7, 1, 6, 4, 3, 5, 2, 0],
    ![0, 6, 5, 7, 4, 2, 1, 3], ![4, 2, 1, 3, 0, 6, 5, 7], ![3, 5, 2, 0, 7, 1, 6, 4],
    ![7, 1, 6, 4, 3, 5, 2, 0], ![0, 6, 5, 7, 4, 2, 1, 3]]

/-- The root datum of type `B₂` on `ℤ²` (the group `SO(5)`). -/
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

lemma B2_root_apply (i : Fin 8) : B2.root i = rootB2 i := rfl

lemma B2_coroot_apply (i : Fin 8) : B2.coroot i = dual (corootB2 i) := rfl

/-- The cone `ℕα₁ + ℕα₂ = {v | 0 ≤ v₀, 0 ≤ v₀ + v₁}`. -/
def coneB2 : AddSubmonoid V where
  carrier := {v | 0 ≤ v 0 ∧ 0 ≤ v 0 + v 1}
  add_mem' := by
    rintro a b ⟨ha0, ha1⟩ ⟨hb0, hb1⟩
    show 0 ≤ (a + b) 0 ∧ 0 ≤ (a + b) 0 + (a + b) 1
    simp only [Pi.add_apply]
    exact ⟨by omega, by omega⟩
  zero_mem' := by simp

/-- The base `{α₁, α₂} = {e₁ - e₂, e₂}` of `B₂`. -/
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

/-- The height of a root of `B₂` from its coefficients on `α₁, α₂`. -/
lemma height_bB2 (i : Fin 8) (x y : ℤ) (h : rootB2 i = x • rootB2 0 + y • rootB2 1) :
    bB2.height i = x + y := by
  have hs : bB2.support = {0, 1} := rfl
  rw [Base.height_eq_sum (f := ![x, y, 0, 0, 0, 0, 0, 0]) (by
    rw [hs, Finset.sum_pair (by decide)]; exact h), hs, Finset.sum_pair (by decide)]
  rfl

/-- The positive roots of `B₂` are those indexed `0, 1, 2, 3`. -/
lemma isPos_bB2 : (bB2.IsPos 0 ∧ bB2.IsPos 1 ∧ bB2.IsPos 2 ∧ bB2.IsPos 3) ∧
    (¬ bB2.IsPos 4 ∧ ¬ bB2.IsPos 5 ∧ ¬ bB2.IsPos 6 ∧ ¬ bB2.IsPos 7) := by
  simp only [Base.isPos_iff, height_bB2 0 1 0 (by decide), height_bB2 1 0 1 (by decide),
    height_bB2 2 1 1 (by decide), height_bB2 3 1 2 (by decide), height_bB2 4 (-1) 0 (by decide),
    height_bB2 5 0 (-1) (by decide), height_bB2 6 (-1) (-1) (by decide),
    height_bB2 7 (-1) (-2) (by decide)]
  decide

/-- The coroots `±2` of `PGL₂` are even. -/
lemma corootSpan_pgl2_le :
    pgl2.corootSpan ℤ ≤ LinearMap.ker (Int.castAddHom (ZMod 2)).toIntLinearMap := by
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, AddMonoidHom.coe_toIntLinearMap, rankOne_coroot]
  cases i <;> decide

/-- `π₁(PGL₂) = X_*(T)/ℤα^∨ = ℤ/2ℤ` is nontrivial (`Gr_{PGL₂}` has two components).
Would fail if the quotient were by all of `X_*(T)` or were trivial. Catalogue:
qt-con-cocharacters-modulo-coroots. -/
theorem nontrivial_dualCenterCharacters_pgl2 : Nontrivial pgl2.DualCenterCharacters := by
  rw [Submodule.Quotient.nontrivial_iff]
  intro htop
  have h1 := corootSpan_pgl2_le (htop ▸ Submodule.mem_top : (1 : ℤ) ∈ pgl2.corootSpan ℤ)
  rw [LinearMap.mem_ker, AddMonoidHom.coe_toIntLinearMap] at h1
  exact absurd h1 (by decide)

/-- `π₁(SL₂) = 0` (`Gr_{SL₂}` is connected): the coroot `1` spans `X_*(T) = ℤ`.
Would fail if the carrier recorded the cocharacters themselves. Catalogue:
qt-con-cocharacters-modulo-coroots. -/
theorem subsingleton_dualCenterCharacters_sl2 : Subsingleton sl2.DualCenterCharacters := by
  rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]
  intro x _
  have hx : x = x • sl2.coroot true := by rw [rankOne_coroot, smul_eq_mul]; simp
  rw [hx]
  exact Submodule.smul_mem _ x (Submodule.subset_span ⟨true, rfl⟩)

/-- `π₁(PGL₂) = X_*(T)/ℤα^∨` has exactly two elements, since the coroots `±2` span
`2ℤ ⊆ ℤ` (`Gr_{PGL₂}` has two components). A quotient by a smaller or larger lattice than the
coroot lattice gives another count. -/
theorem card_dualCenterCharacters_pgl2 : Nat.card pgl2.DualCenterCharacters = 2 := by
  have h : pgl2.corootSpan ℤ = Ideal.span {(2 : ℤ)} := by
    apply le_antisymm
    · rw [RootPairing.corootSpan, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [rankOne_coroot]
      cases i
      · exact (Ideal.neg_mem_iff _).2 (Ideal.subset_span rfl)
      · exact Ideal.subset_span rfl
    · rw [Ideal.span_le]
      rintro _ rfl
      exact Submodule.subset_span ⟨true, rfl⟩
  rw [Nat.card_congr (Submodule.quotEquivOfEq _ _ h).toEquiv,
    Nat.card_congr (Int.quotientSpanEquivZMod 2).toEquiv, Nat.card_zmod]
  rfl

/-- The generating cocharacter of `PGL₂` lies in the non-identity component. Would fail
for the zero label. Catalogue: qt-con-cocharacters-modulo-coroots. -/
theorem mkQ_pgl2_one_ne_zero : (pgl2.corootSpan ℤ).mkQ 1 ≠ 0 := by
  rw [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
  intro h1
  replace h1 := corootSpan_pgl2_le h1
  rw [LinearMap.mem_ker, AddMonoidHom.coe_toIntLinearMap] at h1
  exact absurd h1 (by decide)

/-- Degenerate: for a torus (no coroots) the label is injective, `π₁(T) = X_*(T)`. Would fail
for the zero label or a quotient by more than the coroots. Catalogue:
qt-con-cocharacters-modulo-coroots. -/
theorem mkQ_torus_injective : Function.Injective (torus.corootSpan ℤ).mkQ := by
  rw [← LinearMap.ker_eq_bot]
  ext x
  rw [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    RootPairing.corootSpan, Set.range_eq_empty, Submodule.span_empty]

/-- `2ρ = α = 2` for `SL₂` (roots `±2`). Would fail for the sum of all roots (`0`).
Catalogue: qt-con-parity-map-on-coweights. -/
theorem twoRho_sl2 : sl2Base.twoRho = 2 := by
  obtain ⟨hT, hF⟩ := rankOneBase_isPos 2 1 (by norm_num)
  rw [Base.twoRho, Finset.sum_filter, Fintype.sum_bool, if_pos hT, if_neg hF, add_zero]
  rfl

/-- `2ρ = α = 1` for `PGL₂`. Would fail for the sum of all roots (`0`) or of the
negative roots (`-1`). Catalogue: qt-con-parity-map-on-coweights. -/
theorem twoRho_pgl2 : pgl2Base.twoRho = 1 := by
  obtain ⟨hT, hF⟩ := rankOneBase_isPos 1 2 (by norm_num)
  rw [Base.twoRho, Finset.sum_filter, Fintype.sum_bool, if_pos hT, if_neg hF, add_zero]
  rfl

/-- `2ρ = 3α₁ + 4α₂ = (3, 1)` for `B₂`. Would fail for the sum of the simple roots
`(1, 0)`, which agrees with `2ρ` in rank one. Catalogue: qt-con-parity-map-on-coweights. -/
theorem twoRho_B2 : bB2.twoRho = ![3, 1] := by
  obtain ⟨⟨h0, h1, h2, h3⟩, h4, h5, h6, h7⟩ := isPos_bB2
  rw [Base.twoRho, Finset.sum_filter, Fin.sum_univ_eight, if_pos h0, if_pos h1, if_pos h2,
    if_pos h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7]
  simp only [B2_root_apply, add_zero]
  decide

/-- Agreement: `2ρ` of `B₂` is the sum of the roots indexed `0, 1, 2, 3`, filtered from
`Finset.univ`. Would fail for the sum over the simple roots `{0, 1}` only. Catalogue:
qt-con-parity-map-on-coweights. -/
theorem twoRho_B2_eq_sum_filter :
    bB2.twoRho = ∑ i ∈ Finset.univ.filter (fun i : Fin 8 => i.val < 4), B2.root i := by
  rw [twoRho_B2, Finset.sum_filter, Fin.sum_univ_eight]
  simp only [B2_root_apply]
  decide

/-- Degenerate: `2ρ = 0` for a torus. Catalogue: qt-con-parity-map-on-coweights. -/
theorem twoRho_torus : torusBase.twoRho = 0 := by
  rw [Base.twoRho]
  exact Finset.sum_of_isEmpty _

/-- For `PGL₂`, `⟨2ρ, μ⟩ = μ`, so the parity is reduction mod `2`
(`Int.castAddHom`). Would fail for the zero map or for `2ρ = 0`. Catalogue:
qt-con-parity-map-on-coweights. -/
theorem parity_pgl2_eq_castAddHom (μ : ℤ) : pgl2Base.parity μ = Int.castAddHom (ZMod 2) μ := by
  rw [Base.parity, LinearMap.comp_apply, AddMonoidHom.coe_toIntLinearMap, twoRho_pgl2,
    rankOne_pairing, one_mul]

/-- The generating cocharacter of `PGL₂` has odd parity. Would fail for the trivial
parity map. Catalogue: qt-con-parity-map-on-coweights. -/
theorem parity_pgl2_one : pgl2Base.parity 1 = 1 := by
  rw [parity_pgl2_eq_castAddHom]
  decide

/-- For `SL₂` every `⟨2ρ, μ⟩ = 2μ` is even, so the parity is trivial. Would fail for
`⟨α, μ⟩` taken with the halved root `ρ`. Catalogue: qt-con-parity-map-on-coweights. -/
theorem parity_sl2 (μ : ℤ) : sl2Base.parity μ = 0 := by
  rw [Base.parity, LinearMap.comp_apply, AddMonoidHom.coe_toIntLinearMap, twoRho_sl2,
    rankOne_pairing]
  show ((2 * μ : ℤ) : ZMod 2) = 0
  rw [Int.cast_mul, show ((2 : ℤ) : ZMod 2) = 0 by decide, zero_mul]

/-- For `B₂ = SO(5)`, `⟨(3, 1), e₂^*⟩ = 1` is odd. Would fail if the parity paired with
the sum of the simple roots `(1, 0)`. Catalogue: qt-con-parity-map-on-coweights. -/
theorem parity_B2 : bB2.parity (dual ![0, 1]) = 1 := by
  rw [Base.parity, LinearMap.comp_apply, AddMonoidHom.coe_toIntLinearMap, twoRho_B2]
  decide

/-- For every datum with roots `±1` on `ℤ` (`PGL₂`) and base `{1}`, `2ρ = 1`. Would fail
for the sum of all roots (`0`) or of the negative roots (`-1`). Catalogue:
qt-con-parity-map-on-coweights. -/
theorem twoRho_eq_one_of_roots (P : RootDatum Bool ℤ ℤ) (b : P.Base)
    (hr : ∀ i, P.root i = bif i then 1 else -1) (hs : b.support = {true}) : b.twoRho = 1 := by
  have hm : true ∈ b.support := by rw [hs]; exact Finset.mem_singleton_self _
  have hF : ¬ b.IsPos false := by
    have hk : P.root false = P.root true + (-2 : ℤ) • P.root true := by
      rw [hr, hr]; decide
    rw [Base.isPos_iff, Base.height_add_zsmul _ hk, Base.height_one_of_mem_support hm]
    decide
  rw [Base.twoRho, Finset.sum_filter, Fintype.sum_bool, if_pos (Base.isPos_of_mem_support hm),
    if_neg hF, add_zero, hr]
  rfl

/-- For every datum with roots `±1` on `ℤ` and pairing `⟨x, y⟩ = x y` (`PGL₂`) with
base `{1}`, the cocharacter `1` has odd parity. Would fail for the zero parity map.
Catalogue: qt-con-parity-map-on-coweights. -/
theorem parity_one_of_roots (P : RootDatum Bool ℤ ℤ) (b : P.Base)
    (hr : ∀ i, P.root i = bif i then 1 else -1) (hs : b.support = {true})
    (hp : ∀ x y : ℤ, P.toLinearMap x y = x * y) : b.parity 1 = 1 := by
  rw [Base.parity, LinearMap.comp_apply, AddMonoidHom.coe_toIntLinearMap,
    twoRho_eq_one_of_roots P b hr hs, hp]
  decide

/-- For every datum with the roots of `A₂` on `ℤ²` (coordinates on `α₁, α₂`) and base
`{α₁, α₂}`, `2ρ = 2α₁ + 2α₂ = (2, 2)`. Would fail for the sum of the simple roots (which gives
`(1, 1)`), which agrees with `2ρ` in rank one. Catalogue: qt-con-parity-map-on-coweights. -/
theorem twoRho_eq_of_rootsA2 (P : RootDatum (Fin 6) (Fin 2 → ℤ) (Fin 2 → ℤ)) (b : P.Base)
    (hr : ∀ i, P.root i = ![![1, 0], ![0, 1], ![1, 1], ![-1, 0], ![0, -1], ![-1, -1]] i)
    (hs : b.support = {0, 1}) : b.twoRho = ![2, 2] := by
  have hh (i : Fin 6) (x y : ℤ) (h : P.root i = x • P.root 0 + y • P.root 1) :
      b.height i = x + y := by
    rw [Base.height_eq_sum (f := ![x, y, 0, 0, 0, 0]) (by
      rw [hs, Finset.sum_pair (by decide)]; exact h), hs, Finset.sum_pair (by decide)]
    rfl
  have hpos : (b.IsPos 0 ∧ b.IsPos 1 ∧ b.IsPos 2) ∧
      (¬ b.IsPos 3 ∧ ¬ b.IsPos 4 ∧ ¬ b.IsPos 5) := by
    simp only [Base.isPos_iff, hh 0 1 0 (by simp only [hr]; decide),
      hh 1 0 1 (by simp only [hr]; decide), hh 2 1 1 (by simp only [hr]; decide),
      hh 3 (-1) 0 (by simp only [hr]; decide), hh 4 0 (-1) (by simp only [hr]; decide),
      hh 5 (-1) (-1) (by simp only [hr]; decide)]
    decide
  obtain ⟨⟨h0, h1, h2⟩, h3, h4, h5⟩ := hpos
  rw [Base.twoRho, Finset.sum_filter, Fin.sum_univ_six, if_pos h0, if_pos h1, if_pos h2,
    if_neg h3, if_neg h4, if_neg h5]
  simp only [hr, add_zero]
  decide

/-- For every datum with the roots of `A₂` on `ℤ²`, the standard pairing and base
`{α₁, α₂}`, `⟨2ρ, ω₁^∨⟩ = 2` is even. Would fail if the parity paired with the sum of the
simple roots (`⟨α₁ + α₂, ω₁^∨⟩ = 1`). Catalogue: qt-con-parity-map-on-coweights. -/
theorem parity_eq_zero_of_rootsA2 (P : RootDatum (Fin 6) (Fin 2 → ℤ) (Fin 2 → ℤ)) (b : P.Base)
    (hr : ∀ i, P.root i = ![![1, 0], ![0, 1], ![1, 1], ![-1, 0], ![0, -1], ![-1, -1]] i)
    (hs : b.support = {0, 1})
    (hp : ∀ x y : Fin 2 → ℤ, P.toLinearMap x y = x 0 * y 0 + x 1 * y 1) :
    b.parity ![1, 0] = 0 := by
  rw [Base.parity, LinearMap.comp_apply, AddMonoidHom.coe_toIntLinearMap,
    twoRho_eq_of_rootsA2 P b hr hs, hp]
  decide

/-- Property: in every reduced root datum with a base, `⟨2ρ, α^∨⟩ = 2` for every simple root
`α`: the reflection in `α` permutes the other positive roots. Would fail for the sum of the
simple roots in place of `2ρ` (for `B₂` the long simple coroot then pairs to `1`). Catalogue:
qt-con-parity-map-on-coweights. -/
theorem toLinearMap_twoRho_coroot_of_mem_support {ι M N : Type*} [Fintype ι] [AddCommGroup M]
    [AddCommGroup N] {P : RootDatum ι M N} [P.IsReduced] (b : P.Base) {j : ι}
    (hj : j ∈ b.support) : P.toLinearMap b.twoRho (P.coroot j) = 2 :=
  b.toLinearMap_twoRho_coroot_of_mem_support hj

/-- Property: in every reduced root datum with a base, the parity map sends every coroot to
`0`, since `⟨2ρ, β^∨⟩` is even for every root `β`. Catalogue: qt-con-parity-map-on-coweights. -/
theorem parity_coroot {ι M N : Type*} [Fintype ι] [AddCommGroup M] [AddCommGroup N]
    {P : RootDatum ι M N} [P.IsReduced] (b : P.Base) (i : ι) : b.parity (P.coroot i) = 0 :=
  b.corootSpan_le_ker_parity (Submodule.subset_span (Set.mem_range_self i))

/-- Characterisation: in every reduced root datum with a base, the parity map factors through
`X_*(T) → π₁(G)` in exactly one way. The factor is the parity map on `π₁(G) = π₀(Gr_G)`, the
second map of the passage. Catalogue: qt-con-parity-map-on-coweights. -/
theorem existsUnique_parity_eq_comp_mkQ {ι M N : Type*} [Fintype ι] [AddCommGroup M]
    [AddCommGroup N] {P : RootDatum ι M N} [P.IsReduced] (b : P.Base) :
    ∃! f : P.DualCenterCharacters →ₗ[ℤ] ZMod 2, b.parity = f ∘ₗ (P.corootSpan ℤ).mkQ :=
  ⟨b.componentParity, b.parity_eq_componentParity_comp, fun _ hf =>
    b.eq_componentParity_of_comp fun μ => (LinearMap.congr_fun hf μ).symm⟩

end ParitySanity
