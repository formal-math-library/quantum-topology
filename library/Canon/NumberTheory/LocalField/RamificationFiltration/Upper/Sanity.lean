import Canon.NumberTheory.LocalField.RamificationFiltration.Upper
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.FieldTheory.KummerExtension

open Set MeasureTheory
open scoped Valued

namespace Ideal

variable {B : Type*} [CommRing B] {G : Type*} [Group G] [MulSemiringAction G B] (P : Ideal B)

/-- `G_u = G_0` (the inertia group) for `-1 < u ≤ 0`. -/
private theorem lowerRamificationGroup_of_mem_Ioc {u : ℝ} (hu : u ∈ Ioc (-1 : ℝ) 0) :
    lowerRamificationGroup G P u = ramificationGroup G P 0 := by
  have h : ⌈u⌉ = 0 := Int.ceil_eq_iff.2 ⟨by simpa using hu.1, by simpa using hu.2⟩
  rw [lowerRamificationGroup, h]

/-- Degenerate case: `G_u = G` for `u ≤ -1`. -/
private theorem lowerRamificationGroup_of_le_neg_one {u : ℝ} (hu : u ≤ -1) :
    lowerRamificationGroup G P u = ⊤ := by
  have h : (⌈u⌉ + 1).toNat = 0 := by
    have : ⌈u⌉ ≤ -1 := Int.ceil_le.2 (by exact_mod_cast hu)
    omega
  rw [eq_top_iff]
  intro σ _
  show ∀ x : B, σ • x - x ∈ P ^ (⌈u⌉ + 1).toNat
  intro x
  rw [h, pow_zero, Ideal.one_eq_top]
  exact Submodule.mem_top

section Herbrand

variable [Finite G]

omit [Finite G] in
/-- The integer-indexed ramification groups decrease. -/
private theorem ramificationGroup_antitone : Antitone (ramificationGroup G P) := by
  intro i j hij σ hσ
  rw [ramificationGroup, AddSubgroup.mem_inertia] at hσ ⊢
  intro x
  exact Ideal.pow_le_pow_right (Int.toNat_le_toNat (by omega)) (hσ x)

/-- The integrand `t ↦ |G_t| / |G_0|` of `φ` is antitone. -/
private theorem herbrandIntegrand_antitone : Antitone fun t : ℝ =>
    (Nat.card (lowerRamificationGroup G P t) : ℝ) / Nat.card (ramificationGroup G P 0) := by
  intro s t hst
  show (Nat.card (ramificationGroup G P ⌈t⌉) : ℝ) / _ ≤
    (Nat.card (ramificationGroup G P ⌈s⌉) : ℝ) / _
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Subgroup.card_le_of_le (ramificationGroup_antitone (G := G) P (Int.ceil_mono hst))

/-- Characterisation: on an interval `(a, c]` where `G_t = H`, `φ` has slope
`|H| / |G_0|`. -/
private theorem herbrandFun_eq_add {a c : ℝ} (hac : a ≤ c) (H : Subgroup G)
    (hH : ∀ t ∈ Ioc a c, lowerRamificationGroup G P t = H) :
    herbrandFun G P c = herbrandFun G P a +
      (c - a) * ((Nat.card H : ℝ) / Nat.card (ramificationGroup G P 0)) := by
  have hi : ∀ x y : ℝ, IntervalIntegrable (fun t : ℝ =>
      (Nat.card (lowerRamificationGroup G P t) : ℝ) / Nat.card (ramificationGroup G P 0))
      volume x y := fun _ _ => (herbrandIntegrand_antitone P).intervalIntegrable
  rw [herbrandFun, herbrandFun,
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a c),
    intervalIntegral.integral_of_le hac,
    setIntegral_congr_fun measurableSet_Ioc
      (g := fun _ => (Nat.card H : ℝ) / Nat.card (ramificationGroup G P 0))
      (fun t ht => by simp only [hH t ht]),
    setIntegral_const, Real.volume_real_Ioc_of_le hac, smul_eq_mul]

/-- Characterisation: `φ(u) = u` on `[-1, 0]`. -/
private theorem herbrandFun_of_mem_Icc {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 0) :
    herbrandFun G P u = u := by
  have h := herbrandFun_eq_add (G := G) P hu.2 (ramificationGroup G P 0)
    (fun t ht => lowerRamificationGroup_of_mem_Ioc P ⟨by linarith [hu.1, ht.1], ht.2⟩)
  have h0 : herbrandFun G P 0 = 0 := by rw [herbrandFun, intervalIntegral.integral_same]
  have hc : (Nat.card (ramificationGroup G P 0) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.card_pos (α := ramificationGroup G P 0)).ne'
  rw [h0, div_self hc] at h
  linarith

/-- Characterisation: `φ` is strictly increasing. -/
private theorem herbrandFun_strictMono : StrictMono (herbrandFun G P) := by
  intro a b hab
  have hi : ∀ x y : ℝ, IntervalIntegrable (fun t : ℝ =>
      (Nat.card (lowerRamificationGroup G P t) : ℝ) / Nat.card (ramificationGroup G P 0))
      volume x y := fun _ _ => (herbrandIntegrand_antitone P).intervalIntegrable
  have hpos := intervalIntegral.intervalIntegral_pos_of_pos_on (hi a b)
    (fun t _ => div_pos (Nat.cast_pos.2 (Nat.card_pos (α := lowerRamificationGroup G P t)))
      (Nat.cast_pos.2 (Nat.card_pos (α := ramificationGroup G P 0)))) hab
  have hsub := intervalIntegral.integral_interval_sub_left (hi 0 b) (hi 0 a)
  rw [herbrandFun, herbrandFun]
  linarith

/-- Characterisation: `ψ` inverts `φ` on `[-1, ∞)`: `ψ(φ(u)) = u`. -/
private theorem herbrandInv_herbrandFun {u : ℝ} (hu : -1 ≤ u) :
    herbrandInv G P (herbrandFun G P u) = u := by
  rw [herbrandInv]
  refine IsLeast.csInf_eq ⟨⟨hu, le_rfl⟩, fun x hx => ?_⟩
  by_contra h
  linarith [hx.2, herbrandFun_strictMono (G := G) P (not_le.1 h)]

/-- Characterisation: `G^{φ(u)} = G_u` for `u ≥ -1`. -/
private theorem upperRamificationGroup_herbrandFun {u : ℝ} (hu : -1 ≤ u) :
    upperRamificationGroup G P (herbrandFun G P u) = lowerRamificationGroup G P u := by
  rw [upperRamificationGroup, herbrandInv_herbrandFun (G := G) P hu]

/-- Degenerate case: `G^0 = G_0`, the inertia group. -/
private theorem upperRamificationGroup_zero :
    upperRamificationGroup G P 0 = ramificationGroup G P 0 := by
  have h := upperRamificationGroup_herbrandFun (G := G) P (u := 0) (by norm_num)
  rwa [herbrandFun_of_mem_Icc (G := G) P ⟨by norm_num, le_rfl⟩, lowerRamificationGroup_of_mem_Ioc P
    ⟨by norm_num, le_rfl⟩] at h

/-- Degenerate case: `G^v = G` for `v ≤ -1` (so `G^{-1} = G`). -/
private theorem upperRamificationGroup_of_le_neg_one {v : ℝ} (hv : v ≤ -1) :
    upperRamificationGroup G P v = ⊤ := by
  have h : herbrandInv G P v = -1 := by
    refine IsLeast.csInf_eq ⟨⟨le_rfl, ?_⟩, fun u hu => hu.1⟩
    rwa [herbrandFun_of_mem_Icc (G := G) P ⟨le_rfl, by norm_num⟩]
  rw [upperRamificationGroup, h, lowerRamificationGroup_of_le_neg_one P le_rfl]

/-- `v ↦ G^v` is left-continuous: some `v' < v` has `G^w ≤ G^v` for all `w ∈ (v', v]`. -/
private theorem exists_upperRamificationGroup_le (v : ℝ) :
    ∃ v' < v, ∀ w ∈ Ioc v' v, upperRamificationGroup G P w ≤ upperRamificationGroup G P v := by
  by_cases hn : ⌈herbrandInv G P v⌉ ≤ -1
  · refine ⟨v - 1, by linarith, fun w _ => ?_⟩
    show _ ≤ lowerRamificationGroup G P (herbrandInv G P v)
    rw [lowerRamificationGroup_of_le_neg_one P (by exact_mod_cast Int.ceil_le.1 hn)]
    exact le_top
  have hn0 : (-1 : ℝ) ≤ (⌈herbrandInv G P v⌉ : ℝ) - 1 := by
    have : (0 : ℤ) ≤ ⌈herbrandInv G P v⌉ := by omega
    have : (0 : ℝ) ≤ (⌈herbrandInv G P v⌉ : ℝ) := by exact_mod_cast this
    linarith
  have hlt : (⌈herbrandInv G P v⌉ : ℝ) - 1 < herbrandInv G P v := by
    linarith [Int.ceil_lt_add_one (herbrandInv G P v)]
  set w₀ := ((⌈herbrandInv G P v⌉ : ℝ) - 1 + herbrandInv G P v) / 2 with hw₀
  have hbdd : ∀ x : ℝ, BddBelow {u : ℝ | -1 ≤ u ∧ x ≤ herbrandFun G P u} :=
    fun _ => ⟨-1, fun _ hu => hu.1⟩
  refine ⟨herbrandFun G P w₀, not_le.1 fun h => ?_, fun w hw => ?_⟩
  · have := csInf_le (hbdd v) ⟨by linarith, h⟩
    rw [← herbrandInv] at this
    linarith
  · refine ramificationGroup_antitone P (Int.le_ceil_iff.2 ?_)
    rcases Set.eq_empty_or_nonempty {u : ℝ | -1 ≤ u ∧ w ≤ herbrandFun G P u} with he | hne
    · have hv : {u : ℝ | -1 ≤ u ∧ v ≤ herbrandFun G P u} = ∅ :=
        Set.eq_empty_of_subset_empty fun u hu => he ▸ ⟨hu.1, hw.2.trans hu.2⟩
      have hψ : herbrandInv G P v = 0 := by rw [herbrandInv, hv, Real.sInf_empty]
      rw [hψ, Int.ceil_zero, herbrandInv, he, Real.sInf_empty]
      norm_num
    · refine lt_of_lt_of_le (by linarith) (le_csInf hne fun u hu => not_lt.1 fun hu' => ?_)
      linarith [herbrandFun_strictMono (G := G) P hu', hw.1, hu.2]

section Oracle

variable {P} {H : Subgroup G} {c : ℕ}

omit [Finite G] in
/-- In the two-break filtration, `G_t = H` for `0 < t ≤ c`. -/
private theorem lowerRamificationGroup_eq_of_mem_Ioc
    (hG : ∀ i : ℤ, ramificationGroup G P i = if i ≤ 0 then ⊤ else if i ≤ c then H else ⊥)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) c) : lowerRamificationGroup G P t = H := by
  have h1 : 0 < ⌈t⌉ := Int.ceil_pos.2 ht.1
  have h2 : ⌈t⌉ ≤ c := Int.ceil_le.2 (by exact_mod_cast ht.2)
  rw [lowerRamificationGroup, hG, if_neg (by omega), if_pos h2]

omit [Finite G] in
/-- In the two-break filtration, `G_t = 1` for `t > c`. -/
private theorem lowerRamificationGroup_eq_bot_of_lt
    (hG : ∀ i : ℤ, ramificationGroup G P i = if i ≤ 0 then ⊤ else if i ≤ c then H else ⊥)
    {t : ℝ} (ht : (c : ℝ) < t) : lowerRamificationGroup G P t = ⊥ := by
  have h2 : (c : ℤ) < ⌈t⌉ := Int.lt_ceil.2 (by exact_mod_cast ht)
  rw [lowerRamificationGroup, hG, if_neg (by omega), if_neg (by omega)]

omit [Finite G] in
/-- In the two-break filtration, `|G_0| = |G|`. -/
private theorem card_ramificationGroup_zero
    (hG : ∀ i : ℤ, ramificationGroup G P i = if i ≤ 0 then ⊤ else if i ≤ c then H else ⊥) :
    (Nat.card (ramificationGroup G P 0) : ℝ) = Nat.card G := by
  rw [hG 0, if_pos le_rfl, Subgroup.card_top]

/-- Test: `φ(c) = c · |H| / |G|` (slope `|G_1|/|G_0|` on `(0, c]`). -/
private theorem herbrandFun_natCast_of_twoBreaks
    (hG : ∀ i : ℤ, ramificationGroup G P i = if i ≤ 0 then ⊤ else if i ≤ c then H else ⊥) :
    herbrandFun G P c = c * Nat.card H / Nat.card G := by
  have h := herbrandFun_eq_add (G := G) P (Nat.cast_nonneg c) H
    (fun t ht => lowerRamificationGroup_eq_of_mem_Ioc hG ht)
  rw [herbrandFun_of_mem_Icc (G := G) P ⟨by norm_num, le_rfl⟩, card_ramificationGroup_zero hG] at h
  rw [h]
  ring

omit [Finite G] in
/-- Test: the last lower break is `u_G = c`. -/
private theorem lowerRamificationBreak_of_twoBreaks
    (hG : ∀ i : ℤ, ramificationGroup G P i = if i ≤ 0 then ⊤ else if i ≤ c then H else ⊥)
    (hc : 1 ≤ c) (hH : H ≠ ⊥) : lowerRamificationBreak G P = c := by
  have hS : {u : ℝ | 0 ≤ u ∧ ∀ ε > 0, lowerRamificationGroup G P (u + ε) = ⊥} = Ici (c : ℝ) := by
    ext u
    simp only [mem_ofPred_eq, mem_Ici]
    constructor
    · rintro ⟨_, hu⟩
      refine not_lt.1 fun hlt => ?_
      have h := hu (c - u) (by linarith)
      rw [show u + (c - u) = (c : ℝ) by ring,
        lowerRamificationGroup_eq_of_mem_Ioc hG ⟨Nat.cast_pos.2 hc, le_rfl⟩] at h
      exact hH h
    · intro hu
      exact ⟨(Nat.cast_nonneg c).trans hu, fun ε hε => lowerRamificationGroup_eq_bot_of_lt hG
        (by linarith)⟩
  rw [lowerRamificationBreak, hS, csInf_Ici]

/-- Test: the last upper break is `v_G = φ(u_G) = c · |H| / |G|`; it differs from
`u_G = c` as soon as `H ≠ G`. -/
private theorem upperRamificationBreak_of_twoBreaks
    (hG : ∀ i : ℤ, ramificationGroup G P i = if i ≤ 0 then ⊤ else if i ≤ c then H else ⊥)
    (hc : 1 ≤ c) (hH : H ≠ ⊥) : upperRamificationBreak G P = c * Nat.card H / Nat.card G := by
  have hgc : (0 : ℝ) < Nat.card G := Nat.cast_pos.2 (Nat.card_pos (α := G))
  have hφ0 : 0 ≤ herbrandFun G P c := by
    rw [← herbrandFun_of_mem_Icc (G := G) P (u := 0) ⟨by norm_num, le_rfl⟩]
    exact (herbrandFun_strictMono (G := G) P).monotone (Nat.cast_nonneg c)
  have hS : {v : ℝ | 0 ≤ v ∧ ∀ ε > 0, upperRamificationGroup G P (v + ε) = ⊥} =
      Ici (herbrandFun G P c) := by
    ext v
    simp only [mem_ofPred_eq, mem_Ici]
    constructor
    · rintro ⟨_, hv⟩
      refine not_lt.1 fun hlt => ?_
      have h := hv (herbrandFun G P c - v) (by linarith)
      rw [show v + (herbrandFun G P c - v) = herbrandFun G P c by ring,
        upperRamificationGroup_herbrandFun (G := G) P
          (by linarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]),
        lowerRamificationGroup_eq_of_mem_Ioc hG ⟨Nat.cast_pos.2 hc, le_rfl⟩] at h
      exact hH h
    · intro hv
      refine ⟨hφ0.trans hv, fun ε hε => ?_⟩
      set x := v + ε
      have hu := herbrandFun_eq_add (G := G) P (a := c)
        (c := c + Nat.card G * (x - herbrandFun G P c))
        (by nlinarith) ⊥ (fun t ht => lowerRamificationGroup_eq_bot_of_lt hG ht.1)
      rw [card_ramificationGroup_zero hG, Subgroup.card_bot, Nat.cast_one] at hu
      have hx : herbrandFun G P (c + Nat.card G * (x - herbrandFun G P c)) = x := by
        rw [hu]; field_simp; ring
      rw [← hx, upperRamificationGroup_herbrandFun (G := G) P
        (by nlinarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)])]
      exact lowerRamificationGroup_eq_bot_of_lt hG (by nlinarith)
  rw [upperRamificationBreak, hS, csInf_Ici, herbrandFun_natCast_of_twoBreaks hG]

end Oracle

/-- Non-instance: no `v < -1` is a jump (`G^w = G` for all `w ≤ -1`).
Catalogue: nt-def-jump-ramification-filtration. -/
theorem not_isUpperRamificationJump_of_lt_neg_one {v : ℝ} (hv : v < -1) :
    ¬ IsUpperRamificationJump G P v := fun h =>
  h (-1 - v) (by linarith) (by
    rw [upperRamificationGroup_of_le_neg_one P hv.le,
      upperRamificationGroup_of_le_neg_one P (by linarith : v + (-1 - v) ≤ -1)])

/-- If `G ≠ 1`, `G_i = G` for `i ≤ b` and `G_i = 1` for `i > b` (`b ≥ 1`, e.g. `|G| = p`
with break `b`), then `b` is a jump: `G^b = G` and `G^{b+ε} = 1`.
Catalogue: nt-def-jump-ramification-filtration. -/
theorem isUpperRamificationJump_of_singleBreak [Nontrivial G] {b : ℕ}
    (hG : ∀ i : ℤ, ramificationGroup G P i = if i ≤ 0 then ⊤ else if i ≤ b then ⊤ else ⊥)
    (hb : 1 ≤ b) : IsUpperRamificationJump G P b := by
  intro ε hε
  have hgc : (0 : ℝ) < Nat.card G := Nat.cast_pos.2 (Nat.card_pos (α := G))
  have hφb : herbrandFun G P b = b := by
    rw [herbrandFun_natCast_of_twoBreaks hG, Subgroup.card_top, mul_div_assoc,
      div_self hgc.ne', mul_one]
  have hu := herbrandFun_eq_add (G := G) P (a := b) (c := b + Nat.card G * ε)
    (by nlinarith) ⊥ (fun t ht => lowerRamificationGroup_eq_bot_of_lt hG ht.1)
  rw [card_ramificationGroup_zero hG, Subgroup.card_bot, Nat.cast_one, hφb] at hu
  have hx : herbrandFun G P (b + Nat.card G * ε) = b + ε := by
    rw [hu]; field_simp; ring
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  rw [← hx, upperRamificationGroup_herbrandFun (G := G) P (by nlinarith),
    lowerRamificationGroup_eq_bot_of_lt hG (by nlinarith)]
  conv_lhs => rw [← hφb]
  rw [upperRamificationGroup_herbrandFun (G := G) P (by linarith),
    lowerRamificationGroup_eq_of_mem_Ioc hG ⟨Nat.cast_pos.2 hb, le_rfl⟩]
  exact top_ne_bot

end Herbrand

/-- Degenerate case: the trivial group has no jumps.
Catalogue: nt-def-jump-ramification-filtration. -/
theorem not_isUpperRamificationJump_of_subsingleton [Subsingleton G] (v : ℝ) :
    ¬ IsUpperRamificationJump G P v := fun h =>
  h 1 one_pos ((Subgroup.eq_bot_of_subsingleton _).trans (Subgroup.eq_bot_of_subsingleton _).symm)

section Small

variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra O B] {A : Type*} [CommGroup A] [Finite A] [MulSemiringAction A B]

/-- Degenerate case: the trivial group is small (its last break is `0`).
Catalogue: nt-def-small-finite-abelian-p-group-ramification-theoretic-sense. -/
theorem isSmallRamification_of_subsingleton [Subsingleton A] : IsSmallRamification P p O A := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hS : {v : ℝ | 0 ≤ v ∧ ∀ ε > 0, upperRamificationGroup A P (v + ε) = ⊥} = Ici 0 := by
    ext u
    exact ⟨fun h => h.1, fun h => ⟨h, fun _ _ => Subgroup.eq_bot_of_subsingleton _⟩⟩
  refine ⟨fun g => ⟨0, by rw [Subsingleton.elim g 1, one_pow]⟩,
    eq_top_iff.2 fun g _ => by rw [Subsingleton.elim g 1]; exact one_mem _, fun e _ => ?_⟩
  rw [upperRamificationBreak, hS, csInf_Ici]
  exact mul_nonneg (div_nonneg (by linarith) (by linarith)) (Nat.cast_nonneg e)

omit [Fact p.Prime] in
/-- For a totally ramified abelian `p`-group with `G_i = G` (`i ≤ 0`), `H ≠ 1`
(`1 ≤ i ≤ c`), `1` (`i > c`) and `e_K = e`, smallness is `v_A = c·|H|/|A| ≤ p e/(p-1)`, a
condition on the upper break `c·|H|/|A|`, not on the lower break `c`.
Catalogue: nt-def-small-finite-abelian-p-group-ramification-theoretic-sense. -/
theorem isSmallRamification_iff_of_twoBreaks (hp : IsPGroup p A) {H : Subgroup A} {c : ℕ}
    (hG : ∀ i : ℤ, ramificationGroup A P i = if i ≤ 0 then ⊤ else if i ≤ c then H else ⊥)
    (hc : 1 ≤ c) (hH : H ≠ ⊥) {e : ℕ} (he : IsDiscreteValuationRing.absoluteRamificationIdx O = e) :
    IsSmallRamification P p O A ↔
      (c : ℝ) * Nat.card H / Nat.card A ≤ (p : ℝ) / ((p : ℝ) - 1) * e := by
  rw [← upperRamificationBreak_of_twoBreaks hG hc hH]
  refine ⟨fun h => h.2.2 e he, fun h => ⟨hp, by rw [hG 0, if_pos le_rfl], fun e' he' => ?_⟩⟩
  have : e' = e := by exact_mod_cast he'.symm.trans he
  rwa [this]

end Small

end Ideal

namespace InfiniteGalois

variable {A K L : Type*} [CommRing A] [IsLocalRing A] [Field K] [Field L] [Algebra A K]
  [Algebra K L] [Algebra A L] [IsScalarTower A K L]

/-- `G^v = G` for `v ≤ -1`, from each finite level. -/
private theorem upperRamificationGroup_of_le_neg_one' {v : ℝ} (hv : v ≤ -1) :
    upperRamificationGroup A K L v = ⊤ := by
  rw [eq_top_iff]
  intro σ _
  simp only [upperRamificationGroup, Subgroup.mem_iInf, Subgroup.mem_comap]
  intro M _ _
  rw [Ideal.upperRamificationGroup_of_le_neg_one _ hv]
  exact Subgroup.mem_top _

end InfiniteGalois

namespace ZpExtension

variable {p : ℕ} [Fact p.Prime] {K L : Type*} [NormedField K] [NormedField L] [NormedAlgebra K L]
  (A : Type*) [CommRing A] [IsLocalRing A] [Algebra A K] [Algebra A L] [IsScalarTower A K L]
  (E : ZpExtension p K L)

/-- `Γ(n+1) ⊆ Γ(n)`. -/
private theorem galSubgroup_succ_le (n : ℕ) : E.galSubgroup (n + 1) ≤ E.galSubgroup n := by
  intro x hx
  rw [galSubgroup, Subgroup.mem_comap, MonoidHom.mem_range] at hx ⊢
  obtain ⟨y, hy⟩ := hx
  refine ⟨y ^ p, ?_⟩
  change (y ^ p) ^ p ^ n = _
  rw [← pow_mul, ← pow_succ']
  exact hy

/-- Degenerate case: every jump lies in `[-1, ∞)` (`Γ^y = Γ` for `y ≤ -1`).
Catalogue: nt-def-jumps-of-the-ramification-filtration. -/
theorem neg_one_le_ramificationJump (m : ℕ) : -1 ≤ E.ramificationJump A m := by
  by_cases hb : BddAbove
      {y : ℝ | E.galSubgroup m ≤ InfiniteGalois.upperRamificationGroup A K L y}
  · refine le_csSup hb ?_
    show E.galSubgroup m ≤ InfiniteGalois.upperRamificationGroup A K L (-1)
    rw [InfiniteGalois.upperRamificationGroup_of_le_neg_one' le_rfl]
    exact le_top
  · rw [ramificationJump, Real.sSup_of_not_bddAbove hb]
    norm_num

/-- Characterisation: the jumps increase, `y_m ≤ y_{m+1}` (when `y_{m+1}` is finite).
Catalogue: nt-def-jumps-of-the-ramification-filtration. -/
theorem ramificationJump_le_succ (m : ℕ)
    (hb : BddAbove
      {y : ℝ | E.galSubgroup (m + 1) ≤ InfiniteGalois.upperRamificationGroup A K L y}) :
    E.ramificationJump A m ≤ E.ramificationJump A (m + 1) := by
  refine csSup_le_csSup hb ⟨-1, ?_⟩ fun y hy => (galSubgroup_succ_le E m).trans hy
  show E.galSubgroup m ≤ InfiniteGalois.upperRamificationGroup A K L (-1)
  rw [InfiniteGalois.upperRamificationGroup_of_le_neg_one' le_rfl]
  exact le_top

/-- Characterisation: `y_m` bounds every `y` with `p^m Γ ⊆ Γ^y` (when that set is bounded).
Catalogue: nt-def-jumps-of-the-ramification-filtration. -/
theorem le_ramificationJump (m : ℕ) {y : ℝ}
    (hy : E.galSubgroup m ≤ InfiniteGalois.upperRamificationGroup A K L y)
    (hb : BddAbove {y : ℝ | E.galSubgroup m ≤ InfiniteGalois.upperRamificationGroup A K L y}) :
    y ≤ E.ramificationJump A m :=
  le_csSup hb hy

/-- Characterisation: `y_m` is attained, `p^m Γ ⊆ Γ^{y_m}` (when `y_m` is finite), so `y_m` is the
largest `y` with `p^m Γ ⊆ Γ^y`, the right end of the interval where `Γ^y = p^m Γ`.
Catalogue: nt-def-jumps-of-the-ramification-filtration. -/
theorem galSubgroup_le_upperRamificationGroup_ramificationJump (m : ℕ)
    (hb : BddAbove {y : ℝ | E.galSubgroup m ≤ InfiniteGalois.upperRamificationGroup A K L y}) :
    E.galSubgroup m ≤ InfiniteGalois.upperRamificationGroup A K L (E.ramificationJump A m) := by
  have hne : {y : ℝ | E.galSubgroup m ≤ InfiniteGalois.upperRamificationGroup A K L y}.Nonempty :=
    ⟨-1, show E.galSubgroup m ≤ InfiniteGalois.upperRamificationGroup A K L (-1) by
      rw [InfiniteGalois.upperRamificationGroup_of_le_neg_one' le_rfl]
      exact le_top⟩
  intro σ hσ
  simp only [InfiniteGalois.upperRamificationGroup, Subgroup.mem_iInf, Subgroup.mem_comap]
  intro M _ hM
  obtain ⟨v', hv', hle⟩ := Ideal.exists_upperRamificationGroup_le (G := Gal(M/K))
    (((IsLocalRing.maximalIdeal A).map (algebraMap A (integralClosure A M))).radical)
    (E.ramificationJump A m)
  obtain ⟨y, hyS, hvy⟩ := exists_lt_of_lt_csSup hne hv'
  refine hle y ⟨hvy, le_csSup hb hyS⟩ ?_
  have h := hyS hσ
  simp only [InfiniteGalois.upperRamificationGroup, Subgroup.mem_iInf, Subgroup.mem_comap] at h
  exact h M ‹_› hM

end ZpExtension

namespace ZpTower

variable {p : ℕ} [Fact p.Prime] {K L : Type*} [NormedField K] [NormedField L] [NormedAlgebra K L]
  (T : ZpTower p K L)

/-- Characterisation: `[K_n : K_{n₀}] = |Gal(K_n/K_{n₀})| = p^{n-n₀}` for `n ≥ n₀`.
Catalogue: nt-def-totally-ramified-zp-extension-tower-k-n. -/
theorem card_gal {n : ℕ} (h : T.base ≤ n) :
    Nat.card Gal(IntermediateField.extendScalars (T.mono h)/T.layer T.base) = p ^ (n - T.base) := by
  obtain ⟨f⟩ := T.galEquiv n h
  rw [Nat.card_congr (f.toEquiv.trans Multiplicative.toAdd), Nat.card_zmod]

/-- Characterisation: `Gal(K_n/K_{n₀})` maps units of `𝒪_{K_n}` to units (it acts trivially on
the residue field), in the ultrametric case.
Catalogue: nt-def-totally-ramified-zp-extension-tower-k-n. -/
theorem norm_apply_eq_one [IsUltrametricDist L] {n : ℕ} (h : T.base ≤ n)
    (σ : Gal(IntermediateField.extendScalars (T.mono h)/T.layer T.base))
    {x : IntermediateField.extendScalars (T.mono h)} (hx : ‖(x : L)‖ = 1) :
    ‖((σ x : IntermediateField.extendScalars (T.mono h)) : L)‖ = 1 := by
  have hlt := T.totallyRamified n h σ x hx.le
  set y : L := ((σ x : IntermediateField.extendScalars (T.mono h)) : L)
  have h1 : ‖y‖ ≤ max ‖(x : L)‖ ‖y - x‖ :=
    calc ‖y‖ = ‖(x : L) + (y - x)‖ := by congr 1; abel
      _ ≤ max ‖(x : L)‖ ‖y - x‖ := IsUltrametricDist.norm_add_le_max _ _
  have h2 : ‖(x : L)‖ ≤ max ‖y‖ ‖y - x‖ :=
    calc ‖(x : L)‖ = ‖y + -(y - x)‖ := by congr 1; abel
      _ ≤ max ‖y‖ ‖-(y - x)‖ := IsUltrametricDist.norm_add_le_max _ _
      _ = max ‖y‖ ‖y - x‖ := by rw [norm_neg]
  rw [hx] at h1 h2
  refine le_antisymm (h1.trans (max_le le_rfl hlt.le)) (not_lt.1 fun h3 => ?_)
  exact absurd h2 (not_le.2 (max_lt h3 hlt))

/-- Characterisation: every layer lies in the union, `K_n ⊆ K_∞`.
Catalogue: nt-def-totally-ramified-zp-extension-tower-k-n. -/
theorem layer_le_union (n : ℕ) : T.layer n ≤ T.union :=
  le_iSup T.layer n

end ZpTower

/-- Non-instance: `K` has no `ℤ_p`-tower inside itself: every `Gal(K_n/K_{n₀})` is trivial, while
`|Gal(K_{n₀+1}/K_{n₀})| = p`.
Catalogue: nt-def-totally-ramified-zp-extension-tower-k-n. -/
theorem isEmpty_zpTower_self {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] :
    IsEmpty (ZpTower p K K) := by
  refine ⟨fun T => ?_⟩
  have hp := T.card_gal (Nat.le_succ T.base)
  rw [show T.base.succ - T.base = 1 by omega, pow_one] at hp
  have h1 : Nat.card Gal(IntermediateField.extendScalars (T.mono (Nat.le_succ T.base))/
      T.layer T.base) = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun σ τ => ?_⟩, ⟨1⟩⟩
    ext x
    have hmem : (x : K) ∈ T.layer T.base := by
      simpa using (T.layer T.base).algebraMap_mem (x : K)
    have hx : algebraMap (T.layer T.base) _ ⟨(x : K), hmem⟩ = x := Subtype.ext rfl
    rw [← hx, AlgEquiv.commutes, AlgEquiv.commutes]
  exact (Fact.out : p.Prime).one_lt.ne' (hp.symm.trans h1)

namespace PadicAlgCl

variable (ℓ : ℕ) [Fact ℓ.Prime]

local notation "ϖ" => ((fundamentalUniformizer ℓ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ)

/-- `ϖ^{ℓ²-1} = -ℓ`. -/
private theorem fundamentalUniformizer_pow :
    (fundamentalUniformizer ℓ : PadicAlgCl ℓ) ^ (ℓ ^ 2 - 1) = -(ℓ : PadicAlgCl ℓ) := by
  simp only [fundamentalUniformizer, Units.val_mk0]
  exact (IsAlgClosed.exists_pow_nat_eq (-(ℓ : PadicAlgCl ℓ)) (n := ℓ ^ 2 - 1)
    (Nat.sub_pos_of_lt (Nat.one_lt_pow two_ne_zero (Fact.out : ℓ.Prime).one_lt))).choose_spec

/-- `ψ` takes values in `𝔽_{ℓ²}^×`: `ψ(σ)^{ℓ²-1} = 1`.
Catalogue: nt-def-fundamental-character-serre. -/
theorem fundamentalCharacter_pow (σ : inertia ℓ) : fundamentalCharacter ℓ σ ^ (ℓ ^ 2 - 1) = 1 := by
  have hr : fundamentalRatio ℓ σ ^ (ℓ ^ 2 - 1) = 1 := by
    refine Units.ext (Subtype.ext ?_)
    rw [Units.val_pow_eq_pow_val, SubmonoidClass.coe_pow]
    change (σ.1 ϖ / ϖ) ^ (ℓ ^ 2 - 1) = 1
    rw [div_pow, ← map_pow, fundamentalUniformizer_pow, map_neg, map_natCast,
      div_self (neg_ne_zero.2 (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero))]
  change Units.map _ (fundamentalRatio ℓ σ) ^ (ℓ ^ 2 - 1) = 1
  rw [← map_pow, hr, map_one]

/-- Characterisation: `ψ` can be computed from any uniformiser `ϖ` of this kind: for every root
`π` of `X^{ℓ²-1} + ℓ` and every `u ∈ 𝒪_{ℚ̄_ℓ}` with `u π = σ π`, `ψ(σ) = u mod 𝔪`.
Catalogue: nt-def-fundamental-character-serre. -/
theorem fundamentalCharacter_eq_residue {π : PadicAlgCl ℓ}
    (hπ : π ^ (ℓ ^ 2 - 1) = -(ℓ : PadicAlgCl ℓ)) (σ : inertia ℓ) (u : 𝒪[PadicAlgCl ℓ])
    (hu : (u : PadicAlgCl ℓ) * π = σ.1 π) :
    (fundamentalCharacter ℓ σ : 𝓀[PadicAlgCl ℓ]) = IsLocalRing.residue 𝒪[PadicAlgCl ℓ] u := by
  have hn : ℓ ^ 2 - 1 ≠ 0 :=
    (Nat.sub_pos_of_lt (Nat.one_lt_pow two_ne_zero (Fact.out : ℓ.Prime).one_lt)).ne'
  have hϖ0 : ϖ ≠ 0 := Units.ne_zero _
  have hπ0 : π ≠ 0 := fun h => by
    rw [h, zero_pow hn, zero_eq_neg, Nat.cast_eq_zero] at hπ
    exact (Fact.out : ℓ.Prime).ne_zero hπ
  have hnorm : ‖π‖ = ‖ϖ‖ := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hn).1 (by
    rw [← norm_pow, ← norm_pow, hπ, fundamentalUniformizer_pow])
  have hint : ∀ x y : PadicAlgCl ℓ, ‖x‖ = ‖y‖ → y ≠ 0 → x / y ∈ 𝒪[PadicAlgCl ℓ] :=
      fun x y h hy => by
    change ‖x / y‖₊ ≤ 1
    rw [← NNReal.coe_le_coe, coe_nnnorm, norm_div, h, div_self (norm_ne_zero_iff.2 hy),
      NNReal.coe_one]
  let ζ : (𝒪[PadicAlgCl ℓ])ˣ :=
    { val := ⟨π / ϖ, hint _ _ hnorm hϖ0⟩
      inv := ⟨ϖ / π, hint _ _ hnorm.symm hπ0⟩
      val_inv := Subtype.ext (show π / ϖ * (ϖ / π) = 1 by
        rw [div_mul_div_cancel₀ hϖ0, div_self hπ0])
      inv_val := Subtype.ext (show ϖ / π * (π / ϖ) = 1 by
        rw [div_mul_div_cancel₀ hπ0, div_self hϖ0]) }
  have hσϖ : σ.1 ϖ ≠ 0 := (map_ne_zero _).2 hϖ0
  have key : u * (ζ : 𝒪[PadicAlgCl ℓ]) =
      (σ.1 • (ζ : 𝒪[PadicAlgCl ℓ])) * (fundamentalRatio ℓ σ.1 : 𝒪[PadicAlgCl ℓ]) := by
    refine Subtype.ext (show (u : PadicAlgCl ℓ) * (π / ϖ) = σ.1 (π / ϖ) * (σ.1 ϖ / ϖ) from ?_)
    rw [map_div₀, ← hu, div_mul_div_cancel₀ hσϖ, mul_div_assoc]
  have hres : IsLocalRing.residue 𝒪[PadicAlgCl ℓ] (σ.1 • (ζ : 𝒪[PadicAlgCl ℓ])) =
      IsLocalRing.residue 𝒪[PadicAlgCl ℓ] ζ := Ideal.Quotient.eq.2 (σ.2 _)
  have h := congrArg (IsLocalRing.residue 𝒪[PadicAlgCl ℓ]) key
  rw [map_mul, map_mul, hres, mul_comm] at h
  have hζ : IsLocalRing.residue 𝒪[PadicAlgCl ℓ] ζ ≠ 0 :=
    ((Units.map (IsLocalRing.residue 𝒪[PadicAlgCl ℓ]).toMonoidHom ζ).ne_zero)
  exact (mul_left_cancel₀ hζ h).symm

end PadicAlgCl

namespace Ideal

variable {B : Type*} [CommRing B] {G : Type*} [Group G] [MulSemiringAction G B] (P : Ideal B)

/-- Agreement: `Ideal.herbrandFun` is the source's Herbrand function `φ`: `φ(u) = u` on
`[-1, 0]`; on `[i - 1, i]` (`i ≥ 0`) it is affine with slope `|G_i| / |G_0|` (continuous and
piecewise linear); `G_u = G^{φ(u)}` for `u ≥ -1`; and `G^0 = G_0`, the inertia group.
Catalogue: nt-def-herbrand-function. -/
theorem herbrandFun_agreement [Finite G] :
    (∀ u ∈ Icc (-1 : ℝ) 0, herbrandFun G P u = u) ∧
    (∀ (i : ℕ) (u : ℝ), u ∈ Icc ((i : ℝ) - 1) i →
      herbrandFun G P u = herbrandFun G P ((i : ℝ) - 1) +
        (u - ((i : ℝ) - 1)) * ((Nat.card (ramificationGroup G P i) : ℝ) /
          Nat.card (ramificationGroup G P 0))) ∧
    (∀ u : ℝ, -1 ≤ u →
      upperRamificationGroup G P (herbrandFun G P u) = lowerRamificationGroup G P u) ∧
    upperRamificationGroup G P 0 = ramificationGroup G P 0 := by
  refine ⟨fun u hu => herbrandFun_of_mem_Icc (G := G) P hu, fun i u hu => ?_,
    fun u hu => upperRamificationGroup_herbrandFun (G := G) P hu,
    upperRamificationGroup_zero (G := G) P⟩
  refine herbrandFun_eq_add (G := G) P hu.1 _ fun t ht => ?_
  have h : ⌈t⌉ = (i : ℤ) :=
    Int.ceil_eq_iff.2 ⟨by exact_mod_cast ht.1, by exact_mod_cast ht.2.trans hu.2⟩
  rw [lowerRamificationGroup, h]

/-- Agreement: the ramification groups behind `Ideal.herbrandInv` and
`Ideal.upperRamificationGroup` are the source's chain `G_0 ⊇ G_1 ⊇ ⋯`, `σ ∈ G_i` iff
`σ x - x ∈ P^{i+1}` for all `x ∈ B` (i.e. `|σ x - x| < |Π|^i`); `ψ` inverts `φ` on `[-1, ∞)`,
and the upper numbering renumbers them, `G^{φ(u)} = G_u`.
Catalogue: nt-def-ramification-groups. -/
theorem ramificationGroups_agreement [Finite G] (σ : G) (i : ℕ) {u : ℝ} (hu : -1 ≤ u) :
    (σ ∈ ramificationGroup G P i ↔ ∀ x : B, σ • x - x ∈ P ^ (i + 1)) ∧
    ramificationGroup G P (i + 1) ≤ ramificationGroup G P i ∧
    herbrandInv G P (herbrandFun G P u) = u ∧
    upperRamificationGroup G P (herbrandFun G P u) = lowerRamificationGroup G P u := by
  refine ⟨?_, ramificationGroup_antitone (G := G) P (by omega),
    herbrandInv_herbrandFun (G := G) P hu, upperRamificationGroup_herbrandFun (G := G) P hu⟩
  have h : ((i : ℤ) + 1).toNat = i + 1 := by omega
  simp only [ramificationGroup, AddSubgroup.mem_inertia, Submodule.mem_toAddSubgroup, h]

end Ideal

namespace InfiniteGalois

variable {A K L : Type*} [CommRing A] [IsLocalRing A] [Field K] [Field L] [Algebra A K]
  [Algebra K L] [Algebra A L] [IsScalarTower A K L]

/-- Agreement: `σ ∈ G^v` for `InfiniteGalois.upperRamificationGroup` iff the image of `σ` in
`Gal(M/K)` lies in `Gal(M/K)^v`, for every intermediate field `K ⊆ M ⊆ L` that is finite and
Galois over `K`.
Catalogue: nt-def-upper-numbering-for-infinite-galois-extensions. -/
theorem upperRamificationGroup_agreement {v : ℝ} {σ : Gal(L/K)} :
    σ ∈ upperRamificationGroup A K L v ↔
      ∀ (M : IntermediateField K L) (_ : IsGalois K M) (_ : FiniteDimensional K M),
        haveI : Normal K M := IsGalois.to_normal
        AlgEquiv.restrictNormalHom M σ ∈ Ideal.upperRamificationGroup Gal(M/K)
          (((IsLocalRing.maximalIdeal A).map (algebraMap A (integralClosure A M))).radical) v := by
  simp only [upperRamificationGroup, Subgroup.mem_iInf, Subgroup.mem_comap]

end InfiniteGalois

noncomputable section KummerPlumbing

namespace ZpTowerKummer

open HahnSeries Complex

/-- The field of Hahn series `ℂ((t^ℚ))`, which contains all Puiseux series. -/
abbrev HS := HahnSeries ℚ ℂ

open scoped Classical in
/-- The `t`-adic absolute value `|x| = exp (-ord x)`. -/
def ordAbv : AbsoluteValue HS ℝ where
  toFun x := if x = 0 then 0 else Real.exp (-(x.order : ℝ))
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    simp [hx, hy, order_mul hx hy, ← Real.exp_add, add_comm]
  nonneg' x := by split_ifs <;> positivity
  eq_zero' x := by split_ifs with h <;> simp [h, Real.exp_ne_zero]
  add_le' x y := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    by_cases hxy : x + y = 0
    · simp only [hxy, if_true, hx, hy, if_false]; positivity
    simp only [hx, hy, hxy, if_false]
    have h := min_order_le_order_add hxy
    rcases min_cases x.order y.order with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] at h
    · have : Real.exp (-((x + y).order : ℝ)) ≤ Real.exp (-(x.order : ℝ)) :=
        Real.exp_le_exp.2 (by simpa using (Rat.cast_le (K := ℝ)).2 h)
      linarith [Real.exp_pos (-(y.order : ℝ))]
    · have : Real.exp (-((x + y).order : ℝ)) ≤ Real.exp (-(y.order : ℝ)) :=
        Real.exp_le_exp.2 (by simpa using (Rat.cast_le (K := ℝ)).2 h)
      linarith [Real.exp_pos (-(x.order : ℝ))]

instance : NormedField HS := ordAbv.toNormedField

open scoped Classical in
lemma norm_def (x : HS) : ‖x‖ = if x = 0 then 0 else Real.exp (-(x.order : ℝ)) := rfl

lemma coeff_eq_zero_of_norm_le_one {x : HS} (hx : ‖x‖ ≤ 1) {q : ℚ} (hq : q < 0) :
    x.coeff q = 0 := by
  by_cases h0 : x = 0
  · simp [h0]
  rw [norm_def, if_neg h0, ← Real.exp_zero, Real.exp_le_exp, neg_nonpos] at hx
  exact coeff_eq_zero_of_lt_order (hq.trans_le (by exact_mod_cast hx))

lemma norm_lt_one_of_coeff {x : HS} (hx : ∀ q ≤ 0, x.coeff q = 0) : ‖x‖ < 1 := by
  by_cases h0 : x = 0
  · simp [h0]
  rw [norm_def, if_neg h0, ← Real.exp_zero, Real.exp_lt_exp, neg_lt_zero, Rat.cast_pos]
  by_contra h
  exact h0 (coeff_order_eq_zero.1 (hx _ (not_lt.1 h)))

/-- Coefficientwise twist `∑ a_q t^q ↦ ∑ exp (c q) a_q t^q`. -/
def twistFun (c : ℂ) (x : HS) : HS where
  coeff q := exp (c * q) * x.coeff q
  isPWO_support' := x.isPWO_support.mono fun q hq => by
    simp only [Function.mem_support, ne_eq, mul_eq_zero, exp_ne_zero, false_or] at hq ⊢
    exact hq

@[simp] lemma twistFun_coeff (c : ℂ) (x : HS) (q : ℚ) :
    (twistFun c x).coeff q = exp (c * q) * x.coeff q := rfl

lemma support_twistFun (c : ℂ) (x : HS) : (twistFun c x).support ⊆ x.support := by
  intro q hq
  simp only [HahnSeries.mem_support, ne_eq, twistFun_coeff, mul_eq_zero, exp_ne_zero,
    false_or] at hq ⊢
  exact hq

lemma support_twistFun_eq (c : ℂ) (x : HS) : (twistFun c x).support = x.support := by
  ext q
  simp only [HahnSeries.mem_support, ne_eq, twistFun_coeff, mul_eq_zero, exp_ne_zero, false_or]

/-- The twist as a ring endomorphism. -/
def twistHom (c : ℂ) : HS →+* HS where
  toFun := twistFun c
  map_one' := by
    ext q
    by_cases hq : q = 0 <;> simp [hq, HahnSeries.coeff_one]
  map_mul' x y := by
    ext a
    rw [coeff_mul_left' x.isPWO_support (support_twistFun c x), twistFun_coeff, coeff_mul,
      Finset.mul_sum]
    have key : ∀ (t : Set ℚ) (ht : t.IsPWO), t = y.support →
        ∑ ij ∈ Finset.antidiagonal x.isPWO_support ht a,
          (twistFun c x).coeff ij.1 * (twistFun c y).coeff ij.2 =
        ∑ ij ∈ Finset.antidiagonal x.isPWO_support y.isPWO_support a,
          (twistFun c x).coeff ij.1 * (twistFun c y).coeff ij.2 := by
      rintro _ _ rfl; rfl
    rw [key _ _ (support_twistFun_eq c y)]
    refine Finset.sum_congr rfl fun ij hij => ?_
    rw [Finset.mem_antidiagonal] at hij
    simp only [twistFun_coeff, ← hij.2.2]
    push_cast
    rw [mul_add, exp_add]
    ring
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [mul_add]

@[simp] lemma twistHom_coeff (c : ℂ) (x : HS) (q : ℚ) :
    (twistHom c x).coeff q = exp (c * q) * x.coeff q := rfl

lemma twistHom_twistHom (c d : ℂ) (x : HS) : twistHom c (twistHom d x) = twistHom (c + d) x := by
  ext q; simp only [twistHom_coeff, add_mul, exp_add]; ring

lemma twistHom_zero (x : HS) : twistHom 0 x = x := by ext q; simp

/-- The twist as a ring automorphism. -/
def twistEquiv (c : ℂ) : HS ≃+* HS :=
  RingEquiv.ofRingHom (twistHom c) (twistHom (-c))
    (by ext x : 1; simp [twistHom_twistHom, twistHom_zero])
    (by ext x : 1; simp [twistHom_twistHom, twistHom_zero])

/-- Laurent series `ℂ((t)) = HahnSeries ℤ ℂ` embedded into `HS`. -/
def intEmb : HahnSeries ℤ ℂ →+* HS :=
  embDomainRingHom (Int.castAddHom ℚ) (fun _ _ h => Int.cast_injective h)
    (fun _ _ => Int.cast_le)

/-- The base field `K = ℂ((t))`, as a subfield of `HS`. -/
def Kf : Subfield HS := intEmb.fieldRange

lemma coeff_eq_zero_of_mem_Kf {x : HS} (hx : x ∈ Kf) {q : ℚ}
    (hq : q ∉ Set.range (Int.cast : ℤ → ℚ)) : x.coeff q = 0 := by
  obtain ⟨y, rfl⟩ := hx
  exact embDomain_of_notMem_range hq

lemma C_mem_Kf (z : ℂ) : C z ∈ Kf := ⟨C z, embDomainRingHom_C⟩

/-- The uniformiser `t` of `K`. -/
def tee : HS := single 1 1

lemma intEmb_single (a : ℤ) (r : ℂ) : intEmb (single a r) = single (a : ℚ) r :=
  embDomain_single

lemma tee_mem_Kf : tee ∈ Kf := ⟨single 1 1, by rw [intEmb_single]; simp [tee]⟩

instance : CharZero HS := charZero_of_injective_algebraMap (R := ℂ) C_injective

instance : CharZero Kf := (algebraMap Kf HS).charZero

lemma tee_ne_zero : tee ≠ 0 := by simp [tee]

/-- The additive character giving the twist by `ζ^j`. -/
def chi (j : ℤ) : ℂ := 2 * Real.pi * I * j

lemma twistHom_of_mem_Kf (j : ℤ) {x : HS} (hx : x ∈ Kf) : twistHom (chi j) x = x := by
  ext q
  rw [twistHom_coeff]
  by_cases hq : q ∈ Set.range (Int.cast : ℤ → ℚ)
  · obtain ⟨k, rfl⟩ := hq
    have : exp (chi j * ((k : ℚ) : ℂ)) = 1 := by
      rw [show chi j * ((k : ℚ) : ℂ) = ((j * k : ℤ) : ℂ) * (2 * Real.pi * I) by
        simp only [chi]; push_cast; ring]
      exact exp_int_mul_two_pi_mul_I _
    rw [this, one_mul]
  · simp [coeff_eq_zero_of_mem_Kf hx hq]

variable (p : ℕ) [hp : Fact p.Prime]

/-- `τ_n = t^{1/p^n}`. -/
def tau (n : ℕ) : HS := single ((p : ℚ) ^ n)⁻¹ 1

omit hp in
lemma tau_ne_zero (n : ℕ) : tau p n ≠ 0 := by simp [tau]

lemma tau_pow_add (m d : ℕ) : tau p (m + d) ^ (p ^ d) = tau p m := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  simp only [tau, single_pow, one_pow, nsmul_eq_mul, Nat.cast_pow, pow_add]
  congr 1
  field_simp

lemma tau_pow (n : ℕ) : tau p n ^ (p ^ n) = tee := by
  have := tau_pow_add p 0 n
  simp only [zero_add] at this
  rw [this]
  simp [tau, tee]

/-- The primitive `p^n`-th root of unity `ζ_n = exp (2πi / p^n)`. -/
def zeta (n : ℕ) : ℂ := exp (2 * Real.pi * I / ((p ^ n : ℕ) : ℂ))

lemma zeta_prim (n : ℕ) : IsPrimitiveRoot (zeta p n) (p ^ n) :=
  isPrimitiveRoot_exp _ (pow_ne_zero _ hp.out.ne_zero)

lemma C_zeta_prim (n : ℕ) : IsPrimitiveRoot (C (zeta p n) : HS) (p ^ n) :=
  (zeta_prim p n).map_of_injective C_injective

lemma twistHom_tau (j n : ℕ) : twistHom (chi (j : ℤ)) (tau p n) = C (zeta p n) ^ j * tau p n := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  rw [← map_pow, tau, C_apply, single_mul_single, zero_add, mul_one]
  ext q
  rw [twistHom_coeff]
  by_cases hq : q = ((p : ℚ) ^ n)⁻¹
  · subst hq
    rw [coeff_single_same, coeff_single_same, mul_one, zeta, ← exp_nat_mul, chi]
    congr 1
    push_cast
    field_simp
  · simp [coeff_single_of_ne hq]

/-- The layer `K_n = K(τ_n)`, an intermediate field of `HS / K`. -/
def lay (n : ℕ) : IntermediateField Kf HS := IntermediateField.adjoin Kf {tau p n}

/-- `t` as an element of `K`. -/
def teeK : Kf := ⟨tee, tee_mem_Kf⟩

lemma isIntegral_tau (n : ℕ) : IsIntegral Kf (tau p n) := by
  refine ⟨Polynomial.X ^ (p ^ n) - Polynomial.C teeK,
    Polynomial.monic_X_pow_sub_C _ (pow_ne_zero _ hp.out.ne_zero), ?_⟩
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, tau_pow]
  exact sub_eq_zero.2 rfl

lemma tau_mem_lay {m N : ℕ} (h : m ≤ N) : tau p m ∈ lay p N := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← tau_pow_add p m d]
  exact pow_mem (IntermediateField.mem_adjoin_simple_self _ _) _

lemma lay_mono : Monotone (lay p) := fun _ _ h =>
  IntermediateField.adjoin_simple_le_iff.2 (tau_mem_lay p h)

instance (n : ℕ) : FiniteDimensional Kf (lay p n) :=
  IntermediateField.adjoin.finiteDimensional (isIntegral_tau p n)

instance normal_lay (n : ℕ) : Normal Kf (lay p n) := by
  have split : ((Polynomial.X ^ (p ^ n) - Polynomial.C teeK).map
      (algebraMap Kf (lay p n))).Splits := by
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    have hζ : IsPrimitiveRoot (algebraMap Kf (lay p n) ⟨C (zeta p n), C_mem_Kf _⟩) (p ^ n) :=
      (C_zeta_prim p n).of_map_of_injective (f := (lay p n).val) Subtype.val_injective
    refine X_pow_sub_C_splits_of_isPrimitiveRoot hζ
      (α := ⟨tau p n, IntermediateField.mem_adjoin_simple_self _ _⟩) ?_
    exact Subtype.ext (by simp [tau_pow, teeK]; rfl)
  have key : ∀ x ∈ ({tau p n} : Set HS), IsIntegral Kf x ∧
      ((minpoly Kf x).map (algebraMap Kf (lay p n))).Splits := by
    rintro _ rfl
    refine ⟨isIntegral_tau p n, split.of_dvd ?_
      (Polynomial.map_dvd _ (minpoly.dvd _ _ ?_))⟩
    · exact (Polynomial.map_ne_zero (Polynomial.X_pow_sub_C_ne_zero
        (pow_pos hp.out.pos _) _))
    · simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, tau_pow]
      exact sub_eq_zero.2 rfl
  refine ⟨fun x => ?_⟩
  rw [IntermediateField.minpoly_eq]
  exact IntermediateField.splits_of_mem_adjoin Kf HS key x.2

instance isGalois_lay (n : ℕ) : IsGalois Kf (lay p n) := by
  have : Algebra.IsSeparable Kf (lay p n) := Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact ⟨⟩

omit hp in
lemma mem_Kf_of_mem_lay_zero {x : HS} (hx : x ∈ lay p 0) : x ∈ Kf := by
  have h : lay p 0 = ⊥ := IntermediateField.adjoin_simple_eq_bot_iff.2
    (IntermediateField.mem_bot.2 ⟨teeK, by simp [teeK, tau, tee]; rfl⟩)
  rw [h, IntermediateField.mem_bot] at hx
  obtain ⟨y, rfl⟩ := hx
  exact y.2

omit hp in
lemma tee_mem_lay_zero : tee ∈ lay p 0 :=
  IntermediateField.algebraMap_mem (lay p 0) teeK

omit hp in
lemma C_mem_lay (z : ℂ) (n : ℕ) : C z ∈ lay p n :=
  IntermediateField.algebraMap_mem (lay p n) (⟨C z, C_mem_Kf z⟩ : Kf)

omit hp in
lemma twistHom_tau' (c : ℂ) (n : ℕ) :
    twistHom c (tau p n) = C (exp (c * ((((p : ℚ) ^ n)⁻¹ : ℚ) : ℂ))) * tau p n := by
  rw [tau, C_apply, single_mul_single, zero_add, mul_one]
  ext q
  rw [twistHom_coeff]
  by_cases hq : q = ((p : ℚ) ^ n)⁻¹
  · subst hq
    rw [coeff_single_same, coeff_single_same, mul_one]
  · simp [coeff_single_of_ne hq]

/-- The twist by `j`, as a `K`-algebra endomorphism of `HS`. -/
def twistAlgHom (j : ℤ) : HS →ₐ[Kf] HS :=
  { twistHom (chi j) with commutes' := fun c => twistHom_of_mem_Kf j c.2 }

omit hp in
lemma twistHom_mem_lay (j : ℤ) (n : ℕ) {x : HS} (hx : x ∈ lay p n) :
    twistHom (chi j) x ∈ lay p n := by
  have hmap : (lay p n).map (twistAlgHom j) ≤ lay p n := by
    rw [lay, IntermediateField.adjoin_map, Set.image_singleton,
      IntermediateField.adjoin_simple_le_iff]
    change twistHom (chi j) (tau p n) ∈ lay p n
    rw [twistHom_tau']
    exact mul_mem (C_mem_lay p _ n) (IntermediateField.mem_adjoin_simple_self _ _)
  exact hmap ((IntermediateField.mem_map _).2 ⟨x, hx, rfl⟩)

lemma chi_add_neg (j : ℤ) : chi j + chi (-j) = 0 := by
  simp only [chi]; push_cast; ring

/-- `K_n` as an intermediate field of `HS / K_0`. -/
abbrev Ext (n : ℕ) : IntermediateField (lay p 0) HS :=
  IntermediateField.extendScalars (lay_mono p (Nat.zero_le n))

/-- The twist by `j`, as a `K_0`-algebra automorphism of `HS`. -/
def twistAlgEquiv (j : ℤ) : HS ≃ₐ[lay p 0] HS :=
  AlgEquiv.ofRingEquiv (f := twistEquiv (chi j))
    (fun c => twistHom_of_mem_Kf j (mem_Kf_of_mem_lay_zero p c.2))

lemma map_twist_Ext (j : ℤ) (n : ℕ) :
    (Ext p n).map (twistAlgEquiv p j).toAlgHom = Ext p n := by
  apply le_antisymm
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := (IntermediateField.mem_map _).1 hy
    exact twistHom_mem_lay p j n hx
  · intro x hx
    refine (IntermediateField.mem_map _).2 ⟨twistHom (chi (-j)) x, twistHom_mem_lay p (-j) n hx, ?_⟩
    change twistHom (chi j) (twistHom (chi (-j)) x) = x
    rw [twistHom_twistHom, chi_add_neg, twistHom_zero]

/-- The twist by `j`, restricted to an element of `Gal(K_n/K_0)`. -/
def twistGal (j : ℤ) (n : ℕ) : Ext p n ≃ₐ[lay p 0] Ext p n :=
  ((Ext p n).equivMap (twistAlgEquiv p j).toAlgHom).trans
    (IntermediateField.equivOfEq (map_twist_Ext p j n))

lemma twistGal_apply (j : ℤ) (n : ℕ) (x : Ext p n) :
    (twistGal p j n x : HS) = twistHom (chi j) x := rfl

/-- `τ_n` as an element of `K_n`. -/
def tauE (n : ℕ) : Ext p n :=
  ⟨tau p n, (IntermediateField.mem_extendScalars _).2
    (IntermediateField.mem_adjoin_simple_self Kf (tau p n))⟩

lemma Ext_eq_adjoin (n : ℕ) : Ext p n = IntermediateField.adjoin (lay p 0) {tau p n} := by
  apply le_antisymm
  · intro x hx
    have h : lay p n ≤ (IntermediateField.adjoin (lay p 0) {tau p n}).restrictScalars Kf :=
      IntermediateField.adjoin_simple_le_iff.2
        ((IntermediateField.mem_restrictScalars _).2
          (IntermediateField.mem_adjoin_simple_self (lay p 0) (tau p n)))
    exact (IntermediateField.mem_restrictScalars _).1
      (h ((IntermediateField.mem_extendScalars _).1 hx))
  · exact IntermediateField.adjoin_simple_le_iff.2 (tauE p n).2

lemma gal_ext_of_eq_adjoin {F : Type*} [Field F] [Algebra F HS] (E : IntermediateField F HS)
    {α : HS} (hE : E = IntermediateField.adjoin F {α}) (hα : α ∈ E) (σ σ' : E ≃ₐ[F] E)
    (h : σ ⟨α, hα⟩ = σ' ⟨α, hα⟩) : σ = σ' := by
  subst hE
  have key : σ.toAlgHom = σ'.toAlgHom := IntermediateField.adjoin_algHom_ext F fun x hx => by
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact h
  exact AlgEquiv.ext fun x => congrArg (fun φ => φ x) key

lemma gal_ext {n : ℕ} (σ σ' : Ext p n ≃ₐ[lay p 0] Ext p n)
    (h : (σ (tauE p n) : HS) = σ' (tauE p n)) : σ = σ' :=
  gal_ext_of_eq_adjoin (Ext p n) (Ext_eq_adjoin p n) (tauE p n).2 σ σ' (Subtype.ext h)

variable {p}

lemma exists_expo {n : ℕ} (σ : Ext p n ≃ₐ[lay p 0] Ext p n) :
    ∃ i < p ^ n, (σ (tauE p n) : HS) = C (zeta p n) ^ i * tau p n := by
  have hpow : tauE p n ^ (p ^ n) = algebraMap (lay p 0) (Ext p n) ⟨tee, tee_mem_lay_zero p⟩ :=
    Subtype.ext (by simp [tauE, tau_pow])
  have h1 : (σ (tauE p n) : HS) ^ (p ^ n) = tee := by
    rw [← IntermediateField.coe_pow, ← map_pow, hpow, σ.commutes]
    rfl
  have h2 : ((σ (tauE p n) : HS) / tau p n) ^ (p ^ n) = 1 := by
    rw [div_pow, h1, tau_pow, div_self tee_ne_zero]
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  obtain ⟨i, hi, h⟩ := (C_zeta_prim p n).eq_pow_of_pow_eq_one h2
  exact ⟨i, hi, by rw [h, div_mul_cancel₀ _ (tau_ne_zero p n)]⟩

/-- The exponent `e(σ)` with `σ(τ_n) = ζ_n^{e(σ)} τ_n`. -/
def expo {n : ℕ} (σ : Ext p n ≃ₐ[lay p 0] Ext p n) : ℕ := (exists_expo σ).choose

lemma expo_spec {n : ℕ} (σ : Ext p n ≃ₐ[lay p 0] Ext p n) :
    (σ (tauE p n) : HS) = C (zeta p n) ^ expo σ * tau p n :=
  (exists_expo σ).choose_spec.2

lemma dvd_of_eq {n i j : ℕ} (h : C (zeta p n) ^ i * tau p n = C (zeta p n) ^ j * tau p n) :
    (p : ℤ) ^ n ∣ (i : ℤ) - j := by
  have h' := mul_right_cancel₀ (tau_ne_zero p n) h
  have hne : (C (zeta p n) : HS) ≠ 0 :=
    (C_zeta_prim p n).ne_zero (pow_ne_zero _ hp.out.ne_zero)
  have := (C_zeta_prim p n).zpow_eq_one_iff_dvd ((i : ℤ) - j)
  push_cast at this
  rw [← this, zpow_sub₀ hne, zpow_natCast, zpow_natCast, h', div_self (pow_ne_zero _ hne)]

lemma zmod_eq_of_eq {n i j : ℕ}
    (h : C (zeta p n) ^ i * tau p n = C (zeta p n) ^ j * tau p n) :
    ((i : ℤ) : ZMod (p ^ n)) = ((j : ℤ) : ZMod (p ^ n)) := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, ← dvd_neg, neg_sub]
  exact_mod_cast dvd_of_eq h

lemma twistGal_eq {n : ℕ} (σ : Ext p n ≃ₐ[lay p 0] Ext p n) :
    σ = twistGal p (expo σ) n := by
  apply gal_ext
  rw [expo_spec, twistGal_apply]
  exact (twistHom_tau p (expo σ) n).symm

variable (p) in
/-- `σ ↦ e(σ) mod p^n`, a homomorphism `Gal(K_n/K_0) → ℤ/p^n`. -/
def galHom (n : ℕ) : (Ext p n ≃ₐ[lay p 0] Ext p n) →* Multiplicative (ZMod (p ^ n)) where
  toFun σ := Multiplicative.ofAdd ((expo σ : ℤ) : ZMod (p ^ n))
  map_one' := by
    rw [ofAdd_eq_one]
    have := zmod_eq_of_eq (p := p) (n := n) (i := expo (1 : Ext p n ≃ₐ[lay p 0] Ext p n))
      (j := 0) (by rw [← expo_spec, pow_zero, one_mul]; rfl)
    simpa using this
  map_mul' σ τ := by
    rw [← ofAdd_add]
    congr 1
    have h : τ (tauE p n) =
        algebraMap (lay p 0) (Ext p n) ⟨C (zeta p n) ^ expo τ, pow_mem (C_mem_lay p _ 0) _⟩ *
          tauE p n :=
      Subtype.ext (by rw [expo_spec]; rfl)
    have := zmod_eq_of_eq (p := p) (n := n) (i := expo (σ * τ)) (j := expo σ + expo τ) (by
      rw [← expo_spec, AlgEquiv.mul_apply, h, map_mul, σ.commutes, IntermediateField.coe_mul,
        expo_spec, pow_add]
      change C (zeta p n) ^ expo τ * _ = _
      ring)
    rw [this]
    push_cast
    rfl

lemma galHom_injective (n : ℕ) : Function.Injective (galHom p n) := by
  refine (injective_iff_map_eq_one (galHom p n)).2 fun σ hσ => ?_
  change Multiplicative.ofAdd _ = 1 at hσ
  rw [ofAdd_eq_one, ZMod.intCast_zmod_eq_zero_iff_dvd] at hσ
  apply gal_ext
  rw [expo_spec, ((C_zeta_prim p n).pow_eq_one_iff_dvd _).2 (by exact_mod_cast hσ), one_mul]
  rfl

lemma galHom_surjective (n : ℕ) : Function.Surjective (galHom p n) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  intro a
  refine ⟨twistGal p (a.toAdd.val : ℕ) n, ?_⟩
  change Multiplicative.ofAdd _ = a
  rw [zmod_eq_of_eq (j := a.toAdd.val)
    (by rw [← expo_spec, twistGal_apply]; exact twistHom_tau p _ n)]
  simp

variable (p) in
/-- `Gal(K_n/K_0) ≃* ℤ/p^n`. -/
def galEquiv (n : ℕ) : (Ext p n ≃ₐ[lay p 0] Ext p n) ≃* Multiplicative (ZMod (p ^ n)) :=
  MulEquiv.ofBijective (galHom p n) ⟨galHom_injective n, galHom_surjective n⟩

lemma totallyRamified {n : ℕ} (σ : Ext p n ≃ₐ[lay p 0] Ext p n) (x : Ext p n)
    (hx : ‖(x : HS)‖ ≤ 1) : ‖((σ x : Ext p n) : HS) - x‖ < 1 := by
  rw [twistGal_eq σ, twistGal_apply]
  refine norm_lt_one_of_coeff fun q hq => ?_
  rw [coeff_sub, twistHom_coeff]
  rcases hq.lt_or_eq with hq | rfl
  · simp [coeff_eq_zero_of_norm_le_one hx hq]
  · simp

/-- `HS` is a normed `K`-algebra (the norm of `K` is the restriction of that of `HS`). -/
instance normedAlgebra_HS : NormedAlgebra Kf HS where
  norm_smul_le c x := by
    rw [Algebra.smul_def, norm_mul]
    rfl

end ZpTowerKummer

end KummerPlumbing

noncomputable section KummerTower

namespace ZpTowerKummer

/-- The totally ramified Kummer `ℤ_p`-tower `K_n = ℂ((t))(t^{1/p^n})` inside `ℂ((t^ℚ))`, with
`n₀ = 0` and `Gal(K_n/K_0) ≃* ℤ/p^n`.
Catalogue: nt-def-totally-ramified-zp-extension-tower-k-n. -/
def kummerZpTower (p : ℕ) [Fact p.Prime] : ZpTower p Kf HS where
  layer := lay p
  mono := lay_mono p
  finiteDimensional _ := inferInstance
  isGalois _ := inferInstance
  base := 0
  galEquiv n _ := ⟨galEquiv p n⟩
  totallyRamified _ _ σ x hx := totallyRamified σ x hx

/-- The inhabitant (at `p = 3`): the tower `K_n = ℂ((t))(t^{1/3^n})` inside `K̄ = ℂ((t^ℚ))` over
`K = ℂ((t))`, with `n₀ = 0`, `Gal(K_n/K_0) ≃* ℤ/3^n` via `σ(t^{1/3^n}) = ζ^{e(σ)} t^{1/3^n}`,
and every `σ` acting trivially mod `𝔪`: the equal-characteristic-zero analogue of the source's
totally ramified `ℤ_p`-tower of a `p`-adic field (Brinon–Conrad, CMI notes, p. 199).
Catalogue: nt-def-totally-ramified-zp-extension-tower-k-n. -/
def zpTower_prepWitness : ZpTower 3 Kf HS :=
  kummerZpTower 3

end ZpTowerKummer

end KummerTower

