import Canon.NumberTheory.LocalField.RamificationFiltration
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.Relrank
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.Algebra.GroupCompletion
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.FieldTheory.KummerExtension

open Set MeasureTheory

namespace IsDiscreteValuationRing

variable {B : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] {G : Type*} [Group G]
  [MulSemiringAction G B]

/-- `x ∈ 𝔪^n ↔ n ≤ v(x)` in a discrete valuation ring. -/
theorem mem_maximalIdeal_pow_iff_le_addVal (x : B) (n : ℕ) :
    x ∈ IsLocalRing.maximalIdeal B ^ n ↔ (n : ℕ∞) ≤ addVal B x := by
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible B
  rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    ← addVal_le_iff_dvd, hϖ.addVal_pow]

/-- Characterisation: for `i ≥ 0`, `σ ∈ G_i` iff `i_G(σ) ≥ i + 1`.
Catalogue: nt-not-artin-s-i-g-function. -/
theorem mem_ramificationGroup_iff_artinFun (σ : G) (i : ℕ) :
    σ ∈ Ideal.ramificationGroup G (IsLocalRing.maximalIdeal B) i ↔
      ((i + 1 : ℕ) : ℕ∞) ≤ artinFun B σ := by
  have h : ((i : ℤ) + 1).toNat = i + 1 := by omega
  rw [artinFun, le_iInf_iff]
  show (∀ b : B, σ • b - b ∈ IsLocalRing.maximalIdeal B ^ ((i : ℤ) + 1).toNat) ↔ _
  rw [h]
  exact forall_congr' fun b => mem_maximalIdeal_pow_iff_le_addVal _ _

/-- Degenerate case: the identity has `i_G(1) = ∞`.
Catalogue: nt-not-artin-s-i-g-function. -/
theorem artinFun_one : artinFun B (1 : G) = ⊤ := by
  rw [artinFun]
  simp only [one_smul, sub_self, addVal_zero, iInf_top]

end IsDiscreteValuationRing

namespace Ideal

variable {B : Type*} [CommRing B] {G : Type*} [Group G] [MulSemiringAction G B] (P : Ideal B)

/-- `G_u = G_0` (the inertia group) for `-1 < u ≤ 0`.
Catalogue: nt-not-ramification-groups-indexed-by-a-real-parameter-lower-number. -/
theorem lowerRamificationGroup_of_mem_Ioc {u : ℝ} (hu : u ∈ Ioc (-1 : ℝ) 0) :
    lowerRamificationGroup G P u = ramificationGroup G P 0 := by
  have h : ⌈u⌉ = 0 := Int.ceil_eq_iff.2 ⟨by simpa using hu.1, by simpa using hu.2⟩
  rw [lowerRamificationGroup, h]

/-- Degenerate case: `G_u = G` for `u ≤ -1`.
Catalogue: nt-not-ramification-groups-indexed-by-a-real-parameter-lower-number. -/
theorem lowerRamificationGroup_of_le_neg_one {u : ℝ} (hu : u ≤ -1) :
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
theorem ramificationGroup_antitone : Antitone (ramificationGroup G P) := by
  intro i j hij σ hσ
  rw [ramificationGroup, AddSubgroup.mem_inertia] at hσ ⊢
  intro x
  exact Ideal.pow_le_pow_right (Int.toNat_le_toNat (by omega)) (hσ x)

/-- The integrand `t ↦ |G_t| / |G_0|` of `φ` is antitone. -/
theorem herbrandIntegrand_antitone : Antitone fun t : ℝ =>
    (Nat.card (lowerRamificationGroup G P t) : ℝ) / Nat.card (ramificationGroup G P 0) := by
  intro s t hst
  show (Nat.card (ramificationGroup G P ⌈t⌉) : ℝ) / _ ≤
    (Nat.card (ramificationGroup G P ⌈s⌉) : ℝ) / _
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Subgroup.card_le_of_le (ramificationGroup_antitone (G := G) P (Int.ceil_mono hst))

/-- Characterisation: on an interval `(a, c]` where `G_t = H`, `φ` has slope `|H| / |G_0|`.
Catalogue: nt-def-ramification-filtration. -/
theorem herbrandFun_eq_add {a c : ℝ} (hac : a ≤ c) (H : Subgroup G)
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

/-- Characterisation: `φ(u) = u` on `[-1, 0]`.
Catalogue: nt-def-ramification-filtration. -/
theorem herbrandFun_of_mem_Icc {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 0) : herbrandFun G P u = u := by
  have h := herbrandFun_eq_add (G := G) P hu.2 (ramificationGroup G P 0)
    (fun t ht => lowerRamificationGroup_of_mem_Ioc P ⟨by linarith [hu.1, ht.1], ht.2⟩)
  have h0 : herbrandFun G P 0 = 0 := by rw [herbrandFun, intervalIntegral.integral_same]
  have hc : (Nat.card (ramificationGroup G P 0) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.card_pos (α := ramificationGroup G P 0)).ne'
  rw [h0, div_self hc] at h
  linarith

/-- Characterisation: `φ` is strictly increasing.
Catalogue: nt-def-ramification-filtration. -/
theorem herbrandFun_strictMono : StrictMono (herbrandFun G P) := by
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

/-- Characterisation: `ψ` inverts `φ` on `[-1, ∞)`: `ψ(φ(u)) = u`.
Catalogue: nt-def-ramification-filtration. -/
theorem herbrandInv_herbrandFun {u : ℝ} (hu : -1 ≤ u) :
    herbrandInv G P (herbrandFun G P u) = u := by
  rw [herbrandInv]
  refine IsLeast.csInf_eq ⟨⟨hu, le_rfl⟩, fun x hx => ?_⟩
  by_contra h
  linarith [hx.2, herbrandFun_strictMono (G := G) P (not_le.1 h)]

/-- Characterisation: `G^{φ(u)} = G_u` for `u ≥ -1`.
Catalogue: nt-def-ramification-filtration. -/
theorem upperRamificationGroup_herbrandFun {u : ℝ} (hu : -1 ≤ u) :
    upperRamificationGroup G P (herbrandFun G P u) = lowerRamificationGroup G P u := by
  rw [upperRamificationGroup, herbrandInv_herbrandFun (G := G) P hu]

/-- Degenerate case: `G^0 = G_0`, the inertia group.
Catalogue: nt-def-ramification-filtration. -/
theorem upperRamificationGroup_zero : upperRamificationGroup G P 0 = ramificationGroup G P 0 := by
  have h := upperRamificationGroup_herbrandFun (G := G) P (u := 0) (by norm_num)
  rwa [herbrandFun_of_mem_Icc (G := G) P ⟨by norm_num, le_rfl⟩, lowerRamificationGroup_of_mem_Ioc P
    ⟨by norm_num, le_rfl⟩] at h

/-- Degenerate case: `G^v = G` for `v ≤ -1` (so `G^{-1} = G`).
Catalogue: nt-def-ramification-filtration. -/
theorem upperRamificationGroup_of_le_neg_one {v : ℝ} (hv : v ≤ -1) :
    upperRamificationGroup G P v = ⊤ := by
  have h : herbrandInv G P v = -1 := by
    refine IsLeast.csInf_eq ⟨⟨le_rfl, ?_⟩, fun u hu => hu.1⟩
    rwa [herbrandFun_of_mem_Icc (G := G) P ⟨le_rfl, by norm_num⟩]
  rw [upperRamificationGroup, h, lowerRamificationGroup_of_le_neg_one P le_rfl]

section Oracle

variable {P} {H : Subgroup G} {c : ℕ}

omit [Finite G] in
/-- In the two-break filtration, `G_t = H` for `0 < t ≤ c`. -/
theorem lowerRamificationGroup_eq_of_mem_Ioc
    (hG : ∀ i : ℤ, ramificationGroup G P i = if i ≤ 0 then ⊤ else if i ≤ c then H else ⊥)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) c) : lowerRamificationGroup G P t = H := by
  have h1 : 0 < ⌈t⌉ := Int.ceil_pos.2 ht.1
  have h2 : ⌈t⌉ ≤ c := Int.ceil_le.2 (by exact_mod_cast ht.2)
  rw [lowerRamificationGroup, hG, if_neg (by omega), if_pos h2]

omit [Finite G] in
/-- In the two-break filtration, `G_t = 1` for `t > c`. -/
theorem lowerRamificationGroup_eq_bot_of_lt
    (hG : ∀ i : ℤ, ramificationGroup G P i = if i ≤ 0 then ⊤ else if i ≤ c then H else ⊥)
    {t : ℝ} (ht : (c : ℝ) < t) : lowerRamificationGroup G P t = ⊥ := by
  have h2 : (c : ℤ) < ⌈t⌉ := Int.lt_ceil.2 (by exact_mod_cast ht)
  rw [lowerRamificationGroup, hG, if_neg (by omega), if_neg (by omega)]

omit [Finite G] in
/-- In the two-break filtration, `|G_0| = |G|`. -/
theorem card_ramificationGroup_zero
    (hG : ∀ i : ℤ, ramificationGroup G P i = if i ≤ 0 then ⊤ else if i ≤ c then H else ⊥) :
    (Nat.card (ramificationGroup G P 0) : ℝ) = Nat.card G := by
  rw [hG 0, if_pos le_rfl, Subgroup.card_top]

/-- `φ(c) = c · |H| / |G|` (slope `|G_1|/|G_0|` on `(0, c]`).
Catalogue: nt-def-ramification-filtration. -/
theorem herbrandFun_natCast_of_twoBreaks
    (hG : ∀ i : ℤ, ramificationGroup G P i = if i ≤ 0 then ⊤ else if i ≤ c then H else ⊥) :
    herbrandFun G P c = c * Nat.card H / Nat.card G := by
  have h := herbrandFun_eq_add (G := G) P (Nat.cast_nonneg c) H
    (fun t ht => lowerRamificationGroup_eq_of_mem_Ioc hG ht)
  rw [herbrandFun_of_mem_Icc (G := G) P ⟨by norm_num, le_rfl⟩, card_ramificationGroup_zero hG] at h
  rw [h]
  ring

omit [Finite G] in
/-- The last lower break is `u_G = c`.
Catalogue: nt-def-last-ramification-break-v-g-u-g-of-a-totally-ramified-extens. -/
theorem lowerRamificationBreak_of_twoBreaks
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

/-- The last upper break is `v_G = φ(u_G) = c · |H| / |G|`; it differs from `u_G = c`
as soon as `H ≠ G`.
Catalogue: nt-def-last-ramification-break-v-g-u-g-of-a-totally-ramified-extens. -/
theorem upperRamificationBreak_of_twoBreaks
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

/-- If `G_i = G` for `i ≤ b` and `G_i = 1` for `i > b` (e.g. `|G| = p` with
break `b`), then `u_G = v_G = b`.
Catalogue: nt-def-last-ramification-break-v-g-u-g-of-a-totally-ramified-extens. -/
theorem ramificationBreaks_of_singleBreak [Nontrivial G] {b : ℕ}
    (hG : ∀ i : ℤ, ramificationGroup G P i = if i ≤ 0 then ⊤ else if i ≤ b then ⊤ else ⊥)
    (hb : 1 ≤ b) : lowerRamificationBreak G P = b ∧ upperRamificationBreak G P = b := by
  refine ⟨lowerRamificationBreak_of_twoBreaks hG hb top_ne_bot, ?_⟩
  rw [upperRamificationBreak_of_twoBreaks hG hb top_ne_bot, Subgroup.card_top,
    mul_div_assoc, div_self (Nat.cast_pos.2 (Nat.card_pos (α := G))).ne', mul_one]

end Oracle

omit [Finite G] in
/-- Degenerate case: for the trivial group both last breaks are `0`.
Catalogue: nt-def-last-ramification-break-v-g-u-g-of-a-totally-ramified-extens. -/
theorem ramificationBreaks_of_subsingleton [Subsingleton G] :
    lowerRamificationBreak G P = 0 ∧ upperRamificationBreak G P = 0 := by
  have hS : ∀ F : ℝ → Subgroup G, {u : ℝ | 0 ≤ u ∧ ∀ ε > 0, F (u + ε) = ⊥} = Ici 0 := fun F => by
    ext u
    exact ⟨fun h => h.1, fun h => ⟨h, fun _ _ => Subgroup.eq_bot_of_subsingleton _⟩⟩
  exact ⟨by rw [lowerRamificationBreak, hS, csInf_Ici],
    by rw [upperRamificationBreak, hS, csInf_Ici]⟩

end Herbrand

end Ideal

namespace InfiniteGalois

variable {A K L : Type*} [CommRing A] [IsLocalRing A] [Field K] [Field L] [Algebra A K]
  [Algebra K L] [Algebra A L] [IsScalarTower A K L]

/-- Characterisation: `σ ∈ G^v` iff `σ|_M ∈ Gal(M/K)^v` for every finite Galois `K ⊆ M ⊆ L`.
Catalogue: nt-def-ramification-filtration. -/
theorem mem_upperRamificationGroup_iff {v : ℝ} {σ : Gal(L/K)} :
    σ ∈ upperRamificationGroup A K L v ↔
      ∀ (M : IntermediateField K L) (_ : IsGalois K M) (_ : FiniteDimensional K M),
        haveI : Normal K M := IsGalois.to_normal
        AlgEquiv.restrictNormalHom M σ ∈ Ideal.upperRamificationGroup Gal(M/K)
          (((IsLocalRing.maximalIdeal A).map (algebraMap A (integralClosure A M))).radical) v := by
  simp only [upperRamificationGroup, Subgroup.mem_iInf, Subgroup.mem_comap]

/-- Degenerate case: `G^v = G` for `v ≤ -1` (so `G^{-1} = G`), from each finite level.
Catalogue: nt-def-ramification-filtration. -/
theorem upperRamificationGroup_of_le_neg_one {v : ℝ} (hv : v ≤ -1) :
    upperRamificationGroup A K L v = ⊤ := by
  rw [eq_top_iff]
  intro σ _
  rw [mem_upperRamificationGroup_iff]
  intro M _ _
  rw [Ideal.upperRamificationGroup_of_le_neg_one _ hv]
  exact Subgroup.mem_top _

/-- Characterisation: `G^v` is closed in the Krull topology of `Gal(L/K)`.
Catalogue: nt-def-ramification-filtration. -/
theorem isClosed_upperRamificationGroup (v : ℝ) :
    IsClosed (upperRamificationGroup A K L v : Set Gal(L/K)) := by
  rw [upperRamificationGroup]
  simp only [Subgroup.coe_iInf]
  refine isClosed_iInter fun M => isClosed_iInter fun hM => isClosed_iInter fun _ => ?_
  have : Normal K M := hM.to_normal
  rw [Subgroup.coe_comap]
  exact (isClosed_discrete _).preimage (restrictNormalHom_continuous M)

end InfiniteGalois

namespace LieFiltration

variable {p d : ℕ} [Fact p.Prime] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [T2Space G] (F : LieFiltration p d G)

/-- Characterisation: the filtration is decreasing, `G(n+1) ⊆ G(n)` (from `G(n) = G(n+1)^{p^{-1}}`).
Catalogue: nt-def-lie-filtration-of-a-p-adic-lie-group. -/
theorem succ_le (n : ℕ+) : F.toFun (n + 1) ≤ F.toFun n := fun s hs =>
  (F.mem_iff_pow_mem n s).2 (Subgroup.pow_mem _ hs p)

include F in
/-- Non-instance: there is no Lie filtration of dimension `0` (the dimension is positive).
Catalogue: nt-def-lie-filtration-of-a-p-adic-lie-group. -/
theorem dim_pos : 0 < d := by
  rcases Nat.eq_zero_or_pos d with rfl | h
  · exfalso
    obtain ⟨n₀, hn₀⟩ := F.relIndex_eventually
    have hf : Antitone fun k : ℕ => F.toFun k.succPNat :=
      antitone_nat_of_succ_le fun k => F.succ_le k.succPNat
    have hge : ∀ k, n₀.natPred ≤ k → F.toFun n₀.natPred.succPNat ≤ F.toFun k.succPNat := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => exact le_rfl
      | succ k hk ih =>
        refine ih.trans (Subgroup.relIndex_eq_one.1 ?_)
        have hk' : n₀ ≤ k.succPNat := by
          rw [← PNat.succPNat_natPred n₀]
          exact Nat.succ_le_succ hk
        exact (hn₀ k.succPNat hk').trans (pow_zero p)
    have hle : ∀ n : ℕ+, F.toFun n₀ ≤ F.toFun n := fun n => by
      rw [← PNat.succPNat_natPred n₀, ← PNat.succPNat_natPred n]
      rcases le_total n.natPred n₀.natPred with h | h
      · exact hf h
      · exact hge _ h
    have hbot : F.toFun n₀ = ⊥ := by
      refine (Subgroup.eq_bot_iff_forall _).2 fun s hs => by_contra fun hs1 => ?_
      obtain ⟨n, -, hn⟩ := F.hasBasis_nhds_one.mem_iff.1
        (isOpen_compl_singleton.mem_nhds (Ne.symm hs1))
      exact hn (hle n hs) rfl
    have htor : ∀ s : G, s ^ p = 1 → s = 1 := fun s hs => by
      have h1 : s ∈ F.toFun n₀ := (F.mem_iff_pow_mem n₀ s).2 (by
        rw [hs]
        exact Subgroup.one_mem _)
      rw [hbot] at h1
      exact Subgroup.mem_bot.1 h1
    have hpow : ∀ (m : ℕ) (s : G), s ^ p ^ m = 1 → s = 1 := fun m => by
      induction m with
      | zero => intro s hs; rwa [pow_zero, pow_one] at hs
      | succ m ih => intro s hs; exact ih s (htor _ (by rw [← pow_mul, ← pow_succ]; exact hs))
    have hmem : ∀ (m : ℕ) (s : G), s ∈ F.toFun 1 → s ^ p ^ m ∈ F.toFun m.succPNat := fun m => by
      induction m with
      | zero => intro s hs; rwa [pow_zero, pow_one]
      | succ m ih =>
        intro s hs
        rw [pow_succ, pow_mul]
        exact (F.mem_iff_pow_mem m.succPNat _).1 (ih s hs)
    obtain ⟨⟨s, hs⟩, hs1⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 F.ne_bot
    have hs1' : s ≠ 1 := fun h => hs1 (Subtype.ext h)
    have h := hmem n₀.natPred s hs
    rw [PNat.succPNat_natPred, hbot] at h
    exact hs1' (hpow _ s (Subgroup.mem_bot.1 h))
  · exact h

end LieFiltration

namespace LieFiltration

variable (p : ℕ) [Fact p.Prime]

/-- The subgroup `p^n ℤ_p` of the additive group of `ℤ_p` (written multiplicatively), realised as
the kernel of reduction modulo `p^n`. -/
noncomputable def padicIntSubgroup (n : ℕ) : Subgroup (Multiplicative ℤ_[p]) :=
  (AddMonoidHom.toMultiplicative (PadicInt.toZModPow (p := p) n).toAddMonoidHom).ker

theorem mem_padicIntSubgroup_iff_dvd (n : ℕ) (s : Multiplicative ℤ_[p]) :
    s ∈ padicIntSubgroup p n ↔ (p : ℤ_[p]) ^ n ∣ s.toAdd := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow]
  rfl

theorem mem_padicIntSubgroup_iff_norm (n : ℕ) (s : Multiplicative ℤ_[p]) :
    s ∈ padicIntSubgroup p n ↔ ‖s.toAdd‖ ≤ (p : ℝ) ^ (-n : ℤ) := by
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow]
  rfl

theorem index_padicIntSubgroup (n : ℕ) : (padicIntSubgroup p n).index = p ^ n := by
  rw [padicIntSubgroup, Subgroup.index_ker, MonoidHom.range_eq_top.2
    (ZMod.ringHom_surjective (PadicInt.toZModPow n)),
    Subgroup.card_top, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

theorem padicIntSubgroup_succ_le (n : ℕ) : padicIntSubgroup p (n + 1) ≤ padicIntSubgroup p n :=
  fun s hs => (mem_padicIntSubgroup_iff_dvd p n s).2
    ((pow_dvd_pow _ n.le_succ).trans ((mem_padicIntSubgroup_iff_dvd p (n + 1) s).1 hs))

theorem isClosed_padicIntSubgroup (n : ℕ) :
    IsClosed (padicIntSubgroup p n : Set (Multiplicative ℤ_[p])) := by
  have : (padicIntSubgroup p n : Set (Multiplicative ℤ_[p])) =
      (fun s : Multiplicative ℤ_[p] => ‖s.toAdd‖) ⁻¹' Iic ((p : ℝ) ^ (-n : ℤ)) := by
    ext s
    exact mem_padicIntSubgroup_iff_norm p n s
  rw [this]
  exact isClosed_Iic.preimage (continuous_norm.comp continuous_toAdd)

/-- The standard Lie filtration of the `1`-dimensional `p`-adic Lie group `ℤ_p`:
`G(n) = p^n ℤ_p`. -/
noncomputable def padicInt : LieFiltration p 1 (Multiplicative ℤ_[p]) where
  toFun n := padicIntSubgroup p n
  normal n := by unfold padicIntSubgroup; infer_instance
  hasBasis_nhds_one := by
    have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have h0 : 0 < (p : ℝ)⁻¹ := inv_pos.2 (zero_lt_one.trans hp)
    have h1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
    have hset (n : ℕ) : (padicIntSubgroup p n : Set (Multiplicative ℤ_[p])) =
        Metric.closedBall (0 : ℤ_[p]) ((p : ℝ)⁻¹ ^ n) := by
      ext s
      simp only [SetLike.mem_coe, mem_padicIntSubgroup_iff_norm, zpow_neg, zpow_natCast, inv_pow]
      change _ ↔ dist s.toAdd (0 : ℤ_[p]) ≤ _
      rw [dist_zero_right]
    refine (Metric.nhds_basis_closedBall_pow (x := (0 : ℤ_[p])) h0 h1).to_hasBasis
      (fun n _ => ⟨n.succPNat, trivial, ?_⟩) (fun n _ => ⟨n, trivial, ?_⟩)
    · rw [hset, Nat.succPNat_coe]
      exact Metric.closedBall_subset_closedBall (pow_le_pow_of_le_one h0.le h1.le n.le_succ)
    · rw [hset]
  isCompact_one := by
    have : CompactSpace (Multiplicative ℤ_[p]) := inferInstanceAs (CompactSpace ℤ_[p])
    exact (isClosed_padicIntSubgroup p 1).isCompact
  ne_bot := by
    refine (Subgroup.ne_bot_iff_exists_ne_one).2
      ⟨⟨Multiplicative.ofAdd (p : ℤ_[p]), (mem_padicIntSubgroup_iff_dvd p _ _).2 ?_⟩, ?_⟩
    · simp
    · intro h
      have h' : (p : ℤ_[p]) = 0 := congrArg (fun s => Multiplicative.toAdd s.1) h
      exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast h')
  mem_iff_pow_mem n s := by
    have hp : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    rw [PNat.add_coe, PNat.one_coe, mem_padicIntSubgroup_iff_dvd, mem_padicIntSubgroup_iff_dvd,
      toAdd_pow, nsmul_eq_mul, pow_succ', mul_dvd_mul_iff_left hp]
  relIndex_eventually := ⟨1, fun n _ => by
    have h := Subgroup.relIndex_mul_index (padicIntSubgroup_succ_le p n)
    rw [PNat.add_coe, PNat.one_coe, pow_one]
    rw [index_padicIntSubgroup, index_padicIntSubgroup, pow_succ] at h
    exact Nat.eq_of_mul_eq_mul_right (pow_pos (Fact.out : p.Prime).pos _)
      (h.trans (mul_comm _ _))⟩

/-- Inhabitant: the Lie filtration `p^n ℤ_3` of `ℤ_3`. -/
noncomputable def padicIntThree : LieFiltration 3 1 (Multiplicative ℤ_[3]) :=
  padicInt 3

theorem relIndex_padicIntSubgroup_succ (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (padicIntSubgroup p (n + 1)).relIndex (padicIntSubgroup p n) = p := by
  have h := Subgroup.relIndex_mul_index (padicIntSubgroup_succ_le p n)
  rw [index_padicIntSubgroup, index_padicIntSubgroup, pow_succ] at h
  exact Nat.eq_of_mul_eq_mul_right (pow_pos (Fact.out : p.Prime).pos _) (h.trans (mul_comm _ _))

/-- Inhabitant whose index law starts late: on `ℤ_3`, `G(1) = G(2) = ℤ_3` and
`G(n) = 3^{n-2} ℤ_3` for `n ≥ 2`, so there is a Lie filtration with `[G(1) : G(2)] = 1`, while
`[G(n) : G(n+1)] = 3` from `n₀ = 2` on.
Catalogue: nt-def-lie-filtration-of-a-p-adic-lie-group. -/
theorem exists_relIndex_one :
    ∃ F : LieFiltration 3 1 (Multiplicative ℤ_[3]), (F.toFun 2).relIndex (F.toFun 1) = 1 := by
  have hanti : ∀ {a b : ℕ}, a ≤ b → padicIntSubgroup 3 b ≤ padicIntSubgroup 3 a :=
    fun hab s hs => (mem_padicIntSubgroup_iff_dvd 3 _ s).2
      ((pow_dvd_pow _ hab).trans ((mem_padicIntSubgroup_iff_dvd 3 _ s).1 hs))
  have htop : ∀ t, t ∈ padicIntSubgroup 3 0 := fun t =>
    (mem_padicIntSubgroup_iff_dvd 3 0 t).2 (by rw [pow_zero]; exact one_dvd _)
  have h3 : ((3 : ℕ) : ℤ_[3]) ≠ 0 := by exact_mod_cast (Fact.out : (3 : ℕ).Prime).ne_zero
  have hkey : ∀ (m : ℕ) (s : Multiplicative ℤ_[3]),
      s ∈ padicIntSubgroup 3 m ↔ s ^ 3 ∈ padicIntSubgroup 3 (m + 1) := fun m s => by
    rw [mem_padicIntSubgroup_iff_dvd, mem_padicIntSubgroup_iff_dvd, toAdd_pow, nsmul_eq_mul,
      pow_succ', mul_dvd_mul_iff_left h3]
  refine ⟨{ toFun := fun n => padicIntSubgroup 3 ((n : ℕ) - 2)
            normal := fun n => by unfold padicIntSubgroup; infer_instance
            hasBasis_nhds_one := ?_
            isCompact_one := ?_
            ne_bot := ?_
            mem_iff_pow_mem := ?_
            relIndex_eventually := ⟨2, fun n hn => ?_⟩ }, ?_⟩
  · refine (padicInt 3).hasBasis_nhds_one.to_hasBasis
      (fun n _ => ⟨n + 2, trivial, ?_⟩) (fun n _ => ⟨n, trivial, hanti (Nat.sub_le _ 2)⟩)
    show (padicIntSubgroup 3 ((n : ℕ) + 2 - 2) : Set (Multiplicative ℤ_[3])) ⊆
      padicIntSubgroup 3 n
    rw [Nat.add_sub_cancel]
  · have : CompactSpace (Multiplicative ℤ_[3]) := inferInstanceAs (CompactSpace ℤ_[3])
    exact (isClosed_padicIntSubgroup 3 _).isCompact
  · exact ne_bot_of_le_ne_bot (padicInt 3).ne_bot (hanti (Nat.zero_le _))
  · intro n s
    show s ∈ padicIntSubgroup 3 ((n : ℕ) - 2) ↔ s ^ 3 ∈ padicIntSubgroup 3 (((n + 1 : ℕ+) : ℕ) - 2)
    rw [PNat.add_coe, PNat.one_coe]
    rcases Nat.lt_or_ge (n : ℕ) 2 with h | h
    · have h1 : (n : ℕ) = 1 := by have := n.pos; omega
      rw [h1]
      exact iff_of_true (htop _) (htop _)
    · rw [show (n : ℕ) + 1 - 2 = (n : ℕ) - 2 + 1 by omega]
      exact hkey _ s
  · have h2 : 2 ≤ (n : ℕ) := hn
    show (padicIntSubgroup 3 (((n + 1 : ℕ+) : ℕ) - 2)).relIndex (padicIntSubgroup 3 ((n : ℕ) - 2))
      = 3 ^ 1
    rw [PNat.add_coe, PNat.one_coe, show (n : ℕ) + 1 - 2 = (n : ℕ) - 2 + 1 by omega, pow_one]
    exact relIndex_padicIntSubgroup_succ 3 _
  · exact Subgroup.relIndex_self _

/-- Near miss: the subgroups `3^n ℤ_3` of `ℤ_3` meet every law of a Lie filtration but the index
law in dimension `2`: their index `[G(n) : G(n+1)]` is `3`, never `3^2`.
The other laws hold by `padicInt 3`, not by this example.
Catalogue: nt-def-lie-filtration-of-a-p-adic-lie-group. -/
theorem not_exists_padicIntSubgroup_dim_two :
    ¬ ∃ F : LieFiltration 3 2 (Multiplicative ℤ_[3]), ∀ n, F.toFun n = padicIntSubgroup 3 n := by
  rintro ⟨F, hF⟩
  obtain ⟨n₀, h⟩ := F.relIndex_eventually
  have h' := h n₀ le_rfl
  rw [hF, hF, PNat.add_coe, PNat.one_coe, relIndex_padicIntSubgroup_succ] at h'
  exact absurd h' (by norm_num)

end LieFiltration

namespace ZpExtension

variable {p : ℕ} [Fact p.Prime] {K L : Type*} [NormedField K] [NormedField L] [NormedAlgebra K L]
  (E : ZpExtension p K L)

include E in
/-- Characterisation: Galois automorphisms preserve `𝒪_L` (ultrametric case).
Catalogue: nt-con-totally-ramified-z-p-extension. -/
theorem norm_apply_le_one [IsUltrametricDist L] (σ : Gal(L/K)) {x : L} (hx : ‖x‖ ≤ 1) :
    ‖σ x‖ ≤ 1 :=
  calc ‖σ x‖ = ‖x + (σ x - x)‖ := by congr 1; abel
    _ ≤ max ‖x‖ ‖σ x - x‖ := IsUltrametricDist.norm_add_le_max _ _
    _ ≤ 1 := max_le hx (E.totallyRamified σ x hx).le

include E in
/-- Characterisation: Galois automorphisms preserve the units of `𝒪_L` (they act trivially on
the residue field, so cannot send a unit into `𝔪_L`).
Catalogue: nt-con-totally-ramified-z-p-extension. -/
theorem norm_apply_eq_one [IsUltrametricDist L] (σ : Gal(L/K)) {x : L} (hx : ‖x‖ = 1) :
    ‖σ x‖ = 1 := by
  have h := E.totallyRamified σ x hx.le
  refine le_antisymm (E.norm_apply_le_one σ hx.le) ?_
  refine not_lt.1 fun hlt => ?_
  have : ‖x‖ ≤ max ‖σ x‖ ‖σ x - x‖ :=
    calc ‖x‖ = ‖σ x + -(σ x - x)‖ := by congr 1; abel
      _ ≤ max ‖σ x‖ ‖-(σ x - x)‖ := IsUltrametricDist.norm_add_le_max _ _
      _ = max ‖σ x‖ ‖σ x - x‖ := by rw [norm_neg]
  rw [hx] at this
  exact absurd this (not_le.2 (max_lt hlt h))

/-- Degenerate case: `Γ(0) = Γ` and `K_0 = K`.
Catalogue: nt-con-totally-ramified-z-p-extension. -/
theorem layer_zero : E.layer 0 = ⊥ := by
  have := E.isGalois
  have h : E.galSubgroup 0 = ⊤ := by
    rw [eq_top_iff]
    intro σ _
    exact Subgroup.mem_comap.2 (MonoidHom.mem_range.2 ⟨E.galEquiv.toMulEquiv.toMonoidHom σ, by
      rw [powMonoidHom_apply, pow_zero, pow_one]⟩)
  rw [layer, h, InfiniteGalois.fixedField_bot]

/-- Characterisation: the layers increase, `K_n ⊆ K_m` for `n ≤ m`.
Catalogue: nt-con-totally-ramified-z-p-extension. -/
theorem layer_mono : Monotone E.layer := by
  intro n k hnk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hnk
  exact IntermediateField.fixedField_le fun σ hσ => by
    obtain ⟨y, hy⟩ := MonoidHom.mem_range.1 (Subgroup.mem_comap.1 hσ)
    exact Subgroup.mem_comap.2 (MonoidHom.mem_range.2 ⟨y ^ p ^ m, by
      rw [← hy, powMonoidHom_apply, powMonoidHom_apply, ← pow_mul, ← pow_add, Nat.add_comm m n]⟩)

omit [Fact p.Prime] in
/-- The `p^n`-th powers of `ℤ_p` (written multiplicatively) are `p^n ℤ_p`. -/
theorem range_powMonoidHom_eq_padicIntSubgroup [Fact p.Prime] (n : ℕ) :
    (powMonoidHom (p ^ n) : Multiplicative ℤ_[p] →* _).range =
      LieFiltration.padicIntSubgroup p n := by
  ext s
  rw [MonoidHom.mem_range, LieFiltration.mem_padicIntSubgroup_iff_dvd]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.toAdd, by rw [powMonoidHom_apply, toAdd_pow, nsmul_eq_mul, Nat.cast_pow]⟩
  · rintro ⟨c, hc⟩
    refine ⟨Multiplicative.ofAdd c, Multiplicative.toAdd.injective ?_⟩
    rw [powMonoidHom_apply, toAdd_pow, toAdd_ofAdd, hc, nsmul_eq_mul, Nat.cast_pow]

/-- `Γ(n)` is the preimage of `p^n ℤ_p` under `Γ ≅ ℤ_p`. -/
theorem galSubgroup_eq_comap (n : ℕ) : E.galSubgroup n =
    (LieFiltration.padicIntSubgroup p n).comap E.galEquiv.toMulEquiv.toMonoidHom := by
  rw [galSubgroup, range_powMonoidHom_eq_padicIntSubgroup]

/-- Characterisation: `[Γ : Γ(n)] = p^n`.
Catalogue: nt-con-totally-ramified-z-p-extension. -/
theorem index_galSubgroup (n : ℕ) : (E.galSubgroup n).index = p ^ n := by
  rw [galSubgroup_eq_comap, Subgroup.index_comap_of_surjective _ E.galEquiv.surjective,
    LieFiltration.index_padicIntSubgroup]

/-- Non-instance: `Γ(1) ≠ Γ`, i.e. the tower really starts, `K_1 ≠ K`.
Catalogue: nt-con-totally-ramified-z-p-extension. -/
theorem galSubgroup_one_ne_top : E.galSubgroup 1 ≠ ⊤ := fun h => by
  have h1 := E.index_galSubgroup 1
  rw [h, Subgroup.index_top, pow_one] at h1
  exact (Fact.out : p.Prime).one_lt.ne h1

/-- `Γ(n)` is closed in `Γ`. -/
theorem isClosed_galSubgroup (n : ℕ) : IsClosed (E.galSubgroup n : Set Gal(L/K)) := by
  rw [galSubgroup_eq_comap]
  exact (LieFiltration.isClosed_padicIntSubgroup p n).preimage E.galEquiv.continuous

/-- Characterisation: `[K_n : K] = p^n`.
Catalogue: nt-con-totally-ramified-z-p-extension. -/
theorem finrank_layer (n : ℕ) : Module.finrank K (E.layer n) = p ^ n := by
  have := E.isGalois
  rw [IntermediateField.finrank_eq_fixingSubgroup_index, layer,
    InfiniteGalois.fixingSubgroup_fixedField ⟨E.galSubgroup n, E.isClosed_galSubgroup n⟩,
    E.index_galSubgroup]

/-- `[K_{n+m} : K_n] = p^m`. -/
theorem relfinrank_layer (n m : ℕ) : (E.layer n).relfinrank (E.layer (n + m)) = p ^ m := by
  have h := IntermediateField.relfinrank_mul_relfinrank (bot_le : ⊥ ≤ E.layer n)
    (E.layer_mono (Nat.le_add_right n m))
  rw [IntermediateField.relfinrank_bot_left, IntermediateField.relfinrank_bot_left,
    E.finrank_layer, E.finrank_layer, pow_add] at h
  exact Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : p.Prime).pos n) h

variable [CharZero K]

/-- Characterisation: `R_n` is the identity on `K_n`.
Catalogue: nt-def-tate-s-normalized-trace-map. -/
theorem normalizedTrace_of_mem {n : ℕ} {x : L} (hx : x ∈ E.layer n) :
    (E.normalizedTrace n x : L) = x := by
  have := E.isGalois
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  exact congrArg Subtype.val
    (Algebra.normalizedTrace_algebraMap_apply_eq_self (E.layer n) L ⟨x, hx⟩)

/-- Characterisation: the normalisation `p^{-m}`, at any level: for `x ∈ K_{n+m}`,
`R_n(x) = p^{-m} Tr_{K_{n+m}/K_n}(x)`.
Catalogue: nt-def-tate-s-normalized-trace-map. -/
theorem normalizedTrace_eq_inv_pow_mul_trace {n m : ℕ} {x : L} (hx : x ∈ E.layer (n + m)) :
    (E.normalizedTrace n x : L) = ((p : L) ^ m)⁻¹ * algebraMap (E.layer n) L
      (Algebra.trace (E.layer n)
        (IntermediateField.extendScalars (E.layer_mono (Nat.le_add_right n m)))
        ⟨x, (IntermediateField.mem_extendScalars _).2 hx⟩) := by
  have := E.isGalois
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  set h := E.layer_mono (Nat.le_add_right n m)
  have hr : Module.finrank (E.layer n) (IntermediateField.extendScalars h) = p ^ m := by
    rw [← IntermediateField.relfinrank_eq_finrank_of_le, E.relfinrank_layer]
  have : FiniteDimensional (E.layer n) (IntermediateField.extendScalars h) :=
    Module.finite_of_finrank_pos (by rw [hr]; exact pow_pos (Fact.out : p.Prime).pos m)
  have key := (Algebra.normalizedTrace_intermediateField (E.layer n) L
    (E := IntermediateField.extendScalars h)
      ⟨x, (IntermediateField.mem_extendScalars _).2 hx⟩).trans
    (Algebra.normalizedTrace_eq_of_finiteDimensional_apply (E.layer n) _)
  rw [hr] at key
  simp only [normalizedTrace, key, smul_eq_mul, IntermediateField.coe_mul,
    IntermediateField.algebraMap_apply]
  congr 1
  push_cast
  rfl

/-- Characterisation: `R_n ∘ R_{n+k} = R_n` (transitivity of normalized traces).
Catalogue: nt-def-tate-s-normalized-trace-map. -/
theorem normalizedTrace_normalizedTrace (n k : ℕ) (x : L) :
    (E.normalizedTrace n (E.normalizedTrace (n + k) x : L) : L) = E.normalizedTrace n x := by
  have := E.isGalois
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  set F' := IntermediateField.extendScalars (E.layer_mono (Nat.le_add_right n k))
  have htr := Algebra.normalizedTrace_trans_apply (E.layer n) F' L x
  rw [← Algebra.normalizedTrace_intermediateField] at htr
  exact congrArg Subtype.val htr

/-- Characterisation: on `K_{n+1}`, `R*_{n+1}(x) = x - R_n(x)`.
Catalogue: nt-def-tate-s-normalized-trace-map. -/
theorem normalizedTraceIncr_of_mem {n : ℕ} {x : L} (hx : x ∈ E.layer (n + 1)) :
    E.normalizedTraceIncr n x = x - E.normalizedTrace n x := by
  show (E.normalizedTrace (n + 1) x : L) - (E.normalizedTrace n x : L) = _
  rw [E.normalizedTrace_of_mem hx]

/-- Characterisation: `R*_{n+1}` vanishes on `K_n`.
Catalogue: nt-def-tate-s-normalized-trace-map. -/
theorem normalizedTraceIncr_of_mem_layer {n : ℕ} {x : L} (hx : x ∈ E.layer n) :
    E.normalizedTraceIncr n x = 0 := by
  rw [E.normalizedTraceIncr_of_mem (E.layer_mono n.le_succ hx), E.normalizedTrace_of_mem hx,
    sub_self]

/-- Agreement: where `R_n` is uniformly continuous (Tate's estimate, Corollary A.92), an element
of `K_∞` lies in `X_n` iff `R_n` kills it.
Catalogue: nt-def-kernel-x-n-of-tate-s-normalized-trace-on-the-completed-z-p-t. -/
theorem coe_mem_normalizedTraceKernel_iff (n : ℕ)
    (hR : UniformContinuous fun x : L => (E.normalizedTrace n x : L)) (x : L) :
    (x : UniformSpace.Completion L) ∈ E.normalizedTraceKernel n ↔ E.normalizedTrace n x = 0 := by
  rw [normalizedTraceKernel, Set.mem_preimage, UniformSpace.Completion.map_coe hR,
    Set.mem_singleton_iff, (UniformSpace.Completion.coe_injective L).eq_iff]
  exact ZeroMemClass.coe_eq_zero

/-- Degenerate case: where `R_n` is uniformly continuous, `X_n ∩ K_n = 0`.
Catalogue: nt-def-kernel-x-n-of-tate-s-normalized-trace-on-the-completed-z-p-t. -/
theorem coe_mem_normalizedTraceKernel_iff_of_mem {n : ℕ}
    (hR : UniformContinuous fun x : L => (E.normalizedTrace n x : L)) {x : L}
    (hx : x ∈ E.layer n) : (x : UniformSpace.Completion L) ∈ E.normalizedTraceKernel n ↔ x = 0 := by
  rw [E.coe_mem_normalizedTraceKernel_iff n hR, ← ZeroMemClass.coe_eq_zero,
    E.normalizedTrace_of_mem hx]

/-- Characterisation: `X_n` is closed in `K̂_∞`.
Catalogue: nt-def-kernel-x-n-of-tate-s-normalized-trace-on-the-completed-z-p-t. -/
theorem isClosed_normalizedTraceKernel (n : ℕ) : IsClosed (E.normalizedTraceKernel n) :=
  isClosed_singleton.preimage UniformSpace.Completion.continuous_map

open UniformSpace UniformSpace.Completion in
/-- Characterisation: where `R_n` is uniformly continuous, `X_n` is a `K_n`-subspace of `K̂_∞`.
Catalogue: nt-def-kernel-x-n-of-tate-s-normalized-trace-on-the-completed-z-p-t. -/
theorem exists_submodule_normalizedTraceKernel (n : ℕ)
    (hR : UniformContinuous fun x : L => (E.normalizedTrace n x : L)) :
    ∃ X : Submodule (E.layer n) (UniformSpace.Completion L),
      (X : Set (UniformSpace.Completion L)) = E.normalizedTraceKernel n := by
  let g : L →ₗ[E.layer n] L := Algebra.linearMap (E.layer n) L ∘ₗ E.normalizedTrace n
  have hg : ∀ x, g x = (E.normalizedTrace n x : L) := fun _ => rfl
  have hc : Continuous (Completion.map fun x : L => (E.normalizedTrace n x : L)) :=
    UniformSpace.Completion.continuous_map
  have hadd : ∀ a b : UniformSpace.Completion L,
      Completion.map (fun x : L => (E.normalizedTrace n x : L)) (a + b) =
        Completion.map (fun x : L => (E.normalizedTrace n x : L)) a +
          Completion.map (fun x : L => (E.normalizedTrace n x : L)) b := fun a b => by
    refine induction_on₂ a b (isClosed_eq (hc.comp continuous_add)
      ((hc.comp continuous_fst).add (hc.comp continuous_snd))) fun a b => ?_
    rw [← coe_add, map_coe hR, map_coe hR, map_coe hR, ← coe_add, ← hg, ← hg, ← hg, map_add]
  have hsmul : ∀ (c : E.layer n) (a : UniformSpace.Completion L),
      Completion.map (fun x : L => (E.normalizedTrace n x : L)) (c • a) =
        c • Completion.map (fun x : L => (E.normalizedTrace n x : L)) a := fun c a => by
    show Completion.map (fun x : L => (E.normalizedTrace n x : L)) ((c : L) • a) =
      (c : L) • Completion.map (fun x : L => (E.normalizedTrace n x : L)) a
    refine induction_on a (isClosed_eq (hc.comp (continuous_const_smul (c : L)))
      ((continuous_const_smul (c : L)).comp hc)) fun a => ?_
    rw [← coe_smul, map_coe hR, map_coe hR, ← coe_smul, ← hg, ← hg]
    exact congrArg _ (map_smul g c a)
  refine ⟨{
    carrier := E.normalizedTraceKernel n
    zero_mem' := ?_
    add_mem' := ?_
    smul_mem' := ?_ }, rfl⟩
  · intro a b ha hb
    show Completion.map _ (a + b) = _
    rw [hadd, ha, hb, ← coe_add, add_zero]
  · show Completion.map _ ((0 : L) : UniformSpace.Completion L) = _
    rw [map_coe hR, ← hg, map_zero]
  · intro c a ha
    show Completion.map _ (c • a) = _
    rw [hsmul, ha]
    show (c : L) • ((0 : L) : UniformSpace.Completion L) = _
    rw [← coe_smul, smul_zero]

end ZpExtension

noncomputable section

namespace ZpExtension.PuiseuxWitness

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
def chi (j : ℕ) : ℂ := 2 * Real.pi * I * j

lemma twistHom_of_mem_Kf (j : ℕ) {x : HS} (hx : x ∈ Kf) : twistHom (chi j) x = x := by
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

lemma zeta_succ_pow (n : ℕ) : zeta p (n + 1) ^ p = zeta p n := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  rw [zeta, zeta, ← exp_nat_mul]
  congr 1
  push_cast
  field_simp
  ring

lemma twistHom_tau (j n : ℕ) : twistHom (chi j) (tau p n) = C (zeta p n) ^ j * tau p n := by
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

/-- The tower `L = K(t^{1/p^n} : n ∈ ℕ)`, as an intermediate field of `HS / K`. -/
def Lf : IntermediateField Kf HS := IntermediateField.adjoin Kf (Set.range (tau p))

/-- `τ_n` as an element of `L`. -/
def tauL (n : ℕ) : Lf p := ⟨tau p n, IntermediateField.subset_adjoin _ _ ⟨n, rfl⟩⟩

/-- `t` as an element of `K`. -/
def teeK : Kf := ⟨tee, tee_mem_Kf⟩

/-- `ζ_n` as an element of `K`. -/
def zetaK (n : ℕ) : Kf := ⟨C (zeta p n), C_mem_Kf _⟩

lemma isIntegral_tau (n : ℕ) : IsIntegral Kf (tau p n) := by
  refine ⟨Polynomial.X ^ (p ^ n) - Polynomial.C teeK,
    Polynomial.monic_X_pow_sub_C _ (pow_ne_zero _ hp.out.ne_zero), ?_⟩
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, tau_pow]
  exact sub_eq_zero.2 rfl

lemma isAlgebraic_Lf : Algebra.IsAlgebraic Kf (Lf p) :=
  IntermediateField.isAlgebraic_adjoin (by rintro _ ⟨n, rfl⟩; exact isIntegral_tau p n)

lemma X_pow_sub_C_splits (n : ℕ) : ((Polynomial.X ^ (p ^ n) - Polynomial.C teeK).map
    (algebraMap Kf (Lf p))).Splits := by
  rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  have hζ : IsPrimitiveRoot (algebraMap Kf (Lf p) (zetaK p n)) (p ^ n) :=
    (C_zeta_prim p n).of_map_of_injective (f := (Lf p).val) Subtype.val_injective
  refine X_pow_sub_C_splits_of_isPrimitiveRoot hζ (α := tauL p n) ?_
  exact Subtype.ext (by simp [tauL, tau_pow, teeK]; rfl)

instance normal_Lf : Normal Kf (Lf p) := by
  have key : ∀ x ∈ Set.range (tau p), IsIntegral Kf x ∧
      ((minpoly Kf x).map (algebraMap Kf (Lf p))).Splits := by
    rintro _ ⟨n, rfl⟩
    refine ⟨isIntegral_tau p n, (X_pow_sub_C_splits p n).of_dvd ?_
      (Polynomial.map_dvd _ (minpoly.dvd _ _ ?_))⟩
    · exact (Polynomial.map_ne_zero (Polynomial.X_pow_sub_C_ne_zero
        (pow_pos hp.out.pos _) _))
    · simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, tau_pow]
      exact sub_eq_zero.2 rfl
  have := isAlgebraic_Lf p
  refine ⟨fun x => ?_⟩
  rw [IntermediateField.minpoly_eq]
  exact IntermediateField.splits_of_mem_adjoin Kf HS key x.2

instance isGalois_Lf : IsGalois Kf (Lf p) := by
  have := isAlgebraic_Lf p
  have : Algebra.IsSeparable Kf (Lf p) := Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact ⟨⟩

instance normedAlgebra_Lf : NormedAlgebra Kf (Lf p) where
  norm_smul_le c x := by
    show ‖((c • x : Lf p) : HS)‖ ≤ ‖((c : Kf) : HS)‖ * ‖((x : Lf p) : HS)‖
    rw [IntermediateField.coe_smul, Algebra.smul_def, norm_mul]
    rfl

variable {p}

lemma tauL_pow (n : ℕ) : tauL p n ^ (p ^ n) = algebraMap Kf (Lf p) teeK :=
  Subtype.ext (by simp [tauL, tau_pow, teeK]; rfl)

lemma exists_expo (σ : Lf p ≃ₐ[Kf] Lf p) (n : ℕ) :
    ∃ i < p ^ n, (σ (tauL p n) : HS) = C (zeta p n) ^ i * tau p n := by
  have h1 : (σ (tauL p n) : HS) ^ (p ^ n) = tee := by
    rw [← IntermediateField.coe_pow, ← map_pow, tauL_pow, σ.commutes]
    rfl
  have h2 : ((σ (tauL p n) : HS) / tau p n) ^ (p ^ n) = 1 := by
    rw [div_pow, h1, tau_pow, div_self tee_ne_zero]
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  obtain ⟨i, hi, h⟩ := (C_zeta_prim p n).eq_pow_of_pow_eq_one h2
  exact ⟨i, hi, by rw [h, div_mul_cancel₀ _ (tau_ne_zero p n)]⟩

/-- The exponent `e_n(σ)` with `σ(τ_n) = ζ_n^{e_n(σ)} τ_n`. -/
def expo (σ : Lf p ≃ₐ[Kf] Lf p) (n : ℕ) : ℕ := (exists_expo σ n).choose

lemma expo_spec (σ : Lf p ≃ₐ[Kf] Lf p) (n : ℕ) :
    (σ (tauL p n) : HS) = C (zeta p n) ^ expo σ n * tau p n :=
  (exists_expo σ n).choose_spec.2

lemma dvd_of_eq {n i j : ℕ} (h : C (zeta p n) ^ i * tau p n = C (zeta p n) ^ j * tau p n) :
    (p : ℤ) ^ n ∣ (i : ℤ) - j := by
  have h' := mul_right_cancel₀ (tau_ne_zero p n) h
  have hne : (C (zeta p n) : HS) ≠ 0 :=
    (C_zeta_prim p n).ne_zero (pow_ne_zero _ hp.out.ne_zero)
  have := (C_zeta_prim p n).zpow_eq_one_iff_dvd ((i : ℤ) - j)
  push_cast at this
  rw [← this, zpow_sub₀ hne, zpow_natCast, zpow_natCast, h', div_self (pow_ne_zero _ hne)]

lemma expo_mul (σ τ : Lf p ≃ₐ[Kf] Lf p) (n : ℕ) :
    (p : ℤ) ^ n ∣ (expo (σ * τ) n : ℤ) - (expo σ n + expo τ n : ℕ) := by
  have h : τ (tauL p n) = algebraMap Kf (Lf p) (zetaK p n ^ expo τ n) * tauL p n :=
    Subtype.ext (by rw [expo_spec]; rfl)
  apply dvd_of_eq
  rw [← expo_spec, AlgEquiv.mul_apply, h, map_mul, σ.commutes, IntermediateField.coe_mul,
    expo_spec, pow_add]
  change C (zeta p n) ^ expo τ n * _ = _
  ring

lemma expo_succ (σ : Lf p ≃ₐ[Kf] Lf p) (n : ℕ) :
    (p : ℤ) ^ n ∣ (expo σ (n + 1) : ℤ) - expo σ n := by
  have h : tauL p n = tauL p (n + 1) ^ p :=
    Subtype.ext (by simpa [tauL] using (tau_pow_add p n 1).symm)
  apply dvd_of_eq
  rw [← expo_spec, h, map_pow, IntermediateField.coe_pow, expo_spec, mul_pow, ← pow_mul,
    mul_comm (expo σ (n + 1)) p, pow_mul, ← map_pow (C : ℂ →+* HS) (zeta p (n + 1)) p,
    zeta_succ_pow]
  congr 1
  simpa using (tau_pow_add p n 1).symm

/-- The twist by `ζ^j` as a `K`-algebra automorphism of `HS`. -/
def twistAlgEquiv (j : ℕ) : HS ≃ₐ[Kf] HS :=
  AlgEquiv.ofRingEquiv (f := twistEquiv (chi j)) (fun c => twistHom_of_mem_Kf j c.2)

lemma twistAlgEquiv_apply (j : ℕ) (x : HS) : twistAlgEquiv j x = twistHom (chi j) x := rfl

variable (p) in
lemma tau_mem_adjoin {m N : ℕ} (h : m ≤ N) :
    tau p m ∈ IntermediateField.adjoin Kf {tau p N} := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← tau_pow_add p m d]
  exact pow_mem (IntermediateField.mem_adjoin_simple_self _ _) _

omit hp in
variable (p) in
lemma adjoin_tau_le_Lf (n : ℕ) : IntermediateField.adjoin Kf {tau p n} ≤ Lf p :=
  IntermediateField.adjoin_simple_le_iff.2 (tauL p n).2

lemma exists_mem_adjoin_tau (x : Lf p) :
    ∃ n, (x : HS) ∈ IntermediateField.adjoin Kf {tau p n} := by
  classical
  obtain ⟨T, hT, hx⟩ := IntermediateField.exists_finset_of_mem_adjoin x.2
  suffices ∃ N, (T : Set HS) ⊆ IntermediateField.adjoin Kf {tau p N} by
    obtain ⟨N, hN⟩ := this
    exact ⟨N, IntermediateField.adjoin_le_iff.2 hN hx⟩
  clear hx
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a T _ ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at hT
    obtain ⟨⟨m, rfl⟩, hT⟩ := hT
    obtain ⟨N, hN⟩ := ih hT
    refine ⟨max m N, ?_⟩
    rw [Finset.coe_insert, Set.insert_subset_iff]
    refine ⟨tau_mem_adjoin p (le_max_left _ _), hN.trans ?_⟩
    exact IntermediateField.adjoin_simple_le_iff.2 (tau_mem_adjoin p (le_max_right _ _))

lemma apply_eq_twist (σ : Lf p ≃ₐ[Kf] Lf p) {n : ℕ} (x : Lf p)
    (hx : (x : HS) ∈ IntermediateField.adjoin Kf {tau p n}) :
    (σ x : HS) = twistHom (chi (expo σ n)) x := by
  set E := IntermediateField.adjoin Kf {tau p n}
  let φ₁ : E →ₐ[Kf] HS :=
    (Lf p).val.comp (σ.toAlgHom.comp (IntermediateField.inclusion (adjoin_tau_le_Lf p n)))
  let φ₂ : E →ₐ[Kf] HS := (twistAlgEquiv (expo σ n)).toAlgHom.comp E.val
  have h : φ₁ = φ₂ := by
    refine IntermediateField.adjoin_algHom_ext Kf fun y hy => ?_
    rw [Set.mem_singleton_iff] at hy
    subst hy
    change (σ (tauL p n) : HS) = twistHom (chi (expo σ n)) (tau p n)
    rw [expo_spec, twistHom_tau]
  exact congrArg (fun φ => φ ⟨x, hx⟩) h

lemma norm_sub_lt_one (σ : Lf p ≃ₐ[Kf] Lf p) (x : Lf p) (hx : ‖x‖ ≤ 1) :
    ‖σ x - x‖ < 1 := by
  obtain ⟨n, hn⟩ := exists_mem_adjoin_tau x
  have hx' : ‖(x : HS)‖ ≤ 1 := hx
  show ‖((σ x - x : Lf p) : HS)‖ < 1
  rw [show ((σ x - x : Lf p) : HS) = (σ x : HS) - x from rfl, apply_eq_twist σ x hn]
  refine norm_lt_one_of_coeff fun q hq => ?_
  rw [coeff_sub, twistHom_coeff]
  rcases hq.lt_or_eq with hq | rfl
  · simp [coeff_eq_zero_of_norm_le_one hx' hq]
  · simp

/-- `σ ↦ lim e_n(σ) ∈ ℤ_p`. -/
def galToZp (σ : Lf p ≃ₐ[Kf] Lf p) : ℤ_[p] :=
  PadicInt.ofIntSeq _
    (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (fun n => (expo σ n : ℤ)) p (expo_succ σ))

lemma toZModPow_galToZp (σ : Lf p ≃ₐ[Kf] Lf p) (n : ℕ) :
    PadicInt.toZModPow n (galToZp σ) = ((expo σ n : ℤ) : ZMod (p ^ n)) :=
  PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub _ p (expo_succ σ) n

lemma toZModPow_galToZp_eq_iff (σ : Lf p ≃ₐ[Kf] Lf p) (n : ℕ) (a : ℤ_[p]) (k : ℤ)
    (ha : PadicInt.toZModPow n a = (k : ZMod (p ^ n))) :
    PadicInt.toZModPow n (galToZp σ) = PadicInt.toZModPow n a ↔
      (p : ℤ) ^ n ∣ (expo σ n : ℤ) - k := by
  rw [toZModPow_galToZp, ha, ZMod.intCast_eq_intCast_iff_dvd_sub, ← dvd_neg, neg_sub]
  push_cast
  rfl

variable (p) in
/-- The continuous homomorphism `Gal(L/K) → ℤ_p`. -/
def galHom : (Lf p ≃ₐ[Kf] Lf p) →* Multiplicative ℤ_[p] where
  toFun σ := Multiplicative.ofAdd (galToZp σ)
  map_one' := by
    rw [ofAdd_eq_one]
    refine PadicInt.ext_of_toZModPow.1 fun n => ?_
    rw [toZModPow_galToZp_eq_iff 1 n 0 0 (by simp)]
    apply dvd_of_eq
    rw [← expo_spec, pow_zero, one_mul]
    rfl
  map_mul' σ τ := by
    rw [← ofAdd_add]
    congr 1
    refine PadicInt.ext_of_toZModPow.1 fun n => ?_
    rw [toZModPow_galToZp_eq_iff _ n _ ((expo σ n + expo τ n : ℕ) : ℤ)]
    · exact expo_mul σ τ n
    · simp [toZModPow_galToZp]

lemma galHom_apply (σ : Lf p ≃ₐ[Kf] Lf p) :
    galHom p σ = Multiplicative.ofAdd (galToZp σ) := rfl

/-- `K(τ_n)` as an intermediate field of `L / K`. -/
def layerL (n : ℕ) : IntermediateField Kf (Lf p) := IntermediateField.adjoin Kf {tauL p n}

instance (n : ℕ) : FiniteDimensional Kf (layerL (p := p) n) := by
  have := isAlgebraic_Lf p
  exact IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)

lemma dvd_expo_of_fix (σ : Lf p ≃ₐ[Kf] Lf p) (n : ℕ) (h : σ (tauL p n) = tauL p n) :
    (p : ℤ) ^ n ∣ (expo σ n : ℤ) := by
  have := dvd_of_eq (p := p) (n := n) (i := expo σ n) (j := 0)
    (by rw [← expo_spec, h, pow_zero, one_mul]; rfl)
  simpa using this

lemma fix_of_dvd_expo (σ : Lf p ≃ₐ[Kf] Lf p) (n : ℕ) (h : (p : ℤ) ^ n ∣ (expo σ n : ℤ)) :
    σ (tauL p n) = tauL p n := by
  apply Subtype.ext
  rw [expo_spec, ((C_zeta_prim p n).pow_eq_one_iff_dvd _).2 (by exact_mod_cast h), one_mul]
  rfl

lemma galHom_continuous : Continuous (galHom p) := by
  apply continuous_of_continuousAt_one
  rw [ContinuousAt, map_one]
  change Filter.Tendsto (fun σ => galToZp σ) (nhds 1) (nhds (0 : ℤ_[p]))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p hε
  filter_upwards [(IntermediateField.fixingSubgroup_isOpen (layerL (p := p) n)).mem_nhds
    (one_mem _)] with σ hσ
  have hfix : σ (tauL p n) = tauL p n :=
    hσ ⟨tauL p n, IntermediateField.mem_adjoin_simple_self _ _⟩
  rw [dist_zero_right]
  refine lt_of_le_of_lt ?_ hn
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
    toZModPow_galToZp, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact_mod_cast dvd_expo_of_fix σ n hfix

lemma galHom_injective : Function.Injective (galHom p) := by
  refine (injective_iff_map_eq_one (galHom p)).2 fun σ hσ => ?_
  rw [galHom_apply, ofAdd_eq_one] at hσ
  have hfix : ∀ n, σ (tauL p n) = tauL p n := fun n => by
    apply fix_of_dvd_expo
    have := congrArg (PadicInt.toZModPow n) hσ
    rw [toZModPow_galToZp, map_zero, ZMod.intCast_zmod_eq_zero_iff_dvd] at this
    exact_mod_cast this
  have h : (Lf p).val.comp σ.toAlgHom = (Lf p).val := by
    refine IntermediateField.adjoin_algHom_ext Kf fun y hy => ?_
    obtain ⟨n, rfl⟩ := hy
    exact congrArg Subtype.val (hfix n)
  refine AlgEquiv.ext fun x => Subtype.ext ?_
  exact congrArg (fun φ => φ x) h

variable (p) in
/-- The topological generator `γ`: the twist by `ζ_n` on every `τ_n`. -/
def gamma : Lf p ≃ₐ[Kf] Lf p := (twistAlgEquiv 1).restrictNormal (Lf p)

lemma galToZp_gamma : galToZp (gamma p) = 1 := by
  refine PadicInt.ext_of_toZModPow.1 fun n => ?_
  rw [toZModPow_galToZp_eq_iff _ n 1 1 (by simp)]
  apply dvd_of_eq
  rw [← expo_spec, ← twistHom_tau, gamma]
  exact AlgEquiv.restrictNormal_commutes (twistAlgEquiv 1) (Lf p) (tauL p n)

lemma galHom_surjective : Function.Surjective (galHom p) := by
  have hcont : Continuous (galToZp (p := p)) := continuous_toAdd.comp (galHom_continuous (p := p))
  have hclosed : IsClosed (Set.range (galToZp (p := p))) := (isCompact_range hcont).isClosed
  have hint : ∀ k : ℤ, (k : ℤ_[p]) ∈ Set.range (galToZp (p := p)) := fun k => by
    refine ⟨gamma p ^ k, ?_⟩
    have := map_zpow (galHom p) (gamma p) k
    rw [galHom_apply, galHom_apply, galToZp_gamma] at this
    rw [← toAdd_ofAdd (galToZp _), this]
    simp
  intro a
  have : a.toAdd ∈ Set.range (galToZp (p := p)) :=
    PadicInt.denseRange_intCast.induction_on a.toAdd hclosed hint
  obtain ⟨σ, hσ⟩ := this
  exact ⟨σ, by rw [galHom_apply, hσ]; rfl⟩

variable (p) in
/-- `Gal(L/K) ≃ₜ* ℤ_p`: a continuous bijection from a compact group onto a Hausdorff one. -/
def puiseuxGalEquiv : (Lf p ≃ₐ[Kf] Lf p) ≃ₜ* Multiplicative ℤ_[p] :=
  let e := MulEquiv.ofBijective (galHom p) ⟨galHom_injective, galHom_surjective⟩
  { e with
    continuous_toFun := galHom_continuous
    continuous_invFun :=
      (Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) galHom_continuous).symm.continuous }

end ZpExtension.PuiseuxWitness

namespace ZpExtension

open PuiseuxWitness in
/-- The totally ramified `ℤ_p`-extension `ℂ((t))(t^{1/p^∞}) / ℂ((t))`: `Gal ≃ₜ* ℤ_p` through
the Kummer exponents on `t^{1/p^n}`, every automorphism a coefficientwise twist fixing the
residue field `ℂ`.
Catalogue: nt-con-totally-ramified-z-p-extension. -/
def puiseux (p : ℕ) [Fact p.Prime] : ZpExtension p Kf (Lf p) where
  isGalois := inferInstance
  galEquiv := puiseuxGalEquiv p
  totallyRamified := norm_sub_lt_one

/-- The inhabitant (at `p = 3`): `ℂ((t))(t^{1/3^∞}) / ℂ((t))`, a totally ramified extension
with `Gal ≃ₜ* ℤ_3` (equal-characteristic-zero analogue of Fontaine–Ouyang §A.4.2's `K_∞ / K`).
Catalogue: nt-con-totally-ramified-z-p-extension. -/
def puiseux_prepWitness : ZpExtension 3 PuiseuxWitness.Kf (PuiseuxWitness.Lf 3) :=
  puiseux 3

/-- Non-degeneracy of the inhabitant: the twist `γ` goes to the topological generator `1` of
`ℤ_3` under `galEquiv`, so `Γ` is not trivial.
Catalogue: nt-con-totally-ramified-z-p-extension. -/
theorem puiseux_prepWitness_galEquiv_gamma :
    puiseux_prepWitness.galEquiv (PuiseuxWitness.gamma 3) = Multiplicative.ofAdd 1 := by
  show Multiplicative.ofAdd (PuiseuxWitness.galToZp (PuiseuxWitness.gamma 3)) = _
  rw [PuiseuxWitness.galToZp_gamma]

end ZpExtension

end

namespace LocalFieldRamificationFiltrationFallback

open Ideal ZpExtension.PuiseuxWitness

/-- Test for `Ideal.herbrandFun` (fallback `0`): for finite `G` the guard `|G_0| ≠ 0` holds,
and `φ(-1) = -1 ≠ 0`. -/
theorem herbrandFun_neg_one_ne_fallback {B : Type*} [CommRing B] (G : Type*) [Group G]
    [Finite G] [MulSemiringAction G B] (P : Ideal B) :
    herbrandFun G P (-1) = -1 ∧ herbrandFun G P (-1) ≠ 0 := by
  have h := herbrandFun_of_mem_Icc (G := G) P (u := -1) ⟨le_rfl, by norm_num⟩
  exact ⟨h, by rw [h]; norm_num⟩

/-- Test for `ZpExtension.PuiseuxWitness.tau` (fallback `1`): for `p = 3` the guard
`3 ^ 1 ≠ 0` holds, and `τ_1 = t^{1/3} ≠ 1`. -/
theorem tau_three_one_ne_fallback :
    tau 3 1 = HahnSeries.single ((3 : ℚ)⁻¹) 1 ∧ tau 3 1 ≠ 1 := by
  refine ⟨by simp [tau], fun h => ?_⟩
  have h0 := congrArg (fun x : HS => x.coeff 0) h
  simp [tau] at h0

/-- Test for `ZpExtension.PuiseuxWitness.zeta` (fallback `1`): for `p = 3` the guard
`3 ^ 1 ≠ 0` holds, and `ζ_1 = exp (2πi/3)` is a primitive cube root of unity, so `ζ_1 ≠ 1`. -/
theorem zeta_three_one_ne_fallback :
    zeta 3 1 = Complex.exp (2 * Real.pi * Complex.I / 3) ∧ zeta 3 1 ≠ 1 := by
  refine ⟨by simp [zeta], ?_⟩
  exact (zeta_prim 3 1).ne_one (by norm_num)

end LocalFieldRamificationFiltrationFallback
