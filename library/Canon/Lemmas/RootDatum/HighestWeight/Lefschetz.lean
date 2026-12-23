import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The raising operator of a lowering operator of Lefschetz type

A lowering operator `f` on a graded space is of Lefschetz type along a functional `c` and a step
`α` with `c α = 2` when its `n`th power is bijective from a weight with value `n ≥ 0` to the
mirror weight.  Such an operator has exactly one raising operator `e` with
`e f - f e = c μ` on the weight `μ`, as in a representation of `sl₂`; the fields are those of
`RootPairing.Base.WeightRep` for one simple root.  No division is used for existence: on a
weight with value `n ≥ 0` the vector `x` has a unique `y` one step up with
`f^(n+2) y = f^(n+1) x`, and `e x = f (e y) + (n + 2) • y`.

## Main results

* `RootDatum.IsLefschetz.exists_raising`: the raising operator exists.
* `RootDatum.IsLefschetz.raising_unique`: it is unique.
* `RootDatum.IsLefschetz.raising_apply_mem`: it preserves the graded subspaces that have the same
  property.
* `RootDatum.IsLefschetz.e_pow_succ_eq_zero_iff`: on a weight with value `-m` its power `m + 1`
  kills exactly the vectors that `f` kills.
-/

noncomputable section

namespace RootDatum

variable {k X V : Type*} [Field k] [AddCommGroup X] [AddCommGroup V] [Module k V]

/-- A lowering operator whose powers are bijective between mirror weights. -/
structure IsLefschetz (wt : X → Submodule k V) (c : X →+ ℤ) (α : X) (f : Module.End k V) :
    Prop where
  two : c α = 2
  iSupIndep_wt : iSupIndep wt
  iSup_wt : ⨆ μ, wt μ = ⊤
  f_mem : ∀ μ, ∀ x ∈ wt μ, f x ∈ wt (μ - α)
  bijOn : ∀ μ (n : ℕ), c μ = n → Set.BijOn (f ^ n) (wt μ) (wt (μ - n • α))

namespace IsLefschetz

variable {wt : X → Submodule k V} {c : X →+ ℤ} {α : X} {f e : Module.End k V}
  (hf : IsLefschetz wt c α f)

include hf

/-- The powers of `f` lower the weight. -/
theorem f_pow_mem {μ : X} {x : V} (hx : x ∈ wt μ) :
    ∀ n : ℕ, (f ^ n) x ∈ wt (μ - n • α)
  | 0 => by simpa using hx
  | n + 1 => by
    rw [pow_succ', Module.End.mul_apply, succ_nsmul, ← sub_sub]
    exact hf.f_mem _ _ (f_pow_mem hx n)

/-- The value of a weight moved up. -/
theorem c_add (μ : X) : c (μ + α) = c μ + 2 := by rw [map_add, hf.two]

/-- The value of a weight moved down. -/
theorem c_sub (μ : X) : c (μ - α) = c μ - 2 := by rw [map_sub, hf.two]

/-- The value of a weight moved up several steps. -/
theorem c_add_nsmul (μ : X) (n : ℕ) : c (μ + n • α) = c μ + 2 * n := by
  rw [map_add, map_nsmul, hf.two, nsmul_eq_mul, mul_comm]

/-- Powers of `f` of the mirror exponent are injective. -/
theorem eq_zero_of_f_pow {μ : X} {x : V} (hx : x ∈ wt μ) {n : ℕ} (hn : c μ = n)
    (h : (f ^ n) x = 0) : x = 0 :=
  (hf.bijOn μ n hn).injOn hx (zero_mem (wt μ)) (by rw [h, map_zero])

/-- Linear maps given on the weights combine. -/
theorem exists_extend (g : ∀ μ, wt μ →ₗ[k] V) :
    ∃ G : Module.End k V, ∀ μ (x : wt μ), G x = g μ x := by
  classical
  have hint : DirectSum.IsInternal wt :=
    DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top wt |>.2
      ⟨hf.iSupIndep_wt, hf.iSup_wt⟩
  refine ⟨(DirectSum.toModule k X V g).comp
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap wt) hint).symm.toLinearMap, fun μ x => ?_⟩
  have h : (LinearEquiv.ofBijective (DirectSum.coeLinearMap wt) hint).symm x =
      DirectSum.lof k X (fun ν => wt ν) μ x :=
    (LinearEquiv.symm_apply_eq _).2 (DirectSum.coeLinearMap_of wt μ x).symm
  simp [h]

/-- Linear maps into a mirror weight lift uniquely along the power of `f`. -/
theorem exists_lift {W : Type*} [AddCommGroup W] [Module k W] {μ ν : X} {n : ℕ} (hn : c μ = n)
    (hν : μ - n • α = ν) (g : W →ₗ[k] V) (hg : ∀ w, g w ∈ wt ν) :
    ∃ L : W →ₗ[k] wt μ, ∀ w, (f ^ n) (L w) = g w := by
  subst hν
  let F : wt μ →ₗ[k] wt (μ - n • α) := (f ^ n).restrict fun x hx => hf.f_pow_mem hx n
  have hF : Function.Bijective F := by
    refine ⟨fun a b h => Subtype.ext ((hf.bijOn μ n hn).injOn a.2 b.2 (congrArg Subtype.val h)),
      fun z => ?_⟩
    obtain ⟨x, hx, hxz⟩ := (hf.bijOn μ n hn).surjOn z.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxz⟩
  refine ⟨(LinearEquiv.ofBijective F hF).symm.toLinearMap.comp (g.codRestrict _ hg), fun w => ?_⟩
  exact congrArg Subtype.val
    ((LinearEquiv.ofBijective F hF).apply_symm_apply (g.codRestrict _ hg w))

variable [FiniteDimensional k V]

/-- The values of the weights that occur are bounded. -/
theorem exists_bound : ∃ B : ℕ, ∀ μ, B ≤ (c μ).natAbs → wt μ = ⊥ := by
  have hfin := Submodule.finite_ne_bot_of_iSupIndep hf.iSupIndep_wt
  obtain ⟨B, hB⟩ := (hfin.image fun μ => (c μ).natAbs).bddAbove
  refine ⟨B + 1, fun μ hμ => ?_⟩
  by_contra h
  have : (c μ).natAbs ≤ B := hB ⟨μ, h, rfl⟩
  omega

/-- Downward induction on the weights. -/
theorem induction_down {Q : X → Prop} (h0 : ∀ μ, wt μ = ⊥ → Q μ)
    (h1 : ∀ μ, Q (μ + α) → Q μ) (μ : X) : Q μ := by
  obtain ⟨B, hB⟩ := hf.exists_bound
  suffices ∀ N : ℕ, ∀ μ, (B : ℤ) ≤ c μ + N → Q μ from
    this ((B : ℤ) - c μ).toNat μ (by omega)
  intro N
  induction N with
  | zero => exact fun μ hμ => h0 μ (hB μ (by omega))
  | succ N ih => exact fun μ hμ => h1 μ (ih _ (by rw [hf.c_add]; omega))

/-- Upward induction on the weights. -/
theorem induction_up {Q : X → Prop} (h0 : ∀ μ, wt μ = ⊥ → Q μ)
    (h1 : ∀ μ, Q (μ - α) → Q μ) (μ : X) : Q μ := by
  obtain ⟨B, hB⟩ := hf.exists_bound
  suffices ∀ N : ℕ, ∀ μ, c μ + B ≤ (N : ℤ) → Q μ from
    this (c μ + B).toNat μ (by omega)
  intro N
  induction N with
  | zero => exact fun μ hμ => h0 μ (hB μ (by omega))
  | succ N ih => exact fun μ hμ => h1 μ (ih _ (by rw [hf.c_sub]; omega))

/-- An operator that follows the recursion on the weights of value at least zero. -/
theorem exists_recursion :
    ∃ G : Module.End k V, (∀ μ, ∀ x ∈ wt μ, 0 ≤ c μ → G x ∈ wt (μ + α)) ∧
      ∀ μ (n : ℕ), c μ = n → ∀ x ∈ wt μ, ∀ y ∈ wt (μ + α),
        (f ^ (n + 2)) y = (f ^ (n + 1)) x → G x = f (G y) + ((n + 2 : ℕ) : k) • y := by
  obtain ⟨B, hB⟩ := hf.exists_bound
  suffices ∀ N : ℕ, ∃ G : Module.End k V,
      (∀ μ, ∀ x ∈ wt μ, 0 ≤ c μ → G x ∈ wt (μ + α)) ∧
      ∀ μ (n : ℕ), B ≤ n + N → c μ = n → ∀ x ∈ wt μ, ∀ y ∈ wt (μ + α),
        (f ^ (n + 2)) y = (f ^ (n + 1)) x → G x = f (G y) + ((n + 2 : ℕ) : k) • y by
    obtain ⟨G, h1, h2⟩ := this B
    exact ⟨G, h1, fun μ n => h2 μ n (by omega)⟩
  intro N
  induction N with
  | zero =>
    refine ⟨0, fun μ x _ _ => by simp, fun μ n hn hc x _ y hy _ => ?_⟩
    have h0 : wt (μ + α) = ⊥ := hB _ (by rw [hf.c_add, hc]; omega)
    rw [h0, Submodule.mem_bot] at hy
    simp [hy]
  | succ N ih =>
    obtain ⟨G, hGmem, hG⟩ := ih
    have key : ∀ μ, ∃ g : wt μ →ₗ[k] V, (∀ x, g x ∈ wt (μ + α)) ∧ ∀ n : ℕ, c μ = n →
        ∀ x : wt μ, ∀ y ∈ wt (μ + α), (f ^ (n + 2)) y = (f ^ (n + 1)) x →
          g x = f (G y) + ((n + 2 : ℕ) : k) • y := by
      intro μ
      by_cases hn : ∃ n : ℕ, c μ = n
      · obtain ⟨n, hn⟩ := hn
        have hc : c (μ + α) = (n + 2 : ℕ) := by rw [hf.c_add, hn]; omega
        obtain ⟨L, hL⟩ := hf.exists_lift (μ := μ + α) (ν := μ - (n + 1) • α) hc
          (by rw [succ_nsmul α (n + 1)]; abel) ((f ^ (n + 1)).comp (wt μ).subtype)
          fun x => hf.f_pow_mem x.2 (n + 1)
        refine ⟨(f.comp G + ((n + 2 : ℕ) : k) • LinearMap.id).comp ((wt (μ + α)).subtype.comp L),
          fun x => ?_, fun m hm x y hy h => ?_⟩
        · refine add_mem ?_ (Submodule.smul_mem _ _ (L x).2)
          have := hf.f_mem _ _ (hGmem _ _ (L x).2 (by omega))
          simpa using this
        · obtain rfl : m = n := by omega
          have hLy : (L x : V) = y :=
            (hf.bijOn _ _ hc).injOn (L x).2 hy ((hL x).trans h.symm)
          simp [hLy]
      · exact ⟨0, fun x => by simp, fun n h => absurd ⟨n, h⟩ hn⟩
    choose g hgmem hg using key
    obtain ⟨G', hG'⟩ := hf.exists_extend g
    refine ⟨G', fun μ x hx _ => by rw [hG' μ ⟨x, hx⟩]; exact hgmem μ _, fun μ n hn hc x hx y hy h =>
      ?_⟩
    have hy' : G' y = G y := by
      have hc' : c (μ + α) = (n + 2 : ℕ) := by rw [hf.c_add, hc]; omega
      have hc'' : c (μ + α + α) = (n + 2 + 2 : ℕ) := by rw [hf.c_add, hc']; omega
      obtain ⟨z, hz, hzy⟩ := (hf.bijOn _ _ hc'').surjOn
        (show (f ^ (n + 2 + 1)) y ∈ wt (μ + α + α - (n + 2 + 2) • α) by
          convert hf.f_pow_mem hy (n + 2 + 1) using 2
          rw [succ_nsmul α (n + 2 + 1)]
          abel)
      rw [hG' _ ⟨y, hy⟩, hg _ _ hc' ⟨y, hy⟩ z hz hzy, hG _ _ (by omega) hc' y hy z hz hzy]
    rw [hG' μ ⟨x, hx⟩, hg μ n hc ⟨x, hx⟩ y hy h, hy']

omit [FiniteDimensional k V] in
/-- The commutator on the weights of value at most zero. -/
theorem commutator_of_nonpos {G : Module.End k V} {g : ∀ μ, wt μ →ₗ[k] V}
    (hG : ∀ μ (n : ℕ), c μ = n → ∀ x ∈ wt μ, ∀ y ∈ wt (μ + α),
      (f ^ (n + 2)) y = (f ^ (n + 1)) x → G x = f (G y) + ((n + 2 : ℕ) : k) • y)
    (hg : ∀ μ (m : ℕ), c μ = -(m : ℤ) → ∀ x : wt μ, ∀ z ∈ wt (μ + m • α), (f ^ m) z = x →
      g μ x = (f ^ m) (G z) + (m : k) • (f ^ (m - 1)) z)
    {μ : X} {x : V} (hx : x ∈ wt μ) {m : ℕ} (hm : c μ = -(m : ℤ))
    (h₁ : f x ∈ wt (μ - α)) :
    g (μ - α) ⟨f x, h₁⟩ = f (g μ ⟨x, hx⟩) + (c μ : k) • x := by
  have hν : c (μ + m • α) = m := by rw [hf.c_add_nsmul, hm]; omega
  obtain ⟨z, hz, hzx⟩ := (hf.bijOn _ m hν).surjOn
    (show x ∈ wt (μ + m • α - m • α) by rwa [add_sub_cancel_right])
  have hν' : c (μ + m • α + α) = (m + 2 : ℕ) := by rw [hf.c_add, hν]; omega
  obtain ⟨w, hw, hwz⟩ := (hf.bijOn _ _ hν').surjOn
    (show (f ^ (m + 1)) z ∈ wt (μ + m • α + α - (m + 2) • α) by
      convert hf.f_pow_mem hz (m + 1) using 2
      rw [succ_nsmul α (m + 1)]; abel)
  have hfx : f x = (f ^ (m + 1)) z := by rw [pow_succ', Module.End.mul_apply, hzx]
  have h := hg (μ - α) (m + 2) (by rw [hf.c_sub, hm]; omega) ⟨f x, h₁⟩ w
    (by rwa [show μ - α + (m + 2) • α = μ + m • α + α by
      rw [succ_nsmul α (m + 1), succ_nsmul α m]; abel])
    (hwz.trans hfx.symm)
  have hsucc : m + 2 - 1 = m + 1 := rfl
  rw [h, hsucc, hg μ m hm ⟨x, hx⟩ z hz hzx, hm, map_add, map_smul]
  rcases m with _ | j
  · rw [hG _ 0 hν z hz w hw hwz]
    simp [pow_succ', Module.End.mul_apply]
  · have h1 : (f ^ (j + 1)) (G z) = (f ^ (j + 2)) (G w) +
        ((j + 3 : ℕ) : k) • (f ^ (j + 1)) w := by
      rw [hG _ (j + 1) hν z hz w hw hwz, map_add, map_smul, pow_succ f (j + 1),
        Module.End.mul_apply]
    rw [h1, ← hzx, Nat.add_sub_cancel, map_add, map_smul, ← Module.End.mul_apply f,
      ← Module.End.mul_apply f, ← Module.End.mul_apply f, ← pow_succ', ← pow_succ', ← pow_succ',
      Int.cast_neg, Int.cast_natCast, neg_smul, ← sub_eq_add_neg, add_sub_cancel_right]

/-- **The raising operator exists.** -/
theorem exists_raising :
    ∃ e : Module.End k V, (∀ μ, ∀ x ∈ wt μ, e x ∈ wt (μ + α)) ∧
      ∀ μ, ∀ x ∈ wt μ, e (f x) - f (e x) = (c μ : k) • x := by
  obtain ⟨G, hGmem, hG⟩ := hf.exists_recursion
  have key : ∀ μ, ∃ g : wt μ →ₗ[k] V, (∀ x, g x ∈ wt (μ + α)) ∧
      (0 ≤ c μ → ∀ x : wt μ, g x = G x) ∧
      ∀ m : ℕ, c μ = -(m : ℤ) → ∀ x : wt μ, ∀ z ∈ wt (μ + m • α), (f ^ m) z = x →
        g x = (f ^ m) (G z) + (m : k) • (f ^ (m - 1)) z := by
    intro μ
    by_cases h0 : 0 ≤ c μ
    · refine ⟨G.comp (wt μ).subtype, fun x => hGmem μ x x.2 h0, fun _ x => rfl,
        fun m hm x z _ h => ?_⟩
      obtain rfl : m = 0 := by omega
      simp only [pow_zero, Module.End.one_apply] at h
      simp [h]
    obtain ⟨m, hm⟩ : ∃ m : ℕ, c μ = -(m : ℤ) := ⟨(-c μ).toNat, by omega⟩
    have hc : c (μ + m • α) = m := by rw [hf.c_add_nsmul, hm]; omega
    obtain ⟨L, hL⟩ := hf.exists_lift hc (ν := μ) (add_sub_cancel_right μ _) (wt μ).subtype
      fun x => x.2
    refine ⟨((f ^ m).comp G + (m : k) • f ^ (m - 1)).comp ((wt (μ + m • α)).subtype.comp L),
      fun x => ?_, fun h => absurd h h0, fun m' hm' x z hz h => ?_⟩
    · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      refine add_mem ?_ (Submodule.smul_mem _ _ ?_)
      · rw [show μ + α = μ + (j + 1) • α + α - (j + 1) • α by abel]
        exact hf.f_pow_mem (hGmem _ _ (L x).2 (by omega)) (j + 1)
      · rw [show μ + α = μ + (j + 1) • α - j • α by rw [succ_nsmul]; abel]
        exact hf.f_pow_mem (L x).2 j
    · obtain rfl : m' = m := by omega
      have hLz : (L x : V) = z := (hf.bijOn _ _ hc).injOn (L x).2 hz ((hL x).trans h.symm)
      simp [hLz]
  choose g hgmem hgpos hgneg using key
  obtain ⟨e, he⟩ := hf.exists_extend g
  refine ⟨e, fun μ x hx => by rw [he μ ⟨x, hx⟩]; exact hgmem μ _, fun μ x hx => ?_⟩
  rw [sub_eq_iff_eq_add, add_comm]
  have hfx := hf.f_mem μ x hx
  rw [he _ ⟨f x, hfx⟩, he μ ⟨x, hx⟩]
  obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg (c μ)
  · match n, hn with
    | 0, hn => exact hf.commutator_of_nonpos hG hgneg hx (m := 0) (by simpa using hn) _
    | 1, hn =>
      have h := hgneg (μ - α) 1 (by rw [hf.c_sub, hn]; norm_num) ⟨f x, hfx⟩ x
        (by simpa using hx) (by simp)
      rw [h, hgpos μ (by omega) ⟨x, hx⟩]
      simp [hn]
    | n + 2, hn =>
      have h := hG (μ - α) n (by rw [hf.c_sub, hn]; omega) (f x) hfx x (by simpa using hx)
        (by rw [pow_succ f (n + 1), Module.End.mul_apply])
      rw [hgpos (μ - α) (by rw [hf.c_sub, hn]; omega), hgpos μ (by omega) ⟨x, hx⟩, h, hn]
      simp
  · exact hf.commutator_of_nonpos hG hgneg hx hn _

section Uniqueness

variable (he : ∀ μ, ∀ x ∈ wt μ, e x ∈ wt (μ + α))
  (hcomm : ∀ μ, ∀ x ∈ wt μ, e (f x) - f (e x) = (c μ : k) • x)

include hcomm

omit [FiniteDimensional k V] in
/-- The commutator of `e` with a power of `f`. -/
theorem e_f_pow_succ {μ : X} {x : V} (hx : x ∈ wt μ) :
    ∀ n : ℕ, e ((f ^ (n + 1)) x) =
      (f ^ (n + 1)) (e x) + (((n + 1 : ℕ) * (c μ - n) : ℤ) : k) • (f ^ n) x
  | 0 => by simpa [sub_eq_iff_eq_add'] using hcomm μ x hx
  | n + 1 => by
    have h := hcomm _ _ (hf.f_pow_mem hx (n + 1))
    rw [sub_eq_iff_eq_add', e_f_pow_succ hx n, map_add, map_smul, map_sub, map_nsmul,
      hf.two, nsmul_eq_mul] at h
    rw [pow_succ' f (n + 1), Module.End.mul_apply, h, Module.End.mul_apply, add_assoc]
    congr 1
    rw [← Module.End.mul_apply, ← pow_succ', ← add_smul]
    congr 1
    push_cast
    ring

include he

omit [FiniteDimensional k V] in
/-- `e` kills the primitive vectors. -/
theorem e_apply_primitive {μ : X} {x : V} (hx : x ∈ wt μ) {n : ℕ} (hn : c μ = n)
    (h : (f ^ (n + 1)) x = 0) : e x = 0 := by
  have h1 := hf.e_f_pow_succ hcomm hx n
  rw [h, map_zero, hn, sub_self, mul_zero, Int.cast_zero, zero_smul, add_zero] at h1
  refine hf.eq_zero_of_f_pow (he μ x hx) (n := n + 2) (by rw [hf.c_add, hn]; omega) ?_
  rw [pow_succ' f (n + 1), Module.End.mul_apply, ← h1, map_zero]

omit [FiniteDimensional k V] in
/-- The recursion holds for every raising operator. -/
theorem e_apply_eq {μ : X} {x y : V} (hx : x ∈ wt μ) (hy : y ∈ wt (μ + α)) {n : ℕ}
    (hn : c μ = n) (h : (f ^ (n + 2)) y = (f ^ (n + 1)) x) :
    e x = f (e y) + ((n + 2 : ℕ) : k) • y := by
  have hfy : f y ∈ wt μ := by simpa using hf.f_mem _ _ hy
  have h1 : e (x - f y) = 0 := hf.e_apply_primitive he hcomm (sub_mem hx hfy) hn (by
    rw [map_sub, ← h, pow_succ f (n + 1), Module.End.mul_apply, sub_self])
  rw [map_sub, sub_eq_zero] at h1
  rw [h1, sub_eq_iff_eq_add'.1 (hcomm _ _ hy), hf.c_add, hn]
  push_cast
  rfl

/-- **A raising operator preserves the graded subspaces of Lefschetz type.** -/
theorem raising_apply_mem {W : Submodule k V} (hW : ∀ x ∈ W, f x ∈ W)
    (hgr : W ≤ ⨆ μ, W ⊓ wt μ)
    (hsurj : ∀ μ (n : ℕ), c μ = n → ∀ x ∈ W, x ∈ wt (μ - n • α) →
      ∃ y ∈ W, y ∈ wt μ ∧ (f ^ n) y = x)
    {x : V} (hx : x ∈ W) : e x ∈ W := by
  have hWpow : ∀ (n : ℕ), ∀ x ∈ W, (f ^ n) x ∈ W := fun n x hx => by
    induction n with
    | zero => simpa using hx
    | succ n ih => rw [pow_succ', Module.End.mul_apply]; exact hW _ ih
  have key : ∀ μ, ∀ n : ℕ, c μ = n → ∀ x ∈ W, x ∈ wt μ → e x ∈ W := by
    refine hf.induction_down (fun μ h n _ x _ hx => ?_) fun μ ih n hn x hxW hx => ?_
    · rw [h, Submodule.mem_bot] at hx; simp [hx]
    · have hc : c (μ + α) = (n + 2 : ℕ) := by rw [hf.c_add, hn]; omega
      obtain ⟨y, hyW, hy, hyx⟩ := hsurj (μ + α) (n + 2) hc _ (hWpow (n + 1) x hxW) (by
        convert hf.f_pow_mem hx (n + 1) using 2
        rw [succ_nsmul α (n + 1)]; abel)
      rw [hf.e_apply_eq he hcomm hx hy hn hyx]
      exact add_mem (hW _ (ih (n + 2) hc y hyW hy)) (W.smul_mem _ hyW)
  suffices W ≤ W.comap e from this hx
  refine hgr.trans (iSup_le fun μ x ⟨hxW, hx⟩ => ?_)
  obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg (c μ)
  · exact key μ n hn x hxW hx
  · rcases n with _ | j
    · exact key μ 0 (by simpa using hn) x hxW hx
    have hc : c (μ + (j + 1) • α) = (j + 1 : ℕ) := by rw [hf.c_add_nsmul, hn]; push_cast; ring
    obtain ⟨z, hzW, hz, hzx⟩ := hsurj _ _ hc x hxW (by rwa [add_sub_cancel_right])
    rw [Submodule.mem_comap, ← hzx, hf.e_f_pow_succ hcomm hz j]
    exact add_mem (hWpow _ _ (key _ _ hc z hzW hz)) (W.smul_mem _ (hWpow _ _ hzW))

/-- **The raising operator is unique.** -/
theorem raising_unique {e' : Module.End k V} (he' : ∀ μ, ∀ x ∈ wt μ, e' x ∈ wt (μ + α))
    (hcomm' : ∀ μ, ∀ x ∈ wt μ, e' (f x) - f (e' x) = (c μ : k) • x) : e = e' := by
  have key : ∀ μ, ∀ n : ℕ, c μ = n → ∀ x ∈ wt μ, e x = e' x := by
    refine hf.induction_down (fun μ h n _ x hx => ?_) fun μ ih n hn x hx => ?_
    · rw [h, Submodule.mem_bot] at hx; simp [hx]
    · have hc : c (μ + α) = (n + 2 : ℕ) := by rw [hf.c_add, hn]; omega
      obtain ⟨y, hy, hyx⟩ := (hf.bijOn _ _ hc).surjOn
        (show (f ^ (n + 1)) x ∈ wt (μ + α - (n + 2) • α) by
          convert hf.f_pow_mem hx (n + 1) using 2
          rw [succ_nsmul α (n + 1)]; abel)
      rw [hf.e_apply_eq he hcomm hx hy hn hyx, hf.e_apply_eq he' hcomm' hx hy hn hyx,
        ih (n + 2) hc y hy]
  suffices ⊤ ≤ LinearMap.eqLocus e e' from LinearMap.ext fun x => this Submodule.mem_top
  rw [← hf.iSup_wt]
  refine iSup_le fun μ x hx => ?_
  change e x = e' x
  obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg (c μ)
  · exact key μ n hn x hx
  · rcases n with _ | j
    · exact key μ 0 (by simpa using hn) x hx
    have hc : c (μ + (j + 1) • α) = (j + 1 : ℕ) := by rw [hf.c_add_nsmul, hn]; push_cast; ring
    obtain ⟨z, hz, hzx⟩ := (hf.bijOn _ _ hc).surjOn
      (show x ∈ wt (μ + (j + 1) • α - (j + 1) • α) by rwa [add_sub_cancel_right])
    rw [← hzx, hf.e_f_pow_succ hcomm hz j, hf.e_f_pow_succ hcomm' hz j, key _ _ hc z hz]

omit hf hcomm [FiniteDimensional k V] in
/-- The powers of `e` raise the weight. -/
theorem e_pow_mem {μ : X} {x : V} (hx : x ∈ wt μ) :
    ∀ n : ℕ, (e ^ n) x ∈ wt (μ + n • α)
  | 0 => by simpa using hx
  | n + 1 => by
    rw [pow_succ', Module.End.mul_apply, succ_nsmul, ← add_assoc]
    exact he _ _ (e_pow_mem hx n)

omit [FiniteDimensional k V] in
/-- The commutator of `f` with a power of `e`. -/
theorem f_e_pow_succ {μ : X} {x : V} (hx : x ∈ wt μ) :
    ∀ n : ℕ, f ((e ^ (n + 1)) x) =
      (e ^ (n + 1)) (f x) - (((n + 1 : ℕ) * (c μ + n) : ℤ) : k) • (e ^ n) x
  | 0 => by
    simp [← hcomm μ x hx]
  | n + 1 => by
    have h := hcomm _ _ (e_pow_mem he hx (n + 1))
    rw [sub_eq_iff_eq_add', ← sub_eq_iff_eq_add, f_e_pow_succ hx n, map_sub, map_smul,
      hf.c_add_nsmul] at h
    rw [pow_succ' e (n + 1), Module.End.mul_apply, ← h, Module.End.mul_apply, sub_sub]
    congr 1
    rw [← Module.End.mul_apply, ← pow_succ', ← add_smul]
    congr 1
    push_cast
    ring

variable [CharZero k]

/-- On a weight with value `-m` the power `m` of `e` is injective. -/
theorem eq_zero_of_e_pow : ∀ {μ : X} {x : V}, x ∈ wt μ → ∀ {m : ℕ}, c μ = -(m : ℤ) →
    (e ^ m) x = 0 → x = 0 := by
  intro μ
  induction μ using hf.induction_up with
  | h0 μ h =>
    intro x hx m _ _
    rwa [h, Submodule.mem_bot] at hx
  | h1 μ ih =>
    intro x hx m hm h
    have hfx : f x = 0 := by
      refine ih (hf.f_mem _ _ hx) (m := m + 2) (by rw [hf.c_sub, hm]; push_cast; ring) ?_
      have h1 := hf.f_e_pow_succ he hcomm hx m
      have h0 : (e ^ (m + 1)) x = 0 := by rw [pow_succ', Module.End.mul_apply, h, map_zero]
      rw [h0, h, map_zero, smul_zero, sub_zero] at h1
      rw [pow_succ' e (m + 1), Module.End.mul_apply, ← h1, map_zero]
    have hdown : ∀ j ≤ m, (e ^ j) x = 0 → x = 0 := by
      intro j
      induction j with
      | zero => intro _ hj; simpa using hj
      | succ j ihj =>
        intro hj h2
        refine ihj (by omega) ?_
        have h1 := hf.f_e_pow_succ he hcomm hx j
        rw [h2, hfx, map_zero, map_zero, zero_sub, zero_eq_neg, smul_eq_zero] at h1
        refine h1.resolve_left ?_
        rw [hm, Int.cast_eq_zero, mul_eq_zero]
        omega
    exact hdown m le_rfl h

/-- **The vectors killed by `f` are those of the shortest `e` strings.** -/
theorem e_pow_succ_eq_zero_iff {μ : X} {x : V} (hx : x ∈ wt μ) {m : ℕ}
    (hm : c μ = -(m : ℤ)) : (e ^ (m + 1)) x = 0 ↔ f x = 0 := by
  have h := hf.f_e_pow_succ he hcomm hx m
  rw [hm, neg_add_cancel, mul_zero, Int.cast_zero, zero_smul, sub_zero] at h
  constructor
  · intro h0
    refine hf.eq_zero_of_e_pow he hcomm (hf.f_mem _ _ hx) (m := m + 2)
      (by rw [hf.c_sub, hm]; push_cast; ring) ?_
    rw [h0, map_zero] at h
    rw [pow_succ' e (m + 1), Module.End.mul_apply, ← h, map_zero]
  · intro h0
    rw [h0, map_zero] at h
    exact hf.eq_zero_of_f_pow (e_pow_mem he hx (m + 1)) (n := m + 2)
      (by rw [hf.c_add_nsmul, hm]; push_cast; ring)
      (by rw [pow_succ f (m + 1), Module.End.mul_apply, h, map_zero])

end Uniqueness

end IsLefschetz

end RootDatum
