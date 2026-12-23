import Canon.Lemmas.ComplementaryLemmas.TateSen.CyclotomicTraces
import Canon.NumberTheory.PAdicHodge.TateSen.Formalism
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Group
import Mathlib.NumberTheory.Padics.AddChar
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Topology.Instances.ZMod

open Filter Topology Pointwise

namespace TateSen

section GroupData

variable {p : ℕ} [Fact p.Prime] {G₀ A : Type*} [Group G₀] [TopologicalSpace G₀]
  [IsTopologicalGroup G₀] [CompactSpace G₀] [T2Space G₀] [TotallyDisconnectedSpace G₀]
  [CommRing A] [Algebra ℤ_[p] A] [TopologicalSpace A]

/-- A finite `G₀` carries no Input 1: `ψ(G₀)` must contain a copy of `ℤ_p`.
Catalogue: nt-def-input-1-of-the-tate-sen-formalism-profinite-group-data-a-g-0. -/
theorem GroupData.isEmpty_of_finite [Finite G₀] : IsEmpty (GroupData p G₀ A) := by
  refine ⟨fun D => ?_⟩
  obtain ⟨e, he, hsub, -⟩ := D.exists_zp
  have hfin : (Set.range e).Finite := (Set.finite_range D.ψ).subset hsub
  have : Finite (Set.range e) := hfin.to_subtype
  have : Infinite (Multiplicative ℤ_[p]) :=
    Infinite.of_injective (fun n : ℕ => Multiplicative.ofAdd (n : ℤ_[p]))
      fun a b h => Nat.cast_injective (Multiplicative.ofAdd.injective h)
  have : Finite (Multiplicative ℤ_[p]) :=
    Finite.of_injective (Set.rangeFactorization e) fun a b h => he (congrArg Subtype.val h)
  exact not_finite (Multiplicative ℤ_[p])

/-- `Γ ∩ μ = {1}`: an element of `ψ(G₀)` that is pro-`p` and of order prime to `p` is trivial.
Catalogue: nt-def-input-1-of-the-tate-sen-formalism-profinite-group-data-a-g-0. -/
theorem GroupData.eq_one_of_mem_gamma_of_mem_mu [T2Space A] (D : GroupData p G₀ A) {x : Aˣ}
    (hΓ : x ∈ D.gamma) (hμ : x ∈ D.mu) : x = 1 := by
  obtain ⟨-, hx⟩ := hΓ
  obtain ⟨-, m, hm, hcop, hxm⟩ := hμ
  have hper : ∀ k : ℕ, x ^ p ^ (Nat.totient m * k) = x := fun k => by
    have h1 : p ^ (Nat.totient m * k) ≡ 1 [MOD m] := by
      have := (Nat.ModEq.pow_totient hcop.symm).pow k
      rwa [one_pow, ← pow_mul] at this
    calc x ^ p ^ (Nat.totient m * k) = x ^ 1 :=
          pow_eq_pow_iff_modEq.mpr (Nat.ModEq.of_dvd (orderOf_dvd_of_pow_eq_one hxm) h1)
      _ = x := pow_one x
  have hpos : 0 < Nat.totient m := Nat.totient_pos.2 hm
  have htend := hx.comp (tendsto_atTop_atTop.mpr fun b =>
    ⟨b, fun a ha => le_trans ha (Nat.le_mul_of_pos_left a hpos)⟩)
  simp only [Function.comp_def, hper] at htend
  exact tendsto_nhds_unique tendsto_const_nhds htend

/-- `Γ` is stable under `p^n`-th powers.
Catalogue: nt-def-gamma-n-and-the-depth-function-n-g. -/
theorem GroupData.pow_mem_gamma (D : GroupData p G₀ A) {x : Aˣ} (hx : x ∈ D.gamma) (n : ℕ) :
    x ^ p ^ n ∈ D.gamma := by
  obtain ⟨⟨g, rfl⟩, ht⟩ := hx
  refine ⟨⟨g ^ p ^ n, map_pow _ _ _⟩, ?_⟩
  refine ((tendsto_add_atTop_iff_nat n).2 ht).congr fun k => ?_
  rw [← pow_mul, ← pow_add, add_comm]

/-- The filtration decreases: `Γ_{n+1} ⊆ Γ_n`.
Catalogue: nt-def-gamma-n-and-the-depth-function-n-g. -/
theorem GroupData.gammaPow_antitone (D : GroupData p G₀ A) : Antitone D.gammaPow := by
  refine antitone_nat_of_succ_le fun n => ?_
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨x ^ p, by simpa using D.pow_mem_gamma hx 1, ?_⟩
  simp only
  rw [← pow_mul, ← pow_succ']

/-- `n(g) = ∞` for `g ∈ H₀`.
Catalogue: nt-def-gamma-n-and-the-depth-function-n-g. -/
theorem GroupData.depth_eq_top_of_mem (D : GroupData p G₀ A) {g : G₀} (hg : g ∈ D.H₀) :
    D.depth g = ⊤ := by
  have h1 : D.ψ g = 1 := MonoidHom.mem_ker.1 hg
  refine iInf₂_eq_top.2 fun n hn => (hn ?_).elim
  rw [h1]
  exact ⟨1, ⟨⟨1, map_one _⟩, by simpa using tendsto_const_nhds⟩, one_pow _⟩

/-- `n + 1 ≤ n(g)` iff `ψ(g) ∈ Γ_{n+1}`.
Catalogue: nt-def-gamma-n-and-the-depth-function-n-g. -/
theorem GroupData.succ_le_depth_iff (D : GroupData p G₀ A) (g : G₀) (n : ℕ) :
    ((n + 1 : ℕ) : ℕ∞) ≤ D.depth g ↔ D.ψ g ∈ D.gammaPow (n + 1) := by
  constructor
  · intro h
    by_contra hn
    have := h.trans (iInf₂_le n hn : D.depth g ≤ n)
    norm_cast at this
    omega
  · intro h
    refine le_iInf₂ fun m hm => ?_
    by_contra hlt
    push Not at hlt
    norm_cast at hlt
    exact hm (D.gammaPow_antitone (by omega : m + 1 ≤ n + 1) h)

/-- The depth in (TS3) is at most `n` exactly when `γ` and `H` generate enough. -/
theorem GroupData.depthOver_le_iff (D : GroupData p G₀ A) (G : Subgroup G₀) (γ : G₀) (n : ℕ) :
    D.depthOver G γ ≤ n ↔ ∀ g ∈ G, D.ψ g ∈ D.gammaPow n →
      g ∈ (Subgroup.zpowers γ ⊔ G ⊓ D.H₀).topologicalClosure := by
  constructor
  · intro h
    by_contra hn
    have h1 : ((n + 1 : ℕ) : ℕ∞) ≤ D.depthOver G γ := le_iInf₂ fun m hm => by
      by_contra hlt
      push Not at hlt
      norm_cast at hlt
      exact hn fun g hg hψ => hm g hg (D.gammaPow_antitone (by omega : m ≤ n) hψ)
    have := h1.trans h
    norm_cast at this
    omega
  · exact fun h => iInf₂_le n h

/-- The copy of `ℤ_p` in `ψ(G₀)` lies in `Γ`. -/
theorem GroupData.mem_gamma (D : GroupData p G₀ A) {e : Multiplicative ℤ_[p] →ₜ* Aˣ}
    (he : Set.range e ⊆ Set.range D.ψ) (x : Multiplicative ℤ_[p]) : e x ∈ D.gamma := by
  refine ⟨he ⟨x, rfl⟩, ?_⟩
  have h1 : Tendsto (fun k : ℕ => x ^ p ^ k) atTop (𝓝 1) := by
    have h2 : Tendsto (fun k : ℕ => (p : ℤ_[p]) ^ k * x.toAdd) atTop (𝓝 (0 * x.toAdd)) :=
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by
        rw [PadicInt.norm_p]
        exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))).mul_const _
    rw [zero_mul] at h2
    refine ((continuous_ofAdd.tendsto _).comp h2).congr fun k => ?_
    rw [Function.comp_apply, ← Nat.cast_pow, ← nsmul_eq_mul, ofAdd_nsmul, ofAdd_toAdd]
  have h3 := (e.continuous_toFun.tendsto 1).comp h1
  refine (h3.congr fun k => map_pow e x _).trans_eq ?_
  exact congrArg 𝓝 (map_one e)

/-- An element `γ` with `ψ(γ)` of finite order, such as `-1` for the cyclotomic character, has
infinite depth, so that (TS3) says nothing about it. -/
theorem GroupData.depthOver_eq_top [T2Space A] (D : GroupData p G₀ A) {G : Subgroup G₀}
    (hG : IsOpen (G : Set G₀)) {γ : G₀} (hγ : IsOfFinOrder (D.ψ γ)) : D.depthOver G γ = ⊤ := by
  refine iInf₂_eq_top.2 fun n hn => ?_
  obtain ⟨e, he, hsub, -⟩ := D.exists_zp
  have hfin : (Subgroup.zpowers (D.ψ γ) : Set Aˣ).Finite := finite_zpowers.2 hγ
  have hC : ∀ g ∈ (Subgroup.zpowers γ ⊔ G ⊓ D.H₀).topologicalClosure,
      D.ψ g ∈ Subgroup.zpowers (D.ψ γ) := by
    have h1 : Subgroup.zpowers γ ⊔ G ⊓ D.H₀ ≤
        (Subgroup.zpowers (D.ψ γ)).comap D.ψ.toMonoidHom := by
      refine sup_le ?_ fun g hg => ?_
      · rw [Subgroup.zpowers_le]
        exact Subgroup.mem_zpowers (D.ψ γ)
      · rw [Subgroup.mem_comap, MonoidHom.mem_ker.1 hg.2]
        exact one_mem _
    exact Subgroup.topologicalClosure_minimal _ h1 (hfin.isClosed.preimage D.ψ.continuous_toFun)
  have hidx : G.index ≠ 0 := by
    have := Subgroup.quotient_finite_of_isOpen G hG
    exact Subgroup.index_ne_zero_of_finite
  let N := G.index.factorial * p ^ n
  have hN : N ≠ 0 := mul_ne_zero (Nat.factorial_ne_zero _)
    (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have hmem (x : Multiplicative ℤ_[p]) : e x ^ N ∈ (Subgroup.zpowers (D.ψ γ) : Set Aˣ) := by
    obtain ⟨g, hg⟩ := hsub ⟨x, rfl⟩
    have h1 : g ^ N ∈ G := by
      rw [pow_mul]
      exact G.pow_mem (Subgroup.pow_mem_of_index_ne_zero_of_dvd hidx g fun m h0 hm =>
        Nat.dvd_factorial h0 hm) _
    have h2 : D.ψ (g ^ N) ∈ D.gammaPow n := by
      refine ⟨e (x ^ G.index.factorial), D.mem_gamma hsub _, ?_⟩
      simp only
      rw [map_pow, ← hg, map_pow, pow_mul]
    have h3 := hC _ (hn _ h1 h2)
    rwa [map_pow, hg] at h3
  have hinj : Function.Injective fun x : Multiplicative ℤ_[p] => e x ^ N := by
    intro x y hxy
    have h1 : e (x ^ N) = e (y ^ N) := by rw [map_pow, map_pow]; exact hxy
    have h2 := congrArg Multiplicative.toAdd (he h1)
    rw [toAdd_pow, toAdd_pow] at h2
    exact Multiplicative.toAdd.injective (smul_right_injective _ hN h2)
  have := hfin.to_subtype
  have : Infinite (Multiplicative ℤ_[p]) :=
    Infinite.of_injective (fun n : ℕ => Multiplicative.ofAdd (n : ℤ_[p]))
      fun a b h => Nat.cast_injective (Multiplicative.ofAdd.injective h)
  have := Finite.of_injective (fun x : Multiplicative ℤ_[p] => (⟨_, hmem x⟩ :
    (Subgroup.zpowers (D.ψ γ) : Set Aˣ))) fun x y h => hinj (congrArg Subtype.val h)
  exact (not_finite (Multiplicative ℤ_[p])).elim

/-- If `Γ` is a copy of `ℤ_p` and `n ≥ n₁(G)`, then `γ ∈ G` over `Γ` has depth at most `n` in (TS3)
exactly when `n(γ) ≤ n`. -/
theorem GroupData.depthOver_le_iff_depth_le [T2Space A] (D : GroupData p G₀ A)
    {e : Multiplicative ℤ_[p] →ₜ* Aˣ} (he : Function.Injective e) (hΓ : Set.range e = D.gamma)
    {G : Subgroup G₀} (hG : IsOpen (G : Set G₀)) {n : ℕ} (hn : D.gammaPow n ⊆ D.ψ '' (G : Set G₀))
    {γ : G₀} (hγG : γ ∈ G) (hγ : D.ψ γ ∈ D.gamma) : D.depthOver G γ ≤ n ↔ D.depth γ ≤ n := by
  have hdepth : D.depth γ ≤ n ↔ D.ψ γ ∉ D.gammaPow (n + 1) := by
    rw [← D.succ_le_depth_iff, not_le, Nat.cast_add, Nat.cast_one, ENat.lt_add_one_iff (by simp)]
  have hpow (k : ℕ) (x : Aˣ) : x ∈ D.gammaPow k ↔ ∃ y, e y ^ p ^ k = x := by
    simp only [gammaPow, ← hΓ, Set.mem_image, Set.exists_range_iff]
  rw [D.depthOver_le_iff, hdepth]
  set C := (Subgroup.zpowers γ ⊔ G ⊓ D.H₀).topologicalClosure
  have hC : Subgroup.zpowers γ ⊔ G ⊓ D.H₀ ≤ C := Subgroup.le_topologicalClosure _
  constructor
  · intro h hmem
    let R : Subgroup Aˣ := (e.toMonoidHom.comp (powMonoidHom (p ^ (n + 1)))).range
    have hR : IsClosed (R : Set Aˣ) :=
      (isCompact_range (e.continuous_toFun.comp (continuous_pow (p ^ (n + 1))))).isClosed
    have h1 : C ≤ R.comap D.ψ.toMonoidHom := by
      refine Subgroup.topologicalClosure_minimal _ (sup_le ?_ fun g hg => ?_)
        (hR.preimage D.ψ.continuous_toFun)
      · rw [Subgroup.zpowers_le]
        obtain ⟨y, hy⟩ := (hpow _ _).1 hmem
        exact ⟨y, (map_pow e y _).trans hy⟩
      · rw [Subgroup.mem_comap, MonoidHom.mem_ker.1 hg.2]
        exact one_mem _
    obtain ⟨g, hg, hgψ⟩ := hn ((hpow n _).2 ⟨Multiplicative.ofAdd 1, rfl⟩)
    obtain ⟨y, hy⟩ := h1 (h g hg (hgψ ▸ (hpow n _).2 ⟨_, rfl⟩))
    have h2 : e (y ^ p ^ (n + 1)) = e (Multiplicative.ofAdd 1 ^ p ^ n) :=
      hy.trans (hgψ.trans (map_pow e _ _).symm)
    have h3 := congrArg Multiplicative.toAdd (he h2)
    rw [toAdd_pow, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_pow, Nat.cast_pow,
      pow_succ, mul_assoc] at h3
    have h4 := mul_left_cancel₀ (pow_ne_zero n PadicInt.prime_p.ne_zero) h3
    exact PadicInt.prime_p.not_isUnit (IsUnit.of_mul_eq_one _ h4)
  · intro hmem g hg hgψ
    obtain ⟨u, hu⟩ : D.ψ γ ∈ Set.range e := by rwa [hΓ]
    obtain ⟨w, hw⟩ := (hpow _ _).1 hgψ
    have hdvd : u.toAdd ∣ (p : ℤ_[p]) ^ n := by
      rcases ValuationRing.dvd_total u.toAdd ((p : ℤ_[p]) ^ n) with h | ⟨c, hc⟩
      · exact h
      · have hcu : IsUnit c := by
          by_contra hcu
          rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, PadicInt.maximalIdeal_eq_span_p,
            Ideal.mem_span_singleton] at hcu
          obtain ⟨d, rfl⟩ := hcu
          refine hmem ((hpow _ _).2 ⟨Multiplicative.ofAdd d, ?_⟩)
          rw [← hu, ← map_pow]
          refine congrArg e (Multiplicative.toAdd.injective ?_)
          rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, hc]
          push_cast
          ring
        rw [hc]
        exact (hcu.mul_right_dvd).2 dvd_rfl
    obtain ⟨a, ha⟩ := hdvd
    have hCψ : IsClosed (D.ψ '' (C : Set G₀)) :=
      ((Subgroup.isClosed_topologicalClosure _).isCompact.image D.ψ.continuous_toFun).isClosed
    have hall (b : ℤ_[p]) : e (Multiplicative.ofAdd (b * u.toAdd)) ∈ D.ψ '' (C : Set G₀) := by
      refine PadicInt.denseRange_natCast.induction_on b (hCψ.preimage (e.continuous_toFun.comp
        (continuous_ofAdd.comp (continuous_mul_const u.toAdd)))) fun k => ?_
      refine ⟨γ ^ k, pow_mem (hC (Subgroup.mem_sup_left (Subgroup.mem_zpowers γ))) k, ?_⟩
      rw [map_pow, ← hu, ← map_pow, ← nsmul_eq_mul, ofAdd_nsmul, ofAdd_toAdd]
    obtain ⟨c, hc, hcψ⟩ := hall (a * w.toAdd)
    have hCG : C ≤ G := Subgroup.topologicalClosure_minimal _
      (sup_le ((Subgroup.zpowers_le).2 hγG) inf_le_left) (Subgroup.isClosed_of_isOpen G hG)
    have hcg : c⁻¹ * g ∈ D.H₀ := by
      refine MonoidHom.mem_ker.2 ?_
      change D.ψ (c⁻¹ * g) = 1
      rw [map_mul, map_inv, inv_mul_eq_one, hcψ, ← hw, ← map_pow]
      refine congrArg e (Multiplicative.toAdd.injective ?_)
      rw [toAdd_ofAdd, toAdd_pow, nsmul_eq_mul, Nat.cast_pow, ha]
      ring
    have h5 := C.mul_mem hc (hC (Subgroup.mem_sup_right
      ⟨G.mul_mem (G.inv_mem (hCG hc)) hg, hcg⟩))
    rwa [mul_inv_cancel_left] at h5

/-- `n₁(G₀) = 1`: `Γ_1 ⊆ ψ(G₀)`, and `n₁` is at least `1`.
Catalogue: nt-def-n-1-g-the-least-n-with-n-g-for-open-normal-g-g-0. -/
theorem GroupData.n₁_top (D : GroupData p G₀ A) : D.n₁ ⊤ = 1 := by
  have hmem : 1 ∈ {n | 1 ≤ n ∧ D.gammaPow n ⊆ D.ψ '' ((⊤ : Subgroup G₀) : Set G₀)} := by
    refine ⟨le_rfl, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨⟨g, hg⟩, -⟩ := D.pow_mem_gamma hx 1
    exact ⟨g, Subgroup.mem_top g, hg⟩
  exact le_antisymm (Nat.sInf_le hmem) (Nat.sInf_mem ⟨1, hmem⟩).1

/-- `n₁(G)` is the least `n ≥ 1` with `Γ_n ⊆ ψ(G)`, once one exists.
Catalogue: nt-def-n-1-g-the-least-n-with-n-g-for-open-normal-g-g-0. -/
theorem GroupData.n₁_spec (D : GroupData p G₀ A) (G : Subgroup G₀) {m : ℕ} (hm : 1 ≤ m)
    (h : D.gammaPow m ⊆ D.ψ '' (G : Set G₀)) :
    1 ≤ D.n₁ G ∧ D.gammaPow (D.n₁ G) ⊆ D.ψ '' (G : Set G₀) ∧ D.n₁ G ≤ m := by
  have hmem : m ∈ {n | 1 ≤ n ∧ D.gammaPow n ⊆ D.ψ '' (G : Set G₀)} := ⟨hm, h⟩
  exact ⟨(Nat.sInf_mem ⟨m, hmem⟩).1, (Nat.sInf_mem ⟨m, hmem⟩).2, Nat.sInf_le hmem⟩

/-- `H₀/H → Γ̃_H` is injective.
Catalogue: nt-con-h-g-0-h-and-its-extension-by-h-0-h. -/
theorem GroupData.inclTilde_injective (D : GroupData p G₀ A) (H : Subgroup G₀) [H.Normal] :
    Function.Injective (D.inclTilde H) := by
  intro a b hab
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
  change ((a : G₀) : G₀ ⧸ H) = ((b : G₀) : G₀ ⧸ H) at hab
  rw [QuotientGroup.eq] at hab
  rw [QuotientGroup.eq]
  exact Subgroup.mem_subgroupOf.2 (by simpa using hab)

/-- Exactness at `Γ̃_H`: the kernel of `Γ̃_H → ψ(G₀)` is the image of `H₀/H`.
Catalogue: nt-con-h-g-0-h-and-its-extension-by-h-0-h. -/
theorem GroupData.ker_psiTilde (D : GroupData p G₀ A) (H : Subgroup G₀) [H.Normal]
    (hH : H ≤ D.H₀) : (D.psiTilde H hH).ker = (D.inclTilde H).range := by
  ext x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  rw [MonoidHom.mem_ker, MonoidHom.mem_range]
  change D.ψ.toMonoidHom g = 1 ↔ _
  constructor
  · intro hg
    exact ⟨QuotientGroup.mk ⟨g, MonoidHom.mem_ker.2 hg⟩, rfl⟩
  · rintro ⟨y, hy⟩
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective y
    change ((h : G₀) : G₀ ⧸ H) = (g : G₀ ⧸ H) at hy
    rw [QuotientGroup.eq] at hy
    have h3 := D.H₀.mul_mem h.2 (hH hy)
    rw [mul_inv_cancel_left] at h3
    exact MonoidHom.mem_ker.1 h3

/-- For `H` normal in `G₀` the generalised `Γ̃_H = N_{G₀}(H)/H` is `Γ̃_H = G₀/H` (`N_{G₀}(H) = G₀`).
Catalogue: nt-def-generalized-h-for-a-non-normal-open-h. -/
noncomputable def GroupData.gammaTildeGenEquiv (D : GroupData p G₀ A) (H : Subgroup G₀)
    [H.Normal] : D.GammaTildeGen H ≃* D.GammaTilde H :=
  QuotientGroup.congr (H.subgroupOf (Subgroup.normalizer (H : Set G₀))) H
    ((MulEquiv.subgroupCongr (Subgroup.normalizer_eq_top H)).trans Subgroup.topEquiv) (by
      ext g
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact Subgroup.mem_subgroupOf.1 hx
      · intro hg
        exact ⟨⟨g, Subgroup.le_normalizer hg⟩, Subgroup.mem_subgroupOf.2 hg, rfl⟩)

/-- The identification `N_{G₀}(H)/H ≅ G₀/H` for normal `H` sends the class of `g` to the class
of `g`. Catalogue: nt-def-generalized-h-for-a-non-normal-open-h. -/
theorem GroupData.gammaTildeGenEquiv_mk (D : GroupData p G₀ A) (H : Subgroup G₀) [H.Normal]
    (g : Subgroup.normalizer (H : Set G₀)) :
    D.gammaTildeGenEquiv H (g : D.GammaTildeGen H) = ((g : G₀) : D.GammaTilde H) :=
  rfl

/-- The class of `g ∈ N_{G₀}(H)` in `Γ̃_H = N_{G₀}(H)/H` is trivial exactly when `g ∈ H`, for any
(possibly non-normal) `H`. Catalogue: nt-def-generalized-h-for-a-non-normal-open-h. -/
theorem GroupData.mk_eq_one_iff_gammaTildeGen (D : GroupData p G₀ A) (H : Subgroup G₀)
    (g : Subgroup.normalizer (H : Set G₀)) : (g : D.GammaTildeGen H) = 1 ↔ (g : G₀) ∈ H := by
  rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]

/-- `Γ̃_H = N_{G₀}(H)/H → G₀/H₀ = ψ(G₀)` as a character, for `H ⊆ H₀`. -/
def GroupData.psiTildeGen (D : GroupData p G₀ A) (H : Subgroup G₀) (hH : H ≤ D.H₀) :
    D.GammaTildeGen H →* Aˣ :=
  QuotientGroup.lift _ (D.ψ.toMonoidHom.comp (Subgroup.normalizer (H : Set G₀)).subtype)
    fun _ hx => hH (Subgroup.mem_subgroupOf.1 hx)

/-- Exactness of `N_{H₀}(H)/H → Γ̃_H → ψ(G₀)` for any (possibly non-normal) `H ⊆ H₀`, with
`N_{H₀}(H) = H₀ ∩ N_{G₀}(H)`: the kernel of `Γ̃_H → A^×` is the image of `N_{H₀}(H)` in `Γ̃_H`.
Catalogue: nt-def-generalized-h-for-a-non-normal-open-h. -/
theorem GroupData.ker_psiTildeGen (D : GroupData p G₀ A) (H : Subgroup G₀) (hH : H ≤ D.H₀) :
    (D.psiTildeGen H hH).ker =
      (D.H₀.subgroupOf (Subgroup.normalizer (H : Set G₀))).map (QuotientGroup.mk' _) := by
  ext x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  rw [MonoidHom.mem_ker, Subgroup.mem_map]
  change D.ψ.toMonoidHom g = 1 ↔ _
  constructor
  · intro hg
    exact ⟨g, Subgroup.mem_subgroupOf.2 (MonoidHom.mem_ker.2 hg), rfl⟩
  · rintro ⟨h, hh, hy⟩
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq, Subgroup.mem_subgroupOf] at hy
    have h3 := D.H₀.mul_mem (Subgroup.mem_subgroupOf.1 hh) (hH hy)
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_cancel_left] at h3
    exact MonoidHom.mem_ker.1 h3

/-- For `G` normal the generalised `n₁(G)` is `n₁(G)` (`G/H` is central in `Γ̃_H`).
Catalogue: nt-def-generalized-n1-g-for-a-non-normal-open-g. -/
theorem GroupData.n₁Gen_eq_n₁ (D : GroupData p G₀ A) (G : Subgroup G₀) [hG : G.Normal] :
    D.n₁Gen G = D.n₁ G := by
  have : D.H₀.Normal := MonoidHom.normal_ker _
  have hN : ∀ g, g ∈ Subgroup.normalizer ((G ⊓ D.H₀ : Subgroup G₀) : Set G₀) := fun g => by
    rw [Subgroup.normalizer_eq_top]; exact Subgroup.mem_top g
  have hS : ∀ g, (g ∈ G ∧ ∃ hg : g ∈ Subgroup.normalizer ((G ⊓ D.H₀ : Subgroup G₀) : Set G₀),
      ((⟨g, hg⟩ : Subgroup.normalizer ((G ⊓ D.H₀ : Subgroup G₀) : Set G₀)) :
        D.GammaTildeGen (G ⊓ D.H₀)) ∈ Subgroup.center (D.GammaTildeGen (G ⊓ D.H₀))) ↔
      g ∈ G := by
    intro g
    refine ⟨And.left, fun hg => ⟨hg, hN g, ?_⟩⟩
    rw [Subgroup.mem_center_iff]
    intro m
    obtain ⟨m, rfl⟩ := QuotientGroup.mk_surjective m
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq,
      Subgroup.mem_subgroupOf]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    have e : ((m : G₀) * g)⁻¹ * (g * m) = g⁻¹ * ((m : G₀)⁻¹ * g * m) := by group
    rw [e]
    have hc : D.ψ.toMonoidHom ((m : G₀)⁻¹ * g * m) = D.ψ.toMonoidHom g := by
      rw [map_mul, map_mul, mul_comm, ← mul_assoc, map_inv, mul_inv_cancel, one_mul]
    refine ⟨G.mul_mem (G.inv_mem hg) (by simpa using hG.conj_mem g hg (m : G₀)⁻¹), ?_⟩
    exact MonoidHom.mem_ker.2 (by rw [map_mul, hc, map_inv, inv_mul_cancel])
  unfold n₁Gen n₁
  simp only [hS, SetLike.setOfPred_mem_eq]

/-- The generalised `n₁(G₀)` is `1`: `G₀/H₀ = ψ(G₀)` is commutative.
Catalogue: nt-def-generalized-n1-g-for-a-non-normal-open-g. -/
theorem GroupData.n₁Gen_top (D : GroupData p G₀ A) : D.n₁Gen ⊤ = 1 :=
  (D.n₁Gen_eq_n₁ ⊤).trans D.n₁_top

end GroupData

section Valued

variable {p : ℕ} {G₀ A Λ : Type*} [Group G₀] [TopologicalSpace G₀] [CommRing A] [CommRing Λ]
  [Algebra A Λ] [MulSemiringAction G₀ Λ] [SMulCommClass G₀ A Λ]

/-- The zero ring carries no Input 2: `v(1) = 0` while `v(0) = ∞`.
Catalogue: nt-def-input-2-of-the-tate-sen-formalism-a-complete-valued-topologi. -/
theorem ValuedAlgebra.isEmpty_of_subsingleton [Subsingleton Λ] :
    IsEmpty (ValuedAlgebra p G₀ A Λ) := by
  refine ⟨fun V => ?_⟩
  have h := V.v_one.1
  rw [Subsingleton.elim (1 : Λ) 0, (V.v_eq_top_iff 0).2 rfl] at h
  exact absurd h (by simp)

/-- `v(-x) = v(x)`, forced by (1) and (3).
Catalogue: nt-def-input-2-of-the-tate-sen-formalism-a-complete-valued-topologi. -/
theorem ValuedAlgebra.v_neg (V : ValuedAlgebra p G₀ A Λ) (x : Λ) : V.v (-x) = V.v x := by
  have h1 := V.v_mul (-1) x
  have h2 := V.v_mul (-1) (-x)
  rw [V.v_one.2, zero_add, neg_one_mul] at h1
  rw [V.v_one.2, zero_add, neg_one_mul, neg_neg] at h2
  exact le_antisymm h2 h1

/-- `p = 0` is allowed: a field of characteristic `p` with the trivial valuation and a discrete
group acting is an Input 2.
Catalogue: nt-def-input-2-of-the-tate-sen-formalism-a-complete-valued-topologi. -/
theorem ValuedAlgebra.nonempty_of_charP {K : Type*} [Field K] [Algebra A K]
    [MulSemiringAction G₀ K] [SMulCommClass G₀ A K] [DiscreteTopology G₀] [CharP K p] :
    Nonempty (ValuedAlgebra p G₀ A K) := by
  classical
  refine ⟨⟨fun x => if x = 0 then ⊤ else 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x
    by_cases hx : x = 0 <;> simp [hx]
  · simp
  · intro x y
    by_cases hxy : x + y = 0
    · simp [hxy]
    · have : x ≠ 0 ∨ y ≠ 0 := by
        by_contra h
        push Not at h
        simp [h.1, h.2] at hxy
      rcases this with h | h <;> simp [hxy, h]
  · intro x y
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy]
  · simp [CharP.cast_eq_zero]
  · intro s hs
    obtain ⟨N, hN⟩ := hs 1
    refine ⟨s N, fun C => ⟨N, fun n hn => ?_⟩⟩
    have h := hN n hn N le_rfl
    have h0 : s n - s N = 0 := by
      by_contra h'
      rw [if_neg h'] at h
      exact absurd (WithTop.coe_le_coe.1 (h.trans_eq WithTop.coe_zero.symm)) (by norm_num)
    simp [h0]
  · intro g x
    simp only [smul_eq_zero_iff_eq]
  · intro x C
    rw [nhds_discrete, Filter.mem_pure]
    simp

/-- (TS1) holds, with `α = 1`, when the only admissible subgroup is trivial (e.g. `ψ` injective).
Catalogue: nt-def-tate-sen-axiom-ts1. -/
theorem ValuedAlgebra.ts1On_of_eq_bot (V : ValuedAlgebra p G₀ A Λ) (adm : Subgroup G₀ → Prop)
    (hadm : ∀ H, adm H → H = ⊥) : V.TS1On adm := by
  refine ⟨1, one_pos, fun H₁ H₂ _ h₂ _ => ⟨1, fun _ => smul_one _, ?_, ?_⟩⟩
  · rw [V.v_one.1]
    exact_mod_cast (by norm_num : (-1 : ℝ) < 0)
  · obtain rfl := hadm H₂ h₂
    have h1 : ∀ τ : (⊥ : Subgroup G₀) ⧸ H₁.subgroupOf ⊥, τ = 1 := by
      intro τ
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective τ
      rw [show x = 1 from Subtype.ext (Subgroup.mem_bot.1 x.2)]
      rfl
    rw [finsum_eq_single _ 1 fun τ hτ => (hτ (h1 τ)).elim, smul_one]

/-- (TS1) fails when `p = 0` in `Λ̃`, `G₀` acts trivially and two admissible `H₁ ⊆ H₂` have
relative index `p`: then `Σ_{τ ∈ H₂/H₁} τ(α) = p·α = 0 ≠ 1`.
Catalogue: nt-def-tate-sen-axiom-ts1. -/
theorem ValuedAlgebra.not_ts1On_of_charP [Fact p.Prime] (V : ValuedAlgebra p G₀ A Λ) [CharP Λ p]
    (htriv : ∀ (g : G₀) (x : Λ), g • x = x) {adm : Subgroup G₀ → Prop} {H₁ H₂ : Subgroup G₀}
    (h₁ : adm H₁) (h₂ : adm H₂) (hle : H₁ ≤ H₂) (hidx : H₁.relIndex H₂ = p) :
    ¬ V.TS1On adm := by
  rintro ⟨c, -, hc⟩
  obtain ⟨α, -, -, hsum⟩ := hc H₁ H₂ h₁ h₂ hle
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hcard : Nat.card (H₂ ⧸ H₁.subgroupOf H₂) = p := hidx
  have : Finite (H₂ ⧸ H₁.subgroupOf H₂) := Nat.finite_of_card_ne_zero (hcard ▸ hp)
  have := Fintype.ofFinite (H₂ ⧸ H₁.subgroupOf H₂)
  simp only [htriv] at hsum
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card,
    hcard, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul] at hsum
  have h1 := V.v_one.1
  rw [← hsum, (V.v_eq_top_iff 0).2 rfl] at h1
  exact WithTop.top_ne_coe h1

omit [TopologicalSpace G₀] in
/-- Membership in `Λ̃^H` elementwise.
Catalogue: nt-def-tate-sen-axiom-ts2. -/
theorem mem_fixedPoints_iff' (H : Subgroup G₀) (x : Λ) :
    x ∈ MulAction.fixedPoints H Λ ↔ ∀ h ∈ H, h • x = x :=
  ⟨fun hx h hh => hx ⟨h, hh⟩, fun hx h => hx h h.2⟩

omit [TopologicalSpace G₀] in
/-- `g(Λ̃^H) = Λ̃^{gHg⁻¹}`.
Catalogue: nt-def-generalized-form-of-axiom-ts2-3-for-non-normal-h-g. -/
theorem smul_mem_fixedPoints_conj_iff (g : G₀) (H : Subgroup G₀) (x : Λ) :
    g • x ∈ MulAction.fixedPoints (MulAut.conj g • H : Subgroup G₀) Λ ↔
      x ∈ MulAction.fixedPoints H Λ := by
  rw [mem_fixedPoints_iff', mem_fixedPoints_iff']
  constructor
  · intro hx h hh
    have := hx (g * h * g⁻¹) ((Subgroup.mem_smul_pointwise_iff_exists _ _ _).2 ⟨h, hh, rfl⟩)
    rw [mul_smul, mul_smul, inv_smul_smul] at this
    exact MulAction.injective g this
  · intro hx k hk
    obtain ⟨h, hh, rfl⟩ := (Subgroup.mem_smul_pointwise_iff_exists _ _ _).1 hk
    rw [MulAut.smul_def, MulAut.conj_apply, mul_smul, mul_smul, inv_smul_smul, hx h hh]

/-- `Λ̃^H` as an `A`-subalgebra. -/
def fixedSubalgebra (H : Subgroup G₀) : Subalgebra A Λ where
  carrier := MulAction.fixedPoints H Λ
  mul_mem' {a b} ha hb h := by
    show (h : G₀) • (a * b) = a * b
    rw [smul_mul', show (h : G₀) • a = a from ha h, show (h : G₀) • b = b from hb h]
  add_mem' {a b} ha hb h := by
    show (h : G₀) • (a + b) = a + b
    rw [smul_add, show (h : G₀) • a = a from ha h, show (h : G₀) • b = b from hb h]
  algebraMap_mem' r h := by
    show (h : G₀) • algebraMap A Λ r = algebraMap A Λ r
    rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one]

/-- The identity traces `Λ_{H,n} = Λ̃^H`, `R_{H,n} = id`, `n(H) = 0`, `c₂ = 1`. -/
def idTraces : NormalizedTraces G₀ A Λ where
  c₂ := 1
  threshold _ := 0
  level H _ := fixedSubalgebra H
  trace _ _ := id

/-- The zero traces `R_{H,n} = 0`, `Λ_{H,n} = A`, `n(H) = 0`, `c₂ = 1`. -/
def zeroTraces : NormalizedTraces G₀ A Λ where
  c₂ := 1
  threshold _ := 0
  level _ _ := ⊥
  trace _ _ _ := 0

/-- The identity traces satisfy the laws of (TS2), for any admissible class.
Catalogue: nt-def-tate-sen-axiom-ts2. -/
theorem idTraces_laws (V : ValuedAlgebra p G₀ A Λ) (adm : Subgroup G₀ → Prop) :
    (idTraces : NormalizedTraces G₀ A Λ).Laws V adm := by
  have htop : ∀ w : WithTop ℝ, (∀ C : ℝ, (C : WithTop ℝ) ≤ w) → w = ⊤ := by
    intro w hw
    induction w with
    | top => rfl
    | coe r => exact absurd (WithTop.coe_le_coe.1 (hw (r + 1))) (by linarith)
  refine ⟨one_pos, fun H _ => ⟨fun _ _ _ _ _ => le_rfl, fun x _ C =>
    Eventually.of_forall fun n => ?_, fun n _ => ⟨fun x hx => hx, fun x hx => ?_,
      fun H₂ _ hle _ => ⟨fun x hx h => hx ⟨h, hle h.2⟩, fun _ _ => rfl⟩,
      fun x hx => ⟨hx, ?_⟩, fun _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩⟩⟩
  · show (C : WithTop ℝ) ≤ V.v (x - x)
    rw [sub_self, (V.v_eq_top_iff 0).2 rfl]
    exact le_top
  · intro h
    have : V.v ((h : G₀) • x - x) = ⊤ := htop _ fun C => by
      obtain ⟨y, hy, hC⟩ := hx C
      have hyh : (h : G₀) • y = y := hy h
      have e : (h : G₀) • x - x = (h : G₀) • (x - y) + -(x - y) := by
        rw [smul_sub, hyh]; ring
      rw [e]
      refine le_trans ?_ (V.v_add _ _)
      rw [V.v_smul, V.v_neg, min_self]
      exact hC
    exact sub_eq_zero.1 ((V.v_eq_top_iff _).1 this)
  · exact le_add_of_nonneg_right (by exact_mod_cast zero_le_one)

/-- (TS2) decomposition `Λ̃^H = Λ_{H,n} + X_{H,n}`: `x = R_{H,n} x + (x - R_{H,n} x)`.
Catalogue: nt-def-tate-sen-axiom-ts2. -/
theorem NormalizedTraces.Laws.decomp {T : NormalizedTraces G₀ A Λ} {V : ValuedAlgebra p G₀ A Λ}
    {adm : Subgroup G₀ → Prop} (hT : T.Laws V adm) {H : Subgroup G₀} (hH : adm H) {n : ℕ}
    (hn : T.threshold H ≤ n) {x : Λ} (hx : x ∈ MulAction.fixedPoints H Λ) :
    T.trace H n x ∈ T.level H n ∧ x - T.trace H n x ∈ T.ker H n := by
  obtain ⟨-, -, hn'⟩ := hT.2 H hH
  obtain ⟨hsub, -, -, hR, hsec, hlin⟩ := hn' n hn
  have hRx := (hR x hx).1
  have hRfix : T.trace H n x ∈ MulAction.fixedPoints H Λ := hsub hRx
  have hneg : (-1 : Λ) ∈ T.level H n := neg_mem (one_mem _)
  refine ⟨hRx, fun h => ?_, ?_⟩
  · rw [smul_sub, hx h, hRfix h]
  · have := hlin (-1) hneg _ hRfix x hx
    rwa [hsec _ hRx, neg_one_mul, neg_add_cancel, neg_add_eq_sub] at this

omit [TopologicalSpace G₀] [SMulCommClass G₀ A Λ] in
/-- On normal subgroups the conjugation form of (TS2)(3) is (TS2)(3).
Catalogue: nt-def-generalized-form-of-axiom-ts2-3-for-non-normal-h-g. -/
theorem NormalizedTraces.isEquivariantConj_iff (T : NormalizedTraces G₀ A Λ)
    {adm : Subgroup G₀ → Prop} (hadm : ∀ H, adm H → H.Normal) :
    T.IsEquivariantConj adm ↔ T.IsEquivariant adm := by
  constructor
  · intro h H hH n hn g x
    have := hadm H hH
    have e := Subgroup.Normal.conj_smul_eq_self g H
    have := h H hH g n (by rw [e, max_self]; exact hn) x
    rwa [e] at this
  · intro h H hH g n hn x
    have := hadm H hH
    have e := Subgroup.Normal.conj_smul_eq_self g H
    rw [e, max_self] at hn
    rw [e]
    exact h H hH n hn g x

variable [Fact p.Prime] [IsTopologicalGroup G₀] [CompactSpace G₀] [T2Space G₀]
  [TotallyDisconnectedSpace G₀] [Algebra ℤ_[p] A] [TopologicalSpace A]

/-- (TS1) of Remark 14.1.8 (over all open `H ⊆ H₀`) implies (TS1).
Catalogue: nt-def-tate-sen-axiom-ts1. -/
theorem ValuedAlgebra.ts1_of_ts1Gen (D : GroupData p G₀ A) (V : ValuedAlgebra p G₀ A Λ)
    (h : V.TS1On D.IsOpenSub) : V.TS1On D.IsOpenNormal := by
  obtain ⟨c, hc, hf⟩ := h
  exact ⟨c, hc, fun H₁ H₂ h₁ h₂ => hf H₁ H₂ h₁.1 h₂.1⟩

/-- The identity traces satisfy Axiom (TS2).
Catalogue: nt-def-tate-sen-axiom-ts2. -/
theorem idTraces_isTS2 (D : GroupData p G₀ A) (V : ValuedAlgebra p G₀ A Λ) :
    (idTraces : NormalizedTraces G₀ A Λ).IsTS2 D V := by
  refine ⟨idTraces_laws V _, fun H hH _ _ g x => ⟨?_, fun _ => rfl⟩⟩
  have := hH.2
  have := smul_mem_fixedPoints_conj_iff (Λ := Λ) g H x
  rwa [Subgroup.Normal.conj_smul_eq_self] at this

/-- The identity traces satisfy Axiom (TS3) (`X_{H,n} = 0`).
Catalogue: nt-def-tate-sen-axiom-ts3. -/
theorem idTraces_ts3 (D : GroupData p G₀ A) (V : ValuedAlgebra p G₀ A Λ) :
    (idTraces : NormalizedTraces G₀ A Λ).TS3 D V := by
  refine ⟨1, one_pos, fun G _ _ => ⟨_, le_rfl, fun n _ γ _ => ?_⟩⟩
  have hker : (idTraces : NormalizedTraces G₀ A Λ).ker (G ⊓ D.H₀) n = {0} := by
    ext x
    constructor
    · rintro ⟨-, hx⟩
      exact hx
    · rintro rfl
      exact ⟨fun _ => smul_zero _, rfl⟩
  rw [hker]
  refine ⟨⟨fun x hx => ?_, fun x hx y hy _ => ?_, fun y hy => ⟨0, rfl, ?_⟩⟩, fun x hx => ?_⟩
  · rw [Set.mem_singleton_iff.1 hx]
    simp
  · rw [Set.mem_singleton_iff.1 hx, Set.mem_singleton_iff.1 hy]
  · rw [Set.mem_singleton_iff.1 hy]
    simp
  · rw [Set.mem_singleton_iff.1 hx, smul_zero, sub_zero, (V.v_eq_top_iff 0).2 rfl]
    exact le_top

/-- (TS3) fails for traces with `R_{H,n} = 0` (so `X_{H,n} = Λ̃^H`) when `G₀` acts trivially on a
non-zero `Λ̃` and some `γ` has finite depth: `γ - 1 = 0` is not onto `X_{H,n} ∋ 1`.
Catalogue: nt-def-tate-sen-axiom-ts3. -/
theorem NormalizedTraces.not_ts3_of_trace_eq_zero (T : NormalizedTraces G₀ A Λ)
    (D : GroupData p G₀ A) (V : ValuedAlgebra p G₀ A Λ) (hT : ∀ H n x, T.trace H n x = 0)
    (htriv : ∀ (g : G₀) (x : Λ), g • x = x) {γ : G₀} (hγ : D.depthOver ⊤ γ ≠ ⊤) :
    ¬ T.TS3 D V := by
  rintro ⟨c, -, hc⟩
  obtain ⟨nG, -, hn⟩ := hc ⊤ isOpen_univ inferInstance
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hγ
  have hγn : D.depthOver ⊤ γ ≤ (max nG m : ℕ) := by
    rw [← hm]; exact_mod_cast le_max_right nG m
  obtain ⟨hbij, -⟩ := hn (max nG m) (le_max_left _ _) γ hγn
  have h1 : (1 : Λ) ∈ T.ker (⊤ ⊓ D.H₀) (max nG m) := ⟨fun h => htriv _ _, hT _ _ _⟩
  obtain ⟨x, -, hx⟩ := hbij.surjOn h1
  simp only [htriv, sub_self] at hx
  have h1 := V.v_one.1
  rw [← hx, (V.v_eq_top_iff 0).2 rfl] at h1
  exact WithTop.top_ne_coe h1

/-- (TS3) gives Fontaine–Ouyang's bounded inverse: every `y ∈ X_{H,n}` is `(γ - 1)x` with
`x ∈ X_{H,n}`, `v(x) ≥ v(y) - c₃`.
Catalogue: nt-def-tate-sen-axiom-ts3. -/
theorem NormalizedTraces.TS3.exists_preimage {T : NormalizedTraces G₀ A Λ}
    {D : GroupData p G₀ A} {V : ValuedAlgebra p G₀ A Λ} (h : T.TS3 D V) :
    ∃ c₃ : ℝ, 0 < c₃ ∧ ∀ G : Subgroup G₀, IsOpen (G : Set G₀) → G.Normal → ∃ nG : ℕ,
      ∀ n ≥ nG, ∀ γ : G₀, D.depthOver G γ ≤ n → ∀ y ∈ T.ker (G ⊓ D.H₀) n,
        ∃ x ∈ T.ker (G ⊓ D.H₀) n, γ • x - x = y ∧ V.v y ≤ V.v x + (c₃ : WithTop ℝ) := by
  obtain ⟨c, hc, hG⟩ := h
  refine ⟨c, hc, fun G hGo hGn => ?_⟩
  obtain ⟨nG, -, hn⟩ := hG G hGo hGn
  refine ⟨nG, fun n hn' γ hγ y hy => ?_⟩
  obtain ⟨hbij, hv⟩ := hn n hn' γ hγ
  obtain ⟨x, hx, rfl⟩ := hbij.surjOn hy
  exact ⟨x, hx, rfl, hv x hx⟩

/-- The identity traces satisfy (TS2) in the form of Remark 14.1.8.
Catalogue: nt-def-generalized-form-of-axiom-ts2-3-for-non-normal-h-g. -/
theorem idTraces_isTS2Gen (D : GroupData p G₀ A) (V : ValuedAlgebra p G₀ A Λ) :
    (idTraces : NormalizedTraces G₀ A Λ).IsTS2Gen D V :=
  ⟨idTraces_laws V _, fun H _ g _ _ x => ⟨smul_mem_fixedPoints_conj_iff g H x, fun _ => rfl⟩⟩

/-- (TS2) in the form of Remark 14.1.8 implies (TS2).
Catalogue: nt-def-generalized-form-of-axiom-ts2-3-for-non-normal-h-g. -/
theorem NormalizedTraces.IsTS2Gen.isTS2 {T : NormalizedTraces G₀ A Λ} {D : GroupData p G₀ A}
    {V : ValuedAlgebra p G₀ A Λ} (h : T.IsTS2Gen D V) : T.IsTS2 D V := by
  refine ⟨⟨h.1.1, fun H hH => ?_⟩, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := h.1.2 H hH.1
    refine ⟨h1, h2, fun n hn => ?_⟩
    obtain ⟨a, b, c, d, e, f⟩ := h3 n hn
    exact ⟨a, b, fun H₂ hH₂ => c H₂ hH₂.1, d, e, f⟩
  · exact (T.isEquivariantConj_iff fun H hH => hH.2).1 fun H hH => h.2 H hH.1

end Valued

section Cyclotomic

variable (p : ℕ) [hp : Fact p.Prime]

/-- The continuous character `a ↦ (1 + p)^a` of `ℤ_p`. -/
noncomputable def onePlusPChar : AddChar ℤ_[p] ℤ_[p] :=
  PadicInt.addChar_of_value_at_one (p : ℤ_[p])
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by
      rw [PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)))

/-- `a ↦ (1 + p)^a` is continuous. -/
theorem continuous_onePlusPChar : Continuous (onePlusPChar p) :=
  PadicInt.continuous_addChar_of_value_at_one _

/-- On `n ∈ ℕ`, `(1 + p)^{(·)}` is the natural power. -/
theorem onePlusPChar_natCast (n : ℕ) : onePlusPChar p n = ((((1 + p) ^ n : ℕ)) : ℤ_[p]) := by
  rw [← nsmul_one, AddChar.map_nsmul_eq_pow, onePlusPChar,
    PadicInt.addChar_of_value_at_one_def, add_comm]
  push_cast
  ring

/-- The kernel of `(1 + p)^{(·)}` is an ideal (`ℕ` is dense in `ℤ_p`). -/
theorem onePlusPChar_mul_eq_one {b : ℤ_[p]} (hb : onePlusPChar p b = 1) (c : ℤ_[p]) :
    onePlusPChar p (b * c) = 1 := by
  have h := PadicInt.denseRange_natCast.equalizer
    ((continuous_onePlusPChar p).comp (continuous_const_mul b))
    (continuous_const : Continuous fun _ : ℤ_[p] => (1 : ℤ_[p]))
    (funext fun n : ℕ => by
      simp only [Function.comp_apply]
      rw [mul_comm, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow, hb, one_pow])
  exact congr_fun h c

/-- `(1 + p)^a = 1` only for `a = 0` (else `(1 + p)^{p^k} = 1` in `ℕ`). -/
theorem onePlusPChar_eq_one {a : ℤ_[p]} (ha : onePlusPChar p a = 1) : a = 0 := by
  by_contra h0
  have h := onePlusPChar_mul_eq_one p ha ↑(PadicInt.unitCoeff h0)⁻¹
  have e : a * ↑(PadicInt.unitCoeff h0)⁻¹ = ((p ^ a.valuation : ℕ) : ℤ_[p]) := by
    have hs := PadicInt.unitCoeff_spec h0
    generalize PadicInt.unitCoeff h0 = u at hs ⊢
    generalize a.valuation = k at hs ⊢
    rw [hs, mul_comm, ← mul_assoc, Units.inv_mul, one_mul, Nat.cast_pow]
  rw [e, onePlusPChar_natCast] at h
  have h := Nat.cast_eq_one.1 h
  have : 1 < (1 + p) ^ p ^ (a.valuation) :=
    Nat.one_lt_pow (pow_ne_zero _ hp.out.ne_zero) (by have := hp.out.one_lt; omega)
  omega

/-- `a ↦ (1 + p)^a` as a homomorphism into `ℤ_p^×`. -/
noncomputable def onePlusPUnits : Multiplicative ℤ_[p] →* ℤ_[p]ˣ :=
  (onePlusPChar p).toMonoidHom.toHomUnits

/-- `a ↦ (1 + p)^a ∈ ℤ_p^×` is continuous. -/
theorem continuous_onePlusPUnits : Continuous (onePlusPUnits p) := by
  rw [Units.continuous_iff]
  refine ⟨(continuous_onePlusPChar p).comp continuous_toAdd, ?_⟩
  have : (fun x => (((onePlusPUnits p x)⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) =
      fun x => onePlusPChar p (-Multiplicative.toAdd x) := by
    funext x
    rw [← map_inv]
    rfl
  rw [this]
  exact (continuous_onePlusPChar p).comp (continuous_toAdd.neg)

/-- `a ↦ (1 + p)^a ∈ ℤ_p^×` is injective. -/
theorem injective_onePlusPUnits : Function.Injective (onePlusPUnits p) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  have : onePlusPChar p (Multiplicative.toAdd x) = 1 := congrArg Units.val hx
  exact Multiplicative.toAdd.injective (onePlusPChar_eq_one p this)

/-- `ψ = (1 + p)^{(·)}` as a continuous character. -/
noncomputable def cyclotomicChar : Multiplicative ℤ_[p] →ₜ* ℤ_[p]ˣ :=
  { onePlusPUnits p with continuous_toFun := continuous_onePlusPUnits p }

/-- The topology of `ℤ_p` is the `p`-adic one. -/
theorem padicInt_isAdic : IsAdic (Ideal.span {(p : ℤ_[p])}) := by
  have hmem : ∀ (n : ℕ) (x : ℤ_[p]),
      x ∈ ((Ideal.span {(p : ℤ_[p])} ^ n : Ideal ℤ_[p]) : Set ℤ_[p]) ↔
        x ∈ Metric.closedBall (0 : ℤ_[p]) ((p : ℝ) ^ (-n : ℤ)) := by
    intro n x
    rw [SetLike.mem_coe, Ideal.span_singleton_pow, mem_closedBall_zero_iff,
      PadicInt.norm_le_pow_iff_mem_span_pow]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  rw [isAdic_iff]
  refine ⟨fun n => ?_, fun s hs => ?_⟩
  · rw [show ((Ideal.span {(p : ℤ_[p])} ^ n : Ideal ℤ_[p]) : Set ℤ_[p]) =
      Metric.closedBall 0 ((p : ℝ) ^ (-n : ℤ)) from Set.ext (hmem n)]
    exact IsUltrametricDist.isOpen_closedBall _ (zpow_pos (by linarith) _).ne'
  · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hs
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp1)
    refine ⟨n, fun x hx => hball ?_⟩
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_lt (mem_closedBall_zero_iff.1 ((hmem n x).1 hx)) ?_
    rwa [zpow_neg, zpow_natCast, ← inv_pow]

/-- `ℤ_p` is `p`-adically separated and complete. -/
theorem padicInt_isAdicComplete : IsAdicComplete (Ideal.span {(p : ℤ_[p])}) ℤ_[p] := by
  rw [← PadicInt.maximalIdeal_eq_span_p]
  infer_instance

/-- `Γ ≅ ℤ_p` is totally disconnected. -/
instance : TotallyDisconnectedSpace (Multiplicative ℤ_[p]) :=
  inferInstanceAs (TotallyDisconnectedSpace ℤ_[p])

/-- Input 1 for `Γ ≅ ℤ_p`, `A = ℤ_p`, `ψ(a) = (1 + p)^a`. -/
noncomputable def cyclotomicGroupData : GroupData p (Multiplicative ℤ_[p]) ℤ_[p] where
  isAdic := padicInt_isAdic p
  isAdicComplete := padicInt_isAdicComplete p
  ψ := cyclotomicChar p
  exists_zp := ⟨cyclotomicChar p, injective_onePlusPUnits p, subset_rfl, by
    rw [Subtype.coe_preimage_self]; exact isOpen_univ⟩

/-- `Γ ≅ ℤ_p` acting trivially on `ℚ_p` (the `G_{ℚ_p}`-action on `ℚ_p ⊆ ℂ_p`). -/
abbrev trivialAction : MulSemiringAction (Multiplicative ℤ_[p]) ℚ_[p] where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

attribute [local instance] trivialAction

/-- The trivial action commutes with `ℤ_p`. -/
instance trivialAction_smulCommClass : SMulCommClass (Multiplicative ℤ_[p]) ℤ_[p] ℚ_[p] :=
  ⟨fun _ _ _ => rfl⟩

open Classical in
/-- The `p`-adic valuation `v_p : ℚ_p → ℝ ∪ {∞}`. -/
noncomputable def padicV (x : ℚ_[p]) : WithTop ℝ :=
  if x = 0 then ⊤ else ((x.valuation : ℝ) : WithTop ℝ)

/-- `v_p(x)` for `x ≠ 0`. -/
theorem padicV_of_ne {x : ℚ_[p]} (hx : x ≠ 0) : padicV p x = ((x.valuation : ℝ) : WithTop ℝ) :=
  if_neg hx

/-- `n ≤ v_p(x)` iff `‖x‖ ≤ p^{-n}`. -/
theorem le_padicV_iff (x : ℚ_[p]) (n : ℤ) :
    (((n : ℝ)) : WithTop ℝ) ≤ padicV p x ↔ ‖x‖ ≤ (p : ℝ) ^ (-n) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  by_cases hx : x = 0
  · simp [padicV, hx, zpow_nonneg (by linarith : (0 : ℝ) ≤ p)]
  · rw [padicV_of_ne p hx, WithTop.coe_le_coe, Int.cast_le, Padic.norm_eq_zpow_neg_valuation hx,
      zpow_le_zpow_iff_right₀ hp1, neg_le_neg_iff]

/-- `v_p(-1) = 0`. -/
theorem padicV_neg_one : (-1 : ℚ_[p]).valuation = 0 := by
  have h := Padic.valuation_mul (p := p) (x := -1) (y := -1) (by norm_num) (by norm_num)
  rw [neg_one_mul, neg_neg, Padic.valuation_one] at h
  omega

/-- Input 2 for `(Γ, ℤ_p)`: `ℚ_p` with `v_p` and the trivial action. -/
noncomputable def padicValuedAlgebra :
    ValuedAlgebra p (Multiplicative ℤ_[p]) ℤ_[p] ℚ_[p] where
  v := padicV p
  v_eq_top_iff x := by by_cases hx : x = 0 <;> simp [padicV, hx]
  v_one := by
    rw [padicV_of_ne p one_ne_zero, padicV_of_ne p (neg_ne_zero.2 one_ne_zero),
      Padic.valuation_one, padicV_neg_one]
    simp
  v_add x y := by
    by_cases hxy : x + y = 0
    · simp [padicV, hxy]
    by_cases hx : x = 0
    · subst hx; simp
    by_cases hy : y = 0
    · subst hy; simp
    rw [padicV_of_ne p hx, padicV_of_ne p hy, padicV_of_ne p hxy, ← WithTop.coe_min,
      WithTop.coe_le_coe, ← Int.cast_min, Int.cast_le]
    exact Padic.le_valuation_add hxy
  v_mul x y := by
    by_cases hx : x = 0
    · simp [padicV, hx]
    by_cases hy : y = 0
    · simp [padicV, hy]
    rw [padicV_of_ne p hx, padicV_of_ne p hy, padicV_of_ne p (mul_ne_zero hx hy),
      Padic.valuation_mul hx hy]
    push_cast
    exact le_rfl
  v_p := by
    have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    refine ⟨?_, fun x => ?_⟩
    · rw [padicV_of_ne p hp0, Padic.valuation_p]
      exact_mod_cast zero_lt_one
    · by_cases hx : x = 0
      · simp [padicV, hx]
      rw [padicV_of_ne p hp0, padicV_of_ne p hx, padicV_of_ne p (mul_ne_zero hp0 hx),
        Padic.valuation_mul hp0 hx]
      push_cast
      rfl
  complete s hs := by
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    have hc : CauchySeq s := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp1)
      obtain ⟨N, hN⟩ := hs n
      refine ⟨N, fun m hm k hk => ?_⟩
      rw [dist_eq_norm]
      have h := (le_padicV_iff p (s m - s k) n).1 (by exact_mod_cast hN m hm k hk)
      refine lt_of_le_of_lt h ?_
      rwa [zpow_neg, zpow_natCast, ← inv_pow]
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
    refine ⟨x, fun C => ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hx ((p : ℝ) ^ (-⌈C⌉))
      (zpow_pos (by linarith) _)
    refine ⟨N, fun n hn => le_trans ?_ ((le_padicV_iff p (s n - x) ⌈C⌉).2 ?_)⟩
    · exact_mod_cast Int.le_ceil C
    · rw [← dist_eq_norm]
      exact (hN n hn).le
  v_smul _ _ := rfl
  continuous_orbit x C := by
    refine Filter.univ_mem' fun g => ?_
    change (C : WithTop ℝ) ≤ padicV p (x - x)
    simp [padicV]

/-- The normalized traces `R_{H,n} = id`, `Λ_{H,n} = ℚ_p^H`, for `(Γ, ℤ_p, ℚ_p)`. -/
noncomputable def padicTraces : NormalizedTraces (Multiplicative ℤ_[p]) ℤ_[p] ℚ_[p] :=
  idTraces

/-- `padicTraces` satisfies (TS2) (as the identity traces do for every input). -/
theorem padicTraces_isTS2 :
    (padicTraces p).IsTS2 (cyclotomicGroupData p) (padicValuedAlgebra p) :=
  idTraces_isTS2 _ _

/-- `padicTraces` satisfies (TS3) (`X_{H,n} = 0`). -/
theorem padicTraces_ts3 :
    (padicTraces p).TS3 (cyclotomicGroupData p) (padicValuedAlgebra p) :=
  idTraces_ts3 _ _

/-- `1 ∈ ℤ_p` has depth `0`: `ψ(γ) = 1 + p ∉ Γ_1`, as `1 ∉ pℤ_p`. -/
theorem depth_cyclotomic_ofAdd_one :
    (cyclotomicGroupData p).depth (Multiplicative.ofAdd 1) = 0 := by
  refine le_antisymm (iInf₂_le 0 ?_) zero_le
  rintro ⟨x, ⟨⟨g, rfl⟩, -⟩, hx⟩
  simp only at hx
  rw [← map_pow] at hx
  have hg : g ^ p ^ (0 + 1) = Multiplicative.ofAdd 1 := injective_onePlusPUnits p hx
  have h1 : (p : ℤ_[p]) * Multiplicative.toAdd g = 1 := by
    have := congrArg Multiplicative.toAdd hg
    rwa [toAdd_pow, zero_add, pow_one, toAdd_ofAdd, nsmul_eq_mul] at this
  exact PadicInt.p_nonunit (IsUnit.of_mul_eq_one _ h1)

/-- `1 ∈ ℤ_p` generates a dense subgroup, so its depth in (TS3) is `0`. -/
theorem depthOver_cyclotomic_ofAdd_one :
    (cyclotomicGroupData p).depthOver ⊤ (Multiplicative.ofAdd 1) = 0 := by
  refine le_antisymm (iInf₂_le 0 fun g _ _ => ?_) zero_le
  have h : Dense (Subgroup.zpowers (Multiplicative.ofAdd (1 : ℤ_[p])) :
      Set (Multiplicative ℤ_[p])) := by
    refine (PadicInt.denseRange_natCast (p := p)).mono ?_
    rintro _ ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    change Multiplicative.ofAdd 1 ^ (k : ℤ) = Multiplicative.ofAdd (k : ℤ_[p])
    rw [zpow_natCast, ← ofAdd_nsmul, nsmul_one]
  exact closure_mono (fun _ hx => Subgroup.mem_sup_left hx) (h g)

/-- (TS3) fails for the zero traces (`X_{H,n} = ℚ_p^H`) over the cyclotomic Input 1 and `ℚ_p`, with
`γ = 1 ∈ ℤ_p` of depth `0`.
Catalogue: nt-def-tate-sen-axiom-ts3. -/
theorem zeroTraces_not_ts3 :
    ¬ (zeroTraces : NormalizedTraces (Multiplicative ℤ_[p]) ℤ_[p] ℚ_[p]).TS3
      (cyclotomicGroupData p) (padicValuedAlgebra p) :=
  NormalizedTraces.not_ts3_of_trace_eq_zero _ _ _ (fun _ _ _ => rfl) (fun _ _ => rfl)
    (γ := Multiplicative.ofAdd 1) (by rw [depthOver_cyclotomic_ofAdd_one p]; exact ENat.zero_ne_top)

/-- Input 1 at `p = 3`: `G₀ = Γ ≅ ℤ_3` (`Γ = Gal(ℚ_3(μ_{3^∞})/ℚ_3(μ_3))`), `A = ℤ_3`, and
`ψ(a) = 4^a`, the cyclotomic character `Γ ≅ 1 + 3ℤ_3 ⊆ ℤ_3^×`; `ψ` is injective, so `H₀ = 1`.
Catalogue: nt-def-input-1-of-the-tate-sen-formalism-profinite-group-data-a-g-0. -/
noncomputable def groupDataThree : GroupData 3 (Multiplicative ℤ_[3]) ℤ_[3] :=
  cyclotomicGroupData 3

/-- Input 2 at `p = 3` for `(Γ, ℤ_3)`: `Λ̃ = ℚ_3` with `v = v_3` (`v(3) = 1`), complete, with `Γ`
acting trivially (isometric and continuous). A witness only, not the MODEL: its action is trivial,
so isometry and continuity hold vacuously; the MODEL is `valuedAlgebraShiftThree`.
Catalogue: nt-def-input-2-of-the-tate-sen-formalism-a-complete-valued-topologi. -/
noncomputable def valuedAlgebraThree : ValuedAlgebra 3 (Multiplicative ℤ_[3]) ℤ_[3] ℚ_[3] :=
  padicValuedAlgebra 3

/-- Degenerate (TS2) data at `p = 3` on `Λ̃ = ℚ_3`: the identity traces `idTraces` (`c₂ = 1`,
`n(H) = 0`, `Λ_{H,n} = ℚ_3^H`, `R_{H,n} = id`, so `X_{H,n} = 0`), which satisfy (TS2) and (TS3)
for every input; a witness only, not a model of Tate's traces: the MODEL is `tateTracesThree`
(`R_{H,0} = 3⁻¹ Tr` on `ℚ_3^{ℤ/3}`).
Catalogue: nt-def-tate-sen-axiom-ts2. -/
noncomputable def normalizedTracesThree : NormalizedTraces (Multiplicative ℤ_[3]) ℤ_[3] ℚ_[3] :=
  padicTraces 3

/-- `normalizedTracesThree` satisfies Axiom (TS2).
Catalogue: nt-def-tate-sen-axiom-ts2. -/
theorem normalizedTracesThree_isTS2 :
    normalizedTracesThree.IsTS2 groupDataThree valuedAlgebraThree :=
  padicTraces_isTS2 3

/-- `normalizedTracesThree` satisfies Axiom (TS3).
Catalogue: nt-def-tate-sen-axiom-ts3. -/
theorem normalizedTracesThree_ts3 :
    normalizedTracesThree.TS3 groupDataThree valuedAlgebraThree :=
  padicTraces_ts3 3

end Cyclotomic

section Exclusions

/-- `ℤ/p` acting trivially on `𝔽_p = GaloisField p 1`. -/
abbrev zmodTrivialAction (p : ℕ) [Fact p.Prime] :
    MulSemiringAction (Multiplicative (ZMod p)) (GaloisField p 1) where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

attribute [local instance] zmodTrivialAction

/-- The trivial action commutes with `ℤ/p`. -/
instance zmodTrivialAction_smulCommClass (p : ℕ) [Fact p.Prime] :
    SMulCommClass (Multiplicative (ZMod p)) (ZMod p) (GaloisField p 1) :=
  ⟨fun _ _ _ => rfl⟩

/-- (TS1) with every subgroup admissible fails for `G₀ = ℤ/p` (discrete) acting trivially on
`Λ̃ = 𝔽_p` (trivial valuation): `H₁ = 1 ⊆ H₂ = G₀` has index `p > 1`; such an Input 2 exists.
Catalogue: nt-def-tate-sen-axiom-ts1. -/
theorem not_ts1On_zmod (p : ℕ) [Fact p.Prime] :
    Nonempty (ValuedAlgebra p (Multiplicative (ZMod p)) (ZMod p) (GaloisField p 1)) ∧
      ∀ V : ValuedAlgebra p (Multiplicative (ZMod p)) (ZMod p) (GaloisField p 1),
        ¬ V.TS1On fun _ => True := by
  refine ⟨ValuedAlgebra.nonempty_of_charP, fun V => ?_⟩
  refine V.not_ts1On_of_charP (fun _ _ => rfl) trivial trivial (le_top (a := ⊥)) ?_
  rw [Subgroup.relIndex_bot_left, Nat.card_congr Subgroup.topEquiv.toEquiv,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

end Exclusions

section ShiftModel

/-- `ℤ_3` acting on `Λ̃ = ℚ_3^{ℤ/3}` by cyclic shift through `ℤ_3 → ℤ/3`:
`(g • f)(i) = f(i - (g mod 3))`. -/
noncomputable abbrev shiftAction : MulSemiringAction (Multiplicative ℤ_[3]) (ZMod 3 → ℚ_[3]) where
  smul g f i := f (i - PadicInt.toZMod (Multiplicative.toAdd g))
  one_smul f := by
    funext i
    change f (i - PadicInt.toZMod 0) = f i
    rw [map_zero, sub_zero]
  mul_smul g h f := by
    funext i
    change f (i - PadicInt.toZMod (Multiplicative.toAdd g + Multiplicative.toAdd h)) =
      f (i - PadicInt.toZMod (Multiplicative.toAdd g) - PadicInt.toZMod (Multiplicative.toAdd h))
    rw [map_add, sub_add_eq_sub_sub]
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

attribute [local instance] shiftAction

/-- The shift commutes with `ℤ_3`. -/
instance shiftAction_smulCommClass :
    SMulCommClass (Multiplicative ℤ_[3]) ℤ_[3] (ZMod 3 → ℚ_[3]) :=
  ⟨fun _ _ _ => rfl⟩

/-- `(g • f)(i) = f(i - (g mod 3))`. -/
theorem shiftAction_apply (g : Multiplicative ℤ_[3]) (f : ZMod 3 → ℚ_[3]) (i : ZMod 3) :
    (g • f) i = f (i - PadicInt.toZMod (Multiplicative.toAdd g)) :=
  rfl

/-- `v(f) = min_i v_3(f(i))` on `ℚ_3^{ℤ/3}`. -/
noncomputable def shiftV (f : ZMod 3 → ℚ_[3]) : WithTop ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i => padicV 3 (f i)

/-- `c ≤ v(f)` iff `c ≤ v_3(f(i))` for every `i`. -/
theorem le_shiftV_iff (c : WithTop ℝ) (f : ZMod 3 → ℚ_[3]) :
    c ≤ shiftV f ↔ ∀ i, c ≤ padicV 3 (f i) := by
  simp [shiftV, Finset.le_inf'_iff]

/-- `v(f) ≤ v_3(f(i))`. -/
theorem shiftV_le (f : ZMod 3 → ℚ_[3]) (i : ZMod 3) : shiftV f ≤ padicV 3 (f i) :=
  (le_shiftV_iff _ f).1 le_rfl i

/-- `v` of a constant function. -/
theorem shiftV_const (x : ℚ_[3]) : shiftV (fun _ => x) = padicV 3 x :=
  Finset.inf'_const _ _

/-- Input 2 for `(ℤ_3, ℤ_3)` with a NON-trivial action: `Λ̃ = ℚ_3^{ℤ/3}` (functions on
`ℤ/3 = Fin 3`, a product of fields, not a domain) with `v(f) = min_i v_3(f(i))`, complete, and
`Γ ≅ ℤ_3` permuting the coordinates cyclically through `ℤ_3 → ℤ/3`; the action is isometric, and
continuous because its kernel `3ℤ_3` is open.
Catalogue: nt-def-input-2-of-the-tate-sen-formalism-a-complete-valued-topologi. -/
noncomputable def valuedAlgebraShiftThree :
    ValuedAlgebra 3 (Multiplicative ℤ_[3]) ℤ_[3] (ZMod 3 → ℚ_[3]) where
  v := shiftV
  v_eq_top_iff f := by
    let _ := trivialAction 3
    rw [← top_le_iff, le_shiftV_iff, funext_iff]
    refine forall_congr' fun i => ?_
    rw [top_le_iff]
    exact (padicValuedAlgebra 3).v_eq_top_iff (f i)
  v_one := by
    let _ := trivialAction 3
    refine ⟨?_, ?_⟩
    · exact (shiftV_const 1).trans (padicValuedAlgebra 3).v_one.1
    · exact (shiftV_const (-1)).trans (padicValuedAlgebra 3).v_one.2
  v_add f g := letI := trivialAction 3; (le_shiftV_iff _ _).2 fun i =>
    (min_le_min (shiftV_le f i) (shiftV_le g i)).trans ((padicValuedAlgebra 3).v_add _ _)
  v_mul f g := letI := trivialAction 3; (le_shiftV_iff _ _).2 fun i =>
    (add_le_add (shiftV_le f i) (shiftV_le g i)).trans ((padicValuedAlgebra 3).v_mul _ _)
  v_p := by
    let _ := trivialAction 3
    have h3 : shiftV ((3 : ℕ) : ZMod 3 → ℚ_[3]) = padicV 3 ((3 : ℕ) : ℚ_[3]) :=
      shiftV_const _
    have hp3 : ∀ x : ℚ_[3], padicV 3 (((3 : ℕ) : ℚ_[3]) * x) =
        padicV 3 ((3 : ℕ) : ℚ_[3]) + padicV 3 x := (padicValuedAlgebra 3).v_p.2
    refine ⟨h3 ▸ (padicValuedAlgebra 3).v_p.1, fun f => le_antisymm ?_ ?_⟩
    · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        fun i => padicV 3 (f i)
      change shiftV f = padicV 3 (f i) at hi
      rw [h3, hi, ← hp3]
      exact shiftV_le _ i
    · rw [h3, le_shiftV_iff]
      intro i
      change _ ≤ padicV 3 (((3 : ℕ) : ℚ_[3]) * f i)
      rw [hp3]
      exact add_le_add le_rfl (shiftV_le f i)
  complete s hs := by
    let _ := trivialAction 3
    have h : ∀ i, ∃ x : ℚ_[3], ∀ C : ℝ, ∃ N, ∀ n ≥ N, (C : WithTop ℝ) ≤ padicV 3 (s n i - x) :=
      fun i => (padicValuedAlgebra 3).complete (fun n => s n i) fun C => by
        obtain ⟨N, hN⟩ := hs C
        exact ⟨N, fun m hm n hn => (le_shiftV_iff _ _).1 (hN m hm n hn) i⟩
    choose x hx using h
    refine ⟨x, fun C => ?_⟩
    choose N hN using fun i => hx i C
    exact ⟨Finset.univ.sup N, fun n hn => (le_shiftV_iff _ _).2 fun i =>
      hN i n ((Finset.le_sup (Finset.mem_univ i)).trans hn)⟩
  v_smul g f := by
    refine le_antisymm ((le_shiftV_iff _ _).2 fun i => ?_) ((le_shiftV_iff _ _).2 fun i => ?_)
    · have := shiftV_le (g • f) (i + PadicInt.toZMod (Multiplicative.toAdd g))
      rwa [shiftAction_apply, add_sub_cancel_right] at this
    · rw [shiftAction_apply]
      exact shiftV_le f _
  continuous_orbit f C := by
    have hball : Metric.ball (0 : ℤ_[3]) 1 ∈ 𝓝 (0 : ℤ_[3]) := Metric.ball_mem_nhds _ one_pos
    refine Filter.mem_of_superset hball fun g hg => ?_
    have h0 : PadicInt.toZMod (Multiplicative.toAdd g) = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal,
        PadicInt.mem_nonunits]
      exact mem_ball_zero_iff.1 hg
    have : g • f - f = 0 := by
      funext i
      rw [Pi.sub_apply, shiftAction_apply, h0, sub_zero, sub_self]
      rfl
    change (C : WithTop ℝ) ≤ shiftV (g • f - f)
    rw [this, (le_shiftV_iff _ _)]
    intro i
    simp [padicV]

/-- The shift action on `ℚ_3^{ℤ/3}` is not trivial: `1 ∈ ℤ_3` moves `δ_0` to `δ_1`.
Catalogue: nt-def-input-2-of-the-tate-sen-formalism-a-complete-valued-topologi. -/
theorem shiftAction_ne :
    (Multiplicative.ofAdd (1 : ℤ_[3])) • (Pi.single 0 1 : ZMod 3 → ℚ_[3]) ≠ Pi.single 0 1 := by
  intro h
  have := congr_fun h 1
  rw [shiftAction_apply] at this
  simp at this

end ShiftModel

section TraceModel

attribute [local instance] shiftAction

/-- The constant functions `ℚ_3 ⊆ ℚ_3^{ℤ/3}`, as a `ℤ_3`-subalgebra. -/
def constSubalgebra : Subalgebra ℤ_[3] (ZMod 3 → ℚ_[3]) where
  carrier := {f | ∀ i, f i = f 0}
  mul_mem' {a b} ha hb i := by
    show a i * b i = a 0 * b 0
    rw [ha i, hb i]
  add_mem' {a b} ha hb i := by
    show a i + b i = a 0 + b 0
    rw [ha i, hb i]
  algebraMap_mem' _ _ := rfl

/-- Membership in the constants. -/
theorem mem_constSubalgebra (f : ZMod 3 → ℚ_[3]) : f ∈ constSubalgebra ↔ ∀ i, f i = f 0 :=
  Iff.rfl

/-- The normalized trace `R(f) = 3⁻¹ Σ_i f(i)` of `ℚ_3^{ℤ/3}/ℚ_3`, a constant. -/
noncomputable def avgThree (f : ZMod 3 → ℚ_[3]) : ZMod 3 → ℚ_[3] :=
  fun _ => (3 : ℚ_[3])⁻¹ * ∑ i, f i

/-- `R(f)` is constant. -/
theorem avgThree_mem (f : ZMod 3 → ℚ_[3]) : avgThree f ∈ constSubalgebra := fun _ => rfl

/-- `R` is a section: `R(a) = a` for `a` constant. -/
theorem avgThree_of_mem {a : ZMod 3 → ℚ_[3]} (ha : a ∈ constSubalgebra) : avgThree a = a := by
  funext i
  have hs : ∑ j, a j = 3 * a 0 := by
    rw [Finset.sum_congr rfl fun j _ => ha j, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul]
    norm_num
  rw [avgThree, hs, ha i, ← mul_assoc, inv_mul_cancel₀ (by norm_num), one_mul]

/-- `R` is linear over the constants. -/
theorem avgThree_linear {a : ZMod 3 → ℚ_[3]} (ha : a ∈ constSubalgebra)
    (x y : ZMod 3 → ℚ_[3]) : avgThree (a * x + y) = a * avgThree x + avgThree y := by
  funext i
  have hs : ∑ j, a j * x j = a 0 * ∑ j, x j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [ha j]
  simp only [avgThree, Pi.add_apply, Pi.mul_apply, Finset.sum_add_distrib, hs, ha i]
  ring

/-- `g(R f) = R(g f)`. -/
theorem smul_avgThree (g : Multiplicative ℤ_[3]) (f : ZMod 3 → ℚ_[3]) :
    g • avgThree f = avgThree (g • f) := by
  funext i
  rw [shiftAction_apply]
  simp only [avgThree, shiftAction_apply]
  congr 1
  exact (Equiv.sum_comp (Equiv.subRight (PadicInt.toZMod (Multiplicative.toAdd g))) f).symm

/-- `g(Λ_{H,0}) = Λ_{H,0}`: the constants are stable under the shift. -/
theorem smul_mem_constSubalgebra_iff (g : Multiplicative ℤ_[3]) (f : ZMod 3 → ℚ_[3]) :
    g • f ∈ constSubalgebra ↔ f ∈ constSubalgebra := by
  set c := PadicInt.toZMod (Multiplicative.toAdd g)
  simp only [mem_constSubalgebra, shiftAction_apply]
  constructor
  · intro h i
    have h1 := h (i + c)
    have h2 := h c
    rw [add_sub_cancel_right] at h1
    rw [sub_self] at h2
    rw [h1, h2]
  · intro h i
    exact (h _).trans (h _).symm

/-- The constants are fixed by `G₀`. -/
theorem smul_eq_of_mem_constSubalgebra {f : ZMod 3 → ℚ_[3]} (hf : f ∈ constSubalgebra)
    (g : Multiplicative ℤ_[3]) : g • f = f := by
  funext i
  rw [shiftAction_apply, hf, hf i]

/-- A sum has valuation at least the least valuation of its terms. -/
theorem le_padicV_sum {c : WithTop ℝ} (f : ZMod 3 → ℚ_[3]) (h : ∀ i, c ≤ padicV 3 (f i)) :
    c ≤ padicV 3 (∑ i, f i) := by
  let _ := trivialAction 3
  induction (Finset.univ : Finset (ZMod 3)) using Finset.induction_on with
  | empty =>
    simp [padicV]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (le_min (h j) ih).trans ((padicValuedAlgebra 3).v_add _ _)

/-- `v_3(3) = 1`. -/
theorem padicV_three : padicV 3 ((3 : ℕ) : ℚ_[3]) = 1 := by
  rw [padicV_of_ne 3 (by norm_num), Padic.valuation_p]
  simp

/-- (TS2)(4) for `R`: `v(R f) ≥ v(f) - 1`. -/
theorem shiftV_le_avgThree (f : ZMod 3 → ℚ_[3]) : shiftV f ≤ shiftV (avgThree f) + 1 := by
  let _ := trivialAction 3
  have h1 := le_padicV_sum f (shiftV_le f)
  have e : ∑ i, f i = ((3 : ℕ) : ℚ_[3]) * ((3 : ℚ_[3])⁻¹ * ∑ i, f i) := by
    rw [← mul_assoc, Nat.cast_ofNat, mul_inv_cancel₀ (by norm_num), one_mul]
  have hp3 : ∀ x : ℚ_[3], padicV 3 (((3 : ℕ) : ℚ_[3]) * x) =
      padicV 3 ((3 : ℕ) : ℚ_[3]) + padicV 3 x := (padicValuedAlgebra 3).v_p.2
  rw [e, hp3, padicV_three] at h1
  rw [show avgThree f = fun _ => (3 : ℚ_[3])⁻¹ * ∑ i, f i from rfl, shiftV_const, add_comm]
  exact h1

/-- An element of valuation `≥ C` for every `C` is `0`. -/
theorem eq_zero_of_forall_le_padicV {x : ℚ_[3]} (h : ∀ C : ℝ, (C : WithTop ℝ) ≤ padicV 3 x) :
    x = 0 := by
  let _ := trivialAction 3
  refine ((padicValuedAlgebra 3).v_eq_top_iff x).1 ?_
  change padicV 3 x = ⊤
  generalize padicV 3 x = w at h
  induction w with
  | top => rfl
  | coe r => exact absurd (WithTop.coe_le_coe.1 (h (r + 1))) (by linarith)

/-- The constants are `v`-closed in `ℚ_3^{ℤ/3}`. -/
theorem mem_constSubalgebra_of_approx {x : ZMod 3 → ℚ_[3]}
    (hx : ∀ C : ℝ, ∃ y ∈ constSubalgebra, (C : WithTop ℝ) ≤ shiftV (x - y)) :
    x ∈ constSubalgebra := by
  let _ := trivialAction 3
  intro i
  refine sub_eq_zero.1 (eq_zero_of_forall_le_padicV fun C => ?_)
  obtain ⟨y, hy, hC⟩ := hx C
  have e : x i - x 0 = (x - y) i + -((x - y) 0) := by
    simp only [Pi.sub_apply, hy i]
    ring
  rw [e]
  refine le_trans ?_ ((padicValuedAlgebra 3).v_add _ _)
  rw [(padicValuedAlgebra 3).v_neg]
  exact le_min (hC.trans (shiftV_le _ i)) (hC.trans (shiftV_le _ 0))

/-- Tate's normalized traces for the split `ℤ/3`-extension `Λ̃ = ℚ_3^{ℤ/3}` of `ℚ_3`, on which
`Γ ≅ ℤ_3` acts through `Γ/Γ_1 = ℤ/3` by cyclic shift (`valuedAlgebraShiftThree`): `c₂ = 1`,
`n(H) = 0`; `Λ_{H,0} = ℚ_3 = Λ̃^{Γ}` (the constants) with `R_{H,0} = 3⁻¹ Tr_{Λ̃/ℚ_3}` (the average
of the coordinates, `v(R x) ≥ v(x) - 1`); and for `n ≥ 1`, where `Γ_n = 3^n ℤ_3` acts trivially,
`Λ_{H,n} = Λ̃^H` with `R_{H,n} = id` — the finite-level form `R_n = p^{-(m-n)} Tr_{L_m/L_n}` of
Tate's traces (Brinon–Conrad §14.1, pp. 237–238), with `L_0 = ℚ_3`, `L_n = Λ̃` for `n ≥ 1`. Not the
identity traces: `X_{⊥,0} = {f : Σ_i f(i) = 0} ≠ 0` (`tateTracesThree_ker_ne`). It satisfies (TS2)
(`tateTracesThree_isTS2`), its Remark 14.1.8 form and (TS3) (`tateTracesThree_ts3`).
Catalogue: nt-def-tate-sen-axiom-ts2. -/
noncomputable def tateTracesThree :
    NormalizedTraces (Multiplicative ℤ_[3]) ℤ_[3] (ZMod 3 → ℚ_[3]) where
  c₂ := 1
  threshold _ := 0
  level H n := if n = 0 then constSubalgebra else fixedSubalgebra H
  trace _ n := if n = 0 then avgThree else id

/-- `R_{H,0}` is the average of the coordinates. -/
theorem tateTracesThree_trace_zero (H : Subgroup (Multiplicative ℤ_[3])) :
    tateTracesThree.trace H 0 = avgThree :=
  rfl

/-- `R_{⊥,0}` is not the identity: `R(δ_0) = 1/3 ≠ δ_0`, so `X_{⊥,0} ∋ δ_0 - δ_1` is non-zero.
Catalogue: nt-def-tate-sen-axiom-ts2. -/
theorem tateTracesThree_ker_ne :
    (Pi.single 0 1 - Pi.single 1 1 : ZMod 3 → ℚ_[3]) ∈ tateTracesThree.ker ⊥ 0 ∧
      (Pi.single 0 1 - Pi.single 1 1 : ZMod 3 → ℚ_[3]) ≠ 0 := by
  refine ⟨⟨fun h => ?_, ?_⟩, fun h => ?_⟩
  · rw [show h = 1 from Subtype.ext (Subgroup.mem_bot.1 h.2)]
    exact one_smul _ _
  · rw [tateTracesThree_trace_zero]
    funext i
    simp [avgThree, Finset.sum_sub_distrib]
  · have := congr_fun h 0
    simp at this

/-- `tateTracesThree` satisfies the laws of (TS2) for every admissible class.
Catalogue: nt-def-tate-sen-axiom-ts2. -/
theorem tateTracesThree_laws (adm : Subgroup (Multiplicative ℤ_[3]) → Prop) :
    tateTracesThree.Laws valuedAlgebraShiftThree adm := by
  have hid := idTraces_laws (A := ℤ_[3]) valuedAlgebraShiftThree adm
  refine ⟨one_pos, fun H hH => ⟨fun m _ n _ hmn => ?_, fun x _ C => ?_, fun n _ => ?_⟩⟩
  · change (if m = 0 then constSubalgebra else fixedSubalgebra H) ≤
      (if n = 0 then constSubalgebra else fixedSubalgebra H)
    by_cases hm : m = 0
    · by_cases hn : n = 0
      · rw [if_pos hm, if_pos hn]
      · rw [if_pos hm, if_neg hn]
        exact fun f hf h => smul_eq_of_mem_constSubalgebra hf h
    · rw [if_neg hm, if_neg (by omega)]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    change (C : WithTop ℝ) ≤ shiftV ((if n = 0 then avgThree else id) x - x)
    rw [if_neg (by omega), id, sub_self, le_shiftV_iff]
    intro i
    simp [padicV]
  by_cases hn : n = 0
  · subst hn
    change (constSubalgebra : Set (ZMod 3 → ℚ_[3])) ⊆ _ ∧ _
    refine ⟨fun f hf h => smul_eq_of_mem_constSubalgebra hf h, fun x hx =>
      mem_constSubalgebra_of_approx hx, fun H₂ _ _ _ => ⟨le_rfl, fun _ _ => rfl⟩,
      fun x _ => ⟨avgThree_mem x, shiftV_le_avgThree x⟩, fun a ha => avgThree_of_mem ha,
      fun a ha x _ y _ => avgThree_linear ha x y⟩
  · have hl : ∀ H', tateTracesThree.level H' n = (idTraces (A := ℤ_[3])).level H' n :=
      fun _ => if_neg hn
    have ht : ∀ H', tateTracesThree.trace H' n = (idTraces (A := ℤ_[3])).trace H' n :=
      fun _ => if_neg hn
    simp only [hl, ht]
    exact (hid.2 H hH).2.2 n (Nat.zero_le n)

/-- `tateTracesThree` satisfies (TS2)(3) in the conjugation form of Remark 14.1.8.
Catalogue: nt-def-generalized-form-of-axiom-ts2-3-for-non-normal-h-g. -/
theorem tateTracesThree_isEquivariantConj (adm : Subgroup (Multiplicative ℤ_[3]) → Prop) :
    tateTracesThree.IsEquivariantConj adm := by
  intro H _ g n _ x
  by_cases hn : n = 0
  · subst hn
    exact ⟨smul_mem_constSubalgebra_iff g x, fun _ => smul_avgThree g x⟩
  · change (g • x ∈ (if n = 0 then constSubalgebra else fixedSubalgebra _) ↔
      x ∈ (if n = 0 then constSubalgebra else fixedSubalgebra H)) ∧
      (_ → g • (if n = 0 then avgThree else id) x = (if n = 0 then avgThree else id) (g • x))
    rw [if_neg hn, if_neg hn, if_neg hn]
    exact ⟨smul_mem_fixedPoints_conj_iff g H x, fun _ => rfl⟩

/-- `tateTracesThree` satisfies (TS2) in the form of Remark 14.1.8, for every Input 1 on
`(ℤ_3, ℤ_3)`. Catalogue: nt-def-generalized-form-of-axiom-ts2-3-for-non-normal-h-g. -/
theorem tateTracesThree_isTS2Gen (D : GroupData 3 (Multiplicative ℤ_[3]) ℤ_[3]) :
    tateTracesThree.IsTS2Gen D valuedAlgebraShiftThree :=
  ⟨tateTracesThree_laws _, tateTracesThree_isEquivariantConj _⟩

/-- `tateTracesThree` satisfies Axiom (TS2) over the cyclotomic Input 1 `groupDataThree` and the
shift Input 2 `valuedAlgebraShiftThree`.
Catalogue: nt-def-tate-sen-axiom-ts2. -/
theorem tateTracesThree_isTS2 :
    tateTracesThree.IsTS2 groupDataThree valuedAlgebraShiftThree :=
  (tateTracesThree_isTS2Gen groupDataThree).isTS2

/-- `tateTracesThree` satisfies Axiom (TS3) (`n(G) ≥ 1`, where `X_{H,n} = 0`).
Catalogue: nt-def-tate-sen-axiom-ts3. -/
theorem tateTracesThree_ts3 (D : GroupData 3 (Multiplicative ℤ_[3]) ℤ_[3]) :
    tateTracesThree.TS3 D valuedAlgebraShiftThree := by
  refine ⟨1, one_pos, fun G _ _ =>
    ⟨max (D.n₁ G) 1, max_le (le_max_left _ _) (Nat.zero_le _), fun n hn γ _ => ?_⟩⟩
  have hn0 : n ≠ 0 := by have := le_max_right (D.n₁ G) 1; omega
  have hker : tateTracesThree.ker (G ⊓ D.H₀) n = {0} := by
    ext x
    constructor
    · rintro ⟨-, hx⟩
      change (if n = 0 then avgThree else id) x = 0 at hx
      rwa [if_neg hn0] at hx
    · rintro rfl
      exact ⟨fun _ => smul_zero _, by
        change (if n = 0 then avgThree else id) 0 = 0
        rw [if_neg hn0]; rfl⟩
  rw [hker]
  refine ⟨⟨fun x hx => ?_, fun x hx y hy _ => ?_, fun y hy => ⟨0, rfl, ?_⟩⟩, fun x hx => ?_⟩
  · rw [Set.mem_singleton_iff.1 hx]
    simp
  · rw [Set.mem_singleton_iff.1 hx, Set.mem_singleton_iff.1 hy]
  · rw [Set.mem_singleton_iff.1 hy]
    simp
  · rw [Set.mem_singleton_iff.1 hx, smul_zero, sub_zero,
      ((valuedAlgebraShiftThree).v_eq_top_iff 0).2 rfl]
    exact le_top

end TraceModel

section CyclotomicTower

open ComplementaryLemmas.TateSen

variable {p : ℕ} [Fact p.Prime]

/-- Tate's normalized traces for the completion of `ℚ_p(μ_{p^∞})`, `p` odd, with the cyclotomic
character of `Gal(ℚ_p(μ_{p^∞})/ℚ_p)`, satisfy (TS2) and (TS3). -/
theorem isTS2_and_ts3_tateTraces (hp2 : p ≠ 2) :
    (tateTraces p).IsTS2 (cyclotomicData hp2) (cyclotomicValuedAlgebra p) ∧
      (tateTraces p).TS3 (cyclotomicData hp2) (cyclotomicValuedAlgebra p) := by
  refine ⟨tateTraces_isTS2 hp2, ?_⟩
  obtain ⟨c, hc, h⟩ := tateTraces_ts3 hp2
  refine ⟨c, hc, fun G hG hGn => ?_⟩
  obtain ⟨nG, hnG, h'⟩ := h G hG hGn
  exact ⟨nG, hnG, fun n hn γ hγ => h' n hn γ fun g hg =>
    ((cyclotomicData hp2).depthOver_le_iff G γ n).1 hγ g hg.1 hg.2⟩

/-- (TS3) can hold although every `X_{H,n}`, `H = H₀`, has non-zero vectors fixed by an element with
`ψ(γ) = -1`: it does for the traces just named. -/
theorem exists_ts3_and_fixed : ∃ (G₀ Λ : Type) (_ : Group G₀) (_ : TopologicalSpace G₀)
    (_ : IsTopologicalGroup G₀) (_ : CompactSpace G₀) (_ : T2Space G₀)
    (_ : TotallyDisconnectedSpace G₀) (_ : CommRing Λ) (_ : Algebra ℤ_[3] Λ)
    (_ : MulSemiringAction G₀ Λ) (_ : SMulCommClass G₀ ℤ_[3] Λ) (D : GroupData 3 G₀ ℤ_[3])
    (V : ValuedAlgebra 3 G₀ ℤ_[3] Λ) (T : NormalizedTraces G₀ ℤ_[3] Λ), T.TS3 D V ∧
      ∃ γ, D.ψ γ = -1 ∧ ∀ n, ∃ x ∈ T.ker D.H₀ n, x ≠ 0 ∧ γ • x = x := by
  have h : 3 ≠ 2 := by decide
  obtain ⟨γ, hγ⟩ := surjective_character 3 (-1)
  refine ⟨_, _, _, _, inferInstance, inferInstance, inferInstance, inferInstance, _, _, _,
    inferInstance, cyclotomicData h, cyclotomicValuedAlgebra 3, tateTraces 3,
    (isTS2_and_ts3_tateTraces h).2, γ, hγ, fun n => ?_⟩
  rw [cyclotomicData_H₀]
  exact exists_fixed_mem_ker h hγ n

end CyclotomicTower

end TateSen
