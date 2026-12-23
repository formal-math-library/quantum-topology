/-
A transport composes around every square of adjacent vectors.
-/
import Canon.Lemmas.StableMappingClass.Torelli.Unimodular.Triangle
import Mathlib.Tactic.Group

/-!
# Every square composes

Two common neighbours `c`, `c'` of `x` and `e` agree when the two paths from `x` to `e` through
them have the same value.  Any two do, by induction on `n = |ω(x, e)|`: they agree as soon as
`|ω(c, c')| < n`, as then the square may be read along its other diagonal.  Two common neighbours
with the same products are joined by halving `|ω(c, c')|`, and one short step joins the two
possible signs.

## Main results

* `StableMappingClass.Unimodular.IsTransport.agree`
-/

namespace StableMappingClass.Unimodular

variable {V G : Type*} [AddCommGroup V] [Group G] {ω : LinearMap.BilinForm ℤ V} {τ : V → V → G}

/-- A vector adjacent to both of two given ones. -/
def IsCommon (ω : LinearMap.BilinForm ℤ V) (x e c : V) : Prop := Adj ω x c ∧ Adj ω e c

/-- The two paths from `x` to `e` through `c` and `c'` have the same value. -/
def Agree (τ : V → V → G) (x e c c' : V) : Prop := τ x c * τ c e = τ x c' * τ c' e

/-- A common neighbour may be negated. -/
theorem IsCommon.neg {x e c : V} (hc : IsCommon ω x e c) : IsCommon ω x e (-c) :=
  ⟨hc.1.neg_right, hc.2.neg_right⟩

/-- A translate orthogonal to both vectors is again a common neighbour. -/
theorem IsCommon.add {x e c k : V} (hc : IsCommon ω x e c) (hx : ω x k = 0) (he : ω e k = 0) :
    IsCommon ω x e (c + k) := by
  simpa [IsCommon, Adj, hx, he] using hc

namespace IsTransport

variable (hτ : IsTransport ω τ) (h : IsLattice ω) {x e c c' : V}
include hτ h

/-- Adjacent common neighbours agree. -/
theorem agree_of_adj (hc : IsCommon ω x e c) (hc' : IsCommon ω x e c') (hcc' : Adj ω c c') :
    Agree τ x e c c' := by
  rw [Agree, ← hτ.triangle h hcc' (h.adj_symm hc'.2) (h.adj_symm hc.2), ← mul_assoc,
    hτ.triangle h hc.1 hcc' hc'.1]

/-- Common neighbours agree when the square composes along the other diagonal. -/
theorem agree_of_diagonal (hc : IsCommon ω x e c) (hc' : IsCommon ω x e c')
    (hsq : Agree τ c c' x e) : Agree τ x e c c' := by
  rw [Agree, hτ.inv x c hc.1, hτ.inv c' e (h.adj_symm hc'.2)] at hsq
  rw [Agree]
  calc τ x c * τ c e
      = τ x c * (τ c e * (τ c' e)⁻¹) * τ c' e := by group
    _ = τ x c * ((τ x c)⁻¹ * τ x c') * τ c' e := by rw [hsq]
    _ = τ x c' * τ c' e := by group

/-- Common neighbours of two orthogonal vectors agree. -/
theorem agree_of_orthogonal (h0 : ω x e = 0) (hc : IsCommon ω x e c) (hc' : IsCommon ω x e c') :
    Agree τ x e c c' := by
  have hex : ω e x = 0 := by rw [h.swap x e, h0, neg_zero]
  have step : ∀ j : ℤ, Agree τ x e c (c + j • x) := by
    intro j
    have com : ∀ i : ℤ, IsCommon ω x e (c + i • x) := fun i =>
      hc.add (by simp [h.alt]) (by simp [hex])
    have adj : ∀ i : ℤ, Adj ω (c + i • x) (c + (i + 1) • x) := fun i => by
      have := h.adj_symm hc.1
      rcases this with e' | e' <;> simp [Adj, h.alt, h.swap c x, e']
    induction j using Int.induction_on with
    | zero => simp [Agree]
    | succ i ih => exact ih.trans (hτ.agree_of_adj h (com _) (com _) (adj i))
    | pred i ih =>
      refine ih.trans (Eq.symm (hτ.agree_of_adj h (com _) (com _) ?_))
      simpa using adj (-(i : ℤ) - 1)
  obtain ⟨j, hj⟩ : ∃ j : ℤ, ω c c' + j * ω x c' = 1 :=
    ⟨(1 - ω c c') * ω x c', by linear_combination (1 - ω c c') * hc'.1.mul_self⟩
  have hcj : IsCommon ω x e (c + j • x) := hc.add (by simp [h.alt]) (by simp [hex])
  exact (step j).trans (hτ.agree_of_adj h hcj hc' (Or.inl (by simpa using hj)))

omit hτ in
/-- Common neighbours with the same products agree, if those with products below `|ω(x, e)|`
between them do. -/
theorem agree_of_same_products (hne : ω x e ≠ 0)
    (small : ∀ c c', IsCommon ω x e c → IsCommon ω x e c' →
      (ω c c').natAbs < (ω x e).natAbs → Agree τ x e c c')
    (hc : IsCommon ω x e c) (hc' : IsCommon ω x e c') (hx : ω x c' = ω x c)
    (he : ω e c' = ω e c) : Agree τ x e c c' := by
  induction hM : (ω c c').natAbs using Nat.strong_induction_on generalizing c c' with
  | _ M ih =>
    by_cases hlt : (ω c c').natAbs < (ω x e).natAbs
    · exact small c c' hc hc' hlt
    have hnpos : 0 < (ω x e).natAbs := Int.natAbs_pos.2 hne
    have hxδ : ω x (c' - c) = 0 := by simp [hx]
    have heδ : ω e (c' - c) = 0 := by simp [he]
    have hMeq : ω c (c' - c) = ω c c' := by simp [h.alt]
    have hδ : c' - c ≠ 0 := fun h0 => by
      rw [h0, map_zero] at hMeq; omega
    obtain ⟨m, u, hm, hmu, w, hw⟩ := h.divides _ hδ
    have hxu : ω x u = 0 := by
      rw [hmu, map_zsmul, smul_eq_mul] at hxδ
      exact (mul_eq_zero.1 hxδ).resolve_left (ne_of_gt hm)
    have heu : ω e u = 0 := by
      rw [hmu, map_zsmul, smul_eq_mul] at heδ
      exact (mul_eq_zero.1 heδ).resolve_left (ne_of_gt hm)
    suffices ∃ k, ω x k = 0 ∧ ω e k = 0 ∧ (ω c (c + k)).natAbs < (ω c c').natAbs ∧
        (ω (c + k) c').natAbs < (ω c c').natAbs by
      obtain ⟨k, hxk, hek, h₁, h₂⟩ := this
      exact (ih _ (hM ▸ h₁) hc (hc.add hxk hek) (by simp [hxk]) (by simp [hek]) rfl).trans
        (ih _ (hM ▸ h₂) (hc.add hxk hek) hc' (by simp [hxk, hx]) (by simp [hek, he]) rfl)
    have hc'eq : c' = c + m • u := by rw [← hmu]; abel
    have hprod : ω c c' = m * ω c u := by rw [← hMeq, hmu, map_zsmul, smul_eq_mul]
    by_cases hm1 : m = 1
    · subst hm1
      set k₀ := ω x e • w + ω e w • x - ω x w • e with hk₀
      have hxk : ω x k₀ = 0 := by simp [hk₀, h.alt]; ring
      have hek : ω e k₀ = 0 := by simp [hk₀, h.alt, h.swap x e]; ring
      have huk : ω u k₀ = ω x e := by
        simp [hk₀, h.swap x u, h.swap e u, hxu, heu, hw]
      obtain ⟨σ, hσ⟩ : ∃ σ : ℤ, (0 < ω c c' → σ * ω x e = (ω x e).natAbs) ∧
          (ω c c' ≤ 0 → σ * ω x e = -((ω x e).natAbs : ℤ)) := by
        by_cases hp : 0 < ω c c'
        · rcases Int.natAbs_eq (ω x e) with e' | e'
          · exact ⟨1, fun _ => by omega, by omega⟩
          · exact ⟨-1, fun _ => by omega, by omega⟩
        · rcases Int.natAbs_eq (ω x e) with e' | e'
          · exact ⟨-1, by omega, fun _ => by omega⟩
          · exact ⟨1, by omega, fun _ => by omega⟩
      obtain ⟨j, y, hy, hy'⟩ : ∃ j y : ℤ, y = σ * ω c k₀ + j * ω c c' ∧
          ((0 < ω c c' → 0 ≤ y ∧ y < ω c c') ∧ (ω c c' ≤ 0 → ω c c' < y ∧ y ≤ 0)) := by
        by_cases hp : 0 < ω c c'
        · refine ⟨-(σ * ω c k₀ / ω c c'), σ * ω c k₀ % ω c c', ?_, fun _ => ?_, by omega⟩
          · rw [Int.emod_def]; ring
          · exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hp⟩
        · refine ⟨-(-(σ * ω c k₀) / -ω c c'), -(-(σ * ω c k₀) % -ω c c'), ?_, by omega, fun _ => ?_⟩
          · rw [Int.emod_def]; ring
          · have h₁ := Int.emod_nonneg (-(σ * ω c k₀)) (b := -ω c c') (by omega)
            have h₂ := Int.emod_lt_of_pos (-(σ * ω c k₀)) (b := -ω c c') (by omega)
            omega
      have hxu' : ω x (c' - c) = 0 := hxδ
      refine ⟨σ • k₀ + j • (c' - c), by simp [hxk, hxu'], by simp [hek, heδ], ?_, ?_⟩
      · have : ω c (c + (σ • k₀ + j • (c' - c))) = y := by simp [hy, h.alt]
        rw [this]
        omega
      · have : ω (c + (σ • k₀ + j • (c' - c))) c' = ω c c' - y - σ * ω x e := by
          rw [← huk, hy, hc'eq, h.swap k₀ u]
          simp [h.alt, h.swap c u, h.swap c k₀]
          ring
        rw [this]
        omega
    · refine ⟨u, hxu, heu, ?_, ?_⟩
      · have : ω c (c + u) = ω c u := by simp [h.alt]
        rw [this, hprod, Int.natAbs_mul]
        have : 0 < (ω c u).natAbs := Int.natAbs_pos.2 fun h0 => by
          rw [h0, mul_zero] at hprod; omega
        exact lt_mul_of_one_lt_left this (by omega)
      · have : ω (c + u) c' = (m - 1) * ω c u := by
          rw [hc'eq]; simp [h.alt, h.swap c u]; ring
        rw [this, hprod, Int.natAbs_mul, Int.natAbs_mul]
        have : 0 < (ω c u).natAbs := Int.natAbs_pos.2 fun h0 => by
          rw [h0, mul_zero] at hprod; omega
        exact Nat.mul_lt_mul_of_pos_right (by omega) this

omit [Group G] hτ in
/-- A short step joins common neighbours with opposite products with `e`. -/
theorem exists_short_step (hn : 2 ≤ (ω x e).natAbs) (hc : IsCommon ω x e c)
    (hc' : IsCommon ω x e c') (hxc : ω x c = 1) (hxc' : ω x c' = 1) (he : ω e c' = -ω e c) :
    ∃ c₁ c₂, IsCommon ω x e c₁ ∧ IsCommon ω x e c₂ ∧ ω x c₁ = 1 ∧ ω x c₂ = 1 ∧
      ω e c₁ = ω e c ∧ ω e c₂ = ω e c' ∧ (ω c₁ c₂).natAbs < (ω x e).natAbs := by
  set α := ω e c with hα
  set γ := ω x e with hγ
  have hγ0 : γ ≠ 0 := by omega
  obtain ⟨c₁, d, u, u', hc₁, hxc₁, hec₁, hd, hfr⟩ : ∃ (c₁ : V) (d : ℤ) (u u' : V),
      IsCommon ω x e c₁ ∧ ω x c₁ = 1 ∧ ω e c₁ = α ∧ d.natAbs < γ.natAbs ∧
        e = α • x + γ • c₁ + d • u ∧ ω x u = 0 ∧ ω c₁ u = 0 ∧
          (d ≠ 0 → ω x u' = 0 ∧ ω c₁ u' = 0 ∧ ω u u' = 1) := by
    set r := e - α • x - γ • c with hr
    by_cases hr0 : r = 0
    · exact ⟨c, 0, 0, 0, hc, hxc, rfl, by omega, by rw [← sub_eq_zero, ← hr0, hr]; module,
        by simp, by simp, fun h0 => (h0 rfl).elim⟩
    obtain ⟨d, u, hd, hdu, w, hw⟩ := h.divides r hr0
    have hxr : ω x r = 0 := by simp [hr, h.alt, hxc, hγ]
    have hcr : ω c r = 0 := by simp [hr, h.alt, h.swap e c, hxc, hα, h.swap x c]
    rw [hdu, map_zsmul, smul_eq_mul] at hxr hcr
    have hxu := (mul_eq_zero.1 hxr).resolve_left (ne_of_gt hd)
    have hcu := (mul_eq_zero.1 hcr).resolve_left (ne_of_gt hd)
    have heu : ω e u = 0 := by
      have : e = α • x + γ • c + d • u := by rw [← hdu, hr]; abel
      rw [this]; simp [hxu, hcu, h.alt]
    refine ⟨c + (d / γ) • u, d % γ, u, w + (ω c w + d / γ) • x - ω x w • c, ?_, ?_, ?_, ?_, ?_,
      hxu, ?_, fun _ => ⟨?_, ?_, ?_⟩⟩
    · exact hc.add (by simp [hxu]) (by simp [heu])
    · simp [hxc, hxu]
    · simp [heu, hα]
    · have h₁ := Int.emod_nonneg d hγ0
      have h₂ := Int.emod_lt_abs d hγ0
      rw [Int.abs_eq_natAbs] at h₂
      omega
    · have : e = α • x + γ • c + d • u := by rw [← hdu, hr]; abel
      rw [Int.emod_def]
      conv_lhs => rw [this]
      module
    · simp [hcu, h.alt]
    · simp [h.alt, hxc]
    · simp [h.alt, hxc, hxu, hcu, hw, h.swap x c, h.swap x u, h.swap c u]
    · simp [hw, hxu, hcu, h.swap x u, h.swap c u]
  obtain ⟨hfr, hxu, hcu, hu'⟩ := hfr
  set k := ω c₁ c' with hk
  by_cases hd0 : d = 0
  · refine ⟨c₁, c', hc₁, hc', hxc₁, hxc', hec₁, rfl, ?_⟩
    have h2 : γ * k = -2 * α := by
      have : ω e c' = α + γ * k := by rw [hfr, hd0]; simp [hxc', hk]
      linear_combination he - this
    have h3 := congrArg Int.natAbs h2
    rw [Int.natAbs_mul] at h3
    rw [← hk]
    rcases hc.2 with e' | e' <;> rw [hα, e'] at h3 <;> norm_num at h3 <;> nlinarith
  · obtain ⟨hxu', hcu', huu'⟩ := hu' hd0
    set v := d • x + γ • u' with hv
    have hxv : ω x v = 0 := by simp [hv, h.alt, hxu']
    have hev : ω e v = 0 := by
      rw [hfr]; simp [hv, h.alt, hxu', hcu', huu', h.swap x c₁, hxc₁, h.swap x u, hxu]; ring
    refine ⟨c₁, c' + (k / d) • v, hc₁, hc'.add (by simp [hxv]) (by simp [hev]), hxc₁,
      by simp [hxc', hxv], hec₁, by simp [hev], ?_⟩
    have : ω c₁ (c' + (k / d) • v) = k % d := by
      simp [hv, hcu', h.swap x c₁, hxc₁, ← hk, Int.emod_def]
      ring
    rw [this]
    have h₁ := Int.emod_nonneg k hd0
    have h₂ := Int.emod_lt_abs k hd0
    rw [Int.abs_eq_natAbs] at h₂
    omega

/-- Any two common neighbours of two vectors agree. -/
theorem agree (hc : IsCommon ω x e c) (hc' : IsCommon ω x e c') : Agree τ x e c c' := by
  induction hn : (ω x e).natAbs using Nat.strong_induction_on generalizing x e c c' with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with hn2 | hn2
    · rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
      · exact hτ.agree_of_orthogonal h (Int.natAbs_eq_zero.1 hn) hc hc'
      · have hxe : Adj ω x e := adj_iff_natAbs.2 hn
        rw [Agree, hτ.triangle h hc.1 (h.adj_symm hc.2) hxe,
          hτ.triangle h hc'.1 (h.adj_symm hc'.2) hxe]
    have small : ∀ c c', IsCommon ω x e c → IsCommon ω x e c' →
        (ω c c').natAbs < (ω x e).natAbs → Agree τ x e c c' := fun c c' hc hc' hlt =>
      hτ.agree_of_diagonal h hc hc' (ih _ (hn ▸ hlt) ⟨h.adj_symm hc.1, h.adj_symm hc'.1⟩
        ⟨h.adj_symm hc.2, h.adj_symm hc'.2⟩ rfl)
    have hne : ω x e ≠ 0 := by omega
    have positive : ∀ c, IsCommon ω x e c →
        ∃ c₀, IsCommon ω x e c₀ ∧ ω x c₀ = 1 ∧ Agree τ x e c c₀ := fun c hc => by
      rcases hc.1 with e' | e'
      · exact ⟨c, hc, e', rfl⟩
      · exact ⟨-c, hc.neg, by simp [e'], small c (-c) hc hc.neg (by simp [h.alt]; omega)⟩
    obtain ⟨c₀, hc₀, hx₀, hcc₀⟩ := positive c hc
    obtain ⟨c₀', hc₀', hx₀', hcc₀'⟩ := positive c' hc'
    refine hcc₀.trans (Eq.trans ?_ hcc₀'.symm)
    by_cases he : ω e c₀' = ω e c₀
    · exact agree_of_same_products h hne small hc₀ hc₀' (by rw [hx₀, hx₀']) he
    · have he' : ω e c₀' = -ω e c₀ := by
        rcases hc₀.2 with e' | e' <;> rcases hc₀'.2 with e'' | e'' <;> omega
      obtain ⟨c₁, c₂, hc₁, hc₂, hx₁, hx₂, he₁, he₂, hlt⟩ :=
        exists_short_step h (by omega) hc₀ hc₀' hx₀ hx₀' he'
      exact ((agree_of_same_products h hne small hc₀ hc₁ (by rw [hx₀, hx₁]) he₁).trans
        (small c₁ c₂ hc₁ hc₂ hlt)).trans
        (agree_of_same_products h hne small hc₂ hc₀' (by rw [hx₀', hx₂]) he₂.symm)

end IsTransport

end StableMappingClass.Unimodular
