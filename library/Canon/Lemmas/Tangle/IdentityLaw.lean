import Canon.Lemmas.Tangle.BraidRelation
import Canon.Lemmas.Tangle.CarrierReparam
import Canon.Lemmas.Tangle.ElementaryWords
import Canon.Lemmas.Tangle.Straighten

/-!
# The identity law for products of tangles

A tangle that runs vertically through a slab below a level `b` and through a slab above a
level `h + b`, and that is a tangle `T` of height `h`, moved up by `b`, in between, is isotopic
to `T`: the two collars are cut off at a moving level while the box is rescaled back.  In
particular every product of a tangle `T` with parallel vertical strands, on either side, is
isotopic to `T`: the strands represent identity morphisms.

## Main results

* `TangleB.exists_arcCut`: the times at which an arc passes the levels of a collar, as smooth
  functions of the level.
* `TangleB.IsCollarCut.exists_isotopic`: the tangle left when collars are cut off is isotopic to
  the given one.
* `TangleB.exists_isCollarCut`: a tangle with vertical collars has cut functions, and what is
  left of it when the collars are cut off is its part between the two levels.
* `TangleB.HasCollars`, `TangleB.HasCollars.isotopic`: a tangle with vertical collars below and
  above `T` is isotopic to `T`.
* `TangleB.IsProduct.isotopic_of_vertical_right`, `TangleB.IsProduct.isotopic_of_vertical_left`:
  a factor whose velocities are all vertical can be removed from a product.
* `TangleB.IsProduct.isotopic_of_strands_right`, `TangleB.IsProduct.isotopic_of_strands_left`:
  the identity law for `TangleB.strands`.
* `TangleB.exists_isProduct_crossing_strands`, `TangleB.exists_isProduct_strands_crossing`: a
  crossing has products with two strands on either side.
-/

open Set
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-! ### The height along an arc that leaves a collar -/

/-- A continuous function without zeros on an interval is positive on all of it or negative on
all of it. -/
theorem forall_pos_or_forall_neg_of_ne_zero {f : ℝ → ℝ} (hf : Continuous f) {p q : ℝ}
    (h : ∀ t ∈ Icc p q, f t ≠ 0) : (∀ t ∈ Icc p q, 0 < f t) ∨ ∀ t ∈ Icc p q, f t < 0 := by
  rcases lt_or_ge q p with hpq | hpq
  · exact Or.inl fun t ht => absurd (ht.1.trans ht.2) (not_le.2 hpq)
  have hm : ∀ t, |t - (p + q) / 2| ≤ (q - p) / 2 ↔ t ∈ Icc p q := fun t => by
    rw [abs_le, mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have key : ∀ t ∈ Icc p q, 0 < f ((p + q) / 2) * f t := fun t ht =>
    mul_pos_of_forall_ne_zero hf (fun u hu => h u ((hm u).1 hu)) ((hm t).2 ht)
  rcases lt_or_gt_of_ne (h ((p + q) / 2) ⟨by linarith, by linarith⟩) with h0 | h0
  · exact Or.inr fun t ht => (neg_iff_neg_of_mul_pos (key t ht)).1 h0
  · exact Or.inl fun t ht => (pos_iff_pos_of_mul_pos (key t ht)).1 h0

/-- A function that starts at `0`, whose derivative does not vanish while its values are at
most `c`, and that ends at `0` or above `c`, reaches the level `c` for a first time `α`, and
increases strictly up to that time. -/
theorem exists_collar_end {δ : ℝ → ℝ} (hδ : ContDiff ℝ ∞ δ) {c : ℝ} (hc : 0 < c) (h0 : δ 0 = 0)
    (h1 : δ 1 = 0 ∨ c < δ 1) (hd : ∀ t ∈ Icc (0 : ℝ) 1, δ t ≤ c → deriv δ t ≠ 0) :
    ∃ α ∈ Ioo (0 : ℝ) 1, δ α = c ∧ (∀ t ∈ Icc 0 α, 0 < deriv δ t) ∧ ∀ t ∈ Ico 0 α, δ t < c := by
  have hcont : Continuous δ := hδ.continuous
  have hdc : Continuous (deriv δ) := hδ.continuous_deriv (by simp)
  have hreach : ∃ t ∈ Icc (0 : ℝ) 1, c ≤ δ t := by
    by_contra hcon'
    have hcon : ∀ t ∈ Icc (0 : ℝ) 1, δ t < c := fun t ht => not_le.1 fun h => hcon' ⟨t, ht, h⟩
    have hne : ∀ t ∈ Icc (0 : ℝ) 1, deriv δ t ≠ 0 := fun t ht => hd t ht (hcon t ht).le
    have h10 : δ 1 = 0 := h1.resolve_right (not_lt.2 (hcon 1 ⟨zero_le_one, le_rfl⟩).le)
    rcases forall_pos_or_forall_neg_of_ne_zero hdc hne with hp | hn
    · have := strictMonoOn_of_deriv_pos (convex_Icc 0 1) hcont.continuousOn
        (fun x hx => hp x (interior_subset hx)) (left_mem_Icc.2 zero_le_one)
        (right_mem_Icc.2 zero_le_one) zero_lt_one
      linarith
    · have := strictAntiOn_of_deriv_neg (convex_Icc 0 1) hcont.continuousOn
        (fun x hx => hn x (interior_subset hx)) (left_mem_Icc.2 zero_le_one)
        (right_mem_Icc.2 zero_le_one) zero_lt_one
      linarith
  obtain ⟨t₁, ht₁, hct₁⟩ := hreach
  have hS : (Icc (0 : ℝ) 1 ∩ δ ⁻¹' {c}).Nonempty := by
    obtain ⟨t, ht, hte⟩ := intermediate_value_Icc ht₁.1 hcont.continuousOn
      (show c ∈ Icc (δ 0) (δ t₁) from ⟨by rw [h0]; exact hc.le, hct₁⟩)
    exact ⟨t, ⟨ht.1, ht.2.trans ht₁.2⟩, hte⟩
  have hcl : IsClosed (Icc (0 : ℝ) 1 ∩ δ ⁻¹' {c}) :=
    isClosed_Icc.inter (isClosed_singleton.preimage hcont)
  have hbdd : BddBelow (Icc (0 : ℝ) 1 ∩ δ ⁻¹' {c}) := ⟨0, fun t ht => ht.1.1⟩
  obtain ⟨α, hαdef⟩ : ∃ α, α = sInf (Icc (0 : ℝ) 1 ∩ δ ⁻¹' {c}) := ⟨_, rfl⟩
  have hα : α ∈ Icc (0 : ℝ) 1 ∩ δ ⁻¹' {c} := by
    rw [hαdef]
    exact hcl.csInf_mem hS hbdd
  have hαc : δ α = c := hα.2
  have hα0 : 0 < α := by
    rcases hα.1.1.eq_or_lt with h | h
    · rw [← h, h0] at hαc
      exact absurd hαc hc.ne
    · exact h
  have hα1 : α < 1 := by
    rcases hα.1.2.eq_or_lt with h | h
    · rw [h] at hαc
      rcases h1 with h1 | h1 <;> linarith
    · exact h
  have hlt : ∀ t ∈ Ico 0 α, δ t < c := by
    intro t ht
    by_contra hcon
    obtain ⟨u, hu, hue⟩ := intermediate_value_Icc ht.1 hcont.continuousOn
      (show c ∈ Icc (δ 0) (δ t) from ⟨by rw [h0]; exact hc.le, not_lt.1 hcon⟩)
    have h2 : α ≤ u := by
      rw [hαdef]
      exact csInf_le hbdd ⟨⟨hu.1, hu.2.trans (ht.2.le.trans hα.1.2)⟩, hue⟩
    linarith [hu.2, ht.2]
  have hle : ∀ t ∈ Icc 0 α, δ t ≤ c := fun t ht => by
    rcases ht.2.eq_or_lt with h | h
    · rw [h, hαc]
    · exact (hlt t ⟨ht.1, h⟩).le
  have hne : ∀ t ∈ Icc 0 α, deriv δ t ≠ 0 := fun t ht =>
    hd t ⟨ht.1, ht.2.trans hα.1.2⟩ (hle t ht)
  refine ⟨α, ⟨hα0, hα1⟩, hαc, ?_, hlt⟩
  rcases forall_pos_or_forall_neg_of_ne_zero hdc hne with hp | hn
  · exact hp
  · have := strictAntiOn_of_deriv_neg (convex_Icc 0 α) hcont.continuousOn
      (fun x hx => hn x (interior_subset hx)) (left_mem_Icc.2 hα0.le)
      (right_mem_Icc.2 hα0.le) hα0
    rw [h0, hαc] at this
    linarith

/-- Cutting a collar of thickness `c` at the start of an arc: for a height function `δ` that
starts at `0`, ends at `0` or above `c` and has non-vanishing derivative while it is at most
`c`, there are a time `α` and a smooth function `A` such that `δ` reaches the level `c` for the
first time at `α`, and `A l` is the time before `α` at which `δ` passes the level `l * c`. -/
theorem exists_collarStart {δ : ℝ → ℝ} (hδ : ContDiff ℝ ∞ δ) {c : ℝ} (hc : 0 ≤ c) (h0 : δ 0 = 0)
    (h1 : δ 1 = 0 ∨ c < δ 1) (hd : 0 < c → ∀ t ∈ Icc (0 : ℝ) 1, δ t ≤ c → deriv δ t ≠ 0) :
    ∃ (A : ℝ → ℝ) (α : ℝ), ContDiff ℝ ∞ A ∧ A 0 = 0 ∧ 0 ≤ α ∧ α < 1 ∧ δ α = c ∧
      (c = 0 → α = 0) ∧ (0 < c → 0 < deriv δ α) ∧ (∀ t ∈ Ico 0 α, δ t < c) ∧
      ∀ l ∈ Icc (0 : ℝ) 1, 0 ≤ A l ∧ A l ≤ α ∧ δ (A l) = l * c ∧
        ∀ t, A l < t → t ≤ α → l * c < δ t := by
  rcases hc.eq_or_lt with hc0 | hc0
  · subst hc0
    refine ⟨fun _ => 0, 0, contDiff_const, rfl, le_rfl, one_pos, h0, fun _ => rfl,
      fun h => absurd h (lt_irrefl _), fun t ht => absurd ht.2 (not_lt.2 ht.1), fun l _ => ?_⟩
    exact ⟨le_rfl, le_rfl, by rw [h0, mul_zero], fun t h2 h3 => absurd h3 (not_le.2 h2)⟩
  obtain ⟨α, hα, hαc, hpos, hlt⟩ := exists_collar_end hδ hc0 h0 h1 (hd hc0)
  obtain ⟨G, hG, hGe⟩ := IsIncrDiffeo.exists_extension hα.1.le isOpen_univ (subset_univ _)
    hδ.contDiffOn hpos
  have hG0 : G 0 = 0 := (hGe (left_mem_Icc.2 hα.1.le)).trans h0
  have hGα : G α = c := (hGe (right_mem_Icc.2 hα.1.le)).trans hαc
  refine ⟨fun l => Function.invFun G (l * c), α,
    hG.invFun.contDiff.comp (contDiff_id.mul contDiff_const), ?_, hα.1.le, hα.2, hαc,
    fun h => absurd h hc0.ne', fun _ => hpos α (right_mem_Icc.2 hα.1.le), hlt, fun l hl => ?_⟩
  · show Function.invFun G (0 * c) = 0
    have h := hG.invFun_apply 0
    rw [hG0] at h
    rw [zero_mul]
    exact h
  · have hval : G (Function.invFun G (l * c)) = l * c := hG.apply_invFun _
    have hm := hG.strictMono
    have k1 : 0 ≤ Function.invFun G (l * c) := by
      refine hm.le_iff_le.1 ?_
      rw [hval, hG0]
      exact mul_nonneg hl.1 hc
    have k2 : Function.invFun G (l * c) ≤ α := by
      refine hm.le_iff_le.1 ?_
      rw [hval, hGα]
      exact mul_le_of_le_one_left hc hl.2
    refine ⟨k1, k2, ?_, fun t h2 h3 => ?_⟩
    · rw [← hGe ⟨k1, k2⟩]
      exact hval
    · rw [← hGe ⟨k1.trans h2.le, h3⟩, ← hval]
      exact hm h2

/-- A continuous function that is at least `b` at both ends of an interval, and whose derivative
does not vanish where it is at most `b`, is greater than `b` inside the interval. -/
theorem lt_of_forall_deriv_ne_zero {ζ : ℝ → ℝ} (hζ : Continuous ζ) {b α β : ℝ} (hα : b ≤ ζ α)
    (hβ : b ≤ ζ β) (hd : ∀ t ∈ Ioo α β, ζ t ≤ b → deriv ζ t ≠ 0) {t : ℝ} (ht : t ∈ Ioo α β) :
    b < ζ t := by
  by_contra hcon
  have htb : ζ t ≤ b := not_lt.1 hcon
  have htm : t ∈ Icc α β := ⟨ht.1.le, ht.2.le⟩
  obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨t, htm⟩ hζ.continuousOn
  have hut : ζ u ≤ ζ t := isMinOn_iff.1 hmin t htm
  obtain ⟨v, hv, hvmin, hvb⟩ : ∃ v ∈ Ioo α β, IsMinOn ζ (Icc α β) v ∧ ζ v ≤ b := by
    by_cases hui : u ∈ Ioo α β
    · exact ⟨u, hui, hmin, hut.trans htb⟩
    · have hub : b ≤ ζ u := by
        rcases hu.1.eq_or_lt with h | h
        · rw [← h]
          exact hα
        · have h' : u = β := le_antisymm hu.2 (not_lt.1 fun h' => hui ⟨h, h'⟩)
          rw [h']
          exact hβ
      refine ⟨t, ht, isMinOn_iff.2 fun x hx => ?_, htb⟩
      exact (htb.trans hub).trans (isMinOn_iff.1 hmin x hx)
  exact hd v hv hvb (hvmin.isLocalMin (Icc_mem_nhds hv.1 hv.2)).deriv_eq_zero

/-- Cutting the collar at the start of an arc in a box of height `H` whose collars have the
thicknesses `b` at the bottom and `e` at the top: for the height `ζ` along the arc there are a
time `α`, at which the arc leaves the collar in which it starts, and a smooth function `A`
such that `A l` is the time at which the arc passes the level `l * b`, when it starts at the
bottom, or `H - l * e`, when it starts at the top. -/
theorem exists_startCut {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ) {H b e : ℝ} (hb : 0 ≤ b) (he : 0 ≤ e)
    (hH : b + e < H) (h0 : ζ 0 = 0 ∨ ζ 0 = H) (h1 : ζ 1 = 0 ∨ ζ 1 = H)
    (hdb : 0 < b → ∀ t ∈ Icc (0 : ℝ) 1, ζ t ≤ b → deriv ζ t ≠ 0)
    (hde : 0 < e → ∀ t ∈ Icc (0 : ℝ) 1, H - e ≤ ζ t → deriv ζ t ≠ 0) :
    ∃ (A : ℝ → ℝ) (α : ℝ), ContDiff ℝ ∞ A ∧ A 0 = 0 ∧ 0 ≤ α ∧ α < 1 ∧
      (∀ t ∈ Ico 0 α, ζ t < b ∨ H - e < ζ t) ∧
      (ζ α = b ∧ (b = 0 → α = 0) ∧ (0 < b → 0 < deriv ζ α) ∨
        ζ α = H - e ∧ (e = 0 → α = 0) ∧ (0 < e → deriv ζ α < 0)) ∧
      ∀ l ∈ Icc (0 : ℝ) 1, 0 ≤ A l ∧ A l ≤ α ∧
        (ζ 0 = 0 ∧ ζ (A l) = l * b ∨ ζ 0 = H ∧ ζ (A l) = H - l * e) ∧
        ∀ t, A l < t → t ≤ α → l * b < ζ t ∧ ζ t < H - l * e := by
  rcases h0 with h0 | h0
  · obtain ⟨A, α, hA, hA0, hα0, hα1, hαb, hz, hpos, hlt, hl⟩ := exists_collarStart hζ hb h0
      (h1.imp id fun h => by rw [h]; linarith) hdb
    refine ⟨A, α, hA, hA0, hα0, hα1, fun t ht => Or.inl (hlt t ht), Or.inl ⟨hαb, hz, hpos⟩,
      fun l hl' => ?_⟩
    obtain ⟨k1, k2, k3, k4⟩ := hl l hl'
    refine ⟨k1, k2, Or.inl ⟨h0, k3⟩, fun t h2 h3 => ⟨k4 t h2 h3, ?_⟩⟩
    have h4 : ζ t ≤ b := by
      rcases h3.eq_or_lt with h | h
      · rw [h, hαb]
      · exact (hlt t ⟨k1.trans h2.le, h⟩).le
    have h5 : l * e ≤ e := mul_le_of_le_one_left he hl'.2
    linarith
  · have hδ : ContDiff ℝ ∞ fun t => H - ζ t := contDiff_const.sub hζ
    have hδd : ∀ t, deriv (fun t => H - ζ t) t = -deriv ζ t := fun t => deriv_const_sub H
    obtain ⟨A, α, hA, hA0, hα0, hα1, hαe, hz, hpos, hlt, hl⟩ := exists_collarStart hδ he
      (show H - ζ 0 = 0 by rw [h0, sub_self])
      (show H - ζ 1 = 0 ∨ e < H - ζ 1 from h1.symm.imp (fun h => by rw [h, sub_self])
        fun h => by rw [h]; linarith)
      (fun he' t ht hte => by
        rw [hδd]
        exact neg_ne_zero.2 (hde he' t ht (by linarith)))
    refine ⟨A, α, hA, hA0, hα0, hα1, fun t ht => Or.inr (by linarith [hlt t ht]),
      Or.inr ⟨by linarith, hz, fun he' => ?_⟩, fun l hl' => ?_⟩
    · have h := hpos he'
      rw [hδd] at h
      linarith
    · obtain ⟨k1, k2, k3, k4⟩ := hl l hl'
      refine ⟨k1, k2, Or.inr ⟨h0, by linarith⟩, fun t h2 h3 => ⟨?_, by linarith [k4 t h2 h3]⟩⟩
      have h4 : H - ζ t ≤ e := by
        rcases h3.eq_or_lt with h | h
        · rw [h, hαe]
        · exact (hlt t ⟨k1.trans h2.le, h⟩).le
      have h5 : l * b ≤ b := mul_le_of_le_one_left hb hl'.2
      linarith

/-- Cutting the collars off an arc in a box of height `H` whose collars have the thicknesses
`b` at the bottom and `e` at the top.  Let `ζ` be the height along an arc that starts and ends
on the faces, stays strictly between them in between, and has non-vanishing derivative in the
two collars.  Then there are smooth functions `A` and `B` such that the times in `(A l, B l)`
are those at which the arc is strictly between the levels `l * b` and `H - l * e`; at the
times `A l` and `B l` it is on these levels, and before `A l` and after `B l` it is in a
collar. -/
theorem exists_arcCut {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ) {H b e : ℝ} (hb : 0 ≤ b) (he : 0 ≤ e)
    (hH : b + e < H) (hbox : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < ζ t ∧ ζ t < H)
    (h0 : ζ 0 = 0 ∨ ζ 0 = H) (h1 : ζ 1 = 0 ∨ ζ 1 = H)
    (hdb : 0 < b → ∀ t ∈ Icc (0 : ℝ) 1, ζ t ≤ b → deriv ζ t ≠ 0)
    (hde : 0 < e → ∀ t ∈ Icc (0 : ℝ) 1, H - e ≤ ζ t → deriv ζ t ≠ 0) :
    ∃ A B : ℝ → ℝ, ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ B ∧ A 0 = 0 ∧ B 0 = 1 ∧
      ∀ l ∈ Icc (0 : ℝ) 1, 0 ≤ A l ∧ A l < B l ∧ B l ≤ 1 ∧
        (ζ 0 = 0 ∧ ζ (A l) = l * b ∨ ζ 0 = H ∧ ζ (A l) = H - l * e) ∧
        (ζ 1 = 0 ∧ ζ (B l) = l * b ∨ ζ 1 = H ∧ ζ (B l) = H - l * e) ∧
        (∀ t ∈ Ioo (A l) (B l), l * b < ζ t ∧ ζ t < H - l * e) ∧
        (∀ t ∈ Ico 0 (A l), ζ t < b ∨ H - e < ζ t) ∧
        ∀ t ∈ Ioc (B l) 1, ζ t < b ∨ H - e < ζ t := by
  obtain ⟨A, α, hA, hA0, hα0, hα1, hAlt, hAtype, hAl⟩ :=
    exists_startCut hζ hb he hH h0 h1 hdb hde
  have hζ' : ContDiff ℝ ∞ fun t => ζ (1 - t) := hζ.comp (contDiff_const.sub contDiff_id)
  have hd' : ∀ t, deriv (fun t => ζ (1 - t)) t = -deriv ζ (1 - t) := fun t =>
    deriv_comp_const_sub ζ 1 t
  obtain ⟨A', α', hA', hA'0, hα'0, hα'1, hA'lt, hA'type, hA'l⟩ :=
    exists_startCut hζ' hb he hH (show ζ (1 - 0) = 0 ∨ ζ (1 - 0) = H by rwa [sub_zero])
      (show ζ (1 - 1) = 0 ∨ ζ (1 - 1) = H by rwa [sub_self])
      (fun hb' t ht htb => by
        rw [hd']
        exact neg_ne_zero.2 (hdb hb' (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ htb))
      (fun he' t ht hte => by
        rw [hd']
        exact neg_ne_zero.2 (hde he' (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ hte))
  have hBlt : ∀ t ∈ Ioc (1 - α') 1, ζ t < b ∨ H - e < ζ t := fun t ht => by
    have h := hA'lt (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rwa [sub_sub_cancel] at h
  have hαm : b ≤ ζ α ∧ ζ α ≤ H - e := by
    rcases hAtype with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> constructor <;> linarith
  have hβm : b ≤ ζ (1 - α') ∧ ζ (1 - α') ≤ H - e := by
    rcases hA'type with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> constructor <;> linarith
  have hαβ : α < 1 - α' := by
    by_contra hcon
    rcases (not_lt.1 hcon).eq_or_lt with heq | hlt'
    · rcases hAtype with ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩ <;>
        rcases hA'type with ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩
      · rcases hb.eq_or_lt with hb0 | hb0
        · linarith [p2 hb0.symm, q2 hb0.symm]
        · have d1 := p3 hb0
          have d2 := q3 hb0
          rw [hd', heq] at d2
          linarith
      · rw [heq] at q1
        linarith
      · rw [heq] at q1
        linarith
      · rcases he.eq_or_lt with he0 | he0
        · linarith [p2 he0.symm, q2 he0.symm]
        · have d1 := p3 he0
          have d2 := q3 he0
          rw [hd', heq] at d2
          linarith
    · rcases hAlt (1 - α') ⟨by linarith, hlt'⟩ with h | h <;> linarith [hβm.1, hβm.2]
  have hmid : ∀ t ∈ Ioo α (1 - α'), b < ζ t ∧ ζ t < H - e := by
    intro t ht
    have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    constructor
    · rcases hb.eq_or_lt with hb0 | hb0
      · rw [← hb0]
        exact (hbox t ht01).1
      · exact lt_of_forall_deriv_ne_zero hζ.continuous hαm.1 hβm.1
          (fun u hu hub => hdb hb0 u ⟨by linarith [hu.1], by linarith [hu.2]⟩ hub) ht
    · rcases he.eq_or_lt with he0 | he0
      · rw [← he0, sub_zero]
        exact (hbox t ht01).2
      · have h := lt_of_forall_deriv_ne_zero (ζ := fun t => -ζ t) hζ.continuous.neg
          (b := -(H - e)) (neg_le_neg hαm.2) (neg_le_neg hβm.2)
          (fun u hu hub => by
            rw [deriv.fun_neg]
            exact neg_ne_zero.2
              (hde he0 u ⟨by linarith [hu.1], by linarith [hu.2]⟩ (by linarith))) ht
        linarith
  refine ⟨A, fun l => 1 - A' l, hA, contDiff_const.sub hA', hA0,
    show 1 - A' 0 = 1 by rw [hA'0, sub_zero], fun l hl => ?_⟩
  obtain ⟨k1, k2, k3, k4⟩ := hAl l hl
  obtain ⟨m1, m2, m3, m4⟩ := hA'l l hl
  have hlb : l * b ≤ b := mul_le_of_le_one_left hb hl.2
  have hle : l * e ≤ e := mul_le_of_le_one_left he hl.2
  refine ⟨k1, by linarith, by linarith, k3, ?_, fun t ht => ?_,
    fun t ht => hAlt t ⟨ht.1, ht.2.trans_le k2⟩, fun t ht => hBlt t ⟨by linarith [ht.1], ht.2⟩⟩
  · rwa [sub_zero] at m3
  · rcases le_or_gt t α with h | h
    · exact k4 t ht.1 h
    · rcases lt_or_ge t (1 - α') with h' | h'
      · have h2 := hmid t ⟨h, h'⟩
        constructor <;> linarith
      · have h2 := m4 (1 - t) (by linarith [ht.2]) (by linarith)
        rwa [sub_sub_cancel] at h2

/-! ### Cutting collars off a tangle -/

/-- The map `z ↦ κ * (z - u)` with `0 < κ` is an increasing diffeomorphism of the line. -/
theorem isIncrDiffeo_mul_sub {κ : ℝ} (hκ : 0 < κ) (u : ℝ) :
    IsIncrDiffeo fun z : ℝ => κ * (z - u) := by
  refine ⟨by fun_prop, fun t => ?_, fun y => ⟨y / κ + u, by field_simp; ring⟩⟩
  have hd : HasDerivAt (fun z : ℝ => κ * (z - u)) κ t := by
    simpa using ((hasDerivAt_id t).sub_const u).const_mul κ
  rw [hd.deriv]
  exact hκ

/-- The factor by which the heights are stretched after the fraction `l` of a collar of
thickness `b` at the bottom and of a collar of thickness `e` at the top has been cut off a box
of height `H`, so that the remaining slab regains the height `H - b - e`. -/
noncomputable def cutSlope (H b e l : ℝ) : ℝ :=
  (H - b - e) / (H - l * (b + e))

/-- `IsCollarCut P b e A B`: the functions `A i` and `B i` cut the collars of thickness `b` at
the bottom and `e` at the top off the arcs of the tangle `P`.  For every `l` in `[0, 1]` the
part of the `i`-th arc at the times in `(A i l, B i l)` lies strictly between the levels
`l * b` and `P.height - l * e`, and at the times `A i l` and `B i l` the arc is on one of these
levels, vertically below or above its end point; for `l = 0` this is the whole arc.  The closed
curves of `P` do not meet the collars. -/
structure IsCollarCut (P : TangleB a c) (b e : ℝ) (A B : Fin a → ℝ → ℝ) : Prop where
  bot_nonneg : 0 ≤ b
  top_nonneg : 0 ≤ e
  lt_height : b + e < P.height
  left_contDiff : ∀ i, ContDiff ℝ ∞ (A i)
  right_contDiff : ∀ i, ContDiff ℝ ∞ (B i)
  left_zero : ∀ i, A i 0 = 0
  right_zero : ∀ i, B i 0 = 1
  left_nonneg : ∀ i, ∀ l ∈ Icc (0 : ℝ) 1, 0 ≤ A i l
  left_lt_right : ∀ i, ∀ l ∈ Icc (0 : ℝ) 1, A i l < B i l
  right_le_one : ∀ i, ∀ l ∈ Icc (0 : ℝ) 1, B i l ≤ 1
  arc_left : ∀ i, ∀ l ∈ Icc (0 : ℝ) 1,
    (P.arc i (A i l)).1 = (P.arc i 0).1 ∧ (P.arc i (A i l)).2.1 = 0 ∧
      ((P.arc i 0).2.2 = 0 ∧ (P.arc i (A i l)).2.2 = l * b ∨
        (P.arc i 0).2.2 = P.height ∧ (P.arc i (A i l)).2.2 = P.height - l * e)
  arc_right : ∀ i, ∀ l ∈ Icc (0 : ℝ) 1,
    (P.arc i (B i l)).1 = (P.arc i 1).1 ∧ (P.arc i (B i l)).2.1 = 0 ∧
      ((P.arc i 1).2.2 = 0 ∧ (P.arc i (B i l)).2.2 = l * b ∨
        (P.arc i 1).2.2 = P.height ∧ (P.arc i (B i l)).2.2 = P.height - l * e)
  arc_between : ∀ i, ∀ l ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (A i l) (B i l),
    l * b < (P.arc i t).2.2 ∧ (P.arc i t).2.2 < P.height - l * e
  circle_between : ∀ j t, b < (P.circle j t).2.2 ∧ (P.circle j t).2.2 < P.height - e

namespace IsCollarCut

variable {P : TangleB a c} {b e : ℝ} {A B : Fin a → ℝ → ℝ} {l : ℝ}

/-- What is left of the box after the cut has positive height. -/
theorem height_pos (h : IsCollarCut P b e A B) (hl : l ∈ Icc (0 : ℝ) 1) :
    0 < P.height - l * (b + e) := by
  have h1 : l * (b + e) ≤ b + e :=
    mul_le_of_le_one_left (add_nonneg h.bot_nonneg h.top_nonneg) hl.2
  linarith [h.lt_height]

/-- The heights are stretched by a positive factor. -/
theorem slope_pos (h : IsCollarCut P b e A B) (hl : l ∈ Icc (0 : ℝ) 1) :
    0 < cutSlope P.height b e l :=
  div_pos (by linarith [h.lt_height]) (h.height_pos hl)

/-- The stretched slab has the height `P.height - b - e`. -/
theorem slope_mul (h : IsCollarCut P b e A B) (hl : l ∈ Icc (0 : ℝ) 1) :
    cutSlope P.height b e l * (P.height - l * e - l * b) = P.height - b - e := by
  rw [cutSlope, show P.height - l * e - l * b = P.height - l * (b + e) by ring]
  exact div_mul_cancel₀ _ (h.height_pos hl).ne'

/-- The times of the part of an arc that is kept. -/
theorem time_mem_Icc (h : IsCollarCut P b e A B) (hl : l ∈ Icc (0 : ℝ) 1) (i : Fin a) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (B i l - A i l) * t + A i l ∈ Icc (0 : ℝ) 1 := by
  have h1 := h.left_lt_right i l hl
  have h2 := h.left_nonneg i l hl
  have h3 := h.right_le_one i l hl
  constructor <;> nlinarith [ht.1, ht.2]

/-- The times of the part of an arc that is kept, without the two ends. -/
theorem time_mem_Ioo (h : IsCollarCut P b e A B) (hl : l ∈ Icc (0 : ℝ) 1) (i : Fin a) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : (B i l - A i l) * t + A i l ∈ Ioo (A i l) (B i l) := by
  have h1 := h.left_lt_right i l hl
  constructor <;> nlinarith [ht.1, ht.2]

/-- The tangle that is left when the fraction `l` of the two collars is cut off `P` and the
heights are stretched back: each arc of `P` is run over the times between `A i l` and `B i l`
only. -/
noncomputable def tangle (h : IsCollarCut P b e A B) (l : ℝ) (hl : l ∈ Icc (0 : ℝ) 1) :
    TangleB a c where
  width := P.width
  height := P.height - b - e
  width_pos := P.width_pos
  height_pos := by linarith [h.lt_height]
  arc i t := ((P.arc i ((B i l - A i l) * t + A i l)).1,
    (P.arc i ((B i l - A i l) * t + A i l)).2.1,
    cutSlope P.height b e l * ((P.arc i ((B i l - A i l) * t + A i l)).2.2 - l * b))
  circle j t := ((P.circle j t).1, (P.circle j t).2.1,
    cutSlope P.height b e l * ((P.circle j t).2.2 - l * b))
  arc_contDiff i := contDiff_scale isIncrDiffeo_id (isIncrDiffeo_mul_sub (h.slope_pos hl) _)
    ((P.arc_contDiff i).comp ((contDiff_const.mul contDiff_id).add contDiff_const))
  circle_contDiff j := contDiff_scale isIncrDiffeo_id (isIncrDiffeo_mul_sub (h.slope_pos hl) _)
    (P.circle_contDiff j)
  circle_periodic j t := by
    show ((P.circle j (t + 1)).1, (P.circle j (t + 1)).2.1,
      cutSlope P.height b e l * ((P.circle j (t + 1)).2.2 - l * b)) = _
    rw [P.circle_periodic j t]
  arc_deriv_ne_zero i t ht := by
    refine deriv_scale_ne_zero (f := fun x => x)
      (g := fun z => cutSlope P.height b e l * (z - l * b)) isIncrDiffeo_id
      (isIncrDiffeo_mul_sub (h.slope_pos hl) _)
      (γ := fun t => P.arc i ((B i l - A i l) * t + A i l))
      ((P.arc_contDiff i).comp ((contDiff_const.mul contDiff_id).add contDiff_const)) ?_
    rw [deriv_comp_affine]
    exact smul_ne_zero (sub_pos.2 (h.left_lt_right i l hl)).ne'
      (P.arc_deriv_ne_zero i _ (h.time_mem_Icc hl i ht))
  circle_deriv_ne_zero j t := deriv_scale_ne_zero isIncrDiffeo_id
    (isIncrDiffeo_mul_sub (h.slope_pos hl) _) (P.circle_contDiff j) (P.circle_deriv_ne_zero j t)
  arc_injective i i' t ht t' ht' he := by
    have h1 := scale_injective (f := fun x => x)
      (g := fun z => cutSlope P.height b e l * (z - l * b)) isIncrDiffeo_id
      (isIncrDiffeo_mul_sub (h.slope_pos hl) _) he
    obtain ⟨rfl, h2⟩ := P.arc_injective i i' _ (h.time_mem_Icc hl i ht) _
      (h.time_mem_Icc hl i' ht') h1
    exact ⟨rfl, mul_left_cancel₀ (sub_pos.2 (h.left_lt_right i l hl)).ne' (add_right_cancel h2)⟩
  circle_injective j j' t ht t' ht' he := P.circle_injective j j' t ht t' ht'
    (scale_injective (f := fun x => x) (g := fun z => cutSlope P.height b e l * (z - l * b))
      isIncrDiffeo_id (isIncrDiffeo_mul_sub (h.slope_pos hl) _) he)
  arc_ne_circle i j t ht t' he := P.arc_ne_circle i j _ (h.time_mem_Icc hl i ht) t'
    (scale_injective (f := fun x => x) (g := fun z => cutSlope P.height b e l * (z - l * b))
      isIncrDiffeo_id (isIncrDiffeo_mul_sub (h.slope_pos hl) _) he)
  arc_mem_openBox i t ht := by
    have hτ := h.time_mem_Ioo hl i ht
    have hτ' : (B i l - A i l) * t + A i l ∈ Ioo (0 : ℝ) 1 :=
      ⟨(h.left_nonneg i l hl).trans_lt hτ.1, hτ.2.trans_le (h.right_le_one i l hl)⟩
    obtain ⟨p1, p2, p3, p4, -, -⟩ := P.arc_mem_openBox i _ hτ'
    obtain ⟨q1, q2⟩ := h.arc_between i l hl _ hτ
    refine ⟨p1, p2, p3, p4, mul_pos (h.slope_pos hl) (sub_pos.2 q1), ?_⟩
    show cutSlope P.height b e l * ((P.arc i ((B i l - A i l) * t + A i l)).2.2 - l * b) <
      P.height - b - e
    rw [← h.slope_mul hl]
    exact mul_lt_mul_of_pos_left (by linarith) (h.slope_pos hl)
  circle_mem_openBox j t := by
    obtain ⟨p1, p2, p3, p4, -, -⟩ := P.circle_mem_openBox j t
    obtain ⟨q1, q2⟩ := h.circle_between j t
    have hlb : l * b ≤ b := mul_le_of_le_one_left h.bot_nonneg hl.2
    have hle : l * e ≤ e := mul_le_of_le_one_left h.top_nonneg hl.2
    refine ⟨p1, p2, p3, p4, mul_pos (h.slope_pos hl) (by linarith), ?_⟩
    show cutSlope P.height b e l * ((P.circle j t).2.2 - l * b) < P.height - b - e
    rw [← h.slope_mul hl]
    exact mul_lt_mul_of_pos_left (by linarith) (h.slope_pos hl)
  arc_zero_mem i := by
    obtain ⟨p1, p2, -, -⟩ := P.arc_zero_mem i
    obtain ⟨q1, q2, q3⟩ := h.arc_left i l hl
    show ((P.arc i ((B i l - A i l) * 0 + A i l)).1, (P.arc i ((B i l - A i l) * 0 + A i l)).2.1,
      cutSlope P.height b e l * ((P.arc i ((B i l - A i l) * 0 + A i l)).2.2 - l * b)) ∈
        endLines P.width (P.height - b - e)
    rw [mul_zero, zero_add]
    refine ⟨by rw [q1]; exact p1, by rw [q1]; exact p2, q2, ?_⟩
    rcases q3 with ⟨-, q3⟩ | ⟨-, q3⟩
    · exact Or.inl (by rw [q3, sub_self, mul_zero])
    · exact Or.inr (by rw [q3, h.slope_mul hl])
  arc_one_mem i := by
    obtain ⟨p1, p2, -, -⟩ := P.arc_one_mem i
    obtain ⟨q1, q2, q3⟩ := h.arc_right i l hl
    show ((P.arc i ((B i l - A i l) * 1 + A i l)).1, (P.arc i ((B i l - A i l) * 1 + A i l)).2.1,
      cutSlope P.height b e l * ((P.arc i ((B i l - A i l) * 1 + A i l)).2.2 - l * b)) ∈
        endLines P.width (P.height - b - e)
    rw [mul_one, sub_add_cancel]
    refine ⟨by rw [q1]; exact p1, by rw [q1]; exact p2, q2, ?_⟩
    rcases q3 with ⟨-, q3⟩ | ⟨-, q3⟩
    · exact Or.inl (by rw [q3, sub_self, mul_zero])
    · exact Or.inr (by rw [q3, h.slope_mul hl])

/-- The tangle left after the cut depends on the fraction only. -/
theorem tangle_congr (h : IsCollarCut P b e A B) {l l' : ℝ} (hl : l ∈ Icc (0 : ℝ) 1)
    (hl' : l' ∈ Icc (0 : ℝ) 1) (hll : l = l') : h.tangle l hl = h.tangle l' hl' := by
  subst hll
  rfl

/-- The initial points of the arcs do not depend on the fraction that is cut off. -/
theorem tangle_arc_zero (h : IsCollarCut P b e A B) (hl : l ∈ Icc (0 : ℝ) 1) (i : Fin a) :
    (h.tangle l hl).arc i 0 =
      ((P.arc i 0).1, 0, if (P.arc i 0).2.2 = 0 then 0 else P.height - b - e) := by
  show ((P.arc i ((B i l - A i l) * 0 + A i l)).1, (P.arc i ((B i l - A i l) * 0 + A i l)).2.1,
    cutSlope P.height b e l * ((P.arc i ((B i l - A i l) * 0 + A i l)).2.2 - l * b)) = _
  rw [mul_zero, zero_add]
  obtain ⟨q1, q2, q3⟩ := h.arc_left i l hl
  rw [q1, q2]
  rcases q3 with ⟨z0, q3⟩ | ⟨z0, q3⟩
  · rw [if_pos z0, q3, sub_self, mul_zero]
  · rw [if_neg (by rw [z0]; exact P.height_pos.ne'), q3, h.slope_mul hl]

/-- The final points of the arcs do not depend on the fraction that is cut off. -/
theorem tangle_arc_one (h : IsCollarCut P b e A B) (hl : l ∈ Icc (0 : ℝ) 1) (i : Fin a) :
    (h.tangle l hl).arc i 1 =
      ((P.arc i 1).1, 0, if (P.arc i 1).2.2 = 0 then 0 else P.height - b - e) := by
  show ((P.arc i ((B i l - A i l) * 1 + A i l)).1, (P.arc i ((B i l - A i l) * 1 + A i l)).2.1,
    cutSlope P.height b e l * ((P.arc i ((B i l - A i l) * 1 + A i l)).2.2 - l * b)) = _
  rw [mul_one, sub_add_cancel]
  obtain ⟨q1, q2, q3⟩ := h.arc_right i l hl
  rw [q1, q2]
  rcases q3 with ⟨z0, q3⟩ | ⟨z0, q3⟩
  · rw [if_pos z0, q3, sub_self, mul_zero]
  · rw [if_neg (by rw [z0]; exact P.height_pos.ne'), q3, h.slope_mul hl]

/-- Before anything is cut off, the tangle is `P` rescaled to the height it has at the end. -/
theorem isRescalingVia_tangle_zero (h : IsCollarCut P b e A B) :
    P.IsRescalingVia (h.tangle 0 ⟨le_rfl, zero_le_one⟩) (fun x => x)
      fun z => cutSlope P.height b e 0 * (z - 0 * b) := by
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine IsRescalingVia.of_forall isIncrDiffeo_id (isIncrDiffeo_mul_sub (h.slope_pos m0) _)
    rfl rfl ?_ ?_ (fun i t => ?_) (fun j t => rfl)
  · show cutSlope P.height b e 0 * (0 - 0 * b) = 0
    rw [zero_mul, sub_self, mul_zero]
  · show cutSlope P.height b e 0 * (P.height - 0 * b) = P.height - b - e
    have h2 := h.slope_mul m0
    rw [zero_mul, zero_mul, sub_zero] at h2
    rw [zero_mul]
    exact h2
  · show ((P.arc i ((B i 0 - A i 0) * t + A i 0)).1, (P.arc i ((B i 0 - A i 0) * t + A i 0)).2.1,
      cutSlope P.height b e 0 * ((P.arc i ((B i 0 - A i 0) * t + A i 0)).2.2 - 0 * b)) = _
    rw [h.left_zero, h.right_zero, sub_zero, one_mul, add_zero]

/-- The smooth transition function takes its values in the unit interval. -/
theorem smoothTransition_mem_Icc (s : ℝ) : Real.smoothTransition s ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩

/-- The factor by which the heights are stretched depends smoothly on the stage. -/
theorem contDiff_cutSlope (h : IsCollarCut P b e A B) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => cutSlope P.height b e (Real.smoothTransition p.1) :=
  contDiff_const.div (contDiff_const.sub
    (((Real.smoothTransition.contDiff (n := ⊤)).comp contDiff_fst).mul contDiff_const))
    fun p => (h.height_pos (smoothTransition_mem_Icc p.1)).ne'

/-- The time of an arc of `P` that is run at the time `t` of the stage `s` depends smoothly on
the two. -/
theorem contDiff_time (h : IsCollarCut P b e A B) (i : Fin a) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      (B i (Real.smoothTransition p.1) - A i (Real.smoothTransition p.1)) * p.2 +
        A i (Real.smoothTransition p.1) :=
  have hσ : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    (Real.smoothTransition.contDiff (n := ⊤)).comp contDiff_fst
  ((((h.right_contDiff i).comp hσ).sub ((h.left_contDiff i).comp hσ)).mul contDiff_snd).add
    ((h.left_contDiff i).comp hσ)

/-- The tangles left when a growing fraction of the collars is cut off form a smooth family. -/
theorem isSmoothFamily_tangle (h : IsCollarCut P b e A B) :
    IsSmoothFamily fun s => h.tangle (Real.smoothTransition s) (smoothTransition_mem_Icc s) := by
  have hσ : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    (Real.smoothTransition.contDiff (n := ⊤)).comp contDiff_fst
  have hκ := h.contDiff_cutSlope
  refine IsSmoothFamily.of_forall (fun _ => rfl) (fun _ => rfl) (fun i => ?_) (fun j => ?_)
  · have hγ := (P.arc_contDiff i).comp (h.contDiff_time i)
    exact hγ.fst.prodMk (hγ.snd.fst.prodMk (hκ.mul (hγ.snd.snd.sub (hσ.mul contDiff_const))))
  · have hγ : ContDiff ℝ ∞ fun p : ℝ × ℝ => P.circle j p.2 :=
      (P.circle_contDiff j).comp contDiff_snd
    exact hγ.fst.prodMk (hγ.snd.fst.prodMk (hκ.mul (hγ.snd.snd.sub (hσ.mul contDiff_const))))

/-- The end points stay fixed while the collars are cut off. -/
theorem hasFixedEnds_tangle (h : IsCollarCut P b e A B) :
    HasFixedEnds fun s => h.tangle (Real.smoothTransition s) (smoothTransition_mem_Icc s) :=
  HasFixedEnds.of_forall
    (fun s i => by
      rw [h.tangle_arc_zero (smoothTransition_mem_Icc s) i,
        h.tangle_arc_zero (smoothTransition_mem_Icc 0) i])
    (fun s i => by
      rw [h.tangle_arc_one (smoothTransition_mem_Icc s) i,
        h.tangle_arc_one (smoothTransition_mem_Icc 0) i])

/-- When the collars are cut off completely the heights are not stretched any more. -/
theorem cutSlope_one (h : IsCollarCut P b e A B) : cutSlope P.height b e 1 = 1 := by
  rw [cutSlope, one_mul, ← sub_sub]
  exact div_self (by linarith [h.lt_height] : P.height - b - e ≠ 0)

/-- **Cutting collars off a tangle.**  The tangle that is left when the two collars are cut
off `P`, each arc being run between the times `A i 1` and `B i 1` only, moved down by the
thickness of the lower collar, is isotopic to `P`: the collars are cut off at a moving level
while the box is rescaled back. -/
theorem exists_isotopic (h : IsCollarCut P b e A B) :
    ∃ T' : TangleB a c, T'.width = P.width ∧ T'.height = P.height - b - e ∧
      (∀ i t, T'.arc i t = P.arc i ((B i 1 - A i 1) * t + A i 1) + (0, 0, -b)) ∧
      (∀ j t, T'.circle j t = P.circle j t + (0, 0, -b)) ∧ P.IsotopicB T' := by
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hone := h.cutSlope_one
  refine ⟨h.tangle 1 m1, rfl, rfl, fun i t => ?_, fun j t => ?_,
    IsotopicB.of_rescaling (T₁ := h.tangle 0 m0)
      ⟨fun x => x, fun z => cutSlope P.height b e 0 * (z - 0 * b), h.isRescalingVia_tangle_zero⟩
      ⟨fun s => h.tangle (Real.smoothTransition s) (smoothTransition_mem_Icc s),
        h.isSmoothFamily_tangle, h.hasFixedEnds_tangle, ?_, ?_⟩⟩
  · show ((P.arc i ((B i 1 - A i 1) * t + A i 1)).1, (P.arc i ((B i 1 - A i 1) * t + A i 1)).2.1,
      cutSlope P.height b e 1 * ((P.arc i ((B i 1 - A i 1) * t + A i 1)).2.2 - 1 * b)) = _
    rw [hone, one_mul, one_mul]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [sub_eq_add_neg]
  · show ((P.circle j t).1, (P.circle j t).2.1,
      cutSlope P.height b e 1 * ((P.circle j t).2.2 - 1 * b)) = _
    rw [hone, one_mul, one_mul]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [sub_eq_add_neg]
  · show (h.tangle 0 m0).IsReparam
      (h.tangle (Real.smoothTransition 0) (smoothTransition_mem_Icc 0))
    rw [h.tangle_congr (smoothTransition_mem_Icc 0) m0 Real.smoothTransition.zero]
    exact IsReparam.refl _
  · show (h.tangle (Real.smoothTransition 1) (smoothTransition_mem_Icc 1)).IsReparam
      (h.tangle 1 m1)
    rw [h.tangle_congr (smoothTransition_mem_Icc 1) m1 Real.smoothTransition.one]
    exact IsReparam.refl _

end IsCollarCut

/-! ### Tangles with vertical collars -/

/-- A differentiable function whose derivative vanishes between two times takes the same value
at both. -/
theorem eq_of_forall_deriv_eq_zero {f : ℝ → ℝ} (hf : Differentiable ℝ f) {p q : ℝ} (hpq : p ≤ q)
    (h : ∀ t ∈ Ioo p q, deriv f t = 0) : f q = f p := by
  rcases hpq.eq_or_lt with rfl | hlt
  · rfl
  obtain ⟨u, hu, hue⟩ := exists_deriv_eq_slope f hlt hf.continuous.continuousOn
    hf.differentiableOn
  rw [h u hu] at hue
  have h2 := (div_eq_zero_iff.1 hue.symm).resolve_right (sub_pos.2 hlt).ne'
  linarith

/-- A continuous function of period one has a least value, attained at a time at which its
derivative vanishes. -/
theorem exists_forall_le_deriv_eq_zero {f : ℝ → ℝ} (hf : Continuous f)
    (hp : Function.Periodic f 1) : ∃ u, (∀ t, f u ≤ f t) ∧ deriv f u = 0 := by
  obtain ⟨u, -, hu⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (zero_le_one' ℝ))
    hf.continuousOn
  have hglob : ∀ t, f u ≤ f t := fun t => by
    obtain ⟨y, hy, hty⟩ := hp.exists_mem_Ico₀ one_pos t
    rw [hty]
    exact isMinOn_iff.1 hu y ⟨hy.1, hy.2.le⟩
  exact ⟨u, hglob, IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall hglob)⟩

/-- **Cut functions for vertical collars.**  Let the tangle `P` run vertically below the level
`b` and above the level `P.height - e`.  Then there are functions that cut these two collars
off the arcs of `P`, and the part of `P` that is left when the collars are cut off completely
is the part of `P` between the two levels. -/
theorem exists_isCollarCut {P : TangleB a c} {b e : ℝ} (hb : 0 ≤ b) (he : 0 ≤ e)
    (hH : b + e < P.height)
    (hbot : 0 < b → ∀ q ∈ P.orientedCarrier, q.1.2.2 ≤ b → q.2.1 = 0 ∧ q.2.2.1 = 0)
    (htop : 0 < e → ∀ q ∈ P.orientedCarrier, P.height - e ≤ q.1.2.2 →
      q.2.1 = 0 ∧ q.2.2.1 = 0) :
    ∃ A B : Fin a → ℝ → ℝ, IsCollarCut P b e A B ∧
      ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ),
        q ∈ (⋃ i, curveRays (P.arc i) (Icc (A i 1) (B i 1))) ∪
            ⋃ j, curveRays (P.circle j) univ ↔
          q ∈ P.orientedCarrier ∧ b ≤ q.1.2.2 ∧ q.1.2.2 ≤ P.height - e := by
  have hd : ∀ i t, DifferentiableAt ℝ (P.arc i) t := fun i t =>
    ((P.arc_contDiff i).differentiable (by simp)) t
  have hdc : ∀ j t, DifferentiableAt ℝ (P.circle j) t := fun j t =>
    ((P.circle_contDiff j).differentiable (by simp)) t
  -- in the collars the velocities are vertical
  have vert : ∀ {p v : ℝ × ℝ × ℝ}, (p, v) ∈ P.orientedCarrier →
      (p.2.2 ≤ b ∧ 0 < b ∨ P.height - e ≤ p.2.2 ∧ 0 < e) →
      v.1 = 0 ∧ v.2.1 = 0 ∧ v.2.2 ≠ 0 := by
    intro p v hq hcol
    have h12 : v.1 = 0 ∧ v.2.1 = 0 := by
      rcases hcol with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hbot h2 _ hq h1
      · exact htop h2 _ hq h1
    exact ⟨h12.1, h12.2, fun h3 =>
      P.snd_ne_zero_of_mem_orientedCarrier hq (Prod.ext h12.1 (Prod.ext h12.2 h3))⟩
  have varc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      ((P.arc i t).2.2 ≤ b ∧ 0 < b ∨ P.height - e ≤ (P.arc i t).2.2 ∧ 0 < e) →
      deriv (fun s => (P.arc i s).1) t = 0 ∧ deriv (fun s => (P.arc i s).2.1) t = 0 ∧
        deriv (fun s => (P.arc i s).2.2) t ≠ 0 := by
    intro i t ht hcol
    have h1 := vert (P.mem_orientedCarrier_arc i ht one_pos) hcol
    rw [one_smul] at h1
    rw [← Curve.deriv_fst (hd i t), ← Curve.deriv_snd_fst (hd i t),
      ← Curve.deriv_snd_snd (hd i t)]
    exact h1
  have col : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      ((P.arc i t).2.2 < b ∨ P.height - e < (P.arc i t).2.2) →
      ((P.arc i t).2.2 ≤ b ∧ 0 < b ∨ P.height - e ≤ (P.arc i t).2.2 ∧ 0 < e) := by
    intro i t ht h
    have hz := P.arc_snd_snd_mem_Icc i ht
    rcases h with h | h
    · exact Or.inl ⟨h.le, by linarith [hz.1]⟩
    · exact Or.inr ⟨by linarith, by linarith [hz.2]⟩
  -- the cut functions of the arcs
  have key := fun i => exists_arcCut (ζ := fun t => (P.arc i t).2.2) (P.arc_contDiff i).snd.snd
    hb he hH
    (fun t ht => ⟨(P.arc_mem_openBox i t ht).2.2.2.2.1, (P.arc_mem_openBox i t ht).2.2.2.2.2⟩)
    (P.arc_zero_mem i).2.2.2 (P.arc_one_mem i).2.2.2
    (fun hb' t ht htb => (varc i t ht (Or.inl ⟨htb, hb'⟩)).2.2)
    (fun he' t ht hte => (varc i t ht (Or.inr ⟨by linarith, he'⟩)).2.2)
  choose A B hA hB hA0 hB0 hAB using key
  -- the closed curves do not meet the collars
  have hcirc : ∀ j t, b < (P.circle j t).2.2 ∧ (P.circle j t).2.2 < P.height - e := by
    intro j t
    have hper : Function.Periodic (fun s => (P.circle j s).2.2) 1 := fun s => by
      show (P.circle j (s + 1)).2.2 = (P.circle j s).2.2
      rw [P.circle_periodic j s]
    have hcont : Continuous fun s => (P.circle j s).2.2 :=
      (P.circle_contDiff j).snd.snd.continuous
    constructor
    · rcases hb.eq_or_lt with hb0 | hb0
      · rw [← hb0]
        exact (P.circle_snd_snd_mem_Ioo j t).1
      · by_contra hcon
        obtain ⟨u, hu, hu0⟩ := exists_forall_le_deriv_eq_zero hcont hper
        have h1 := vert (P.mem_orientedCarrier_circle j u one_pos)
          (Or.inl ⟨(hu t).trans (not_lt.1 hcon), hb0⟩)
        rw [one_smul, Curve.deriv_snd_snd (hdc j u)] at h1
        exact h1.2.2 hu0
    · rcases he.eq_or_lt with he0 | he0
      · rw [← he0, sub_zero]
        exact (P.circle_snd_snd_mem_Ioo j t).2
      · by_contra hcon
        obtain ⟨u, hu, hu0⟩ := exists_forall_le_deriv_eq_zero hcont.neg
          (f := fun s => -(P.circle j s).2.2) (fun s => by
            show -(P.circle j (s + 1)).2.2 = -(P.circle j s).2.2
            rw [P.circle_periodic j s])
        have h1 := vert (P.mem_orientedCarrier_circle j u one_pos)
          (Or.inr ⟨by linarith [hu t, not_lt.1 hcon], he0⟩)
        rw [one_smul, Curve.deriv_snd_snd (hdc j u)] at h1
        rw [deriv.fun_neg, neg_eq_zero] at hu0
        exact h1.2.2 hu0
  have hcut : IsCollarCut P b e A B :=
    { bot_nonneg := hb
      top_nonneg := he
      lt_height := hH
      left_contDiff := hA
      right_contDiff := hB
      left_zero := hA0
      right_zero := hB0
      left_nonneg := fun i l hl => (hAB i l hl).1
      left_lt_right := fun i l hl => (hAB i l hl).2.1
      right_le_one := fun i l hl => (hAB i l hl).2.2.1
      arc_left := fun i l hl => by
        obtain ⟨k1, k2, k3, k4, -, -, k7, -⟩ := hAB i l hl
        have hv : ∀ t ∈ Ioo 0 (A i l), deriv (fun s => (P.arc i s).1) t = 0 ∧
            deriv (fun s => (P.arc i s).2.1) t = 0 := fun t ht => by
          have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, by linarith [ht.2]⟩
          have h1 := varc i t ht' (col i t ht' (k7 t ⟨ht.1.le, ht.2⟩))
          exact ⟨h1.1, h1.2.1⟩
        refine ⟨eq_of_forall_deriv_eq_zero ((P.arc_contDiff i).fst.differentiable (by simp)) k1
          fun t ht => (hv t ht).1, ?_, k4⟩
        rw [eq_of_forall_deriv_eq_zero (f := fun s => (P.arc i s).2.1)
          ((P.arc_contDiff i).snd.fst.differentiable (by simp)) k1 fun t ht => (hv t ht).2]
        exact (P.arc_zero_mem i).2.2.1
      arc_right := fun i l hl => by
        obtain ⟨k1, k2, k3, -, k5, -, -, k8⟩ := hAB i l hl
        have hv : ∀ t ∈ Ioo (B i l) 1, deriv (fun s => (P.arc i s).1) t = 0 ∧
            deriv (fun s => (P.arc i s).2.1) t = 0 := fun t ht => by
          have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2.le⟩
          have h1 := varc i t ht' (col i t ht' (k8 t ⟨ht.1, ht.2.le⟩))
          exact ⟨h1.1, h1.2.1⟩
        refine ⟨(eq_of_forall_deriv_eq_zero ((P.arc_contDiff i).fst.differentiable (by simp)) k3
          fun t ht => (hv t ht).1).symm, ?_, k5⟩
        rw [← eq_of_forall_deriv_eq_zero (f := fun s => (P.arc i s).2.1)
          ((P.arc_contDiff i).snd.fst.differentiable (by simp)) k3 fun t ht => (hv t ht).2]
        exact (P.arc_one_mem i).2.2.1
      arc_between := fun i l hl => (hAB i l hl).2.2.2.2.2.1
      circle_between := hcirc }
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the part of `P` between the two levels
  have hS : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ),
      q ∈ (⋃ i, curveRays (P.arc i) (Icc (A i 1) (B i 1))) ∪ ⋃ j, curveRays (P.circle j) univ ↔
        q ∈ P.orientedCarrier ∧ b ≤ q.1.2.2 ∧ q.1.2.2 ≤ P.height - e := by
    intro q
    constructor
    · rintro (hq | hq)
      · obtain ⟨i, t, ht, k, hk, rfl⟩ := mem_iUnion.1 hq
        obtain ⟨k1, k2, k3, k4, k5, k6, -, -⟩ := hAB i 1 m1
        rw [one_mul, one_mul] at k4 k5 k6
        refine ⟨P.mem_orientedCarrier_arc i ⟨k1.trans ht.1, ht.2.trans k3⟩ hk, ?_⟩
        show b ≤ (P.arc i t).2.2 ∧ (P.arc i t).2.2 ≤ P.height - e
        rcases ht.1.eq_or_lt with h1 | h1
        · rw [← h1]
          rcases k4 with ⟨-, k4⟩ | ⟨-, k4⟩ <;> rw [k4] <;> constructor <;> linarith
        · rcases ht.2.eq_or_lt with h2 | h2
          · rw [h2]
            rcases k5 with ⟨-, k5⟩ | ⟨-, k5⟩ <;> rw [k5] <;> constructor <;> linarith
          · have h3 := k6 t ⟨h1, h2⟩
            constructor <;> linarith
      · obtain ⟨j, t, -, k, hk, rfl⟩ := mem_iUnion.1 hq
        have h3 := hcirc j t
        exact ⟨P.mem_orientedCarrier_circle j t hk, by
          show b ≤ (P.circle j t).2.2
          linarith, by
          show (P.circle j t).2.2 ≤ P.height - e
          linarith⟩
    · rintro ⟨hq, h1, h2⟩
      rcases hq with ⟨i, t, ht, k, hk, rfl⟩ | ⟨j, t, k, hk, rfl⟩
      · obtain ⟨k1, k2, k3, -, -, -, k7, k8⟩ := hAB i 1 m1
        refine Or.inl (mem_iUnion.2 ⟨i, t, ⟨?_, ?_⟩, k, hk, rfl⟩)
        · by_contra hcon
          rcases k7 t ⟨ht.1, not_le.1 hcon⟩ with h | h
          · exact absurd h (not_lt.2 h1)
          · exact absurd h (not_lt.2 (by linarith))
        · by_contra hcon
          rcases k8 t ⟨not_le.1 hcon, ht.2⟩ with h | h
          · exact absurd h (not_lt.2 h1)
          · exact absurd h (not_lt.2 (by linarith))
      · exact Or.inr (mem_iUnion.2 ⟨j, t, mem_univ t, k, hk, rfl⟩)
  exact ⟨A, B, hcut, hS⟩

/-- What is left of a tangle `P` with vertical collars about the tangle `T`, when the collars
are cut off and the rest is moved down, is `T` up to a change of parametrisation. -/
theorem isReparam_of_collarCut {P T T' : TangleB a c} {b e : ℝ} {A B : Fin a → ℝ → ℝ}
    (hAB : ∀ i, A i 1 < B i 1)
    (hS : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ),
      q ∈ (⋃ i, curveRays (P.arc i) (Icc (A i 1) (B i 1))) ∪
          ⋃ j, curveRays (P.circle j) univ ↔
        q ∈ P.orientedCarrier ∧ b ≤ q.1.2.2 ∧ q.1.2.2 ≤ P.height - e)
    (hw : P.width = T.width) (hh : P.height = T.height + b + e)
    (hsub : ∀ q ∈ T.orientedCarrier, (q.1 + (0, 0, b), q.2) ∈ P.orientedCarrier)
    (hmid : ∀ q ∈ P.orientedCarrier, b ≤ q.1.2.2 → q.1.2.2 ≤ T.height + b →
      (q.1 + (0, 0, -b), q.2) ∈ T.orientedCarrier)
    (hw' : T'.width = P.width) (hh' : T'.height = P.height - b - e)
    (harc : ∀ i t, T'.arc i t = P.arc i ((B i 1 - A i 1) * t + A i 1) + (0, 0, -b))
    (hcirc' : ∀ j t, T'.circle j t = P.circle j t + (0, 0, -b)) : T'.IsReparam T := by
  have hPe : P.height - e = T.height + b := by rw [hh]; ring
  rw [hPe] at hS
  have hT' : T'.orientedCarrier = (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (0, 0, -b), q.2)) ''
      ((⋃ i, curveRays (P.arc i) (Icc (A i 1) (B i 1))) ∪
        ⋃ j, curveRays (P.circle j) univ) := by
    have e1 : ∀ i, T'.arc i = fun t => (fun u => P.arc i ((B i 1 - A i 1) * u + A i 1)) t +
        (0, 0, -b) := fun i => funext (harc i)
    have e2 : ∀ j, T'.circle j = fun t => P.circle j t + (0, 0, -b) := fun j =>
      funext (hcirc' j)
    rw [orientedCarrier_eq_iUnion, image_union, image_iUnion, image_iUnion]
    congr 1
    · refine iUnion_congr fun i => ?_
      rw [e1 i, ← image_add_curveRays,
        curveRays_comp_affine _ (sub_pos.2 (hAB i)), image_affine_Icc'
          (sub_pos.2 (hAB i)), mul_zero, zero_add, mul_one, sub_add_cancel]
    · refine iUnion_congr fun j => ?_
      rw [e2 j, ← image_add_curveRays]
  refine isReparam_of_orientedCarrier_eq (hw'.trans hw) (by rw [hh', hh]; ring) ?_
  ext ⟨p, v⟩
  rw [hT', mem_image_add_iff, hS]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h4 := hmid _ h1 h2 h3
    have h5 : p - (0, 0, -b) + (0, 0, -b) = p := sub_add_cancel p _
    rwa [h5] at h4
  · intro hq
    have hz := T.snd_snd_mem_Icc_of_mem_orientedCarrier hq
    have h5 : p - (0, 0, -b) = p + (0, 0, b) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [sub_eq_add_neg]
    rw [h5]
    exact ⟨hsub _ hq, by
      show b ≤ p.2.2 + b
      linarith [hz.1], by
      show p.2.2 + b ≤ T.height + b
      linarith [hz.2]⟩

/-- `HasCollars P T b e`: the tangle `P` contains the tangle `T` moved up by `b`, consists of
nothing else between the levels `b` and `T.height + b`, and runs vertically below the level `b`
and above the level `T.height + b`, up to its height `T.height + b + e`. -/
structure HasCollars (P T : TangleB a c) (b e : ℝ) : Prop where
  bot_nonneg : 0 ≤ b
  top_nonneg : 0 ≤ e
  width_eq : P.width = T.width
  height_eq : P.height = T.height + b + e
  add_mem : ∀ q ∈ T.orientedCarrier, (q.1 + (0, 0, b), q.2) ∈ P.orientedCarrier
  mid_mem : ∀ q ∈ P.orientedCarrier, b ≤ q.1.2.2 → q.1.2.2 ≤ T.height + b →
    (q.1 + (0, 0, -b), q.2) ∈ T.orientedCarrier
  bot_vertical : 0 < b → ∀ q ∈ P.orientedCarrier, q.1.2.2 ≤ b → q.2.1 = 0 ∧ q.2.2.1 = 0
  top_vertical : 0 < e → ∀ q ∈ P.orientedCarrier, T.height + b ≤ q.1.2.2 →
    q.2.1 = 0 ∧ q.2.2.1 = 0

/-- A tangle with vertical collars about `T` has cut functions, and what is left of it when the
collars are cut off completely is its part between the two levels. -/
theorem HasCollars.exists_isCollarCut {P T : TangleB a c} {b e : ℝ} (h : HasCollars P T b e) :
    ∃ A B : Fin a → ℝ → ℝ, IsCollarCut P b e A B ∧
      ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ),
        q ∈ (⋃ i, curveRays (P.arc i) (Icc (A i 1) (B i 1))) ∪
            ⋃ j, curveRays (P.circle j) univ ↔
          q ∈ P.orientedCarrier ∧ b ≤ q.1.2.2 ∧ q.1.2.2 ≤ P.height - e := by
  have hPe : P.height - e = T.height + b := by rw [h.height_eq]; ring
  exact TangleB.exists_isCollarCut h.bot_nonneg h.top_nonneg
    (by linarith [T.height_pos, h.height_eq]) h.bot_vertical
    (fun h0 q hq hz => h.top_vertical h0 q hq (hPe ▸ hz))

/-- **Vertical collars can be cut off.**  A tangle `P` that contains the tangle `T` moved up,
consists of nothing else between the two levels and runs vertically below and above them is
isotopic to `T`. -/
theorem HasCollars.isotopic {P T : TangleB a c} {b e : ℝ} (h : HasCollars P T b e) :
    P.IsotopicB T := by
  obtain ⟨A, B, hcut, hS⟩ := h.exists_isCollarCut
  obtain ⟨T', hw', hh', harc, hcirc', hiso⟩ := hcut.exists_isotopic
  exact hiso.trans (isReparam_of_collarCut
    (fun i => hcut.left_lt_right i 1 ⟨zero_le_one, le_rfl⟩) hS h.width_eq h.height_eq h.add_mem
    h.mid_mem hw' hh' harc hcirc').fixedEndIsotopic.isotopic

/-! ### The identity law -/

/-- The points of the oriented image on the bottom or the top face of the box lie in the plane
`y = 0`. -/
theorem snd_fst_eq_zero_of_mem_orientedCarrier (T : TangleB a c) {p v : ℝ × ℝ × ℝ}
    (hq : (p, v) ∈ T.orientedCarrier) (hz : p.2.2 = 0 ∨ p.2.2 = T.height) : p.2.1 = 0 := by
  obtain ⟨i, t, rfl | rfl, rfl, -⟩ := (T.mem_orientedCarrier_face_iff hz).1 hq
  · exact (T.arc_zero_mem i).2.2.1
  · exact (T.arc_one_mem i).2.2.1

section Identity

variable {a₂ c₂ : ℕ} {T P : TangleB a c} {S : TangleB a₂ c₂}

/-- A product of a tangle `T` with a tangle `S` below it, all of whose velocities are vertical,
has a vertical collar of the height of `S` below `T`. -/
theorem IsProduct.hasCollars_right (h : T.IsProduct S P)
    (hS : ∀ q ∈ S.orientedCarrier, q.2.1 = 0 ∧ q.2.2.1 = 0) : HasCollars P T S.height 0 := by
  refine ⟨S.height_pos.le, le_rfl, h.width_left, by rw [h.height_eq, add_zero], fun q hq => ?_,
    ?_, fun _ => ?_, fun h0 => absurd h0 (lt_irrefl _)⟩
  · refine h.mem_orientedCarrier_iff.2 (Or.inr ?_)
    rwa [add_sub_cancel_right]
  · rintro ⟨p, v⟩ hq h1 h2
    have e : p + (0, 0, -S.height) = p - (0, 0, S.height) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [sub_eq_add_neg]
    show (p + (0, 0, -S.height), v) ∈ T.orientedCarrier
    rw [e]
    rcases h.mem_orientedCarrier_iff.1 hq with hq' | hq'
    · have h3 : p.2.2 = S.height :=
        le_antisymm (S.snd_snd_mem_Icc_of_mem_orientedCarrier hq').2 h1
      have h4 := S.snd_fst_eq_zero_of_mem_orientedCarrier hq' (Or.inr h3)
      have e1 : p = (p.1, 0, S.height) := Prod.ext rfl (Prod.ext h4 h3)
      have e2 : p - (0, 0, S.height) = (p.1, 0, 0) :=
        Prod.ext (by simp) (Prod.ext (by simpa using h4) (by simp [h3]))
      rw [e2]
      rw [e1] at hq'
      exact (h.ends_iff p.1 v).2 hq'
    · exact hq'
  · rintro ⟨p, v⟩ hq h1
    rcases h.mem_orientedCarrier_iff.1 hq with hq' | hq'
    · exact hS _ hq'
    · have h2 := (T.snd_snd_mem_Icc_of_mem_orientedCarrier hq').1
      have h3 : (p - (0, 0, S.height)).2.2 = 0 := by
        refine le_antisymm ?_ h2
        show p.2.2 - S.height ≤ 0
        linarith
      have h4 := T.snd_fst_eq_zero_of_mem_orientedCarrier hq' (Or.inl h3)
      have e1 : p - (0, 0, S.height) = ((p - (0, 0, S.height)).1, 0, 0) :=
        Prod.ext rfl (Prod.ext h4 h3)
      rw [e1] at hq'
      exact hS (((p - (0, 0, S.height)).1, 0, S.height), v) ((h.ends_iff _ v).1 hq')

/-- **The identity law on the right**, for a lower factor whose velocities are all vertical:
every product of a tangle `T` with such a tangle below it is isotopic to `T`. -/
theorem IsProduct.isotopic_of_vertical_right (h : T.IsProduct S P)
    (hS : ∀ q ∈ S.orientedCarrier, q.2.1 = 0 ∧ q.2.2.1 = 0) : P.IsotopicB T :=
  (h.hasCollars_right hS).isotopic

/-- A product of a tangle `S`, all of whose velocities are vertical, with a tangle `T` below it
has a vertical collar of the height of `S` above `T`. -/
theorem IsProduct.hasCollars_left (h : S.IsProduct T P)
    (hS : ∀ q ∈ S.orientedCarrier, q.2.1 = 0 ∧ q.2.2.1 = 0) : HasCollars P T 0 S.height := by
  have e0 : ∀ p : ℝ × ℝ × ℝ, p + (0, 0, 0) = p := fun p => add_zero p
  refine ⟨le_rfl, S.height_pos.le, h.width_right, by rw [h.height_eq]; ring, fun q hq => ?_, ?_,
    fun h0 => absurd h0 (lt_irrefl _), fun _ => ?_⟩
  · rw [e0]
    exact h.mem_orientedCarrier_iff.2 (Or.inl hq)
  · rintro ⟨p, v⟩ hq h1 h2
    show (p + (0, 0, -0), v) ∈ T.orientedCarrier
    rw [neg_zero, e0]
    rcases h.mem_orientedCarrier_iff.1 hq with hq' | hq'
    · exact hq'
    · have h3 := (S.snd_snd_mem_Icc_of_mem_orientedCarrier hq').1
      have h4 : (p - (0, 0, T.height)).2.2 = 0 := by
        refine le_antisymm ?_ h3
        show p.2.2 - T.height ≤ 0
        linarith
      have h5 := S.snd_fst_eq_zero_of_mem_orientedCarrier hq' (Or.inl h4)
      have e1 : p - (0, 0, T.height) = ((p - (0, 0, T.height)).1, 0, 0) :=
        Prod.ext rfl (Prod.ext h5 h4)
      rw [e1] at hq'
      have h6 := (h.ends_iff _ v).1 hq'
      have e2 : p = ((p - (0, 0, T.height)).1, 0, T.height) := by
        refine Prod.ext (by simp) (Prod.ext ?_ ?_)
        · simpa using h5
        · show p.2.2 = T.height
          have h7 : p.2.2 - T.height = 0 := h4
          linarith
      rw [e2]
      exact h6
  · rintro ⟨p, v⟩ hq h1
    rcases h.mem_orientedCarrier_iff.1 hq with hq' | hq'
    · have h2 : p.2.2 = T.height := by
        refine le_antisymm (T.snd_snd_mem_Icc_of_mem_orientedCarrier hq').2 ?_
        have h3 : T.height + 0 ≤ p.2.2 := h1
        linarith
      have h4 := T.snd_fst_eq_zero_of_mem_orientedCarrier hq' (Or.inr h2)
      have e1 : p = (p.1, 0, T.height) := Prod.ext rfl (Prod.ext h4 h2)
      rw [e1] at hq'
      exact hS ((p.1, 0, 0), v) ((h.ends_iff p.1 v).2 hq')
    · exact hS (p - (0, 0, T.height), v) hq'

/-- **The identity law on the left**, for an upper factor whose velocities are all vertical:
every product of such a tangle with a tangle `T` below it is isotopic to `T`. -/
theorem IsProduct.isotopic_of_vertical_left (h : S.IsProduct T P)
    (hS : ∀ q ∈ S.orientedCarrier, q.2.1 = 0 ∧ q.2.2.1 = 0) : P.IsotopicB T :=
  (h.hasCollars_left hS).isotopic

/-- The velocities of parallel vertical strands are vertical. -/
theorem strands_vertical (w : List Bool) :
    ∀ q ∈ (strands w).orientedCarrier, q.2.1 = 0 ∧ q.2.2.1 = 0 := fun q hq => by
  obtain ⟨n, hn, -, -, -, h4, h5, -⟩ := (mem_orientedCarrier_strands w q).1 hq
  exact ⟨h4, h5⟩

/-- **Parallel strands are a right identity**: every product of a tangle `T` with parallel
vertical strands below it is isotopic to `T`. -/
theorem IsProduct.isotopic_of_strands_right {w : List Bool} (h : T.IsProduct (strands w) P) :
    P.IsotopicB T :=
  h.isotopic_of_vertical_right (strands_vertical w)

/-- **Parallel strands are a left identity**: every product of parallel vertical strands with
a tangle `T` below them is isotopic to `T`. -/
theorem IsProduct.isotopic_of_strands_left {w : List Bool} (h : (strands w).IsProduct T P) :
    P.IsotopicB T :=
  h.isotopic_of_vertical_left (strands_vertical w)

end Identity

/-! ### A crossing on top of two strands, and two strands on top of a crossing -/

/-- The sideways moves of the two strands of a crossing: the first strand moves one place to
the right with the parameter `c`, the second one place to the left with the parameter `-c`. -/
def crossMoves (c : ℝ) (i : Fin 2) : ℝ × ℝ :=
  if i = 0 then (1, c) else (-1, -c)

/-- The oriented image of a tangle of two sideways strands. -/
theorem orientedCarrier_stairs_two {w : ℝ} {a : Fin 2 → ℝ} {m : Fin 2 → ℝ × ℝ}
    (h : IsStairs 1 w a fun i => [m i]) :
    (stairs h).orientedCarrier =
      curveRays (Curve.crossArc (a 0) (m 0).1 (m 0).2) (Icc 0 1) ∪
        curveRays (Curve.crossArc (a 1) (m 1).1 (m 1).2) (Icc 0 1) := by
  have e : ∀ i, curveRays (Curve.stairArc (a i) [m i]) (Icc 0 ((1 : ℕ) : ℝ)) =
      curveRays (Curve.crossArc (a i) (m i).1 (m i).2) (Icc 0 1) := fun i => by
    rw [Nat.cast_one, curveRays_stairArc_singleton]
  rw [orientedCarrier_stairs, iUnion_congr e]
  ext q
  simp only [mem_iUnion, mem_union, Fin.exists_fin_two]

/-- The oriented image of a crossing with both strands directed upwards. -/
theorem orientedCarrier_crossing_up (pos : Bool) :
    (crossing pos true true).orientedCarrier =
      curveRays (Curve.crossArc (1 / 2) 1 (crossSign pos)) (Icc 0 1) ∪
        curveRays (Curve.crossArc (3 / 2) (-1) (-crossSign pos)) (Icc 0 1) := by
  have e0 : (crossing pos true true).arc 0 = Curve.crossArc (1 / 2) 1 (crossSign pos) := rfl
  have e1 : (crossing pos true true).arc 1 = Curve.crossArc (3 / 2) (-1) (-crossSign pos) := rfl
  rw [orientedCarrier_of_two_arcs, e0, e1]

/-- The oriented image of two vertical strands directed upwards. -/
theorem orientedCarrier_strands_up_up :
    (strands [false, false]).orientedCarrier =
      curveRays (Curve.crossArc (1 / 2) 0 0) (Icc 0 1) ∪
        curveRays (Curve.crossArc (3 / 2) 0 0) (Icc 0 1) := by
  have e0 : (strands [false, false]).arc 0 = Curve.crossArc (1 / 2) 0 0 := by
    rw [← Curve.strand_eq_crossArc]
    funext t
    show Curve.strand (1 / 2 + ((0 : ℕ) : ℝ)) 1 false t = _
    simp
  have e1 : (strands [false, false]).arc 1 = Curve.crossArc (3 / 2) 0 0 := by
    rw [← Curve.strand_eq_crossArc]
    funext t
    show Curve.strand (1 / 2 + ((1 : ℕ) : ℝ)) 1 false t = _
    norm_num
  rw [orientedCarrier_of_two_arcs, e0, e1]

/-- Two strands that cross in the upper of two storeys are layered. -/
theorem stairLayered_crossing_strands (pos : Bool) (i j : Fin 2) (hij : i ≠ j) :
    Curve.StairLayered ((![crossSign pos, -crossSign pos] : Fin 2 → ℝ) i -
        (![crossSign pos, -crossSign pos] : Fin 2 → ℝ) j)
      ((![1 / 2, 3 / 2] : Fin 2 → ℝ) i) [(0, 0), crossMoves (crossSign pos) i]
      ((![1 / 2, 3 / 2] : Fin 2 → ℝ) j) [(0, 0), crossMoves (crossSign pos) j] := by
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | (cases pos <;> norm_num (config := { decide := true })
        [Curve.StairLayered, crossMoves, crossSign])

/-- Two strands that cross in the lower of two storeys are layered. -/
theorem stairLayered_strands_crossing (pos : Bool) (i j : Fin 2) (hij : i ≠ j) :
    Curve.StairLayered ((![crossSign pos, -crossSign pos] : Fin 2 → ℝ) i -
        (![crossSign pos, -crossSign pos] : Fin 2 → ℝ) j)
      ((![1 / 2, 3 / 2] : Fin 2 → ℝ) i) [crossMoves (crossSign pos) i, (0, 0)]
      ((![1 / 2, 3 / 2] : Fin 2 → ℝ) j) [crossMoves (crossSign pos) j, (0, 0)] := by
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | (cases pos <;> norm_num (config := { decide := true })
        [Curve.StairLayered, crossMoves, crossSign])

/-- Two strands that run straight through the lower storey and cross in the upper one form a
tangle. -/
theorem isStairs_crossing_strands (pos : Bool) :
    IsStairs 2 2 (![1 / 2, 3 / 2] : Fin 2 → ℝ) fun i =>
      ((0 : ℝ), (0 : ℝ)) :: (fun i => [crossMoves (crossSign pos) i]) i := by
  refine isStairs_of_layered (by norm_num) (by norm_num) (fun _ => rfl) (fun i => ?_)
    (fun i m hm => ?_) ![crossSign pos, -crossSign pos] (stairLayered_crossing_strands pos)
  · fin_cases i <;> norm_num (config := { decide := true }) [Curve.StairIn, crossMoves]
  · fin_cases i <;> cases pos <;>
      simp (config := { decide := true }) [crossMoves, crossSign] at hm <;>
      rcases hm with rfl | rfl <;> norm_num

/-- Two strands that cross in the lower storey and run straight through the upper one form a
tangle. -/
theorem isStairs_strands_crossing (pos : Bool) :
    IsStairs 2 2 (![1 / 2, 3 / 2] : Fin 2 → ℝ) fun i =>
      crossMoves (crossSign pos) i :: (fun _ => [((0 : ℝ), (0 : ℝ))]) i := by
  refine isStairs_of_layered (by norm_num) (by norm_num) (fun _ => rfl) (fun i => ?_)
    (fun i m hm => ?_) ![crossSign pos, -crossSign pos] (stairLayered_strands_crossing pos)
  · fin_cases i <;> norm_num (config := { decide := true }) [Curve.StairIn, crossMoves]
  · fin_cases i <;> cases pos <;>
      simp (config := { decide := true }) [crossMoves, crossSign] at hm <;>
      rcases hm with rfl | rfl <;> norm_num

/-- A crossing with both strands directed upwards can be put on top of two vertical strands
directed upwards. -/
theorem exists_isProduct_crossing_strands (pos : Bool) :
    ∃ P : TangleB 2 0, (crossing pos true true).IsProduct (strands [false, false]) P := by
  have h := isStairs_crossing_strands pos
  have hw₁ : (crossing pos true true).width = (stairs (h.tail one_pos)).width := rfl
  have hh₁ : (crossing pos true true).height = (stairs (h.tail one_pos)).height :=
    Nat.cast_one.symm
  have hw₂ : (strands [false, false]).width = (stairs h.head).width := by
    show max 1 ((2 : ℕ) : ℝ) = 2
    norm_num
  have hh₂ : (strands [false, false]).height = (stairs h.head).height := Nat.cast_one.symm
  refine ⟨stairs h, (isProduct_iff_of_eq hw₁ hh₁ ?_ hw₂ hh₂ ?_ rfl rfl rfl).2
    (isProduct_stairs h one_pos)⟩
  · rw [orientedCarrier_crossing_up, orientedCarrier_stairs_two]
    simp (config := { decide := true }) [crossMoves]
  · rw [orientedCarrier_strands_up_up, orientedCarrier_stairs_two]
    simp

/-- Two vertical strands directed upwards can be put on top of a crossing with both strands
directed upwards. -/
theorem exists_isProduct_strands_crossing (pos : Bool) :
    ∃ P : TangleB 2 0, (strands [false, false]).IsProduct (crossing pos true true) P := by
  have h := isStairs_strands_crossing pos
  have hw₁ : (strands [false, false]).width = (stairs (h.tail one_pos)).width := by
    show max 1 ((2 : ℕ) : ℝ) = 2
    norm_num
  have hh₁ : (strands [false, false]).height = (stairs (h.tail one_pos)).height :=
    Nat.cast_one.symm
  have hw₂ : (crossing pos true true).width = (stairs h.head).width := rfl
  have hh₂ : (crossing pos true true).height = (stairs h.head).height := Nat.cast_one.symm
  refine ⟨stairs h, (isProduct_iff_of_eq hw₁ hh₁ ?_ hw₂ hh₂ ?_ rfl rfl rfl).2
    (isProduct_stairs h one_pos)⟩
  · rw [orientedCarrier_strands_up_up, orientedCarrier_stairs_two]
    simp (config := { decide := true }) [crossMoves]
    norm_num
    exact union_comm _ _
  · rw [orientedCarrier_crossing_up, orientedCarrier_stairs_two]
    simp (config := { decide := true }) [crossMoves]

end TangleB
