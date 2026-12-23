/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Lead.HeightSwap
import Canon.Lemmas.Skein.EndGaugeBoundary

/-!
# The exchange of two consecutive ends in a swap chart

Let a family of vertical bands over pairwise disjoint regular arcs of an oriented surface be a
stated tangle, and let `a`, `b` be two of its ends, consecutive in height on their boundary
component, `a` below `b`.  If the two ends have a swap chart (`Skein.IsSwapChart`), with `a` at
the boundary point `(0, -1)` and `b` at `(0, 1)`, then the class of the stated tangle in the
stated skein module is a combination of the classes of the stated tangles over the same arcs
with any heights which order the ends as the given ones do after the exchange of `a` and `b`:
`r⁻²` times the class with the same states if `a` and `b` have the same state, and the two
other height exchange relations for different states.

The given heights are replaced by heights in normal form (`Skein.EndSwap.swapHeight`) with the
same orders of the ends: the values at the ends are changed by a piecewise affine increasing map
(`Skein.EndSwap.normHeight`) which puts `a` at `0`, `b` at `1` and the other ends of their
boundary component far from the box of the chart.  In the box the bands are then the two strands
in negative order, the height exchange replaces them by the two strands in positive order, and
the result is the normal form with the descent at `a`, whose ends are ordered as those of the
second stated tangle.

## Main statements

* `Skein.EndSwap.exists_normalHeights`: the values of heights in normal form.
* `Skein.StatedSkein.mk_verticalBand_heightExchange_of_isSwapChart`: the exchange, for all
  states of the two ends.
* `Skein.StatedSkein.mk_verticalBand_exchange_of_isSwapChart`: the exchange for equal states.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

open KRel (fromEnd)

namespace EndSwap

/-! ### Heights in normal form with the same orders -/

/-- The change of heights which puts the two consecutive heights `xa < xb` at `0` and `1` and
moves the heights below `xa` below `-4` and those above `xb` above `5`, with the slope `K`. -/
def normHeight (K xa xb x : ℝ) : ℝ :=
  if x < xa then K * (x - xa) - 4 else if x ≤ xb then (x - xa) / (xb - xa) else K * (x - xb) + 5

/-- The change of heights puts the lower of the two heights at `0`. -/
theorem normHeight_left (K : ℝ) {xa xb : ℝ} (h : xa < xb) : normHeight K xa xb xa = 0 := by
  rw [normHeight, if_neg (lt_irrefl _), if_pos h.le, sub_self, zero_div]

/-- The change of heights puts the higher of the two heights at `1`. -/
theorem normHeight_right (K : ℝ) {xa xb : ℝ} (h : xa < xb) : normHeight K xa xb xb = 1 := by
  rw [normHeight, if_neg (not_lt.2 h.le), if_pos le_rfl, div_self (sub_pos.2 h).ne']

/-- The change of heights moves the heights below the lower one below `-4`. -/
theorem normHeight_lt_of_lt {K xa xb x : ℝ} (hK : 0 < K) (hx : x < xa) :
    normHeight K xa xb x < -4 := by
  rw [normHeight, if_pos hx]
  nlinarith

/-- The change of heights moves the heights above the higher one above `5`. -/
theorem lt_normHeight_of_lt {K xa xb x : ℝ} (hK : 0 < K) (h : xa < xb) (hx : xb < x) :
    5 < normHeight K xa xb x := by
  rw [normHeight, if_neg (not_lt.2 (h.le.trans hx.le)), if_neg (not_le.2 hx)]
  nlinarith

/-- The change of heights increases the distance of two heights outside the interval
`(xa, xb)` at least by the factor `K`, up to the distance `1`. -/
theorem min_le_normHeight_sub {K xa xb x y : ℝ} (hK : 0 < K) (h : xa < xb) (hxy : x < y)
    (hx : x ≤ xa ∨ xb ≤ x) (hy : y ≤ xa ∨ xb ≤ y) :
    min (K * (y - x)) 1 ≤ normHeight K xa xb y - normHeight K xa xb x := by
  have hd : 0 < xb - xa := sub_pos.2 h
  rcases hx with hx | hx
  · rcases hx.lt_or_eq with hx' | rfl
    · -- `x < xa`
      have ex : normHeight K xa xb x = K * (x - xa) - 4 := by rw [normHeight, if_pos hx']
      rcases hy with hy | hy
      · rcases hy.lt_or_eq with hy' | rfl
        · have ey : normHeight K xa xb y = K * (y - xa) - 4 := by rw [normHeight, if_pos hy']
          rw [ex, ey]
          exact (min_le_left _ _).trans (by linarith)
        · rw [ex, normHeight_left K h]
          exact (min_le_right _ _).trans (by nlinarith)
      · rcases hy.lt_or_eq with hy' | rfl
        · have := lt_normHeight_of_lt hK h hy'
          rw [ex]
          exact (min_le_right _ _).trans (by nlinarith)
        · rw [ex, normHeight_right K h]
          exact (min_le_right _ _).trans (by nlinarith)
    · -- `x = xa`
      rw [normHeight_left K h]
      rcases hy with hy | hy
      · exact absurd hxy (not_lt.2 hy)
      · rcases hy.lt_or_eq with hy' | rfl
        · have := lt_normHeight_of_lt hK h hy'
          exact (min_le_right _ _).trans (by linarith)
        · rw [normHeight_right K h]
          exact (min_le_right _ _).trans (by linarith)
  · have hy' : xb < y := hx.trans_lt hxy
    have ey : normHeight K xa xb y = K * (y - xb) + 5 := by
      rw [normHeight, if_neg (not_lt.2 (h.le.trans hy'.le)), if_neg (not_le.2 hy')]
    rcases hx.lt_or_eq with hx' | rfl
    · have ex : normHeight K xa xb x = K * (x - xb) + 5 := by
        rw [normHeight, if_neg (not_lt.2 (h.le.trans hx'.le)), if_neg (not_le.2 hx')]
      rw [ex, ey]
      exact (min_le_left _ _).trans (by linarith)
    · rw [ey, normHeight_right K h]
      exact (min_le_right _ _).trans (by nlinarith)

/-- **Heights in normal form.**  Let the points `p` have heights `x p` and lie on components
`κ p`, two different points of one component having heights further apart than `2 ρ`, and let
`a`, `b` be two points of one component with `x a < x b` and no height of this component in
between.  Then there are heights `E` which order the points of every component as `x` does,
with `E a = 0`, `E b = 1`, the other points of the component of `a` at heights larger than
`13 / 4` in absolute value, and two different points of one component at heights further apart
than `1 / 2`. -/
theorem exists_normalHeights {P K : Type*} (κ : P → K) (x : P → ℝ) {a b : P} {ρ : ℝ}
    (hρ : 0 < ρ) (hlt : x a < x b) (hcomp : κ a = κ b)
    (hcons : ∀ c, κ c = κ a → ¬(x a < x c ∧ x c < x b))
    (hgap : ∀ p q, p ≠ q → κ p = κ q → 2 * ρ < |x p - x q|) :
    ∃ E : P → ℝ, E a = 0 ∧ E b = 1 ∧
      (∀ p, p ≠ a → p ≠ b → κ p = κ a → 13 / 4 < |E p|) ∧
      (∀ p q, κ p = κ q → (x p < x q ↔ E p < E q)) ∧
      ∀ p q, p ≠ q → κ p = κ q → 1 / 2 < |E p - E q| := by
  classical
  have hK : 0 < 1 / (4 * ρ) := by positivity
  have hK2 : 1 / (4 * ρ) * (2 * ρ) = 1 / 2 := by
    field_simp
    norm_num
  set E : P → ℝ := fun p =>
    if κ p = κ a then normHeight (1 / (4 * ρ)) (x a) (x b) (x p) else 1 / (4 * ρ) * x p with hE
  -- the points of the component of `a` lie outside the open interval
  have hout : ∀ p, κ p = κ a → x p ≤ x a ∨ x b ≤ x p := by
    intro p hp
    by_contra hcon
    rw [not_or, not_le, not_le] at hcon
    exact hcons p hp hcon
  -- the key: `E` increases with `x`, by more than `1 / 2`
  have key : ∀ p q, κ p = κ q → x p < x q → 1 / 2 < E q - E p := by
    intro p q hpq hlt'
    have hne : p ≠ q := fun e => by rw [e] at hlt'; exact lt_irrefl _ hlt'
    have hg := hgap p q hne hpq
    rw [abs_sub_comm, abs_of_pos (sub_pos.2 hlt')] at hg
    have hKg : 1 / 2 < 1 / (4 * ρ) * (x q - x p) := by
      rw [← hK2]
      exact mul_lt_mul_of_pos_left hg hK
    by_cases hp : κ p = κ a
    · have hq : κ q = κ a := hpq.symm.trans hp
      simp only [hE, if_pos hp, if_pos hq]
      refine lt_of_lt_of_le (lt_min hKg (by norm_num))
        (min_le_normHeight_sub hK hlt hlt' (hout p hp) (hout q hq))
    · have hq : κ q ≠ κ a := fun e => hp (hpq.trans e)
      simp only [hE, if_neg hp, if_neg hq]
      linarith
  have hinj : ∀ p q, κ p = κ q → x p = x q → p = q := by
    intro p q hpq hx
    by_contra hne
    have := hgap p q hne hpq
    rw [hx, sub_self, abs_zero] at this
    linarith
  refine ⟨E, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hE, if_pos rfl]
    exact normHeight_left _ hlt
  · simp only [hE, if_pos hcomp.symm]
    exact normHeight_right _ hlt
  · intro p hpa hpb hp
    simp only [hE, if_pos hp]
    rcases hout p hp with h1 | h1
    · have h2 : x p < x a := lt_of_le_of_ne h1 fun e => hpa (hinj p a hp e)
      have := normHeight_lt_of_lt (xb := x b) hK h2
      rw [lt_abs]
      right
      linarith
    · have h2 : x b < x p :=
        lt_of_le_of_ne h1 fun e => hpb (hinj p b (hp.trans hcomp) e.symm)
      have := lt_normHeight_of_lt hK hlt h2
      rw [lt_abs]
      left
      linarith
  · intro p q hpq
    constructor
    · intro h
      linarith [key p q hpq h]
    · intro h
      by_contra hcon
      rcases (not_lt.1 hcon).lt_or_eq with h1 | h1
      · linarith [key q p hpq.symm h1]
      · rw [hinj q p hpq.symm h1] at h
        exact lt_irrefl _ h
  · intro p q hne hpq
    rcases lt_trichotomy (x p) (x q) with h1 | h1 | h1
    · rw [abs_sub_comm]
      exact lt_of_lt_of_le (key p q hpq h1) (le_abs_self _)
    · exact absurd (hinj p q hpq h1) hne
    · exact lt_of_lt_of_le (key q p hpq.symm h1) (le_abs_self _)

/-! ### The swap chart -/

variable {m : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {γ : Fin m → ℝ → S} {ψ : EuclideanHalfSpace 2 → S}
  {u v : Fin m × Bool} {yu yv cu cv : ℝ} {g : Fin m × Bool → ℝ}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- No end of the bands in normal form outside the box of the chart lies, in height, between the
two ends in the box, if the values of `g` at the other ends of the boundary component are larger
than `13 / 4` in absolute value. -/
theorem IsSwapBox.noEndBetween (hB : IsSwapBox γ ψ u v yu yv cu cv g)
    (hbd : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, γ j t ∈ (𝓡∂ 2).boundary S → t = 0 ∨ t = 1) {x : S}
    (hg : ∀ p : Fin m × Bool, p ≠ u → p ≠ v →
      connectedComponentIn ((𝓡∂ 2).boundary S) (γ p.1 (endParam p.2)) =
        connectedComponentIn ((𝓡∂ 2).boundary S) x → 13 / 4 < |g p|) :
    NoEndBetween (𝓡∂ 2)
      (bandSystemSet (fun i : Fin 0 => i.elim0) (swapBands γ g u cu) \
        Prod.map ψ id '' standardHalfBall) x
      (Prod.map ψ id '' {p : EuclideanHalfSpace 2 × ℝ | p.1.1 0 = 0 ∧ p.1.1 1 = yv ∧ |p.2| ≤ 1 / 4})
      (Prod.map ψ id '' {p : EuclideanHalfSpace 2 × ℝ |
        p.1.1 0 = 0 ∧ p.1.1 1 = yu ∧ |p.2 - 1| ≤ 1 / 4}) := by
  rintro P ⟨hP, hPbox⟩ hPb hPc q hq q' hq'
  obtain ⟨j, t, ht, s, hs, rfl⟩ := mem_bandSystemSet_swapBands.1 hP
  obtain ⟨⟨y, h⟩, ⟨-, -, hh⟩, rfl⟩ := hq
  obtain ⟨⟨y', h'⟩, ⟨-, -, hh'⟩, rfl⟩ := hq'
  obtain ⟨e, rfl⟩ : ∃ e : Bool, t = endParam e := by
    rcases hbd j t ht hPb with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  have h0 : fromEnd e (endParam e) = 0 := by rw [← KRel.fromEnd_zero, KRel.fromEnd_fromEnd]
  by_cases heu : (j, e) = u
  · subst heu
    exact absurd (hB.mem_box_left ht (by rw [h0]; exact hB.pos_left) hs) hPbox
  by_cases hev : (j, e) = v
  · subst hev
    exact absurd (hB.mem_box_right ht (by rw [h0]; exact hB.pos_right) hs) hPbox
  have hflat : swapHeight g u cu j (endParam e) = g (j, e) :=
    swapHeight_of_abs_le g hB.pos_left hB.le_left (p := (j, e)) heu
      (by rw [sub_self, abs_zero]; norm_num)
  have hfar := hg (j, e) heu hev hPc
  rintro ⟨h1, h2⟩
  simp only [Prod.map_apply, id] at h1 h2
  rw [hflat] at h1 h2
  have hh1 := abs_le.1 hh
  have hh2 := abs_le.1 hh'
  rcases lt_abs.1 hfar with h3 | h3
  · linarith [hs.1]
  · linarith [hs.2]

/-- A swap chart of the ends `a` and `b` puts the bands in normal form with the descent at `b`
in standard position, if the values of `g` vanish at `a` and `b` and are larger than `13 / 4` in
absolute value at the other ends of the boundary component of `a`. -/
theorem isSwapBox_of_isSwapChart {o : Manifold.Orientation (𝓡∂ 2) S} {a b : Fin m × Bool}
    {ca cb : ℝ} (hψ : IsSwapChart o γ a b ψ ca cb) (hab : a ≠ b) (hga : g a = 0) (hgb : g b = 0)
    (hg : ∀ p : Fin m × Bool, p ≠ a → p ≠ b →
      connectedComponentIn ((𝓡∂ 2).boundary S) (γ p.1 (endParam p.2)) =
        connectedComponentIn ((𝓡∂ 2).boundary S) (γ a.1 (endParam a.2)) → 13 / 4 < |g p|) :
    IsSwapBox γ ψ b a 1 (-1) cb ca g where
  injOn := hψ.isOrientedHalfDisc.2.2.1
  ne := hab.symm
  abs_le_left := by norm_num
  abs_le_right := by norm_num
  pos_left := hψ.pos_right
  pos_right := hψ.pos_left
  le_left := hψ.le_right
  le_right := hψ.le_left
  left := hψ.right
  right := hψ.left
  mem_imp := fun j t ht hmem => by
    rcases hψ.mem_imp j t ht hmem with h | h | ⟨e, h1, h2, h3, h4⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨e, h2, h1, h3, hg (j, e) h1 h2 h4⟩)
  left_eq := hgb
  right_eq := hga

end EndSwap

open EndSwap

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- **The height exchange of two consecutive ends in a swap chart, for all states.**  Let the
vertical bands over the pairwise disjoint regular arcs `γ` with the heights `η` and the
half-width `ρ`, and with the heights `η'` and the half-width `ρ'`, be stated tangles, and let `ψ`
be a swap chart of two ends `a` (at the boundary point `(0, -1)`) and `b` (at `(0, 1)`), `a`
below `b` for `η` with no end of their boundary component between them: the two ends are in
negative order.  Let `η'` order the ends of every boundary component as `η` does after the
exchange of `a` and `b`.  Then, for `q = r²`, the class of the first stated tangle is

* `q⁻¹` times the class of the second, if `a` and `b` have the same state;
* `q` times the class of the second, if `a` has the state `+` and `b` the state `-`;
* `q⁻¹ - q³` times the class of the second with the states of `a` and `b` exchanged plus `q`
  times the class of the second, if `a` has the state `-` and `b` the state `+`. -/
theorem StatedSkein.mk_verticalBand_heightExchange_of_isSwapChart [T2Space S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (R : Type*) [CommRing R] (r : Rˣ) {m : ℕ}
    {γ : Fin m → ℝ → S} {η η' : Fin m → ℝ → ℝ} {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (hγ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ j) (Icc 0 1))
    (hγ' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ j) (Icc 0 1) t ≠ 0)
    (hη : ∀ j, ContDiffOn ℝ ∞ (η j) (Icc 0 1)) (hη' : ∀ j, ContDiffOn ℝ ∞ (η' j) (Icc 0 1))
    (hinj : ∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, γ j t = γ j' t' → j = j' ∧ t = t')
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      fun j => verticalBand (γ j) (η j) ρ)
    (h' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      fun j => verticalBand (γ j) (η' j) ρ')
    (σ : Fin m → Bool → ℤˣ) {a b : Fin m × Bool} (hab : a ≠ b)
    {ψ : EuclideanHalfSpace 2 → S} {ca cb : ℝ} (hψ : IsSwapChart o γ a b ψ ca cb)
    (hlt : η a.1 (endParam a.2) < η b.1 (endParam b.2))
    (hcons : ∀ c : Fin m × Bool,
      connectedComponentIn ((𝓡∂ 2).boundary S) (γ c.1 (endParam c.2)) =
        connectedComponentIn ((𝓡∂ 2).boundary S) (γ a.1 (endParam a.2)) →
      ¬(η a.1 (endParam a.2) < η c.1 (endParam c.2) ∧
        η c.1 (endParam c.2) < η b.1 (endParam b.2)))
    (hord : ∀ p q : Fin m × Bool,
      connectedComponentIn ((𝓡∂ 2).boundary S) (γ p.1 (endParam p.2)) =
        connectedComponentIn ((𝓡∂ 2).boundary S) (γ q.1 (endParam q.2)) →
      (η p.1 (endParam p.2) < η q.1 (endParam q.2) ↔
        η' (Equiv.swap a b p).1 (endParam (Equiv.swap a b p).2) <
          η' (Equiv.swap a b q).1 (endParam (Equiv.swap a b q).2))) :
    (σ a.1 a.2 = σ b.1 b.2 →
      StatedSkein.mk o R r (StatedTangle.ofParam h σ) =
        (((r ^ 2)⁻¹ : Rˣ) : R) • StatedSkein.mk o R r (StatedTangle.ofParam h' σ)) ∧
    (σ a.1 a.2 = 1 → σ b.1 b.2 = -1 →
      StatedSkein.mk o R r (StatedTangle.ofParam h σ) =
        ((r ^ 2 : Rˣ) : R) • StatedSkein.mk o R r (StatedTangle.ofParam h' σ)) ∧
    (σ a.1 a.2 = -1 → σ b.1 b.2 = 1 →
      StatedSkein.mk o R r (StatedTangle.ofParam h σ) =
        ((((r ^ 2)⁻¹ : Rˣ) : R) - ((r ^ 6 : Rˣ) : R)) •
            StatedSkein.mk o R r (StatedTangle.ofParam h' fun j e =>
              σ (Equiv.swap a b (j, e)).1 (Equiv.swap a b (j, e)).2) +
          ((r ^ 2 : Rˣ) : R) • StatedSkein.mk o R r (StatedTangle.ofParam h' σ)) := by
  classical
  have hbd : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (γ j t ∈ (𝓡∂ 2).boundary S ↔ t = 0 ∨ t = 1) :=
    fun j t ht => h.verticalBand_mem_boundary_iff j ht
  have hX : ∀ p : Fin m × Bool, γ p.1 (endParam p.2) ∈ (𝓡∂ 2).boundary S :=
    h.verticalBand_end_mem
  have h03 : (0 : ℝ) ∈ Icc (0 : ℝ) 3 := ⟨le_rfl, by norm_num⟩
  -- the two ends lie on the boundary component of the chart
  have hca : connectedComponentIn ((𝓡∂ 2).boundary S) (γ a.1 (endParam a.2)) =
      connectedComponentIn ((𝓡∂ 2).boundary S) (ψ 0) := by
    have := hψ.isOrientedHalfDisc.connectedComponentIn_eq (-1)
    rwa [hψ.left 0 h03, mul_zero, KRel.fromEnd_zero] at this
  have hcb : connectedComponentIn ((𝓡∂ 2).boundary S) (γ b.1 (endParam b.2)) =
      connectedComponentIn ((𝓡∂ 2).boundary S) (ψ 0) := by
    have := hψ.isOrientedHalfDisc.connectedComponentIn_eq 1
    rwa [hψ.right 0 h03, mul_zero, KRel.fromEnd_zero] at this
  have hcomp : connectedComponentIn ((𝓡∂ 2).boundary S) (γ a.1 (endParam a.2)) =
      connectedComponentIn ((𝓡∂ 2).boundary S) (γ b.1 (endParam b.2)) := hca.trans hcb.symm
  have hsw : ∀ p : Fin m × Bool,
      connectedComponentIn ((𝓡∂ 2).boundary S)
          (γ (Equiv.swap a b p).1 (endParam (Equiv.swap a b p).2)) =
        connectedComponentIn ((𝓡∂ 2).boundary S) (γ p.1 (endParam p.2)) := by
    intro p
    by_cases hpa : p = a
    · rw [hpa, Equiv.swap_apply_left, hcomp]
    · by_cases hpb : p = b
      · rw [hpb, Equiv.swap_apply_right, hcomp]
      · rw [Equiv.swap_apply_of_ne_of_ne hpa hpb]
  -- heights in normal form
  obtain ⟨E, hEa, hEb, hEfar, hEord, hEgap⟩ := exists_normalHeights
    (fun p : Fin m × Bool => connectedComponentIn ((𝓡∂ 2).boundary S) (γ p.1 (endParam p.2)))
    (fun p : Fin m × Bool => η p.1 (endParam p.2)) hρ hlt hcomp hcons
    (fun p q hpq hc => h.two_mul_lt_abs_sub_of_verticalBand hρ hpq hc)
  set g : Fin m × Bool → ℝ := fun p => if p = b then 0 else E p with hg
  have hga : g a = 0 := by simp only [hg, if_neg hab, hEa]
  have hgb : g b = 0 := by simp only [hg, if_pos rfl]
  have hB : IsSwapBox γ ψ b a 1 (-1) cb ca g :=
    isSwapBox_of_isSwapChart hψ hab hga hgb fun p hpa hpb hp => by
      simp only [hg, if_neg hpb]
      exact hEfar p hpa hpb hp
  -- the heights of the ends in the two normal forms
  have hH₁ : ∀ p : Fin m × Bool, swapHeight g b cb p.1 (endParam p.2) = E p := by
    intro p
    rw [swapHeight_endParam g hB.pos_left hB.le_left p]
    by_cases hp : p = b
    · rw [if_pos hp, hgb, zero_add, hp, hEb]
    · rw [if_neg hp]
      simp only [hg, if_neg hp]
  have hH₂ : ∀ p : Fin m × Bool,
      swapHeight g a ca p.1 (endParam p.2) = E (Equiv.swap a b p) := by
    intro p
    rw [swapHeight_endParam g hB.pos_right hB.le_right p]
    by_cases hp : p = a
    · rw [if_pos hp, hga, zero_add, hp, Equiv.swap_apply_left, hEb]
    · rw [if_neg hp]
      by_cases hp' : p = b
      · rw [hp', Equiv.swap_apply_right, hgb, hEa]
      · rw [Equiv.swap_apply_of_ne_of_ne hp hp']
        simp only [hg, if_neg hp']
  have hsmooth : ∀ (u : Fin m × Bool) (c : ℝ) (j : Fin m),
      ContDiffOn ℝ ∞ (swapHeight g u c j) (Icc 0 1) :=
    fun u c j => (contDiff_swapHeight g u c j).contDiffOn
  -- the two normal forms are stated tangles, isotopic to the given ones
  have h₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      (swapBands γ g b cb) :=
    isTangleParam_verticalBand_of_ends (by norm_num) hγ hγ' (hsmooth b cb) hinj hbd hX
      fun p q hpq hc => by
        rw [hH₁, hH₁]
        linarith [hEgap p q hpq hc]
  have h₂ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      (swapBands γ g a ca) :=
    isTangleParam_verticalBand_of_ends (by norm_num) hγ hγ' (hsmooth a ca) hinj hbd hX
      fun p q hpq hc => by
        rw [hH₂, hH₂]
        linarith [hEgap (Equiv.swap a b p) (Equiv.swap a b q)
          ((Equiv.swap a b).injective.ne hpq) ((hsw p).trans (hc.trans (hsw q).symm))]
  have iso₁ : (StatedTangle.ofParam h σ).IsotopicB (StatedTangle.ofParam h₁ σ) :=
    isotopicB_ofParam_verticalBand_of_order hρ (by norm_num) hγ hγ' hη (hsmooth b cb) hinj h h₁
      (fun p q hc => by
        rw [hH₁, hH₁]
        exact hEord p q hc) σ
  have iso₂ : ∀ σ' : Fin m → Bool → ℤˣ,
      (StatedTangle.ofParam h₂ σ').IsotopicB (StatedTangle.ofParam h' σ') := fun σ' =>
    isotopicB_ofParam_verticalBand_of_order (by norm_num) hρ' hγ hγ' (hsmooth a ca) hη' hinj h₂ h'
      (fun p q hc => by
        rw [hH₂, hH₂]
        have hc' := (hsw p).trans (hc.trans (hsw q).symm)
        have e1 := hEord (Equiv.swap a b p) (Equiv.swap a b q) hc'
        have e2 := hord (Equiv.swap a b p) (Equiv.swap a b q) hc'
        rw [Equiv.swap_apply_self, Equiv.swap_apply_self] at e2
        exact e1.symm.trans e2) σ'
  -- the height exchange in the box of the chart
  have hno : NoEndBetween (𝓡∂ 2)
      ((StatedTangle.ofParam h₁ σ).1.1 \ Prod.map ψ id '' standardHalfBall) (ψ 0)
      (Prod.map ψ id '' turnEndLower 1) (Prod.map ψ id '' turnEndUpper 1) :=
    hB.noEndBetween (fun j t ht hm => (hbd j t ht).1 hm) fun p hpb hpa hp => by
      simp only [hg, if_neg hpb]
      exact hEfar p hpa hpb (hp.trans hca.symm)
  obtain ⟨P, hP1, hP2, hP⟩ := StatedSkein.exists_endStrands_of_endStrandsNeg o R r
    hψ.isOrientedHalfDisc (f := id) ⟨contDiff_id, fun _ => by simp⟩
    (T := StatedTangle.ofParam h₁ σ) hB.inter_box hno
    ⟨σ b.1 b.2, σ a.1 a.2, hB.bandEnds_eq σ⟩ (hB.disjoint_otherEnds σ)
  -- the result of the exchange is the second normal form, for every state of `a` and `b`
  have hPeq : ∀ σ' : Fin m → Bool → ℤˣ,
      (∀ e : Fin m × Bool, e ≠ a → e ≠ b → σ' e.1 e.2 = σ e.1 e.2) →
      P (σ' a.1 a.2) (σ' b.1 b.2) = StatedTangle.ofParam h₂ σ' := by
    intro σ' hσ'
    refine Subtype.ext (Prod.ext ?_ ?_)
    · rw [hP1]
      change bandSystemSet (fun i : Fin 0 => i.elim0) (swapBands γ g b cb) \
          Prod.map ψ id '' standardHalfBall ∪ Prod.map ψ id '' (endStrands ∩ standardHalfBall) =
        bandSystemSet (fun i : Fin 0 => i.elim0) (swapBands γ g a ca)
      rw [hB.sdiff_box, ← hB.symm.inter_box, sdiff_union_inter]
    · rw [hP2]
      change _ = bandEnds (swapBands γ g a ca) σ'
      rw [hB.symm.bandEnds_eq σ', otherEnds_congr γ g hσ', otherEnds_comm]
  have hPσ := hPeq σ fun _ _ _ => rfl
  have hT : (StatedTangle.ofParam h₁ σ).1.2 =
      addEnds (otherEnds γ g σ b a) (Prod.map ψ id '' turnEndUpper 1)
        (Prod.map ψ id '' turnEndLower 1) (σ b.1 b.2) (σ a.1 a.2) :=
    hB.bandEnds_eq σ
  obtain ⟨hpp, hmm, hmp, hpm⟩ := hP (StatedTangle.ofParam h₁ σ) rfl
  refine ⟨fun hσ => ?_, fun hσa hσb => ?_, fun hσa hσb => ?_⟩
  · rw [StatedSkein.mk_eq_of_isotopic iso₁, ← StatedSkein.mk_eq_of_isotopic (iso₂ σ), ← hPσ]
    rcases Int.units_eq_one_or (σ a.1 a.2) with hs | hs
    · rw [← hσ, hs]
      exact hpp (by rw [hT, ← hσ, hs])
    · rw [← hσ, hs]
      exact hmm (by rw [hT, ← hσ, hs])
  · rw [StatedSkein.mk_eq_of_isotopic iso₁, ← StatedSkein.mk_eq_of_isotopic (iso₂ σ), ← hPσ,
      hσa, hσb]
    exact hmp (by rw [hT, hσa, hσb])
  · have hPσ' := hPeq (fun j e => σ (Equiv.swap a b (j, e)).1 (Equiv.swap a b (j, e)).2)
      fun e hea heb => by rw [Prod.mk.eta, Equiv.swap_apply_of_ne_of_ne hea heb]
    rw [Prod.mk.eta, Prod.mk.eta, Equiv.swap_apply_left, Equiv.swap_apply_right, hσa, hσb]
      at hPσ'
    rw [StatedSkein.mk_eq_of_isotopic iso₁, ← StatedSkein.mk_eq_of_isotopic (iso₂ σ),
      ← StatedSkein.mk_eq_of_isotopic (iso₂ _), ← hPσ, ← hPσ', hσa, hσb]
    exact hpm (by rw [hT, hσa, hσb])

/-- **The exchange of two consecutive ends with equal states in a swap chart.**  Let the vertical
bands over the pairwise disjoint regular arcs `γ` with the heights `η` and the half-width `ρ`,
and with the heights `η'` and the half-width `ρ'`, be stated tangles, and let `ψ` be a swap
chart of two ends `a` (at the boundary point `(0, -1)`) and `b` (at `(0, 1)`) with the same
state, `a` below `b` for `η` with no end of their boundary component between them.  If `η'`
orders the ends of every boundary component as `η` does after the exchange of `a` and `b`, then
the class of the first stated tangle is `r⁻²` times the class of the second. -/
theorem StatedSkein.mk_verticalBand_exchange_of_isSwapChart [T2Space S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (R : Type*) [CommRing R] (r : Rˣ) {m : ℕ}
    {γ : Fin m → ℝ → S} {η η' : Fin m → ℝ → ℝ} {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (hγ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ j) (Icc 0 1))
    (hγ' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ j) (Icc 0 1) t ≠ 0)
    (hη : ∀ j, ContDiffOn ℝ ∞ (η j) (Icc 0 1)) (hη' : ∀ j, ContDiffOn ℝ ∞ (η' j) (Icc 0 1))
    (hinj : ∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, γ j t = γ j' t' → j = j' ∧ t = t')
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      fun j => verticalBand (γ j) (η j) ρ)
    (h' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      fun j => verticalBand (γ j) (η' j) ρ')
    (σ : Fin m → Bool → ℤˣ) {a b : Fin m × Bool} (hab : a ≠ b)
    {ψ : EuclideanHalfSpace 2 → S} {ca cb : ℝ} (hψ : IsSwapChart o γ a b ψ ca cb)
    (hlt : η a.1 (endParam a.2) < η b.1 (endParam b.2))
    (hcons : ∀ c : Fin m × Bool,
      connectedComponentIn ((𝓡∂ 2).boundary S) (γ c.1 (endParam c.2)) =
        connectedComponentIn ((𝓡∂ 2).boundary S) (γ a.1 (endParam a.2)) →
      ¬(η a.1 (endParam a.2) < η c.1 (endParam c.2) ∧
        η c.1 (endParam c.2) < η b.1 (endParam b.2)))
    (hord : ∀ p q : Fin m × Bool,
      connectedComponentIn ((𝓡∂ 2).boundary S) (γ p.1 (endParam p.2)) =
        connectedComponentIn ((𝓡∂ 2).boundary S) (γ q.1 (endParam q.2)) →
      (η p.1 (endParam p.2) < η q.1 (endParam q.2) ↔
        η' (Equiv.swap a b p).1 (endParam (Equiv.swap a b p).2) <
          η' (Equiv.swap a b q).1 (endParam (Equiv.swap a b q).2)))
    (hσ : σ a.1 a.2 = σ b.1 b.2) :
    StatedSkein.mk o R r (StatedTangle.ofParam h σ) =
      (((r ^ 2)⁻¹ : Rˣ) : R) • StatedSkein.mk o R r (StatedTangle.ofParam h' σ) :=
  (StatedSkein.mk_verticalBand_heightExchange_of_isSwapChart o R r hρ hρ' hγ hγ' hη hη' hinj h h'
    σ hab hψ hlt hcons hord).1 hσ

end Skein
