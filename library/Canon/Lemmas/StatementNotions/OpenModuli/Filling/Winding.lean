/-
The third side of the wedge of a direction without self-crossings is not one of the near sides.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.Toggle

/-!
# Wedges of simple directions

Let the wedge at `x` towards `y` have the sides `xu` and `xv`, and let the arc `xy` have no
self-crossings. Then the third side `uv` of the wedge is not the lift of the same arc as `xu` or
`xv`. If it were, the wedge would wind round the fixed point of an element of the group, and
infinitely many lifts of the arc would cross `xy`.

## Main definitions

* `StatementNotions.OpenModuli.IsSimple`: the pair is the lift of an arc without self-crossings.

## Main results

* `StatementNotions.OpenModuli.IsWedge.left_notMem`, `StatementNotions.OpenModuli.IsWedge.right_notMem`.
-/

namespace StatementNotions.OpenModuli

open FareySet

variable {G C : Type*} [Group G] [CircularOrder C] [MulAction G C]

variable (G) in
/-- The pair `x`, `y` crosses none of its translates. -/
def IsSimple (x y : C) : Prop :=
  ∀ g : G, ¬ Crosses s(g • x, g • y) s(x, y)

/-- A point between the translates of two points that a chord from `u` separates. -/
theorem crosses_of_crosses_of_not_crosses {x y y' u v z : C} (h₁ : Crosses s(u, z) s(v, y'))
    (h₂ : ¬ Crosses s(v, y') s(x, y)) (h₃ : Crosses s(u, v) s(x, y)) : Crosses s(u, z) s(x, y) := by
  obtain ⟨L, h0, hL⟩ := exists_linearOrder_sbtw u
  have := h0 x
  have := h0 y
  have := h0 y'
  have := h0 v
  have := h0 z
  clear h0
  simp only [crosses_iff, hL] at *
  clear hL
  grind (splits := 30)

namespace IsFilling

variable [IsFareyAction G C] {b : Set (Sym2 C)} (hb : IsFilling G b) {x y u v : C} {h : G}

include hb

/-- No element other than the identity turns a visible triangle. -/
theorem eq_one_of_rotate (hxu : x ≠ u) (huv : u ≠ v) (hvx : v ≠ x) (h₁ : Sees b x u)
    (h₂ : Sees b u v) (h₃ : Sees b v x) (hx : h • x = u) (hu : h • u = v) : h = 1 := by
  have k2 := hb.sees_smul h h₂
  have k3 := hb.sees_smul h h₃
  rw [hu] at k2
  rw [hx] at k3
  refine hb.eq_one_of_sees hxu huv hvx h₁ h₂ h₃ (by rw [hx]; exact ⟨h₁, Sees.refl b u, h₂.symm⟩)
    (by rw [hu]; exact ⟨h₃.symm, h₂, Sees.refl b v⟩) ⟨?_, k3.symm, k2⟩
  rcases sbtw_or_sbtw hxu hvx.symm huv with c | c
  · have c' := (sbtw_smul_iff h).2 c
    rw [hx, hu] at c'
    exact Sees.of_side (sbtw_cyclic_left (sbtw_cyclic_left c)) (sbtw_cyclic_left c') h₃ h₁.symm k2
      k3.symm
  · have c' := (sbtw_smul_iff h).2 c
    rw [hx, hu] at c'
    exact Sees.of_side (sbtw_cyclic_left (sbtw_cyclic_left c)) c' h₁.symm h₃ k3.symm k2

/-- The lifts of an arc at a fixed point of the group do not follow each other inside the lift of
an arc without self-crossings. -/
theorem not_wind (hs : IsSimple G x y) (huv : s(u, v) ∈ b) (hc : Crosses s(u, v) s(x, y))
    (hu : h • u = u) (hx : h • x = v) : False := by
  have hne := hb.ne _ _ huv
  have hvx : v ≠ x := by
    rintro rfl
    exact not_crosses_of_mem (a := v) (by simp) (by simp) hc
  have step : ∀ z, Crosses s(u, z) s(x, y) → Crosses s(u, h • z) s(x, y) := by
    intro z hz
    have h1 := (crosses_map_smul_iff h).2 hz
    simp only [Sym2.map_mk, hu, hx] at h1
    have h2 := hs h
    rw [hx] at h2
    exact crosses_of_crosses_of_not_crosses h1 h2 hc
  have hpow : ∀ n : ℕ, h ^ n • u = u := fun n => pow_smul_eq_of_smul_eq hu n
  have all : ∀ n : ℕ, Crosses s(u, h ^ n • v) s(x, y) := by
    intro n
    induction n with
    | zero => simpa using hc
    | succ n ih =>
      rw [pow_succ', mul_smul]
      exact step _ ih
  have hinj : Function.Injective fun n : ℕ => s(u, h ^ n • v) := by
    intro m n hmn
    have e : h ^ m = h ^ n := eq_of_pair_eq hne (by rw [hpow, hpow]; exact hmn)
    by_contra hne'
    have h1 : h ≠ 1 := by
      rintro rfl
      exact hvx (by rw [← hx, one_smul])
    have key : ∀ i j : ℕ, i < j → h ^ i = h ^ j → False := by
      intro i j hij he
      refine h1 (IsFareyAction.eq_one_of_pow_eq_one (C := C) h (j - i) (by omega) ?_)
      have : h ^ i * h ^ (j - i) = h ^ i * 1 := by rw [← pow_add, mul_one, he]; congr 1; omega
      exact mul_left_cancel this
    rcases Nat.lt_or_gt_of_ne hne' with hlt | hlt
    · exact key m n hlt e
    · exact key n m hlt e.symm
  refine Set.infinite_of_injective_forall_mem hinj (fun n => ?_) (hb.finite_crosses x y)
  refine ⟨?_, all n⟩
  have := hb.smul_mem (h ^ n) u v huv
  rwa [hpow] at this

end IsFilling

namespace IsWedge

variable [IsFareyAction G C] {b : Set (Sym2 C)} (hb : IsFilling G b) {x y u v : C}
  (h : IsWedge b x y u v) (hs : IsSimple G x y)

include hb h hs

/-- The first side of the wedge of a simple direction is not a lift of the third side. -/
theorem left_notMem : s(x, u) ∉ translates G u v := by
  rintro ⟨g, hg⟩
  have hc := h.crosses
  have huv : s(u, v) ∈ b := by
    have := hb.smul_mem g⁻¹ (g • u) (g • v) (hg ▸ h.left_mem)
    simpa using this
  have h1 := hb.ne _ _ h.left_mem
  have h2 := hb.ne _ _ h.right_mem
  have h3 := hb.ne _ _ huv
  rcases Sym2.eq_iff.1 hg with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · have := hb.eq_one_of_rotate (h := g⁻¹) h1 h3 h2.symm (hb.sees_of_mem h.left_mem)
      (hb.sees_of_mem huv) (hb.sees_of_mem h.right_mem).symm (by rw [e1, inv_smul_smul])
      (by nth_rw 1 [e2]; rw [inv_smul_smul])
    rw [inv_eq_one] at this
    rw [this, one_smul] at e1
    exact h1 e1
  · exact hb.not_wind (h := g⁻¹) hs huv hc (by nth_rw 1 [e2]; rw [inv_smul_smul])
      (by rw [e1, inv_smul_smul])

/-- The second side of the wedge of a simple direction is not a lift of the third side. -/
theorem right_notMem : s(x, v) ∉ translates G u v := by
  rintro ⟨g, hg⟩
  have hc := h.crosses
  have huv : s(u, v) ∈ b := by
    have := hb.smul_mem g⁻¹ (g • u) (g • v) (hg ▸ h.right_mem)
    simpa using this
  have h1 := hb.ne _ _ h.left_mem
  have h2 := hb.ne _ _ h.right_mem
  have h3 := hb.ne _ _ huv
  rcases Sym2.eq_iff.1 hg with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact hb.not_wind (h := g⁻¹) hs (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap])
      (by nth_rw 1 [e2]; rw [inv_smul_smul]) (by rw [e1, inv_smul_smul])
  · have := hb.eq_one_of_rotate (h := g⁻¹) h2 h3.symm h1.symm (hb.sees_of_mem h.right_mem)
      (hb.sees_of_mem huv).symm (hb.sees_of_mem h.left_mem).symm (by rw [e1, inv_smul_smul])
      (by nth_rw 1 [e2]; rw [inv_smul_smul])
    rw [inv_eq_one] at this
    rw [this, one_smul] at e1
    exact h2 e1

end IsWedge

end StatementNotions.OpenModuli
