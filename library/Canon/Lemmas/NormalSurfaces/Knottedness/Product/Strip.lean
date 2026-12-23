/-
The boundary circles of a product part and walks along them.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Product.Part

/-!
# Strips round the boundary of a product part

The sides at lakes of a product part follow one another round circles, a vertical edge of the
boundary between two neighbours. A walk that stays in these sides is followed by an integer, the
number of the side where it is, and a value that inverts on going back telescopes along it.

## Main definitions

* `PatternedComplex.boundaryNext`: the vertical dart of the next side round the boundary.
* `PatternedComplex.linePotential`: a potential along the integers.
* `PatternedComplex.StripPath`: a walk in the sides with the numbers of its ends.

## Main results

* `IsProductPart.exists_fan`: the corners of the ends between two boundary sides.
* `IsProductPart.exists_stripPath`, `StripPath.prod_map`, `StripPath.mem_of_between`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable (C : PatternedComplex)

/-- The vertical dart of the next side round the boundary, running to the same end. -/
noncomputable def boundaryNext : Perm (Fin C.size) :=
  C.opposite * C.boundaryMate

/-- A potential along the integers with the given steps. -/
def linePotential {H : Type*} [Group H] (f : ℤ → H) : ℤ → H
  | (n : ℕ) => ((List.range n).map fun i => f (i : ℕ)).prod
  | .negSucc n => ((List.range (n + 1)).map fun i => (f (Int.negSucc i))⁻¹).prod

/-- The crossings lead from the side number `p` of the circle of `w` to the side number `q`. -/
inductive StripPath (w : Fin C.size) : ℤ → List (Fin C.size) → ℤ → Prop
  /-- Staying. -/
  | nil (p : ℤ) : StripPath w p [] p
  /-- A step on. -/
  | on {p q : ℤ} {l : List (Fin C.size)} : StripPath w (p + 1) l q →
      StripPath w p ((C.boundaryNext ^ p) w :: l) q
  /-- A step back. -/
  | back {p q : ℤ} {l : List (Fin C.size)} : StripPath w (p - 1) l q →
      StripPath w p (C.boundaryMate ((C.boundaryNext ^ (p - 1)) w) :: l) q

variable {C} {H : Type*} [Group H]

/-- The potential grows by the steps. -/
theorem linePotential_succ (f : ℤ → H) (j : ℤ) :
    linePotential f (j + 1) = linePotential f j * f j := by
  rcases j with n | n
  · rw [show Int.ofNat n + 1 = ((n + 1 : ℕ) : ℤ) from rfl,
      show Int.ofNat n = ((n : ℕ) : ℤ) from rfl]
    simp [linePotential, List.range_succ]
  · rcases n with _ | n
    · simp [linePotential]
    · rw [show Int.negSucc (n + 1) + 1 = Int.negSucc n by omega]
      simp only [linePotential, List.range_succ, List.map_append, List.prod_append, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_nil]
      group

/-- The potential at zero. -/
@[simp]
theorem linePotential_zero (f : ℤ → H) : linePotential f 0 = 1 := by
  simp [linePotential]

/-- The vertical darts round the boundary from one of them. -/
theorem boundaryNext_apply (v : Fin C.size) :
    C.boundaryNext v = C.opposite (C.boundaryMate v) := rfl

/-- One step further round the boundary. -/
theorem boundaryNext_zpow_succ (v : Fin C.size) (p : ℤ) :
    (C.boundaryNext ^ (p + 1)) v = C.boundaryNext ((C.boundaryNext ^ p) v) := by
  rw [zpow_add_one, ← Perm.mul_apply]
  exact congrArg (fun e : Perm _ => e v) (Commute.self_zpow C.boundaryNext p).symm.eq

namespace StripPath

variable {w : Fin C.size} {p q : ℤ} {l : List (Fin C.size)}

/-- **A value that inverts on going back telescopes along a walk in the strip.** -/
theorem prod_map (h : C.StripPath w p l q) {g : Fin C.size → H}
    (hg : ∀ j : ℤ, (C.boundaryNext ^ j) w ∈ l ∨ C.boundaryMate ((C.boundaryNext ^ j) w) ∈ l →
      g (C.boundaryMate ((C.boundaryNext ^ j) w)) * g ((C.boundaryNext ^ j) w) = 1) :
    (l.map g).prod = (linePotential (fun j : ℤ => g ((C.boundaryNext ^ j) w)) p)⁻¹ *
      linePotential (fun j : ℤ => g ((C.boundaryNext ^ j) w)) q := by
  induction h with
  | nil p => simp
  | @on p q l _ ih =>
    rw [List.map_cons, List.prod_cons, ih fun j hj => hg j
      (hj.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)), linePotential_succ]
    group
  | @back p q l _ ih =>
    rw [List.map_cons, List.prod_cons, ih fun j hj => hg j
      (hj.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _))]
    have hs := linePotential_succ (fun j : ℤ => g ((C.boundaryNext ^ j) w)) (p - 1)
    rw [sub_add_cancel] at hs
    rw [hs, eq_inv_of_mul_eq_one_left (hg (p - 1) (.inr List.mem_cons_self))]
    group

/-- A walk crosses every edge between its ends. -/
theorem mem_of_between (h : C.StripPath w p l q) {j : ℤ}
    (hj : p ≤ j ∧ j < q ∨ q ≤ j ∧ j < p) :
    (C.boundaryNext ^ j) w ∈ l ∨ C.boundaryMate ((C.boundaryNext ^ j) w) ∈ l := by
  induction h with
  | nil p => omega
  | @on p q l _ ih =>
    rcases eq_or_ne j p with rfl | hne
    · exact .inl List.mem_cons_self
    · exact (ih (by omega)).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
  | @back p q l _ ih =>
    rcases eq_or_ne j (p - 1) with rfl | hne
    · exact .inr List.mem_cons_self
    · exact (ih (by omega)).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

/-- A walk without crossings of marks passes no marked edge. -/
theorem mark_eq_false_of_between (h : C.StripPath w p l q) (hl : ∀ d ∈ l, C.mark d = false)
    {j : ℤ} (hj : p ≤ j ∧ j < q ∨ q ≤ j ∧ j < p) : C.mark ((C.boundaryNext ^ j) w) = false := by
  rcases h.mem_of_between hj with e | e
  · exact hl _ e
  · rw [← mark_boundaryMate]
    exact hl _ e

end StripPath

namespace IsProductPart

variable {vert : Finset (Fin C.size)} {top : Fin C.size → Bool}
  (h : C.IsProductPart vert top) {v : Fin C.size}

include h

/-- Across a vertical edge of a lake lies a lake. -/
theorem boundaryMate_lake (hv : v ∈ vert) (hk : C.kind v = .lake) :
    C.boundaryMate v ∈ vert ∧ C.kind (C.boundaryMate v) = .lake :=
  ⟨h.boundaryMate_mem hv,
    h.kind_eq_lake (h.boundaryMate_mem hv) (kind_boundaryMate_ne (by simp [hk]))⟩

/-- The next side round the boundary is one at a lake. -/
theorem boundaryNext_lake (hv : v ∈ vert) (hk : C.kind v = .lake) :
    C.boundaryNext v ∈ vert ∧ C.kind (C.boundaryNext v) = .lake :=
  ⟨h.opposite_mem _ (h.boundaryMate_lake hv hk).1,
    (C.kind_opposite _).trans (h.boundaryMate_lake hv hk).2⟩

/-- All sides round the boundary are at lakes. -/
theorem zpow_lake (hv : v ∈ vert) (hk : C.kind v = .lake) (j : ℤ) :
    (C.boundaryNext ^ j) v ∈ vert ∧ C.kind ((C.boundaryNext ^ j) v) = .lake := by
  obtain ⟨n, hn⟩ := Perm.SameCycle.exists_nat_pow_eq (f := C.boundaryNext) (x := v)
    (y := (C.boundaryNext ^ j) v) ⟨j, rfl⟩
  rw [← hn]
  clear hn
  induction n with
  | zero => exact ⟨hv, hk⟩
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    exact h.boundaryNext_lake ih.1 ih.2

/-- The other edge of the next side round the boundary lies across from this one. -/
theorem opposite_boundaryNext (hv : v ∈ vert) :
    C.opposite (C.boundaryNext v) = C.boundaryMate v :=
  h.opposite_opposite _ (h.boundaryMate_mem hv)

/-- The other edge of a side round the boundary lies across from the side before. -/
theorem opposite_zpow (hv : v ∈ vert) (hk : C.kind v = .lake) (p : ℤ) :
    C.opposite ((C.boundaryNext ^ p) v) = C.boundaryMate ((C.boundaryNext ^ (p - 1)) v) := by
  conv_lhs => rw [show p = p - 1 + 1 by omega, boundaryNext_zpow_succ]
  exact h.opposite_boundaryNext (h.zpow_lake hv hk (p - 1)).1

/-- The vertical darts of a region are the two of its side. -/
theorem eq_or_eq_opposite_of_sameRegion {u : Fin C.size} (hv : v ∈ vert) (hu : u ∈ vert)
    (hs : C.SameRegion v u) : u = v ∨ u = C.opposite v := by
  obtain ⟨n, rfl⟩ := hs.exists_nat_pow_eq
  have h4 : (C.next ^ 4) v = v := h.next_next_opposite hv
  have key : ∀ m, (C.next ^ m) v = (C.next ^ (m % 4)) v := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      rcases lt_or_ge m 4 with hm | hm
      · rw [Nat.mod_eq_of_lt hm]
      · conv_lhs => rw [show m = m - 4 + 4 by omega, pow_add, Perm.mul_apply, h4, ih _ (by omega)]
        rw [show (m - 4) % 4 = m % 4 by omega]
  rw [key n] at hu ⊢
  have : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rcases eq_or_ne (n % 4) 0 with e | e₀
  · exact .inl (by rw [e]; rfl)
  rcases eq_or_ne (n % 4) 2 with e | e₂
  · exact .inr (by rw [e]; rfl)
  rcases show n % 4 = 1 ∨ n % 4 = 3 by omega with e | e <;> rw [e] at hu
  · exact absurd (by simpa using hu) (h.next_not_mem v hv)
  · exact absurd hu (h.next_not_mem _ (h.opposite_mem v hv))

/-- A walk in the sides is followed round the circle. -/
theorem exists_stripPath (hv : v ∈ vert) (hk : C.kind v = .lake) {y : Fin C.size}
    (l : List (Fin C.size)) (hl : ∀ d ∈ l, d ∈ vert) (p : ℤ)
    (hp : C.IsPath ((C.boundaryNext ^ p) v) l y) :
    ∃ q, C.StripPath v p l q ∧ C.SameRegion ((C.boundaryNext ^ q) v) y := by
  induction l generalizing p with
  | nil => exact ⟨p, .nil p, hp⟩
  | cons d l ih =>
    obtain ⟨hs, hp⟩ := hp
    obtain ⟨hw, -⟩ := h.zpow_lake hv hk p
    have hl' := fun e he => hl e (List.mem_cons_of_mem _ he)
    rcases h.eq_or_eq_opposite_of_sameRegion hw (hl d List.mem_cons_self) hs with rfl | rfl
    · have hreg : C.SameRegion ((C.boundaryNext ^ (p + 1)) v)
          (C.boundaryMate ((C.boundaryNext ^ p) v)) := by
        refine ⟨2, ?_⟩
        rw [zpow_two, Perm.mul_apply, ← opposite_apply, boundaryNext_zpow_succ,
          h.opposite_boundaryNext hw]
      obtain ⟨q, hq, hqy⟩ := ih hl' (p + 1) (hp.congr_left hreg)
      exact ⟨q, .on hq, hqy⟩
    · rw [h.opposite_zpow hv hk p, boundaryMate_boundaryMate] at hp
      obtain ⟨q, hq, hqy⟩ := ih hl' (p - 1) hp
      exact ⟨q, h.opposite_zpow hv hk p ▸ .back hq, hqy⟩

/-- **The fan of an end between two sides round the boundary.** -/
theorem exists_fan (hv : v ∈ vert) (hk : C.kind v = .lake) :
    ∃ n, (C.turn ^ n) (C.endRim (C.endNext v)) = C.endRim (C.boundaryNext v) ∧
      ∀ i < n, C.mark ((C.turn ^ i) (C.endRim (C.endNext v))) = false := by
  obtain ⟨hm, hmk⟩ := h.boundaryMate_lake hv hk
  obtain ⟨x, ⟨-, n, hn, hi⟩, hxe⟩ := exists_apply_eq_chainEnd C.flip_flip C.flip_ne C.glue_glue
    (glue_eq_self_iff.2 (show C.kind (C.boundaryMate v) ≠ .glued by simp [hmk]))
    (P := fun x => x ∈ vert ∧ ∃ n, (C.turn ^ n) (C.endRim (C.opposite x)) =
      C.endRim (C.opposite (C.boundaryMate v)) ∧
        ∀ i < n, C.mark ((C.turn ^ i) (C.endRim (C.opposite x))) = false)
    ⟨hm, 0, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    fun x ⟨hx, n, hn, hi⟩ hne => by
      set y := C.glue (C.flip x) with hy
      have hf := h.flip_mem x hx
      have hy' : y ∈ vert := h.glue_vert _ hf
      have hfg : C.kind (C.flip x) = .glued := (C.glue_ne_iff _).1 hne
      have hyg : C.kind y = .glued := (C.kind_glue _).trans hfg
      have hog : C.kind (C.opposite y) = .glued := (C.kind_opposite y).trans hyg
      have hop := h.opposite_mem y hy'
      have hturn : C.turn (C.endRim (C.opposite y)) = C.endRim (C.opposite x) := by
        rw [turn_apply, h.boundaryMate_endRim_of_glued hop hog,
          h.next_endRim (h.endPartner_mem hop), endPartner, if_pos hog, h.glue_opposite hy' hyg,
          h.opposite_opposite _ (h.glue_vert y hy'), hy, C.glue_glue, endNext_apply, C.flip_flip]
      refine ⟨hy', n + 1, by rw [pow_succ, Perm.mul_apply, hturn, hn], fun i hi' => ?_⟩
      rcases i with _ | i
      · rw [pow_zero, Perm.one_apply, h.mark_endRim hop, hog]
        rfl
      · rw [pow_succ, Perm.mul_apply, hturn]
        exact hi i (by omega)
  have hxv : C.flip x = v := hxe.trans (boundaryMate_boundaryMate v)
  have : C.opposite x = C.endNext v := by rw [endNext_apply, ← hxv, C.flip_flip]
  exact ⟨n, this ▸ hn, this ▸ hi⟩

end IsProductPart

end NormalSurfaces.Knottedness.PatternedComplex
