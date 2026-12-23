/-
Surfaces with boundary given by flags.
-/
import Canon.Lemmas.Combinatorics.FlagSurfaceCover
import Canon.Lemmas.LinkPoly.Contraction

/-!
# Surfaces with boundary given by flags

A surface with boundary cut into polygons is given by three involutions of its flags, as a closed
one is, except that changing the polygon fixes the flags of the sides in the boundary. Two copies
glued along the boundary make a closed surface of twice the Euler characteristic, so a connected
surface with boundary has Euler characteristic at most one, and one of Euler characteristic one
has a single boundary circle.

## Main definitions

* `NormalSurfaces.Knottedness.IsBorderedSurface`: the three involutions.
* `NormalSurfaces.Knottedness.boundarySetoid`: the flags of one boundary circle.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles FlagSurface

variable {Φ : Type*}

/-- The involutions of the flags of a surface with boundary: `r₀` changes the end, `r₁` the side,
and `r₂` the polygon, fixing the flags of the sides in the boundary. -/
structure IsBorderedSurface (r₀ r₁ r₂ : Perm Φ) : Prop where
  /-- Changing the end twice does nothing. -/
  invol₀ : ∀ φ, r₀ (r₀ φ) = φ
  /-- Changing the side twice does nothing. -/
  invol₁ : ∀ φ, r₁ (r₁ φ) = φ
  /-- Changing the polygon twice does nothing. -/
  invol₂ : ∀ φ, r₂ (r₂ φ) = φ
  /-- A side has two ends. -/
  ne₀ : ∀ φ, r₀ φ ≠ φ
  /-- A point of a polygon has two sides. -/
  ne₁ : ∀ φ, r₁ φ ≠ φ
  /-- Changing the polygon and the end commute. -/
  comm : ∀ φ, r₀ (r₂ φ) = r₂ (r₀ φ)
  /-- The other polygon sees the same end. -/
  ne₀₂ : ∀ φ, r₀ φ ≠ r₂ φ

/-! ### Paths of two involutions -/

section Ends

variable {a b : Perm Φ}

/-- Reflecting a place of the walk from a fixed point of the second involution. -/
theorem apply_walk_of_fixed (hb : ∀ φ, b (b φ) = φ) (ha : ∀ φ, a (a φ) = φ) {x : Φ}
    (hx : b x = x) (n : ℤ) :
    b (((a * b) ^ n) x) = ((a * b) ^ (-n)) x ∧ a (((a * b) ^ n) x) = ((a * b) ^ (1 - n)) x := by
  have hbb : b * b = 1 := by ext φ; simp [hb]
  have haa : a * a = 1 := by ext φ; simp [ha]
  have hinv : b * (a * b) * b⁻¹ = (a * b)⁻¹ := by
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_right hbb, inv_eq_of_mul_eq_one_right haa]
    simp [mul_assoc, hbb]
  have hconj : b * (a * b) ^ n = (a * b) ^ (-n) * b := by
    have := congrArg (· ^ n) hinv
    simp only [conj_zpow, inv_zpow'] at this
    rw [← this, inv_mul_cancel_right]
  have h₁ : b (((a * b) ^ n) x) = ((a * b) ^ (-n)) x := by
    rw [← Perm.mul_apply, hconj, Perm.mul_apply, hx]
  refine ⟨h₁, ?_⟩
  rw [sub_eq_add_neg, zpow_add, zpow_one, Perm.mul_apply, ← h₁, Perm.mul_apply, hb]

/-- **A path of two involutions has two ends.** In a class with one fixed point of the second
involution, the first having none, there is exactly one further fixed point. -/
theorem existsUnique_other_fixed [Finite Φ] (ha : ∀ φ, a (a φ) = φ) (haf : ∀ φ, a φ ≠ φ)
    (hb : ∀ φ, b (b φ) = φ) {x : Φ} (hx : b x = x) :
    ∃! y, y ≠ x ∧ b y = y ∧ circleSetoid a b x y := by
  set f := a * b with hf
  have hwalk := apply_walk_of_fixed hb ha hx
  set L : ℕ := Function.minimalPeriod f x
  have hL : 0 < L := Function.minimalPeriod_pos_of_mem_periodicPts
    (Function.mk_mem_periodicPts (orderOf_pos f) (by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow, pow_orderOf_eq_one,
        Perm.one_apply]))
  have hper : ∀ m : ℕ, (f ^ (m : ℤ)) x = x ↔ L ∣ m := fun m => by
    rw [zpow_natCast, ← Function.isPeriodicPt_iff_minimalPeriod_dvd, Function.IsPeriodicPt,
      Function.IsFixedPt, Perm.coe_pow]
  have hperi : ∀ m : ℤ, (f ^ m) x = x ↔ (L : ℤ) ∣ m := fun m => by
    rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
    · rw [hper, Int.natCast_dvd_natCast]
    · rw [Int.dvd_neg, Int.natCast_dvd_natCast, ← hper, zpow_neg, Perm.inv_def,
        Equiv.symm_apply_eq, eq_comm]
  have heq : ∀ m n : ℤ, (f ^ m) x = (f ^ n) x ↔ (L : ℤ) ∣ m - n := fun m n => by
    rw [← hperi, sub_eq_neg_add, zpow_add, Perm.mul_apply, zpow_neg, Perm.inv_def,
      Equiv.symm_apply_eq]
  have heven : 2 ∣ L := by
    by_contra hodd
    obtain ⟨j, hj⟩ : ∃ j, L = 2 * j + 1 := ⟨L / 2, by omega⟩
    apply haf ((f ^ ((j : ℤ) + 1)) x)
    rw [(hwalk _).2, heq]
    exact ⟨-1, by omega⟩
  obtain ⟨h, hh⟩ := heven
  have hreach : ∀ y, circleSetoid a b x y → ∃ n : ℤ, (f ^ n) x = y := by
    have hstep : ∀ y z, (z = a y ∨ z = b y) →
        ((∃ n : ℤ, (f ^ n) x = y) ↔ ∃ n : ℤ, (f ^ n) x = z) := by
      rintro y z (rfl | rfl)
      · refine ⟨fun ⟨n, hn⟩ => ⟨1 - n, by rw [← (hwalk n).2, hn]⟩, fun ⟨n, hn⟩ => ⟨1 - n, ?_⟩⟩
        rw [← (hwalk n).2, hn, ha]
      · refine ⟨fun ⟨n, hn⟩ => ⟨-n, by rw [← (hwalk n).1, hn]⟩, fun ⟨n, hn⟩ => ⟨-n, ?_⟩⟩
        rw [← (hwalk n).1, hn, hb]
    intro y hy
    have key : ∀ {u v}, circleSetoid a b u v →
        ((∃ n : ℤ, (f ^ n) x = u) ↔ ∃ n : ℤ, (f ^ n) x = v) := by
      intro u v huv
      induction huv with
      | rel u v huv => exact hstep u v huv
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    exact (key hy).1 ⟨0, by simp⟩
  have hmem : ∀ n : ℕ, circleSetoid a b x ((f ^ n) x) := fun n => by
    induction n with
    | zero => exact Setoid.refl' _ _
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply, hf, Perm.mul_apply]
      exact Setoid.trans' _ ih (Setoid.trans' _ (circleSetoid_right a b _)
        (circleSetoid_left a b _))
  refine ⟨(f ^ (h : ℤ)) x, ⟨fun e => ?_, ?_, by rw [zpow_natCast]; exact hmem h⟩, ?_⟩
  · have := Nat.le_of_dvd (by omega) ((hper h).1 e)
    omega
  · rw [(hwalk _).1, heq]
    exact ⟨-1, by omega⟩
  · rintro y ⟨hyx, hby, hy⟩
    obtain ⟨n, rfl⟩ := hreach y hy
    rw [(hwalk _).1, heq] at hby
    obtain ⟨k, hk⟩ := hby
    rw [Ne, hperi] at hyx
    rw [heq]
    have hL2 : (L : ℤ) = 2 * h := by omega
    have hn : n = -((h : ℤ) * k) := by
      rw [hL2, mul_assoc] at hk
      omega
    obtain ⟨j, hj | hj⟩ := Int.even_or_odd' (-k)
    · exact absurd ⟨j, by rw [hL2, hn, ← mul_neg, hj, mul_left_comm, mul_assoc]⟩ hyx
    · exact ⟨j, by rw [hL2, hn, ← mul_neg, hj, mul_add, mul_one, mul_left_comm, mul_assoc]; omega⟩

/-- The classes with a fixed point of the second involution are half as many as its fixed
points. -/
theorem two_mul_card_fixed_classes [Finite Φ] (ha : ∀ φ, a (a φ) = φ) (haf : ∀ φ, a φ ≠ φ)
    (hb : ∀ φ, b (b φ) = φ) :
    2 * Nat.card {q : Quotient (circleSetoid a b) // ∃ x, b x = x ∧ Quotient.mk _ x = q} =
      Nat.card {x // b x = x} := by
  classical
  have := Fintype.ofFinite Φ
  let g : {x // b x = x} →
      {q : Quotient (circleSetoid a b) // ∃ x, b x = x ∧ Quotient.mk _ x = q} :=
    fun x => ⟨Quotient.mk _ x.1, x.1, x.2, rfl⟩
  have := Fintype.ofFinite {q : Quotient (circleSetoid a b) // ∃ x, b x = x ∧ Quotient.mk _ x = q}
  have hfib : ∀ q, (Finset.univ.filter fun x => g x = q).card = 2 := by
    rintro ⟨q, x, hx, rfl⟩
    obtain ⟨y, ⟨hyx, hby, hy⟩, huniq⟩ := existsUnique_other_fixed ha haf hb hx
    refine Finset.card_eq_two.2 ⟨⟨x, hx⟩, ⟨y, hby⟩, fun e => hyx (congrArg Subtype.val e).symm, ?_⟩
    ext ⟨z, hz⟩
    simp only [g, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.mk.injEq, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hzx
      by_cases hzx' : z = x
      · exact Or.inl hzx'
      · exact Or.inr (huniq z ⟨hzx', hz, Setoid.symm' _ (Quotient.exact hzx)⟩)
    · rintro (rfl | rfl)
      · rfl
      · exact Quotient.sound (Setoid.symm' _ hy)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Finset.card_univ (α := {x // b x = x}),
    Finset.card_eq_sum_card_fiberwise (f := g) (t := Finset.univ) fun _ _ => Finset.mem_univ _,
    Finset.sum_congr rfl fun q _ => hfib q, Finset.sum_const, smul_eq_mul, Finset.card_univ,
    mul_comm]

end Ends

/-! ### The double -/

/-- An involution on both copies of the flags. -/
abbrev doublePerm (r : Perm Φ) : Perm (Φ × Bool) :=
  r.prodCongr (Equiv.refl Bool)

/-- Changing the polygon in the double: across the boundary to the other copy. -/
def doubleSwap [DecidableEq Φ] (b : Perm Φ) (hb : ∀ φ, b (b φ) = φ) : Perm (Φ × Bool) :=
  let g : Φ × Bool → Φ × Bool := fun x => if b x.1 = x.1 then (x.1, !x.2) else (b x.1, x.2)
  have hg : Function.Involutive g := fun x => by
    by_cases h : b x.1 = x.1
    · simp [g, h]
    · have h' : b (b x.1) ≠ b x.1 := fun e => h (b.injective e)
      simp only [g, if_neg h, if_neg h', hb]
  hg.toPerm g

/-- The swap, on a flag of a copy. -/
theorem doubleSwap_apply [DecidableEq Φ] (b : Perm Φ) (hb : ∀ φ, b (b φ) = φ) (x : Φ × Bool) :
    doubleSwap b hb x = if b x.1 = x.1 then (x.1, !x.2) else (b x.1, x.2) :=
  rfl

section Double

variable [DecidableEq Φ] {a b : Perm Φ} (hb : ∀ φ, b (b φ) = φ)

/-- Two flags of the copies are joined exactly when their flags are and, unless their class
reaches the boundary, their copies agree. -/
theorem circleSetoid_double_iff (φ ψ : Φ) (s t : Bool) :
    circleSetoid (doublePerm a) (doubleSwap b hb) (φ, s) (ψ, t) ↔
      circleSetoid a b φ ψ ∧ ((∃ x, b x = x ∧ circleSetoid a b φ x) ∨ s = t) := by
  have fwd : ∀ {φ ψ : Φ} {s t : Bool},
      circleSetoid (doublePerm a) (doubleSwap b hb) (φ, s) (ψ, t) →
        circleSetoid a b φ ψ ∧ ((∃ x, b x = x ∧ circleSetoid a b φ x) ∨ s = t) := by
    intro φ ψ s t h
    let T : Setoid (Φ × Bool) :=
      { r := fun u v => circleSetoid a b u.1 v.1 ∧
          ((∃ x, b x = x ∧ circleSetoid a b u.1 x) ∨ u.2 = v.2)
        iseqv :=
          { refl := fun u => ⟨Setoid.refl' _ _, Or.inr rfl⟩
            symm := by
              rintro u v ⟨h, ⟨x, hx, hux⟩ | e⟩
              · exact ⟨Setoid.symm' _ h, Or.inl ⟨x, hx, Setoid.trans' _ (Setoid.symm' _ h) hux⟩⟩
              · exact ⟨Setoid.symm' _ h, Or.inr e.symm⟩
            trans := by
              rintro u v w ⟨h, ⟨x, hx, hux⟩ | e⟩ ⟨h', h''⟩
              · exact ⟨Setoid.trans' _ h h', Or.inl ⟨x, hx, hux⟩⟩
              · refine ⟨Setoid.trans' _ h h', ?_⟩
                rcases h'' with ⟨x, hx, hvx⟩ | e'
                · exact Or.inl ⟨x, hx, Setoid.trans' _ h hvx⟩
                · exact Or.inr (e.trans e') } }
    refine (circleSetoid_le (r := T) (fun u => ?_) fun u => ?_) h
    · exact ⟨circleSetoid_left a b u.1, Or.inr rfl⟩
    · rw [doubleSwap_apply]
      by_cases hu : b u.1 = u.1
      · rw [if_pos hu]
        exact ⟨Setoid.refl' _ _, Or.inl ⟨u.1, hu, Setoid.refl' _ _⟩⟩
      · rw [if_neg hu]
        exact ⟨circleSetoid_right a b u.1, Or.inr rfl⟩
  constructor
  · exact fwd
  · rintro ⟨h, hor⟩
    set D := circleSetoid (doublePerm a) (doubleSwap b hb)
    have lift : ∀ {u v}, circleSetoid a b u v →
        (∀ i, ∃ j, D (u, i) (v, j)) ∧ ∀ j, ∃ i, D (u, i) (v, j) := by
      intro u v huv
      induction huv with
      | rel u v huv =>
        rcases huv with rfl | rfl
        · exact ⟨fun i => ⟨i, circleSetoid_left (doublePerm a) (doubleSwap b hb) (u, i)⟩,
            fun i => ⟨i, circleSetoid_left (doublePerm a) (doubleSwap b hb) (u, i)⟩⟩
        · by_cases hu : b u = u
          · rw [hu]
            exact ⟨fun i => ⟨i, Setoid.refl' _ _⟩, fun i => ⟨i, Setoid.refl' _ _⟩⟩
          · have := fun i => circleSetoid_right (doublePerm a) (doubleSwap b hb) (u, i)
            simp only [doubleSwap_apply, if_neg hu] at this
            exact ⟨fun i => ⟨i, this i⟩, fun i => ⟨i, this i⟩⟩
      | refl u => exact ⟨fun i => ⟨i, Setoid.refl' _ _⟩, fun i => ⟨i, Setoid.refl' _ _⟩⟩
      | symm u v _ ih =>
        exact ⟨fun i => (ih.2 i).imp fun _ h => Setoid.symm' _ h,
          fun i => (ih.1 i).imp fun _ h => Setoid.symm' _ h⟩
      | trans u v w _ _ ih ih' =>
        refine ⟨fun i => ?_, fun i => ?_⟩
        · obtain ⟨j, hj⟩ := ih.1 i
          exact (ih'.1 j).imp fun _ h => Setoid.trans' _ hj h
        · obtain ⟨j, hj⟩ := ih'.2 i
          exact (ih.2 j).imp fun _ h => Setoid.trans' _ h hj
    by_cases hB : ∃ x, b x = x ∧ circleSetoid a b φ x
    · obtain ⟨x, hx, hφx⟩ := hB
      have hswap : ∀ i, D (x, i) (x, false) := by
        intro i
        cases i
        · exact Setoid.refl' _ _
        · have := circleSetoid_right (doublePerm a) (doubleSwap b hb) (x, true)
          rwa [doubleSwap_apply, if_pos hx] at this
      obtain ⟨i, hi⟩ := (lift hφx).1 s
      obtain ⟨j, hj⟩ := (lift (Setoid.trans' _ (Setoid.symm' _ h) hφx)).1 t
      exact Setoid.trans' _ (Setoid.trans' _ hi (hswap i))
        (Setoid.symm' _ (Setoid.trans' _ hj (hswap j)))
    · obtain rfl := hor.resolve_left hB
      obtain ⟨j, hj⟩ := (lift h).1 s
      have : s = j := (fwd hj).2.resolve_left hB
      exact this ▸ hj

/-- The classes in the double: two over each class off the boundary, one over the others. -/
theorem numCircles_double_add [Finite Φ] (ha : ∀ φ, a (a φ) = φ) (haf : ∀ φ, a φ ≠ φ) :
    2 * numCircles (doublePerm a) (doubleSwap b hb) + Nat.card {x // b x = x} =
      4 * numCircles a b := by
  classical
  let Q := Quotient (circleSetoid a b)
  let F := {q : Q // ∃ x, b x = x ∧ Quotient.mk _ x = q}
  let D := Quotient (circleSetoid (doublePerm a) (doubleSwap b hb))
  let f : D ⊕ F → Q × Bool := Sum.elim
    (Quotient.lift (fun u => (Quotient.mk (circleSetoid a b) u.1,
        if ∃ x, b x = x ∧ circleSetoid a b u.1 x then false else u.2)) (by
      rintro ⟨φ, s⟩ ⟨ψ, t⟩ h
      obtain ⟨h₁, h₂⟩ := (circleSetoid_double_iff hb φ ψ s t).1 h
      refine Prod.ext (Quotient.sound h₁) ?_
      rcases h₂ with ⟨x, hx, hφx⟩ | rfl
      · have h' : ∃ x, b x = x ∧ circleSetoid a b ψ x :=
          ⟨x, hx, Setoid.trans' _ (Setoid.symm' _ h₁) hφx⟩
        have h'' : ∃ x, b x = x ∧ circleSetoid a b φ x := ⟨x, hx, hφx⟩
        simp [h', h'']
      · have : (∃ x, b x = x ∧ circleSetoid a b φ x) ↔ ∃ x, b x = x ∧ circleSetoid a b ψ x :=
          ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, Setoid.trans' _ (Setoid.symm' _ h₁) h⟩,
            fun ⟨x, hx, h⟩ => ⟨x, hx, Setoid.trans' _ h₁ h⟩⟩
        simp [this]))
    fun q => (q.1, true)
  have hbij : Function.Bijective f := by
    constructor
    · rintro (u | ⟨q, hq⟩) (v | ⟨q', hq'⟩) e
      · obtain ⟨⟨φ, s⟩, rfl⟩ := Quotient.exists_rep u
        obtain ⟨⟨ψ, t⟩, rfl⟩ := Quotient.exists_rep v
        simp only [f, Sum.elim_inl, Quotient.lift_mk, Prod.mk.injEq] at e
        have h₁ := Quotient.exact e.1
        refine congrArg Sum.inl (Quotient.sound ((circleSetoid_double_iff hb φ ψ s t).2 ⟨h₁, ?_⟩))
        by_cases hφ : ∃ x, b x = x ∧ circleSetoid a b φ x
        · exact Or.inl hφ
        · have hψ : ¬∃ x, b x = x ∧ circleSetoid a b ψ x := fun ⟨x, hx, h⟩ =>
            hφ ⟨x, hx, Setoid.trans' _ h₁ h⟩
          rw [if_neg hφ, if_neg hψ] at e
          exact Or.inr e.2
      · obtain ⟨⟨φ, s⟩, rfl⟩ := Quotient.exists_rep u
        simp only [f, Sum.elim_inl, Sum.elim_inr, Quotient.lift_mk, Prod.mk.injEq] at e
        obtain ⟨x, hx, rfl⟩ := hq'
        rw [if_pos ⟨x, hx, Quotient.exact e.1⟩] at e
        exact absurd e.2 Bool.false_ne_true
      · obtain ⟨⟨φ, s⟩, rfl⟩ := Quotient.exists_rep v
        simp only [f, Sum.elim_inl, Sum.elim_inr, Quotient.lift_mk, Prod.mk.injEq] at e
        obtain ⟨x, hx, rfl⟩ := hq
        rw [if_pos ⟨x, hx, Setoid.symm' _ (Quotient.exact e.1)⟩] at e
        exact absurd e.2.symm Bool.false_ne_true
      · simp only [f, Sum.elim_inr, Prod.mk.injEq] at e
        exact congrArg Sum.inr (Subtype.ext e.1)
    · rintro ⟨q, s⟩
      obtain ⟨φ, rfl⟩ := Quotient.exists_rep q
      by_cases hφ : ∃ x, b x = x ∧ circleSetoid a b φ x
      · obtain ⟨x, hx, hφx⟩ := hφ
        cases s
        · exact ⟨Sum.inl (Quotient.mk _ (φ, false)), by simp [f]⟩
        · exact ⟨Sum.inr ⟨_, x, hx, Quotient.sound (Setoid.symm' _ hφx)⟩, by simp [f]⟩
      · refine ⟨Sum.inl (Quotient.mk _ (φ, s)), ?_⟩
        simp only [f, Sum.elim_inl, Quotient.lift_mk, if_neg hφ]
  have h := Nat.card_eq_of_bijective f hbij
  have hF := two_mul_card_fixed_classes ha haf hb
  rw [Nat.card_sum, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at h
  change 2 * Nat.card D + _ = 4 * Nat.card Q
  change 2 * Nat.card F = _ at hF
  omega

end Double

namespace IsBorderedSurface

variable {r₀ r₁ r₂ : Perm Φ}

/-- A side in the boundary stays there at its other end. -/
theorem fixed_apply₀ (h : IsBorderedSurface r₀ r₁ r₂) {φ : Φ} (hφ : r₂ φ = φ) :
    r₂ (r₀ φ) = r₀ φ := by
  rw [← h.comm, hφ]

/-- The two copies glued along the boundary are a closed surface. -/
theorem isFlagSurface_double [DecidableEq Φ] (h : IsBorderedSurface r₀ r₁ r₂) :
    IsFlagSurface (doublePerm r₀) (doublePerm r₁) (doubleSwap r₂ h.invol₂) where
  invol₀ u := Prod.ext (h.invol₀ u.1) rfl
  invol₁ u := Prod.ext (h.invol₁ u.1) rfl
  invol₂ u := by
    rw [doubleSwap_apply, doubleSwap_apply]
    by_cases hu : r₂ u.1 = u.1
    · simp [hu]
    · simp only [if_neg hu, h.invol₂, if_neg (Ne.symm hu)]
  ne₀ u e := h.ne₀ u.1 (congrArg Prod.fst e)
  ne₁ u e := h.ne₁ u.1 (congrArg Prod.fst e)
  ne₂ u e := by
    rw [doubleSwap_apply] at e
    by_cases hu : r₂ u.1 = u.1
    · simp [hu, Prod.ext_iff] at e
    · rw [if_neg hu] at e
      exact hu (congrArg Prod.fst e)
  comm u := by
    rw [doubleSwap_apply, doubleSwap_apply]
    by_cases hu : r₂ u.1 = u.1
    · simp [hu, h.fixed_apply₀ hu]
    · have h' : r₂ (r₀ u.1) ≠ r₀ u.1 := by
        rw [← h.comm]
        exact fun e => hu (r₀.injective e)
      simp [hu, h', h.comm]
  ne₀₂ u e := by
    rw [doubleSwap_apply] at e
    by_cases hu : r₂ u.1 = u.1
    · rw [if_pos hu] at e
      exact h.ne₀ u.1 (congrArg Prod.fst e)
    · rw [if_neg hu] at e
      exact h.ne₀₂ u.1 (congrArg Prod.fst e)

/-- The double has twice the Euler characteristic. -/
theorem eulerChar_double [Finite Φ] [DecidableEq Φ] (h : IsBorderedSurface r₀ r₁ r₂) :
    eulerChar (doublePerm r₀) (doublePerm r₁) (doubleSwap r₂ h.invol₂) =
      2 * eulerChar r₀ r₁ r₂ := by
  have h₁ := numCircles_double_add (a := r₁) h.invol₂ h.invol₁ h.ne₁
  have h₀ := numCircles_double_add (a := r₀) h.invol₂ h.invol₀ h.ne₀
  have hpol : numCircles (doublePerm r₀) (doublePerm r₁) = 2 * numCircles r₀ r₁ := by
    rw [numCircles, numCircles, mul_comm, ← Fintype.card_bool, ← Nat.card_eq_fintype_card,
      ← Nat.card_prod]
    refine Nat.card_congr
      { toFun := Quotient.lift (fun u => (Quotient.mk _ u.1, u.2)) fun u v huv => ?_
        invFun := fun q => Quotient.map' (fun φ => (φ, q.2))
          (fun φ ψ hφψ => circleSetoid_le (r := (circleSetoid _ _).comap fun φ => (φ, q.2))
            (fun φ => circleSetoid_left (doublePerm r₀) (doublePerm r₁) (φ, q.2))
            (fun φ => circleSetoid_right (doublePerm r₀) (doublePerm r₁) (φ, q.2)) hφψ) q.1
        left_inv := fun q => by obtain ⟨u, rfl⟩ := Quotient.exists_rep q; rfl
        right_inv := fun q => by
          obtain ⟨q, s⟩ := q
          obtain ⟨u, rfl⟩ := Quotient.exists_rep q
          rfl }
    exact circleSetoid_le (α := doublePerm r₀) (τ := doublePerm r₁)
      (r := Setoid.ker fun u : Φ × Bool =>
        (Quotient.mk (circleSetoid r₀ r₁) u.1, u.2))
      (fun u => Prod.ext (Quotient.sound (circleSetoid_left r₀ r₁ u.1)) rfl)
      (fun u => Prod.ext (Quotient.sound (circleSetoid_right r₀ r₁ u.1)) rfl) huv
  simp only [eulerChar, hpol]
  omega

/-- The double of a connected surface with boundary is connected. -/
theorem isConnected_double [DecidableEq Φ] (h : IsBorderedSurface r₀ r₁ r₂)
    (hc : IsConnected r₀ r₁ r₂) {φ₀ : Φ} (hφ₀ : r₂ φ₀ = φ₀) :
    IsConnected (doublePerm r₀) (doublePerm r₁) (doubleSwap r₂ h.invol₂) := by
  set S := flagSetoid (doublePerm r₀) (doublePerm r₁) (doubleSwap r₂ h.invol₂)
  have hswap : S (φ₀, false) (φ₀, true) := by
    have := flagSetoid_apply₂ (doublePerm r₀) (doublePerm r₁) (doubleSwap r₂ h.invol₂) (φ₀, false)
    rwa [doubleSwap_apply, if_pos hφ₀] at this
  have hsame : ∀ s, flagSetoid r₀ r₁ r₂ ≤ S.comap fun φ => (φ, s) := fun s => by
    refine flagSetoid_le (fun φ => flagSetoid_apply₀ _ _ _ (φ, s))
      (fun φ => flagSetoid_apply₁ _ _ _ (φ, s)) fun φ => ?_
    by_cases hφ : r₂ φ = φ
    · rw [hφ]
    · have := flagSetoid_apply₂ (doublePerm r₀) (doublePerm r₁) (doubleSwap r₂ h.invol₂) (φ, s)
      rwa [doubleSwap_apply, if_neg hφ] at this
  have hall : ∀ u : Φ × Bool, S (φ₀, false) u := by
    rintro ⟨φ, _ | _⟩
    · exact hsame false (hc φ₀ φ)
    · exact Setoid.trans' _ hswap (hsame true (hc φ₀ φ))
  exact fun u v => Setoid.trans' _ (Setoid.symm' _ (hall u)) (hall v)

/-- **A connected surface with boundary has Euler characteristic at most one.** -/
theorem eulerChar_le_one [Finite Φ] (h : IsBorderedSurface r₀ r₁ r₂) (hc : IsConnected r₀ r₁ r₂)
    {φ₀ : Φ} (hφ₀ : r₂ φ₀ = φ₀) : eulerChar r₀ r₁ r₂ ≤ 1 := by
  classical
  have := h.isFlagSurface_double.eulerChar_le_two (h.isConnected_double hc hφ₀)
  rw [h.eulerChar_double] at this
  omega

end IsBorderedSurface

/-- The flags in the boundary that one boundary circle joins: two ends of a side, and two flags of
one point. -/
def boundarySetoid (r₀ r₁ r₂ : Perm Φ) : Setoid Φ :=
  Relation.EqvGen.setoid fun φ ψ =>
    r₂ φ = φ ∧ r₂ ψ = ψ ∧ (ψ = r₀ φ ∨ circleSetoid r₁ r₂ φ ψ)

/-- **A disc has one boundary circle.** In a connected surface of Euler characteristic one all
flags in the boundary lie on one circle. -/
theorem IsBorderedSurface.boundarySetoid_of_eulerChar_eq_one [Finite Φ] {r₀ r₁ r₂ : Perm Φ}
    (h : IsBorderedSurface r₀ r₁ r₂) (hc : IsConnected r₀ r₁ r₂)
    (hχ : eulerChar r₀ r₁ r₂ = 1) {φ₀ ψ₀ : Φ} (hφ₀ : r₂ φ₀ = φ₀) (hψ₀ : r₂ ψ₀ = ψ₀) :
    boundarySetoid r₀ r₁ r₂ φ₀ ψ₀ := by
  classical
  by_contra hne
  set B := boundarySetoid r₀ r₁ r₂
  set d₀ := doublePerm r₀
  set d₁ := doublePerm r₁
  set d₂ := doubleSwap r₂ h.invol₂
  have hD := h.isFlagSurface_double
  have hdual : IsFlagSurface d₂ d₁ d₀ :=
    ⟨hD.invol₂, hD.invol₁, hD.invol₀, hD.ne₂, hD.ne₁, hD.ne₀, fun u => (hD.comm u).symm,
      fun u e => hD.ne₀₂ u e.symm⟩
  have hχ2 : eulerChar d₂ d₁ d₀ = 2 := by
    have := h.eulerChar_double
    rw [hχ] at this
    change eulerChar d₀ d₁ d₂ = _ at this
    simp only [eulerChar, Contraction.numCircles_comm d₁ d₀, Contraction.numCircles_comm d₂ d₀,
      Contraction.numCircles_comm d₂ d₁] at this ⊢
    omega
  have hconn : IsConnected d₂ d₁ d₀ := fun u v =>
    flagSetoid_le (flagSetoid_apply₂ d₂ d₁ d₀) (flagSetoid_apply₁ d₂ d₁ d₀)
      (flagSetoid_apply₀ d₂ d₁ d₀) (h.isConnected_double hc hφ₀ u v)
  let P : Φ × Bool → ZMod 2 := fun u =>
    if u.2 = true ∧ ∃ x, r₂ x = x ∧ B φ₀ x ∧ circleSetoid r₁ r₂ u.1 x then 1 else 0
  let c : Φ × Bool → ZMod 2 := fun u => P (d₂ u) - P u
  have hP₁ : ∀ u, P (d₁ u) = P u := fun u => by
    have : ∀ x, circleSetoid r₁ r₂ (r₁ u.1) x ↔ circleSetoid r₁ r₂ u.1 x := fun x =>
      ⟨Setoid.trans' _ (circleSetoid_left r₁ r₂ u.1),
        Setoid.trans' _ (Setoid.symm' _ (circleSetoid_left r₁ r₂ u.1))⟩
    simp [P, d₁, this]
  have hclosed : IsClosed d₂ d₁ c := isClosed_of_exists hP₁ fun _ => rfl
  have hval : ∀ u, c u = if r₂ u.1 = u.1 ∧ B φ₀ u.1 then 1 else 0 := fun u => by
    have hsame : ∀ x, circleSetoid r₁ r₂ (r₂ u.1) x ↔ circleSetoid r₁ r₂ u.1 x := fun x =>
      ⟨Setoid.trans' _ (circleSetoid_right r₁ r₂ u.1),
        Setoid.trans' _ (Setoid.symm' _ (circleSetoid_right r₁ r₂ u.1))⟩
    simp only [c, P, d₂, doubleSwap_apply]
    by_cases hu : r₂ u.1 = u.1
    · have hiff : (∃ x, r₂ x = x ∧ B φ₀ x ∧ circleSetoid r₁ r₂ u.1 x) ↔ B φ₀ u.1 :=
        ⟨fun ⟨x, hx, hBx, hux⟩ => Setoid.trans' _ hBx
            (Relation.EqvGen.rel _ _ ⟨hx, hu, Or.inr (Setoid.symm' _ hux)⟩),
          fun hB => ⟨u.1, hu, hB, Setoid.refl' _ _⟩⟩
      rw [if_pos hu]
      simp only [hiff, hu, true_and]
      obtain ⟨φ, _ | _⟩ := u <;> by_cases hB : B φ₀ φ <;> simp [hB]
    · simp [hu, hsame]
  have hcochain : IsCochain d₂ d₀ c := by
    refine ⟨fun u => ?_, fun u => ?_⟩
    · simp only [c, d₂, hD.invol₂]
      abel
    · simp only [hval, d₀, doublePerm, Equiv.prodCongr_apply, Prod.map_fst]
      congr 1
      refine propext ⟨fun ⟨hu, hB⟩ => ?_, fun ⟨hu, hB⟩ => ?_⟩
      · have hu' := h.fixed_apply₀ hu
        rw [h.invol₀] at hu'
        exact ⟨hu', Setoid.trans' _ hB
          (Relation.EqvGen.rel _ _ ⟨hu, hu', Or.inl (h.invol₀ _).symm⟩)⟩
      · exact ⟨h.fixed_apply₀ hu, Setoid.trans' _ hB
          (Relation.EqvGen.rel _ _ ⟨hu, h.fixed_apply₀ hu, Or.inl rfl⟩)⟩
  obtain ⟨Q, hQ₁, hQ₀, hQ⟩ := isExact_of_eulerChar_eq_two hdual hconn hcochain hclosed hχ2
  have hconst : ∀ s φ, Q (φ₀, s) = Q (φ, s) := fun s φ => by
    refine flagSetoid_le (r := Setoid.ker fun φ => Q (φ, s)) (fun φ => (hQ₀ (φ, s)).symm)
      (fun φ => (hQ₁ (φ, s)).symm) (fun φ => ?_) (hc φ₀ φ)
    by_cases hφ : r₂ φ = φ
    · rw [hφ]
    · have := hQ (φ, s)
      rw [hval, if_neg fun e => hφ e.1] at this
      simp only [d₂, doubleSwap_apply, if_neg hφ] at this
      exact (sub_eq_zero.1 this.symm).symm
  have h1 := hQ (φ₀, false)
  have h2 := hQ (ψ₀, false)
  rw [hval] at h1 h2
  rw [if_pos ⟨hφ₀, Setoid.refl' _ _⟩] at h1
  rw [if_neg fun e => hne e.2] at h2
  simp only [d₂, doubleSwap_apply, if_pos hφ₀, if_pos hψ₀, Bool.not_false] at h1 h2
  rw [← hconst false ψ₀, ← hconst true ψ₀, ← h1] at h2
  exact one_ne_zero h2.symm

end NormalSurfaces.Knottedness
