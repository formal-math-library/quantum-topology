/-
Loops round boundary circles and bands between two of them.
-/
import Canon.Lemmas.StableMappingClass.Chord.Crossing
import Canon.Lemmas.StableMappingClass.Chord.RegionSurface
import Canon.Lemmas.StableMappingClass.ArcComplex.Surgery
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Push

/-!
# Loops from boundary circles

On a chord surface the successors of a point return to its orbit: this is its boundary circle.  A
loop at a point follows its circle if that has another marked point, and otherwise runs along a
chord to another circle, round it and back.  The loop is essential unless the surface is an annulus
with one point on the circle of the point.

## Main definitions

* `IsCycle`: one period of successors.
* `IsAnnulus`: a chord between two circles whose translates cut the surface into one strip.

## Main results

* `exists_loop_or_isAnnulus`: on a surface with nontrivial group each point has an essential simple
  loop unless the surface is an annulus.
-/

namespace StableMappingClass.Chord

variable {π P : Type*} [Group π] [MulAction π P] [LinearOrder P]
variable {H : Subgroup π} {Q : Set P} {x y z : P}

/-- The successor of a translate is the translate of the successor. -/
theorem IsNext.smul (hA : IsActing H Q) (h : IsNext Q x y) {g : π} (hg : g ∈ H) :
    IsNext Q (g • x) (g • y) := by
  refine ⟨hA.smul_mem g hg x h.1, hA.smul_mem g hg y h.2.1,
    fun e => h.2.2.1 ((smul_left_cancel_iff g).mp e), fun w hw hb => ?_⟩
  have hk := H.inv_mem hg
  have := hA.between_smul _ hk _ (hA.smul_mem g hg x h.1) w hw _ (hA.smul_mem g hg y h.2.1) hb
  rw [inv_smul_smul, inv_smul_smul] at this
  exact h.2.2.2 _ (hA.smul_mem _ hk w hw) this

/-- One period of the successors `f n` of a point: `f m = δ • f 0`, the first return to the
orbit. -/
structure IsCycle (H : Subgroup π) (Q : Set P) (f : ℕ → P) (m : ℕ) (δ : π) : Prop where
  /-- The sequence runs along successors. -/
  isNext : ∀ n, IsNext Q (f n) (f (n + 1))
  /-- The period is positive. -/
  pos : 0 < m
  /-- The first return is by an element of the group. -/
  mem : δ ∈ H
  /-- The period carries the start to its translate. -/
  return_eq : f m = δ • f 0
  /-- Nothing earlier returns. -/
  minimal : ∀ n, 0 < n → n < m → ∀ g ∈ H, f n ≠ g • f 0

/-- Every point starts a cycle of successors, unless it is alone. -/
theorem exists_isCycle (hQ : IsSurface H Q) (hx : x ∈ Q) {w : P} (hw : w ∈ Q) (hwx : w ≠ x) :
    ∃ f m δ, IsCycle H Q f m δ ∧ f 0 = x := by
  classical
  obtain ⟨E, hE⟩ := hQ.exists_polygonal
  have hnext : ∀ u : Q, ∃ v : Q, IsNext Q u.1 v.1 := by
    intro u
    have ⟨z, hz, hzu⟩ : ∃ z ∈ Q, z ≠ u.1 := by
      by_cases h : u.1 = x
      exacts [⟨w, hw, h ▸ hwx⟩, ⟨x, hx, Ne.symm h⟩]
    obtain ⟨v, hv, -⟩ := hE.exists_next u.1 u.2 z hz hzu
    exact ⟨⟨v, hv.2.1⟩, hv⟩
  choose s hs using hnext
  let f : ℕ → P := fun n => (s^[n] ⟨x, hx⟩).1
  have hf : ∀ n, IsNext Q (f n) (f (n + 1)) := fun n => by
    simp only [f, Function.iterate_succ_apply']
    exact hs _
  obtain ⟨F, hF⟩ := hQ.finite_orbits
  choose g hg v hv hgv using fun n : ℕ => hF (f n) (hf n).1
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (⟨v n, hv n⟩ : F))
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm he.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  have hk : g (i + n + 1) * (g i)⁻¹ ∈ H := H.mul_mem (hg _) (H.inv_mem (hg i))
  have hret : f (i + n + 1) = (g (i + n + 1) * (g i)⁻¹) • f i := by
    rw [mul_smul, inv_smul_eq_iff.mpr (hgv i).symm,
      show v i = v (i + n + 1) from congrArg Subtype.val he, hgv]
  have hex : ∃ m, 0 < m ∧ ∃ k ∈ H, f m = k • f 0 := by
    refine ⟨n + 1, Nat.succ_pos n, _, hk, ?_⟩
    clear hij he hlt
    generalize g (i + n + 1) * (g i)⁻¹ = k at hk hret
    induction i with
    | zero => simpa using hret
    | succ i ih =>
      refine ih (IsNext.left_unique (hf _) ?_)
      rw [show i + n + 1 + 1 = i + 1 + n + 1 by omega, hret]
      exact (hf i).smul hQ.toIsActing hk
  obtain ⟨hpos, δ, hδ, hret⟩ := Nat.find_spec hex
  exact ⟨f, Nat.find hex, δ, ⟨hf, hpos, hδ, hret,
    fun n hn hlt g hg he => Nat.find_min hex hlt ⟨hn, g, hg, he⟩⟩, rfl⟩

namespace IsCycle

variable {f : ℕ → P} {m : ℕ} {δ : π}

/-- Only the ends of a period are translates of its start. -/
theorem eq_of_smul (h : IsCycle H Q f m δ) (hA : IsActing H Q) {n : ℕ} (hn : n ≤ m) {g : π}
    (hg : g ∈ H) (he : f n = g • f 0) : n = 0 ∧ g = 1 ∨ n = m ∧ g = δ := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact .inl ⟨rfl, (hA.eq_one_of_smul_eq g hg _ (h.isNext 0).1 he.symm)⟩
  rcases hn.lt_or_eq with hlt | rfl
  · exact absurd he (h.minimal n hpos hlt g hg)
  · exact .inr ⟨rfl, hA.eq_of_smul_eq hg h.mem (h.isNext 0).1 (he.symm.trans h.return_eq)⟩

/-- A point between the start and a later successor is a successor in between. -/
theorem eq_of_between (h : IsCycle H Q f m δ) {n : ℕ} {w : P} (hw : w ∈ Q)
    (hb : Between (f 0) w (f n)) : ∃ i, 0 < i ∧ i < n ∧ w = f i := by
  induction n with
  | zero => exact absurd rfl hb.ne_outer
  | succ n ih =>
    rcases eq_or_ne w (f n) with e | e
    · refine ⟨n, Nat.pos_of_ne_zero fun h0 => ?_, n.lt_succ_self, e⟩
      exact hb.ne_left (by rw [e, h0])
    rcases eq_or_ne (f n) (f 0) with e0 | e0
    · exact absurd hb (by rw [← e0]; exact (h.isNext n).2.2.2 w hw)
    obtain ⟨i, hi, hin, he⟩ := ih (by
      have h1 := (h.isNext n).2.2.2 w hw
      have h2 := (h.isNext n).2.2.2 (f 0) (h.isNext 0).1
      have h3 := (h.isNext n).2.2.1
      grind [Between])
    exact ⟨i, hi, hin.trans n.lt_succ_self, he⟩

end IsCycle

/-- A chord between two circles, one with a single point, whose translates cut the surface into
one strip. -/
structure IsAnnulus (H : Subgroup π) (Q : Set P) (x : P) (f : ℕ → P) (k : ℕ) (δ : π) :
    Prop where
  /-- The point is followed by its translate. -/
  next_x : IsNext Q x (δ • x)
  /-- The other circle is carried by the inverse. -/
  cycle : IsCycle H Q f k δ⁻¹
  /-- The chord between the circles is essential. -/
  arc : IsEssential Q s(x, f 0)
  /-- The chord between the circles is simple. -/
  simple : ∀ g ∈ H, ¬Linked x (f 0) (g • x) (g • f 0)
  /-- The circles are different. -/
  ne : ∀ g ∈ H, f 0 ≠ g • x
  /-- The two circles hold all points. -/
  cover : ∀ w ∈ Q, (∃ g ∈ H, w = g • x) ∨ ∃ g ∈ H, ∃ i, i < k ∧ w = g • f i

/-- Steps that cross neither `uv` nor pass through its ends join points on one side of it. -/
theorem not_linked_of_path {u v : P} (p : ℕ → P) {n : ℕ}
    (hstep : ∀ i < n, ¬Linked u v (p i) (p (i + 1)))
    (hint : ∀ i, 0 < i → i < n → p i ≠ u ∧ p i ≠ v) : ¬Linked u v (p 0) (p n) := by
  induction n with
  | zero => grind [Linked, Between]
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact hstep 0 Nat.one_pos
    have h1 := ih (fun i hi => hstep i (by omega)) fun i h0 hi => hint i h0 (by omega)
    have h2 := hstep n n.lt_succ_self
    obtain ⟨h3, h4⟩ := hint n hn n.lt_succ_self
    grind [Linked, Between]

namespace IsCycle

variable {f : ℕ → P} {m : ℕ} {δ : π}

/-- On a surface with nontrivial group a period does not close up. -/
theorem ne_one (h : IsCycle H Q f m δ) (hA : IsActing H Q) (hH : H ≠ ⊥) : δ ≠ 1 := by
  rintro rfl
  have hfm : f m = f 0 := by simpa using h.return_eq
  have hall : Q ⊆ f '' Set.Iic m := by
    intro w hw
    by_contra hnot
    have hne : ∀ i ≤ m, w ≠ f i := fun i hi e => hnot ⟨i, hi, e.symm⟩
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := h.pos; omega⟩
    have hne0 : f k ≠ f 0 := fun e => (h.isNext k).2.2.1 (e.trans hfm.symm)
    rcases between_total (hne 0 (Nat.zero_le _)).symm (hne k (Nat.le_succ k)) hne0.symm with b | b
    · obtain ⟨i, -, hi, e⟩ := h.eq_of_between hw b
      exact hne i (by omega) e
    · exact (h.isNext k).2.2.2 w hw (hfm.symm ▸ b)
  have hfin : Q.Finite := ((Set.finite_Iic m).image f).subset hall
  apply hH
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  by_contra hg1
  have := hfin.to_subtype
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun n : ℕ => (⟨g ^ n • f 0, hA.smul_mem _ (H.pow_mem hg n) _ (h.isNext 0).1⟩ : Q))
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm he.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  have := hA.eq_of_smul_eq (H.pow_mem hg _) (H.pow_mem hg _) (h.isNext 0).1
      (congrArg Subtype.val he)
  refine hg1 (hA.eq_one_of_pow_eq_one g hg (n + 1) (Nat.succ_ne_zero n) ?_)
  rw [add_assoc, pow_add] at this
  exact left_eq_mul.mp this

end IsCycle

/-- A family of intervals that shrinks round `w` from both ends. -/
theorem between_of_steps {X Z : ℕ → P} {w : P} (hX : ∀ n, ¬Between (X n) w (X (n + 1)))
    (hZ : ∀ n, ¬Between (Z (n + 1)) w (Z n)) (hXne : ∀ n, X n ≠ X (n + 1))
    (hZne : ∀ n, Z n ≠ Z (n + 1)) (hwX : ∀ n, w ≠ X n) (hwZ : ∀ n, w ≠ Z n)
    (h0 : Between (X 0) w (Z 0)) (n : ℕ) :
    Between (X (n + 1)) w (Z (n + 1)) ∧ Linked (X 0) w (X (n + 1)) (Z (n + 1)) := by
  have key : ∀ n, Between (X n) w (Z n) ∧ Between (X n) (X (n + 1)) w ∧
      Between w (Z (n + 1)) (Z n) := by
    intro n
    induction n with
    | zero =>
      have := hX 0; have := hZ 0; have := hXne 0; have := hZne 0
      have := hwX 1; have := hwZ 1
      exact ⟨h0, by grind [Between], by grind [Between]⟩
    | succ n ih =>
      have := hX (n + 1); have := hZ (n + 1); have := hXne (n + 1); have := hZne (n + 1)
      have := hwX (n + 2); have := hwZ (n + 2)
      obtain ⟨h1, h2, h3⟩ := ih
      have h : Between (X (n + 1)) w (Z (n + 1)) := by grind [Between]
      exact ⟨h, by grind [Between], by grind [Between]⟩
  have far : ∀ n, Between (X 0) (X (n + 1)) w ∧ Between w (Z (n + 1)) (Z 0) := by
    intro n
    induction n with
    | zero => exact ⟨(key 0).2.1, (key 0).2.2⟩
    | succ n ih =>
      have := (key (n + 1)).2.1
      have := (key (n + 1)).2.2
      obtain ⟨h1, h2⟩ := ih
      constructor <;> grind [Between]
  refine ⟨(key (n + 1)).1, ?_⟩
  obtain ⟨h1, h2⟩ := far n
  exact .inl ⟨h1, by grind [Between]⟩

/-- The strip between two circles with inverse periods holds every point. -/
theorem cover_of_band (hQ : IsSurface H Q) {f : ℕ → P} {k : ℕ} {δ : π} {w : P}
    (hx : IsNext Q x (δ • x)) (hf : IsCycle H Q f k δ⁻¹)
    (hw : w ∈ Q) (hwx : ∀ n : ℤ, w ≠ δ ^ n • x) : ∃ n : ℤ, ∃ i, i < k ∧ w = δ ^ n • f i := by
  by_contra hcon
  push Not at hcon
  have hA := hQ.toIsActing
  have hδ : δ ∈ H := by simpa using H.inv_mem hf.mem
  have hwf : ∀ (n : ℤ) (i : ℕ), i ≤ k → w ≠ δ ^ n • f i := by
    intro n i hi
    rcases hi.lt_or_eq with h | rfl
    · exact hcon n i h
    · rw [hf.return_eq, ← mul_smul, show δ ^ n * δ⁻¹ = δ ^ (n - 1) by
        rw [zpow_sub, zpow_one]]
      exact hcon _ 0 hf.pos
  have hxQ := hx.1
  have hzQ := (hf.isNext 0).1
  have hδ1 : δ ≠ 1 := fun e => hx.2.2.1 (by rw [e, one_smul])
  have hpow := fun n : ℤ => H.zpow_mem hδ n
  -- the intervals between consecutive translates contain no `w`
  have hXgap : ∀ n : ℤ, ¬Between (δ ^ n • x) w (δ ^ (n + 1) • x) := fun n hb => by
    have := (hx.smul hA (hpow n)).2.2.2 w hw
    rw [← mul_smul, ← zpow_add_one] at this
    exact this hb
  have hZgap : ∀ n : ℤ, ¬Between (δ ^ (n + 1) • f 0) w (δ ^ n • f 0) := fun n hb => by
    have hk := hpow (n + 1)
    have := hA.between_smul _ (H.inv_mem hk) _ (hA.smul_mem _ hk _ hzQ) w hw _
      (hA.smul_mem _ (hpow n) _ hzQ) hb
    rw [inv_smul_smul, ← mul_smul (δ ^ (n + 1))⁻¹, show (δ ^ (n + 1))⁻¹ * δ ^ n = δ⁻¹ by
      rw [← zpow_neg, ← zpow_add, ← zpow_neg_one]; congr 1; omega, ← hf.return_eq] at this
    obtain ⟨i, -, hik, he⟩ := hf.eq_of_between (hA.smul_mem _ (H.inv_mem hk) w hw) this
    exact hcon (n + 1) i hik (inv_smul_eq_iff.mp he)
  have hnext : ∀ n : ℤ, δ ^ n • x ≠ δ ^ (n + 1) • x ∧ δ ^ n • f 0 ≠ δ ^ (n + 1) • f 0 := by
    intro n
    constructor <;>
      · intro e
        rw [zpow_add_one, mul_smul] at e
        have := hA.eq_one_of_smul_eq δ hδ _ (by assumption) ((smul_left_cancel_iff _).mp e).symm
        exact hδ1 this
  have hinj : Function.Injective fun n : ℤ => δ ^ n := fun a b e => by
    by_contra hab
    have hz : δ ^ (a - b) = 1 := by rw [zpow_sub, show δ ^ a = δ ^ b from e, mul_inv_cancel]
    rcases Int.natAbs_eq (a - b) with h | h <;> rw [h] at hz
    · rw [zpow_natCast] at hz
      exact hδ1 (hA.eq_one_of_pow_eq_one δ hδ _ (by omega) hz)
    · rw [zpow_neg, inv_eq_one, zpow_natCast] at hz
      exact hδ1 (hA.eq_one_of_pow_eq_one δ hδ _ (by omega) hz)
  obtain ⟨E, hE⟩ := hQ.exists_polygonal
  have hw0 : w ≠ x := by simpa using hwx 0
  have hwz : w ≠ f 0 := by simpa using hwf 0 0 (Nat.zero_le _)
  by_cases e : x = f 0
  · -- one circle with both periods: impossible
    have h1 := hf.isNext 0
    have h2 : f 1 = δ • f 0 := h1.right_unique (e ▸ hx)
    rcases Nat.lt_or_ge 1 k with h | h
    · exact hf.minimal 1 Nat.one_pos h δ hδ h2
    · obtain rfl : k = 1 := le_antisymm h hf.pos
      have := hA.eq_of_smul_eq hδ hf.mem hzQ (h2.symm.trans hf.return_eq)
      refine hδ1 (hA.eq_one_of_pow_eq_one δ hδ 2 two_ne_zero ?_)
      rw [pow_two]
      nth_rewrite 2 [this]
      exact mul_inv_cancel δ
  rcases between_total (Ne.symm hw0) hwz e with hb | hb
  · have hinf : (Set.range fun n : ℕ => δ ^ ((n : ℤ) + 1)).Infinite :=
      Set.infinite_range_of_injective fun a b h => by simpa using hinj h
    refine hinf ((finite_setOf_linked_smul hA hE hxQ hw hxQ hzQ).subset ?_)
    rintro _ ⟨n, rfl⟩
    refine ⟨hpow _, linked_comm.mp ?_⟩
    simpa using (between_of_steps (X := fun n : ℕ => δ ^ (n : ℤ) • x)
      (Z := fun n : ℕ => δ ^ (n : ℤ) • f 0) (w := w)
      (fun n => by simpa using hXgap n) (fun n => by simpa using hZgap n)
      (fun n => by simpa using (hnext n).1) (fun n => by simpa using (hnext n).2)
      (fun n => hwx n) (fun n => hwf n 0 (Nat.zero_le _)) (by simpa using hb) n).2
  · have hinf : (Set.range fun n : ℕ => δ ^ (-((n : ℤ) + 1))).Infinite :=
      Set.infinite_range_of_injective fun a b h => by simpa using hinj h
    refine hinf ((finite_setOf_linked_smul hA hE hzQ hw hzQ hxQ).subset ?_)
    rintro _ ⟨n, rfl⟩
    refine ⟨hpow _, linked_comm.mp ?_⟩
    simpa using (between_of_steps (X := fun n : ℕ => δ ^ (-(n : ℤ)) • f 0)
      (Z := fun n : ℕ => δ ^ (-(n : ℤ)) • x) (w := w)
      (fun n => by simpa [show -((n : ℤ) + 1) + 1 = -(n : ℤ) by omega] using hZgap (-((n : ℤ) + 1)))
      (fun n => by simpa [show -((n : ℤ) + 1) + 1 = -(n : ℤ) by omega] using hXgap (-((n : ℤ) + 1)))
      (fun n => by
        simpa [show -((n : ℤ) + 1) + 1 = -(n : ℤ) by omega] using (hnext (-((n : ℤ) + 1))).2.symm)
      (fun n => by
        simpa [show -((n : ℤ) + 1) + 1 = -(n : ℤ) by omega] using (hnext (-((n : ℤ) + 1))).1.symm)
      (fun n => hwf (-(n : ℤ)) 0 (Nat.zero_le _)) (fun n => hwx (-(n : ℤ))) (by simpa using hb) n).2

/-- A chord with points on both sides is essential. -/
theorem isEssential_of_between {a b : P} (h : ∃ z ∈ Q, Between a z b)
    (h' : ∃ z ∈ Q, Between b z a) : IsEssential Q s(a, b) := by
  intro u v e
  rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [h, h']

/-- A loop round a circle with a second marked point. -/
theorem isEssential_circleLoop (hA : IsActing H Q) (hH : H ≠ ⊥) {f : ℕ → P} {m : ℕ} {δ : π}
    (hf : IsCycle H Q f m δ) (hm : 1 < m) :
    IsEssential Q s(f 0, δ • f 0) ∧
      ∀ g ∈ H, ¬Linked (f 0) (δ • f 0) (g • f 0) (g • δ • f 0) := by
  have hx := (hf.isNext 0).1
  have hδx := hA.smul_mem δ hf.mem _ hx
  have hδ := hf.ne_one hA hH
  have free : ∀ g ∈ H, ¬Between (f 0) (g • f 0) (δ • f 0) := by
    intro g hg hb
    obtain ⟨i, hi, him, e⟩ := hf.eq_of_between (n := m) (hA.smul_mem g hg _ hx) (hf.return_eq ▸ hb)
    exact hf.minimal i hi him g hg e.symm
  have hne : δ • f 0 ≠ f 0 := fun e => hδ (hA.eq_one_of_smul_eq δ hf.mem _ hx e)
  have h1 : f 1 ≠ f 0 ∧ f 1 ≠ δ • f 0 :=
    ⟨fun e => hf.minimal 1 Nat.one_pos hm 1 H.one_mem (by rw [one_smul]; exact e),
      fun e => hf.minimal 1 Nat.one_pos hm δ hf.mem e⟩
  refine ⟨isEssential_of_between ⟨f 1, (hf.isNext 0).2.1, ?_⟩
    ⟨δ • δ • f 0, hA.smul_mem δ hf.mem _ hδx, ?_⟩, fun g hg hl => ?_⟩
  · rcases between_total h1.1.symm h1.2 hne.symm with b | b
    · exact b
    · exact absurd (show Between (f 0) (δ • f 0) (f 1) by grind [Between])
        ((hf.isNext 0).2.2.2 _ hδx)
  · have hne2 : δ • δ • f 0 ≠ f 0 := fun e => hδ (hA.eq_one_of_pow_eq_one δ hf.mem 2 two_ne_zero
      (hA.eq_one_of_smul_eq _ (H.pow_mem hf.mem 2) _ hx (by rw [pow_two, mul_smul, e])))
    have hne3 : δ • δ • f 0 ≠ δ • f 0 := fun e => hne ((smul_left_cancel_iff δ).mp e)
    have := free (δ * δ) (H.mul_mem hf.mem hf.mem)
    rw [mul_smul] at this
    grind [Between]
  · rcases hl with ⟨h, -⟩ | ⟨h, -⟩
    · exact free g hg h
    · exact free (g * δ) (H.mul_mem hg hf.mem) (by rwa [mul_smul])

/-- A point alone on its circle has an essential chord of every polygonal system. -/
theorem exists_essential_chord (hQ : IsSurface H Q) {E : Set (Sym2 P)}
    (hE : IsPolygonal H Q E) {δ : π} (hδ : δ ∈ H) (hn : IsNext Q x (δ • x)) :
    ∃ z, s(x, z) ∈ E ∧ IsEssential Q s(x, z) := by
  by_contra hcon
  push Not at hcon
  have hA := hQ.toIsActing
  have hx := hn.1
  have hδ1 : δ ≠ 1 := fun e => hn.2.2.1 (by rw [e, one_smul])
  have hxE : s(x, δ • x) ∈ E := by
    obtain ⟨y, hy, hyE⟩ := hE.exists_next x hx _ hn.2.1 hn.2.2.1.symm
    exact hn.right_unique hy ▸ hyE
  let X : ℕ → P := fun n => δ ^ n • x
  have hX : ∀ n, IsNext Q (X n) (X (n + 1)) := fun n => by
    simpa only [X, pow_succ, mul_smul] using hn.smul hA (H.pow_mem hδ n)
  have hprev : IsNext Q (δ⁻¹ • x) x := by simpa using hn.smul hA (H.inv_mem hδ)
  -- chords at a translate of `x` join neighbours
  have ends : ∀ u v, s(u, v) ∈ E → ∀ n, u = X n → v = δ • u ∨ δ • v = u := by
    rintro u v huv n rfl
    have hmem := hE.translate_mem _ (H.inv_mem (H.pow_mem hδ n)) _ huv
    simp only [X, translate_mk, inv_smul_smul] at hmem
    set v' := (δ ^ n)⁻¹ • v with hv'
    have hv : v = δ ^ n • v' := by rw [hv', smul_inv_smul]
    have hne := hE.ne _ _ hmem
    have hvQ := hE.mem_right hmem
    have hess := hcon v' hmem
    simp only [IsEssential, not_forall, not_exists, not_and] at hess
    obtain ⟨a, b, e, hab⟩ := hess
    rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left
      rw [hv, ← (IsNext.right_unique ⟨hx, hvQ, hne, hab⟩ hn).symm, ← mul_smul, ← mul_smul,
        (Commute.self_pow δ n).eq]
    · right
      rw [hv, IsNext.left_unique ⟨hvQ, hx, hne.symm, hab⟩ hprev]
      simp only [← mul_smul, X]
      congr 1
      rw [← mul_assoc, (Commute.self_pow δ n).eq, mul_inv_cancel_right]
  refine Set.infinite_range_of_injective (f := fun n => X (n + 2)) (fun a b e => ?_) ?_
  · by_contra hab
    wlog hlt : a < b generalizing a b
    · exact this b a e.symm (Ne.symm hab) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hab))
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have h := hA.eq_of_smul_eq (H.pow_mem hδ _) (H.pow_mem hδ _) hx e
    rw [show a + d + 1 + 2 = a + 2 + (d + 1) by omega, pow_add δ (a + 2) (d + 1)] at h
    exact hδ1 (hA.eq_one_of_pow_eq_one δ hδ (d + 1) (Nat.succ_ne_zero d) (left_eq_mul.mp h))
  refine (hE.finite_face (δ • x) x (Sym2.eq_swap ▸ hxE)).subset ?_
  rintro _ ⟨n, rfl⟩
  have hpow : ∀ m, 0 < m → X m ≠ x := fun m hm e =>
    hδ1 (hA.eq_one_of_pow_eq_one δ hδ m hm.ne' (hA.eq_one_of_smul_eq _ (H.pow_mem hδ m) x hx e))
  have hz := (hX (n + 2)).1
  have hz1 : X (n + 2) ≠ δ • x := fun e => by
    refine hpow (n + 1) (Nat.succ_pos n) ((smul_left_cancel_iff δ).mp ?_)
    rw [← e]
    simp only [X, ← mul_smul, ← pow_succ']
  refine ⟨hz, ?_, fun u v huv hu => ?_⟩
  · have := hn.2.2.2 _ hz
    have := hn.2.2.1
    have := hpow (n + 2) (Nat.succ_pos _)
    grind [Between]
  have inner : ∀ m w, w ∈ Q → Between x w (X m) → ∃ i, 0 < i ∧ i < m ∧ w = X i := by
    intro m w hw
    induction m with
    | zero => intro h; exact absurd (by simp [X]) h.ne_outer
    | succ m ih =>
      intro h
      rcases eq_or_ne w (X m) with rfl | hne
      · refine ⟨m, Nat.pos_of_ne_zero fun h0 => ?_, m.lt_succ_self, rfl⟩
        subst h0
        exact h.ne_left (by simp [X])
      · rcases Nat.eq_zero_or_pos m with rfl | hm
        · exact absurd h (by simpa [X] using hn.2.2.2 w hw)
        · obtain ⟨i, h0, hi, e⟩ := ih (by
            have := (hX m).2.2.2 w hw
            have := (hX m).2.2.2 x hx
            have := hpow m hm
            grind [Between])
          exact ⟨i, h0, hi.trans m.lt_succ_self, e⟩
  by_cases hon : ∃ m, u = X m ∨ v = X m
  · obtain ⟨m, hm⟩ := hon
    obtain e | e : v = δ • u ∨ δ • v = u := by
      rcases hm with hm | hm
      · exact ends u v huv m hm
      · exact (ends v u (Sym2.eq_swap ▸ huv) m hm).symm.imp Eq.symm Eq.symm
    · exfalso
      have := hA.smul_mem δ hδ
      subst e
      have hk : IsNext Q u (δ • u) := by
        rcases hm with hm | hm
        · subst hm
          simpa only [X, ← mul_smul, ← pow_succ'] using hX m
        · have : u = δ⁻¹ • X m := by rw [← hm, inv_smul_smul]
          rw [this, smul_inv_smul]
          simpa [X] using (hX m).smul hA (H.inv_mem hδ) |> fun h => by
            refine (?_ : IsNext Q (δ⁻¹ • X m) (X m))
            simp only [X, ← mul_smul] at h ⊢
            rwa [pow_succ', inv_mul_cancel_left] at h
      exact hk.2.2.2 _ hz hu
    · subst e
      have hv : v ∈ Q := hE.mem_right huv
      have hk : IsNext Q v (δ • v) := by
        rcases hm with hm | hm
        · have : v = δ⁻¹ • X m := by rw [← hm, inv_smul_smul]
          subst this
          have h := (hX m).smul hA (H.inv_mem hδ)
          simp only [X, ← mul_smul] at h ⊢
          rw [pow_succ', inv_mul_cancel_left] at h
          rwa [mul_inv_cancel_left]
        · subst hm
          simpa only [X, ← mul_smul, ← pow_succ'] using hX m
      have := hk.2.2.2 x hx
      have := hk.2.2.2 _ hn.2.1
      have := hk.2.2.1
      have : δ • δ • v ≠ v := fun e => hδ1 (hA.eq_one_of_pow_eq_one δ hδ 2 two_ne_zero
        (hA.eq_one_of_smul_eq _ (H.pow_mem hδ 2) v hv (by rw [pow_two, mul_smul, e])))
      have : δ • v = δ • x → v = x := fun e => (smul_left_cancel_iff δ).mp e
      grind [Between]
  · push Not at hon
    have hu' := hE.mem u v huv
    have hv' := hE.mem_right huv
    have i1 : ¬Between x u (X (n + 2)) := fun h => by
      obtain ⟨i, -, -, e⟩ := inner _ u hu' h
      exact (hon i).1 e
    have i2 : ¬Between x v (X (n + 2)) := fun h => by
      obtain ⟨i, -, -, e⟩ := inner _ v hv' h
      exact (hon i).2 e
    have a0 := hon 0
    simp only [X, pow_zero, one_smul] at a0
    have := hpow (n + 2) (Nat.succ_pos _)
    grind (splits := 60) [Between]

/-- **Loops at every point.**  On a surface with nontrivial group each point has an essential
simple loop unless the surface is an annulus with that point alone on its circle. -/
theorem exists_loop_or_isAnnulus (hQ : IsSurface H Q) (hH : H ≠ ⊥) (hx : x ∈ Q) :
    (∃ g ∈ H, g • x ≠ x ∧ IsEssential Q s(x, g • x) ∧
        ∀ h ∈ H, ¬Linked x (g • x) (h • x) (h • g • x)) ∨
      ∃ f k δ, IsAnnulus H Q x f k δ := by
  have hA := hQ.toIsActing
  obtain ⟨g₀, hg₀, hg₀1⟩ : ∃ g ∈ H, g ≠ 1 := by
    by_contra h
    push Not at h
    exact hH ((Subgroup.eq_bot_iff_forall H).mpr h)
  have hg₀x : g₀ • x ≠ x := fun e => hg₀1 (hA.eq_one_of_smul_eq g₀ hg₀ x hx e)
  obtain ⟨f, m, δ, hf, rfl⟩ := exists_isCycle hQ hx (hA.smul_mem g₀ hg₀ x hx) hg₀x
  have hδ := hf.ne_one hA hH
  rcases Nat.lt_or_ge 1 m with hm | hm
  · obtain ⟨h1, h2⟩ := isEssential_circleLoop hA hH hf hm
    exact .inl ⟨δ, hf.mem, fun e => hδ (hA.eq_one_of_smul_eq δ hf.mem _ hx e), h1, h2⟩
  obtain rfl : m = 1 := le_antisymm hm hf.pos
  have hn : IsNext Q (f 0) (δ • f 0) := hf.return_eq ▸ hf.isNext 0
  generalize f 0 = x at hn hx hg₀x
  obtain ⟨E, hE⟩ := hQ.exists_polygonal
  obtain ⟨z, hz, hess⟩ := exists_essential_chord hQ hE hf.mem hn
  have hzQ := hE.mem_right hz
  have hT : ∀ g ∈ H, ¬Linked x z (g • x) (g • z) := fun g hg => by
    have h := hE.translate_mem g hg _ hz
    exact hE.toIsSystem.not_linked hz (translate_mk g x z ▸ h)
  by_cases hzo : ∃ g ∈ H, z = g • x
  · obtain ⟨g, hg, rfl⟩ := hzo
    exact .inl ⟨g, hg, (hE.ne x _ hz).symm, hess, hT⟩
  push Not at hzo
  obtain ⟨f, k, ε, hc, rfl⟩ := exists_isCycle hQ hzQ hx (hE.ne x z hz)
  have hε := hc.ne_one hA hH
  have hεx : ε • x ≠ x := fun e => hε (hA.eq_one_of_smul_eq ε hc.mem x hx e)
  have hεxQ := hA.smul_mem ε hc.mem x hx
  -- the circle of `f 0` avoids the orbit of `x`
  have avoid : ∀ i, ∀ g ∈ H, f i ≠ g • x := by
    intro i
    induction i with
    | zero => exact hzo
    | succ i ih =>
      intro g hg e
      refine ih (g * δ⁻¹) (H.mul_mem hg (H.inv_mem hf.mem)) ((hc.isNext i).left_unique ?_)
      have := hn.smul hA (H.mul_mem hg (H.inv_mem hf.mem))
      rwa [← mul_smul (g * δ⁻¹) δ, inv_mul_cancel_right, ← e] at this
  let p : ℕ → P := fun i => if i = 0 then x else if i ≤ k + 1 then f (i - 1) else ε • x
  have p0 : p 0 = x := rfl
  have pmid : ∀ i ≤ k, p (i + 1) = f i := fun i hi => by
    simp only [p, if_neg (Nat.succ_ne_zero i), if_pos (Nat.succ_le_succ hi), Nat.add_sub_cancel]
  have pend : p (k + 2) = ε • x := by
    simp only [p, if_neg (Nat.succ_ne_zero (k + 1)), if_neg (by omega : ¬k + 2 ≤ k + 1)]
  have nlb : ∀ u ∈ Q, ∀ v ∈ Q, ∀ i, ¬Linked u v (f i) (f (i + 1)) := fun u hu v hv i hl =>
    (hc.isNext i).not_crosses hu hv (crosses_mk.mpr (linked_comm.mp hl))
  -- the band from `x` to its translate crosses no translate of the chord
  have band : ∀ g ∈ H, ¬Linked (g • x) (g • f 0) x (ε • x) := by
    intro g hg hl
    have hgz := hA.smul_mem g hg _ hzQ
    rcases eq_or_ne g 1 with rfl | hg1
    · simp only [one_smul] at hl
      grind [Linked, Between]
    rcases eq_or_ne g ε with rfl | hgε
    · grind [Linked, Between]
    have hnl := not_linked_of_path (u := g • x) (v := g • f 0) p (n := k + 2) ?_ ?_
    · rw [p0, pend] at hnl
      exact hnl hl
    · intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [p0, pmid 0 (Nat.zero_le _)]
        exact fun h => hT g hg (linked_comm.mp h)
      rcases Nat.lt_or_ge i (k + 1) with hik | hik
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        rw [pmid j (by omega), pmid (j + 1) (by omega)]
        exact nlb _ (hA.smul_mem g hg x hx) _ hgz j
      · obtain rfl : i = k + 1 := by omega
        rw [pmid k le_rfl, pend, hc.return_eq]
        intro h
        have hεi := H.inv_mem hc.mem
        have := (hA.linked_smul_iff hεi (hA.smul_mem g hg x hx) hgz
          (hA.smul_mem ε hc.mem _ hzQ) hεxQ).mpr h
        rw [inv_smul_smul, inv_smul_smul, ← mul_smul, ← mul_smul] at this
        exact hT _ (H.mul_mem hεi hg) (linked_comm.mp (linked_swap_right.mp this))
    · intro i hi0 hi
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [pmid j (by omega)]
      refine ⟨avoid j g hg, fun e => ?_⟩
      rcases hc.eq_of_smul hA (n := j) (by omega) hg e with ⟨-, h⟩ | ⟨-, h⟩
      exacts [hg1 h, hgε h]
  -- all steps of the path stay on one side of the band
  have stepc : ∀ g ∈ H, ∀ i < k + 2, ¬Linked x (ε • x) (g • p i) (g • p (i + 1)) := by
    intro g hg i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [p0, pmid 0 (Nat.zero_le _)]
      exact fun h => band g hg (linked_comm.mp h)
    rcases Nat.lt_or_ge i (k + 1) with hik | hik
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [pmid j (by omega), pmid (j + 1) (by omega)]
      exact fun h => ((hc.isNext j).smul hA hg).not_crosses hx hεxQ
        (crosses_mk.mpr (linked_comm.mp h))
    · obtain rfl : i = k + 1 := by omega
      rw [pmid k le_rfl, pend, hc.return_eq, ← mul_smul, ← mul_smul]
      exact fun h => band _ (H.mul_mem hg hc.mem) (linked_comm.mp (linked_swap_right.mp h))
  have simple : ∀ g ∈ H, ¬Linked x (ε • x) (g • x) (g • ε • x) := by
    intro g hg
    have hnl := not_linked_of_path (u := x) (v := ε • x) (fun i => g • p i) (n := k + 2)
      (stepc g hg) ?_
    · simpa only [p0, pend] using hnl
    intro i hi0 hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    simp only [pmid j (by omega)]
    exact ⟨fun e => avoid j g⁻¹ (H.inv_mem hg) (eq_inv_smul_iff.mpr e),
      fun e => avoid j (g⁻¹ * ε) (H.mul_mem (H.inv_mem hg) hc.mem)
        (by rw [mul_smul]; exact eq_inv_smul_iff.mpr e)⟩
  have hzx : x ≠ f 0 := hE.ne x _ hz
  have hzεx : f 0 ≠ ε • x := avoid 0 ε hc.mem
  by_cases hboth : (∃ w ∈ Q, Between x w (ε • x)) ∧ ∃ w ∈ Q, Between (ε • x) w x
  · exact .inl ⟨ε, hc.mem, hεx, isEssential_of_between hboth.1 hboth.2, simple⟩
  -- otherwise `ε • x` is a neighbour of `x`
  rcases between_total hzx hzεx hεx.symm with hs | hs
  · refine .inr ⟨f, k, δ, ?_⟩
    have hp : IsNext Q (ε • x) x := by
      refine ⟨hεxQ, hx, hεx, fun w hw hb => hboth ⟨⟨f 0, hzQ, hs⟩, w, hw, hb⟩⟩
    have hprev : IsNext Q (δ⁻¹ • x) x := by simpa using hn.smul hA (H.inv_mem hf.mem)
    have e : ε = δ⁻¹ := hA.eq_of_smul_eq hc.mem (H.inv_mem hf.mem) hx (hp.left_unique hprev)
    subst e
    have hcov : ∀ w ∈ Q, (∃ n : ℤ, w = δ ^ n • x) ∨ ∃ n : ℤ, ∃ i, i < k ∧ w = δ ^ n • f i :=
      fun w hw => or_iff_not_imp_left.mpr fun h => cover_of_band hQ hn hc hw (not_exists.mp h)
    refine ⟨hn, hc, hess, hT, hzo, fun w hw => ?_⟩
    rcases hcov w hw with ⟨n, h⟩ | ⟨n, i, hi, h⟩
    exacts [.inl ⟨_, H.zpow_mem hf.mem n, h⟩, .inr ⟨_, H.zpow_mem hf.mem n, i, hi, h⟩]
  · exfalso
    have hp : IsNext Q x (ε • x) :=
      ⟨hx, hεxQ, hεx.symm, fun w hw hb => hboth ⟨⟨w, hw, hb⟩, f 0, hzQ, hs⟩⟩
    have e : ε = δ := hA.eq_of_smul_eq hc.mem hf.mem hx (hp.right_unique hn)
    subst e
    have h1 := hT ε hc.mem
    have h2 : ¬Between (f 0) x (ε • f 0) := fun hb => by
      obtain ⟨i, -, -, e⟩ := hc.eq_of_between (n := k) hx (hc.return_eq ▸ hb)
      exact avoid i 1 H.one_mem (by rw [one_smul]; exact e.symm)
    have h3 : ε • f 0 ≠ x := fun e => avoid 0 ε⁻¹ (H.inv_mem hc.mem) (eq_inv_smul_iff.mpr e)
    have h4 : ε • f 0 ≠ f 0 := fun e => hε (hA.eq_one_of_smul_eq ε hc.mem _ hzQ e)
    have h5 : ε • f 0 ≠ ε • x := fun e => hzx ((smul_left_cancel_iff ε).mp e).symm
    grind [Linked, Between]

end StableMappingClass.Chord
