/-
Isometries fixing enough hyperbolic planes lie in every Wall group.
-/
import Canon.Lemmas.SimplyConnectedFour.Isometry.Doubling
import Canon.Lemmas.SimplyConnectedFour.Isometry.WallGroup
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Stable isometries are products of transvections

Let an isometry fix a system of planes, at least two more than the rank of their orthogonal `A`,
with ten further planes inside `A`.  When the form on `A` is even, doubling makes `A` part of a
hyperbolic summand.  When it is odd, vectors of square one are fixed by transvections until a
characteristic vector of square `±1` is left, and then its orthogonal is doubled.

## Main results

* `IntegralForm.IsWallGroup.mem_of_fixes_planes`: the generation theorem.
-/

namespace IntegralForm

variable {V : Type*} [AddCommGroup V] {B : LinearMap.BilinForm ℤ V}
  {G : Subgroup (V ≃ₗ[ℤ] V)} [Module.Free ℤ V] [Module.Finite ℤ V]

/-- Planes outside an even `A`, two more than its rank, double it into a system of pairs. -/
private theorem exists_hullSystem (hB : B.IsSymm) {A : Submodule ℤ V} (hA : IsUnimodularSub B A)
    (heven : ∀ x ∈ A, Even (B x x)) {N : ℕ} {a b : Fin N → V} (hs : IsSystem B ⊤ a b)
    (hperp : A ≤ perp B (Set.range a ∪ Set.range b)) (hN : Module.finrank ℤ A + 2 ≤ N) :
    ∃ (m : ℕ) (p q : Fin (Module.finrank ℤ A) ⊕ Fin m → V), 2 ≤ m ∧ IsSystem B ⊤ p q ∧
      (∀ z ∈ perp B (Set.range p ∪ Set.range q), z ∈ perp B (A : Set V)) ∧
      ∀ z ∈ perp B (A : Set V), z ∈ perp B (Set.range a ∪ Set.range b) →
        z ∈ perp B (Set.range p ∪ Set.range q) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = Module.finrank ℤ A + m := ⟨N - Module.finrank ℤ A, by omega⟩
  let e := (finSumFinEquiv (m := Module.finrank ℤ A) (n := m))
  have he : IsSystem B ⊤ (a ∘ e) (b ∘ e) := hs.comp e.injective
  have hperp' : ∀ x ∈ A, ∀ i, B x (a (e i)) = 0 ∧ B x (b (e i)) = 0 := fun x hx i =>
    mem_perp_system.1 (hperp hx) (e i)
  obtain ⟨p, q, hpq, hout, hin⟩ := exists_doubling hB hA heven (M := ⊤) le_top
    (a := fun i => a (e (Sum.inl i))) (b := fun i => b (e (Sum.inl i)))
    (he.comp Sum.inl_injective)
    fun x hx => mem_perp_system.2 fun i => hperp' x hx (Sum.inl i)
  have hold : ∀ j, ∀ z, (z = a (e (Sum.inr j)) ∨ z = b (e (Sum.inr j))) →
      z ∈ perp B (Set.range p ∪ Set.range q) := fun j z hz => by
    refine hin z (fun x hx => ?_) (mem_perp_system.2 fun i => ?_)
    · rcases hz with rfl | rfl
      exacts [(hB.eq _ _).trans (hperp' x hx _).1, (hB.eq _ _).trans (hperp' x hx _).2]
    · have o := he.orth (Sum.inr j) (Sum.inl i) (by simp)
      rcases hz with rfl | rfl
      exacts [⟨o.1, o.2.1⟩, ⟨o.2.2.1, o.2.2.2⟩]
  refine ⟨m, Sum.elim p fun j => a (e (Sum.inr j)), Sum.elim q fun j => b (e (Sum.inr j)),
    by omega, ⟨?_, fun _ => ⟨trivial, trivial⟩, ?_⟩, fun z hz => ?_, fun z hz hzab => ?_⟩
  · rintro (i | j)
    exacts [hpq.pair i, he.pair (Sum.inr j)]
  · rintro (i | j) (i' | j') hne
    · exact hpq.orth i i' fun h => hne (h ▸ rfl)
    · have h₁ := mem_perp_system.1 (hold j' _ (Or.inl rfl)) i
      have h₂ := mem_perp_system.1 (hold j' _ (Or.inr rfl)) i
      exact ⟨(hB.eq _ _).trans h₁.1, (hB.eq _ _).trans h₂.1, (hB.eq _ _).trans h₁.2,
        (hB.eq _ _).trans h₂.2⟩
    · have h₁ := mem_perp_system.1 (hold j _ (Or.inl rfl)) i'
      have h₂ := mem_perp_system.1 (hold j _ (Or.inr rfl)) i'
      exact ⟨h₁.1, h₁.2, h₂.1, h₂.2⟩
    · exact he.orth (Sum.inr j) (Sum.inr j') fun h => hne h
  · exact hout z (mem_perp_system.2 fun i => mem_perp_system.1 hz (Sum.inl i))
  · refine mem_perp_system.2 ?_
    rintro (i | j)
    · exact mem_perp_system.1 (hin z hz (mem_perp_system.2 fun i =>
        mem_perp_system.1 hzab (e (Sum.inl i)))) i
    · exact mem_perp_system.1 hzab (e (Sum.inr j))

/-- The even case. -/
private theorem mem_of_even (hW : IsWallGroup B G) (hB : B.IsSymm)
    (hU : Function.Bijective fun x => B x) {A : Submodule ℤ V} (hA : IsUnimodularSub B A)
    (heven : ∀ x ∈ A, Even (B x x)) {N : ℕ} {a b : Fin N → V} (hs : IsSystem B ⊤ a b)
    (hperp : A ≤ perp B (Set.range a ∪ Set.range b)) (hN : Module.finrank ℤ A + 2 ≤ N)
    {h : V ≃ₗ[ℤ] V} (hh : h ∈ isometries B) (hfix : Fixes B A h) : h ∈ G := by
  obtain ⟨m, p, q, -, hpq, hout, -⟩ := exists_hullSystem hB hA heven hs hperp hN
  refine hW.mem_of_hull hB hU hpq hh ((hpq.isUnimodularSub_hull hB hU).fixes_of hB hU hh
    fun z hz => hfix.1 z (hout z (mem_perp_system.2 fun i => ?_)))
  exact ⟨hz _ (IsSystem.mem_hull hB i).1, hz _ (IsSystem.mem_hull hB i).2⟩

/-- The case of a vector of square `±1` whose orthogonal is even. -/
private theorem mem_of_characteristic (hW : IsWallGroup B G) (hB : B.IsSymm)
    (hU : Function.Bijective fun x => B x) {A : Submodule ℤ V} (hA : IsUnimodularSub B A)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (href : HasReflections B G ε) {w : V} (hw : w ∈ A)
    (hww : B w w = ε) (heven : ∀ x ∈ A ⊓ perp B {w}, Even (B x x))
    {s : V} (hs₀ : s ∈ perp B (A : Set V)) (hso : Odd (B s s))
    {N : ℕ} {a b : Fin N → V} (hs : IsSystem B ⊤ a b)
    (hperp : A ≤ perp B (Set.range a ∪ Set.range b)) (hN : Module.finrank ℤ A + 2 ≤ N)
    {h : V ≃ₗ[ℤ] V} (hh : h ∈ isometries B) (hfix : Fixes B A h) : h ∈ G := by
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> rfl
  have hle : A ⊓ perp B {w} ≤ A := inf_le_left
  have hN' : Module.finrank ℤ ↥(A ⊓ perp B {w}) + 2 ≤ N := by
    have := Submodule.finrank_mono hle
    omega
  obtain ⟨m, p, q, hm, hpq, hout, hin⟩ := exists_hullSystem hB
    (hA.inf_perp_unit hεε hw hww) heven hs (hle.trans hperp) hN'
  have hwp : w ∈ perp B (hull B p q : Set V) := fun x hx =>
    (hB.eq w x).trans (hx w (hin w (fun y hy => (hB.eq w y).trans (hy.2 w rfl)) (hperp hw)))
  refine hW.mem_of_hull_sup hB hU hpq (by simp; omega) hε hww hwp href
    ⟨ε • w + s, ?_, ?_⟩ hh (((hpq.isUnimodularSub_hull hB hU).sup_unit hB hεε hww hwp).fixes_of
      hB hU hh fun z hz => hfix.1 z fun x hx => ?_)
  · have e : B (ε • w + s) (ε • w + s) = ε + B s s := by
      simp [hww, hs₀ w hw, hB.eq w s]
      linear_combination ε * hεε
    rw [e]
    exact (show Odd ε by rcases hε with rfl | rfl <;> decide).add_odd hso
  · simp [hww, hB.eq w s, hs₀ w hw, hεε]
  · have hzw : B z w = 0 :=
      hz w (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w))
    have hz0 := hout z (mem_perp_system.2 fun i =>
      ⟨hz _ (Submodule.mem_sup_left (IsSystem.mem_hull hB i).1),
        hz _ (Submodule.mem_sup_left (IsSystem.mem_hull hB i).2)⟩)
      (x - (ε * B x w) • w) ⟨A.sub_mem hx (A.smul_mem _ hw), by
        intro y hy
        rw [Set.mem_singleton_iff.1 hy]
        simp [hww, mul_right_comm, hεε]⟩
    simpa [hzw] using hz0

/-- The induction fixing vectors of square one. -/
private theorem mem_of_steps (hW : IsWallGroup B G) (hB : B.IsSymm)
    (hU : Function.Bijective fun x => B x) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (href : HasReflections B G ε) {N : ℕ} {a b : Fin N → V} (hs : IsSystem B ⊤ a b) (k : ℕ) :
    ∀ {A : Submodule ℤ V}, IsUnimodularSub B A → A ≤ perp B (Set.range a ∪ Set.range b) →
      Module.finrank ℤ A + 2 ≤ N → ∀ {u w : Fin (k + 2) → V}, IsSystem B A u w →
      ∀ c ∈ A, (∀ x ∈ A, Even (B c x - B x x)) → (8 : ℤ) ∣ B c c - ε - k →
      (k = 0 → ∃ s ∈ perp B (A : Set V), Odd (B s s)) →
      ∀ h ∈ isometries B, Fixes B A h → h ∈ G := by
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> rfl
  induction k with
  | zero =>
    intro A hA hperp hN u w hsys c hc hchar hmod hs₀ h hh hfix
    obtain ⟨s, hs₁, hso⟩ := hs₀ rfl
    obtain ⟨j, hj⟩ := hmod
    obtain ⟨p, hp⟩ : Even (B c (u 0)) := by
      simpa [(hsys.pair 0).left] using hchar _ (hsys.mem 0).1
    obtain ⟨q, hq⟩ : Even (B c (w 0)) := by
      simpa [(hsys.pair 0).right] using hchar _ (hsys.mem 0).2
    have hwu := ((hsys.pair 0).symm hB).pairing
    -- the vector of square `ε` congruent to `c` modulo two
    set c' := c + (2 * (1 - q)) • u 0 + (2 * (-(j - q * p) - p)) • w 0 with hc'
    refine mem_of_characteristic hW hB hU hA hε href (w := c')
      (A.add_mem (A.add_mem hc (A.smul_mem _ (hsys.mem 0).1)) (A.smul_mem _ (hsys.mem 0).2))
      ?_ (fun x hx => ?_) hs₁ hso hs hperp hN hh hfix
    · simp [hc', (hsys.pair 0).left, (hsys.pair 0).right, (hsys.pair 0).pairing, hwu,
        hB.eq (u 0) c, hB.eq (w 0) c, hp, hq]
      simp at hj
      linarith
    · have h₁ := hchar x hx.1
      have h₂ : B x c' = 0 := hx.2 c' rfl
      simp [hc', hB.eq x c] at h₂
      rw [Int.even_iff] at h₁ ⊢
      have e : B c x = 2 * (-(1 - q) * B x (u 0) + (j - q * p + p) * B x (w 0)) := by linarith
      omega
  | succ k ih =>
    intro A hA hperp hN u w hsys c hc hchar hmod _ h hh hfix
    by_cases hev : ∀ x ∈ A, Even (B x x)
    · exact mem_of_even hW hB hU hA hev hs hperp hN hh hfix
    push Not at hev
    obtain ⟨x, hx, hxo⟩ := hev
    rw [Int.not_even_iff_odd] at hxo
    -- an odd vector off the reserved planes
    set l := x - alongSystem B u w x with hl
    have hlA : l ∈ A := A.sub_mem hx (alongSystem_mem hsys.mem x)
    have hlp := mem_perp_system.1 (hsys.sub_alongSystem_mem hB x)
    rw [← hl] at hlp
    have hlo : Odd (B l l) := by
      have e₁ : B l l = B l x := by
        conv_lhs => arg 2; rw [hl]
        rw [map_sub, alongSystem_apply, map_sum]
        simp [hlp]
      have e₂ : B l x = B x x - 2 * ∑ i, B x (w i) * B x (u i) := by
        rw [hl, map_sub, LinearMap.sub_apply, alongSystem_apply, map_sum, LinearMap.sum_apply,
          Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by simp [hB.eq (u i) x, hB.eq (w i) x]; ring
      rw [e₁, e₂]
      exact hxo.sub_even (even_two_mul _)
    obtain ⟨d, hd⟩ := hlo
    -- the vector to be fixed
    set v := u 0 + (-d) • w 0 + l with hv
    have hvA : v ∈ A := A.add_mem (A.add_mem (hsys.mem 0).1 (A.smul_mem _ (hsys.mem 0).2)) hlA
    have hwu := ((hsys.pair 0).symm hB).pairing
    have hvv : B v v = 1 := by
      simp [hv, (hsys.pair 0).left, (hsys.pair 0).right, (hsys.pair 0).pairing, hwu,
        hB.eq (u 0) l, hB.eq (w 0) l, hlp, hd]
      ring
    have hvw : B v (w 0) = 1 := by
      simp [hv, (hsys.pair 0).right, (hsys.pair 0).pairing, hlp]
    have T := hW.twoPlanes hB hsys (i := (0 : Fin (k + 1 + 2))) (j := 1) (by simp)
    obtain ⟨g, hg, hgA, hgv⟩ := T.reach_of_odd hB hW.le (hfix.apply_mem hvA) hvA (hh v v)
      ⟨h (w 0), hfix.apply_mem (hsys.mem 0).2, by simp [hh _ _, (hsys.pair 0).right],
        by rw [hh, hvw]⟩
      ⟨w 0, (hsys.mem 0).2, by simp [(hsys.pair 0).right], hvw⟩
      hlA (hlp 0).1 (hlp 0).2 ⟨d, hd⟩ (by rw [hh, hvv]; decide)
    suffices g * h ∈ G by simpa using G.mul_mem (G.inv_mem hg) this
    have hi : g * h ∈ isometries B := (isometries B).mul_mem (hW.le hg) hh
    obtain ⟨i, hi'⟩ := hchar v hvA
    rw [hvv] at hi'
    have hle : A ⊓ perp B {v} ≤ A := inf_le_left
    have hsys' : IsSystem B (A ⊓ perp B {v}) (u ∘ Fin.succ) (w ∘ Fin.succ) := by
      refine ⟨fun i => hsys.pair i.succ, fun i => ?_,
        fun i j hij => hsys.orth _ _ (fun e => hij (Fin.succ_inj.1 e))⟩
      have o := hsys.orth i.succ 0 (Fin.succ_ne_zero i)
      refine ⟨⟨(hsys.mem _).1, fun y hy => ?_⟩, ⟨(hsys.mem _).2, fun y hy => ?_⟩⟩ <;>
        rw [Set.mem_singleton_iff.1 hy] <;>
        simp [hv, o, hB.eq (u i.succ) l, hB.eq (w i.succ) l, hlp]
    refine ih (A := A ⊓ perp B {v}) (hA.inf_perp_unit (one_mul 1) hvA hvv) (hle.trans hperp)
      (by have := Submodule.finrank_mono hle; omega) hsys' (c - B c v • v)
      ⟨A.sub_mem hc (A.smul_mem _ hvA), fun y hy => by
        rw [Set.mem_singleton_iff.1 hy]
        simp [hvv]⟩
      (fun y hy => ?_) ?_
      (fun _ => ⟨v, fun y hy => (hB.eq v y).trans (hy.2 v rfl), by rw [hvv]; decide⟩)
      _ hi (hA.fixes_inf_unit hB hU hi (hgA.mul hfix) (one_mul 1) hvA hvv hgv)
    · have hy' : B v y = 0 := (hB.eq v y).trans (hy.2 v rfl)
      simpa [hy'] using hchar y hy.1
    · obtain ⟨j, hj⟩ := hmod
      obtain ⟨r, hr⟩ := Int.even_mul_succ_self i
      refine ⟨j - r, ?_⟩
      have e : B (c - B c v • v) (c - B c v • v) = B c c - B c v * B c v := by
        simp [hvv, hB.eq v c]
      rw [e, show B c v = 2 * i + 1 by linarith]
      push_cast at hj ⊢
      linear_combination hj - 4 * hr

/-- **The generation theorem.**  An isometry fixing a system of planes, two more than the rank of
its orthogonal, with ten planes inside the orthogonal, lies in every Wall group; for an odd form
the group is to contain the reflections in vectors of one square `ε = ±1`. -/
theorem IsWallGroup.mem_of_fixes_planes (hW : IsWallGroup B G) (hB : B.IsSymm)
    (hU : Function.Bijective fun x => B x) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (href : (∃ x, Odd (B x x)) → HasReflections B G ε) {N : ℕ} {a b : Fin N → V}
    (hs : IsSystem B ⊤ a b)
    (hN : Module.finrank ℤ ↥(perp B (Set.range a ∪ Set.range b)) + 2 ≤ N) {u w : Fin 10 → V}
    (hsys : IsSystem B (perp B (Set.range a ∪ Set.range b)) u w) {h : V ≃ₗ[ℤ] V}
    (hh : h ∈ isometries B) (hha : ∀ i, h (a i) = a i ∧ h (b i) = b i) : h ∈ G := by
  set A := perp B (Set.range a ∪ Set.range b)
  have hA : IsUnimodularSub B A := by
    simpa using hs.inf_perp hB (isUnimodularSub_top hU)
  have hfix : Fixes B A h := by
    refine hA.fixes_of hB hU hh fun z hz => ?_
    have h₀ : z - alongSystem B a b z = 0 := eq_zero_of_forall hU fun y => by
      have hzA := hs.sub_alongSystem_mem hB z
      rw [← add_sub_cancel (alongSystem B a b y) y, map_add]
      have h₁ : B (z - alongSystem B a b z) (alongSystem B a b y) = 0 := by
        rw [alongSystem_apply y, map_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [map_add, map_smul, map_smul, (mem_perp_system.1 hzA i).1,
          (mem_perp_system.1 hzA i).2]
        simp
      have hyA := hs.sub_alongSystem_mem hB y
      have h₂ : B (alongSystem B a b z) (y - alongSystem B a b y) = 0 := by
        rw [alongSystem_apply z, map_sum, LinearMap.sum_apply]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          LinearMap.smul_apply, hB.eq (a i) _, hB.eq (b i) _, (mem_perp_system.1 hyA i).1,
          (mem_perp_system.1 hyA i).2]
        simp
      rw [h₁, map_sub B z (alongSystem B a b z), LinearMap.sub_apply, hz _ hyA, h₂]
      simp
    rw [sub_eq_zero] at h₀
    rw [h₀, alongSystem_apply, map_sum]
    simp [hha]
  by_cases hev : ∀ x ∈ A, Even (B x x)
  · exact mem_of_even hW hB hU hA hev hs le_rfl hN hh hfix
  push Not at hev
  obtain ⟨x, -, hxo⟩ := hev
  obtain ⟨c, hc, hchar⟩ := hA.exists_characteristic hB
  obtain ⟨k, hk, hmod⟩ : ∃ k : ℕ, k < 8 ∧ (8 : ℤ) ∣ B c c - ε - (k + 1) :=
    ⟨((B c c - ε - 1) % 8).toNat, by omega, by omega⟩
  refine mem_of_steps hW hB hU hε (href ⟨x, Int.not_even_iff_odd.1 hxo⟩) hs (k + 1) hA le_rfl hN
    (hsys.comp (e := Fin.castLE (by omega)) (Fin.castLE_injective _)) c hc hchar
    (by exact_mod_cast hmod) (fun h => absurd h (Nat.succ_ne_zero k)) h hh hfix

end IntegralForm
