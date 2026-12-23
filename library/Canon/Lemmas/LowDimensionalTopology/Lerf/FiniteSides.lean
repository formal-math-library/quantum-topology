/-
Far sides cannot all be finite when bounded cuts exhaust an infinite set.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.CosetCuts
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Finiteness

/-!
# Infinite far sides

If finite sets of cosets of `H` with at most `A` exits contain all finite parts of an infinite set
of cosets, then arbitrarily far from the base some class of some such set has a side with infinite
image.  Otherwise the sides would be bounded by their patterns, and every such set would lie in a
fixed finite set up to boundedly many of them.

## Main results

* `LowDimensionalTopology.exists_base`: a linked invariant base.
* `LowDimensionalTopology.FarCut.finite_image_of_pattern_eq`: the size of a side depends on its pattern.
* `LowDimensionalTopology.exists_far_infinite_side`: infinite far sides.
-/

open scoped Classical

namespace LowDimensionalTopology

variable {K : Type*} [Group K] {S : Finset K} {ρ A : ℕ} {L : Set K} {H : Subgroup K}

/-- Two points are joined by steps inside a set. -/
def Joined {Y : Type*} [MulAction K Y] (S : Finset K) (Z : Set Y) : Y → Y → Prop :=
  Relation.EqvGen fun a b => a ∈ Z ∧ b ∈ Z ∧ ∃ s ∈ S, b = s • a

/-- A predicate unchanged by the steps in a set is constant on joined points. -/
theorem Joined.iff_of_step {Y : Type*} [MulAction K Y] {Z : Set Y} {P : Y → Prop}
    (h : ∀ a ∈ Z, ∀ s ∈ S, s • a ∈ Z → (P a ↔ P (s • a))) {a b : Y} (hab : Joined S Z a b) :
    P a ↔ P b := by
  induction hab with
  | rel a b hr =>
    obtain ⟨ha, hb, s, hs, rfl⟩ := hr
    exact h a ha s hs hb
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- A finitely generated subgroup lies in a linked base that it preserves and whose image is
finite. -/
theorem exists_base (hSinv : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : ∀ g : K, ∃ l : List K, (∀ s ∈ l, s ∈ S) ∧ endPoint l 1 = g) (hH : H.FG) :
    ∃ L : Set K, Linked S L ∧ (1 : K) ∈ L ∧ (∀ h ∈ H, (· * h) '' L = L) ∧
      ((QuotientGroup.mk : K → K ⧸ H) '' L).Finite := by
  obtain ⟨T, hT⟩ := hH
  choose l hl hle using hgen
  set P : Set K := insert 1 (⋃ t ∈ (T : Set K), (fun i => endPoint ((l t).take i) 1) ''
    Set.Iic (l t).length) with hP
  have hPfin : P.Finite :=
    (T.finite_toSet.biUnion fun t _ => (Set.finite_Iic _).image _).insert 1
  set L : Set K := {x | ∃ p ∈ P, ∃ h ∈ H, x = p * h}
  have h1L : ∀ h ∈ H, h ∈ L := fun h hh => ⟨1, Or.inl rfl, h, hh, (one_mul h).symm⟩
  have hwalk : ∀ t ∈ T, ∀ h ∈ H, ∀ i, endPoint ((l t).take i) 1 * h ∈ L := by
    intro t ht h hh i
    refine ⟨_, Or.inr (Set.mem_biUnion ht ⟨min i (l t).length, by simp, rfl⟩), h, hh, ?_⟩
    simp only
    rcases le_total i (l t).length with hi | hi
    · rw [min_eq_left hi]
    · rw [min_eq_right hi, List.take_length, List.take_of_length_le hi]
  -- the relation of being joined by a walk inside
  let R : K → K → Prop := fun a b => ∃ w : List K, (∀ s ∈ w, s ∈ S) ∧ endPoint w a = b ∧
    ∀ i, endPoint (w.take i) a ∈ L
  have htrans : ∀ {a b c}, R a b → R b c → R a c := by
    rintro a b c ⟨u, hu, rfl, hui⟩ ⟨v, hv, rfl, hvi⟩
    refine ⟨u ++ v, fun s hs => (List.mem_append.1 hs).elim (hu s) (hv s), endPoint_append _ _ _,
      fun i => ?_⟩
    rw [List.take_append, endPoint_append]
    rcases le_total i u.length with hi | hi
    · simpa [Nat.sub_eq_zero_of_le hi, endPoint] using hui i
    · rw [List.take_of_length_le hi]
      exact hvi _
  have hrev : ∀ {a b}, R a b → R b a := by
    rintro a b ⟨u, hu, rfl, hui⟩
    induction u generalizing a with
    | nil => exact ⟨[], by simp, rfl, fun i => by simpa [endPoint] using hui 0⟩
    | cons s u ih =>
      have h1 : R (endPoint u (s * a)) (s * a) := ih (fun t ht => hu t (by simp [ht])) fun i => by
        simpa [endPoint] using hui (i + 1)
      refine htrans (b := s * a) h1 ⟨[s⁻¹], by simp [hSinv s (hu s (by simp))], by simp [endPoint],
        fun i => ?_⟩
      rcases i with _ | i
      · simpa [endPoint] using hui 1
      · simpa [endPoint] using hui 0
  have hstep : ∀ t ∈ T, ∀ h ∈ H, R h (t * h) := fun t ht h hh =>
    ⟨l t, hl t, by conv_lhs => rw [← one_mul h, endPoint_mul_right, hle],
      fun i => by simpa [← endPoint_mul_right] using hwalk t ht h hh i⟩
  have hgrp : ∀ g ∈ H, ∀ h ∈ H, R h (g * h) := by
    intro g hg
    rw [← hT] at hg
    induction hg using Subgroup.closure_induction with
    | mem t ht => exact hstep t ht
    | one =>
      exact fun h hh => ⟨[], by simp, (one_mul h).symm, fun i => by simpa [endPoint] using h1L h hh⟩
    | mul a b ha hb iha ihb =>
      intro h hh
      rw [mul_assoc]
      exact htrans (ihb h hh) (iha _ (mul_mem (hT ▸ hb) hh))
    | inv a ha ih =>
      intro h hh
      exact hrev (by simpa using ih (a⁻¹ * h) (mul_mem (inv_mem (hT ▸ ha)) hh))
  have hto : ∀ x ∈ L, ∃ h ∈ H, R h x := by
    rintro x ⟨p, hp, h, hh, rfl⟩
    refine ⟨h, hh, ?_⟩
    rcases hp with rfl | hp
    · rw [one_mul]
      exact ⟨[], by simp, rfl, fun i => by simpa [endPoint] using h1L h hh⟩
    · obtain ⟨t, ht, i, -, rfl⟩ := Set.mem_iUnion₂.1 hp
      refine ⟨(l t).take i, fun s hs => hl t s (List.mem_of_mem_take hs),
        by conv_lhs => rw [← one_mul h, endPoint_mul_right], fun j => ?_⟩
      rw [List.take_take]
      simpa [← endPoint_mul_right] using hwalk t ht h hh (min j i)
  refine ⟨L, fun a ha b hb => ?_, h1L 1 (one_mem H), fun h hh => ?_, ?_⟩
  · obtain ⟨h, hh, hra⟩ := hto a ha
    obtain ⟨k, hk, hrb⟩ := hto b hb
    exact htrans (hrev hra) (htrans (by simpa using hgrp (k * h⁻¹) (mul_mem hk (inv_mem hh)) h hh)
      hrb)
  · ext x
    constructor
    · rintro ⟨_, ⟨p, hp, h', hh', rfl⟩, rfl⟩
      exact ⟨p, hp, h' * h, mul_mem hh' hh, mul_assoc _ _ _⟩
    · rintro ⟨p, hp, h', hh', rfl⟩
      exact ⟨p * (h' * h⁻¹), ⟨p, hp, _, mul_mem hh' (inv_mem hh), rfl⟩, by simp [mul_assoc]⟩
  · refine (hPfin.image (QuotientGroup.mk : K → K ⧸ H)).subset ?_
    rintro _ ⟨_, ⟨p, hp, h, hh, rfl⟩, rfl⟩
    exact ⟨p, hp, QuotientGroup.eq.2 (by simpa using hh)⟩

/-- The cosets met within a bounded distance of the base are finitely many. -/
theorem finite_image_near (hLfin : ((QuotientGroup.mk : K → K ⧸ H) '' L).Finite) (r : ℕ) :
    ((QuotientGroup.mk : K → K ⧸ H) '' {g | ∃ x ∈ L, Near S r x g}).Finite := by
  refine (hLfin.biUnion fun q _ =>
    (finite_near S r q.out).image (QuotientGroup.mk : K → K ⧸ H)).subset ?_
  rintro _ ⟨g, ⟨x, hx, hn⟩, rfl⟩
  have hh : (QuotientGroup.mk x : K ⧸ H).out⁻¹ * x ∈ H :=
    QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
  refine Set.mem_biUnion ⟨x, hx, rfl⟩ ⟨g * ((QuotientGroup.mk x : K ⧸ H).out⁻¹ * x)⁻¹,
    by simpa using hn.mul_right ((QuotientGroup.mk x : K ⧸ H).out⁻¹ * x)⁻¹,
    QuotientGroup.eq.2 (by simpa using hh)⟩

/-- Two cuts of sets of cosets with one pattern: if one side has finite image, so has the other,
and it is no larger. -/
theorem FarCut.finite_image_of_pattern_eq
    (hgen : ∀ g : K, ∃ l : List K, (∀ s ∈ l, s ∈ S) ∧ endPoint l 1 = g) (hne : L.Nonempty)
    (hρ : 1 ≤ ρ) (hSinv : ∀ s ∈ S, s⁻¹ ∈ S) (hL : ∀ h ∈ H, (· * h) '' L = L)
    {c c' : FarCut S ρ L} {Ω Ω' : Set (K ⧸ H)}
    (hΩ : Ω.Finite) (hA : (exits S Ω).ncard ≤ A) (hset : c.set = QuotientGroup.mk ⁻¹' Ω)
    (hΩ' : Ω'.Finite) (hA' : (exits S Ω').ncard ≤ A) (hset' : c'.set = QuotientGroup.mk ⁻¹' Ω')
    (heq : c.pattern H ((2 * A + 3) * ρ) = c'.pattern H ((2 * A + 3) * ρ))
    (hfin : ((QuotientGroup.mk : K → K ⧸ H) '' c.side).Finite) :
    ((QuotientGroup.mk : K → K ⧸ H) '' c'.side).Finite ∧
      ((QuotientGroup.mk : K → K ⧸ H) '' c'.side).ncard ≤
        ((QuotientGroup.mk : K → K ⧸ H) '' c.side).ncard := by
  have hi : ∀ h ∈ H, (· * h) '' c.set = c.set := fun h hh => by
    rw [hset, image_mul_right_preimage Ω hh]
  have hi' : ∀ h ∈ H, (· * h) '' c'.set = c'.set := fun h hh => by
    rw [hset', image_mul_right_preimage Ω' hh]
  have b := ncard_image_le_exits S hΩ (hset ▸ c.cls_subset_boundary)
  have b' := ncard_image_le_exits S hΩ' (hset' ▸ c'.cls_subset_boundary)
  obtain ⟨hside, hstab⟩ := exists_translation hgen hρ hSinv hi b.1 (b.2.trans hA) hi' b'.1
    (b'.2.trans hA') heq
  set k := c.pt⁻¹ * c'.pt
  let rep : K ⧸ H → K := fun y => if hy : y ∈ QuotientGroup.mk '' c.side then hy.choose else 1
  have hsub : (QuotientGroup.mk : K → K ⧸ H) '' c'.side ⊆
      (fun y => ((rep y * k : K) : K ⧸ H)) '' ((QuotientGroup.mk : K → K ⧸ H) '' c.side) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hside] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    have hy : ((z : K) : K ⧸ H) ∈ QuotientGroup.mk '' c.side := ⟨z, hz, rfl⟩
    have hrep : rep z ∈ c.side ∧ ((rep z : K) : K ⧸ H) = z := by
      simp only [rep, dif_pos hy]
      exact hy.choose_spec
    refine ⟨_, hy, QuotientGroup.eq.2 ?_⟩
    have hh : (rep z)⁻¹ * z ∈ H := QuotientGroup.eq.1 hrep.2
    have hu := mem_stab_of_mem_side hgen hne hρ hi hL hh hrep.1 (by simpa using hz)
    have := ((hstab (k⁻¹ * ((rep z)⁻¹ * z) * k)).2 (by simpa [mul_assoc] using hu)).1
    simpa [mul_assoc] using this
  exact ⟨(hfin.image _).subset hsub,
    (Set.ncard_le_ncard hsub (hfin.image _)).trans (Set.ncard_image_le hfin)⟩

/-- Two flips keep a parity. -/
theorem ite_add_ite_flip {p q p' q' : Prop} (h : p ↔ ¬ q) (h' : p' ↔ ¬ q') (x : ZMod 2) :
    (if p then (1 : ZMod 2) else 0) + ((if p' then 1 else 0) + x) =
      (if q then 1 else 0) + ((if q' then 1 else 0) + x) := by
  have h11 : ∀ x : ZMod 2, 1 + (1 + x) = x := by decide
  by_cases hp : p <;> by_cases hp' : p' <;> by_cases hq : q <;> by_cases hq' : q' <;>
    simp_all

/-- A step across one set of a family and across `Ω` keeps the total parity. -/
theorem parity_eq {ι Y : Type*} {C : Finset ι} {T : ι → Set Y} {Ω : Set Y} {z w : Y} {y₀ : ι}
    (hy₀ : y₀ ∈ C) (hflip : ∀ y ∈ C, (z ∈ T y ↔ w ∉ T y) ↔ y = y₀) (hΩ : ¬ (z ∈ Ω ↔ w ∈ Ω)) :
    (if z ∈ Ω then (1 : ZMod 2) else 0) + ∑ y ∈ C, (if z ∈ T y then 1 else 0) =
      (if w ∈ Ω then 1 else 0) + ∑ y ∈ C, if w ∈ T y then 1 else 0 := by
  have hrest : ∀ y ∈ C.erase y₀, (z ∈ T y ↔ w ∈ T y) := fun y hy => by
    have h1 := hflip y (Finset.mem_of_mem_erase hy)
    have h2 := Finset.ne_of_mem_erase hy
    tauto
  rw [← Finset.add_sum_erase C _ hy₀, ← Finset.add_sum_erase C _ hy₀,
    Finset.sum_congr rfl fun y hy => (if_congr (hrest y hy) rfl rfl)]
  exact ite_add_ite_flip (by tauto) ((hflip y₀ hy₀).2 rfl) _

/-- **Infinite far sides.** -/
theorem exists_far_infinite_side (hS : IsSimplyConnectedWithin S ρ) (hSinv : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : ∀ g : K, ∃ l : List K, (∀ s ∈ l, s ∈ S) ∧ endPoint l 1 = g) (hρ : 1 ≤ ρ)
    (hlink : Linked S L) (hne : L.Nonempty) (hL : ∀ h ∈ H, (· * h) '' L = L)
    (hLfin : ((QuotientGroup.mk : K → K ⧸ H) '' L).Finite) {G G' : Set (K ⧸ H)} (hG : G.Infinite)
    (hswallow : ∀ F : Finset (K ⧸ H), ↑F ⊆ G →
      ∃ Ω : Set (K ⧸ H), Ω.Finite ∧ ↑F ⊆ Ω ∧ Ω ⊆ G' ∧ (exits S Ω).ncard ≤ A) (R : ℕ) :
    ∃ Ω : Set (K ⧸ H), Ω.Finite ∧ Ω ⊆ G' ∧ (exits S Ω).ncard ≤ A ∧
      ∃ c : FarCut S ρ L, c.set = QuotientGroup.mk ⁻¹' Ω ∧ c.IsFar R ∧
        ((QuotientGroup.mk : K → K ⧸ H) '' c.side).Infinite := by
  by_contra hcon
  push Not at hcon
  -- the sizes of far sides are bounded by their patterns
  obtain ⟨M, hM⟩ : ∃ M, ∀ Ω : Set (K ⧸ H), Ω.Finite → Ω ⊆ G' → (exits S Ω).ncard ≤ A →
      ∀ c : FarCut S ρ L, c.set = QuotientGroup.mk ⁻¹' Ω → c.IsFar R →
        ((QuotientGroup.mk : K → K ⧸ H) '' c.side).ncard ≤ M := by
    let Q : Set K × Set K × Set K × Set K → Prop := fun P =>
      ∃ c : FarCut S ρ L, ∃ Ω : Set (K ⧸ H), Ω.Finite ∧ Ω ⊆ G' ∧ (exits S Ω).ncard ≤ A ∧
        c.set = QuotientGroup.mk ⁻¹' Ω ∧ c.IsFar R ∧ c.pattern H ((2 * A + 3) * ρ) = P
    let size : Set K × Set K × Set K × Set K → ℕ := fun P =>
      if h : Q P then ((QuotientGroup.mk : K → K ⧸ H) '' h.choose.side).ncard else 0
    refine ⟨(FarCut.finite_range_pattern (S := S) (ρ := ρ) (L := L) H
      ((2 * A + 3) * ρ)).toFinset.sup size, fun Ω hΩ hΩG hA c hset hfar => ?_⟩
    have hQ : Q (c.pattern H ((2 * A + 3) * ρ)) := ⟨c, Ω, hΩ, hΩG, hA, hset, hfar, rfl⟩
    obtain ⟨Ω', hΩ', hΩG', hA', hset', hfar', heq⟩ := hQ.choose_spec
    refine le_trans ?_ (Finset.le_sup (f := size)
      (show c.pattern H ((2 * A + 3) * ρ) ∈ _ from (Set.Finite.mem_toFinset _).2 ⟨c, rfl⟩))
    simp only [size, dif_pos hQ]
    exact (FarCut.finite_image_of_pattern_eq hgen hne hρ hSinv hL hΩ' hA' hset' hΩ hA hset heq
      (hcon Ω' hΩ' hΩG' hA' _ hset' hfar')).2
  -- the fixed finite set
  set r₀ := R + (A + 1) * ρ + ρ
  set N := (QuotientGroup.mk : K → K ⧸ H) '' {g | ∃ x ∈ L, Near S r₀ x g} with hN
  have hNfin : N.Finite := finite_image_near hLfin r₀
  let comp : K ⧸ H → Set (K ⧸ H) := fun y => {z | Joined S Nᶜ y z}
  set W := N ∪ ⋃ y ∈ {y | (∃ x ∈ N, ∃ s ∈ S, y = s • x) ∧ (comp y).Finite}, comp y
  have hWfin : W.Finite := by
    refine hNfin.union (Set.Finite.biUnion ?_ fun y hy => hy.2)
    refine ((S.finite_toSet.prod hNfin).image fun e => e.1 • e.2).subset ?_
    rintro y ⟨⟨x, hx, s, hs, rfl⟩, -⟩
    exact ⟨(s, x), ⟨hs, hx⟩, rfl⟩
  have houtside : ∀ y, y ∉ W → (comp y).Infinite := by
    intro y hyW hfin
    obtain ⟨x₀, hx₀⟩ := hne
    have hx₀N : (x₀ : K ⧸ H) ∈ N := ⟨x₀, ⟨x₀, hx₀, near_refl _ _ _⟩, rfl⟩
    induction y using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨w, hw, hwe⟩ := FarCut.exists_walk hgen g x₀
      -- the first point of the walk next to `N`
      have key : ∀ (w : List K) (g : K), (∀ s ∈ w, s ∈ S) → ((g : K) : K ⧸ H) ∉ N →
          ((endPoint w g : K) : K ⧸ H) ∈ N →
          ∃ z, Joined S Nᶜ ((g : K) : K ⧸ H) z ∧ ∃ x ∈ N, ∃ s ∈ S, z = s • x := by
        intro w
        induction w with
        | nil => exact fun g _ hg he => absurd he hg
        | cons s w ih =>
          intro g hw hg he
          by_cases h : ((s * g : K) : K ⧸ H) ∈ N
          · refine ⟨_, Relation.EqvGen.refl _, _, h, s⁻¹, hSinv s (hw s (by simp)), ?_⟩
            change _ = ((s⁻¹ * (s * g) : K) : K ⧸ H)
            rw [inv_mul_cancel_left]
          · obtain ⟨z, hz, hz'⟩ := ih (s * g) (fun t ht => hw t (by simp [ht])) h he
            exact ⟨z, (Relation.EqvGen.rel ((g : K) : K ⧸ H) ((s * g : K) : K ⧸ H)
              ⟨hg, h, s, hw s (by simp), rfl⟩).trans _ _ _ hz, hz'⟩
      obtain ⟨z, hz, hz'⟩ := key w g hw (fun h => hyW (Or.inl h)) (hwe ▸ hx₀N)
      have hcomp : comp z = comp (g : K ⧸ H) := by
        ext v
        exact ⟨fun hv => hz.trans _ _ _ hv, fun hv => (hz.symm _ _).trans _ _ _ hv⟩
      exact hyW (Or.inr (Set.mem_biUnion ⟨hz', hcomp ▸ hfin⟩ (hz.symm _ _)))
  -- a finite part of `G` too large to be swallowed
  obtain ⟨F, hFG, hFcard⟩ := hG.exists_subset_card_eq (W.ncard + A * M + 1)
  obtain ⟨Ω, hΩ, hFΩ, hΩG, hA⟩ := hswallow F hFG
  set Ωp : Set K := QuotientGroup.mk ⁻¹' Ω with hΩp
  have hinv : ∀ h ∈ H, (· * h) '' Ωp = Ωp := fun h hh => image_mul_right_preimage Ω hh
  -- the far classes
  let far : Set (K ⧸ H) := {y | ∃ g : K, (g : K ⧸ H) = y ∧ g ∈ boundary S Ωp ∧
    ∀ x ∈ L, ∀ z ∈ component S ρ Ωp g, ¬ Near S R x z}
  have hfarfin : far.Finite :=
    ((finite_exits S hΩ).image Prod.snd).subset fun y ⟨g, hy, hg, _⟩ =>
      image_boundary_preimage S Ω ⟨g, hg, hy⟩
  choose cut hcutset hcutpt using fun y : far => FarCut.exists_farCut hS hSinv hlink
    y.2.choose_spec.2.1 (Set.disjoint_left.2 fun x hx hxc =>
      y.2.choose_spec.2.2 x hx x hxc (near_refl _ _ _))
  have hcutfar : ∀ y : far, (cut y).IsFar R := fun y x hx z hz => by
    refine y.2.choose_spec.2.2 x hx z ?_
    have : (cut y).cls = component S ρ Ωp y.2.choose := by
      rw [FarCut.cls, hcutset, hcutpt]
    exact this ▸ hz
  -- one cut for each image of a class
  let img : far → Set (K ⧸ H) := fun y => QuotientGroup.mk '' (cut y).cls
  let pick : Set (K ⧸ H) → Option far := fun T =>
    if h : ∃ y, img y = T then some h.choose else none
  set C : Finset far := (hfarfin.toFinset.attach.image
    fun y => ((⟨y.1, hfarfin.mem_toFinset.1 y.2⟩ : far))).filter
      (fun y => pick (img y) = some y) with hC
  have hCcard : C.card ≤ A := by
    refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_attach, ← Set.ncard_eq_toFinset_card _ hfarfin]
    refine le_trans ?_ ((Set.ncard_image_le (f := Prod.snd) (finite_exits S hΩ)).trans hA)
    exact Set.ncard_le_ncard (fun y ⟨g, hy, hg, _⟩ => image_boundary_preimage S Ω ⟨g, hg, hy⟩)
      ((finite_exits S hΩ).image _)
  let T : far → Set (K ⧸ H) := fun y => QuotientGroup.mk '' (cut y).side
  let f : K ⧸ H → ZMod 2 := fun z =>
    (if z ∈ Ω then 1 else 0) + ∑ y ∈ C, if z ∈ T y then 1 else 0
  have hTfin : ∀ y : far, (T y).Finite := fun y => hcon Ω hΩ hΩG hA _ (hcutset y) (hcutfar y)
  -- `f` changes only at `N`
  have hconst : ∀ z ∉ N, ∀ s ∈ S, s • z ∉ N → f z = f (s • z) := by
    intro z hz s hs hsz
    by_cases hcr : z ∈ Ω ↔ s • z ∈ Ω
    · have hno : ∀ y ∈ C, (z ∈ T y ↔ s • z ∈ T y) := by
        intro y _
        have h := FarCut.image_step_iff hgen hne hρ (hcutset y) hL hs z
        by_contra hne'
        rcases h.1 (by tauto) with ⟨a, b, -⟩ | ⟨a, b, -⟩
        exacts [b (hcr.1 a), a (hcr.2 b)]
      simp only [f]
      congr 1
      · simp [hcr]
      · exact Finset.sum_congr rfl fun y hy => by simp [hno y hy]
    · -- the inner end of the step lies in exactly one far class
      obtain ⟨i, hi, hiΩ, hiN, hib⟩ : ∃ i : K, ((i : K ⧸ H) = z ∨ (i : K ⧸ H) = s • z) ∧
          (i : K ⧸ H) ∈ Ω ∧ (i : K ⧸ H) ∉ N ∧ i ∈ boundary S Ωp := by
        induction z using QuotientGroup.induction_on with
        | H g =>
          by_cases hg : (g : K ⧸ H) ∈ Ω
          · refine ⟨g, Or.inl rfl, hg, hz, hg, s, hs, fun h => hcr (iff_of_true hg h)⟩
          · have hsg : ((s * g : K) : K ⧸ H) ∈ Ω :=
              not_not.1 fun h => hcr (iff_of_false hg h)
            exact ⟨s * g, Or.inr rfl, hsg, hsz, hsg, s⁻¹, hSinv s hs, by
              simpa [Ωp] using hg⟩
      -- classes away from `N` are far
      have hfari : ∀ x ∈ L, ∀ w ∈ component S ρ Ωp i, ¬ Near S R x w := by
        intro x hx w hw hnear
        obtain ⟨c₀, hc₀, hc₀'⟩ := FarCut.exists_farCut hS hSinv
          (L := (∅ : Set K)) (fun a ha => ha.elim)
          (component_subset_boundary hib hw) (Set.empty_disjoint _)
        have hinv₀ : ∀ h ∈ H, (· * h) '' c₀.set = c₀.set := hc₀ ▸ hinv
        have hb := ncard_image_le_exits S hΩ (hc₀ ▸ c₀.cls_subset_boundary)
        have hiw : i ∈ c₀.cls := by
          rw [FarCut.cls, hc₀, hc₀']
          exact hw.symm _ _
        obtain ⟨v, hv, -, hn⟩ := FarCut.exists_mul_mem_of_mem_cls hinv₀ hSinv hb.1
          (hb.2.trans hA) hiw
        have hvH : v ∈ H := c₀.stab_le H ((Subgroup.closure_le _).2 (fun u hu => hu.1) hv)
        refine hiN ⟨i * v⁻¹, ⟨x, hx, ?_⟩, QuotientGroup.eq.2 (by simpa using hvH)⟩
        rw [hc₀'] at hn
        exact (hnear.trans hn).mono (Nat.le_add_right _ _)
      have hifar : (i : K ⧸ H) ∈ far := ⟨i, rfl, hib, hfari⟩
      have himg : ∀ y : far, (i : K ⧸ H) ∈ img y →
          img y = QuotientGroup.mk '' component S ρ Ωp i := by
        rintro y ⟨x, hx, hxi⟩
        have hh : x⁻¹ * i ∈ H := QuotientGroup.eq.1 hxi
        have he : component S ρ Ωp i = (· * (x⁻¹ * i)) '' (cut y).cls := by
          rw [FarCut.cls, ← component_eq_of_mem hx, hcutset, ← component_image_mul_right,
            hinv _ hh, mul_inv_cancel_left]
        rw [he, Set.image_image]
        refine Set.image_congr fun w _ => ?_
        exact QuotientGroup.eq.2 (by simpa using hh)
      have hiimg : (i : K ⧸ H) ∈ img ⟨_, hifar⟩ := by
        refine ⟨(cut ⟨_, hifar⟩).pt, (cut _).pt_mem_cls, ?_⟩
        rw [hcutpt]
        exact hifar.choose_spec.1
      obtain ⟨y₀, hy₀C, hy₀i⟩ : ∃ y₀ ∈ C, (i : K ⧸ H) ∈ img y₀ := by
        have hex : ∃ y, img y = img ⟨_, hifar⟩ := ⟨_, rfl⟩
        refine ⟨hex.choose, Finset.mem_filter.2 ⟨Finset.mem_image.2
          ⟨⟨hex.choose.1, hfarfin.mem_toFinset.2 hex.choose.2⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩,
          hex.choose_spec.symm ▸ hiimg⟩
        rw [hex.choose_spec]
        exact dif_pos hex
      have honly : ∀ y ∈ C, (i : K ⧸ H) ∈ img y → y = y₀ := by
        intro y hy hyi
        have h1 := (Finset.mem_filter.1 hy).2
        rw [(himg y hyi).trans (himg y₀ hy₀i).symm, (Finset.mem_filter.1 hy₀C).2] at h1
        exact (Option.some.inj h1).symm
      have hflip : ∀ y ∈ C, ((z ∈ T y ↔ s • z ∉ T y) ↔ y = y₀) := by
        intro y hy
        rw [FarCut.image_step_iff hgen hne hρ (hcutset y) hL hs z]
        constructor
        · rintro (⟨a, b, h⟩ | ⟨a, b, h⟩) <;> rcases hi with e | e
          · exact honly y hy (e ▸ h)
          · exact absurd (e ▸ hiΩ) b
          · exact absurd (e ▸ hiΩ) a
          · exact honly y hy (e ▸ h)
        · rintro rfl
          rcases hi with e | e
          · exact Or.inl ⟨e ▸ hiΩ, fun h => hcr (iff_of_true (e ▸ hiΩ) h), e ▸ hy₀i⟩
          · exact Or.inr ⟨fun h => hcr (iff_of_true h (e ▸ hiΩ)), e ▸ hiΩ, e ▸ hy₀i⟩
      exact parity_eq hy₀C hflip hcr
  have hcover : Ω ⊆ W ∪ ⋃ y ∈ C, T y := by
    intro z hz
    by_contra hout
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hout
    obtain ⟨hzW, hzT⟩ := hout
    have hsupp : {w | f w ≠ 0}.Finite := by
      refine (hΩ.union (C.finite_toSet.biUnion fun y _ => hTfin y)).subset fun w hw => ?_
      by_contra hw'
      simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hw'
      refine hw ?_
      simp only [f]
      rw [if_neg hw'.1, zero_add]
      exact Finset.sum_eq_zero fun y hy => if_neg (hw'.2 y hy)
    have hf1 : f z = 1 := by
      simp only [f]
      rw [if_pos hz, Finset.sum_eq_zero fun y hy => if_neg (hzT y hy), add_zero]
    refine houtside z hzW (hsupp.subset fun w hw => ?_)
    have := Joined.iff_of_step (P := fun v => f v = 1)
      (fun a ha s hs hsa => by rw [hconst a ha s hs hsa]) hw
    simp [this.1 hf1]
  have hU : (W ∪ ⋃ y ∈ C, T y).Finite :=
    hWfin.union (C.finite_toSet.biUnion fun y _ => hTfin y)
  have h1 : F.card ≤ W.ncard + A * M := by
    rw [← Set.ncard_coe_finset]
    refine (Set.ncard_le_ncard (hFΩ.trans hcover) hU).trans ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add_left (le_trans (C.set_ncard_biUnion_le T) ?_) _))
    calc ∑ y ∈ C, (T y).ncard ≤ ∑ _y ∈ C, M :=
          Finset.sum_le_sum fun y _ => hM Ω hΩ hΩG hA _ (hcutset y) (hcutfar y)
      _ ≤ A * M := by
        rw [Finset.sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right M hCcard
  omega

end LowDimensionalTopology
