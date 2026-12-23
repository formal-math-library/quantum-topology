import Canon.Other.Proofs.Knot.Diagram.Cable
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Logic.Relation

/-!
# Points placed on subdivided circles

A permutation of finitely many points is a family of subdivided circles. An injective map places
points on them, and the first return gives the cyclic orders of the placed points. Sliding one
placed point to a free neighbour keeps the orders; slides make room next to a point or bring
neighbours together, and any placement extends to more points once there is room on every circle.
-/

noncomputable section

open Function
open Equiv (swap)

namespace Canon

variable {P X Y : Type} {τ : Equiv.Perm P} {f : X → P} {g : Equiv.Perm X}

/-- The map `f` is injective and `g` sends each point to the one whose image comes next along
`τ`. -/
structure IsFirstReturn (τ : Equiv.Perm P) (f : X → P) (g : Equiv.Perm X) : Prop where
  injective : Injective f
  exists_iterate : ∀ x, ∃ k, 0 < k ∧ τ^[k] (f x) = f (g x) ∧
    ∀ j, 0 < j → j < k → τ^[j] (f x) ∉ Set.range f

/-- A point placed by `f` moves to the next point, which is free. -/
def IsPointSlide (τ : Equiv.Perm P) (f f' : X → P) : Prop :=
  ∃ x, τ (f x) ∉ Set.range f ∧ ∀ z, f z ≠ f x ∧ f' z = f z ∨ f z = f x ∧ f' z = τ (f x)

namespace IsFirstReturn

variable (h : IsFirstReturn τ f g)

include h

theorem eq_of_iterate {x y : X} {k : ℕ} (hk : 0 < k) (he : τ^[k] (f x) = f y)
    (hj : ∀ j, 0 < j → j < k → τ^[j] (f x) ∉ Set.range f) : g x = y := by
  obtain ⟨l, hl, hl', hlj⟩ := h.exists_iterate x
  rcases lt_trichotomy k l with hkl | rfl | hkl
  · exact absurd ⟨y, he.symm⟩ (hlj k hk hkl)
  · exact h.injective (hl'.symm.trans he)
  · exact absurd ⟨g x, hl'.symm⟩ (hj l hl hkl)

theorem apply_eq_of_next {x y : X} (hn : τ (f x) = f y) : g x = y :=
  h.eq_of_iterate one_pos hn fun j hj hj' => absurd hj (by omega)

theorem unique {g' : Equiv.Perm X} (h' : IsFirstReturn τ f g') : g = g' :=
  Equiv.ext fun x => by
    obtain ⟨k, hk, he, hj⟩ := h'.exists_iterate x
    exact h.eq_of_iterate hk he hj

/-- Going along `τ` from a placed point to another passes through the iterates of the first
return. -/
theorem exists_iterate_eq {x y : X} {n : ℕ} (hn : τ^[n] (f x) = f y) : ∃ m, g^[m] x = y := by
  induction n using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    obtain ⟨k, hk, hk', hj⟩ := h.exists_iterate x
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · exact ⟨0, h.injective hn⟩
    by_cases hkn : k ≤ n
    · obtain ⟨m, hm⟩ := ih (n - k) (by omega) (x := g x)
        (by rw [← hk', ← iterate_add_apply, Nat.sub_add_cancel hkn]; exact hn)
      exact ⟨m + 1, by rwa [iterate_succ_apply]⟩
    · exact absurd ⟨y, hn.symm⟩ (hj n hn0 (by omega))

/-- The `l`th next placed point is reached along `τ`, meeting only the placed points before it. -/
theorem iterate_split (x : X) (l : ℕ) :
    ∃ n, τ^[n] (f x) = f (g^[l] x) ∧ (n = 0 ↔ l = 0) ∧
      ∀ j z, 0 < j → j < n → τ^[j] (f x) = f z → ∃ i, 0 < i ∧ i < l ∧ g^[i] x = z := by
  induction l with
  | zero => exact ⟨0, rfl, Iff.rfl, fun j z hj hj' => absurd hj' (by omega)⟩
  | succ l ih =>
    obtain ⟨n, hn, hn0, hnj⟩ := ih
    obtain ⟨k, hk, hk', hkj⟩ := h.exists_iterate (g^[l] x)
    refine ⟨k + n, by rw [iterate_add_apply, hn, hk', iterate_succ_apply'], by omega,
      fun j z hj0 hj he => ?_⟩
    rcases lt_trichotomy j n with hjn | rfl | hjn
    · obtain ⟨i, h₁, h₂, h₃⟩ := hnj j z hj0 hjn he
      exact ⟨i, h₁, by omega, h₃⟩
    · exact ⟨l, by omega, by omega, h.injective (hn.symm.trans he)⟩
    · refine absurd ⟨z, ?_⟩ (hkj (j - n) (by omega) (by omega))
      rw [← hn, ← iterate_add_apply, Nat.sub_add_cancel hjn.le, he]

/-- First returns compose. -/
theorem comp {e : Y → X} {g' : Equiv.Perm Y} (he : IsFirstReturn g e g') :
    IsFirstReturn τ (f ∘ e) g' := by
  refine ⟨h.injective.comp he.injective, fun y => ?_⟩
  obtain ⟨l, hl, hl', hlj⟩ := he.exists_iterate y
  obtain ⟨n, hn, hn0, hnj⟩ := h.iterate_split (e y) l
  refine ⟨n, by omega, by rw [comp_apply, hn, hl', comp_apply], fun j hj0 hj ⟨z, hz⟩ => ?_⟩
  obtain ⟨i, h₁, h₂, h₃⟩ := hnj j (e z) hj0 hj hz.symm
  exact hlj i h₁ h₂ ⟨z, h₃.symm⟩

/-- Renaming the placed points. -/
theorem reindex (σ : Y ≃ X) : IsFirstReturn τ (f ∘ σ) ((σ.trans g).trans σ.symm) := by
  refine ⟨h.injective.comp σ.injective, fun y => ?_⟩
  obtain ⟨k, hk, hk', hj⟩ := h.exists_iterate (σ y)
  exact ⟨k, hk, by simpa using hk', fun j hj0 hjk => by
    rw [EquivLike.range_comp]; exact hj j hj0 hjk⟩

/-- A slide keeps the cyclic orders. -/
theorem slide {f' : X → P} (hs : IsPointSlide τ f f') : IsFirstReturn τ f' g := by
  obtain ⟨x, hr, hf'⟩ := hs
  set r := τ (f x) with hr'
  have hx : f' x = r := ((hf' x).resolve_left fun hh => hh.1 rfl).2
  have hne : ∀ z, z ≠ x → f' z = f z := fun z hz =>
    ((hf' z).resolve_right fun hh => hz (h.injective hh.1)).2
  have hinj : Injective f' := fun a b hab => by
    rcases eq_or_ne a x with ha | ha <;> rcases eq_or_ne b x with hb | hb
    · exact ha.trans hb.symm
    · rw [ha, hx, hne b hb] at hab; exact absurd ⟨b, hab.symm⟩ hr
    · rw [hb, hx, hne a ha] at hab; exact absurd ⟨a, hab⟩ hr
    · exact h.injective (by rwa [hne a ha, hne b hb] at hab)
  have hrange : ∀ p, p ∈ Set.range f' → p = r ∨ p ∈ Set.range f := by
    rintro p ⟨z, rfl⟩
    rcases eq_or_ne z x with rfl | hz
    · exact Or.inl hx
    · exact Or.inr ⟨z, (hne z hz).symm⟩
  refine ⟨hinj, fun z => ?_⟩
  obtain ⟨k, hk, hk', hj⟩ := h.exists_iterate z
  rcases eq_or_ne z x with rfl | hz
  · have hk2 : k ≠ 1 := fun hk1 => hr ⟨g z, by rw [← hk', hk1]; rfl⟩
    have hshift : ∀ j, τ^[j] r = τ^[j + 1] (f z) := fun j => (iterate_succ_apply _ _ _).symm
    rw [hx]
    by_cases hgz : g z = z
    · refine ⟨k, hk, ?_, fun j hj0 hjk hp => ?_⟩
      · rw [hgz, hx]
        show τ^[k] (τ (f z)) = τ (f z)
        rw [← iterate_succ_apply, iterate_succ_apply', hk', hgz]
      · rcases hrange _ hp with hp | hp
        · rw [hshift, hr', iterate_succ_apply'] at hp
          exact hj j hj0 hjk ⟨z, (τ.injective hp).symm⟩
        · rcases lt_or_eq_of_le (Nat.succ_le_of_lt hjk) with h2 | h2
          · exact hj (j + 1) (by omega) h2 (hshift j ▸ hp)
          · obtain ⟨w, hw⟩ := hp
            rw [hshift, show j + 1 = k from h2, hk', hgz] at hw
            obtain rfl := h.injective hw
            obtain ⟨v, hv⟩ : τ^[j] r ∈ Set.range f' := by assumption
            rcases eq_or_ne v w with rfl | hv'
            · rw [hx, hshift, show j + 1 = k from h2, hk', hgz] at hv
              exact hr ⟨v, hv.symm⟩
            · rw [hne v hv', hshift, show j + 1 = k from h2, hk', hgz] at hv
              exact hv' (h.injective hv)
    · refine ⟨k - 1, by omega, ?_, fun j hj0 hjk hp => ?_⟩
      · rw [hne _ hgz, hshift, Nat.sub_add_cancel hk, hk']
      · rcases hrange _ hp with hp | hp
        · rw [hshift, hr', iterate_succ_apply'] at hp
          exact hj j hj0 (by omega) ⟨z, (τ.injective hp).symm⟩
        · exact hj (j + 1) (by omega) (by omega) (hshift j ▸ hp)
  · rw [hne z hz]
    have hnr : ∀ j, 0 < j → j ≤ k → τ^[j] (f z) ≠ r := fun j hj0 hjk he => by
      rw [hr', ← Nat.sub_add_cancel hj0, iterate_succ_apply'] at he
      rcases Nat.eq_zero_or_pos (j - 1) with h0 | h0
      · rw [h0] at he
        exact hz (h.injective (τ.injective he))
      · exact hj (j - 1) h0 (by omega) ⟨x, (τ.injective he).symm⟩
    by_cases hgz : g z = x
    · refine ⟨k + 1, by omega, by rw [iterate_succ_apply', hk', hgz, hx], fun j hj0 hjk hp => ?_⟩
      rcases hrange _ hp with hp | hp
      · exact hnr j hj0 (by omega) hp
      · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hjk) with h2 | h2
        · exact hj j hj0 h2 hp
        · obtain ⟨v, hv⟩ : τ^[j] (f z) ∈ Set.range f' := by assumption
          rw [h2, hk', hgz] at hv
          rcases eq_or_ne v x with rfl | hv'
          · exact hr ⟨v, (hx ▸ hv).symm⟩
          · exact hv' (h.injective (hne v hv' ▸ hv))
    · exact ⟨k, hk, by rw [hk', hne _ hgz], fun j hj0 hjk hp =>
        (hrange _ hp).elim (hnr j hj0 hjk.le) (hj j hj0 hjk)⟩

theorem slides {f' : X → P} (hs : Relation.ReflTransGen (IsPointSlide τ) f f') :
    IsFirstReturn τ f' g := by
  induction hs with
  | refl => exact h
  | tail _ hs ih => exact ih.slide hs

/-- Distinct cycles of the first return lie on distinct circles. -/
theorem sameCycle_iff [Finite P] [Finite X] {x y : X} :
    τ.SameCycle (f x) (f y) ↔ g.SameCycle x y := by
  constructor <;> intro hh
  · obtain ⟨n, hn⟩ := hh.exists_nat_pow_eq
    obtain ⟨m, rfl⟩ := h.exists_iterate_eq (n := n) (by rwa [← Equiv.Perm.coe_pow])
    exact ⟨m, by rw [zpow_natCast, Equiv.Perm.coe_pow]⟩
  · obtain ⟨m, rfl⟩ := hh.exists_nat_pow_eq
    obtain ⟨n, hn, -⟩ := h.iterate_split x m
    exact ⟨n, by rw [zpow_natCast, Equiv.Perm.coe_pow, hn, Equiv.Perm.coe_pow]⟩

end IsFirstReturn

/-- Every injective map into finitely many points has a first return. -/
theorem exists_isFirstReturn [Finite P] (τ : Equiv.Perm P) (hf : Injective f) :
    ∃ g, IsFirstReturn τ f g := by
  classical
  have := Fintype.ofFinite P
  let σ : X ≃ {p // p ∈ Set.range f} := Equiv.ofInjective f hf
  refine ⟨(σ.trans (LinkDiagram.firstReturnPerm τ (· ∈ Set.range f))).trans σ.symm, hf, fun x => ?_⟩
  have hs := LinkDiagram.returnTime_spec τ (· ∈ Set.range f) (x := f x) ⟨x, rfl⟩
  refine ⟨LinkDiagram.returnTime τ (· ∈ Set.range f) (f x) + 1, by omega, ?_, fun j hj hj' => ?_⟩
  · exact (congrArg Subtype.val (σ.apply_symm_apply
      (LinkDiagram.firstReturnPerm τ (· ∈ Set.range f) (σ x)))).symm
  · have := hs.2 (j - 1) (by omega)
    rwa [Nat.sub_add_cancel hj] at this

/-- Conversely a first return factors through any first return of more points. -/
theorem IsFirstReturn.of_comp [Finite P] [Finite X] (h : IsFirstReturn τ f g) {e : Y → X}
    {g' : Equiv.Perm Y} (hc : IsFirstReturn τ (f ∘ e) g') : IsFirstReturn g e g' := by
  obtain ⟨g'', hg''⟩ := exists_isFirstReturn g hc.injective.of_comp
  exact hc.unique (h.comp hg'') ▸ hg''

theorem IsPointSlide.comp {f' : X → P} (h : IsPointSlide τ f f') (hf : Injective f) (e : Y → X) :
    Relation.ReflTransGen (IsPointSlide τ) (f ∘ e) (f' ∘ e) := by
  obtain ⟨x, hx, hf'⟩ := h
  by_cases hr : x ∈ Set.range e
  · obtain ⟨y, rfl⟩ := hr
    exact .single ⟨y, fun ⟨z, hz⟩ => hx ⟨e z, hz⟩, fun z => hf' (e z)⟩
  · rw [show f' ∘ e = f ∘ e from funext fun z =>
      ((hf' (e z)).resolve_right fun hh => hr ⟨z, hf hh.1⟩).2]

theorem IsFirstReturn.slides_comp {f' : X → P} (h : IsFirstReturn τ f g)
    (hs : Relation.ReflTransGen (IsPointSlide τ) f f') (e : Y → X) :
    Relation.ReflTransGen (IsPointSlide τ) (f ∘ e) (f' ∘ e) := by
  induction hs with
  | refl => rfl
  | tail h₁ h₂ ih => exact ih.trans (h₂.comp (h.slides h₁).injective e)

/-- Slides bring one point next to the following one, moving no other. -/
theorem IsFirstReturn.exists_gather (h : IsFirstReturn τ f g) {x : X} (hx : g x ≠ x) :
    ∃ f', Relation.ReflTransGen (IsPointSlide τ) f f' ∧ τ (f' x) = f' (g x) ∧
      ∀ y, y ≠ x → f' y = f y := by
  classical
  suffices ∀ k f, IsFirstReturn τ f g → 0 < k → τ^[k] (f x) = f (g x) →
      (∀ j, 0 < j → j < k → τ^[j] (f x) ∉ Set.range f) →
      ∃ f', Relation.ReflTransGen (IsPointSlide τ) f f' ∧ τ (f' x) = f' (g x) ∧
        ∀ y, y ≠ x → f' y = f y by
    obtain ⟨k, hk, hk', hj⟩ := h.exists_iterate x
    exact this k f h hk hk' hj
  intro k
  induction k with
  | zero => exact fun _ _ hk => absurd hk (lt_irrefl 0)
  | succ k ih =>
    intro f h _ hk' hj
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨f, .refl, hk', fun _ _ => rfl⟩
    let f₁ := update f x (τ (f x))
    have hsl : IsPointSlide τ f f₁ := ⟨x, hj 1 one_pos (by omega), fun z => by
      rcases eq_or_ne z x with rfl | hz
      · exact Or.inr ⟨rfl, update_self ..⟩
      · exact Or.inl ⟨fun hh => hz (h.injective hh), update_of_ne hz _ _⟩⟩
    have hx₁ : f₁ x = τ (f x) := update_self ..
    have hy : ∀ y, y ≠ x → f₁ y = f y := fun y hy => update_of_ne hy _ _
    obtain ⟨f', h₁, h₂, h₃⟩ := ih f₁ (h.slide hsl) hk
      (by rw [hx₁, hy _ hx, ← iterate_succ_apply]; exact hk') fun j hj0 hjk ⟨z, hz⟩ => by
        rw [hx₁, ← iterate_succ_apply] at hz
        rcases eq_or_ne z x with rfl | hzx
        · rw [hx₁, iterate_succ_apply'] at hz
          exact hj j hj0 (by omega) ⟨z, τ.injective hz⟩
        · exact hj (j + 1) (by omega) (by omega) ⟨z, hy z hzx ▸ hz⟩
    exact ⟨f', h₁.head hsl, h₂, fun y hne => (h₃ y hne).trans (hy y hne)⟩

/-- Slides bring several disjoint pairs of consecutive points together. -/
theorem IsFirstReturn.exists_gather_list (h : IsFirstReturn τ f g) (L : List X)
    (hL : ∀ x ∈ L, g x ∉ L) :
    ∃ f', Relation.ReflTransGen (IsPointSlide τ) f f' ∧ ∀ x ∈ L, τ (f' x) = f' (g x) := by
  induction L with
  | nil => exact ⟨f, .refl, by simp⟩
  | cons x L ih =>
    obtain ⟨f₁, h₁, h₁'⟩ := ih fun y hy hy' =>
      hL y (List.mem_cons_of_mem _ hy) (List.mem_cons_of_mem _ hy')
    obtain ⟨f', h₂, hx, hne⟩ := (h.slides h₁).exists_gather (x := x) fun hh =>
      hL x List.mem_cons_self (hh.symm ▸ List.mem_cons_self)
    refine ⟨f', h₁.trans h₂, fun y hy => ?_⟩
    rcases eq_or_ne y x with rfl | hyx
    · exact hx
    · rw [hne y hyx, hne (g y) fun hh => hL y hy (hh.symm ▸ List.mem_cons_self)]
      exact h₁' y ((List.mem_cons.1 hy).resolve_left hyx)

/-- Slides free the point after a given one when there is room on its circle. -/
theorem IsFirstReturn.exists_room [Finite X] {M : ℕ}
    (hτ : ∀ p, Set.InjOn (fun i => τ^[i] p) (Set.Iio M)) (hM : Nat.card X + 1 < M)
    (h : IsFirstReturn τ f g) (y : X) :
    ∃ f', Relation.ReflTransGen (IsPointSlide τ) f f' ∧ τ (f' y) ∉ Set.range f' := by
  classical
  suffices ∀ j, ∀ f, IsFirstReturn τ f g → 0 < j → j < M → τ^[j] (f y) ∉ Set.range f →
      ∃ f', Relation.ReflTransGen (IsPointSlide τ) f f' ∧ τ (f' y) ∉ Set.range f' by
    obtain ⟨j, hjf⟩ : ∃ j : Fin (M - 1), τ^[(j : ℕ) + 1] (f y) ∉ Set.range f := by
      by_contra hall
      push Not at hall
      choose z hz using hall
      have hinj : Injective z := fun a b hab => by
        have h₁ := (hz a).symm.trans ((congrArg f hab).trans (hz b))
        exact Fin.ext (Nat.succ_injective (hτ (f y) (Set.mem_Iio.2 (by omega))
          (Set.mem_Iio.2 (by omega)) h₁))
      have := Nat.card_le_card_of_injective z hinj
      rw [Nat.card_fin] at this
      omega
    exact this _ f h (by omega) (by omega) hjf
  intro j
  induction j with
  | zero => exact fun _ _ hj => absurd hj (lt_irrefl 0)
  | succ j ih =>
    intro f h _ hjM hfree
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact ⟨f, .refl, hfree⟩
    by_cases hprev : τ^[j] (f y) ∈ Set.range f
    · obtain ⟨x, hx⟩ := hprev
      have hxy : x ≠ y := fun hh => hj.ne' (hτ (f y) (Set.mem_Iio.2 (by omega))
        (Set.mem_Iio.2 (by omega)) (show τ^[j] (f y) = τ^[0] (f y) by rw [← hx, hh]; rfl))
      rw [iterate_succ_apply', ← hx] at hfree
      let f₁ := update f x (τ (f x))
      have hsl : IsPointSlide τ f f₁ := ⟨x, hfree, fun z => by
        rcases eq_or_ne z x with rfl | hz
        · exact Or.inr ⟨rfl, update_self ..⟩
        · exact Or.inl ⟨fun hh => hz (h.injective hh), update_of_ne hz _ _⟩⟩
      have hy₁ : f₁ y = f y := update_of_ne hxy.symm _ _
      obtain ⟨f', h₁, h₂⟩ := ih f₁ (h.slide hsl) hj (by omega) fun ⟨z, hz⟩ => by
        rw [hy₁, ← hx] at hz
        rcases eq_or_ne z x with rfl | hzx
        · exact hfree ⟨z, (hz.symm.trans (update_self ..))⟩
        · rw [show f₁ z = f z from update_of_ne hzx _ _] at hz
          exact hzx (h.injective hz)
      exact ⟨f', h₁.head hsl, h₂⟩
    · exact ih f h hj (by omega) hprev

/-- The circles of a permutation. -/
def numCircleOrbits (τ : Equiv.Perm P) : ℕ :=
  Nat.card (Quotient (Equiv.Perm.SameCycle.setoid τ))

private theorem apply_some {h : Equiv.Perm Y} {h' : Equiv.Perm (Option Y)}
    (hh : IsFirstReturn h' some h) {w : Y} (hw : h' (some w) ≠ none) :
    h' (some w) = some (h w) := by
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 hw
  rw [hz, hh.apply_eq_of_next hz]

private theorem apply_none {h : Equiv.Perm Y} {h' : Equiv.Perm (Option Y)}
    (hh : IsFirstReturn h' some h) {w : Y} (hw : h' (some w) = none) : h' none = some (h w) := by
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 fun h0 : h' none = none =>
    (Option.some_ne_none w) (h'.injective (hw.trans h0.symm))
  rw [hz, hh.eq_of_iterate (x := w) (y := z) (k := 2) two_pos
    (by show h' (h' (some w)) = _; rw [hw, hz]) fun j hj hj' => by
      obtain rfl : j = 1 := by omega
      simp [hw]]

/-- Two orders of one more point agree when the point has the same predecessor in both. -/
private theorem perm_option_eq {h : Equiv.Perm Y} {h₁ h₂ : Equiv.Perm (Option Y)}
    (hh₁ : IsFirstReturn h₁ some h) (hh₂ : IsFirstReturn h₂ some h) (o : Option Y)
    (ho₁ : h₁ o = none) (ho₂ : h₂ o = none) : h₁ = h₂ := by
  refine Equiv.ext fun z => ?_
  cases z with
  | none =>
    cases o with
    | none => rw [ho₁, ho₂]
    | some y => rw [apply_none hh₁ ho₁, apply_none hh₂ ho₂]
  | some w =>
    by_cases hw : some w = o
    · rw [hw, ho₁, ho₂]
    · rw [apply_some hh₁ fun hc => hw (h₁.injective (hc.trans ho₁.symm)),
        apply_some hh₂ fun hc => hw (h₂.injective (hc.trans ho₂.symm))]

variable [Finite P] [Finite X]

/-- With room on every circle a placement extends, after slides, to more points. -/
theorem exists_extension {M : ℕ} (hτ : ∀ p, Set.InjOn (fun i => τ^[i] p) (Set.Iio M))
    (hM : Nat.card X + 1 < M) (g : Equiv.Perm X)
    (horb : numCircleOrbits g ≤ numCircleOrbits τ) [Finite Y] {f : Y → P} {e : Y → X}
    {h : Equiv.Perm Y} (hf : IsFirstReturn τ f h) (he : IsFirstReturn g e h) :
    ∃ f₁ : X → P, IsFirstReturn τ f₁ g ∧ Relation.ReflTransGen (IsPointSlide τ) f (f₁ ∘ e) := by
  classical
  induction hd : Nat.card X - Nat.card Y using Nat.strong_induction_on generalizing Y with
  | _ d ih =>
  by_cases hsurj : Surjective e
  · let σ := Equiv.ofBijective e ⟨he.injective, hsurj⟩
    refine ⟨f ∘ σ.symm, ?_, by rw [comp_assoc, show (σ.symm ∘ e) = id from
      funext σ.symm_apply_apply, comp_id]⟩
    have hg : ∀ y, g (e y) = e (h y) := fun y => by
      obtain ⟨k, hk, hk', hj⟩ := he.exists_iterate y
      obtain rfl : k = 1 := by
        by_contra hk1
        exact hj 1 one_pos (by omega) (hsurj _)
      exact hk'
    have hr := hf.reindex σ.symm
    rwa [show (σ.symm.trans h).trans σ.symm.symm = g from Equiv.ext fun x => by
      obtain ⟨y, rfl⟩ := σ.surjective x
      show e (h (σ.symm (σ y))) = g (e y)
      rw [σ.symm_apply_apply, hg]] at hr
  obtain ⟨u, hu⟩ : ∃ u, u ∉ Set.range e := by
    simp only [Surjective, not_forall] at hsurj
    exact hsurj
  let e' : Option Y → X := fun o => o.elim u e
  have he'inj : Injective e' := by
    rintro (_ | a) (_ | b) hab
    exacts [rfl, absurd ⟨b, hab.symm⟩ hu, absurd ⟨a, hab⟩ hu, congrArg some (he.injective hab)]
  obtain ⟨h', he'⟩ := exists_isFirstReturn g he'inj
  have hrest : IsFirstReturn h' some h := he'.of_comp (e := some) he
  obtain ⟨f₀, p, hs, hp, hnext⟩ : ∃ f₀ p, Relation.ReflTransGen (IsPointSlide τ) f f₀ ∧
      p ∉ Set.range f₀ ∧ ∀ h'' : Equiv.Perm (Option Y),
        IsFirstReturn τ (fun o => o.elim p f₀) h'' → h'' (h'.symm none) = none := by
    rcases hpre : h'.symm none with _ | y
    · have hfix : h' none = none := ((Equiv.symm_apply_eq _).1 hpre).symm
      let cl : Quotient (Equiv.Perm.SameCycle.setoid h) → Quotient (Equiv.Perm.SameCycle.setoid g) :=
        Quotient.map' e fun _ _ hh => he.sameCycle_iff.2 hh
      let cl' : Quotient (Equiv.Perm.SameCycle.setoid h) → Quotient (Equiv.Perm.SameCycle.setoid τ) :=
        Quotient.map' f fun _ _ hh => hf.sameCycle_iff.2 hh
      have hcl : Injective cl := fun a b => Quotient.inductionOn₂' a b fun a b hab =>
        Quotient.sound' (he.sameCycle_iff.1 (Quotient.exact' hab))
      have hlt : numCircleOrbits h < numCircleOrbits g := by
        refine lt_of_le_of_ne (Nat.card_le_card_of_injective cl hcl) fun heq => ?_
        obtain ⟨q, hq⟩ := ((Nat.bijective_iff_injective_and_card cl).2 ⟨hcl, heq⟩).2
          (Quotient.mk'' u)
        induction q using Quotient.inductionOn' with
        | _ y =>
          have h1 : h'.SameCycle (some y) none := he'.sameCycle_iff.1 (Quotient.exact' hq)
          exact Option.some_ne_none y (Equiv.Perm.SameCycle.eq_of_right h1 hfix)
      obtain ⟨p, hp⟩ : ∃ p, ∀ y, ¬ τ.SameCycle p (f y) := by
        by_contra hall
        push Not at hall
        refine absurd (Nat.card_le_card_of_surjective cl' fun q => ?_) (by
          unfold numCircleOrbits at hlt horb; omega)
        induction q using Quotient.inductionOn' with
        | _ p =>
          obtain ⟨y, hy⟩ := hall p
          exact ⟨Quotient.mk'' y, Quotient.sound' hy.symm⟩
      refine ⟨f, p, .refl, fun ⟨y, hy⟩ => hp y (hy ▸ .refl τ _), fun h'' hh => ?_⟩
      rcases hnn : h'' none with _ | y
      · rfl
      · obtain ⟨k, -, hk, -⟩ := hh.exists_iterate none
        rw [hnn] at hk
        exact absurd ⟨k, by rw [zpow_natCast, Equiv.Perm.coe_pow]; exact hk⟩ (hp y)
    · have hc : Nat.card Y + 1 < M := by
        have := Nat.card_le_card_of_injective e he.injective
        omega
      obtain ⟨f₀, hs, hp⟩ := hf.exists_room hτ hc y
      exact ⟨f₀, τ (f₀ y), hs, hp, fun h'' hh => hh.apply_eq_of_next rfl⟩
  let F : Option Y → P := fun o => o.elim p f₀
  have hFinj : Injective F := by
    rintro (_ | a) (_ | b) hab
    exacts [rfl, absurd ⟨b, hab.symm⟩ hp, absurd ⟨a, hab⟩ hp,
      congrArg some ((hf.slides hs).injective hab)]
  obtain ⟨h'', hF⟩ := exists_isFirstReturn τ hFinj
  have hrest' : IsFirstReturn h'' some h := hF.of_comp (e := some) (hf.slides hs)
  obtain rfl : h'' = h' :=
    perm_option_eq hrest' hrest _ (hnext h'' hF) (h'.apply_symm_apply none)
  have hlt : Nat.card X - Nat.card (Option Y) < d := by
    have := Nat.card_le_card_of_injective e' he'inj
    rw [Finite.card_option] at this ⊢
    omega
  obtain ⟨f₁, hf₁, hs₁⟩ := ih _ hlt hF he' rfl
  exact ⟨f₁, hf₁, hs.trans (hF.slides_comp hs₁ some)⟩

end Canon
