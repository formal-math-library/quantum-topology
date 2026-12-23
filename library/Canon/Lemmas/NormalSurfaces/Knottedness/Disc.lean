/-
A disc given by flags is simply connected.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bordered
import Mathlib.Tactic.Group

/-!
# Potentials on a disc

Let group values be given at the flags of a disc, equal at the two flags of a point of a polygon,
whose quotients along a side agree from both of its polygons. Then these quotients are those of
values at the points of the disc: a disc is simply connected. The proof removes the polygons one
by one, each with a side that has no other polygon left; a tree remains, and along a tree the
values are defined step by step from one of its points.

## Main results

* `NormalSurfaces.Knottedness.IsBorderedSurface.exists_potential`, for a disc.
* `NormalSurfaces.Knottedness.IsBorderedSurface.exists_potential_of_eulerChar_eq_two`, for a sphere.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles FlagSurface

variable {Φ : Type*} {r₀ r₁ r₂ : Perm Φ}

/-- Two involutions without fixed points never carry a flag to its partner along the first by
powers of their product. -/
theorem apply_ne_iterate (h₀ : ∀ x, r₀ (r₀ x) = x) (h₀' : ∀ x, r₀ x ≠ x) (h₁ : ∀ x, r₁ (r₁ x) = x)
    (h₁' : ∀ x, r₁ x ≠ x) : ∀ (k : ℕ) (x : Φ), r₀ x ≠ (⇑(r₁ * r₀))^[k] x
  | 0, x => h₀' x
  | 1, x => fun e => h₁' (r₀ x) e.symm
  | k + 2, x => fun e => apply_ne_iterate h₀ h₀' h₁ h₁' k ((r₁ * r₀) x) <| by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply] at e
    rw [Perm.mul_apply]
    have := congrArg (fun y => r₀ (r₁ y)) e
    simpa [h₀, h₁] using this

namespace IsBorderedSurface

variable (r₁ r₂) in
/-- Flags of one point or at the two ends of one of the kept sides. -/
private def keptSetoid (S : Finset (Quotient (circleSetoid r₀ r₂))) : Setoid Φ :=
  Relation.EqvGen.setoid fun x y =>
    y = r₁ x ∨ y = r₂ x ∨ (y = r₀ x ∧ Quotient.mk (circleSetoid r₀ r₂) x ∈ S)

variable (r₁) in
/-- Flags of one point of a polygon or at the two ends of one of its kept sides. -/
private def rimSetoid (S : Finset (Quotient (circleSetoid r₀ r₂))) : Setoid Φ :=
  Relation.EqvGen.setoid fun x y =>
    y = r₁ x ∨ (y = r₀ x ∧ Quotient.mk (circleSetoid r₀ r₂) x ∈ S)

/-- Round a polygon one stays on kept sides and points. -/
private theorem rimSetoid_le (S : Finset (Quotient (circleSetoid r₀ r₂))) :
    rimSetoid r₁ S ≤ keptSetoid r₁ r₂ S :=
  Setoid.eqvGen_le fun _ _ hab => Relation.EqvGen.rel _ _ (hab.imp id Or.inr)

variable (h : IsBorderedSurface r₀ r₁ r₂)
include h

/-- The flags of one side. -/
theorem eq_of_circleSetoid₀₂ {x p : Φ} (hx : circleSetoid r₀ r₂ p x) :
    x = p ∨ x = r₀ p ∨ x = r₂ p ∨ x = r₀ (r₂ p) := by
  induction hx with
  | rel a b hab =>
    rcases hab with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  | refl => exact Or.inl rfl
  | symm a b _ ih =>
    rcases ih with rfl | rfl | rfl | rfl <;> simp [h.invol₀, h.invol₂, h.comm]
  | trans a b c _ _ ih ih' =>
    rcases ih with rfl | rfl | rfl | rfl <;> rcases ih' with rfl | rfl | rfl | rfl <;>
      simp [h.invol₀, h.invol₂, h.comm]

/-- A relation kept round a polygon holds across any side of it that it meets once. -/
private theorem kept_across [Finite Φ] [DecidableEq (Quotient (circleSetoid r₀ r₂))]
    {S : Finset (Quotient (circleSetoid r₀ r₂))} {T : Finset (Quotient (circleSetoid r₀ r₁))}
    (hTS : ∀ x, Quotient.mk (circleSetoid r₀ r₁) x ∈ T → Quotient.mk (circleSetoid r₀ r₂) x ∈ S)
    {p : Φ} (hp : Quotient.mk (circleSetoid r₀ r₁) p ∈ T)
    (hfree : r₂ p = p ∨ Quotient.mk (circleSetoid r₀ r₁) (r₂ p) ∉ T) :
    rimSetoid r₁ (S.erase (Quotient.mk _ p)) (r₀ p) p := by
  have hTk : ∀ k, Quotient.mk (circleSetoid r₀ r₁) ((⇑(r₁ * r₀))^[k] p) ∈ T := by
    intro k
    induction k with
    | zero => exact hp
    | succ k ih =>
      rw [Function.iterate_succ_apply', Perm.mul_apply]
      rwa [Quotient.sound (Setoid.trans' _ (Setoid.symm' _ (circleSetoid_right r₀ r₁ _))
        (Setoid.symm' _ (circleSetoid_left r₀ r₁ _)))]
  obtain ⟨m, hm, hper⟩ : ∃ m, 0 < m ∧ (⇑(r₁ * r₀))^[m] p = p := by
    obtain ⟨m, hm, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite (r₁ * r₀))
    exact ⟨m, hm, by rw [← Perm.coe_pow, e, Perm.one_apply]⟩
  let L := Function.minimalPeriod (r₁ * r₀) p
  have hLpos : 0 < L := Function.IsPeriodicPt.minimalPeriod_pos hm hper
  have hL : (⇑(r₁ * r₀))^[L] p = p := Function.iterate_minimalPeriod
  have hstep : ∀ k, 0 < k → k ≤ L → rimSetoid r₁ (S.erase (Quotient.mk _ p)) (r₀ p)
      ((⇑(r₁ * r₀))^[k] p) := by
    intro k hk hkL
    induction k with
    | zero => omega
    | succ k ih =>
      rw [Function.iterate_succ_apply', Perm.mul_apply]
      rcases Nat.eq_zero_or_pos k with rfl | hk'
      · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
      refine Setoid.trans' _ (ih hk' (by omega)) (Setoid.trans' _ (Relation.EqvGen.rel _ _
        (Or.inr ⟨rfl, Finset.mem_erase.2 ⟨fun e => ?_, hTS _ (hTk k)⟩⟩))
          (Relation.EqvGen.rel _ _ (Or.inl rfl)))
      have hT := hTk k
      rcases h.eq_of_circleSetoid₀₂ (Setoid.symm' _ (Quotient.exact e)) with e' | e' | e' | e'
      · exact Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod (f := ⇑(r₁ * r₀))
          (by omega) (show k < L by omega) e'
      · exact apply_ne_iterate h.invol₀ h.ne₀ h.invol₁ h.ne₁ k p e'.symm
      · rcases hfree with hf | hf
        · rw [hf] at e'
          exact Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod (f := ⇑(r₁ * r₀))
            (by omega) (show k < L by omega) e'
        · exact hf (e' ▸ hT)
      · rcases hfree with hf | hf
        · rw [hf] at e'
          exact apply_ne_iterate h.invol₀ h.ne₀ h.invol₁ h.ne₁ k p e'.symm
        · refine hf ?_
          rw [e'] at hT
          rwa [Quotient.sound (circleSetoid_left r₀ r₁ (r₂ p))]
  simpa only [hL] using hstep L hLpos le_rfl

/-- The points have levels above one of them, each reached from a lower one by a kept side. -/
private theorem exists_levels [Finite Φ] {S : Finset (Quotient (circleSetoid r₀ r₂))} (p₀ : Φ)
    (hconn : ∀ x y, keptSetoid r₁ r₂ S x y) :
    ∃ level : Quotient (circleSetoid r₁ r₂) → ℕ,
      (∀ w, level w = 0 → w = Quotient.mk _ p₀) ∧ ∀ w, 0 < level w →
        ∃ p, Quotient.mk (circleSetoid r₀ r₂) p ∈ S ∧ Quotient.mk _ (r₀ p) = w ∧
          level (Quotient.mk _ p) < level w := by
  classical
  have := Fintype.ofFinite Φ
  let W := Quotient (circleSetoid r₁ r₂)
  let pt : Φ → W := Quotient.mk _
  let reach : ℕ → Finset W := fun n => Nat.rec (motive := fun _ => Finset W) {pt p₀}
    (fun _ R => R ∪ (Finset.univ.filter fun p : Φ =>
      Quotient.mk (circleSetoid r₀ r₂) p ∈ S ∧ pt p ∈ R).image fun p => pt (r₀ p)) n
  have hex : ∀ w, ∃ n, w ∈ reach n := by
    have key : ∀ x y, keptSetoid r₁ r₂ S x y →
        ((∃ n, pt x ∈ reach n) ↔ ∃ n, pt y ∈ reach n) := by
      intro x y hxy
      induction hxy with
      | rel a b hab =>
        rcases hab with rfl | rfl | ⟨rfl, ha⟩
        · rw [show pt (r₁ a) = pt a from
            Quotient.sound (Setoid.symm' _ (circleSetoid_left r₁ r₂ a))]
        · rw [show pt (r₂ a) = pt a from
            Quotient.sound (Setoid.symm' _ (circleSetoid_right r₁ r₂ a))]
        · constructor <;> rintro ⟨n, hn⟩ <;> refine ⟨n + 1, Finset.mem_union_right _ ?_⟩ <;>
            refine Finset.mem_image.2 ?_
          · exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha, hn⟩, rfl⟩
          · refine ⟨r₀ a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, hn⟩, by rw [h.invol₀]⟩
            rwa [Quotient.sound (Setoid.symm' _ (circleSetoid_left r₀ r₂ a))]
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    intro w
    obtain ⟨x, rfl⟩ := Quotient.exists_rep w
    exact (key p₀ x (hconn _ _)).1 ⟨0, Finset.mem_singleton_self _⟩
  refine ⟨fun w => Nat.find (hex w), fun w hw => ?_, fun w hw => ?_⟩
  · have := Nat.find_spec (hex w)
    rw [show Nat.find (hex w) = 0 from hw] at this
    exact Finset.mem_singleton.1 this
  · obtain ⟨n, hn⟩ : ∃ n, Nat.find (hex w) = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hw).symm⟩
    have hspec := Nat.find_spec (hex w)
    rw [hn] at hspec
    rcases Finset.mem_union.1 hspec with h' | h'
    · exact absurd h' (Nat.find_min (hex w) (by omega))
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h'
      obtain ⟨-, hpS, hpn⟩ := Finset.mem_filter.1 hp
      exact ⟨p, hpS, rfl, by
        have := Nat.find_min' (hex (pt p)) hpn
        simp only [] at hw ⊢
        omega⟩

omit h in
/-- Values are given upwards along levels that fall towards a parent. -/
private theorem exists_apply_parent {W G : Type*} [Fintype W] [Group G] {level : W → ℕ}
    {par : W → W} (hlt : ∀ w, 0 < level w → level (par w) < level w) (v : W → G) :
    ∃ F : W → G, ∀ w, 0 < level w → F w = F (par w) * v w := by
  suffices ∀ n, ∃ F : W → G, ∀ w, 0 < level w → level w ≤ n →
      F w = F ((par w)) * v w by
    obtain ⟨F, hF⟩ := this (Finset.univ.sup level)
    exact ⟨F, fun w hw => hF w hw (Finset.le_sup (Finset.mem_univ w))⟩
  intro n
  induction n with
  | zero => exact ⟨1, fun w hw hle => absurd hle (by omega)⟩
  | succ n ih =>
    obtain ⟨F, hF⟩ := ih
    refine ⟨fun w => if level w ≤ n then F w else F ((par w)) * v w,
      fun w hw hle => ?_⟩
    have := hlt w hw
    by_cases hn : level w ≤ n
    · simp only [if_pos hn, if_pos (show level ((par w)) ≤ n by omega)]
      exact hF w hw hn
    · simp only [if_neg hn, if_pos (show level ((par w)) ≤ n by omega)]

/-- Values on the sides of a kept tree have potentials. -/
private theorem exists_potential_tree [Finite Φ] {G : Type*} [Group G] (p₀ : Φ)
    {S : Finset (Quotient (circleSetoid r₀ r₂))} (hconn : ∀ x y, keptSetoid r₁ r₂ S x y)
    (hcount : numCircles r₁ r₂ + 0 = S.card + 1) {val : Φ → G}
    (hval₀ : ∀ p, val (r₀ p) = (val p)⁻¹) (hval₂ : ∀ p, val (r₂ p) = val p) :
    ∃ φ : Φ → G, (∀ p, φ (r₁ p) = φ p) ∧ (∀ p, φ (r₂ p) = φ p) ∧
      ∀ p, Quotient.mk (circleSetoid r₀ r₂) p ∈ S → φ (r₀ p) = φ p * val p := by
  classical
  have := Fintype.ofFinite Φ
  let W := Quotient (circleSetoid r₁ r₂)
  let pt : Φ → W := Quotient.mk _
  obtain ⟨level, hroot, hup⟩ := h.exists_levels p₀ hconn
  have : Nonempty Φ := ⟨p₀⟩
  choose! parent hparS hparw' hparlt' using hup
  have hparw : ∀ w, 0 < level w → pt (r₀ (parent w)) = w := hparw'
  have hparlt : ∀ w, 0 < level w → level (pt (parent w)) < level w := hparlt'
  let down : Finset W := Finset.univ.filter fun w => 0 < level w
  have hpt₁ : ∀ p, pt (r₁ p) = pt p := fun p =>
    Quotient.sound (Setoid.symm' _ (circleSetoid_left r₁ r₂ p))
  have hpt₂ : ∀ p, pt (r₂ p) = pt p := fun p =>
    Quotient.sound (Setoid.symm' _ (circleSetoid_right r₁ r₂ p))
  have hinj : Set.InjOn (fun w => Quotient.mk (circleSetoid r₀ r₂) (parent w)) ↑down := by
    intro w hw w' hw' e
    have hw := (Finset.mem_filter.1 hw).2
    have hw' := (Finset.mem_filter.1 hw').2
    have hback : pt (r₀ (parent w)) = w ∧ pt (r₀ (parent w')) = w' :=
      ⟨hparw w hw, hparw w' hw'⟩
    have h₁ := hparlt w hw
    have h₂ := hparlt w' hw'
    rcases h.eq_of_circleSetoid₀₂ (Quotient.exact e) with e' | e' | e' | e' <;>
      rw [e'] at hback h₂
    · exact hback.1.symm.trans hback.2
    · rw [h.invol₀] at hback
      rw [hback.2] at h₁
      rw [hback.1] at h₂
      omega
    · rw [h.comm, hpt₂] at hback
      exact hback.1.symm.trans hback.2
    · rw [h.invol₀, hpt₂] at hback
      rw [hback.2] at h₁
      rw [h.comm, hpt₂, hback.1] at h₂
      omega
  have himage : down.image (fun w => Quotient.mk (circleSetoid r₀ r₂) (parent w)) = S := by
    refine Finset.eq_of_subset_of_card_le (fun q hq => ?_) ?_
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hq
      exact hparS w (Finset.mem_filter.1 hw).2
    · rw [Finset.card_image_of_injOn hinj]
      have hsub : Finset.univ.erase (pt p₀) ⊆ down := fun w hw =>
        Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.pos_of_ne_zero fun e =>
          (Finset.mem_erase.1 hw).1 (hroot w e)⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        ← Nat.card_eq_fintype_card] at this
      change Nat.card W + 0 = S.card + 1 at hcount
      omega
  obtain ⟨F, hF⟩ := exists_apply_parent (par := fun w => pt (parent w)) hparlt
    fun w => val (parent w)
  refine ⟨fun p => F (pt p), fun p => congrArg F (hpt₁ p), fun p => congrArg F (hpt₂ p),
    fun p hp => ?_⟩
  obtain ⟨w, hw, e⟩ := Finset.mem_image.1 (himage.symm ▸ hp)
  have hw := (Finset.mem_filter.1 hw).2
  have hw' : F (pt (r₀ (parent w))) = F (pt (parent w)) * val (parent w) := by
    rw [hparw w hw]
    exact hF w hw
  change F (pt (r₀ p)) = F (pt p) * val p
  rcases h.eq_of_circleSetoid₀₂ (Quotient.exact e) with e' | e' | e' | e' <;> subst e'
  · exact hw'
  · simp only [h.invol₀, hval₀, hw', mul_inv_cancel_right]
  · simp only [h.comm, hpt₂, hval₂, hw']
  · simp only [h.invol₀, hval₀, hval₂, hpt₂, h.comm, hw', mul_inv_cancel_right]

/-- Some kept polygon has a side beside no other kept polygon. -/
private theorem exists_free_side {T : Finset (Quotient (circleSetoid r₀ r₁))}
    (hc : IsConnected r₀ r₁ r₂) (hT : T.Nonempty) (hb : (∃ p, r₂ p = p) ∨ ∃ q, q ∉ T) :
    ∃ p, Quotient.mk (circleSetoid r₀ r₁) p ∈ T ∧
      (r₂ p = p ∨ Quotient.mk (circleSetoid r₀ r₁) (r₂ p) ∉ T) := by
  by_contra! hno
  obtain ⟨q, hq⟩ := hT
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  have hmem : ∀ y, Quotient.mk (circleSetoid r₀ r₁) x ∈ T ↔
      Quotient.mk (circleSetoid r₀ r₁) y ∈ T := fun y => by
    refine iff_of_eq (flagSetoid_le (r := Setoid.ker fun y =>
      Quotient.mk (circleSetoid r₀ r₁) y ∈ T) (fun a => ?_) (fun a => ?_) (fun a => ?_)
      (hc x y))
    · exact congrArg (· ∈ T) (Quotient.sound (circleSetoid_left r₀ r₁ a))
    · exact congrArg (· ∈ T) (Quotient.sound (circleSetoid_right r₀ r₁ a))
    · refine propext ⟨fun ha => (hno a ha).2, fun ha => ?_⟩
      simpa [h.invol₂] using (hno _ ha).2
  rcases hb with ⟨p₀, hp₀⟩ | ⟨q', hq'⟩
  · exact (hno p₀ ((hmem p₀).1 hq)).1 hp₀
  · obtain ⟨y, rfl⟩ := Quotient.exists_rep q'
    exact hq' ((hmem y).1 hq)

/-- Without a polygon and one free side of it the kept sides still serve. -/
private theorem kept_erase [Finite Φ] [DecidableEq (Quotient (circleSetoid r₀ r₁))]
    [DecidableEq (Quotient (circleSetoid r₀ r₂))]
    {S : Finset (Quotient (circleSetoid r₀ r₂))} {T : Finset (Quotient (circleSetoid r₀ r₁))}
    (hTS : ∀ x, Quotient.mk (circleSetoid r₀ r₁) x ∈ T → Quotient.mk (circleSetoid r₀ r₂) x ∈ S)
    (hconn : ∀ x y, keptSetoid r₁ r₂ S x y)
    {p : Φ} (hp : Quotient.mk (circleSetoid r₀ r₁) p ∈ T)
    (hfree : r₂ p = p ∨ Quotient.mk (circleSetoid r₀ r₁) (r₂ p) ∉ T) :
    (∀ x, Quotient.mk (circleSetoid r₀ r₁) x ∈ T.erase (Quotient.mk _ p) →
      Quotient.mk (circleSetoid r₀ r₂) x ∈ S.erase (Quotient.mk _ p)) ∧
    ∀ x y, keptSetoid r₁ r₂ (S.erase (Quotient.mk _ p)) x y := by
  set P := Quotient.mk (circleSetoid r₀ r₁) p with hP
  set E := Quotient.mk (circleSetoid r₀ r₂) p with hE
  have hacross := rimSetoid_le _ (h.kept_across hTS hp hfree)
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨hxP, hxT⟩ := Finset.mem_erase.1 hx
    refine Finset.mem_erase.2 ⟨fun e => ?_, hTS x hxT⟩
    have ha : ∀ y, Quotient.mk (circleSetoid r₀ r₁) (r₀ y) =
        Quotient.mk (circleSetoid r₀ r₁) y :=
      fun y => (Quotient.sound (circleSetoid_left r₀ r₁ y)).symm
    rcases h.eq_of_circleSetoid₀₂ (Setoid.symm' _ (Quotient.exact e)) with rfl | rfl | rfl | rfl
    · exact hxP rfl
    · exact hxP (ha p)
    · rcases hfree with hf | hf
      · exact hxP (by rw [hf])
      · exact hf hxT
    · rcases hfree with hf | hf
      · exact hxP (by rw [hf, ha])
      · exact hf (by rwa [ha] at hxT)
  · have hle : keptSetoid r₁ r₂ S ≤ keptSetoid r₁ r₂ (S.erase E) := by
      refine Setoid.eqvGen_le fun a b hab => ?_
      rcases hab with rfl | rfl | ⟨rfl, ha⟩
      · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
      · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl))
      by_cases hae : Quotient.mk (circleSetoid r₀ r₂) a = E
      · have h2 : ∀ z, keptSetoid r₁ r₂ (S.erase E) z (r₂ z) :=
          fun z => Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl))
        have hr : keptSetoid r₁ r₂ (S.erase E) (r₀ (r₂ p)) (r₂ p) := by
          rw [h.comm]
          exact Setoid.trans' _ (Setoid.symm' _ (h2 _)) (Setoid.trans' _ hacross (h2 _))
        rcases h.eq_of_circleSetoid₀₂ (Setoid.symm' _ (Quotient.exact hae)) with
          rfl | rfl | rfl | rfl
        · exact Setoid.symm' _ hacross
        · rw [h.invol₀]; exact hacross
        · exact Setoid.symm' _ hr
        · rw [h.invol₀]; exact hr
      · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr ⟨rfl, Finset.mem_erase.2 ⟨hae, ha⟩⟩))
    exact fun x y => hle (hconn x y)

/-- Values as on a disc have potentials on the sides kept, once the polygons kept are as many as
the sides less the points plus one and one of them has a free side or some polygon is not kept. -/
private theorem exists_potential_kept [Finite Φ] {G : Type*} [Group G]
    (hc : IsConnected r₀ r₁ r₂) (hne : Nonempty Φ) {ψ : Φ → G} (hψ : ∀ p, ψ (r₁ p) = ψ p)
    (hside : ∀ p, (ψ (r₂ p))⁻¹ * ψ (r₀ (r₂ p)) = (ψ p)⁻¹ * ψ (r₀ p)) :
    ∀ (t : ℕ) (T : Finset (Quotient (circleSetoid r₀ r₁)))
      (S : Finset (Quotient (circleSetoid r₀ r₂))), T.card = t →
      ((∃ p, r₂ p = p) ∨ ∃ q, q ∉ T) →
      (∀ x, Quotient.mk (circleSetoid r₀ r₁) x ∈ T → Quotient.mk (circleSetoid r₀ r₂) x ∈ S) →
      (∀ x y, keptSetoid r₁ r₂ S x y) → numCircles r₁ r₂ + t = S.card + 1 →
      ∃ φ : Φ → G, (∀ p, φ (r₁ p) = φ p) ∧ (∀ p, φ (r₂ p) = φ p) ∧
        ∀ p, Quotient.mk (circleSetoid r₀ r₂) p ∈ S →
          φ (r₀ p) = φ p * ((ψ p)⁻¹ * ψ (r₀ p)) := by
  classical
  have := Fintype.ofFinite Φ
  let val : Φ → G := fun p => (ψ p)⁻¹ * ψ (r₀ p)
  have hval₀ : ∀ p, val (r₀ p) = (val p)⁻¹ := fun p => by simp [val, h.invol₀]
  intro t
  induction t with
  | zero =>
    intro T S _ _ _ hconn hcount
    obtain ⟨p₀⟩ := hne
    exact h.exists_potential_tree p₀ hconn hcount (val := val) hval₀ hside
  | succ t ih =>
    intro T S hT hb hTS hconn hcount
    obtain ⟨p, hp, hfree⟩ := h.exists_free_side hc (Finset.card_pos.1 (by omega)) hb
    set P := Quotient.mk (circleSetoid r₀ r₁) p with hP
    set E := Quotient.mk (circleSetoid r₀ r₂) p with hE
    have hS : E ∈ S := hTS p hp
    have hrim := h.kept_across hTS hp hfree
    obtain ⟨hTS', hconn'⟩ := h.kept_erase hTS hconn hp hfree
    obtain ⟨φ, h₁, h₂, h₃⟩ := ih (T.erase P) (S.erase E)
      (by rw [Finset.card_erase_of_mem hp, hT]; omega)
      (Or.inr ⟨P, Finset.notMem_erase _ _⟩) hTS' hconn'
      (by rw [Finset.card_erase_of_mem hS]; have := Finset.card_pos.2 ⟨E, hS⟩; omega)
    refine ⟨φ, h₁, h₂, fun x hx => ?_⟩
    change φ (r₀ x) = φ x * val x
    by_cases hxE : Quotient.mk (circleSetoid r₀ r₂) x = E
    swap
    · exact h₃ x (Finset.mem_erase.2 ⟨hxE, hx⟩)
    -- round the polygon the potential differs from the given values by a constant
    have hle : rimSetoid r₁ (S.erase E) ≤ Setoid.ker fun z => φ z * (ψ z)⁻¹ := by
      refine Setoid.eqvGen_le fun a b hab => ?_
      rcases hab with rfl | ⟨rfl, ha⟩
      · change φ a * (ψ a)⁻¹ = φ (r₁ a) * (ψ (r₁ a))⁻¹
        rw [h₁, hψ]
      · change φ a * (ψ a)⁻¹ = φ (r₀ a) * (ψ (r₀ a))⁻¹
        rw [h₃ a ha]
        group
    have hconst : φ (r₀ p) * (ψ (r₀ p))⁻¹ = φ p * (ψ p)⁻¹ := hle hrim
    have hpa : φ (r₀ p) = φ p * val p := by
      rw [show val p = (ψ p)⁻¹ * ψ (r₀ p) from rfl, ← mul_assoc, ← hconst, inv_mul_cancel_right]
    rcases h.eq_of_circleSetoid₀₂ (Setoid.symm' _ (Quotient.exact hxE)) with rfl | rfl | rfl | rfl
    · exact hpa
    · rw [h.invol₀, hval₀, hpa, mul_inv_cancel_right]
    · rw [h.comm, h₂, h₂, hpa, show val (r₂ p) = val p from hside p]
    · rw [h.invol₀, hval₀, show val (r₂ p) = val p from hside p, h.comm, h₂, h₂, hpa,
        mul_inv_cancel_right]


omit h in
/-- All sides are kept at the start. -/
private theorem keptSetoid_univ [Fintype (Quotient (circleSetoid r₀ r₂))]
    (hc : IsConnected r₀ r₁ r₂) (x y : Φ) :
    keptSetoid r₁ r₂ (Finset.univ : Finset (Quotient (circleSetoid r₀ r₂))) x y := by
  refine flagSetoid_le (r := keptSetoid r₁ r₂ _) (fun p => Relation.EqvGen.rel _ _ ?_)
    (fun p => Relation.EqvGen.rel _ _ (Or.inl rfl))
    (fun p => Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl))) (hc x y)
  exact Or.inr (Or.inr ⟨rfl, Finset.mem_univ _⟩)

/-- **A disc is simply connected.** Values at the flags, equal at the two flags of a point of a
polygon, whose quotients along each side agree from both polygons, differ along the sides as
values at the points do. -/
theorem exists_potential [Finite Φ] {G : Type*} [Group G] (hc : IsConnected r₀ r₁ r₂)
    (hχ : eulerChar r₀ r₁ r₂ = 1) (hb : ∃ p, r₂ p = p) {ψ : Φ → G}
    (hψ : ∀ p, ψ (r₁ p) = ψ p)
    (hside : ∀ p, (ψ (r₂ p))⁻¹ * ψ (r₀ (r₂ p)) = (ψ p)⁻¹ * ψ (r₀ p)) :
    ∃ φ : Φ → G, (∀ p, φ (r₁ p) = φ p) ∧ (∀ p, φ (r₂ p) = φ p) ∧
      ∀ p, (φ p)⁻¹ * φ (r₀ p) = (ψ p)⁻¹ * ψ (r₀ p) := by
  classical
  have := Fintype.ofFinite Φ
  obtain ⟨φ, h₁, h₂, h₃⟩ := h.exists_potential_kept hc ⟨hb.choose⟩ hψ hside _ Finset.univ
    Finset.univ rfl (Or.inl hb) (fun _ _ => Finset.mem_univ _) (keptSetoid_univ hc) (by
      simp only [eulerChar, numCircles] at hχ ⊢
      simp only [Finset.card_univ, ← Nat.card_eq_fintype_card]
      omega)
  exact ⟨φ, h₁, h₂, fun p => by rw [h₃ p (Finset.mem_univ _), inv_mul_cancel_left]⟩

/-- **A sphere is simply connected.** The same on a connected surface of Euler characteristic
two: the potential is found without one polygon and then fits it. -/
theorem exists_potential_of_eulerChar_eq_two [Finite Φ] {G : Type*} [Group G]
    (hc : IsConnected r₀ r₁ r₂) (hχ : eulerChar r₀ r₁ r₂ = 2) (p₀ : Φ) {ψ : Φ → G}
    (hψ : ∀ p, ψ (r₁ p) = ψ p)
    (hside : ∀ p, (ψ (r₂ p))⁻¹ * ψ (r₀ (r₂ p)) = (ψ p)⁻¹ * ψ (r₀ p)) :
    ∃ φ : Φ → G, (∀ p, φ (r₁ p) = φ p) ∧ (∀ p, φ (r₂ p) = φ p) ∧
      ∀ p, (φ p)⁻¹ * φ (r₀ p) = (ψ p)⁻¹ * ψ (r₀ p) := by
  classical
  have := Fintype.ofFinite Φ
  obtain ⟨φ, h₁, h₂, h₃⟩ := h.exists_potential_kept hc ⟨p₀⟩ hψ hside _
    (Finset.univ.erase (Quotient.mk (circleSetoid r₀ r₁) p₀)) Finset.univ rfl
    (Or.inr ⟨_, Finset.notMem_erase _ _⟩) (fun _ _ => Finset.mem_univ _) (keptSetoid_univ hc) (by
      simp only [eulerChar, numCircles] at hχ ⊢
      rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
      simp only [Finset.card_univ, ← Nat.card_eq_fintype_card]
      have : 0 < Nat.card (Quotient (circleSetoid r₀ r₁)) :=
        Nat.card_pos_iff.2 ⟨⟨Quotient.mk _ p₀⟩, inferInstance⟩
      omega)
  exact ⟨φ, h₁, h₂, fun p => by rw [h₃ p (Finset.mem_univ _), inv_mul_cancel_left]⟩

end IsBorderedSurface

end NormalSurfaces.Knottedness
