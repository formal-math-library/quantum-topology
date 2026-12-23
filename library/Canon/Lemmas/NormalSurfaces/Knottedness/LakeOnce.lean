/-
The curves of a least surface cross every lake once at most.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.EdgeOnce

/-!
# Lakes are crossed once by a curve

When a curve has two arcs in a lake, two of its points there with fewest points between them face
one another, and a band between them splits the curve. The surface then either stays connected,
and loses cost, or falls apart into smaller ones.

## Main results

* `PatternedComplex.Pattern.exists_facing_sameCurve`: the facing points.
* `PatternedComplex.Pattern.IsLeastSurface.eq_arc_of_sameCurve`: a curve has one arc in a lake.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles

variable {C : PatternedComplex}

/-- The points of one region strictly between two of them are no more inside a stretch. -/
theorem between_trans {count : Fin C.size → ℕ} {p q r x : Point count}
    (hq : C.SameRegion p.1 q.1) (hr : Between p.place q.place r.place) :
    (Between p.place r.place x.place → Between p.place q.place x.place) ∧
      (Between r.place q.place x.place → Between p.place q.place x.place) := by
  have hr' : C.SameRegion p.1 r.1 := hr.sameRegion
  rw [between_place_iff (Perm.SameCycle.refl _ _) hq hr'] at hr
  constructor <;> intro h
  · have hx : C.SameRegion p.1 x.1 := h.sameRegion
    rw [between_place_iff (Perm.SameCycle.refl _ _) hr' hx] at h
    rw [between_place_iff (Perm.SameCycle.refl _ _) hq hx]
    omega
  · have hx : C.SameRegion p.1 x.1 := hr'.trans h.sameRegion
    rw [between_place_iff hr' hq hx] at h
    rw [between_place_iff (Perm.SameCycle.refl _ _) hq hx]
    omega

/-- Of two points between two others, one comes first. -/
theorem between_or_between {count : Fin C.size → ℕ} {p q r x : Point count}
    (hq : C.SameRegion p.1 q.1) (hr : Between p.place q.place r.place)
    (hx : Between p.place q.place x.place) (hne : r ≠ x) :
    Between p.place x.place r.place ∨ Between p.place r.place x.place := by
  have hr' : C.SameRegion p.1 r.1 := hr.sameRegion
  have hx' : C.SameRegion p.1 x.1 := hx.sameRegion
  have hne' : rimPos p.1 r ≠ rimPos p.1 x := fun e => hne (Pattern.place_injective (by
    rw [← rimPlace_rimPos hr', ← rimPlace_rimPos hx', e]))
  rw [between_place_iff (Perm.SameCycle.refl _ _) hq hr'] at hr
  rw [between_place_iff (Perm.SameCycle.refl _ _) hq hx'] at hx
  rw [between_place_iff (Perm.SameCycle.refl _ _) hx' hr',
    between_place_iff (Perm.SameCycle.refl _ _) hr' hx']
  omega

/-- The first end of a stretch is not inside it. -/
theorem not_between_left {count : Fin C.size → ℕ} {p q : Point count}
    (hq : C.SameRegion p.1 q.1) : ¬ Between p.place q.place p.place := by
  rw [between_place_iff (Perm.SameCycle.refl _ _) hq (Perm.SameCycle.refl _ _)]
  omega

/-- The last end of a stretch is not inside it. -/
theorem not_between_right {count : Fin C.size → ℕ} {p q : Point count}
    (hq : C.SameRegion p.1 q.1) : ¬ Between p.place q.place q.place := by
  rw [between_place_iff (Perm.SameCycle.refl _ _) hq hq]
  omega

namespace Pattern

variable {P : C.Pattern}

/-- **A side is kept along a stretch of rim without points of the curves**, up to its last
point. -/
theorem IsSideLabel.eq_of_no_between {S : Point P.count → Prop} [DecidablePred S]
    {ℓ : Place P.count → ZMod 2} (hℓ : P.IsSideLabel S ℓ) {p q : Point P.count}
    (hq : C.SameRegion p.1 q.1) (hne : p ≠ q)
    (hno : ∀ x, S x → ¬ Between p.place q.place x.place) :
    ℓ q.place = ℓ p.place + if S q then 1 else 0 := by
  classical
  let f : ℕ → Place P.count := fun n => (succPlace P.count)^[n] p.place
  have hex : ∃ n, f n = q.place := exists_iterate_succPlace_eq hq
  set K := Nat.find hex
  have hK : f K = q.place := Nat.find_spec hex
  have hmin : ∀ i < K, f i ≠ q.place := fun i hi => Nat.find_min hex hi
  have key : ∀ n ≤ K, ℓ (f n) = ℓ p.place + if n = K ∧ S q then 1 else 0 := by
    intro n
    induction n with
    | zero =>
      intro _
      show ℓ p.place = _
      rw [if_neg fun e' => hne (place_injective (show p.place = q.place by
        rw [← hK, ← e'.1]; rfl)), add_zero]
    | succ n ih =>
      intro hn
      have hf : f (n + 1) = succPlace P.count (f n) := iterate_succ_apply' _ _ _
      have ih' := ih (by omega)
      rw [if_neg (by omega), add_zero] at ih'
      by_cases hlt : (f n).2.1 < P.count (f n).1
      · let z : Point P.count := ⟨(f n).1, ⟨(f n).2.1, hlt⟩⟩
        have hz : succPlace P.count (f n) = z.place := by rw [succPlace, dif_pos hlt]; rfl
        have hg : P.gapBefore z = f n := Place.ext_val rfl rfl
        rcases hn.eq_or_lt with e' | e'
        · have hzq : z = q := place_injective ((hz.symm.trans hf.symm).trans (by rw [e']; exact hK))
          by_cases hS : S z
          · rw [hf, hz, hℓ.cross z hS, hg, ih', if_pos ⟨e', hzq ▸ hS⟩]
          · rw [hf, hz, hℓ.pass z hS, hg, ih', if_neg fun h => hS (hzq ▸ h.2), add_zero]
        · have hzS : ¬ S z := fun hS => hno z hS
            ⟨n + 1, Nat.succ_pos n, hf.trans hz, fun i hi => hmin i (by omega)⟩
          rw [hf, hz, hℓ.pass z hzS, hg, ih', if_neg (by omega), add_zero]
      · have hx' : f n = ⟨(f n).1, Fin.last _⟩ := Place.ext_val rfl (by
          have := (f n).2.2
          simp only [Fin.val_last]
          omega)
        have hz : succPlace P.count (f n) = ⟨C.next (f n).1, 0⟩ := by
          rw [succPlace, dif_neg hlt]
        have hne' : n + 1 ≠ K := fun e' => by
          have h0 := congrArg (fun y : Place P.count => y.2.1)
            ((hz.symm.trans hf.symm).trans (show f (n + 1) = q.place by rw [e']; exact hK))
          simp [Point.place] at h0
        rw [hf, hz, hℓ.corner, ← hx', ih', if_neg (fun h => hne' h.1), add_zero]
  have := key K le_rfl
  rw [hK] at this
  simpa using this

/-- **A side changes an even number of times between points of one side**: a point of the curves
between two points of one side, off the curves, is not alone there. -/
theorem IsSideLabel.exists_other_between {S : Point P.count → Prop} {ℓ : Place P.count → ZMod 2}
    (hℓ : P.IsSideLabel S ℓ) {p q r : Point P.count} (hq : C.SameRegion p.1 q.1)
    (hSq : ¬ S q) (hSr : S r) (he : ℓ q.place = ℓ p.place)
    (hr : Between p.place q.place r.place) :
    ∃ x, x ≠ r ∧ S x ∧ Between p.place q.place x.place := by
  classical
  by_contra hno
  have hrq : C.SameRegion r.1 q.1 := hr.sameRegion.symm.trans hq
  have hpr : C.SameRegion p.1 r.1 := hr.sameRegion
  have h₁ := hℓ.eq_of_no_between hpr (fun e => not_between_left hq (e ▸ hr))
    fun x hx hb => hno ⟨x, fun e => not_between_right hpr (e ▸ hb), hx,
      (between_trans hq hr).1 hb⟩
  have h₂ := hℓ.eq_of_no_between hrq (fun e => hSq (e ▸ hSr))
    fun x hx hb => hno ⟨x, fun e => not_between_left hrq (e ▸ hb), hx, (between_trans hq hr).2 hb⟩
  rw [if_pos hSr] at h₁
  rw [if_neg hSq, add_zero, he, h₁] at h₂
  exact one_ne_zero (add_eq_left.1 h₂.symm)

/-- **Two arcs of one curve in a region** leave facing points of one curve there, of different
arcs. -/
theorem exists_facing_sameCurve (hC : C.IsSpherical) {p q : Point P.count}
    (hpq : C.SameRegion p.1 q.1) (hne : p ≠ q) (harc : P.arc p ≠ q) (hs : P.SameCurve p q) :
    ∃ p' q', C.SameRegion p.1 p'.1 ∧ P.SameCurve p' q' ∧ Facing P.arc p' q' ∧
      ∀ x, P.SameCurve p' x → ¬ Between p'.place q'.place x.place := by
  classical
  induction hn : (Finset.univ.filter fun x : Point P.count =>
      Between p.place q.place x.place).card using Nat.strong_induction_on generalizing p q with
  | _ n ih =>
    subst hn
    have smaller : ∀ (u v : Point P.count), C.SameRegion p.1 u.1 → C.SameRegion u.1 v.1 → u ≠ v →
        P.arc u ≠ v → P.SameCurve u v →
        (∀ x : Point P.count, Between u.place v.place x.place → Between p.place q.place x.place) →
        (∃ x : Point P.count, Between p.place q.place x.place ∧
          ¬ Between u.place v.place x.place) →
        ∃ p' q', C.SameRegion p.1 p'.1 ∧ P.SameCurve p' q' ∧ Facing P.arc p' q' ∧
          ∀ x, P.SameCurve p' x → ¬ Between p'.place q'.place x.place := by
      intro u v hu huv h₁ h₂ h₃ h₄ ⟨x, hx, hx'⟩
      obtain ⟨p', q', hp', rest⟩ := ih _ (Finset.card_lt_card
        ((Finset.ssubset_iff_of_subset fun y hy => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          exact h₄ y hy).2 ⟨x, by simpa using hx, by simpa using hx'⟩)) huv h₁ h₂ h₃ rfl
      exact ⟨p', q', hu.trans hp', rest⟩
    by_cases hown : ∃ r, P.SameCurve p r ∧ Between p.place q.place r.place
    · obtain ⟨r, hsr, hr⟩ := hown
      have hpr : p ≠ r := fun e => not_between_left hpq (e ▸ hr)
      have hrq : r ≠ q := fun e => not_between_right hpq (e ▸ hr)
      by_cases har : P.arc p = r
      · refine smaller r q hr.sameRegion (hr.sameRegion.symm.trans hpq) hrq
          (fun e => hne (by rw [← e, ← har, P.arc_arc])) (hsr.symm.trans hs)
          (fun x => (between_trans hpq hr).2) ⟨r, hr, ?_⟩
        exact not_between_left (hr.sameRegion.symm.trans hpq)
      · exact smaller p r (Perm.SameCycle.refl _ _) hr.sameRegion hpr har hsr
          (fun x => (between_trans hpq hr).1) ⟨r, hr, not_between_right hr.sameRegion⟩
    by_cases hout : ∃ r, Between p.place q.place r.place ∧
        ¬ Between p.place q.place (P.arc r).place
    · obtain ⟨r, hr, har⟩ := hout
      let S := P.SameCurve r
      have harcS : ∀ x, S (P.arc x) ↔ S x := fun x =>
        ⟨fun e => e.trans (P.sameCurve_arc x).symm, fun e => e.trans (P.sameCurve_arc x)⟩
      have hflipS : ∀ x, S (P.flipPoint x) ↔ S x := fun x =>
        ⟨fun e => e.trans (P.sameCurve_flipPoint x).symm,
          fun e => e.trans (P.sameCurve_flipPoint x)⟩
      obtain ⟨ℓ, hℓ⟩ := exists_isSideLabel hC harcS hflipS
      have hSp : ¬ S p := fun e => hown ⟨r, e.symm, hr⟩
      obtain ⟨x, hxr, hSx, hx⟩ := hℓ.exists_other_between hpq
        (fun e => hSp (e.trans hs.symm)) (SameCurve.refl r)
        (hℓ.eq_of_sameCurve harcS hflipS hSp hs) hr
      rcases between_or_between hpq hr hx hxr.symm with h | h
      · -- the first of them comes first
        refine smaller r x hr.sameRegion (hr.sameRegion.symm.trans hx.sameRegion) hxr.symm
          (fun e => har (e ▸ hx)) hSx
          (fun y hy => (between_trans hpq hx).1
              ((between_trans (q := x) (r := r) hx.sameRegion h).2 hy)) ⟨r, hr, ?_⟩
        exact not_between_left (hr.sameRegion.symm.trans hx.sameRegion)
      · refine smaller x r hx.sameRegion (hx.sameRegion.symm.trans hr.sameRegion) hxr
          (fun e => har ?_) hSx.symm
          (fun y hy => (between_trans hpq hr).1
              ((between_trans (q := r) (r := x) hr.sameRegion h).2 hy)) ⟨r, hr, ?_⟩
        · rw [← e, P.arc_arc]; exact hx
        · exact not_between_right (hx.sameRegion.symm.trans hr.sameRegion)
    push Not at hown hout
    refine ⟨p, q, Perm.SameCycle.refl _ _, hs,
      ⟨hpq, hne, harc, fun r r₁ r₂ r₃ r₄ => ?_, ?_⟩, hown⟩
    · by_cases hr : C.SameRegion p.1 r.1
      · refine between_pair_comm hpq hr (hr.trans (P.sameRegion_arc r)) r₁ r₃
          (fun e => r₂ (by rw [← e, P.arc_arc])) (fun e => r₄ (by rw [← e, P.arc_arc])) hne
          (P.arc_ne r).symm ⟨fun h => hout r h, fun h => ?_⟩
        simpa [P.arc_arc] using hout (P.arc r) h
      · exact iff_of_false (fun h => hr h.sameRegion.symm)
          fun h => hr (hpq.trans h.sameRegion.symm)
    · exact iff_of_false (hown _ (P.sameCurve_arc p))
        (hown _ (hs.trans (P.sameCurve_arc q)))

/-- Points of one region between which nothing of their curve lies are crossed oppositely when
they are on one curve. -/
theorem sign_ne_of_facing (hC : C.IsSpherical) {s : Point P.count → Bool}
    (hs : P.IsCoorientation s) {p q : Point P.count} (hq : C.SameRegion p.1 q.1)
    (hsame : P.SameCurve p q) (hne : p ≠ q)
    (hno : ∀ x, P.SameCurve p x → ¬ Between p.place q.place x.place) : s p ≠ s q := by
  have harc : ∀ x, P.SameCurve p (P.arc x) ↔ P.SameCurve p x := fun x =>
    ⟨fun e => e.trans (P.sameCurve_arc x).symm, fun e => e.trans (P.sameCurve_arc x)⟩
  have hflip : ∀ x, P.SameCurve p (P.flipPoint x) ↔ P.SameCurve p x := fun x =>
    ⟨fun e => e.trans (P.sameCurve_flipPoint x).symm, fun e => e.trans (P.sameCurve_flipPoint x)⟩
  obtain ⟨ℓ, hℓ⟩ := exists_isSideLabel hC harc hflip
  have e := hℓ.add_sign_eq harc hflip hs (SameCurve.refl p) hsame
  have hstep : ℓ q.place = ℓ p.place + 1 := by
    classical
    rw [hℓ.eq_of_no_between hq hne hno, if_pos hsame]
  rw [hstep, add_assoc, add_left_cancel_iff] at e
  intro heq
  rw [heq] at e
  revert e
  cases s q <;> decide

/-- **A curve of a least surface has one arc in a lake.** -/
theorem IsLeastSurface.eq_arc_of_sameCurve (h : P.IsLeastSurface) (hC : C.IsSpherical)
    {p q : Point P.count} (hk : C.kind p.1 = .lake) (hpq : C.SameRegion p.1 q.1) (hne : p ≠ q)
    (hsame : P.SameCurve p q) : P.arc p = q := by
  by_contra harc
  obtain ⟨u, v, hu, huv, hf, hno⟩ := exists_facing_sameCurve hC hpq hne harc hsame
  obtain ⟨s, hs, hn⟩ := h.1
  have hku : C.kind u.1 ≠ .glued := by
    rw [C.kind_eq_of_sameRegion hu, hk]
    decide
  have hb : P.IsBandable u v := ⟨hf, fun e => absurd e hku⟩
  have hsign := sign_ne_of_facing hC hs hf.sameRegion huv hf.ne hno
  have hs' := isCoorientation_band hs hb hsign
  have hle := cost_band_le_of_sameCurve hs hb huv hsign
  have hconn := h.isConnected_of_le (Q := band hb) hs' hn hle fun _ => le_rfl
  have e₁ := cost_eq_of_isConnected hconn (p := u) hku
  have e₂ := cost_eq_of_isConnected h.isConnected (p := u) hku
  have e₃ := eulerChar_band hs hb hku huv hsign
  refine h.false_of_rank_lt (Q := band hb) hs' hn (rank_lt_of_cost_lt ?_)
  have : (band hb).crossings = P.crossings := rfl
  omega

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
