/-
Deleting a pair of neighbouring points of one curve.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Band
import Canon.Lemmas.NormalSurfaces.Knottedness.CurveSides

/-!
# Deleting pairs

Two neighbouring points of an edge on one curve of a two-sided surface are crossed oppositely. So
bands settle the pair in all regions at that edge of the complex, joining it by an arc there, and
then it is a component by itself. Without it the signed numbers are the old ones, there are two
points fewer on the edge and the defect of the double is no larger.

## Main definitions

* `PatternedComplex.IsPairFamily`: a number on every dart of an edge of the complex that names
  one pair of neighbouring points.

## Main results

* `PatternedComplex.Pattern.sign_ne_of_sameCurve`: neighbours on one curve are crossed oppositely.
* `PatternedComplex.Pattern.exists_deletePair`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles FlagMove

variable {C : PatternedComplex} {count : Fin C.size → ℕ}

/-- A number on every dart of the edge of the complex at `d` that names one pair of neighbouring
points there, the lower one first. -/
structure IsPairFamily (count : Fin C.size → ℕ) (d : Fin C.size) (j : Fin C.size → ℕ) : Prop where
  /-- The pair is among the points. -/
  lt : ∀ e, circleSetoid C.flip C.glue d e → j e + 1 < count e
  /-- The pair seen from the other end of the edge. -/
  flip : ∀ e, circleSetoid C.flip C.glue d e → j (C.flip e) + j e + 2 = count e
  /-- The pair seen from the glued region. -/
  glue : ∀ e, circleSetoid C.flip C.glue d e → C.kind e = .glued →
    j (C.glue e) + j e + 2 = count e

/-- Nothing lies between neighbouring points of an edge. -/
theorem not_between_of_succ {p q : Point count} (h : p.1 = q.1) (h' : q.2.1 = p.2.1 + 1)
    (x : Point count) : ¬ Between p.place q.place x.place := fun hb => by
  have hx : C.SameRegion p.1 x.1 := hb.sameRegion
  have hq : C.SameRegion p.1 q.1 := h ▸ Perm.SameCycle.refl _ _
  rw [between_place_iff (Perm.SameCycle.refl _ _) hq hx] at hb
  simp only [rimPos, ← h, dartDist_self, rimOffset_zero] at hb
  omega

namespace Pattern

variable (P : C.Pattern)

/-- Neighbouring points of an edge that are not joined face one another. -/
theorem isBandable_of_succ {p q : Point P.count} (h : p.1 = q.1) (h' : q.2.1 = p.2.1 + 1)
    (ha : P.arc p ≠ q) : P.IsBandable p q := by
  have hne : p ≠ q := fun e => by subst e; omega
  refine ⟨facing_of_empty P.isChordSystem (h ▸ Perm.SameCycle.refl _ _) hne ha
    (not_between_of_succ h h'), fun hk => ?_⟩
  have hkq : C.kind q.1 = .glued := h ▸ hk
  have hfst : (P.gluePoint q).1 = (P.gluePoint p).1 := by rw [fst_gluePoint, fst_gluePoint, h]
  refine Facing.symm P.isChordSystem (facing_of_empty P.isChordSystem
    (hfst ▸ Perm.SameCycle.refl _ _) (P.gluePoint.injective.ne hne.symm) (fun e => ha ?_)
    (not_between_of_succ hfst ?_))
  · rw [P.arc_gluePoint] at e
    have := P.gluePoint.injective e
    rw [← this, P.arc_arc]
  · rw [P.val_gluePoint hk, P.val_gluePoint hkq]
    have := p.2.2
    have := q.2.2
    have : P.count q.1 = P.count p.1 := by rw [h]
    omega

/-- **Neighbours on one curve are crossed oppositely.** -/
theorem sign_ne_of_sameCurve {P : C.Pattern} (hC : C.IsSpherical) {s : Point P.count → Bool}
    (hs : P.IsCoorientation s) {p q : Point P.count} (h : p.1 = q.1)
    (h' : q.2.1 = p.2.1 + 1) (hsame : P.SameCurve p q) : s p ≠ s q := by
  have harc : ∀ x, P.SameCurve p (P.arc x) ↔ P.SameCurve p x := fun x =>
    ⟨fun e => e.trans (P.sameCurve_arc x).symm, fun e => e.trans (P.sameCurve_arc x)⟩
  have hflip : ∀ x, P.SameCurve p (P.flipPoint x) ↔ P.SameCurve p x := fun x =>
    ⟨fun e => e.trans (P.sameCurve_flipPoint x).symm, fun e => e.trans (P.sameCurve_flipPoint x)⟩
  obtain ⟨ℓ, hℓ⟩ := exists_isSideLabel hC harc hflip
  have e := hℓ.add_sign_eq harc hflip hs (SameCurve.refl p) hsame
  have hgap : P.gapBefore q = p.place := Place.ext_val h.symm h'
  rw [hℓ.cross q hsame, hgap] at e
  intro heq
  rw [heq, add_assoc, add_left_cancel_iff] at e
  revert e
  cases s q <;> decide

/-- A pair family through two neighbouring points. -/
theorem exists_isPairFamily {d : Fin C.size} {i : ℕ} (hi : i + 1 < P.count d) :
    ∃ j, IsPairFamily P.count d j ∧ j d = i := by
  obtain ⟨ε, hεf, hεg⟩ := exists_alternating C.flip_flip C.flip_ne C.glue_glue
  refine ⟨fun e => if ε e = ε d then i else P.count e - 2 - i,
    ⟨fun e he => ?_, fun e he => ?_, fun e he hk => ?_⟩, if_pos rfl⟩
  all_goals have hc : P.count d = P.count e := P.count_eq_of_edge he
  · cases ε e <;> cases ε d <;> simp <;> omega
  · simp only [hεf, P.count_flip]
    cases ε e <;> cases ε d <;> simp <;> omega
  · simp only [hεg e ((C.glue_ne_iff e).2 hk), P.count_glue]
    cases ε e <;> cases ε d <;> simp <;> omega

variable {P} {d : Fin C.size} {j : Fin C.size → ℕ}

/-- The lower point of the pair on a dart. -/
def pairLow (hj : IsPairFamily P.count d j) {e : Fin C.size}
    (he : circleSetoid C.flip C.glue d e) : Point P.count :=
  ⟨e, ⟨j e, Nat.lt_of_succ_lt (hj.lt e he)⟩⟩

/-- The upper point of the pair on a dart. -/
def pairHigh (hj : IsPairFamily P.count d j) {e : Fin C.size}
    (he : circleSetoid C.flip C.glue d e) : Point P.count :=
  ⟨e, ⟨j e + 1, hj.lt e he⟩⟩

/-- The pair is joined by an arc in the region of the dart. -/
def IsSettled (P : C.Pattern) (d : Fin C.size) (j : Fin C.size → ℕ) (e : Fin C.size) : Prop :=
  ∃ (hj : IsPairFamily P.count d j) (he : circleSetoid C.flip C.glue d e),
    P.arc (pairLow hj he) = pairHigh hj he

/-- A dart of the edge seen from the other end. -/
theorem edge_flip {e : Fin C.size} (he : circleSetoid C.flip C.glue d e) :
    circleSetoid C.flip C.glue d (C.flip e) :=
  Setoid.trans' _ he (circleSetoid_left C.flip C.glue e)

/-- A dart of the edge seen from the glued region. -/
theorem edge_glue {e : Fin C.size} (he : circleSetoid C.flip C.glue d e) :
    circleSetoid C.flip C.glue d (C.glue e) :=
  Setoid.trans' _ he (circleSetoid_right C.flip C.glue e)

variable (hj : IsPairFamily P.count d j)
include hj

/-- The pair seen from the other end changes places. -/
theorem flipPoint_pair {e : Fin C.size} (he : circleSetoid C.flip C.glue d e) :
    P.flipPoint (pairLow hj he) = pairHigh hj (edge_flip he) ∧
      P.flipPoint (pairHigh hj he) = pairLow hj (edge_flip he) := by
  have := hj.flip e he
  constructor <;>
  · refine Point.ext_val (fst_flipPoint _ _) ?_
    rw [val_flipPoint]
    simp only [pairLow, pairHigh]
    omega

/-- The pair seen from the glued region changes places. -/
theorem gluePoint_pair {e : Fin C.size} (he : circleSetoid C.flip C.glue d e)
    (hk : C.kind e = .glued) :
    P.gluePoint (pairLow hj he) = pairHigh hj (edge_glue he) ∧
      P.gluePoint (pairHigh hj he) = pairLow hj (edge_glue he) := by
  have := hj.glue e he hk
  constructor <;>
  · refine Point.ext_val (fst_gluePoint _ _) ?_
    rw [P.val_gluePoint (by exact hk)]
    simp only [pairLow, pairHigh]
    omega

/-- A pair settled in a region is settled in the glued one. -/
theorem isSettled_glue {e : Fin C.size} (h : IsSettled P d j e) : IsSettled P d j (C.glue e) := by
  obtain ⟨_, he, hse⟩ := h
  by_cases hk : C.kind e = .glued
  · refine ⟨hj, edge_glue he, ?_⟩
    rw [← (gluePoint_pair hj he hk).2, ← (gluePoint_pair hj he hk).1, P.arc_gluePoint, ← hse,
      P.arc_arc]
  · rw [C.glue_eq_self hk]
    exact ⟨hj, he, hse⟩

variable {s : Point P.count → Bool} (hs : P.IsCoorientation s)
include hs

/-- One pair crossed oppositely is so from everywhere. -/
theorem sign_pair_ne (hd : s (pairLow hj (Setoid.refl' _ d)) ≠ s (pairHigh hj (Setoid.refl' _ d)))
    {e : Fin C.size} (he : circleSetoid C.flip C.glue d e) :
    s (pairLow hj he) ≠ s (pairHigh hj he) := by
  let K : Fin C.size → Prop := fun x => ∀ hx : circleSetoid C.flip C.glue d x,
    s (pairLow hj hx) ≠ s (pairHigh hj hx)
  have hf : ∀ x, K x → K (C.flip x) := fun x hx hx' => by
    have hx₀ : circleSetoid C.flip C.glue d x :=
      Setoid.trans' _ hx' (Setoid.symm' _ (circleSetoid_left C.flip C.glue x))
    have := hx hx₀
    rw [← (flipPoint_pair hj hx₀).2, ← (flipPoint_pair hj hx₀).1, hs.flip, hs.flip]
    simpa [eq_comm] using this
  have hg : ∀ x, K x → K (C.glue x) := fun x hx hx' => by
    by_cases hk : C.kind x = .glued
    · have hx₀ : circleSetoid C.flip C.glue d x :=
        Setoid.trans' _ hx' (Setoid.symm' _ (circleSetoid_right C.flip C.glue x))
      have := hx hx₀
      rw [← (gluePoint_pair hj hx₀ hk).2, ← (gluePoint_pair hj hx₀ hk).1, hs.glue _ hk,
        hs.glue _ hk]
      simpa [eq_comm] using this
    · have := C.glue_eq_self hk
      revert hx'
      rw [this]
      exact hx
  have hle : circleSetoid C.flip C.glue ≤ Setoid.ker K :=
    circleSetoid_le (fun x => propext ⟨hf x, fun h => C.flip_flip x ▸ hf _ h⟩)
      fun x => propext ⟨hg x, fun h => C.glue_glue x ▸ hg _ h⟩
  exact (cast (hle he) fun _ => hd) he

omit hs in
/-- **A band at the pair settles it and leaves the settled ones.** -/
theorem isSettled_band {f : Fin C.size} (hf : circleSetoid C.flip C.glue d f)
    (h : P.IsBandable (pairLow hj hf) (pairHigh hj hf)) :
    IsSettled (band h) d j f ∧
      ∀ e, IsSettled P d j e → IsSettled (band h) d j e := by
  set p := pairLow hj hf
  set q := pairHigh hj hf
  obtain ⟨v1, -, -, -⟩ := repair_apply P.arc_arc P.arc_ne h.facing.ne
  refine ⟨⟨hj, hf, ?_⟩, ?_⟩
  · show FlagMove.band P.arc P.gluePoint p q p = q
    by_cases hp : C.kind p.1 = .glued
    swap
    · rw [band_eq_repair_of_lake h hp, v1]
    have hrep : ∀ x, C.SameRegion x.1 (repair P.arc p q x).1 :=
      (h.facing.isChordSystem_repair P.isChordSystem).sameRegion
    have gp : ¬ C.SameRegion p.1 (P.gluePoint p).1 :=
      not_sameRegion_gluePoint hp (Perm.SameCycle.refl _ _)
    have gq : ¬ C.SameRegion p.1 (P.gluePoint q).1 :=
      not_sameRegion_gluePoint hp h.facing.sameRegion
    have hout : ∀ {z : Point P.count}, ¬ C.SameRegion p.1 z.1 → p ≠ z ∧ p ≠ repair P.arc p q z :=
      fun {z} hz => ⟨fun e => hz (by rw [← e]; exact Perm.SameCycle.refl _ _),
        fun e => hz (Perm.SameCycle.symm (by rw [e]; exact hrep z))⟩
    rw [FlagMove.band, repair_of_ne (repair_repair P.arc_arc) (hout gp).1 (hout gp).2 (hout gq).1
      (hout gq).2, v1]
  · intro e hse
    obtain ⟨_, he, hse'⟩ := hse
    refine ⟨hj, he, ?_⟩
    set x := pairLow hj he
    set y := pairHigh hj he
    have hne : e ≠ f := by
      rintro rfl
      exact h.facing.arc_ne hse'
    have hpx : x ≠ p := fun e' => hne (congrArg Sigma.fst e')
    have hqx : x ≠ q := fun e' => hne (congrArg Sigma.fst e')
    have hpy : y ≠ p := fun e' => hne (congrArg Sigma.fst e')
    have hqy : y ≠ q := fun e' => hne (congrArg Sigma.fst e')
    have hτ : repair P.arc p q x = y := by
      rw [repair_of_ne P.arc_arc hpx (fun e' => hpy ?_) hqx fun e' => hqy ?_, hse']
      · rw [← hse', e', P.arc_arc]
      · rw [← hse', e', P.arc_arc]
    show FlagMove.band P.arc P.gluePoint p q x = y
    by_cases hp : C.kind p.1 = .glued
    swap
    · rw [band_eq_repair_of_lake h hp, hτ]
    have hg : e ≠ C.glue f := by
      rintro rfl
      obtain ⟨_, hf', e'⟩ := isSettled_glue hj (P := P) ⟨hj, he, hse'⟩
      have : C.glue (C.glue f) = f := C.glue_glue f
      refine h.facing.arc_ne ?_
      revert hf' e'
      rw [this]
      exact fun _ e' => e'
    have hgx : ∀ {z : Point P.count}, z.1 = f → x ≠ P.gluePoint z ∧ y ≠ P.gluePoint z :=
      fun {z} hz => ⟨fun e' => hg (by rw [← hz, ← fst_gluePoint, ← e']; rfl),
        fun e' => hg (by rw [← hz, ← fst_gluePoint, ← e']; rfl)⟩
    rw [FlagMove.band, repair_of_ne (repair_repair P.arc_arc) (hgx rfl).1
      (fun e' => (hgx (z := p) rfl).2 ?_) (hgx rfl).1 (fun e' => (hgx (z := q) rfl).2 ?_), hτ]
    · rw [← hτ, e', repair_repair P.arc_arc]
    · rw [← hτ, e', repair_repair P.arc_arc]

end Pattern

open Classical in
/-- **The pair can be settled everywhere**, keeping the coorientation and not raising the defect of
the double. -/
theorem Pattern.exists_settled {d : Fin C.size} {j : Fin C.size → ℕ} (n : ℕ) (P : C.Pattern)
    (s : Point P.count → Bool) (hs : P.IsCoorientation s) (hj : IsPairFamily P.count d j)
    (hd : s (pairLow hj (Setoid.refl' _ d)) ≠ s (pairHigh hj (Setoid.refl' _ d)))
    (hsame : P.SameCurve (pairLow hj (Setoid.refl' _ d)) (pairHigh hj (Setoid.refl' _ d)))
    (hn : (Finset.univ.filter fun e =>
      circleSetoid C.flip C.glue d e ∧ ¬ IsSettled P d j e).card ≤ n) :
    ∃ (R : C.Pattern) (t : Point R.count → Bool), R.IsCoorientation t ∧
      R.count = P.count ∧ R.signedCount t = P.signedCount s ∧
      R.doubleDefect ≤ P.doubleDefect ∧ (∃ hj : IsPairFamily R.count d j,
        t (pairLow hj (Setoid.refl' _ d)) ≠ t (pairHigh hj (Setoid.refl' _ d))) ∧
      ∀ e, circleSetoid C.flip C.glue d e → IsSettled R d j e := by
  induction n generalizing P with
  | zero =>
    refine ⟨P, s, hs, rfl, rfl, le_rfl, ⟨hj, hd⟩, fun e he => ?_⟩
    by_contra h
    have := Finset.card_eq_zero.1 (Nat.le_zero.1 hn)
    exact absurd (Finset.eq_empty_iff_forall_notMem.1 this e) (by simp [he, h])
  | succ n ih =>
    by_cases hall : ∀ e, circleSetoid C.flip C.glue d e → IsSettled P d j e
    · exact ⟨P, s, hs, rfl, rfl, le_rfl, ⟨hj, hd⟩, hall⟩
    -- a dart where the pair is on one curve but not joined
    obtain ⟨f, hf, hsf, hns, hfd⟩ : ∃ (f : Fin C.size) (hf : circleSetoid C.flip C.glue d f),
        P.SameCurve (pairLow hj hf) (pairHigh hj hf) ∧ ¬ IsSettled P d j f ∧
          (IsSettled P d j d ∨ f = d) := by
      by_cases hd' : IsSettled P d j d
      swap
      · exact ⟨d, Setoid.refl' _ d, hsame, hd', Or.inr rfl⟩
      by_contra hno
      apply hall
      let K : Fin C.size → Prop := fun x => IsSettled P d j x
      have hK : ∀ x, K x → K (C.flip x) := fun x hx => by
        by_contra hx'
        obtain ⟨_, hx₀, hse⟩ := hx
        refine hno ⟨C.flip x, edge_flip hx₀, ?_, hx', Or.inl hd'⟩
        rw [← (flipPoint_pair hj hx₀).2, ← (flipPoint_pair hj hx₀).1]
        have h₁ := (P.sameCurve_flipPoint (pairHigh hj hx₀)).symm
        have h₂ := P.sameCurve_flipPoint (pairLow hj hx₀)
        have h₃ := P.sameCurve_arc (pairLow hj hx₀)
        rw [hse] at h₃
        exact h₁.trans (h₃.symm.trans h₂)
      have hle : circleSetoid C.flip C.glue ≤ Setoid.ker K :=
        circleSetoid_le (fun x => propext ⟨hK x, fun h => C.flip_flip x ▸ hK _ h⟩)
          fun x => propext ⟨isSettled_glue hj, fun h => C.glue_glue x ▸ isSettled_glue hj h⟩
      exact fun e he => cast (hle he) hd'
    have harc : P.arc (pairLow hj hf) ≠ pairHigh hj hf := fun e => hns ⟨hj, hf, e⟩
    have hb := P.isBandable_of_succ (p := pairLow hj hf) (q := pairHigh hj hf) rfl rfl harc
    have hsf' := sign_pair_ne hj hs hd hf
    obtain ⟨h₁, h₂⟩ := isSettled_band hj hf hb
    have hle : (band hb).doubleDefect ≤ P.doubleDefect := by
      have := cost_band_le_of_sameCurve hs hb hsf hsf'
      have hc : (band hb).crossings = P.crossings := rfl
      unfold cost at this
      omega
    -- the pair stays on one curve at its first dart
    have hsame' : (band hb).SameCurve (pairLow hj (Setoid.refl' _ d))
        (pairHigh hj (Setoid.refl' _ d)) := by
      rcases hfd with hd' | rfl
      · obtain ⟨_, _, e⟩ := h₂ d hd'
        have := (band hb).sameCurve_arc (pairLow hj (Setoid.refl' _ d))
        rwa [e] at this
      · obtain ⟨_, _, e⟩ := h₁
        have := (band hb).sameCurve_arc (pairLow hj (Setoid.refl' _ f))
        rwa [e] at this
    have hless : (Finset.univ.filter fun e =>
        circleSetoid C.flip C.glue d e ∧ ¬ IsSettled (band hb) d j e).card ≤ n := by
      refine Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card ?_) hn)
      refine (Finset.ssubset_iff_of_subset fun e he => ?_).2 ⟨f, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        exact ⟨he.1, fun h => he.2 (h₂ e h)⟩
      · simp [hf, hns]
      · simp [hf, h₁]
    obtain ⟨R, t, ht, hc, hsig, hdef, hjd, hset⟩ := ih (band hb) s
      (isCoorientation_band hs hb hsf') hj hd hsame' hless
    exact ⟨R, t, ht, hc, hsig, hdef.trans hle, hjd, hset⟩

open Classical in
/-- **Deleting a pair of neighbours of one curve**: the signed numbers stay, the edge loses two
points and the defect of the double does not rise. -/
theorem Pattern.exists_deletePair {P : C.Pattern} (hC : C.IsSpherical)
    {s : Point P.count → Bool} (hs : P.IsCoorientation s) {p q : Point P.count} (h : p.1 = q.1)
    (h' : q.2.1 = p.2.1 + 1) (hsame : P.SameCurve p q) :
    ∃ (Q : C.Pattern) (t : Point Q.count → Bool), Q.IsCoorientation t ∧
      Q.signedCount t = P.signedCount s ∧ Q.doubleDefect ≤ P.doubleDefect ∧
      ∀ e, Q.count e = if circleSetoid C.flip C.glue p.1 e then P.count e - 2 else P.count e := by
  obtain ⟨d, i⟩ := p
  obtain ⟨d', i'⟩ := q
  obtain rfl : d = d' := h
  have hi : i'.1 = i.1 + 1 := h'
  obtain ⟨j, hj, hjd⟩ := P.exists_isPairFamily (d := d) (i := i.1) (by have := i'.2; omega)
  have elow : pairLow hj (Setoid.refl' _ d) = ⟨d, i⟩ := Point.ext_val rfl hjd
  have ehigh : pairHigh hj (Setoid.refl' _ d) = ⟨d, i'⟩ :=
    Point.ext_val rfl (show j d + 1 = i'.1 by omega)
  have hne : s ⟨d, i⟩ ≠ s ⟨d, i'⟩ := sign_ne_of_sameCurve hC hs rfl h' hsame
  obtain ⟨R, t, ht, hc, hsig, hdef, ⟨hjR, hdR⟩, hset⟩ := exists_settled _ P s hs hj
    (by rw [elow, ehigh]; exact hne) (by rw [elow, ehigh]; exact hsame) le_rfl
  -- the pairs are a component
  let M : Point R.count → Prop := fun x =>
    circleSetoid C.flip C.glue d x.1 ∧ (x.2.1 = j x.1 ∨ x.2.1 = j x.1 + 1)
  have hMf : ∀ x, M x → M (R.flipPoint x) := fun x hx => by
    obtain ⟨he, hor⟩ := hx
    have := hjR.flip x.1 he
    refine ⟨by rw [fst_flipPoint]; exact edge_flip he, ?_⟩
    rw [val_flipPoint, fst_flipPoint]
    omega
  have hMg : ∀ x, M x → M (R.gluePoint x) := fun x hx => by
    by_cases hk : C.kind x.1 = .glued
    · obtain ⟨he, hor⟩ := hx
      have := hjR.glue x.1 he hk
      refine ⟨by rw [fst_gluePoint]; exact edge_glue he, ?_⟩
      rw [R.val_gluePoint hk, fst_gluePoint]
      omega
    · rwa [R.gluePoint_eq_self hk]
  have hMa : ∀ x, M x → M (R.arc x) := fun x hx => by
    obtain ⟨he, hor⟩ := hx
    obtain ⟨_, he', e⟩ := hset x.1 he
    rcases hor with hx' | hx'
    · rw [show x = pairLow hjR he' from Point.ext_val rfl hx', e]
      exact ⟨he', Or.inr rfl⟩
    · rw [show x = pairHigh hjR he' from Point.ext_val rfl hx', ← e, R.arc_arc]
      exact ⟨he', Or.inl rfl⟩
  have hM : R.IsPartition M := ⟨fun x => ⟨fun h => R.arc_arc x ▸ hMa _ h, hMa x⟩,
    fun x => ⟨fun h => R.flipPoint_flipPoint x ▸ hMf _ h, hMf x⟩,
    fun x => ⟨fun h => R.gluePoint_gluePoint x ▸ hMg _ h, hMg x⟩⟩
  have hnum : ∀ {e} (he : circleSetoid C.flip C.glue d e), keptNumbers M e =
      ({⟨j e, Nat.lt_of_succ_lt (hjR.lt e he)⟩, ⟨j e + 1, hjR.lt e he⟩} :
        Finset (Fin (R.count e))) := fun {e} he => by
    ext k
    simp [keptNumbers, M, he, Fin.ext_iff]
  have hsub : ∀ e, ¬ circleSetoid C.flip C.glue d e → keptNumbers M e = ∅ := fun e he => by
    simp [keptNumbers, M, he]
  have hcard : ∀ e,
      partCount M e = if circleSetoid C.flip C.glue d e then 2 else 0 := fun e => by
    by_cases he : circleSetoid C.flip C.glue d e
    · rw [if_pos he, partCount, hnum he, Finset.card_pair (by simp)]
    · rw [if_neg he, partCount, hsub e he, Finset.card_empty]
  -- their signed numbers cancel
  have hzero : ∀ e, (part hM).signedCount (t ∘ oldPoint M) e = 0 := fun e => by
    show ∑ k : Fin (partCount M e), sideSign (t ⟨e, (keptNumbers M e).orderEmbOfFin rfl k⟩) = 0
    change ∑ k : Fin (keptNumbers M e).card,
      sideSign (t ⟨e, (keptNumbers M e).orderEmbOfFin rfl k⟩) = 0
    rw [← Finset.sum_image (f := fun k => sideSign (t ⟨e, k⟩))
      (fun a _ b _ e' => ((keptNumbers M e).orderEmbOfFin rfl).injective e'),
      Finset.image_orderEmbOfFin_univ]
    by_cases he : circleSetoid C.flip C.glue d e
    · rw [hnum he, Finset.sum_pair (by simp)]
      have := sign_pair_ne hjR ht hdR he
      revert this
      show t (pairLow hjR he) ≠ t (pairHigh hjR he) →
        sideSign (t (pairLow hjR he)) + sideSign (t (pairHigh hjR he)) = 0
      cases t (pairLow hjR he) <;> cases t (pairHigh hjR he) <;> simp [sideSign]
    · rw [hsub e he, Finset.sum_empty]
  refine ⟨part hM.compl, _, ht.part hM.compl, ?_, ?_, fun e => ?_⟩
  · rw [← hsig]
    funext e
    rw [signedCount_eq_add hM t e, hzero e, zero_add]
  · have := doubleDefect_eq_add hM
    have := (part hM).doubleDefect_nonneg
    omega
  · show partCount (fun x => ¬ M x) e = _
    have h₁ := count_eq_add (P := R) (keep := M) e
    rw [hcard e] at h₁
    rw [← congrFun hc e]
    split_ifs at h₁ ⊢ <;> omega

end NormalSurfaces.Knottedness.PatternedComplex
