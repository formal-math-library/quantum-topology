/-
The arcs in the four-sided lakes of truncated bridges.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.TruncateStraight
import Canon.Lemmas.NormalSurfaces.Knottedness.Noncrossing

/-!
# The arcs in the new lakes

Disjoint arcs in a lake with four edges that are not all between opposite edges have two
neighbouring ends, on one edge or at one corner. If all join opposite edges they all join the same
two. So a surface in a truncated complex has neighbours to be removed in a new lake, or crosses
one between the short edges only, or is straight.

## Main results

* `PatternedComplex.Pattern.exists_return_neighbours`: a returning arc has neighbours inside.
* `PatternedComplex.Pattern.exists_corner_neighbours`: so has an arc round a corner.
* `PatternedComplex.Pattern.return_or_corner_or_across_or_isStraight`: the four cases.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function

variable {C : PatternedComplex}

namespace Pattern

/-- An arc back to its own dart has two neighbours joined inside it. -/
theorem exists_return_neighbours (P : C.Pattern) {p : Point P.count} (h : (P.arc p).1 = p.1) :
    ∃ a b : Point P.count, a.1 = p.1 ∧ a.1 = b.1 ∧ b.2.1 = a.2.1 + 1 ∧ P.arc a = b := by
  suffices ∀ (n : ℕ) (a : Point P.count), a.1 = p.1 → (P.arc a).1 = p.1 →
      (P.arc a).2.1 = a.2.1 + n + 1 →
      ∃ a b : Point P.count, a.1 = p.1 ∧ a.1 = b.1 ∧ b.2.1 = a.2.1 + 1 ∧ P.arc a = b by
    rcases lt_trichotomy p.2.1 (P.arc p).2.1 with hlt | he | hlt
    · exact this ((P.arc p).2.1 - p.2.1 - 1) p rfl h (by omega)
    · exact absurd (Point.ext_val h he.symm) (P.arc_ne p)
    · refine this (p.2.1 - (P.arc p).2.1 - 1) (P.arc p) h (by rw [P.arc_arc]) ?_
      rw [P.arc_arc]
      omega
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a ha hb hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact ⟨a, P.arc a, ha, ha.trans hb.symm, hn, rfl⟩
    have hlt : a.2.1 + 1 < P.count p.1 := by
      have := (P.arc a).2.2.trans_eq (congrArg P.count hb)
      omega
    let q : Point P.count := ⟨p.1, ⟨a.2.1 + 1, hlt⟩⟩
    have hreg : ∀ x : Point P.count, x.1 = p.1 → C.SameRegion p.1 x.1 := fun x hx =>
      hx ▸ Perm.SameCycle.refl _ _
    have hqn : q.2.1 = a.2.1 + 1 := rfl
    have hq1 : q.1 = p.1 := rfl
    have hy : C.SameRegion p.1 (P.arc q).1 := P.sameRegion_arc q
    have hB := (between_place_iff (hreg a ha) (hreg _ hb) hy).1 (P.between_arc a q
      ((between_place_iff (hreg a ha) (hreg _ hb) (hreg q rfl)).2 (Or.inl (by
        simp only [rimPos, ha, hb, q]
        omega))))
    have hpos' : rimPos p.1 a < rimPos p.1 (P.arc a) := by
      simp only [rimPos, ha, hb]
      omega
    have hy1 : (P.arc q).1 = p.1 := by
      have hd : dartDist p.1 (P.arc q).1 = 0 := by
        by_contra hne
        have := rimPos_lt_rimPos_of_dartDist_lt (q := P.arc q) (hreg _ hb) (by
          rw [hb, dartDist_self]
          omega)
        omega
      have := (dartDist_spec hy).2
      rw [hd] at this
      simpa using this.symm
    have hne : (P.arc q).2.1 ≠ a.2.1 + 1 := fun e => P.arc_ne q (Point.ext_val hy1 e)
    simp only [rimPos, ha, hb, hy1] at hB
    exact ih ((P.arc q).2.1 - q.2.1 - 1) (by omega) q rfl hy1 (by omega)

/-- A dart after another one on the rim is one step away. -/
theorem dartDist_next {d : Fin C.size} (hne : C.next d ≠ d) : dartDist d (C.next d) = 1 := by
  have hd : C.SameRegion d (C.next d) := Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
  have hper := minimalPeriod_next_pos d
  have hper' : minimalPeriod C.next d ≠ 1 := fun e => hne (by
    have := iterate_minimalPeriod (f := C.next) (x := d)
    rw [e] at this
    simpa using this)
  exact iterate_injOn_Iio_minimalPeriod (dartDist_spec hd).1 (show 1 < _ by omega)
    (dartDist_spec hd).2

/-- An arc round a corner, without returns there, has neighbours joined at the corner. -/
theorem exists_corner_neighbours (P : C.Pattern) {d : Fin C.size} (hne : C.next d ≠ d)
    (hno : ∀ x : Point P.count, x.1 = d ∨ x.1 = C.next d → (P.arc x).1 ≠ x.1)
    {p₀ : Point P.count} (hp₀ : p₀.1 = d) (ha₀ : (P.arc p₀).1 = C.next d) :
    ∃ p q : Point P.count, p.1 = d ∧ p.2.1 + 1 = P.count p.1 ∧ q.1 = C.next p.1 ∧
      q.2.1 = 0 ∧ P.arc p = q := by
  classical
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image
    ({x | x.1 = d ∧ (P.arc x).1 = C.next d} : Finset (Point P.count)) (fun x => x.2.1)
    ⟨p₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp₀, ha₀⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hmax
  obtain ⟨hp, ha⟩ := hp
  have hd₁ : dartDist d (C.next d) = 1 := dartDist_next hne
  have hself : C.SameRegion d d := Perm.SameCycle.refl _ _
  have hreg₀ : C.SameRegion d p.1 := hp.symm ▸ hself
  have hreg₁ : C.SameRegion d (P.arc p).1 := by
    rw [ha]
    exact Perm.sameCycle_apply_right.2 hself
  have hlow : rimPos d p < rimPos d (P.arc p) :=
    rimPos_lt_rimPos_of_dartDist_lt hreg₀ (by rw [hp, ha, hd₁, dartDist_self]; omega)
  -- a point between the ends has its other end between them
  have key : ∀ x : Point P.count, C.SameRegion d x.1 → rimPos d p < rimPos d x →
      rimPos d x < rimPos d (P.arc p) →
      ((P.arc x).1 = d ∨ (P.arc x).1 = C.next d) ∧
        ((P.arc x).1 = d → p.2.1 < (P.arc x).2.1) := fun x hx h₁ h₂ => by
    have hy : C.SameRegion d (P.arc x).1 := hx.trans (P.sameRegion_arc x)
    have hB := (between_place_iff hreg₀ hreg₁ hy).1
      (P.between_arc p x ((between_place_iff hreg₀ hreg₁ hx).2 (Or.inl ⟨h₁, h₂⟩)))
    have hle : dartDist d (P.arc x).1 ≤ 1 := by
      by_contra hgt
      have := rimPos_lt_rimPos_of_dartDist_lt (q := P.arc x) hreg₁ (by rw [ha, hd₁]; omega)
      omega
    refine ⟨?_, fun e => ?_⟩
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hle with h | h
      · exact Or.inl (by simpa [h] using (dartDist_spec hy).2.symm)
      · exact Or.inr (by simpa [h] using (dartDist_spec hy).2.symm)
    · simp only [rimPos, hp, e] at hB hlow ⊢
      omega
  refine ⟨p, P.arc p, hp, ?_, by rw [ha, hp], ?_, rfl⟩
  · by_contra hlast
    have hlt : p.2.1 + 1 < P.count d := by
      have := p.2.2.trans_eq (congrArg P.count hp)
      have := congrArg P.count hp
      omega
    let x : Point P.count := ⟨d, ⟨p.2.1 + 1, hlt⟩⟩
    obtain ⟨hy, -⟩ := key x hself (by simp only [rimPos, hp, x]; omega)
      (rimPos_lt_rimPos_of_dartDist_lt hself (by rw [ha, hd₁, dartDist_self]; omega))
    rcases hy with hy | hy
    · exact hno x (Or.inl rfl) hy
    · have : p.2.1 + 1 ≤ p.2.1 := hmax x ⟨rfl, hy⟩
      omega
  · by_contra hfirst
    have hlt : (P.arc p).2.1 - 1 < P.count (C.next d) :=
      lt_of_le_of_lt (Nat.sub_le _ _) ((P.arc p).2.2.trans_eq (congrArg P.count ha))
    let x : Point P.count := ⟨C.next d, ⟨(P.arc p).2.1 - 1, hlt⟩⟩
    obtain ⟨hy, hnum⟩ := key x (Perm.sameCycle_apply_right.2 hself)
      (rimPos_lt_rimPos_of_dartDist_lt hreg₀ (by rw [hp, hd₁, dartDist_self]; omega))
      (by simp only [rimPos, ha, x]; omega)
    rcases hy with hy | hy
    · have := hmax (P.arc x) ⟨hy, by rw [P.arc_arc]⟩
      have := hnum hy
      omega
    · exact hno x (Or.inr rfl) hy

/-- In a region with four edges arcs between opposite edges exclude arcs between the other two. -/
theorem count_eq_zero_of_opposite (P : C.Pattern) {d : Fin C.size}
    (hper : C.next (C.next d) ≠ d) (hne : C.next d ≠ d)
    (h4 : C.next (C.next (C.next (C.next d))) = d)
    (h₀ : ∀ x : Point P.count, x.1 = d → (P.arc x).1 = C.next (C.next d))
    (h₁ : ∀ x : Point P.count, x.1 = C.next d → (P.arc x).1 = C.next (C.next (C.next d)))
    (hpos : 0 < P.count (C.next d)) : P.count d = 0 := by
  refine Nat.eq_zero_of_not_pos fun hd => ?_
  let p : Point P.count := ⟨d, ⟨0, hd⟩⟩
  let x : Point P.count := ⟨C.next d, ⟨0, hpos⟩⟩
  have hn : ∀ k, C.SameRegion d (C.next^[k] d) := fun k =>
    ⟨k, by rw [zpow_natCast, Perm.coe_pow]⟩
  have h3 : C.next (C.next (C.next d)) ≠ d := fun e => hne (by rwa [e] at h4)
  have hper4 : 3 < minimalPeriod C.next d := by
    have hp := minimalPeriod_next_pos d
    have he := iterate_minimalPeriod (f := C.next) (x := d)
    by_contra hle
    obtain h | h | h : minimalPeriod C.next d = 1 ∨ minimalPeriod C.next d = 2 ∨
        minimalPeriod C.next d = 3 := by omega
    all_goals rw [h] at he
    exacts [hne he, hper he, h3 he]
  have hdist : ∀ k < 4, dartDist d (C.next^[k] d) = k := fun k hk =>
    iterate_injOn_Iio_minimalPeriod (dartDist_spec (hn k)).1 (show k < _ by omega)
      (dartDist_spec (hn k)).2
  have hp0 : dartDist d p.1 = 0 := dartDist_self d
  have hp2 : dartDist d (P.arc p).1 = 2 := by rw [h₀ p rfl]; exact hdist 2 (by omega)
  have hx1 : dartDist d x.1 = 1 := hdist 1 (by omega)
  have hx3 : dartDist d (P.arc x).1 = 3 := by rw [h₁ x rfl]; exact hdist 3 (by omega)
  have hr0 : C.SameRegion d p.1 := Perm.SameCycle.refl _ _
  have hr2 : C.SameRegion d (P.arc p).1 := P.sameRegion_arc p
  have hr1 : C.SameRegion d x.1 := hn 1
  have hr3 : C.SameRegion d (P.arc x).1 := hr1.trans (P.sameRegion_arc x)
  have a := rimPos_lt_rimPos_of_dartDist_lt (q := x) hr0 (by omega)
  have b := rimPos_lt_rimPos_of_dartDist_lt (q := P.arc p) hr1 (by omega)
  have c := rimPos_lt_rimPos_of_dartDist_lt (q := P.arc x) hr2 (by omega)
  have hB := (between_place_iff hr0 hr2 hr3).1
    (P.between_arc p x ((between_place_iff hr0 hr2 hr1).2 (Or.inl ⟨a, b⟩)))
  omega

variable {E : Fin C.size → Bool} {hE : C.IsTruncatable E}

/-- The new darts of one lake. -/
theorem eq_of_sameRegion_side (hE : C.IsTruncatable E) (e : {d // E d = true})
    {u : Fin (C.truncateSeamed hE).size}
    (h : (C.truncateSeamed hE).SameRegion (truncEquiv E (.side e)) u) :
    u = truncEquiv E (.side e) ∨ u = truncEquiv E (.across e) ∨
      u = truncEquiv E (.side ⟨C.flip e.1, (hE.flip e.1).trans e.2⟩) ∨
      u = truncEquiv E (.across ⟨C.flip e.1, (hE.flip e.1).trans e.2⟩) := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [pow_succ']
    have h₁ := hE.next_side e
    have h₂ := hE.next_across e
    have h₃ := hE.next_side ⟨C.flip e.1, (hE.flip e.1).trans e.2⟩
    have h₄ := hE.next_across ⟨C.flip e.1, (hE.flip e.1).trans e.2⟩
    simp only [C.flip_flip] at h₄
    rcases ih with ih | ih | ih | ih
    exacts [Or.inr (Or.inl ((congrArg _ ih).trans h₁)),
      Or.inr (Or.inr (Or.inl ((congrArg _ ih).trans h₂))),
      Or.inr (Or.inr (Or.inr ((congrArg _ ih).trans h₃))), Or.inl ((congrArg _ ih).trans h₄)]

/-- With arcs to opposite edges only, a short edge is crossed at most as often as its opposite. -/
private theorem count_across_le_of_opposite (P : (C.truncateSeamed hE).Pattern)
    (hopp : ∀ (e : {d // E d = true}) (p : Point P.count),
        (p.1 = truncEquiv E (.side e) →
          (P.arc p).1 = truncEquiv E (.side ⟨C.flip e.1, (hE.flip e.1).trans e.2⟩)) ∧
        (p.1 = truncEquiv E (.across e) →
          (P.arc p).1 = truncEquiv E (.across ⟨C.flip e.1, (hE.flip e.1).trans e.2⟩)))
    (g : {d // E d = true}) : P.count (truncEquiv E (.across g)) ≤
      P.count (truncEquiv E (.across ⟨C.flip g.1, (hE.flip g.1).trans g.2⟩)) := by
  have hg : ∀ i, (P.arc ⟨truncEquiv E (.across g), i⟩).1 =
      truncEquiv E (.across ⟨C.flip g.1, (hE.flip g.1).trans g.2⟩) := fun i =>
    (hopp g ⟨_, i⟩).2 rfl
  have := Fintype.card_le_of_injective (fun i : Fin (P.count (truncEquiv E (.across g))) =>
    (⟨(P.arc ⟨_, i⟩).2.1, (P.arc ⟨_, i⟩).2.2.trans_eq (congrArg P.count (hg i))⟩ :
      Fin (P.count (truncEquiv E (.across ⟨C.flip g.1, (hE.flip g.1).trans g.2⟩)))))
    fun i j hij => eq_of_heq (Sigma.mk.inj (P.arc.injective
      (Point.ext_val ((hg i).trans (hg j).symm) (congrArg Fin.val hij)))).2
  simpa using this

/-- With arcs to opposite edges only, a crossed short edge leaves its long side free. -/
private theorem count_side_eq_zero_of_opposite (P : (C.truncateSeamed hE).Pattern)
    (hopp : ∀ (e : {d // E d = true}) (p : Point P.count),
        (p.1 = truncEquiv E (.side e) →
          (P.arc p).1 = truncEquiv E (.side ⟨C.flip e.1, (hE.flip e.1).trans e.2⟩)) ∧
        (p.1 = truncEquiv E (.across e) →
          (P.arc p).1 = truncEquiv E (.across ⟨C.flip e.1, (hE.flip e.1).trans e.2⟩)))
    (g : {d // E d = true}) (hg : 0 < P.count (truncEquiv E (.across g))) :
    P.count (truncEquiv E (.side g)) = 0 := by
  have h₁ := hE.next_side g
  have h₂ := hE.next_across g
  have h₃ := hE.next_side ⟨C.flip g.1, (hE.flip g.1).trans g.2⟩
  have h₄ := hE.next_across ⟨C.flip g.1, (hE.flip g.1).trans g.2⟩
  simp only [C.flip_flip] at h₄
  refine P.count_eq_zero_of_opposite ?_ ?_ (by rw [h₁, h₂, h₃, h₄]) (fun x hx => ?_)
    (fun x hx => ?_) (by rwa [h₁])
  · rw [h₁, h₂]
    exact fun e' => C.flip_ne g.1
      (congrArg Subtype.val (TruncDart.side.inj ((truncEquiv E).injective e')))
  · rw [h₁]
    exact fun e' => by simpa using (truncEquiv E).injective e'
  · rw [h₁, h₂]
    exact (hopp g x).1 hx
  · rw [h₁, h₂, h₃]
    exact (hopp g x).2 (hx.trans h₁)

/-- **Neighbours in a new lake, arcs between short edges only, or straight.** -/
theorem return_or_corner_or_across_or_isStraight (P : (C.truncateSeamed hE).Pattern) :
    (∃ p q : Point P.count,
      (∃ e, p.1 = truncEquiv E (.side e) ∨ p.1 = truncEquiv E (.across e)) ∧
        p.1 = q.1 ∧ q.2.1 = p.2.1 + 1 ∧ P.arc p = q) ∨
    (∃ p q : Point P.count,
      (∃ e, p.1 = truncEquiv E (.side e) ∨ p.1 = truncEquiv E (.across e)) ∧
        p.2.1 + 1 = P.count p.1 ∧ q.1 = (C.truncateSeamed hE).next p.1 ∧ q.2.1 = 0 ∧
          P.arc p = q) ∨
    (∃ e : {d // E d = true}, 0 < P.count (truncEquiv E (.across e)) ∧
      P.count (truncEquiv E (.across ⟨C.flip e.1, (hE.flip e.1).trans e.2⟩)) =
        P.count (truncEquiv E (.across e)) ∧
      P.count (truncEquiv E (.side e)) = 0 ∧
      P.count (truncEquiv E (.side ⟨C.flip e.1, (hE.flip e.1).trans e.2⟩)) = 0 ∧
      ∀ p : Point P.count, p.1 = truncEquiv E (.across e) →
        (P.arc p).1 = truncEquiv E (.across ⟨C.flip e.1, (hE.flip e.1).trans e.2⟩)) ∨
    P.IsStraight hE := by
  let D : Fin (C.truncateSeamed hE).size → Prop := fun d =>
    ∃ e, d = truncEquiv E (.side e) ∨ d = truncEquiv E (.across e)
  by_cases hret : ∃ p : Point P.count, D p.1 ∧ (P.arc p).1 = p.1
  · obtain ⟨p, hp, ha⟩ := hret
    obtain ⟨a, b, hap, hab, hn, he⟩ := P.exists_return_neighbours ha
    exact Or.inl ⟨a, b, by rw [hap]; exact hp, hab, hn, he⟩
  have hno : ∀ d, D d → D ((C.truncateSeamed hE).next d) := by
    rintro d ⟨e, rfl | rfl⟩
    exacts [⟨e, Or.inr (hE.next_side e)⟩,
      ⟨⟨C.flip e.1, (hE.flip e.1).trans e.2⟩, Or.inl (hE.next_across e)⟩]
  by_cases hcor : ∃ p : Point P.count, D p.1 ∧ (P.arc p).1 = (C.truncateSeamed hE).next p.1
  · obtain ⟨p, hp, ha⟩ := hcor
    obtain ⟨a, b, had, hlast, hb, hb0, he⟩ := P.exists_corner_neighbours
      (fun e => hret ⟨p, hp, ha.trans e⟩)
      (fun x hx e => hret ⟨x, by rcases hx with hx | hx <;> rw [hx] <;>
        first | exact hp | exact hno _ hp, e⟩) rfl ha
    exact Or.inr (Or.inl ⟨a, b, by rw [had]; exact hp, hlast, hb, hb0, he⟩)
  have hDp : ∀ p : Point P.count, D p.1 → D (P.arc p).1 := by
    intro p hp
    have hreg := P.sameRegion_arc p
    suffices ∀ n, D (((C.truncateSeamed hE).next ^ n) p.1) by
      obtain ⟨n, hn⟩ := hreg.exists_nat_pow_eq
      exact hn ▸ this n
    intro n
    induction n with
    | zero => exact hp
    | succ n ih => rw [pow_succ', Perm.mul_apply]; exact hno _ ih
  -- without neighbours every arc goes to the opposite edge
  have hprev : ∀ p : Point P.count, D p.1 →
      (C.truncateSeamed hE).next (P.arc p).1 ≠ p.1 := fun p hp e =>
    hcor ⟨P.arc p, hDp p hp, by rw [P.arc_arc, e]⟩
  have hopp : ∀ (e : {d // E d = true}) (p : Point P.count),
      (p.1 = truncEquiv E (.side e) →
        (P.arc p).1 = truncEquiv E (.side ⟨C.flip e.1, (hE.flip e.1).trans e.2⟩)) ∧
      (p.1 = truncEquiv E (.across e) →
        (P.arc p).1 = truncEquiv E (.across ⟨C.flip e.1, (hE.flip e.1).trans e.2⟩)) := by
    intro e p
    have h₁ := hE.next_side e
    have h₂ := hE.next_across e
    have h₃ := hE.next_side ⟨C.flip e.1, (hE.flip e.1).trans e.2⟩
    have h₄ := hE.next_across ⟨C.flip e.1, (hE.flip e.1).trans e.2⟩
    simp only [C.flip_flip] at h₄
    have hD : D (truncEquiv E (.side e)) := ⟨e, Or.inl rfl⟩
    have hD' : D (truncEquiv E (.across e)) := ⟨e, Or.inr rfl⟩
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · rcases eq_of_sameRegion_side hE e (hp ▸ P.sameRegion_arc p) with h | h | h | h
      · exact absurd ⟨p, hp ▸ hD, h.trans hp.symm⟩ hret
      · exact absurd ⟨p, hp ▸ hD, by rw [h, hp, h₁]⟩ hcor
      · exact h
      · exact absurd (by rw [h, h₄, hp]) (hprev p (hp ▸ hD))
    · have hreg : (C.truncateSeamed hE).SameRegion (truncEquiv E (.side e)) p.1 := by
        rw [hp, ← h₁]
        exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
      rcases eq_of_sameRegion_side hE e (hreg.trans (P.sameRegion_arc p)) with h | h | h | h
      · exact absurd (by rw [h, h₁, hp]) (hprev p (hp ▸ hD'))
      · exact absurd ⟨p, hp ▸ hD', h.trans hp.symm⟩ hret
      · exact absurd ⟨p, hp ▸ hD', by rw [h, hp, h₂]⟩ hcor
      · exact h
  by_cases hpos : ∃ e, 0 < P.count (truncEquiv E (.across e))
  swap
  · refine Or.inr (Or.inr (Or.inr ⟨fun e => ?_, fun e p hp => (hopp e p).1 hp⟩))
    exact Nat.eq_zero_of_not_pos fun h => hpos ⟨e, h⟩
  obtain ⟨e, he⟩ := hpos
  let f : {d // E d = true} := ⟨C.flip e.1, (hE.flip e.1).trans e.2⟩
  have hff : (⟨C.flip f.1, (hE.flip f.1).trans f.2⟩ : {d // E d = true}) = e :=
    Subtype.ext (C.flip_flip _)
  have hle := P.count_across_le_of_opposite hopp
  have heq : P.count (truncEquiv E (.across f)) = P.count (truncEquiv E (.across e)) := by
    refine le_antisymm ?_ (hle e)
    have := hle f
    rwa [hff] at this
  have hside := P.count_side_eq_zero_of_opposite hopp
  exact Or.inr (Or.inr (Or.inl ⟨e, he, heq, hside e he, hside f (heq ▸ he),
    fun p hp => (hopp e p).2 hp⟩))

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
