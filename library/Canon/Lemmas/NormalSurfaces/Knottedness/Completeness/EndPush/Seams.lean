/-
The seams at the nearest points of lakes.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndPush.PartClasses
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Marks

/-!
# Seams at end lakes

A nearest point in a lake lies on an edge between two lakes of its corner. The third edge of the
corner that has lakes on both sides is its seam at the lake end. Along the arcs beside the end lakes
and round the steady bridges the marks of the seams agree, and the seams that are marked are just
where the new points of a split cross marks.

## Main definitions

* `PatternedComplex.Pattern.seam`: the seam at the lake end of a nearest point.

## Main results

* `IsEndLakes.mark_seam_arc`, `mark_seam_endPoint`, `mark_seam_of_glued`, `mark_seam_of_lake`.
* `IsEndSplit.sum_newCount`: the new points of a split on marks.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex}

/-- With closed marks the seams at the two corners beside a steady bridge are marked alike. -/
theorem HasSteadyBridges.mark_rot_next_glue (hS : C.HasSteadyBridges)
    (hm : ∀ d, C.mark d = true → C.kind d = .lake ∧ C.kind (C.flip d) = .lake)
    (hcap : C.HasSeparateCaps) (hclosed : C.HasClosedMarks) {x : Fin C.size}
    (hx : C.kind x = .glued) (h₁ : C.kind (C.flip x) = .lake)
    (h₂ : C.kind (C.rot (C.rot x)) = .lake) :
    C.mark (C.rot (C.next (C.glue x))) = C.mark (C.rot x) := by
  obtain ⟨-, htwo⟩ := (hS.hasClosedMarks_iff hm fun _ => hcap.kind_flip_ne_cap).1 hclosed
  obtain ⟨k₁, k₂⟩ := hS.kinds_next_glue hx h₁ h₂
  refine Bool.eq_iff_iff.2 ⟨fun h => ?_, htwo x hx h₁ h₂⟩
  have := htwo _ (kind_next_glue hx) k₁ k₂ h
  rwa [next_glue_next_glue hx] at this

/-- At a corner of three lakes with one edge unmarked the other two are marked alike. -/
theorem HasSteadyBridges.mark_rot_rot_eq (hS : C.HasSteadyBridges)
    (hm : ∀ d, C.mark d = true → C.kind d = .lake ∧ C.kind (C.flip d) = .lake)
    (hcap : C.HasSeparateCaps) (hclosed : C.HasClosedMarks) {v : Fin C.size}
    (h₀ : C.kind v = .lake) (h₁ : C.kind (C.rot v) = .lake) (hv : C.mark v = false) :
    C.mark (C.rot (C.rot v)) = C.mark (C.rot v) := by
  obtain ⟨hthree, -⟩ := (hS.hasClosedMarks_iff hm fun _ => hcap.kind_flip_ne_cap).1 hclosed
  refine Bool.eq_iff_iff.2 ⟨fun h => ?_, fun h => ?_⟩
  · have := hthree _ h (by rw [C.rot_rot_rot]; exact h₁)
    rw [C.rot_rot_rot] at this
    exact this.resolve_left (by simp [hv])
  · have := hthree _ h (by rw [C.rot_rot_rot]; exact h₀)
    rw [C.rot_rot_rot] at this
    exact this.resolve_right (by simp [hv])

namespace Pattern

variable (P : C.Pattern) (K : Finset (Fin C.size))

open Classical in
/-- The seam at the lake end of a nearest point. -/
noncomputable def seam (p : Point P.count) : Fin C.size :=
  if p.2.1 = 0 ∧ IsEndVertical K p.1 then C.rot (C.rot p.1) else C.rot (C.flip p.1)

variable {P K}

/-- The seam at a first point. -/
theorem seam_of_first {p : Point P.count} (h : p.2.1 = 0) (hv : IsEndVertical K p.1) :
    P.seam K p = C.rot (C.rot p.1) :=
  if_pos ⟨h, hv⟩

namespace IsEndLakes

variable {s : Point P.count → Bool} {b : Bool} (hK : P.IsEndLakes s b K)
  (hS : C.HasSteadyBridges) (hcap : C.HasSeparateCaps) (hs : P.IsCoorientation s)
include hK hS hcap hs

/-- The seam at a last point. -/
theorem seam_of_last {p : Point P.count} (h : p.2.1 + 1 = P.count p.1)
    (hv : IsEndVertical K (C.flip p.1)) : P.seam K p = C.rot (C.flip p.1) :=
  if_neg fun ⟨h0, hv'⟩ => hK.sign_last hS hcap hs h hv (hK.sign_first hS hcap hs h0 hv')

/-- The seam seen from the other end of the edge is the third edge of the corner. -/
theorem seam_flipPoint {p : Point P.count} (h : p.2.1 = 0) (hv : IsEndVertical K p.1) :
    P.seam K (P.flipPoint p) = C.rot p.1 := by
  rw [hK.seam_of_last hS hcap hs (p := P.flipPoint p)
    (by have := p.2.2; rw [val_flipPoint, fst_flipPoint, P.count_flip, h]; omega)
    (by rwa [fst_flipPoint, C.flip_flip]), fst_flipPoint, C.flip_flip]

/-- **Along an arc beside the lakes the seams are marked alike**, and the point is a nearest
one. -/
theorem mark_seam_arc {p : Point P.count} (hp : P.IsEndPoint K p) :
    P.IsVerticalPoint K p ∧ C.mark (P.seam K (P.arc p)) = C.mark (P.seam K p) := by
  refine ⟨isVerticalPoint_of_isEndPoint hp, ?_⟩
  have main : ∀ e ∈ K, ∀ a : 0 < P.count (C.rot e),
      C.mark (P.seam K (P.arc ⟨C.rot e, ⟨0, a⟩⟩)) = C.mark (P.seam K ⟨C.rot e, ⟨0, a⟩⟩) := by
    intro e he a
    have a' := hK.count_rot_pos (hK.next_mem e he)
    rw [(hK.isEndLake e he).arc_eq e (Perm.SameCycle.refl _ _) a a',
      hK.seam_flipPoint hS hcap hs rfl ⟨_, hK.next_mem e he, Setoid.refl' _ _⟩,
      seam_of_first rfl ⟨e, he, Setoid.refl' _ _⟩]
    show C.mark (C.rot (C.rot (C.next e))) = C.mark (C.rot (C.rot (C.rot e)))
    rw [C.rot_rot_rot, next_apply, C.rot_rot_rot, C.mark_flip]
  obtain ⟨e, he, a, rfl | rfl⟩ := hp
  · exact main e he a
  · have he' := hK.flip_rot_rot_mem he
    have a₀ := hK.count_rot_pos he'
    have hn : C.next (C.flip (C.rot (C.rot e))) = e := next_flip_rot_rot e
    have h := (hK.isEndLake _ he').arc_eq _ (Perm.SameCycle.refl _ _) a₀ (hn.symm ▸ a)
    rw [show (⟨C.rot (C.next (C.flip (C.rot (C.rot e)))), ⟨0, hn.symm ▸ a⟩⟩ : Point P.count) =
      ⟨C.rot e, ⟨0, a⟩⟩ from Point.ext_val (congrArg C.rot hn) rfl] at h
    rw [← h, P.arc_arc]
    exact (main _ he' a₀).symm

omit hS hcap hs in
/-- A rim edge between lakes is the seam at the nearest point beside it. -/
theorem mark_seam_endPoint {e : Fin C.size} (he : e ∈ K) (hk : C.kind (C.flip e) = .lake) :
    ∃ a : 0 < P.count (C.rot e), C.kind (C.rot e) = .lake ∧
      P.IsEndPoint K ⟨C.rot e, ⟨0, a⟩⟩ ∧ C.mark (P.seam K ⟨C.rot e, ⟨0, a⟩⟩) = C.mark e := by
  refine ⟨hK.count_rot_pos he, (kind_rot e).trans hk, hK.isEndPoint he, ?_⟩
  rw [seam_of_first rfl ⟨e, he, Setoid.refl' _ _⟩]
  show C.mark (C.rot (C.rot (C.rot e))) = _
  rw [C.rot_rot_rot]

omit hs hS hcap in
/-- Round the class of a lake point one of the nearest points is beside the lakes. -/
private theorem isEndPoint_or {p z : Point P.count} (hv : P.IsVerticalPoint K p)
    (hz : ∀ q, circleSetoid P.flipPoint P.gluePoint p q →
      q = p ∨ q = P.flipPoint p ∨ q = P.flipPoint z ∨ q = z) :
    P.IsEndPoint K p ∨ P.IsEndPoint K z := by
  obtain ⟨q, hq, hA⟩ := hK.exists_isEndPoint hv
  rcases hz q hq with rfl | rfl | rfl | rfl
  · exact Or.inl hA
  · exact Or.inl (P.flipPoint_flipPoint p ▸ isEndPoint_flipPoint hA)
  · exact Or.inr (P.flipPoint_flipPoint z ▸ isEndPoint_flipPoint hA)
  · exact Or.inr hA

variable (hm : ∀ d, C.mark d = true → C.kind d = .lake ∧ C.kind (C.flip d) = .lake)
  (hclosed : C.HasClosedMarks)
include hm hclosed

/-- **A nearest point with a glued region beside it**: the lake point across it. -/
theorem mark_seam_of_glued {p : Point P.count} (hk : C.kind p.1 = .lake)
    (hv : P.IsVerticalPoint K p) (hg : C.kind (C.flip p.1) = .glued) :
    C.kind (P.flipPoint (P.gluePoint (P.flipPoint p))).1 = .lake ∧
      P.IsVerticalPoint K (P.flipPoint (P.gluePoint (P.flipPoint p))) ∧
      C.mark (P.seam K (P.flipPoint (P.gluePoint (P.flipPoint p)))) = C.mark (P.seam K p) ∧
      C.mark p.1 = false ∧
      (P.IsEndPoint K p ∨ P.IsEndPoint K (P.flipPoint (P.gluePoint (P.flipPoint p)))) := by
  set z := P.flipPoint (P.gluePoint (P.flipPoint p)) with hz
  have hkz : C.kind z.1 = .lake := by
    rw [hz, fst_flipPoint, fst_gluePoint, fst_flipPoint, hS _ hg, C.flip_flip, hk]
  refine ⟨hkz, by rwa [isVerticalPoint_flipPoint, isVerticalPoint_gluePoint,
    isVerticalPoint_flipPoint], ?_, Bool.eq_false_iff.2 (fun h => ?_),
    hK.isEndPoint_or hv fun q hq => ?_⟩
  rotate_left
  · rw [(hm _ h).2] at hg
    cases hg
  rotate_left
  · rcases hv with ⟨h0, hv⟩ | ⟨hl, hv⟩
    · have hx : C.kind (C.glue (C.flip p.1)) = .glued := (C.kind_glue _).trans hg
      have hvx : IsEndVertical K (C.glue (C.flip p.1)) := by
        rw [← isEndVertical_flip_glue hx, C.glue_glue, C.flip_flip]
        exact hv
      have e0 : (P.gluePoint (P.flipPoint p)).2.1 = 0 := by
        have := p.2.2
        simp only [P.val_gluePoint (show C.kind (P.flipPoint p).1 = .glued by rwa [fst_flipPoint]),
          val_flipPoint, fst_flipPoint, P.count_flip, h0]
        omega
      rw [hz, hK.seam_flipPoint hS hcap hs e0 (by rwa [fst_gluePoint, fst_flipPoint]),
        seam_of_first h0 hv, fst_gluePoint, fst_flipPoint]
      have h := hS.mark_rot_next_glue hm hcap hclosed hx
        (by rw [← fst_flipPoint, ← fst_gluePoint, ← fst_flipPoint, ← hz, hkz])
        (hK.of_isEndVertical hS hcap hs hvx).1.2.2
      rw [C.glue_glue] at h
      rw [← h, next_apply, C.flip_flip]
    · have hvz : IsEndVertical K z.1 := by
        rw [hz, fst_flipPoint, fst_gluePoint, fst_flipPoint]
        exact (isEndVertical_flip_glue hg).2 hv
      have e0 : z.2.1 = 0 := by
        have := p.2.2
        show (P.flipPoint (P.gluePoint (P.flipPoint p))).2.1 = 0
        simp only [val_flipPoint, fst_gluePoint, fst_flipPoint, P.count_glue, P.count_flip,
          P.val_gluePoint (show C.kind (P.flipPoint p).1 = .glued by rwa [fst_flipPoint])]
        omega
      rw [seam_of_first e0 hvz, hK.seam_of_last hS hcap hs hl hv, hz, fst_flipPoint,
        fst_gluePoint, fst_flipPoint]
      have h := hS.mark_rot_next_glue hm hcap hclosed hg (by rwa [C.flip_flip])
        (hK.of_isEndVertical hS hcap hs hv).1.2.2
      rwa [next_apply] at h
  · have hzk : C.kind z.1 ≠ .glued := by rw [hkz]; decide
    let T : Point P.count → Prop := fun q =>
      q = p ∨ q = P.flipPoint p ∨ q = P.flipPoint z ∨ q = z
    have hpk : C.kind p.1 ≠ .glued := by rw [hk]; decide
    have hfz : P.flipPoint z = P.gluePoint (P.flipPoint p) := by rw [hz, P.flipPoint_flipPoint]
    have step : ∀ x, T x → T (P.flipPoint x) ∧ T (P.gluePoint x) := by
      rintro x (rfl | rfl | rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), Or.inl (P.gluePoint_eq_self hpk)⟩
      · exact ⟨Or.inl (P.flipPoint_flipPoint _), Or.inr (Or.inr (Or.inl hfz.symm))⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (P.flipPoint_flipPoint _))),
          Or.inr (Or.inl (by rw [hfz, P.gluePoint_gluePoint]))⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)),
          Or.inr (Or.inr (Or.inr (P.gluePoint_eq_self hzk)))⟩
    exact of_circleSetoid_of_step step hq (Or.inl rfl)

/-- **A nearest point between two lakes.** -/
theorem mark_seam_of_lake {p : Point P.count} (hk : C.kind p.1 = .lake)
    (hv : P.IsVerticalPoint K p) (hg : C.kind (C.flip p.1) ≠ .glued) :
    P.IsEndPoint K p ∧
      (C.mark p.1 = false → C.mark (P.seam K (P.flipPoint p)) = C.mark (P.seam K p)) ∧
      (C.mark p.1 = true →
        C.mark (P.seam K p) = true ∨ C.mark (P.seam K (P.flipPoint p)) = true) := by
  have hfk : C.kind (C.flip p.1) = .lake := by
    cases h : C.kind (C.flip p.1) with
    | glued => exact absurd h hg
    | lake => rfl
    | cap => exact absurd h (hcap.kind_flip_ne_cap_of_lake hk)
  refine ⟨?_, ?_⟩
  · let T : Point P.count → Prop := fun q => q = p ∨ q = P.flipPoint p
    have step : ∀ x, T x → T (P.flipPoint x) ∧ T (P.gluePoint x) := by
      rintro x (rfl | rfl)
      · exact ⟨Or.inr rfl, Or.inl (P.gluePoint_eq_self (by rw [hk]; decide))⟩
      · exact ⟨Or.inl (P.flipPoint_flipPoint _),
          Or.inr (P.gluePoint_eq_self (by rw [fst_flipPoint, hfk]; decide))⟩
    refine (hK.isEndPoint_or hv (z := p) fun q hq => ?_).elim id id
    rcases of_circleSetoid_of_step step hq (Or.inl rfl : T p) with rfl | rfl
    exacts [Or.inl rfl, Or.inr (Or.inl rfl)]
  obtain ⟨hthree, -⟩ := (hS.hasClosedMarks_iff hm fun _ => hcap.kind_flip_ne_cap).1 hclosed
  rcases hv with ⟨h0, hv⟩ | ⟨hl, hv⟩
  · have h₁ : C.kind (C.rot p.1) = .lake := (kind_rot _).trans hfk
    rw [seam_of_first h0 hv, hK.seam_flipPoint hS hcap hs h0 hv]
    refine ⟨fun h => (hS.mark_rot_rot_eq hm hcap hclosed hk h₁ h).symm, fun h => ?_⟩
    exact (hthree _ h (hK.of_isEndVertical hS hcap hs hv).1.2.2).symm
  · have h₁ : C.kind (C.rot (C.flip p.1)) = .lake := by rw [kind_rot, C.flip_flip, hk]
    have e0 : (P.flipPoint p).2.1 = 0 := by rw [val_flipPoint]; omega
    have hv' : IsEndVertical K (P.flipPoint p).1 := by rwa [fst_flipPoint]
    rw [hK.seam_of_last hS hcap hs hl hv, seam_of_first e0 hv', fst_flipPoint]
    refine ⟨fun h => hS.mark_rot_rot_eq hm hcap hclosed hfk h₁ (by rwa [C.mark_flip]),
      fun h => ?_⟩
    exact hthree _ (by rwa [C.mark_flip]) (hK.of_isEndVertical hS hcap hs hv).1.2.2

end IsEndLakes

namespace IsEndSplit

variable {W : Point P.count → Prop} (hW : P.IsEndSplit K W)
  {s : Point P.count → Bool} {b : Bool} (hK : P.IsEndLakes s b K)
  (hS : C.HasSteadyBridges) (hcap : C.HasSeparateCaps) (hs : P.IsCoorientation s)
include hW hK hS hcap hs

/-- **The new point at a nearest point in a lake** is at its seam, which has a lake beside it. -/
theorem isNewIn_seam {p : Point P.count} (hWp : W p) (hk : C.kind p.1 = .lake)
    (hv : P.IsVerticalPoint K p) :
    P.IsNewIn K W (P.seam K p) ∧
      (C.kind (P.seam K p) = .lake ∨ C.kind (C.flip (P.seam K p)) = .lake) := by
  rcases hv with ⟨h0, hv⟩ | ⟨hl, hv⟩
  · have a : 0 < P.count p.1 := lt_of_le_of_lt (Nat.zero_le _) p.2.2
    have e : p = ⟨p.1, ⟨0, a⟩⟩ := Point.ext_val rfl h0
    rw [seam_of_first h0 hv]
    refine ⟨⟨⟨(isEndCorner_rot _).2 ((isEndCorner_rot _).2 (Or.inl hv)),
      hK.not_isEndVertical_rot_rot hS hcap hs hv, fun hr => ?_⟩, p, ?_, hWp⟩,
      Or.inr ((kind_flip_rot_rot _).trans hk)⟩
    · obtain ⟨-, hK' | ⟨hg, -⟩, -⟩ := hK.of_isEndRim_rot_rot hS hcap hs hv hr
      · refine hW.not_isEndPoint p ⟨_, hK', by rw [C.rot_rot_rot]; exact a, Or.inl ?_⟩ hWp
        exact e.trans (Point.ext_val (C.rot_rot_rot _).symm rfl)
      · rw [hk] at hg
        cases hg
    · rw [hK.endOwner_eq hS hcap hs hv (.inr (.inr rfl)), firstCurve_of_pos a, ← e]
  · have a : 0 < P.count (C.flip p.1) := by have := p.2.2; rw [P.count_flip]; omega
    have e : P.flipPoint p = ⟨C.flip p.1, ⟨0, a⟩⟩ :=
      Point.ext_val (by simp) (by rw [val_flipPoint]; dsimp only; omega)
    set v := C.flip p.1 with hv'
    have hk₁ : C.kind (C.rot v) = .lake := by rw [kind_rot, hv', C.flip_flip, hk]
    have hk₂ : C.kind (C.flip (C.rot v)) = .lake := by
      rw [← kind_rot]
      exact (hK.of_isEndVertical hS hcap hs hv).1.2.2
    rw [hK.seam_of_last hS hcap hs hl hv]
    refine ⟨⟨⟨(isEndCorner_rot _).2 (Or.inl hv), hK.not_isEndVertical_rot hS hcap hs hv,
      fun hr => ?_⟩, P.flipPoint p, ?_, (hW.flip p).2 hWp⟩, Or.inl hk₁⟩
    · obtain ⟨c, hc, hx | hx | ⟨hg, hx⟩⟩ := hK.exists_of_isEndRim hS hr
      · refine hK.not_isEndVertical_rot_rot hS hcap hs hv ⟨c, hc, ?_⟩
        rw [← hx]
      · refine hW.not_isEndPoint (P.flipPoint p) ?_ ((hW.flip p).2 hWp)
        have hn : C.rot (C.next c) = v := by rw [next_apply, ← hx, C.rot_rot_rot]
        refine ⟨_, hK.next_mem c hc, by rw [hn]; exact a, Or.inl ?_⟩
        exact e.trans (Point.ext_val hn.symm rfl)
      · rcases hx with hx | hx
        · rw [hx, C.kind_glue, hg] at hk₁
          cases hk₁
        · rw [hx, C.flip_flip, C.kind_glue, hg] at hk₂
          cases hk₂
    · rw [hK.endOwner_eq hS hcap hs hv (.inr (.inl rfl)), firstCurve_of_pos a, ← e]

variable (hm : ∀ d, C.mark d = true → C.kind d = .lake ∧ C.kind (C.flip d) = .lake)
include hm

open Classical in
/-- **The new points of a split on marks** are at the marked seams of its nearest points in
lakes. -/
theorem sum_newCount :
    ∑ d with C.mark d = true ∧ C.kind d = .lake, P.newCount K W d =
      2 * Nat.card {p : Point P.count // W p ∧ C.kind p.1 = .lake ∧ P.IsVerticalPoint K p ∧
        C.mark (P.seam K p) = true} := by
  set M := Finset.univ.filter fun d : Fin C.size => C.mark d = true ∧ C.kind d = .lake
  have hflip : ∑ d ∈ M, (if P.IsNewIn K W (C.flip d) then 1 else 0) =
      ∑ d ∈ M, if P.IsNewIn K W d then 1 else 0 := by
    have hM : ∀ d ∈ M, C.flip d ∈ M := fun d hd => by
      obtain ⟨-, h, -⟩ := Finset.mem_filter.1 hd
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [C.mark_flip, h], (hm d h).2⟩
    refine Finset.sum_bij' (fun d _ => C.flip d) (fun d _ => C.flip d) hM hM
      (fun d _ => C.flip_flip d) (fun d _ => C.flip_flip d) fun d _ => rfl
  simp only [newCount, Finset.sum_add_distrib, hflip, ← two_mul, Finset.sum_boole, Nat.cast_id]
  refine congrArg (2 * ·) ?_
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine (Nat.card_eq_of_bijective (fun p => ⟨P.seam K p.1, ?_⟩) ⟨?_, ?_⟩).symm
  rotate_left 2
  · obtain ⟨p, hWp, hk, hv, hmk⟩ := p
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hmk, (hm _ hmk).1⟩, ?_⟩
    exact (hW.isNewIn_seam hK hS hcap hs hWp hk hv).1
  · rintro ⟨p, _, _, hp, _⟩ ⟨q, _, _, hq, _⟩ hpq
    have he : P.seam K p = P.seam K q := congrArg Subtype.val hpq
    refine Subtype.ext ?_
    clear hpq
    rcases hp with ⟨p0, pv⟩ | ⟨pl, pv⟩ <;> rcases hq with ⟨q0, qv⟩ | ⟨ql, qv⟩
    · rw [seam_of_first p0 pv, seam_of_first q0 qv] at he
      exact Point.ext_val (C.rot.injective (C.rot.injective he)) (p0.trans q0.symm)
    · rw [seam_of_first p0 pv, hK.seam_of_last hS hcap hs ql qv] at he
      have := C.rot.injective he
      exact absurd (this ▸ qv) (hK.not_isEndVertical_rot hS hcap hs pv)
    · rw [hK.seam_of_last hS hcap hs pl pv, seam_of_first q0 qv] at he
      have := C.rot.injective he
      exact absurd (this ▸ pv) (hK.not_isEndVertical_rot hS hcap hs qv)
    · rw [hK.seam_of_last hS hcap hs pl pv, hK.seam_of_last hS hcap hs ql qv] at he
      have hd : p.1 = q.1 := C.flip.injective (C.rot.injective he)
      refine Point.ext_val hd ?_
      have := congrArg P.count hd
      show p.2.1 = q.2.1
      omega
  · rintro ⟨d, hd⟩
    obtain ⟨hd, ⟨hnew, p, hp, hWp⟩⟩ := Finset.mem_filter.1 hd
    obtain ⟨-, hmk, -⟩ := Finset.mem_filter.1 hd
    obtain ⟨hkd, hkf⟩ := hm d hmk
    obtain ⟨v, hv, hcase⟩ := hK.exists_of_isNewEnd hS hcap hs hnew
    obtain ⟨-, -, a, -⟩ := hK.of_isEndVertical hS hcap hs hv
    have hWv : W ⟨v, ⟨0, a⟩⟩ := by
      rw [hK.endOwner_eq hS hcap hs hv (by tauto), firstCurve_of_pos a] at hp
      exact (hW.iff_of_curve (Option.some_injective _ hp)).2 hWp
    rcases hcase with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · have hs' : P.seam K (P.flipPoint ⟨v, ⟨0, a⟩⟩) = C.rot v :=
        hK.seam_flipPoint hS hcap hs rfl hv
      refine ⟨⟨P.flipPoint ⟨v, ⟨0, a⟩⟩, (hW.flip _).2 hWv, ?_,
        (IsEndLakes.isVerticalPoint_flipPoint _).2 (Or.inl ⟨rfl, hv⟩), hs'.symm ▸ hmk⟩,
        Subtype.ext hs'⟩
      rw [fst_flipPoint, ← kind_rot, hkd]
    · refine ⟨⟨⟨v, ⟨0, a⟩⟩, hWv, ?_, Or.inl ⟨rfl, hv⟩,
        (seam_of_first (p := ⟨v, ⟨0, a⟩⟩) rfl hv).symm ▸ hmk⟩,
        Subtype.ext (seam_of_first (p := ⟨v, ⟨0, a⟩⟩) rfl hv)⟩
      show C.kind v = .lake
      rw [← kind_flip_rot_rot, hkf]

end IsEndSplit

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
