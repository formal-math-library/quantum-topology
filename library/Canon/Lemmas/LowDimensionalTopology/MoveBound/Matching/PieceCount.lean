/-
Counting the flags, points and sides of the piece of a path.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.PiecePair
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Labels.CutSurface

/-!
# Counting in the piece of a path

The path has four flags at each of its chords, half of them in the piece.  So the piece cut out has
`2 * (m + 2)` flags in its boundary, its points are the points of the piece, and its Euler
characteristic follows from its numbers of flags and of polygons.

## Main results

* `LowDimensionalTopology.Matching.IsPiece.circle_cut`: a piece has one sector at each of its points.
* `LowDimensionalTopology.Matching.Sheet.Path.card_frontier`: the flags on the two sides of the path.
* `LowDimensionalTopology.Matching.Sheet.Path.card_piecePts`: inner points and points of the path.
* `LowDimensionalTopology.Matching.Sheet.Path.four_mul_eulerChar`: the Euler characteristic of the piece.
-/

namespace LowDimensionalTopology.Matching

open Equiv StateCircles FlagSurface NormalSurfaces.Knottedness NormalSurfaces.FlagMove

section

variable {Φ : Type*} {r₀ r₁ r₂ : Perm Φ} {h₂ : ∀ φ, r₂ (r₂ φ) = φ} {K : Set Φ}

/-- **A piece has one sector at each point**: flags of the piece at one point are at one point of
the piece cut out. -/
theorem IsPiece.circle_cut (h : IsPiece r₀ r₁ r₂ h₂ K) (hs : IsBorderedSurface r₀ r₁ r₂) {u v : Φ}
    (hu : u ∈ K) (hv : v ∈ K) (e : circleSetoid r₁ r₂ u v) :
    circleSetoid r₁ (cutPerm r₂ h₂ K) u v := by
  set c := circleSetoid r₁ (cutPerm r₂ h₂ K)
  have hle : c ≤ circleSetoid r₁ r₂ := by
    refine circleSetoid_le (circleSetoid_left r₁ r₂) fun w => ?_
    rw [cutPerm_apply]
    split
    · exact circleSetoid_right r₁ r₂ w
    · exact Setoid.refl' _ _
  have key : ∀ a ∈ K, (∃ f ∈ K, r₂ f ∉ K ∧ c a f) ∨
      ∀ w, circleSetoid r₁ r₂ a w → c a w := fun a ha => by
    refine or_iff_not_imp_left.2 fun hno => ?_
    push Not at hno
    have step₁ : ∀ w, w ∈ K ∧ c a w → r₁ w ∈ K ∧ c a (r₁ w) := fun w hw =>
      ⟨(h.mem₁ w).2 hw.1, Setoid.trans' _ hw.2 (circleSetoid_left r₁ _ w)⟩
    have step₂ : ∀ w, w ∈ K ∧ c a w → r₂ w ∈ K ∧ c a (r₂ w) := fun w hw => by
      have hin : r₂ w ∈ K := by_contra fun e => hno w hw.1 e hw.2
      refine ⟨hin, ?_⟩
      rw [← cutPerm_of_same h₂ (iff_of_true hw.1 hin)]
      exact Setoid.trans' _ hw.2 (circleSetoid_right r₁ _ w)
    have hle' : circleSetoid r₁ r₂ ≤ Setoid.ker fun w => w ∈ K ∧ c a w :=
      circleSetoid_le (fun w => propext ⟨step₁ w, fun hw => by
          simpa [hs.invol₁] using step₁ _ hw⟩)
        fun w => propext ⟨step₂ w, fun hw => by simpa [h₂] using step₂ _ hw⟩
    exact fun w hw => ((Iff.of_eq (hle' hw)).1 ⟨ha, Setoid.refl' _ a⟩).2
  rcases key u hu with ⟨f, hf, hf', huf⟩ | hall
  · rcases key v hv with ⟨g, hg, hg', hvg⟩ | hall
    · exact Setoid.trans' _ huf (Setoid.trans' _ (h.simple f hf hf' g hg hg'
        (Setoid.trans' _ (Setoid.symm' _ (hle huf)) (Setoid.trans' _ e (hle hvg))))
          (Setoid.symm' _ hvg))
    · exact Setoid.symm' _ (hall u (Setoid.symm' _ e))
  · exact hall v e

end

namespace Sheet

variable {n : ℕ} [NeZero n] {R : Rim n} {S : Sheet R}

/-- The points of the piece cut out. -/
theorem numCircles_piecePts {K : Set (R.Flag S.pts)}
    (hK' : IsPiece S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts)
      S.isBorderedSurface.invol₂ K) :
    numCircles ((R.changeSide S.pts).subtypePerm hK'.mem₁)
      ((cutPerm _ S.isBorderedSurface.invol₂ K).subtypePerm (cutPerm_mem_iff _)) =
      (S.piecePts K).card := by
  classical
  rw [numCircles, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  symm
  have hflag : ∀ x : S.piecePts K, ∃ u : K, u.1.1.2.1 = .inl x.1 := fun x => by
    obtain ⟨k, hk⟩ := mem_piecePts.1 x.2
    obtain ⟨hx, b, hb⟩ := mem_chordPts.1 hk
    exact ⟨⟨_, hb⟩, rfl⟩
  choose g hg using hflag
  have hle : circleSetoid (R.changeSide S.pts) (cutPerm _ S.isBorderedSurface.invol₂ K) ≤
      circleSetoid (R.changeSide S.pts) (R.changePolygon S.pts) := by
    refine circleSetoid_le (circleSetoid_left _ _) fun w => ?_
    rw [cutPerm_apply]
    split
    · exact circleSetoid_right _ (R.changePolygon S.pts) w
    · exact Setoid.refl' _ _
  refine Nat.card_eq_of_bijective (fun x => Quotient.mk _ (g x)) ⟨fun x y e => ?_, fun q => ?_⟩
  · have e' := Quotient.exact e
    rw [circleSetoid_subtypePerm] at e'
    exact Subtype.ext (Sum.inl_injective
      ((circle_point (hle e') (hg x)).symm.trans (hg y)))
  · induction q using Quotient.inductionOn with
    | _ u =>
      obtain ⟨p, hp⟩ := exists_inl_of_mem hK' u.2
      have hmem : p ∈ S.piecePts K := by
        obtain ⟨⟨⟨k, q, b⟩, hu⟩, huK⟩ := u
        dsimp only at hp
        subst hp
        exact mem_piecePts.2 ⟨k, mem_chordPts.2
          ⟨(R.inl_mem_levelPts S.pts k).1 hu.1, b, huK⟩⟩
      refine ⟨⟨p, hmem⟩, Quotient.sound ?_⟩
      rw [circleSetoid_subtypePerm]
      exact hK'.circle_cut S.isBorderedSurface (g _).2 u.2 (circle_of_point (hg _) hp)

namespace Path

variable {m : ℕ} (P : S.Path m) {K : Set (R.Flag S.pts)}

omit [NeZero n] in
/-- The path has four flags at each chord. -/
theorem card_flags : Nat.card P.flags = 4 * (m + 2) := by
  let f : Fin (m + 2) × Bool × Bool → R.Flag S.pts := fun x =>
    ⟨(P.level x.1, .inl (P.pt (if x.2.1 then x.1 + 1 else x.1)), x.2.2),
      (R.inl_mem_levelPts S.pts _).2 (P.pt_mem _), R.meets_inl _ _⟩
  have hf : Function.Injective f := by
    rintro ⟨i, a, b⟩ ⟨j, a', b'⟩ e
    have e' := congrArg Subtype.val e
    simp only [f, Prod.mk.injEq, Sum.inl.injEq] at e'
    obtain ⟨hk, hp, rfl⟩ := e'
    have hp := P.pt_injective hp
    cases a <;> cases a' <;> simp only [Bool.false_eq_true, if_false, if_true] at hp
    · rw [hp]
    · exact absurd (hp ▸ hk.symm) (P.level_ne j)
    · exact absurd (hp ▸ hk) (P.level_ne i)
    · rw [add_right_cancel hp]
  have hrange : Set.range f = P.flags := by
    ext ⟨⟨k, p, b⟩, hp⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨i, a, b'⟩, e⟩
      rw [← e]
      cases a
      · exact ⟨i, rfl, Or.inl rfl⟩
      · exact ⟨i, rfl, Or.inr rfl⟩
    · rintro ⟨i, hk, hp | hp⟩
      · exact ⟨(i, false, b), Subtype.ext (by dsimp only at hk hp; simp [f, hk, hp])⟩
      · exact ⟨(i, true, b), Subtype.ext (by dsimp only at hk hp; simp [f, hk, hp])⟩
  rw [← hrange, Nat.card_range_of_injective hf]
  simp [mul_comm]

/-- **Each side of the path has half of its flags.** -/
theorem card_frontier
    (hK : ∀ x, ¬ (x ∈ K ↔ R.changePolygon S.pts x ∈ K) ↔ x ∈ P.flags) :
    Nat.card {u : K // R.changePolygon S.pts u.1 ∉ K} = 2 * (m + 2) ∧
      Nat.card {u : (Kᶜ : Set (R.Flag S.pts)) // R.changePolygon S.pts u.1 ∈ K} = 2 * (m + 2) := by
  classical
  have h₂ := S.isBorderedSurface.invol₂
  let e : {u : K // R.changePolygon S.pts u.1 ∉ K} ≃
      {u : (Kᶜ : Set (R.Flag S.pts)) // R.changePolygon S.pts u.1 ∈ K} :=
    { toFun := fun u => ⟨⟨_, u.2⟩, by rw [h₂]; exact u.1.2⟩
      invFun := fun u => ⟨⟨_, u.2⟩, by rw [h₂]; exact u.1.2⟩
      left_inv := fun u => Subtype.ext (Subtype.ext (h₂ _))
      right_inv := fun u => Subtype.ext (Subtype.ext (h₂ _)) }
  have hsum : Nat.card {u : K // R.changePolygon S.pts u.1 ∉ K} +
      Nat.card {u : (Kᶜ : Set (R.Flag S.pts)) // R.changePolygon S.pts u.1 ∈ K} =
      4 * (m + 2) := by
    rw [← P.card_flags, ← Nat.card_sum]
    refine Nat.card_eq_of_bijective (Sum.elim
      (fun u => ⟨u.1.1, (hK u.1.1).1 fun e => u.2 (e.1 u.1.2)⟩)
      fun u => ⟨u.1.1, (hK u.1.1).1 fun e => u.1.2 (e.2 u.2)⟩) ⟨?_, fun x => ?_⟩
    · rintro (⟨⟨a, ha⟩, _⟩ | ⟨⟨a, ha⟩, _⟩) (⟨⟨b, hb⟩, _⟩ | ⟨⟨b, hb⟩, _⟩) e <;>
        obtain rfl : a = b := congrArg Subtype.val e
      · rfl
      · exact absurd ha hb
      · exact absurd hb ha
      · rfl
    · by_cases hx : x.1 ∈ K
      · exact ⟨.inl ⟨⟨_, hx⟩, fun e => (hK x.1).2 x.2 (iff_of_true hx e)⟩, rfl⟩
      · exact ⟨.inr ⟨⟨_, hx⟩, by_contra fun e => (hK x.1).2 x.2 (iff_of_false hx e)⟩, rfl⟩
  have := Nat.card_congr e
  omega

omit [NeZero n] in
/-- The points of a piece are its inner points and those of the path. -/
theorem card_piecePts
    (hK : ∀ x, ¬ (x ∈ K ↔ R.changePolygon S.pts x ∈ K) ↔ x ∈ P.flags) :
    (S.piecePts K).card = (S.innerPts P K).card + (m + 2) := by
  classical
  have hsub : Finset.univ.image P.pt ⊆ S.piecePts K := fun x hx => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    have h := (hK (S.flagAt _ (P.pt_mem i) (P.level i) true)).2 ⟨i, rfl, Or.inl rfl⟩
    refine mem_piecePts.2 ⟨P.level i, mem_chordPts.2 ⟨P.pt_mem i, ?_⟩⟩
    by_cases e : S.flagAt _ (P.pt_mem i) (P.level i) true ∈ K
    · exact ⟨_, e⟩
    · refine ⟨false, ?_⟩
      rw [show S.flagAt _ (P.pt_mem i) (P.level i) false =
          R.changePolygon S.pts (S.flagAt _ (P.pt_mem i) (P.level i) true) from
        Subtype.ext (by simp [flagAt, Rim.changePolygon_val, R.meets_inl])]
      exact by_contra fun e' => h (iff_of_false e e')
  rw [innerPts, ← Finset.card_sdiff_add_card_eq_card hsub,
    Finset.card_image_of_injective _ P.pt_injective, Finset.card_univ, Fintype.card_fin]

/-- **The Euler characteristic of the piece of a path.** -/
theorem four_mul_eulerChar (hK' : IsPiece S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts)
      S.isBorderedSurface.invol₂ K)
    (hK : ∀ x, ¬ (x ∈ K ↔ R.changePolygon S.pts x ∈ K) ↔ x ∈ P.flags) :
    4 * eulerChar (S.changeEnd.subtypePerm hK'.mem₀) ((R.changeSide S.pts).subtypePerm hK'.mem₁)
        ((cutPerm _ S.isBorderedSurface.invol₂ K).subtypePerm (cutPerm_mem_iff _)) +
        Nat.card K + 2 * (m + 2) =
      4 * (S.piecePts K).card + 4 * numCircles (S.changeEnd.subtypePerm hK'.mem₀)
        ((R.changeSide S.pts).subtypePerm hK'.mem₁) := by
  have hb := (hK'.isBorderedSurface_cut S.isBorderedSurface).subtypePerm hK'.mem₀ hK'.mem₁
    (cutPerm_mem_iff _)
  have he := hb.four_mul_numCircles_sides
  have hfix : Nat.card {x : K //
      (cutPerm _ S.isBorderedSurface.invol₂ K).subtypePerm (cutPerm_mem_iff _) x = x} =
      Nat.card {u : K // R.changePolygon S.pts u.1 ∉ K} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun u => ?_)
    rw [Subtype.ext_iff]
    show cutPerm _ _ K u.1 = u.1 ↔ _
    by_cases h : R.changePolygon S.pts u.1 ∈ K
    · rw [cutPerm_of_same _ (iff_of_true u.2 h)]
      exact iff_of_false (hK'.interior _ u.2) (not_not_intro h)
    · rw [cutPerm_of_not_same _ fun e => h (e.1 u.2)]
      exact iff_of_true rfl h
  rw [hfix, (P.card_frontier hK).1] at he
  rw [eulerChar, numCircles_piecePts hK', show Nat.card K = Nat.card {x // x ∈ K} from rfl]
  omega

end Path

end Sheet

end LowDimensionalTopology.Matching
