/-
The counts behind the Euler characteristic and the crossings of a pattern, in the numbers of its
points.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Cut
import Canon.Lemmas.NormalSurfaces.Knottedness.ChainEnd
import Canon.Lemmas.NormalSurfaces.Knottedness.Bordered

/-!
# Counting the points and sides of a pattern

The darts of one edge of the complex run alternately backwards and forwards, so a point of the
surface on that edge is the same as one number below the count of the edge.  An arc is one side,
seen twice when it lies in a glued region.  So the Euler characteristic of a pattern is linear in
its numbers of points and of closed curves, and so are its crossings.

## Main definitions

* `PatternedComplex.edgeReps`: one dart for each edge of the complex.

## Main results

* `PatternedComplex.Pattern.numCircles_flipPoint_gluePoint`: the points.
* `PatternedComplex.Pattern.bijective_mk_edgeReps`: one representative of each point.
* `PatternedComplex.Pattern.four_mul_numCircles_arc_gluePoint`: the sides.
* `PatternedComplex.Pattern.four_mul_eulerChar`: both in the Euler characteristic.
* `PatternedComplex.Pattern.two_mul_crossings`: the crossings.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles

/-- The members of a class of two involutions get alternate signs: the first, without fixed
point, changes the sign, and so does the second where it moves. -/
theorem exists_alternating {H : Type*} [Finite H] {a b : Perm H} (ha : ∀ x, a (a x) = x)
    (haf : ∀ x, a x ≠ x) (hb : ∀ x, b (b x) = x) :
    ∃ ε : H → Bool, (∀ x, ε (a x) = !ε x) ∧ ∀ x, b x ≠ x → ε (b x) = !ε x := by
  classical
  set a' : Perm (H × Bool) := doublePerm a with ha'
  set b' := doubleSwap b hb with hb'
  have ha2 : ∀ z, a' (a' z) = z := fun z => Prod.ext (ha z.1) rfl
  have haf' : ∀ z, a' z ≠ z := fun z e => haf z.1 (congrArg Prod.fst e)
  have hb2 : ∀ z, b' (b' z) = z := fun z => by
    by_cases h : b z.1 = z.1
    · simp [hb', doubleSwap_apply, h]
    · have h' : b (b z.1) ≠ b z.1 := fun e => h (b.injective e)
      simp [hb', doubleSwap_apply, h, hb, Ne.symm h]
  have hbf' : ∀ z, b' z ≠ z := fun z => by
    by_cases h : b z.1 = z.1
    · rw [hb', doubleSwap_apply, if_pos h]
      intro e
      have := congrArg Prod.snd e
      simp at this
    · rw [hb', doubleSwap_apply, if_neg h]
      exact fun e => h (congrArg Prod.fst e)
  let r : H × Bool → H × Bool := fun z => (Quotient.mk (circleSetoid a' b') z).out
  let ε' : H × Bool → Bool := fun z => decide ((b' * a').SameCycle (r z) z)
  have hflip : ∀ z, ε' (a' z) = !ε' z := by
    intro z
    have hr : r (a' z) = r z :=
      congrArg Quotient.out (Quotient.sound (Setoid.symm' _ (circleSetoid_left a' b' z)))
    have hcls : circleSetoid a' b' (r z) z := Quotient.exact (Quotient.out_eq _)
    have hiff := sameCycle_alpha_iff ha2 hb2 (a' (r z)) z
    rw [ha2] at hiff
    have hnot := not_sameCycle_alpha ha2 haf' hb2 hbf' (r z)
    simp only [ε', hr]
    rcases (circleSetoid_iff_sameCycle ha2 hb2 _ _).1 hcls with h | h
    · have : ¬ (b' * a').SameCycle (r z) (a' z) := fun h' => hnot (h.trans (hiff.1 h').symm)
      simp [h, this]
    · have h1 : (b' * a').SameCycle (r z) (a' z) := hiff.2 h
      have : ¬ (b' * a').SameCycle (r z) z := fun h' => hnot (h'.trans h.symm)
      simp [h1, this]
  have hstep : ∀ z, ε' (b' z) = !ε' z := by
    intro z
    have hz : (b' * a').SameCycle (a' z) (b' z) := ⟨1, by simp [ha2]⟩
    have hr : r (b' z) = r (a' z) :=
      congrArg Quotient.out (Quotient.sound (Setoid.trans' _
        (Setoid.symm' _ (circleSetoid_right a' b' z)) (circleSetoid_left a' b' z)))
    rw [← hflip]
    simp only [ε', hr]
    exact decide_eq_decide.2 ⟨fun h => h.trans hz.symm, fun h => h.trans hz⟩
  refine ⟨fun x => ε' (x, false), fun x => ?_, fun x hx => ?_⟩
  · exact hflip (x, false)
  · have := hstep (x, false)
    rwa [hb', doubleSwap_apply, if_neg hx] at this

namespace PatternedComplex

variable (C : PatternedComplex)

open Classical in
/-- One dart for each edge of the complex. -/
noncomputable def edgeReps : Finset (Fin C.size) :=
  Finset.univ.image fun d => (Quotient.mk (circleSetoid C.flip C.glue) d).out

namespace Pattern

variable {C} (P : C.Pattern)

/-- The darts of one edge carry one number of points. -/
theorem count_eq_of_edge {d e : Fin C.size} (h : circleSetoid C.flip C.glue d e) :
    P.count d = P.count e :=
  circleSetoid_le (r := Setoid.ker P.count) (fun x => (P.count_flip x).symm)
    (fun x => (P.count_glue x).symm) h

/-- The two sides of a point are different. -/
theorem flipPoint_ne (p : Point P.count) : P.flipPoint p ≠ p := fun e =>
  C.flip_ne p.1 (by rw [← fst_flipPoint, e])

/-- A dart of the same edge carries the same point of the surface. -/
theorem exists_point_of_edge {d e : Fin C.size} (h : circleSetoid C.flip C.glue d e) :
    ∀ p : Point P.count, p.1 = d →
      ∃ q, q.1 = e ∧ circleSetoid P.flipPoint P.gluePoint p q := by
  suffices h' : (∀ p : Point P.count, p.1 = d →
      ∃ q, q.1 = e ∧ circleSetoid P.flipPoint P.gluePoint p q) ∧
      ∀ p : Point P.count, p.1 = e →
        ∃ q, q.1 = d ∧ circleSetoid P.flipPoint P.gluePoint p q from h'.1
  induction h with
  | rel x y hxy =>
    rcases hxy with rfl | rfl
    · exact ⟨fun p hp => ⟨P.flipPoint p, by simp [hp], circleSetoid_left _ _ p⟩,
        fun p hp => ⟨P.flipPoint p, by simp [hp, C.flip_flip], circleSetoid_left _ _ p⟩⟩
    · exact ⟨fun p hp => ⟨P.gluePoint p, by simp [hp], circleSetoid_right _ _ p⟩,
        fun p hp => ⟨P.gluePoint p, by simp [hp, C.glue_glue], circleSetoid_right _ _ p⟩⟩
  | refl x => exact ⟨fun p hp => ⟨p, hp, Setoid.refl' _ p⟩, fun p hp => ⟨p, hp, Setoid.refl' _ p⟩⟩
  | symm x y _ ih => exact ⟨ih.2, ih.1⟩
  | trans x y z _ _ ih ih' =>
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · obtain ⟨q, hq, hpq⟩ := ih.1 p hp
      obtain ⟨r, hr, hqr⟩ := ih'.1 q hq
      exact ⟨r, hr, Setoid.trans' _ hpq hqr⟩
    · obtain ⟨q, hq, hpq⟩ := ih'.2 p hp
      obtain ⟨r, hr, hqr⟩ := ih.2 q hq
      exact ⟨r, hr, Setoid.trans' _ hpq hqr⟩

/-- **The points** of the surface are as many as the edges carry. -/
theorem numCircles_flipPoint_gluePoint :
    numCircles P.flipPoint P.gluePoint = ∑ d ∈ C.edgeReps, P.count d := by
  classical
  obtain ⟨ε, hεf, hεg⟩ := exists_alternating C.flip_flip C.flip_ne C.glue_glue
  let idx : Point P.count → ℕ := fun p =>
    if ε p.1 = true then p.2.1 else P.count p.1 - 1 - p.2.1
  have hidx_lt : ∀ p, idx p < P.count p.1 := fun p => by
    have := p.2.2
    simp only [idx]
    split <;> omega
  have hidx : ∀ p q, circleSetoid P.flipPoint P.gluePoint p q →
      idx p = idx q ∧ circleSetoid C.flip C.glue p.1 q.1 := by
    intro p q h
    let T : Setoid (Point P.count) := Setoid.comap Sigma.fst (circleSetoid C.flip C.glue) ⊓
      Setoid.ker idx
    have hle : circleSetoid P.flipPoint P.gluePoint ≤ T := by
      refine circleSetoid_le (fun x => ⟨?_, ?_⟩) fun x => ⟨?_, ?_⟩
      · show circleSetoid C.flip C.glue x.1 (P.flipPoint x).1
        rw [fst_flipPoint]
        exact circleSetoid_left _ _ _
      · show idx x = idx (P.flipPoint x)
        have := x.2.2
        simp only [idx, fst_flipPoint, val_flipPoint, hεf, P.count_flip]
        cases ε x.1 <;> simp
        all_goals omega
      · show circleSetoid C.flip C.glue x.1 (P.gluePoint x).1
        rw [fst_gluePoint]
        exact circleSetoid_right _ _ _
      · show idx x = idx (P.gluePoint x)
        by_cases hx : C.kind x.1 = .glued
        · have := x.2.2
          simp only [idx, fst_gluePoint, P.val_gluePoint hx,
            hεg _ ((C.glue_ne_iff _).2 hx), P.count_glue]
          cases ε x.1 <;> simp
          all_goals omega
        · rw [P.gluePoint_eq_self hx]
    exact ⟨(hle h).2, (hle h).1⟩
  let rep : Point P.count → {d // d ∈ C.edgeReps} := fun p =>
    ⟨_, Finset.mem_image.2 ⟨p.1, Finset.mem_univ _, rfl⟩⟩
  have hrep : ∀ p, circleSetoid C.flip C.glue (rep p).1 p.1 := fun p =>
    Quotient.exact (Quotient.out_eq (Quotient.mk (circleSetoid C.flip C.glue) p.1))
  let f : Quotient (circleSetoid P.flipPoint P.gluePoint) →
      Σ d : {d // d ∈ C.edgeReps}, Fin (P.count d.1) :=
    Quotient.lift (fun p => ⟨rep p, ⟨idx p, by rw [P.count_eq_of_edge (hrep p)]; exact hidx_lt p⟩⟩)
      (by
        intro p q h
        obtain ⟨h1, h2⟩ := hidx p q h
        have hr : rep p = rep q := Subtype.ext (congrArg Quotient.out (Quotient.sound h2))
        exact Sigma.ext hr ((Fin.heq_ext_iff (congrArg (fun x => P.count x.1) hr)).2 h1))
  have hf : Function.Bijective f := by
    constructor
    · intro u v
      induction u using Quotient.inductionOn with | _ p => ?_
      induction v using Quotient.inductionOn with | _ q => ?_
      intro e
      have h1 : (rep p).1 = (rep q).1 := congrArg (fun x => (Sigma.fst x).1) e
      have h2 : idx p = idx q := congrArg (fun x => (Sigma.snd x).1) e
      obtain ⟨q', hq', hpq'⟩ := P.exists_point_of_edge
        (Setoid.trans' _ (Setoid.symm' _ (hrep p)) (h1 ▸ hrep q)) p rfl
      have h3 : q' = q := by
        refine Point.ext_val hq' ?_
        have := (hidx _ _ hpq').1
        rw [h2] at this
        have := q.2.2
        have := q'.2.2
        have hc : P.count q'.1 = P.count q.1 := by rw [hq']
        simp only [idx, hq'] at *
        cases hε : ε q.1 <;> simp [hε] at * <;> omega
      exact Quotient.sound (h3 ▸ hpq')
    · rintro ⟨⟨d, hd⟩, i⟩
      have hi : i.1 < P.count d := i.2
      let p : Point P.count :=
        ⟨d, if ε d = true then i else ⟨P.count d - 1 - i.1, by omega⟩⟩
      refine ⟨Quotient.mk _ p, ?_⟩
      obtain ⟨e, -, he⟩ := Finset.mem_image.1 hd
      have hr : rep p = ⟨d, hd⟩ := Subtype.ext (by
        show (Quotient.mk _ d).out = d
        rw [← he, Quotient.out_eq])
      refine Sigma.ext hr ((Fin.heq_ext_iff (congrArg (fun x => P.count x.1) hr)).2 ?_)
      show idx p = i.1
      cases hε : ε d <;> simp [idx, p, hε]
      all_goals omega
  rw [numCircles, Nat.card_congr (Equiv.ofBijective f hf), Nat.card_sigma]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  exact Finset.sum_coe_sort _ _

/-- **Each point of the surface is found once** on the representatives of the edges. -/
theorem bijective_mk_edgeReps :
    Function.Bijective fun p : {p : Point P.count // p.1 ∈ C.edgeReps} =>
      Quotient.mk (circleSetoid P.flipPoint P.gluePoint) p.1 := by
  classical
  refine (Nat.bijective_iff_surjective_and_card _).2 ⟨fun q => ?_, ?_⟩
  · induction q using Quotient.inductionOn with
    | _ p =>
      obtain ⟨p', hp', hpp'⟩ := P.exists_point_of_edge
        (Setoid.symm' _ (Quotient.exact (Quotient.out_eq
          (Quotient.mk (circleSetoid C.flip C.glue) p.1)))) p rfl
      exact ⟨⟨p', hp'.symm ▸ Finset.mem_image.2 ⟨p.1, Finset.mem_univ _, rfl⟩⟩,
        Quotient.sound (Setoid.symm' _ hpp')⟩
  · have e := P.numCircles_flipPoint_gluePoint
    rw [numCircles] at e
    rw [e, Nat.card_congr (Equiv.subtypeSigmaEquiv (fun d => Fin (P.count d))
      fun d => d ∈ C.edgeReps), Nat.card_sigma]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    exact Finset.sum_coe_sort _ _

/-- A pattern is a surface with boundary on its flags. -/
theorem isBorderedSurface : IsBorderedSurface P.arc P.flipPoint P.gluePoint where
  invol₀ := P.arc_arc
  invol₁ := P.flipPoint_flipPoint
  invol₂ := P.gluePoint_gluePoint
  ne₀ := P.arc_ne
  ne₁ := P.flipPoint_ne
  comm := P.arc_gluePoint
  ne₀₂ p e := by
    by_cases hp : C.kind p.1 = .glued
    · refine C.glue_not_sameCycle p.1 hp ?_
      have := P.sameRegion_arc p
      rwa [e, fst_gluePoint] at this
    · rw [P.gluePoint_eq_self hp] at e
      exact P.arc_ne p e

/-- **The sides**: four times their number is that of all points and of those outside the glued
regions. -/
theorem four_mul_numCircles_arc_gluePoint :
    4 * numCircles P.arc P.gluePoint =
      ∑ d, P.count d + ∑ d with C.kind d ≠ .glued, P.count d := by
  classical
  have hb : IsBorderedSurface P.arc P.arc P.gluePoint :=
    { P.isBorderedSurface with invol₁ := P.arc_arc, ne₁ := P.arc_ne }
  have h1 := numCircles_double_add (a := P.arc) P.gluePoint_gluePoint P.arc_arc P.arc_ne
  have h2 := hb.isFlagSurface_double.card_eq_four_mul
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at h2
  have h3 : Nat.card (Point P.count) = ∑ d, P.count d := by simp [Point]
  have h4 : Nat.card {p // P.gluePoint p = p} = ∑ d with C.kind d ≠ .glued, P.count d := by
    have hiff : ∀ p : Point P.count, P.gluePoint p = p ↔ C.kind p.1 ≠ .glued := fun p =>
      ⟨fun hp hk => (C.glue_ne_iff p.1).2 hk (by rw [← fst_gluePoint, hp]),
        fun hk => P.gluePoint_eq_self hk⟩
    rw [Nat.card_congr ((Equiv.subtypeEquivRight hiff).trans
        (Equiv.subtypeSigmaEquiv (fun d => Fin (P.count d)) fun d => C.kind d ≠ .glued)),
      Nat.card_sigma,
      Finset.sum_subtype (F := inferInstance) (p := fun d => C.kind d ≠ .glued) _ (by simp)]
    simp
  omega

/-- **The Euler characteristic** from the numbers of points and of curves. -/
theorem four_mul_eulerChar :
    4 * P.eulerChar = 4 * ∑ d ∈ C.edgeReps, (P.count d : ℤ) -
      (∑ d, (P.count d : ℤ) + ∑ d with C.kind d ≠ .glued, (P.count d : ℤ)) +
        4 * numCircles P.arc P.flipPoint := by
  have h := congrArg (Nat.cast : ℕ → ℤ) P.four_mul_numCircles_arc_gluePoint
  have h' := congrArg (Nat.cast : ℕ → ℤ) P.numCircles_flipPoint_gluePoint
  push_cast at h h'
  rw [eulerChar, h']
  linarith

/-- **The crossings**, seen from both lakes at their edges. -/
theorem two_mul_crossings :
    2 * P.crossings = ∑ d with C.mark d ∧ C.kind d = .lake, P.count d := by
  classical
  unfold crossings
  refine Nat.two_mul_div_two_of_even (ZMod.natCast_eq_zero_iff_even.1 ?_)
  rw [Nat.cast_sum]
  let g := chainEnd C.flip C.glue C.flip_flip C.flip_ne C.glue_glue
  have key : ∀ d, C.mark d = true ∧ C.kind d = .lake →
      g d ≠ d ∧ C.mark (g d) = true ∧ C.kind (g d) = .lake ∧ P.count (g d) = P.count d := by
    intro d hd
    have hfix : C.glue d = d := C.glue_eq_self (by rw [hd.2]; decide)
    have hc := circleSetoid_chainEnd C.flip_flip C.flip_ne C.glue_glue hfix
    have hm : C.mark (g d) = true := (circleSetoid_le (r := Setoid.ker C.mark)
      (fun x => (C.mark_flip x).symm) (fun x => (C.mark_glue x).symm) hc).symm.trans hd.1
    refine ⟨chainEnd_ne C.flip_flip C.flip_ne C.glue_glue hfix, hm, ?_,
      (P.count_eq_of_edge hc).symm⟩
    have hg := apply_chainEnd C.flip_flip C.flip_ne C.glue_glue hfix
    cases hk : C.kind (g d) with
    | glued => exact absurd hg ((C.glue_ne_iff _).2 hk)
    | lake => rfl
    | cap => exact absurd hk (C.kind_ne_cap_of_mark _ hm)
  refine Finset.sum_involution (fun d _ => g d) ?_ ?_ ?_ ?_
  · intro d hd
    rw [(key d (by simpa using hd)).2.2.2]
    exact CharTwo.add_self_eq_zero _
  · exact fun d hd _ => (key d (by simpa using hd)).1
  · intro d hd
    obtain ⟨-, h1, h2, -⟩ := key d (by simpa using hd)
    simp [h1, h2]
  · exact fun d _ => chainEnd_chainEnd C.flip_flip C.flip_ne C.glue_glue d

/-- A connected pattern is a connected surface of flags. -/
theorem IsConnected.flags {P : C.Pattern} (h : P.IsConnected) :
    FlagSurface.IsConnected P.arc P.flipPoint P.gluePoint := fun p q => by
  induction h p q with
  | rel x y hxy =>
    rcases hxy with rfl | rfl | rfl
    exacts [FlagSurface.flagSetoid_apply₀ _ _ _ x, FlagSurface.flagSetoid_apply₁ _ _ _ x,
      FlagSurface.flagSetoid_apply₂ _ _ _ x]
  | refl => exact Setoid.refl' _ _
  | symm _ _ _ ih => exact Setoid.symm' _ ih
  | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'

end Pattern

end PatternedComplex

end NormalSurfaces.Knottedness
