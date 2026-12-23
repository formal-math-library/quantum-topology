/-
The count of a piece of a surface and of what is left.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndPush.Piece
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Opened
import Canon.Lemmas.NormalSurfaces.Knottedness.PushoffKey
import Canon.Lemmas.NormalSurfaces.Knottedness.SubPattern
import Canon.Lemmas.Perm.DeletePoint

/-!
# A surface split along whole curves

Let a surface be split into the whole curves in a set and those outside it. Every point of the
surface with sides of both is either in a lake, where steady bridges leave just two lake darts, or
has at least two frontier sides. So the Euler characteristic is at most the linear key of the inner
points of the set, with its curves, and the open Euler characteristic of the outside, less the
sides and lake ends at the rim.

## Main results

* `PatternedComplex.Pattern.sum_edgeReps_partCount`: the points with all their sides in a set.
* `PatternedComplex.Pattern.four_mul_eulerChar_le`: the count.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles Finset

variable {C : PatternedComplex} {P : C.Pattern}

open Classical in
/-- A set is a smaller one and the rest. -/
private theorem card_eq_add_card_filter {Q : Type*} [Fintype Q] {A B : Q → Prop}
    (h : ∀ q, B q → A q) :
    Nat.card {q // A q} = Nat.card {q // B q} + (univ.filter fun q => A q ∧ ¬ B q).card := by
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← card_filter_add_card_filter_not (s := univ.filter fun q => A q) B, filter_filter,
    filter_filter]
  congr 2
  exact filter_congr fun q _ => ⟨fun e => e.2, fun e => ⟨h q e, e⟩⟩

/-- The classes that meet an invariant set are the classes within it. -/
private theorem card_comap_quotient {T : Type*} (r : Setoid T) {keep : T → Prop}
    (hk : ∀ p q, r p q → (keep p ↔ keep q)) :
    Nat.card (Quotient (r.comap (Subtype.val : {p // keep p} → T))) =
      Nat.card {q : Quotient r // keep q.out} := by
  have hout : ∀ p, keep (Quotient.mk r p).out ↔ keep p := fun p =>
    hk _ _ (Quotient.exact (Quotient.out_eq _))
  refine Nat.card_eq_of_bijective
    (Quotient.lift (fun p => ⟨Quotient.mk r p.1, (hout _).2 p.2⟩)
      fun p q h => Subtype.ext (Quotient.sound h)) ⟨?_, fun q => ?_⟩
  · rintro ⟨p⟩ ⟨q⟩ e
    exact Quotient.sound
      (Quotient.exact (congrArg Subtype.val e) : r p.1 q.1)
  · exact ⟨Quotient.mk _ ⟨q.1.out, q.2⟩, Subtype.ext (Quotient.out_eq q.1)⟩

/-- **The points of an invariant set**, one for each number on each edge. -/
theorem sum_edgeReps_partCount {keep : Point P.count → Prop}
    (hk : ∀ p q, circleSetoid P.flipPoint P.gluePoint p q → (keep p ↔ keep q)) :
    ∑ d ∈ C.edgeReps, partCount keep d =
      Nat.card {q : Quotient (circleSetoid P.flipPoint P.gluePoint) // keep q.out} := by
  classical
  have hout : ∀ p, keep (Quotient.mk (circleSetoid P.flipPoint P.gluePoint) p).out ↔ keep p :=
    fun p => hk _ _ (Quotient.exact (Quotient.out_eq _))
  rw [← Nat.card_congr ((Equiv.ofBijective _ P.bijective_mk_edgeReps).subtypeEquiv
      (p := fun x => keep x.1) fun x => (hout x.1).symm),
    Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun p : Point P.count => p.1 ∈ C.edgeReps) keep), Nat.card_eq_fintype_card,
    Fintype.card_subtype, ← Finset.filter_filter, Finset.card_filter,
    Finset.sum_congr (s₂ := C.edgeReps.sigma fun _ => Finset.univ) (Finset.ext fun p => by simp)
      fun _ _ => rfl, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.card_filter]
  rfl

/-- The key of the numbers of the points of an invariant set. -/
private theorem linKey_partCount {keep : Point P.count → Prop}
    (hk : ∀ p q, circleSetoid P.flipPoint P.gluePoint p q → (keep p ↔ keep q)) :
    C.linKey (partCount keep) =
      4 * (Nat.card {q : Quotient (circleSetoid P.flipPoint P.gluePoint) // keep q.out} : ℤ) -
        (Nat.card {p // keep p} + Nat.card {p // keep p ∧ C.kind p.1 ≠ .glued} : ℕ) := by
  classical
  have h1 : ∑ d, partCount keep d = Nat.card {p // keep p} := by
    rw [← Nat.card_congr (partEquiv keep)]
    simp [Point]
  have h2 : ∑ d with C.kind d ≠ .glued, partCount keep d =
      Nat.card {p // keep p ∧ C.kind p.1 ≠ .glued} := by
    rw [← Nat.card_congr (((partEquiv keep).subtypeEquiv
      (p := fun q : Point (partCount keep) => C.kind q.1 ≠ .glued)
      (q := fun p => C.kind p.1.1 ≠ .glued) fun q => Iff.rfl).trans
        (Equiv.subtypeSubtypeEquivSubtypeInter keep fun p => C.kind p.1 ≠ .glued)),
      Nat.card_congr (Equiv.subtypeSigmaEquiv (fun d => Fin (partCount keep d))
        fun d => C.kind d ≠ .glued), Nat.card_sigma,
      Finset.sum_subtype (F := inferInstance) (p := fun d => C.kind d ≠ .glued) _ (by simp)]
    simp
  rw [linKey, ← h1, ← h2, ← sum_edgeReps_partCount hk]
  push_cast
  ring

/-- The lake darts at a point of the surface in a lake. -/
theorem class_of_lake (hS : C.HasSteadyBridges) {p : Point P.count}
    (hp : C.kind p.1 ≠ .glued) :
    ∃ z, z ≠ p ∧ C.kind z.1 ≠ .glued ∧ circleSetoid P.flipPoint P.gluePoint p z ∧
      (∀ q, circleSetoid P.flipPoint P.gluePoint p q →
        q = p ∨ q = P.flipPoint p ∨ q = P.gluePoint (P.flipPoint p) ∨ q = z) ∧
      (z = P.flipPoint p ∨
        (C.kind (C.flip p.1) = .glued ∧ z = P.flipPoint (P.gluePoint (P.flipPoint p)))) := by
  have key : ∀ T : Point P.count → Prop, T p →
      (∀ q, T q → T (P.flipPoint q) ∧ T (P.gluePoint q)) →
      ∀ q, circleSetoid P.flipPoint P.gluePoint p q → T q := fun T hT hclosed q hq =>
    of_circleSetoid_of_step hclosed hq hT
  by_cases hf : C.kind (C.flip p.1) = .glued
  · have hz : C.kind (P.flipPoint (P.gluePoint (P.flipPoint p))).1 ≠ .glued := by
      rw [fst_flipPoint, fst_gluePoint, fst_flipPoint, hS _ hf, C.flip_flip]
      exact hp
    refine ⟨_, fun e => ?_, hz, ?_, key _ (Or.inl rfl) ?_, Or.inr ⟨hf, rfl⟩⟩
    · refine (C.glue_ne_iff _).2 hf (C.flip.injective ?_)
      rw [C.flip_flip]
      have := congrArg Sigma.fst e
      simpa using this
    · exact Setoid.trans' _ (circleSetoid_left _ _ p)
        (Setoid.trans' _ (circleSetoid_right _ _ _) (circleSetoid_left _ _ _))
    · rintro q (rfl | rfl | rfl | rfl)
      · exact ⟨by simp, by simp [P.gluePoint_eq_self hp]⟩
      · exact ⟨by simp [P.flipPoint_flipPoint], by simp⟩
      · exact ⟨by simp, by simp [P.gluePoint_gluePoint]⟩
      · exact ⟨by simp [P.flipPoint_flipPoint], by simp [P.gluePoint_eq_self hz]⟩
  · have hf' : C.kind (P.flipPoint p).1 ≠ .glued := by rwa [fst_flipPoint]
    refine ⟨_, P.flipPoint_ne p, hf', circleSetoid_left _ _ p, key _ (Or.inl rfl) ?_, Or.inl rfl⟩
    rintro q (rfl | rfl | rfl | rfl) <;>
      simp [P.flipPoint_flipPoint, P.gluePoint_eq_self hp, P.gluePoint_eq_self hf']

variable {X : Point P.count → Prop}

open Classical in
/-- At a class that meets the lakes the ends in lakes are one at most, beside a frontier. -/
private theorem two_add_card_lakeEnds_le_of_lake (hS : C.HasSteadyBridges)
    (hflip : ∀ p, X (P.flipPoint p) ↔ X p) {p₀ : Point P.count}
    {s : Finset (Point P.count)}
    (hs : ∀ q, q ∈ s ↔ circleSetoid P.flipPoint P.gluePoint p₀ q)
    (hng : ∃ p ∈ s, C.kind p.1 ≠ .glued) :
    2 + (s.filter fun q => ¬ X q ∧ C.kind q.1 = .lake ∧ P.IsRim (fun p => ¬ X p) q).card ≤
      (s.filter fun q => C.kind q.1 ≠ .glued).card +
        (s.filter fun q => P.IsFrontier (fun p => ¬ X p) q).card := by
  have hN : 2 ≤ (s.filter fun q => C.kind q.1 ≠ .glued).card := by
    obtain ⟨p, hp, hk⟩ := hng
    obtain ⟨z, hzp, hzk, hpz, -⟩ := class_of_lake hS hk
    exact one_lt_card.2 ⟨z, mem_filter.2 ⟨(hs z).2 (Setoid.trans' _ ((hs p).1 hp) hpz), hzk⟩,
      p, mem_filter.2 ⟨hp, hk⟩, hzp⟩
  refine add_le_add hN ?_
  rcases (s.filter fun q => ¬ X q ∧ C.kind q.1 = .lake ∧
      P.IsRim (fun p => ¬ X p) q).eq_empty_or_nonempty with he | ⟨p, hp⟩
  · simp [he]
  obtain ⟨hps, hU, hk, hrim⟩ := mem_filter.1 hp
  obtain ⟨z, -, hzk, hpz, hall, hcases⟩ := class_of_lake hS (p := p) (by rw [hk]; decide)
  have hxz : X (P.gluePoint (P.flipPoint p)) ∧ X z := by
    obtain ⟨w, hw, hwX⟩ := hrim.2
    simp only [not_not] at hwX
    have hnf : ¬ X (P.flipPoint p) := fun h => hU ((hflip p).1 h)
    rcases hcases with rfl | ⟨-, rfl⟩
    · have hfix : P.gluePoint (P.flipPoint p) = P.flipPoint p :=
        P.gluePoint_eq_self (by assumption)
      rcases hall w hw with rfl | rfl | rfl | rfl
      exacts [absurd hwX hU, absurd hwX hnf, absurd (hfix ▸ hwX) hnf, absurd hwX hnf]
    · rcases hall w hw with rfl | rfl | rfl | rfl
      exacts [absurd hwX hU, absurd hwX hnf, ⟨hwX, (hflip _).2 hwX⟩,
        ⟨(hflip _).1 hwX, hwX⟩]
  have hsub : (s.filter fun q => ¬ X q ∧ C.kind q.1 = .lake ∧
      P.IsRim (fun p => ¬ X p) q) ⊆ {p} := fun q hq => by
    obtain ⟨hqs, hqU, hqk, -⟩ := mem_filter.1 hq
    rcases hall q (Setoid.trans' _ (Setoid.symm' _ ((hs p).1 hps)) ((hs q).1 hqs)) with
      rfl | rfl | rfl | rfl
    · exact mem_singleton_self _
    · have h := hxz.1
      rw [P.gluePoint_eq_self (by rw [hqk]; decide)] at h
      exact absurd h hqU
    · exact absurd hxz.1 hqU
    · exact absurd hxz.2 hqU
  refine (card_le_card hsub).trans ?_
  rw [card_singleton]
  exact card_pos.2 ⟨P.flipPoint p, mem_filter.2
    ⟨(hs _).2 (Setoid.trans' _ ((hs p).1 hps) (circleSetoid_left _ _ p)),
      fun h => hU ((hflip p).1 h), fun h => h hxz.1⟩⟩

open Classical in
/-- **A point on the rim has enough sides at the rim.** -/
private theorem two_add_card_lakeEnds_le (hS : C.HasSteadyBridges)
    (hflip : ∀ p, X (P.flipPoint p) ↔ X p) {p₀ : Point P.count} (hX : ¬ P.IsInner X p₀)
    (hG : ¬ (P.IsInner (fun p => ¬ X p) p₀ ∧
      ∀ q, circleSetoid P.flipPoint P.gluePoint p₀ q → C.kind q.1 = .glued))
    {s : Finset (Point P.count)}
    (hs : ∀ q, q ∈ s ↔ circleSetoid P.flipPoint P.gluePoint p₀ q) :
    2 + (s.filter fun q => ¬ X q ∧ C.kind q.1 = .lake ∧ P.IsRim (fun p => ¬ X p) q).card ≤
      (s.filter fun q => C.kind q.1 ≠ .glued).card +
        (s.filter fun q => P.IsFrontier (fun p => ¬ X p) q).card := by
  by_cases hng : ∃ p ∈ s, C.kind p.1 ≠ .glued
  · exact two_add_card_lakeEnds_le_of_lake hS hflip hs hng
  -- all sides glued
  push Not at hng
  have hN : (s.filter fun q => C.kind q.1 ≠ .glued) = ∅ :=
    filter_eq_empty_iff.2 fun q hq h => h (hng q hq)
  have hL : (s.filter fun q => ¬ X q ∧ C.kind q.1 = .lake ∧
      P.IsRim (fun p => ¬ X p) q) = ∅ :=
    filter_eq_empty_iff.2 fun q hq h => by
      have := hng q hq
      rw [h.2.1] at this
      cases this
  rw [hN, hL, card_empty, zero_add, add_zero]
  set F := s.filter fun q => P.IsFrontier (fun p => ¬ X p) q with hF
  have hne : F.Nonempty := by
    by_contra hn
    have key : ∀ u v, circleSetoid P.flipPoint P.gluePoint u v →
        (u ∈ s → (¬ X u ↔ ¬ X v)) ∧ (u ∈ s ↔ v ∈ s) := by
      intro u v h
      refine ⟨?_, by rw [hs, hs]; exact ⟨fun e => Setoid.trans' _ e h,
        fun e => Setoid.trans' _ e (Setoid.symm' _ h)⟩⟩
      induction h with
      | rel u v h =>
        rcases h with rfl | rfl
        · exact fun _ => not_congr (hflip u).symm
        · intro hu
          have hv : P.gluePoint u ∈ s :=
            (hs _).2 (Setoid.trans' _ ((hs u).1 hu) (circleSetoid_right _ _ u))
          refine ⟨fun h => by_contra fun h' => hn ⟨u, mem_filter.2 ⟨hu, h, h'⟩⟩, fun h => ?_⟩
          exact by_contra fun h' => hn ⟨_, mem_filter.2 ⟨hv, h, by rwa [P.gluePoint_gluePoint]⟩⟩
      | refl => exact fun _ => Iff.rfl
      | symm u v huv ih =>
        exact fun hv => (ih ((hs u).2 (Setoid.trans' _ ((hs v).1 hv) (Setoid.symm' _ huv)))).symm
      | trans u v w huv _ ih ih' =>
        exact fun hu => (ih hu).trans (ih' ((hs v).2 (Setoid.trans' _ ((hs u).1 hu) huv)))
    obtain ⟨a, ha, haX⟩ : ∃ a, circleSetoid P.flipPoint P.gluePoint p₀ a ∧ ¬ X a := by
      simpa [IsInner] using hX
    refine hG ⟨fun b hb => ?_, fun b hb => hng b ((hs b).2 hb)⟩
    exact ((key a b (Setoid.trans' _ (Setoid.symm' _ ha) hb)).1 ((hs a).2 ha)).1 haX
  have hU : 2 ∣ (s.filter fun q => ¬ X q).card :=
    (Equiv.Perm.even_card_of_involutive (fun q _ => P.flipPoint_flipPoint q)
      (fun q _ => P.flipPoint_ne q) fun q hq => by
      obtain ⟨hq, hX⟩ := mem_filter.1 hq
      exact mem_filter.2 ⟨(hs _).2 (Setoid.trans' _ ((hs q).1 hq) (circleSetoid_left _ _ q)),
        fun h => hX ((hflip q).1 h)⟩).two_dvd
  have hUU : 2 ∣ (s.filter fun q => ¬ X q ∧ ¬ X (P.gluePoint q)).card :=
    (Equiv.Perm.even_card_of_involutive (f := P.gluePoint) (fun q _ => P.gluePoint_gluePoint q)
      (fun q hq e =>
        (C.glue_ne_iff _).2 (hng q (mem_filter.1 hq).1) (by rw [← P.fst_gluePoint, e]))
      fun q hq => by
      obtain ⟨hq, h₁, h₂⟩ := mem_filter.1 hq
      exact mem_filter.2 ⟨(hs _).2 (Setoid.trans' _ ((hs q).1 hq) (circleSetoid_right _ _ q)),
        h₂, by rwa [P.gluePoint_gluePoint]⟩).two_dvd
  have hsplit := card_filter_add_card_filter_not (s := s.filter fun q => ¬ X q)
    fun q => ¬ X (P.gluePoint q)
  rw [filter_filter, filter_filter] at hsplit
  have : F.card = (s.filter fun q => ¬ X q ∧ ¬¬ X (P.gluePoint q)).card :=
    congrArg Finset.card (filter_congr fun q _ => Iff.rfl)
  have := card_pos.2 hne
  omega

open Classical in
/-- **The sides in glued regions at the points that are not inner**: both outside, both in, or one
in and one at the frontier. -/
private theorem card_glued_not_isInner :
    (univ.filter fun p => ¬ P.IsInner X p ∧ C.kind p.1 = .glued).card =
      (univ.filter fun p => ¬ X p ∧ C.kind p.1 = .glued ∧ ¬ X (P.gluePoint p)).card +
        (univ.filter fun p =>
          C.kind p.1 = .glued ∧ X p ∧ X (P.gluePoint p) ∧ ¬ P.IsInner X p).card +
        2 * (univ.filter fun p => P.IsFrontier (fun p => ¬ X p) p).card := by
  have hglue : (univ.filter fun p => P.IsFrontier (fun p => ¬ X p) p).card =
      (univ.filter fun p => P.IsFrontier (fun p => ¬ X p) (P.gluePoint p)).card := by
    refine card_bij' (fun p _ => P.gluePoint p) (fun p _ => P.gluePoint p) ?_ ?_
      (fun p _ => P.gluePoint_gluePoint p) fun p _ => P.gluePoint_gluePoint p
    · intro p hp
      simpa [P.gluePoint_gluePoint] using hp
    · intro p hp
      simpa using hp
  rw [two_mul]
  nth_rw 2 [hglue]
  simp only [card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  have hk : P.IsFrontier (fun p => ¬ X p) p → C.kind p.1 = .glued := fun h => h.kind_eq
  have hk' : P.IsFrontier (fun p => ¬ X p) (P.gluePoint p) → C.kind p.1 = .glued := fun h => by
    have := h.kind_eq
    rwa [fst_gluePoint, C.kind_glue] at this
  have hi : P.IsInner X p → X p ∧ X (P.gluePoint p) := fun h =>
    ⟨h p (Setoid.refl' _ p), h _ (circleSetoid_right _ _ p)⟩
  simp only [IsFrontier, P.gluePoint_gluePoint, not_not] at hk hk' ⊢
  by_cases h₃ : C.kind p.1 = .glued
  · by_cases h₁ : X p <;> by_cases h₂ : X (P.gluePoint p)
    · by_cases h₄ : P.IsInner X p
      · simp [h₁, h₂, h₃, h₄]
      · simp [h₁, h₂, h₃, h₄]
    all_goals
      have hw : ¬ P.IsInner X p := fun h => by
        have := hi h
        simp [h₁, h₂] at this
      simp [hw, h₁, h₂, h₃]
  · have e₁ := mt hk h₃
    have e₂ := mt hk' h₃
    simp only [h₃, if_neg e₁, if_neg e₂, and_false, false_and, if_false, add_zero]

variable (harc : ∀ p, X (P.arc p) ↔ X p) (hflip : ∀ p, X (P.flipPoint p) ↔ X p)
include harc hflip

/-- The curves are inside or outside. -/
private theorem numCircles_eq_add :
    numCircles P.arc P.flipPoint =
      Nat.card (Quotient ((circleSetoid P.arc P.flipPoint).comap
        (Subtype.val : {p // X p} → _))) +
      Nat.card (Quotient ((circleSetoid P.arc P.flipPoint).comap
        (Subtype.val : {p // ¬ X p} → _))) := by
  classical
  have hXc : ∀ p q, circleSetoid P.arc P.flipPoint p q → (X p ↔ X q) := fun p q h =>
    Iff.of_eq (circleSetoid_le (r := Setoid.ker X) (fun x => propext (harc x).symm)
      (fun x => propext (hflip x).symm) h)
  rw [card_comap_quotient _ hXc, card_comap_quotient _ fun p q h => not_congr (hXc p q h),
    ← Nat.card_sum, numCircles]
  exact Nat.card_congr (Equiv.sumCompl _).symm

/-- **The Euler characteristic of a split surface.** -/
theorem four_mul_eulerChar_le (hS : C.HasSteadyBridges) :
    4 * P.eulerChar +
        (Nat.card {p : Point P.count //
          C.kind p.1 = .glued ∧ X p ∧ X (P.gluePoint p) ∧ ¬ P.IsInner X p} : ℤ) +
        2 * P.lakeEnds (fun p => ¬ X p) ≤
      C.linKey (partCount (P.IsInner X)) +
        4 * (Nat.card (Quotient ((circleSetoid P.arc P.flipPoint).comap
          (Subtype.val : {p // X p} → _))) : ℤ) +
        4 * P.openEuler (fun p => ¬ X p) := by
  classical
  set U : Point P.count → Prop := fun p => ¬ X p with hU
  let G : Point P.count → Prop := fun p =>
    P.IsInner U p ∧ ∀ q, circleSetoid P.flipPoint P.gluePoint p q → C.kind q.1 = .glued
  let W : Point P.count → Prop := fun p => ¬ P.IsInner X p
  set r := circleSetoid P.flipPoint P.gluePoint with hr
  have hW : ∀ p q, r p q → (W p ↔ W q) := fun p q h => not_congr (isInner_congr h)
  have hGc : ∀ p q, r p q → (G p ↔ G q) := fun p q h =>
    and_congr (isInner_congr h) (isInner_congr (A := fun x => C.kind x.1 = .glued) h)
  have hGW : ∀ p, G p → W p := fun p hp hX => hp.1 p (Setoid.refl' _ p) (hX p (Setoid.refl' _ p))
  -- the key
  have hcount : P.count = partCount (P.IsInner X) + partCount W := funext fun d => by
    simp only [Pi.add_apply, partCount, keptNumbers, W]
    rw [card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
  have hkey := linKey_partCount hW
  have hcurves := numCircles_eq_add (P := P) harc hflip
  have hopen := four_mul_openEuler (P := P) (A := U) fun p => not_congr (harc p)
  have hgoodq : Nat.card (Quotient (r.comap
      (Subtype.val : {p // U p ∧ P.IsInner U p ∧ ∀ q, r p q → C.kind q.1 = .glued} → _))) =
      Nat.card {q : Quotient r // G q.out} := by
    rw [← card_comap_quotient r hGc]
    exact Nat.card_congr (Quotient.congr (Equiv.subtypeEquivRight fun p =>
      ⟨fun h => h.2, fun h => ⟨h.1 p (Setoid.refl' _ p), h⟩⟩) fun _ _ => Iff.rfl)
  rw [← hr] at hopen
  -- the classes on the rim
  have : Fintype (Quotient r) := Fintype.ofFinite _
  let M : Finset (Quotient r) := univ.filter fun q => W q.out ∧ ¬ G q.out
  have hMcard : Nat.card {q : Quotient r // W q.out} =
      Nat.card {q : Quotient r // G q.out} + M.card := by
    convert card_eq_add_card_filter (A := fun q : Quotient r => W q.out)
      (B := fun q : Quotient r => G q.out) fun q => hGW q.out
  let cnt : (Point P.count → Prop) → ℕ := fun T => (univ.filter fun p => T p).card
  let fibre : Quotient r → Finset (Point P.count) := fun q =>
    univ.filter fun p => Quotient.mk r p = q
  have hfib : ∀ q ∈ M, 2 + ((fibre q).filter fun p => U p ∧ C.kind p.1 = .lake ∧
      P.IsRim U p).card ≤ ((fibre q).filter fun p => C.kind p.1 ≠ .glued).card +
        ((fibre q).filter fun p => P.IsFrontier U p).card := fun q hq => by
    obtain ⟨-, hqW, hqG⟩ := mem_filter.1 hq
    refine two_add_card_lakeEnds_le hS hflip hqW hqG fun p => ?_
    simp only [fibre, mem_filter, mem_univ, true_and]
    exact ⟨fun e => Quotient.exact ((Quotient.out_eq q).trans e.symm),
      fun e => (Quotient.sound (Setoid.symm' _ e)).trans (Quotient.out_eq q)⟩
  have hle : ∀ T : Point P.count → Prop,
      ∑ q ∈ M, ((fibre q).filter fun p => T p).card ≤ cnt T := fun T => by
    rw [← card_biUnion fun a _ b _ hab => disjoint_filter_filter
      (disjoint_filter.2 fun p _ h h' => hab (h.symm.trans h'))]
    exact card_le_card fun p hp => by
      obtain ⟨q, -, hp⟩ := mem_biUnion.1 hp
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2⟩
  have hlake : P.lakeEnds U =
      ∑ q ∈ M, ((fibre q).filter fun p => U p ∧ C.kind p.1 = .lake ∧ P.IsRim U p).card := by
    rw [lakeEnds, Nat.card_eq_fintype_card, Fintype.card_subtype,
      card_eq_sum_card_fiberwise (f := fun p => Quotient.mk r p) (t := M)]
    · exact sum_congr rfl fun q _ => congrArg Finset.card (filter_comm _ _ _)
    · intro p hp
      obtain ⟨-, hpU, hk, -⟩ := mem_filter.1 hp
      have hout : r (Quotient.mk r p).out p := Quotient.exact (Quotient.out_eq _)
      refine mem_filter.2 ⟨mem_univ _, (hW _ _ hout).2 fun h => hpU (h p (Setoid.refl' _ p)),
        fun h => ?_⟩
      have := ((hGc _ _ hout).1 h).2 p (Setoid.refl' _ p)
      rw [hk] at this
      cases this
  have hM := sum_le_sum hfib
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, ← hlake] at hM
  -- the points that are not inner
  have hN : ∑ q ∈ M, ((fibre q).filter fun p => C.kind p.1 ≠ .glued).card ≤
      cnt fun p => W p ∧ C.kind p.1 ≠ .glued := by
    refine le_trans (le_of_eq (sum_congr rfl fun q hq => congrArg Finset.card ?_))
      (hle fun p => W p ∧ C.kind p.1 ≠ .glued)
    ext p
    simp only [mem_filter]
    refine ⟨fun ⟨hp, h⟩ => ⟨hp, ?_, h⟩, fun ⟨hp, _, h⟩ => ⟨hp, h⟩⟩
    have e : Quotient.mk r p = q := (mem_filter.1 hp).2
    exact (hW _ _ (Quotient.exact ((Quotient.out_eq q).trans e.symm))).1 (mem_filter.1 hq).2.1
  have hF := hle fun p => P.IsFrontier U p
  have hsum : cnt (fun p => W p ∧ C.kind p.1 = .glued) =
      cnt (fun p => U p ∧ C.kind p.1 = .glued ∧ U (P.gluePoint p)) +
        cnt (fun p => C.kind p.1 = .glued ∧ X p ∧ X (P.gluePoint p) ∧ ¬ P.IsInner X p) +
        2 * cnt (fun p => P.IsFrontier U p) := by
    convert card_glued_not_isInner (P := P) (X := X) using 4 <;>
      (ext p; simp [U])
  have hWsplit : cnt W = cnt (fun p => W p ∧ C.kind p.1 = .glued) +
      cnt fun p => W p ∧ C.kind p.1 ≠ .glued := by
    have := card_filter_add_card_filter_not (s := univ.filter fun p => W p)
      fun p : Point P.count => C.kind p.1 = .glued
    simp only [filter_filter] at this
    simp only [cnt]
    convert this.symm using 3
  have hcard : ∀ T : Point P.count → Prop, Nat.card {p // T p} = cnt T := fun T => by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard, hcard] at hkey
  rw [hcard, hgoodq] at hopen
  rw [four_mul_eulerChar_eq, congrArg C.linKey hcount, linKey_add, hkey, hcard, hcurves, hMcard]
  push_cast
  omega

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
