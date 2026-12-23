/-
Every normal pattern is blown up from a carrier with one curve of each type.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Carrier
import Canon.Lemmas.NormalSurfaces.Knottedness.SubPattern
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.CutSides

/-!
# The carrier of a normal pattern

The type of a curve is the set of pairs of darts that its arcs join.  As a curve of a normal
pattern crosses an edge once, curves of one type have arcs between the same darts everywhere.
One curve of each type makes a carrier, weighted by the numbers of curves of the types, and as
disjoint arcs without returns are given by their numbers, the copies make the pattern again.

## Main definitions

* `PatternedComplex.Pattern.curveType`: the pairs of darts joined by the arcs of a curve.
* `PatternedComplex.Pattern.carrier`, `PatternedComplex.Pattern.carrierWeight`.

## Main results

* `PatternedComplex.Pattern.IsNormal.blow_carrier`: the copies make the pattern again.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex}

/-- Patterns without returning arcs are determined by their numbers. -/
theorem Pattern.eq_of_arcNumber {P Q : C.Pattern} (hP : IsArcSystem P.arc)
    (hQ : IsArcSystem Q.arc) (hc : P.count = Q.count)
    (hn : ∀ d e, arcNumber P.arc d e = arcNumber Q.arc d e) : P = Q := by
  obtain ⟨c, h₁, h₂, h₃, a, h₄, h₅, h₆, h₇, h₈⟩ := P
  obtain ⟨c', g₁, g₂, g₃, a', g₄, g₅, g₆, g₇, g₈⟩ := Q
  obtain rfl : c = c' := hc
  obtain rfl : a = a' := Equiv.ext fun p => hP.eq_of_arcNumber hQ p fun d _ e => hn d e
  rfl

namespace Pattern

variable (P : C.Pattern)

open Classical in
/-- The pairs of darts joined by the arcs of a curve. -/
noncomputable def curveType (p : Point P.count) : Finset (Fin C.size × Fin C.size) :=
  (Finset.univ.filter (P.SameCurve p)).image fun x => (x.1, (P.arc x).1)

variable {P}

/-- The type belongs to the curve. -/
theorem curveType_eq {p q : Point P.count} (h : P.SameCurve p q) :
    P.curveType p = P.curveType q := by
  classical
  unfold curveType
  congr 1
  exact Finset.filter_congr fun x _ => ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩

/-- A curve has each pair of its type. -/
theorem exists_of_curveType_eq {p q : Point P.count} (h : P.curveType p = P.curveType q) :
    ∃ x, P.SameCurve q x ∧ x.1 = p.1 ∧ (P.arc x).1 = (P.arc p).1 := by
  classical
  have : (p.1, (P.arc p).1) ∈ P.curveType q := h ▸ Finset.mem_image.2
    ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, .refl _⟩, rfl⟩
  obtain ⟨x, hx, he⟩ := Finset.mem_image.1 this
  exact ⟨x, (Finset.mem_filter.1 hx).2, congrArg Prod.fst he, congrArg Prod.snd he⟩

/-- Curves of one type join the same darts. -/
theorem IsNormal.fst_arc_eq (h : P.IsNormal) {p q : Point P.count}
    (ht : P.curveType p = P.curveType q) (h₁ : p.1 = q.1) : (P.arc p).1 = (P.arc q).1 := by
  obtain ⟨x, hx, hx₁, hxa⟩ := exists_of_curveType_eq ht
  rw [← hxa, h.eq_of_sameCurve hx (h₁ ▸ hx₁).symm]

variable (P) in
/-- A point is on the chosen curve of its type. -/
def OnChosenCurve (p : Point P.count) : Prop :=
  P.SameCurve p (Quotient.mk (Setoid.ker P.curveType) p).out

/-- Being chosen belongs to the curve. -/
theorem onChosenCurve_iff {p q : Point P.count} (h : P.SameCurve p q) :
    P.OnChosenCurve q ↔ P.OnChosenCurve p := by
  have : Quotient.mk (Setoid.ker P.curveType) q = Quotient.mk _ p :=
    Quotient.sound (Setoid.ker_def.2 (curveType_eq h).symm)
  unfold OnChosenCurve
  rw [this]
  exact ⟨fun hq => h.trans hq, fun hp => h.symm.trans hp⟩

/-- Every point has a chosen point of its type on its dart. -/
theorem exists_onChosenCurve (p : Point P.count) :
    ∃ x, P.OnChosenCurve x ∧ x.1 = p.1 ∧ P.curveType x = P.curveType p := by
  set q := (Quotient.mk (Setoid.ker P.curveType) p).out with hq
  have hqp : P.curveType q = P.curveType p :=
    Setoid.ker_def.1 (Quotient.exact (Quotient.out_eq (Quotient.mk (Setoid.ker P.curveType) p)))
  obtain ⟨x, hx, hx₁, -⟩ := exists_of_curveType_eq hqp.symm
  refine ⟨x, ?_, hx₁, (curveType_eq hx).symm.trans hqp⟩
  have : Quotient.mk (Setoid.ker P.curveType) x = Quotient.mk _ p :=
    Quotient.sound (Setoid.ker_def.2 ((curveType_eq hx).symm.trans hqp))
  unfold OnChosenCurve
  rw [this]
  exact hx.symm

/-- The chosen point of a type on a dart is unique. -/
theorem IsNormal.eq_of_onChosenCurve (h : P.IsNormal) {p q : Point P.count}
    (hp : P.OnChosenCurve p) (hq : P.OnChosenCurve q) (h₁ : p.1 = q.1)
    (ht : P.curveType p = P.curveType q) : p = q := by
  have : Quotient.mk (Setoid.ker P.curveType) p = Quotient.mk _ q :=
    Quotient.sound (Setoid.ker_def.2 ht)
  unfold OnChosenCurve at hp hq
  rw [this] at hp
  exact h.eq_of_sameCurve (hp.trans hq.symm) h₁

/-- The chosen curves are kept by the arcs. -/
theorem onChosenCurve_arc (p : Point P.count) : P.OnChosenCurve (P.arc p) ↔ P.OnChosenCurve p :=
  onChosenCurve_iff (P.sameCurve_arc p)

/-- The chosen curves are kept across the edges. -/
theorem onChosenCurve_flipPoint (p : Point P.count) :
    P.OnChosenCurve (reversePoint C.flip C.flip_flip P.count_flip p) ↔ P.OnChosenCurve p :=
  onChosenCurve_iff (P.sameCurve_flipPoint p)

/-- The arcs on the chosen curves, numbered afresh. -/
noncomputable def chosenArc : Perm (Point (partCount P.OnChosenCurve)) :=
  (partEquiv P.OnChosenCurve).trans
    ((P.arc.subtypePerm onChosenCurve_arc).trans (partEquiv P.OnChosenCurve).symm)

/-- The arcs on the chosen curves are the old ones. -/
theorem oldPoint_chosenArc (x : Point (partCount P.OnChosenCurve)) :
    oldPoint P.OnChosenCurve (chosenArc x) = P.arc (oldPoint P.OnChosenCurve x) :=
  congrArg Subtype.val ((partEquiv P.OnChosenCurve).apply_symm_apply
    ((P.arc.subtypePerm onChosenCurve_arc) (partEquiv P.OnChosenCurve x)))

/-- One curve of each type. -/
noncomputable def carrier (h : P.IsNormal) : C.Carrier where
  count := partCount P.OnChosenCurve
  count_flip := (oldPoint_reversePoint P.OnChosenCurve onChosenCurve_flipPoint).1
  count_eq_zero_of_cap d hd := Finset.card_eq_zero.2 (Finset.eq_empty_iff_forall_notMem.2
    fun i => absurd i.2 (by have := P.count_eq_zero_of_cap d hd; omega))
  arc := chosenArc
  isArcSystem :=
    { arc_arc := fun x => oldPoint_injective _ (by
        rw [oldPoint_chosenArc, oldPoint_chosenArc, P.arc_arc])
      sameRegion := fun x => by
        have := P.sameRegion_arc (oldPoint P.OnChosenCurve x)
        rw [← oldPoint_chosenArc] at this
        exact this
      between := fun x y hb => by
        rw [between_oldPoint_iff, oldPoint_chosenArc] at hb ⊢
        rw [oldPoint_chosenArc]
        exact P.between_arc _ _ hb
      dart_ne := fun x => by
        have := h.arc_fst_ne (oldPoint P.OnChosenCurve x)
        rw [← oldPoint_chosenArc] at this
        exact this }

open Classical in
/-- The number of curves of a type. -/
noncomputable def carrierWeight (h : P.IsNormal) (x : Point (carrier h).count) : ℕ :=
  (Finset.univ.filter fun y : Point P.count =>
    y.1 = x.1 ∧ P.curveType y = P.curveType (oldPoint P.OnChosenCurve x)).card

/-- The arcs of the carrier lead to the same darts. -/
theorem carrier_arc_fst (h : P.IsNormal) (x : Point (carrier h).count) :
    ((carrier h).arc x).1 = (P.arc (oldPoint P.OnChosenCurve x)).1 :=
  congrArg Sigma.fst (oldPoint_chosenArc x)

/-- **The numbers of the weighted carrier are those of the pattern.** -/
theorem pairWeight_carrierWeight (h : P.IsNormal) (d e : Fin C.size) :
    (carrier h).pairWeight (carrierWeight h) d e = arcNumber P.arc d e := by
  classical
  have hex : ∀ i : Fin (P.count d), ∃ j : Fin ((carrier h).count d),
      P.curveType (oldPoint P.OnChosenCurve ⟨d, j⟩) = P.curveType ⟨d, i⟩ := fun i => by
    obtain ⟨⟨d', k⟩, hx, hd, ht⟩ := exists_onChosenCurve (P := P) ⟨d, i⟩
    obtain rfl : d' = d := hd
    obtain ⟨⟨e, j⟩, hj⟩ := exists_oldPoint P.OnChosenCurve hx
    obtain rfl : e = _ := congrArg Sigma.fst hj
    exact ⟨j, hj ▸ ht⟩
  choose f hf using hex
  have huniq : ∀ i j, P.curveType (oldPoint P.OnChosenCurve ⟨d, j⟩) = P.curveType ⟨d, i⟩ →
      f i = j := fun i j hj =>
    eq_of_heq (Sigma.ext_iff.1 (oldPoint_injective P.OnChosenCurve
      (h.eq_of_onChosenCurve (keep_oldPoint _ ⟨d, f i⟩) (keep_oldPoint _ ⟨d, j⟩) rfl
        ((hf i).trans hj.symm)))).2
  unfold arcNumber Carrier.pairWeight
  rw [Finset.card_eq_sum_card_fiberwise (f := f)
    (t := Finset.univ.filter fun j => ((carrier h).arc ⟨d, j⟩).1 = e) fun i hi => ?_]
  · refine Finset.sum_congr rfl fun j hj => ?_
    unfold carrierWeight
    have hset : (Finset.univ.filter fun y : Point P.count =>
        y.1 = d ∧ P.curveType y = P.curveType (oldPoint P.OnChosenCurve ⟨d, j⟩)) =
        (Finset.univ.filter fun i : Fin (P.count d) =>
          P.curveType ⟨d, i⟩ = P.curveType (oldPoint P.OnChosenCurve ⟨d, j⟩)).map
          (Function.Embedding.sigmaMk d) := by
      ext ⟨d', i⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      refine ⟨?_, ?_⟩
      · rintro ⟨rfl, ht⟩
        exact ⟨i, ht, rfl⟩
      · rintro ⟨k, hk, he⟩
        obtain ⟨rfl, hki⟩ := Sigma.ext_iff.1 he
        obtain rfl := eq_of_heq hki
        exact ⟨rfl, hk⟩
    refine (congrArg Finset.card hset).trans ((Finset.card_map _).trans
      (congrArg Finset.card (Finset.ext fun i => ?_)))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    refine ⟨fun ht => ⟨?_, huniq i j ht.symm⟩, fun hi => ?_⟩
    · rw [← hj, carrier_arc_fst]
      exact h.fst_arc_eq ht rfl
    · rw [← hi.2]
      exact (hf i).symm
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
    rw [carrier_arc_fst, ← hi]
    exact h.fst_arc_eq (hf i) rfl

/-- The numbers of curves of the types solve the matching equations. -/
theorem solvesMatching_carrierWeight (h : P.IsNormal) :
    (carrier h).SolvesMatching (carrierWeight h) where
  arc x := by
    classical
    set p := (oldPoint P.OnChosenCurve x) with hp
    have harc : oldPoint P.OnChosenCurve ((carrier h).arc x) = P.arc p :=
      oldPoint_chosenArc x
    have hfst : ((carrier h).arc x).1 = (P.arc p).1 := carrier_arc_fst h x
    refine Finset.card_equiv P.arc fun y => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfst]
    rw [harc, ← curveType_eq (P.sameCurve_arc p), ← curveType_eq (P.sameCurve_arc y)]
    refine ⟨fun ⟨hy, ht⟩ => ⟨?_, ht⟩, fun ⟨hy, ht⟩ => ⟨?_, ht⟩⟩
    · have := h.fst_arc_eq (q := P.arc p) (ht.trans (curveType_eq (P.sameCurve_arc p))) hy
      rwa [P.arc_arc] at this
    · have := h.fst_arc_eq (p := P.arc y) (q := p)
        ((curveType_eq (P.sameCurve_arc y)).symm.trans ht) hy
      rwa [P.arc_arc] at this
  flip x := by
    classical
    set p := (oldPoint P.OnChosenCurve x) with hp
    have hflip : oldPoint P.OnChosenCurve ((carrier h).flipPoint x) = P.flipPoint p :=
      (oldPoint_reversePoint P.OnChosenCurve onChosenCurve_flipPoint).2 x
    have hfst : ((carrier h).flipPoint x).1 = C.flip x.1 := (carrier h).flipPoint_fst x
    refine Finset.card_equiv P.flipPoint fun y => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfst, fst_flipPoint]
    rw [hflip, ← curveType_eq (P.sameCurve_flipPoint p),
      ← curveType_eq (P.sameCurve_flipPoint y), ← Equiv.eq_symm_apply,
      show C.flip.symm x.1 = C.flip x.1 from C.flip.symm_apply_eq.2 (C.flip_flip _).symm]
  matching d hd e := by
    classical
    rw [pairWeight_carrierWeight, pairWeight_carrierWeight]
    unfold arcNumber
    refine Finset.card_equiv (Fin.revPerm.trans (finCongr (P.count_glue d).symm)) fun i => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [show (⟨C.glue d, (Fin.revPerm.trans (finCongr (P.count_glue d).symm)) i⟩ : Point P.count) =
      P.gluePoint ⟨d, i⟩ from Point.ext_val (P.fst_gluePoint ⟨d, i⟩).symm (by
        rw [P.val_gluePoint hd]
        have := i.2
        simp only [Equiv.trans_apply, Fin.revPerm_apply, finCongr_apply, Fin.val_cast, Fin.val_rev]
        omega), P.arc_gluePoint, fst_gluePoint, C.glue.apply_eq_iff_eq]

/-- **The copies of the carrier make the pattern again.** -/
theorem IsNormal.blow_carrier (h : P.IsNormal) :
    Carrier.blow (solvesMatching_carrierWeight h) = P := by
  classical
  have hcount : (carrier h).blownCount (carrierWeight h) = P.count := funext fun d =>
    calc ∑ i, carrierWeight h ⟨d, i⟩
        = ∑ e, (carrier h).pairWeight (carrierWeight h) d e :=
          (Finset.sum_fiberwise _ _ _).symm
      _ = ∑ e, arcNumber P.arc d e := Finset.sum_congr rfl fun e _ => pairWeight_carrierWeight h d e
      _ = P.count d := by
          rw [← Finset.card_fin (P.count d)]
          exact (Finset.card_eq_sum_card_fiberwise (t := Finset.univ)
            (f := fun i => (P.arc ⟨d, i⟩).1) fun i _ => Finset.mem_univ _).symm
  exact Pattern.eq_of_arcNumber (Carrier.isArcSystem_blownArc _) h.isArcSystem hcount fun d e =>
    (Carrier.arcNumber_blownArc _ d e).trans (pairWeight_carrierWeight h d e)

/-- Every weight of the carrier of a pattern is positive. -/
theorem carrierWeight_pos (h : P.IsNormal) (x : Point (carrier h).count) : 0 < carrierWeight h x :=
  Finset.card_pos.2 ⟨(oldPoint P.OnChosenCurve x),
    Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, rfl⟩⟩

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
