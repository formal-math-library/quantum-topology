/-
The complex of a component of inward gaps, and numbers on it that agree across the gluing.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Gaps.Flow
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.InwardGap
import Canon.Lemmas.NormalSurfaces.Knottedness.BundleEuler

/-!
# The complex of inward gaps

The gaps of one component of inward gaps are the corners of a complex: its segments are the gaps
seen round the edges, its strips the strips in the regions, and its product cells the parallel
cells.  A weight on the curves that solves the matching equations gives in every cell the numbers
of copies below the gaps, and the defects across a glued strip cancel.  When the complex has
Euler characteristic at least one, its part in the lakes at most one, and it is not a product only,
numbers prescribed in the cells up to one number on each product cell can be chosen to agree
across the gluing.

## Main definitions

* `Pattern.InwardGaps`, `gapFlip`, `gapMate`, `gapGlue`: the gaps of a component and its steps.
* `Pattern.segmentCount`, `stripCount`, `productCount`, `lakeSegmentCount`, `lakeStripCount`,
  `gapEuler`: the counts.
* `Pattern.copiesBelow`: the copies below a gap in its cell.

## Main results

* `Pattern.copiesBelow_strip`: the defects across a glued strip cancel.
* `Pattern.exists_agreeing`: numbers on the gaps that agree across the gluing.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles FlagSurface

/-- The classes with a property, split by a second property that the classes keep. -/
theorem Gaps.card_classes_split {X : Type*} [Finite X] {p q : Perm X} {P Q : X → Prop}
    (hQ : ∀ x y, circleSetoid p q x y → (Q x ↔ Q y)) :
    Nat.card (Gaps.Classes p q P) =
      Nat.card (Gaps.Classes p q fun x => P x ∧ Q x) +
        Nat.card (Gaps.Classes p q fun x => P x ∧ ¬ Q x) := by
  classical
  rw [← Nat.card_sum]
  refine Nat.card_congr
    { toFun := fun c => Quotient.liftOn c
        (fun x => if h : Q x.1 then Sum.inl (Quotient.mk _ ⟨x.1, x.2, h⟩)
          else Sum.inr (Quotient.mk _ ⟨x.1, x.2, h⟩))
        (fun x y hxy => by
          have he : Q x.1 ↔ Q y.1 := hQ _ _ hxy
          by_cases h : Q x.1
          · rw [dif_pos h, dif_pos (he.1 h)]
            exact congrArg Sum.inl (Quotient.sound hxy)
          · rw [dif_neg h, dif_neg (mt he.2 h)]
            exact congrArg Sum.inr (Quotient.sound hxy))
      invFun := Sum.elim (Quotient.map (fun x => ⟨x.1, x.2.1⟩) fun _ _ h => h)
        (Quotient.map (fun x => ⟨x.1, x.2.1⟩) fun _ _ h => h)
      left_inv := fun c => by
        induction c using Quotient.inductionOn with
        | _ x => by_cases h : Q x.1 <;> simp [h]
      right_inv := fun c => by
        rcases c with c | c <;> induction c using Quotient.inductionOn with
        | _ x => simp [x.2.2] }

namespace PatternedComplex.Pattern

variable {C : PatternedComplex} (P : C.Pattern) (s : Point P.count → Bool) (x₀ : Place P.count)

/-- The gaps of one component of inward gaps. -/
abbrev InwardGaps : Type :=
  {x : Place P.count // P.inwardSetoid s x₀ x}

/-- The number of copies below a gap among those on its dart. -/
def copiesBelow (w : Point P.count → ℕ) (x : Place P.count) : ℤ :=
  ∑ i : Fin (P.count x.1) with i.1 < x.2.1, (w ⟨x.1, i⟩ : ℤ)

/-- The number of copies on a dart. -/
def copiesOn (w : Point P.count → ℕ) (d : Fin C.size) : ℤ :=
  ∑ i : Fin (P.count d), (w ⟨d, i⟩ : ℤ)

variable {P} {s} {x₀}

/-- The gaps of a component are inward. -/
theorem InwardGaps.isInwardGap (hs : P.IsCoorientation s) (hx₀ : P.IsInwardGap s x₀)
    (x : P.InwardGaps s x₀) : P.IsInwardGap s x.1 :=
  (IsInwardGap.of_inwardSetoid hs x.2).1 hx₀

variable (hs : P.IsCoorientation s) (hx₀ : P.IsInwardGap s x₀)

/-- The gap seen from the other region of its cell. -/
def gapFlip : Perm (P.InwardGaps s x₀) :=
  let f : P.InwardGaps s x₀ → P.InwardGaps s x₀ := fun x => ⟨P.flipGap x.1, Setoid.trans' _ x.2
    (Relation.EqvGen.rel _ _ ⟨x.isInwardGap hs hx₀, Or.inl rfl⟩)⟩
  have hf : Function.Involutive f := fun x => Subtype.ext (P.flipGap_flipGap x.1)
  hf.toPerm f

open Classical in
/-- The gap across a strip, the gap itself without one. -/
noncomputable def gapMate : Perm (P.InwardGaps s x₀) :=
  let f : P.InwardGaps s x₀ → P.InwardGaps s x₀ := fun x =>
    if h : P.IsStrip x.1 then ⟨P.stripMate x.1, Setoid.trans' _ x.2
      (Relation.EqvGen.rel _ _ ⟨x.isInwardGap hs hx₀, Or.inr (Or.inr ⟨h, rfl⟩)⟩)⟩
    else x
  have hf : Function.Involutive f := fun x => by
    by_cases h : P.IsStrip x.1
    · refine Subtype.ext ?_
      simp only [f, dif_pos h, dif_pos h.stripMate.1]
      exact h.stripMate.2
    · simp only [f, dif_neg h]
  hf.toPerm f

open Classical in
/-- The gap seen from the glued region, the gap itself in a lake. -/
noncomputable def gapGlue : Perm (P.InwardGaps s x₀) :=
  let f : P.InwardGaps s x₀ → P.InwardGaps s x₀ := fun x =>
    if h : C.kind x.1.1 = .glued then ⟨P.glueGap x.1, Setoid.trans' _ x.2
      (Relation.EqvGen.rel _ _ ⟨x.isInwardGap hs hx₀, Or.inr (Or.inl ⟨h, rfl⟩)⟩)⟩
    else x
  have hf : Function.Involutive f := fun x => by
    by_cases h : C.kind x.1.1 = .glued
    · have h' : C.kind (P.glueGap x.1).1 = .glued := (C.kind_glue _).trans h
      refine Subtype.ext ?_
      simp only [f, dif_pos h, dif_pos h']
      exact P.glueGap_glueGap x.1
    · simp only [f, dif_neg h]
  hf.toPerm f

/-- The segments of the component: gaps round the edges. -/
noncomputable def segmentCount : ℕ :=
  Nat.card (Gaps.Classes (gapFlip hs hx₀) (gapGlue hs hx₀) fun _ => True)

/-- The strips of the component, in glued regions counted once. -/
noncomputable def stripCount : ℕ :=
  Nat.card (Gaps.Classes (gapMate hs hx₀) (gapGlue hs hx₀) fun x => gapMate hs hx₀ x ≠ x)

/-- The product cells of the component. -/
noncomputable def productCount : ℕ :=
  Nat.card (Gaps.Classes (gapFlip hs hx₀) (gapMate hs hx₀)
    fun x => ∀ y, circleSetoid (gapFlip hs hx₀) (gapMate hs hx₀) x y → gapMate hs hx₀ y ≠ y)

/-- The segments that reach a lake. -/
noncomputable def lakeSegmentCount : ℕ :=
  Nat.card (Gaps.Classes (gapFlip hs hx₀) (gapGlue hs hx₀)
    fun x => ∃ y, circleSetoid (gapFlip hs hx₀) (gapGlue hs hx₀) x y ∧ gapGlue hs hx₀ y = y)

/-- The strips in lakes. -/
noncomputable def lakeStripCount : ℕ :=
  Nat.card (Gaps.Classes (gapMate hs hx₀) (gapGlue hs hx₀)
    fun x => gapMate hs hx₀ x ≠ x ∧ gapGlue hs hx₀ x = x)

/-- The Euler characteristic of the component: segments less strips plus product cells. -/
noncomputable def gapEuler : ℤ :=
  segmentCount hs hx₀ - stripCount hs hx₀ + productCount hs hx₀

/-- The gap flipped. -/
theorem coe_gapFlip (x : P.InwardGaps s x₀) : (gapFlip hs hx₀ x).1 = P.flipGap x.1 :=
  rfl

/-- The gap across a strip. -/
theorem coe_gapMate {x : P.InwardGaps s x₀} (h : P.IsStrip x.1) :
    (gapMate hs hx₀ x).1 = P.stripMate x.1 :=
  congrArg Subtype.val (dif_pos h)

/-- Without strip the gap stays. -/
theorem gapMate_of_not {x : P.InwardGaps s x₀} (h : ¬ P.IsStrip x.1) : gapMate hs hx₀ x = x :=
  dif_neg h

/-- The gap seen from the glued region. -/
theorem coe_gapGlue {x : P.InwardGaps s x₀} (h : C.kind x.1.1 = .glued) :
    (gapGlue hs hx₀ x).1 = P.glueGap x.1 :=
  congrArg Subtype.val (dif_pos h)

/-- In a lake the gap stays. -/
theorem gapGlue_of_not {x : P.InwardGaps s x₀} (h : C.kind x.1.1 ≠ .glued) :
    gapGlue hs hx₀ x = x :=
  dif_neg h

/-- A flip moves every gap. -/
theorem gapFlip_ne (x : P.InwardGaps s x₀) : gapFlip hs hx₀ x ≠ x := fun e =>
  C.flip_ne x.1.1 (congrArg (fun y : P.InwardGaps s x₀ => y.1.1) e)

/-- The gluing moves exactly the gaps in glued regions. -/
theorem gapGlue_eq_self_iff (x : P.InwardGaps s x₀) :
    gapGlue hs hx₀ x = x ↔ C.kind x.1.1 ≠ .glued := by
  constructor
  · intro e h
    have h₂ := congrArg (fun y : P.InwardGaps s x₀ => y.1.1) e
    rw [coe_gapGlue hs hx₀ h, fst_glueGap] at h₂
    exact (C.glue_ne_iff _).2 h h₂
  · exact gapGlue_of_not hs hx₀

/-- Crossing a strip moves exactly the strips, when no arc returns to its dart. -/
theorem gapMate_eq_self_iff (hA : IsArcSystem P.arc) (x : P.InwardGaps s x₀) :
    gapMate hs hx₀ x = x ↔ ¬ P.IsStrip x.1 := by
  constructor
  · intro e h
    have h₂ := congrArg (fun y : P.InwardGaps s x₀ => y.1.1) e
    rw [coe_gapMate hs hx₀ h] at h₂
    obtain ⟨p, q, -, hq, -, -⟩ := h
    rw [stripMate_eq hq] at h₂
    exact hA.dart_ne q (h₂.trans ((P.gapBefore_eq_iff).1 hq).1.symm)
  · exact gapMate_of_not hs hx₀

/-- Strips and the gluing commute. -/
theorem gapMate_gapGlue (x : P.InwardGaps s x₀) :
    gapMate hs hx₀ (gapGlue hs hx₀ x) = gapGlue hs hx₀ (gapMate hs hx₀ x) := by
  have hkind : P.IsStrip x.1 → C.kind (P.stripMate x.1).1 = C.kind x.1.1 := by
    rintro ⟨p, q, -, hq, -, -⟩
    rw [stripMate_eq hq]
    show C.kind (P.arc q).1 = _
    rw [P.kind_arc, ((P.gapBefore_eq_iff).1 hq).1]
  by_cases hk : C.kind x.1.1 = .glued
  · by_cases hst : P.IsStrip x.1
    · have hst' : P.IsStrip (gapGlue hs hx₀ x).1 := coe_gapGlue hs hx₀ hk ▸ hst.glueGap hk
      have hk' : C.kind (gapMate hs hx₀ x).1.1 = .glued := by
        rw [coe_gapMate hs hx₀ hst, hkind hst, hk]
      refine Subtype.ext ?_
      rw [coe_gapMate hs hx₀ hst', coe_gapGlue hs hx₀ hk, coe_gapGlue hs hx₀ hk',
        coe_gapMate hs hx₀ hst]
      exact (hst.glueGap_stripMate hk).symm
    · have hst' : ¬ P.IsStrip (gapGlue hs hx₀ x).1 := fun h => by
        rw [coe_gapGlue hs hx₀ hk] at h
        exact hst (P.glueGap_glueGap x.1 ▸ h.glueGap ((C.kind_glue _).trans hk))
      rw [gapMate_of_not hs hx₀ hst, gapMate_of_not hs hx₀ hst']
  · rw [gapGlue_of_not hs hx₀ hk]
    by_cases hst : P.IsStrip x.1
    · rw [gapGlue_of_not hs hx₀ (x := gapMate hs hx₀ x)
        (by rw [coe_gapMate hs hx₀ hst, hkind hst]; exact hk)]
    · rw [gapMate_of_not hs hx₀ hst, gapGlue_of_not hs hx₀ hk]

/-- The component is connected by its three steps. -/
theorem flagSetoid_gaps (x y : P.InwardGaps s x₀) :
    flagSetoid (gapFlip hs hx₀) (gapMate hs hx₀) (gapGlue hs hx₀) x y := by
  have key : ∀ u v, P.inwardSetoid s u v → ∀ (hu : P.inwardSetoid s x₀ u)
      (hv : P.inwardSetoid s x₀ v), flagSetoid (gapFlip hs hx₀) (gapMate hs hx₀) (gapGlue hs hx₀)
        (⟨u, hu⟩ : P.InwardGaps s x₀) ⟨v, hv⟩ := by
    intro u v huv
    induction huv with
    | rel u v h =>
      intro hu hv
      obtain ⟨-, e | ⟨hk, e⟩ | ⟨hst, e⟩⟩ := h
      · subst e
        exact flagSetoid_apply₀ _ _ _ (⟨u, hu⟩ : P.InwardGaps s x₀)
      · rw [show (⟨v, hv⟩ : P.InwardGaps s x₀) = gapGlue hs hx₀ ⟨u, hu⟩ from
          Subtype.ext ((coe_gapGlue hs hx₀ (x := ⟨u, hu⟩) hk).trans e.symm).symm]
        exact flagSetoid_apply₂ _ _ _ _
      · rw [show (⟨v, hv⟩ : P.InwardGaps s x₀) = gapMate hs hx₀ ⟨u, hu⟩ from
          Subtype.ext ((coe_gapMate hs hx₀ (x := ⟨u, hu⟩) hst).trans e.symm).symm]
        exact flagSetoid_apply₁ _ _ _ _
    | refl => exact fun _ _ => Setoid.refl' _ _
    | symm u v _ ih => exact fun hv hu => Setoid.symm' _ (ih hu hv)
    | trans u v t h _ ih ih' =>
      exact fun hu ht => Setoid.trans' _ (ih hu (Setoid.trans' _ hu h))
        (ih' (Setoid.trans' _ hu h) ht)
  exact key x.1 y.1 (Setoid.trans' _ (Setoid.symm' _ x.2) y.2) x.2 y.2

variable {w : Point P.count → ℕ}

/-- The copies below a gap and below the gap flipped make all. -/
theorem copiesBelow_flipGap (hw : ∀ p, w (P.flipPoint p) = w p) (x : Place P.count) :
    P.copiesBelow w x + P.copiesBelow w (P.flipGap x) = P.copiesOn w x.1 := by
  rw [copiesOn, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i.1 < x.2.1),
    copiesBelow]
  congr 1
  refine Finset.sum_equiv ((finCongr (P.count_flip x.1)).trans Fin.revPerm) (fun i => ?_)
    fun i _ => ?_
  · have := i.2
    have hcf := P.count_flip x.1
    have := x.2.2
    have : (((finCongr (P.count_flip x.1)).trans Fin.revPerm) i).1 = P.count x.1 - (i.1 + 1) :=
      Fin.val_rev _
    have : P.count (P.flipGap x).1 = P.count x.1 := P.count_flip x.1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    show i.1 < P.count x.1 - x.2.1 ↔ _
    omega
  · refine congrArg Nat.cast ((hw _).symm.trans (congrArg w (Point.ext_val ?_ ?_)))
    · exact (fst_flipPoint P _).trans (C.flip_flip _)
    · rw [val_flipPoint]
      have : (((finCongr (P.count_flip x.1)).trans Fin.revPerm) i).1 = P.count x.1 - (i.1 + 1) :=
        Fin.val_rev _
      have := i.2
      have : P.count (P.flipGap x).1 = P.count x.1 := P.count_flip x.1
      dsimp only
      omega

/-- Gluing keeps the copies on a dart. -/
theorem copiesOn_glue
    (hm : ∀ d, C.kind d = .glued → ∀ e, (∑ i with (P.arc ⟨d, i⟩).1 = e, w ⟨d, i⟩) =
      ∑ i with (P.arc ⟨C.glue d, i⟩).1 = C.glue e, w ⟨C.glue d, i⟩) (d : Fin C.size) :
    P.copiesOn w (C.glue d) = P.copiesOn w d := by
  by_cases hd : C.kind d = .glued
  · have hsum : ∀ d, ∑ i : Fin (P.count d), w ⟨d, i⟩ =
        ∑ e, ∑ i with (P.arc ⟨d, i⟩).1 = e, w ⟨d, i⟩ := fun d =>
      (Finset.sum_fiberwise _ _ _).symm
    have : ∑ i, w ⟨C.glue d, i⟩ = ∑ i, w ⟨d, i⟩ := by
      rw [hsum, hsum, Finset.sum_congr rfl fun e _ => hm d hd e,
        Equiv.sum_comp C.glue fun e => ∑ i with (P.arc ⟨C.glue d, i⟩).1 = e, w ⟨C.glue d, i⟩]
    unfold copiesOn
    exact_mod_cast this
  · rw [C.glue_eq_self hd]

/-- The copies above a gap, less the corresponding copies of the glued region. -/
theorem copies_defect {x : Place P.count} (hk : C.kind x.1 = .glued) :
    P.copiesOn w x.1 - P.copiesBelow w x - P.copiesBelow w (P.glueGap x) =
      ∑ i : Fin (P.count x.1) with x.2.1 ≤ i.1,
        ((w ⟨x.1, i⟩ : ℤ) - w (P.gluePoint ⟨x.1, i⟩)) := by
  have h : P.copiesBelow w (P.glueGap x) =
      ∑ i : Fin (P.count x.1) with x.2.1 ≤ i.1, (w (P.gluePoint ⟨x.1, i⟩) : ℤ) := by
    refine Finset.sum_equiv ((finCongr (P.count_glue x.1)).trans Fin.revPerm) (fun i => ?_)
      fun i _ => ?_
    · have := i.2
      have := P.count_glue x.1
      have := x.2.2
      have : (((finCongr (P.count_glue x.1)).trans Fin.revPerm) i).1 =
          P.count x.1 - (i.1 + 1) := Fin.val_rev _
      have : P.count (P.glueGap x).1 = P.count x.1 := P.count_glue x.1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      show i.1 < P.count x.1 - x.2.1 ↔ _
      omega
    · refine congrArg Nat.cast (congrArg w (Point.ext_val ?_ ?_))
      · rw [fst_gluePoint]
        rfl
      · rw [P.val_gluePoint (by exact hk)]
        have : (((finCongr (P.count_glue x.1)).trans Fin.revPerm) i).1 =
            P.count x.1 - (i.1 + 1) := Fin.val_rev _
        have := i.2
        have : P.count (P.glueGap x).1 = P.count x.1 := P.count_glue x.1
        dsimp only
        omega
  rw [h, Finset.sum_sub_distrib, copiesOn, copiesBelow,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i.1 < x.2.1)]
  simp only [not_lt]
  ring

/-- When the arcs at a point below a gap and at one above it end on one dart, the gap is a
strip to that dart. -/
theorem isStrip_of_straddle (hA : IsArcSystem P.arc) {x : Place P.count}
    {i i' : Fin (P.count x.1)} (hi : i.1 < x.2.1) (hi' : x.2.1 ≤ i'.1)
    (he : (P.arc ⟨x.1, i⟩).1 = (P.arc ⟨x.1, i'⟩).1) :
    P.IsStrip x ∧ (P.stripMate x).1 = (P.arc ⟨x.1, i⟩).1 := by
  obtain ⟨d, k⟩ := x
  dsimp only at i i' hi hi' he ⊢
  have hinj : ∀ d f g : Fin C.size, C.SameRegion d f → C.SameRegion d g →
      dartDist d f = dartDist d g → f = g := fun d f g hf hg e => by
    rw [← (dartDist_spec hf).2, ← (dartDist_spec hg).2, e]
  have hmid : ∀ (d : Fin C.size) (i j m : Fin (P.count d)), i ≤ m → m ≤ j →
      (P.arc ⟨d, i⟩).1 = (P.arc ⟨d, j⟩).1 → (P.arc ⟨d, m⟩).1 = (P.arc ⟨d, i⟩).1 := by
    intro d i j m him hmj e
    refine hinj d _ _ (hA.sameRegion ⟨d, m⟩) (hA.sameRegion ⟨d, i⟩)
      (le_antisymm (hA.antitone_dartDist d him) ?_)
    have := hA.antitone_dartDist d hmj
    dsimp only at this
    rwa [← e] at this
  let m₁ : Fin (P.count d) := ⟨k.1 - 1, by have := i.2; have := i'.2; omega⟩
  let m₂ : Fin (P.count d) := ⟨k.1, by have := i'.2; omega⟩
  have h₁ := hmid d i i' m₁ (show i.1 ≤ k.1 - 1 by omega) (show k.1 - 1 ≤ i'.1 by omega) he
  have h₂ := hmid d i i' m₂ (show i.1 ≤ k.1 by omega) (show k.1 ≤ i'.1 by omega) he
  have h12 := h₂.trans h₁.symm
  have hlt : m₁ < m₂ := show k.1 - 1 < k.1 by omega
  have hj := hA.index_lt hlt h12.symm
  have hq : P.gapBefore ⟨d, m₂⟩ = ⟨d, k⟩ := (P.gapBefore_eq_iff).2 ⟨rfl, rfl⟩
  refine ⟨⟨⟨d, m₁⟩, ⟨d, m₂⟩, Place.ext_val rfl ?_, hq, h12, ?_⟩, ?_⟩
  · simp only [Point.place, Fin.val_succ, m₁]
    omega
  · by_contra hne
    set f := (P.arc ⟨d, m₁⟩).1 with hf
    let j₁ : Fin (P.count f) := (P.arc ⟨d, m₁⟩).2
    let j₂ : Fin (P.count f) := ⟨(P.arc ⟨d, m₂⟩).2.1, by
      rw [← h12]; exact (P.arc ⟨d, m₂⟩).2.2⟩
    let r : Fin (P.count f) := ⟨j₂.1 + 1, by have := j₁.2; change j₂.1 < j₁.1 at hj; omega⟩
    have e₁ : P.arc ⟨f, j₁⟩ = ⟨d, m₁⟩ := P.arc_arc ⟨d, m₁⟩
    have e₂ : P.arc ⟨f, j₂⟩ = ⟨d, m₂⟩ := by
      rw [← P.arc_arc ⟨d, m₂⟩]
      exact congrArg P.arc (Point.ext_val h12.symm rfl)
    have hr := hmid f j₂ j₁ r (show j₂.1 ≤ j₂.1 + 1 by omega)
      (show j₂.1 + 1 ≤ j₁.1 by change j₂.1 < j₁.1 at hj; omega) (by rw [e₁, e₂])
    rw [e₂] at hr
    have hr₁ : r < j₁ := show j₂.1 + 1 < j₁.1 by
      change j₂.1 < j₁.1 at hj
      change j₂.1 + 1 ≠ j₁.1 at hne
      omega
    have l₁ := hA.index_lt (show j₂ < r from show j₂.1 < j₂.1 + 1 by omega) (by rw [e₂, hr])
    have l₂ := hA.index_lt hr₁ (by rw [e₁, hr])
    rw [e₂] at l₁
    rw [e₁] at l₂
    simp only [m₁, m₂] at l₁ l₂
    omega
  · rw [stripMate_eq hq]
    exact h₂

/-- A sum over the points above a gap reduces to one dart of other ends, the sums over whole
darts of other ends vanishing. -/
theorem sum_above_eq (hA : IsArcSystem P.arc) (δ : Point P.count → ℤ) (x : Place P.count)
    (e : Fin C.size) (hpair : ∀ f, ∑ i with (P.arc ⟨x.1, i⟩).1 = f, δ ⟨x.1, i⟩ = 0)
    (he : P.IsStrip x → (P.stripMate x).1 = e) :
    ∑ i : Fin (P.count x.1) with x.2.1 ≤ i.1, δ ⟨x.1, i⟩ =
      ∑ i : Fin (P.count x.1) with (P.arc ⟨x.1, i⟩).1 = e,
        if x.2.1 ≤ i.1 then δ ⟨x.1, i⟩ else 0 := by
  classical
  rw [Finset.sum_filter (fun i : Fin (P.count x.1) => x.2.1 ≤ i.1),
    ← Finset.sum_fiberwise Finset.univ (fun i => (P.arc ⟨x.1, i⟩).1)]
  refine Finset.sum_eq_single e (fun f _ hf => ?_) fun h => absurd (Finset.mem_univ _) h
  by_cases hall : ∃ i', (P.arc ⟨x.1, i'⟩).1 = f ∧ x.2.1 ≤ i'.1
  · obtain ⟨i', hi', hk⟩ := hall
    rw [← hpair f]
    refine Finset.sum_congr rfl fun i hi => if_pos ?_
    by_contra hlt
    have h := (Finset.mem_filter.1 hi).2
    obtain ⟨hst, hm⟩ := isStrip_of_straddle hA (not_le.1 hlt) hk (h.trans hi'.symm)
    exact hf (((he hst).symm.trans hm).trans h).symm
  · exact Finset.sum_eq_zero fun i hi => if_neg fun h =>
      hall ⟨i, (Finset.mem_filter.1 hi).2, h⟩

variable (hm : ∀ d, C.kind d = .glued → ∀ e, (∑ i with (P.arc ⟨d, i⟩).1 = e, w ⟨d, i⟩) =
    ∑ i with (P.arc ⟨C.glue d, i⟩).1 = C.glue e, w ⟨C.glue d, i⟩)

include hm in
/-- Between two darts the two glued regions have as many copies. -/
theorem sum_sub_gluePoint {d : Fin C.size} (hd : C.kind d = .glued) (f : Fin C.size) :
    ∑ i with (P.arc ⟨d, i⟩).1 = f, ((w ⟨d, i⟩ : ℤ) - w (P.gluePoint ⟨d, i⟩)) = 0 := by
  have h : ∑ i with (P.arc ⟨C.glue d, i⟩).1 = C.glue f, (w ⟨C.glue d, i⟩ : ℤ) =
      ∑ i with (P.arc ⟨d, i⟩).1 = f, (w (P.gluePoint ⟨d, i⟩) : ℤ) := by
    refine Finset.sum_equiv ((finCongr (P.count_glue d)).trans Fin.revPerm) (fun i => ?_)
      fun i _ => ?_
    all_goals
      have hi : P.gluePoint ⟨d, ((finCongr (P.count_glue d)).trans Fin.revPerm) i⟩ =
          (⟨C.glue d, i⟩ : Point P.count) := by
        refine Point.ext_val (fst_gluePoint P _) ?_
        rw [P.val_gluePoint (by exact hd)]
        have : (((finCongr (P.count_glue d)).trans Fin.revPerm) i).1 = P.count d - (i.1 + 1) :=
          Fin.val_rev _
        have := i.2
        have := P.count_glue d
        dsimp only
        omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hi, P.arc_gluePoint, fst_gluePoint]
      exact C.glue.injective.eq_iff
    · rw [hi]
  simp only [Finset.sum_sub_distrib, ← h]
  exact sub_eq_zero.2 (by exact_mod_cast hm d hd f)

include hm in
/-- A glued gap that is no strip has no defect. -/
theorem copies_defect_eq_zero (hA : IsArcSystem P.arc) {x : Place P.count}
    (hst : ¬ P.IsStrip x) (hk : C.kind x.1 = .glued) :
    P.copiesOn w x.1 - P.copiesBelow w x - P.copiesBelow w (P.glueGap x) = 0 := by
  rw [copies_defect hk, sum_above_eq hA (fun r => (w r : ℤ) - w (P.gluePoint r)) x x.1
    (sum_sub_gluePoint hm hk) fun h => absurd h hst]
  exact Finset.sum_eq_zero fun i hi =>
    absurd (Finset.mem_filter.1 hi).2 (hA.dart_ne ⟨x.1, i⟩)

include hm in
/-- **The defects across a glued strip cancel.** -/
theorem copiesBelow_strip (hA : IsArcSystem P.arc) (hw : ∀ p, w (P.arc p) = w p)
    {x : Place P.count} (hst : P.IsStrip x) (hk : C.kind x.1 = .glued) :
    (P.copiesOn w x.1 - P.copiesBelow w x - P.copiesBelow w (P.glueGap x)) +
      (P.copiesOn w (P.stripMate x).1 - P.copiesBelow w (P.stripMate x) -
        P.copiesBelow w (P.glueGap (P.stripMate x))) = 0 := by
  classical
  have hmate := hst.stripMate.2
  obtain ⟨p, q, hp, hq, hde, hn⟩ := hst
  obtain ⟨d, k⟩ := x
  obtain ⟨hqd, hqk⟩ := (P.gapBefore_eq_iff).1 hq
  have hy : P.stripMate ⟨d, k⟩ = (P.arc q).place := stripMate_eq hq
  have hke : C.kind (P.arc q).1 = .glued := by rw [P.kind_arc, hqd, hk]
  rw [hy] at hmate ⊢
  set δ : Point P.count → ℤ := fun r => (w r : ℤ) - w (P.gluePoint r) with hδ
  have hδarc : ∀ r, δ (P.arc r) = δ r := fun r => by
    simp only [δ, hw, ← P.arc_gluePoint]
  rw [copies_defect (x := ⟨d, k⟩) hk, copies_defect (x := (P.arc q).place) hke,
    sum_above_eq hA δ ⟨d, k⟩ (P.arc q).1 (sum_sub_gluePoint hm hk) fun _ => by rw [hy]; rfl,
    sum_above_eq hA δ (P.arc q).place d (sum_sub_gluePoint hm hke) fun _ => by rw [hmate]]
  refine Eq.trans ?_ (sum_sub_gluePoint hm hk (P.arc q).1)
  -- the arcs from above the mate end below the gap
  suffices h : ∀ i : Fin (P.count d), (P.arc ⟨d, i⟩).1 = (P.arc q).1 →
      ((P.arc q).2.1 + 1 ≤ (P.arc ⟨d, i⟩).2.1 ↔ i.1 < k.1) by
    have : ∑ j : Fin (P.count (P.arc q).1) with (P.arc ⟨(P.arc q).1, j⟩).1 = d,
          (if (P.arc q).2.1 + 1 ≤ j.1 then δ ⟨(P.arc q).1, j⟩ else 0) =
        ∑ i : Fin (P.count d) with (P.arc ⟨d, i⟩).1 = (P.arc q).1,
          if i.1 < k.1 then δ ⟨d, i⟩ else 0 := by
      refine Finset.sum_bij' (fun j hj => Fin.cast (congrArg P.count
          (Finset.mem_filter.1 hj).2) (P.arc ⟨(P.arc q).1, j⟩).2)
        (fun i hi => Fin.cast (congrArg P.count (Finset.mem_filter.1 hi).2) (P.arc ⟨d, i⟩).2)
        (fun j hj => ?_) (fun i hi => ?_) (fun j hj => ?_) (fun i hi => ?_) fun j hj => ?_
      all_goals
        try have hj' : (⟨d, Fin.cast (congrArg P.count (Finset.mem_filter.1 hj).2)
            (P.arc ⟨(P.arc q).1, j⟩).2⟩ : Point P.count) = P.arc ⟨(P.arc q).1, j⟩ :=
          Point.ext_val (Finset.mem_filter.1 hj).2.symm rfl
      all_goals
        try have hi' : (⟨(P.arc q).1, Fin.cast (congrArg P.count (Finset.mem_filter.1 hi).2)
            (P.arc ⟨d, i⟩).2⟩ : Point P.count) = P.arc ⟨d, i⟩ :=
          Point.ext_val (Finset.mem_filter.1 hi).2.symm rfl
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hj', P.arc_arc]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hi', P.arc_arc]
      · exact Fin.ext (congrArg (fun r : Point P.count => (r.2 : ℕ))
          ((congrArg P.arc hj').trans (P.arc_arc _)) :)
      · exact Fin.ext (congrArg (fun r : Point P.count => (r.2 : ℕ))
          ((congrArg P.arc hi').trans (P.arc_arc _)) :)
      · have hi₀ : (P.arc ⟨d, Fin.cast (congrArg P.count (Finset.mem_filter.1 hj).2)
            (P.arc ⟨(P.arc q).1, j⟩).2⟩) = ⟨(P.arc q).1, j⟩ := by rw [hj', P.arc_arc]
        have hh := h _ ((congrArg Sigma.fst hi₀ :))
        have hv := congrArg (fun r : Point P.count => (r.2 : ℕ)) hi₀
        simp only at hv
        rw [hv] at hh
        simp only [hh, hj', hδarc]
    simp only [Point.place, Fin.val_succ] at this ⊢
    refine (congrArg₂ (· + ·) rfl this).trans ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> first | omega | ring
  intro i hi
  have hp₂ : p.2.1 + 1 = k.1 := by
    have := congrArg (fun y : Place P.count => (y.2 : ℕ)) hp
    simpa [Point.place] using this
  let m₁ : Fin (P.count d) := ⟨p.2.1, by have := k.2; omega⟩
  let m₂ : Fin (P.count d) := ⟨k.1, by
    have : P.count q.1 = P.count d := congrArg P.count hqd
    have := q.2.2
    dsimp only at hqk
    omega⟩
  have ep : (⟨d, m₁⟩ : Point P.count) = p := Point.ext_val (congrArg Sigma.fst hp).symm rfl
  have eq : (⟨d, m₂⟩ : Point P.count) = q := Point.ext_val hqd.symm hqk.symm
  constructor
  · intro hge
    by_contra hik
    rcases (show m₂ ≤ i from not_lt.1 hik).eq_or_lt with e | e
    · rw [← e, eq] at hge
      omega
    · have := hA.index_lt e (by rw [eq, hi])
      rw [eq] at this
      omega
  · intro hik
    rcases (show i ≤ m₁ from show i.1 ≤ p.2.1 by omega).eq_or_lt with e | e
    · rw [e, ep]
      omega
    · have := hA.index_lt e (by rw [ep, hi, hde])
      rw [ep] at this
      omega

include hs hx₀ in
/-- Numbers prescribed in every cell of the component up to one number for each product cell can
be made to agree across the gluing, when the component has Euler characteristic at least one, at
most one in the lakes, and a gap without strip. -/
theorem exists_agreeing (hA : IsArcSystem P.arc) (hchi : 1 ≤ gapEuler hs hx₀)
    (hlake : lakeSegmentCount hs hx₀ ≤ lakeStripCount hs hx₀ + 1)
    (hfix : ∃ x : P.InwardGaps s x₀, ¬ P.IsStrip x.1) (α Y₀ : P.InwardGaps s x₀ → ℤ)
    (hY₀ : ∀ x, Y₀ x + Y₀ (gapFlip hs hx₀ x) = α x) (hα : ∀ x, α (gapGlue hs hx₀ x) = α x)
    (hstrip : ∀ x, C.kind x.1.1 = .glued →
      α x - Y₀ x - Y₀ (gapGlue hs hx₀ x) + (α (gapMate hs hx₀ x) - Y₀ (gapMate hs hx₀ x) -
        Y₀ (gapGlue hs hx₀ (gapMate hs hx₀ x))) = 0) :
    ∃ Y : P.InwardGaps s x₀ → ℤ, (∀ x, Y x + Y (gapFlip hs hx₀ x) = α x) ∧
      (∀ x, Y x + Y (gapMate hs hx₀ x) = Y₀ x + Y₀ (gapMate hs hx₀ x)) ∧
      ∀ x, C.kind x.1.1 = .glued → Y x + Y (gapGlue hs hx₀ x) = α x := by
  classical
  simp only [gapEuler, segmentCount, stripCount, productCount, lakeSegmentCount,
    lakeStripCount] at hchi hlake
  have : Fintype (P.InwardGaps s x₀) := Fintype.ofFinite _
  set a := gapFlip hs hx₀
  set b := gapMate hs hx₀
  set c := gapGlue hs hx₀
  have hglue : ∀ x, c x ≠ x ↔ C.kind x.1.1 = .glued := fun x => by
    rw [Ne, gapGlue_eq_self_iff, not_not]
  have hb' : ∀ x, b (b x) = x := fun x => b.symm_apply_apply x
  have hc' : ∀ x, c (c x) = x := fun x => c.symm_apply_apply x
  have ha' : ∀ x, a (a x) = x := fun x => a.symm_apply_apply x
  have hfix' : ∃ x, b x = x :=
    hfix.imp fun x h => (gapMate_eq_self_iff hs hx₀ hA x).2 h
  have hsplit : ∀ {p q : Perm (P.InwardGaps s x₀)} {R Q : P.InwardGaps s x₀ → Prop},
      (∀ x y, circleSetoid p q x y → (Q x ↔ Q y)) → Nat.card (Gaps.Classes p q R) =
        Nat.card (Gaps.Classes p q fun x => R x ∧ Q x) +
          Nat.card (Gaps.Classes p q fun x => R x ∧ ¬ Q x) := Gaps.card_classes_split
  have hseg := hsplit (p := a) (q := c) (R := fun _ => True)
    (Q := fun x => ∃ y, circleSetoid a c x y ∧ c y = y) fun x y h =>
      ⟨fun ⟨z, hz, e⟩ => ⟨z, Setoid.trans' _ (Setoid.symm' _ h) hz, e⟩,
        fun ⟨z, hz, e⟩ => ⟨z, Setoid.trans' _ h hz, e⟩⟩
  have hstr := hsplit (p := b) (q := c) (R := fun x => b x ≠ x) (Q := fun x => c x = x)
    fun x y h => by
      have key := (circleSetoid_le (r := Setoid.ker fun z => c z = z)
        (fun z => propext ⟨fun e => (gapMate_gapGlue hs hx₀ z).symm.trans (congrArg b e),
          fun e => b.injective ((gapMate_gapGlue hs hx₀ z).trans e)⟩)
        (fun z => propext ⟨fun e => congrArg c e, fun e => c.injective e⟩)) h
      exact iff_of_eq key
  simp only [true_and, not_exists, not_and] at hseg
  obtain ⟨Y, h₁, h₂, h₃⟩ := Gaps.exists_forced ha' hb' hc' (gapMate_gapGlue hs hx₀)
    (flagSetoid_gaps hs hx₀) hfix' (gapFlip_ne hs hx₀)
    (by simp only [ne_eq] at hchi hseg hstr ⊢; omega) hlake
    α Y₀ hY₀ hα fun x hx => hstrip x ((hglue x).1 hx)
  exact ⟨Y, h₁, h₂, fun x hx => h₃ x ((hglue x).2 hx)⟩

end PatternedComplex.Pattern

end NormalSurfaces.Knottedness
