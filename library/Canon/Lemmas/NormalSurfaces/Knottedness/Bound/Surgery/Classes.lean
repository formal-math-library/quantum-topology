/-
The classes of the surface folded at a component of inward gaps.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Competitor
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Labels.InwardFlags
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Surgery.InwardCount

/-!
# The classes of a surgery

Give each component of the folded surface the crossings left in it, seen from both lakes, less
eight times its Euler characteristic.  This is at least twice the linear cost of each component of
the new pattern in it.  The components without a point left and with all sides folded lie over the
product cells, and the others have in all twice the linear cost of the surface and what the surgery
saves.  A best surface has no lighter component of non-zero class, so when the surgery saves
nothing some component of the folded surface, not over a product cell, has a negative number.

## Main definitions

* `PatternedComplex.Pattern.classKey`, `IsProductClass`: the number and the product components.

## Main results

* `PatternedComplex.Pattern.IsBestSurface.exists_classKey_neg`: a negative component.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles FlagSurface FlagMove

/-- The Euler characteristic is the sum over the components. -/
theorem eulerChar_eq_sum_component {Φ : Type*} [Finite Φ] (r₀ r₁ r₂ : Perm Φ)
    [Fintype (Quotient (flagSetoid r₀ r₁ r₂))] :
    eulerChar r₀ r₁ r₂ = ∑ q : Quotient (flagSetoid r₀ r₁ r₂),
      eulerChar (componentPerm₀ r₀ r₁ r₂ q.out) (componentPerm₁ r₀ r₁ r₂ q.out)
        (componentPerm₂ r₀ r₁ r₂ q.out) := by
  classical
  have key : ∀ (a b : Perm Φ) (ha : ∀ x, flagSetoid r₀ r₁ r₂ x (a x))
      (hb : ∀ x, flagSetoid r₀ r₁ r₂ x (b x)),
      (numCircles a b : ℤ) = ∑ q : Quotient (flagSetoid r₀ r₁ r₂),
        (numCircles (a.subtypePerm (apply_mem_class_iff ha q.out))
          (b.subtypePerm (apply_mem_class_iff hb q.out)) : ℤ) := fun a b ha hb => by
    have hle : circleSetoid a b ≤ flagSetoid r₀ r₁ r₂ := circleSetoid_le ha hb
    let f : Quotient (circleSetoid a b) → Quotient (flagSetoid r₀ r₁ r₂) :=
      Quotient.map' id fun _ _ e => hle e
    rw [numCircles, ← Nat.cast_sum, Nat.card_congr (Equiv.sigmaFiberEquiv f).symm, Nat.card_sigma]
    refine congrArg Nat.cast (Finset.sum_congr rfl fun q _ => ?_)
    rw [numCircles, FlagMove.circleSetoid_subtypePerm (apply_mem_class_iff ha q.out)
      (apply_mem_class_iff hb q.out)]
    refine (Nat.card_congr (Equiv.ofBijective (fun v => Quotient.liftOn v
      (fun x => (⟨Quotient.mk _ x.1,
        (Quotient.sound (Setoid.symm' (flagSetoid r₀ r₁ r₂) x.2)).trans q.out_eq⟩ :
        {v // f v = q})) fun x y e => Subtype.ext (Quotient.sound e)) ⟨fun u v => ?_, ?_⟩)).symm
    · induction u using Quotient.inductionOn with
      | _ x =>
        induction v using Quotient.inductionOn with
        | _ y => exact fun e => Quotient.sound (show circleSetoid a b x.1 y.1 from
          Quotient.exact (congrArg Subtype.val e :))
    · rintro ⟨v, hv⟩
      induction v using Quotient.inductionOn with
      | _ x =>
        exact ⟨Quotient.mk _ ⟨x, Setoid.symm' (flagSetoid r₀ r₁ r₂)
          (Quotient.exact (hv.trans q.out_eq.symm))⟩, rfl⟩
  unfold eulerChar componentPerm₀ componentPerm₁ componentPerm₂
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    key r₁ r₂ (flagSetoid_apply₁ r₀ r₁ r₂) (flagSetoid_apply₂ r₀ r₁ r₂),
    key r₀ r₂ (flagSetoid_apply₀ r₀ r₁ r₂) (flagSetoid_apply₂ r₀ r₁ r₂),
    key r₀ r₁ (flagSetoid_apply₀ r₀ r₁ r₂) (flagSetoid_apply₁ r₀ r₁ r₂)]

/-- Flags of one component give the same Euler characteristic. -/
theorem eulerChar_component_congr {Φ : Type*} {r₀ r₁ r₂ : Perm Φ} {x y : Φ}
    (hxy : flagSetoid r₀ r₁ r₂ x y) :
    eulerChar (componentPerm₀ r₀ r₁ r₂ x) (componentPerm₁ r₀ r₁ r₂ x)
        (componentPerm₂ r₀ r₁ r₂ x) =
      eulerChar (componentPerm₀ r₀ r₁ r₂ y) (componentPerm₁ r₀ r₁ r₂ y)
        (componentPerm₂ r₀ r₁ r₂ y) := by
  let E : Component r₀ r₁ r₂ x ≃ Component r₀ r₁ r₂ y := Equiv.setCongr (Set.ext fun z =>
    ⟨fun e => Setoid.trans' _ (Setoid.symm' _ hxy) e, fun e => Setoid.trans' _ hxy e⟩)
  unfold eulerChar
  rw [numCircles_congr (a' := componentPerm₁ r₀ r₁ r₂ y) (b' := componentPerm₂ r₀ r₁ r₂ y) E
      (a := componentPerm₁ r₀ r₁ r₂ x) (fun _ => rfl) fun _ => rfl,
    numCircles_congr (a' := componentPerm₀ r₀ r₁ r₂ y) (b' := componentPerm₂ r₀ r₁ r₂ y) E
      (a := componentPerm₀ r₀ r₁ r₂ x) (fun _ => rfl) fun _ => rfl,
    numCircles_congr (a' := componentPerm₀ r₀ r₁ r₂ y) (b' := componentPerm₁ r₀ r₁ r₂ y) E
      (a := componentPerm₀ r₀ r₁ r₂ x) (fun _ => rfl) fun _ => rfl]

namespace PatternedComplex.Pattern

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}
  {K : Place P.count → Prop} (h : P.IsSurgeryGaps s K) (hs : P.IsCoorientation s)

/-- The crossings left in a component of the folded surface, seen from both lakes, less eight
times its Euler characteristic. -/
noncomputable def classKey (x : Point P.count) : ℤ :=
  (Nat.card {y // flagSetoid P.arc P.flipPoint (surgeryGlue h hs) x y ∧ surgeryPair h y = y ∧
      C.mark y.1 = true ∧ C.kind y.1 = .lake} : ℤ) -
    8 * FlagSurface.eulerChar (componentPerm₀ P.arc P.flipPoint (surgeryGlue h hs) x)
      (componentPerm₁ P.arc P.flipPoint (surgeryGlue h hs) x)
      (componentPerm₂ P.arc P.flipPoint (surgeryGlue h hs) x)

/-- All sides of the component of the folded surface are folded: it lies over a product cell. -/
def IsProductClass (x : Point P.count) : Prop :=
  ∀ y, flagSetoid P.arc P.flipPoint (surgeryGlue h hs) x y →
    K (P.upperGap s y) ∧ P.IsStrip (P.upperGap s y)

/-- The number belongs to the component. -/
theorem classKey_congr {x y : Point P.count}
    (hxy : flagSetoid P.arc P.flipPoint (surgeryGlue h hs) x y) :
    classKey h hs x = classKey h hs y := by
  unfold classKey
  rw [eulerChar_component_congr hxy, Nat.card_congr (Equiv.subtypeEquivRight fun z =>
    and_congr_left' ⟨fun e => Setoid.trans' _ (Setoid.symm' _ hxy) e,
      fun e => Setoid.trans' _ hxy e⟩)]

/-- **A component of the new pattern** has at most half the number of its class as linear cost. -/
theorem two_mul_linearCost_part_le (hA : IsArcSystem P.arc)
    {k : Point (h.isPairRemoval hs hA).pattern.count → Prop}
    (hk : (h.isPairRemoval hs hA).pattern.IsPartition k) (hconn : (part hk).IsConnected)
    (q₀ : Point (part hk).count) :
    2 * (part hk).linearCost ≤
      classKey h hs (oldPoint (fun z => surgeryPair h z = z) (oldPoint k q₀)) := by
  have hle := (h.isPairRemoval hs hA).crossings_part_le (h.exists_fold hs) hk hconn q₀
  have hχ := (h.isPairRemoval hs hA).eulerChar_le_part (h.exists_fold hs) hk hconn q₀
  rw [linearCost]
  zify at hle
  change _ ≤
    ((Nat.card {y // flagSetoid P.arc P.flipPoint (surgeryGlue h hs) _ y ∧ _} : ℕ) : ℤ) at hle
  unfold classKey
  have e : reversePoint C.flip C.flip_flip P.count_flip = P.flipPoint := rfl
  rw [e] at hχ
  linarith

open Classical in
/-- **The numbers of all components**: with the marked gaps, the strips and the gaps in lakes,
twice the linear cost and sixteen for each segment. -/
theorem sum_classKey (hA : IsArcSystem P.arc)
    [Fintype (Quotient (flagSetoid P.arc P.flipPoint (surgeryGlue h hs)))] :
    ∑ q : Quotient (flagSetoid P.arc P.flipPoint (surgeryGlue h hs)), classKey h hs q.out +
        2 * Nat.card {x : Place P.count // K x ∧ (C.mark x.1 = true ∧ C.kind x.1 = .lake)} +
        4 * Nat.card {x : Place P.count // K x ∧ P.IsStrip x} +
        4 * Nat.card {x : Place P.count // K x ∧ C.kind x.1 ≠ .glued} =
      2 * P.linearCost +
        16 * Nat.card
          (Quotient (P.gapSetoid.comap (Subtype.val : {x // K x} → Place P.count))) := by
  let S := flagSetoid P.arc P.flipPoint (surgeryGlue h hs)
  let R := fun y : Point P.count =>
    surgeryPair h y = y ∧ C.mark y.1 = true ∧ C.kind y.1 = .lake
  have hkept : ∑ q : Quotient S, Nat.card {y // S q.out y ∧ R y} = Nat.card {y // R y} := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv fun y : {y // R y} => Quotient.mk S y.1),
      Nat.card_sigma]
    refine Finset.sum_congr rfl fun q _ => Nat.card_congr ?_
    exact
      { toFun := fun y => ⟨⟨y.1, y.2.2⟩, (Quotient.sound (Setoid.symm' S y.2.1)).trans q.out_eq⟩
        invFun := fun y => ⟨y.1.1,
          Setoid.symm' S (Quotient.exact (y.2.trans q.out_eq.symm)), y.1.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have h₁ := h.two_mul_crossings_kept (s := s)
  have h₂ := h.four_mul_eulerChar_folded hs hA
  have hχ := eulerChar_eq_sum_component P.arc P.flipPoint (surgeryGlue h hs)
  simp only [classKey, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum]
  rw [hkept, ← hχ, linearCost]
  zify at h₁
  linarith

open Classical in
/-- **When the surgery saves nothing a best surface has a negative component** of the folded
surface that lies over no product cell. -/
theorem IsBestSurface.exists_classKey_neg_of_le (hP : P.IsBestSurface s) (hG : C.IsGoodStage)
    (h : P.IsSurgeryGaps s K) (hne : ∃ x, K x) {W : ℕ}
    (hW : Nat.card {q : Quotient (flagSetoid P.arc P.flipPoint (surgeryGlue h hP.coorientation)) //
      IsProductClass h hP.coorientation q.out} ≤ W)
    (hle : 8 * (Nat.card (Quotient (P.gapSetoid.comap (Subtype.val : {x // K x} → Place P.count))) +
          (W : ℤ)) ≤
      Nat.card {x : Place P.count // K x ∧ (C.mark x.1 = true ∧ C.kind x.1 = .lake)} +
        2 * Nat.card {x : Place P.count // K x ∧ P.IsStrip x} +
        2 * Nat.card {x : Place P.count // K x ∧ C.kind x.1 ≠ .glued}) :
    ∃ x, ¬ IsProductClass h hP.coorientation x ∧ classKey h hP.coorientation x < 0 := by
  have hs := hP.coorientation
  have hA := hP.isNormal.isArcSystem
  by_contra! hpos
  have := Fintype.ofFinite (Quotient (flagSetoid P.arc P.flipPoint (surgeryGlue h hs)))
  let T := (h.isPairRemoval hs hA).pattern
  have hn : ¬ C.IsNull (T.signedCount (s ∘ oldPoint fun p => surgeryPair h p = p)) := by
    rw [h.signedCount_surgery hs hA]
    exact hP.not_isNull
  obtain ⟨k, hk, hconn, hkn⟩ := exists_component_not_isNull hn
  obtain ⟨q₀, -⟩ := exists_lake_point_of_not_isNull hG hconn
    ((h.isCoorientation_surgery hs hA).part hk) hkn
  -- the component of non-zero class costs no more
  have h2 := two_mul_linearCost_part_le h hs hA hk hconn q₀
  set y₀ := oldPoint (fun z => surgeryPair h z = z) (oldPoint k q₀)
  have hy₀ : ¬ IsProductClass h hs y₀ := fun e =>
    (surgeryPair_eq_self_iff h y₀).1 (keep_oldPoint (fun z => surgeryPair h z = z) (oldPoint k q₀))
      (e y₀ (Setoid.refl' _ _)).1
  set S := flagSetoid P.arc P.flipPoint (surgeryGlue h hs)
  let q₁ : Quotient S := Quotient.mk S y₀
  have hq₁ : S y₀ q₁.out := Quotient.exact q₁.out_eq.symm
  have hcongr : ∀ {x y}, S x y → IsProductClass h hs x → IsProductClass h hs y :=
    fun e he z hz => he z (Setoid.trans' _ e hz)
  have hlow : -16 * (W : ℤ) ≤ ∑ q ∈ Finset.univ.filter (fun q : Quotient S =>
      IsProductClass h hs q.out), classKey h hs q.out := by
    have h16 : ∀ x, -16 ≤ classKey h hs x := fun x => by
      have hb : IsBorderedSurface P.arc P.flipPoint (surgeryGlue h hs) :=
        have hF := h.isFolding_surgery hs hA
        ⟨hF.arc_arc, hF.flip_flip, hF.glue_glue, hF.arc_ne, hF.flip_ne, hF.arc_glue, hF.arc_ne_glue⟩
      have h2 := (hb.component x).eulerChar_le_two_mul
      have h1 : Nat.card (Quotient (flagSetoid
          (componentPerm₀ P.arc P.flipPoint (surgeryGlue h hs) x)
          (componentPerm₁ P.arc P.flipPoint (surgeryGlue h hs) x)
          (componentPerm₂ P.arc P.flipPoint (surgeryGlue h hs) x))) = 1 :=
        Nat.card_eq_one_iff_unique.2 ⟨⟨fun u v => by
          induction u using Quotient.inductionOn
          induction v using Quotient.inductionOn
          exact Quotient.sound (FlagMove.isConnected_component _ _ _ _ _ _)⟩,
          ⟨Quotient.mk _ ⟨x, Setoid.refl' _ x⟩⟩⟩
      unfold classKey
      omega
    have hcard : (Finset.univ.filter fun q : Quotient S => IsProductClass h hs q.out).card ≤ W := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact hW
    refine le_trans ?_ (Finset.card_nsmul_le_sum _ _ (-16) fun q _ => h16 _)
    rw [nsmul_eq_mul]
    have : ((Finset.univ.filter fun q : Quotient S => IsProductClass h hs q.out).card : ℤ) ≤ W := by
      exact_mod_cast hcard
    linarith
  have hone : classKey h hs q₁.out ≤ ∑ q ∈ Finset.univ.filter (fun q : Quotient S =>
      ¬ IsProductClass h hs q.out), classKey h hs q.out :=
    Finset.single_le_sum (f := fun q : Quotient S => classKey h hs q.out)
      (fun q hq => hpos q.out (Finset.mem_filter.1 hq).2) (Finset.mem_filter.2
        ⟨Finset.mem_univ _, fun e => hy₀ (hcongr (Setoid.symm' _ hq₁) e)⟩)
  have hsum := sum_classKey h hs hA
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun q : Quotient S => IsProductClass h hs q.out)] at hsum
  have hcost : (part hk).linearCost ≤ P.linearCost := by
    rw [classKey_congr h hs hq₁] at h2
    linarith
  have e₁ := cost_eq_linearCost_add hG hconn ((h.isCoorientation_surgery hs hA).part hk) hkn
  have e₂ := cost_eq_linearCost_add hG hP.isLeast.isConnected hs hP.not_isNull
  obtain ⟨x, hx⟩ := hne
  obtain ⟨p, -, -, -, -, -, hgp, -, -⟩ := (h.inward x hx).eq_or_eq
  have hcount : ∀ d, (part hk).count d ≤ T.count d := fun d => by
    have := count_eq_add (P := T) (keep := k) d
    show partCount k d ≤ _
    omega
  refine hP.isLeast.false_of_rank_lt ((h.isCoorientation_surgery hs hA).part hk) hkn
    (rank_lt_of_count_le (by omega) (fun d => (hcount d).trans ?_)
      ⟨p.1, (hcount p.1).trans_lt ?_⟩)
  · show partCount (fun z => surgeryPair h z = z) d ≤ _
    have := count_eq_add (P := P) (keep := fun z => surgeryPair h z = z) d
    omega
  · show partCount (fun z => surgeryPair h z = z) p.1 < _
    have := count_eq_add (P := P) (keep := fun z => surgeryPair h z = z) p.1
    have : 0 < partCount (fun z => ¬ surgeryPair h z = z) p.1 :=
      Finset.card_pos.2 ⟨p.2, by
        simpa [keptNumbers] using fun e => (surgeryPair_eq_self_iff h p).1 e (hgp.symm ▸ hx)⟩
    omega

section Component

variable {x₀ : Place P.count} (hx₀ : P.IsInwardGap s x₀)

include hs hx₀ in
/-- A component of inward gaps with a strip is a set for a surgery. -/
theorem isSurgeryGaps_inwardSetoid (hst : ∃ x, P.inwardSetoid s x₀ x ∧ P.IsStrip x) :
    P.IsSurgeryGaps s (P.inwardSetoid s x₀) where
  inward x hx := (IsInwardGap.of_inwardSetoid hs hx).1 hx₀
  flip x hx := (gapFlip hs hx₀ ⟨x, hx⟩).2
  glue x hx hk := coe_gapGlue hs hx₀ (x := ⟨x, hx⟩) hk ▸ (gapGlue hs hx₀ ⟨x, hx⟩).2
  strip x hx h := coe_gapMate hs hx₀ (x := ⟨x, hx⟩) h ▸ (gapMate hs hx₀ ⟨x, hx⟩).2
  reaches_strip x hx := by
    obtain ⟨y, hy, hys⟩ := hst
    let T : P.InwardGaps s x₀ → Prop := fun u => ∃ z, P.gapSetoid u.1 z ∧ P.IsStrip z
    have hg : ∀ {u v : P.InwardGaps s x₀}, P.gapSetoid u.1 v.1 → T u = T v := fun e =>
      propext ⟨fun ⟨z, hz, hz'⟩ => ⟨z, Setoid.trans' _ (Setoid.symm' _ e) hz, hz'⟩,
        fun ⟨z, hz, hz'⟩ => ⟨z, Setoid.trans' _ e hz, hz'⟩⟩
    have hT : flagSetoid (gapFlip hs hx₀) (gapMate hs hx₀) (gapGlue hs hx₀) ≤ Setoid.ker T := by
      refine flagSetoid_le (fun u => hg (Relation.EqvGen.rel _ _ (Or.inl rfl))) (fun u => ?_)
        fun u => ?_
      · by_cases hu : P.IsStrip u.1
        · refine propext (iff_of_true ⟨u.1, Setoid.refl' _ _, hu⟩
            ⟨(gapMate hs hx₀ u).1, Setoid.refl' _ _, ?_⟩)
          rw [coe_gapMate hs hx₀ hu]
          exact hu.stripMate.1
        · show T u = T _
          rw [gapMate_of_not hs hx₀ hu]
      · by_cases hu : C.kind u.1.1 = .glued
        · refine hg (Relation.EqvGen.rel _ _ (Or.inr ⟨(C.glue_ne_iff _).2 hu, ?_⟩))
          exact coe_gapGlue hs hx₀ hu
        · show T u = T _
          rw [gapGlue_of_not hs hx₀ hu]
    exact cast (hT (flagSetoid_gaps hs hx₀ ⟨y, hy⟩ ⟨x, hx⟩)) ⟨y, Setoid.refl' _ _, hys⟩

/-- Round the segments of a component one has the steps of the component. -/
theorem gapSetoid_iff (x y : P.InwardGaps s x₀) :
    P.gapSetoid x.1 y.1 ↔ circleSetoid (gapFlip hs hx₀) (gapGlue hs hx₀) x y := by
  constructor
  · intro e
    let T : Place P.count → Prop := fun z =>
      ∃ h : P.inwardSetoid s x₀ z, circleSetoid (gapFlip hs hx₀) (gapGlue hs hx₀) x ⟨z, h⟩
    have hT : P.gapSetoid ≤ Setoid.ker T := Setoid.eqvGen_le fun u v huv => by
      have step : ∀ {f : P.InwardGaps s x₀ → P.InwardGaps s x₀} {φ : Place P.count → Place P.count}
          {z}, (∀ hz, (f ⟨z, hz⟩).1 = φ z) →
          (∀ w, circleSetoid (gapFlip hs hx₀) (gapGlue hs hx₀) w (f w)) → T z → T (φ z) :=
        fun {f φ z} hf hf' ⟨hz, hz'⟩ => ⟨hf hz ▸ (f ⟨z, hz⟩).2,
          (Subtype.ext (hf hz) : f ⟨z, hz⟩ = ⟨φ z, hf hz ▸ (f ⟨z, hz⟩).2⟩) ▸
            Setoid.trans' _ hz' (hf' _)⟩
      rcases huv with rfl | ⟨hk, rfl⟩
      · exact propext ⟨step (fun _ => rfl) (circleSetoid_left _ _), fun hv =>
          P.flipGap_flipGap u ▸ step (φ := P.flipGap) (fun _ => rfl) (circleSetoid_left _ _) hv⟩
      · have hk' : C.kind u.1 = .glued := (C.glue_ne_iff _).1 hk
        exact propext ⟨step (fun hz => coe_gapGlue hs hx₀ (x := ⟨u, hz⟩) hk')
          (circleSetoid_right _ _), fun hv => P.glueGap_glueGap u ▸ step (φ := P.glueGap)
            (fun hz => coe_gapGlue hs hx₀ (x := ⟨_, hz⟩) (by rw [fst_glueGap, C.kind_glue, hk']))
            (circleSetoid_right _ _) hv⟩
    obtain ⟨_, hy⟩ := cast (hT e) ⟨x.2, Setoid.refl' _ x⟩
    exact hy
  · intro e
    refine circleSetoid_le (r := P.gapSetoid.comap Subtype.val)
      (fun u => Relation.EqvGen.rel _ _ (Or.inl rfl)) (fun u => ?_) e
    show P.gapSetoid u.1 _
    by_cases hu : C.kind u.1.1 = .glued
    · exact Relation.EqvGen.rel _ _ (Or.inr ⟨(C.glue_ne_iff _).2 hu, coe_gapGlue hs hx₀ hu⟩)
    · rw [gapGlue_of_not hs hx₀ hu]

include hx₀ in
/-- The product components lie over different product cells. -/
theorem card_isProductClass_le (hA : IsArcSystem P.arc)
    (h : P.IsSurgeryGaps s (P.inwardSetoid s x₀)) :
    Nat.card {q : Quotient (flagSetoid P.arc P.flipPoint (surgeryGlue h hs)) //
      IsProductClass h hs q.out} ≤ productCount hs hx₀ := by
  set S := flagSetoid P.arc P.flipPoint (surgeryGlue h hs)
  let T : Point P.count → P.InwardGaps s x₀ → Prop := fun p y =>
    ∃ r, P.upperGap s r = y.1 ∧ S p r
  have hT : ∀ {p}, IsProductClass h hs p →
      circleSetoid (gapFlip hs hx₀) (gapMate hs hx₀) ≤ Setoid.ker (T p) := fun {p} hp => by
    have ha : ∀ y, T p y → T p (gapFlip hs hx₀ y) := fun y ⟨r, hr, hr'⟩ =>
      ⟨P.flipPoint r, (by rw [coe_gapFlip, upperGap_flipPoint hs, hr]),
        Setoid.trans' _ hr' (flagSetoid_apply₁ _ _ _ r)⟩
    have hb : ∀ y, T p y → T p (gapMate hs hx₀ y) := fun y ⟨r, hr, hr'⟩ => by
      have hst : P.IsStrip y.1 := hr ▸ (hp r hr').2
      exact ⟨P.arc r, by rw [coe_gapMate hs hx₀ hst, upperGap_arc hs (hr.symm ▸ hst), hr],
        Setoid.trans' _ hr' (flagSetoid_apply₀ _ _ _ r)⟩
    refine circleSetoid_le (fun y => propext ⟨ha y, fun e => ?_⟩)
      fun y => propext ⟨hb y, fun e => ?_⟩
    · exact (gapFlip hs hx₀).symm_apply_apply y ▸ ha _ e
    · exact (gapMate hs hx₀).symm_apply_apply y ▸ hb _ e
  let gap : {q : Quotient S // IsProductClass h hs q.out} → P.InwardGaps s x₀ := fun q =>
    ⟨P.upperGap s q.1.out, (q.2 _ (Setoid.refl' _ _)).1⟩
  have hmem : ∀ (q : {q : Quotient S // IsProductClass h hs q.out}) y,
      circleSetoid (gapFlip hs hx₀) (gapMate hs hx₀) (gap q) y → T q.1.out y := fun q y e =>
    cast (hT q.2 e) ⟨q.1.out, rfl, Setoid.refl' _ _⟩
  refine Nat.card_le_card_of_injective
    (fun q => Quotient.mk _ ⟨gap q, fun y hy => ?_⟩) fun q q' e => ?_
  · obtain ⟨r, hr, hr'⟩ := hmem q y hy
    exact fun e => (gapMate_eq_self_iff hs hx₀ hA y).1 e (hr ▸ (q.2 r hr').2)
  · have e' : circleSetoid (gapFlip hs hx₀) (gapMate hs hx₀) (gap q) (gap q') :=
      (Quotient.exact e :)
    obtain ⟨r, hr, hr'⟩ := hmem q (gap q') e'
    refine Subtype.ext ((q.1.out_eq.symm.trans (Quotient.sound ?_)).trans q'.1.out_eq)
    obtain ⟨hK, hst⟩ := q'.2 _ (Setoid.refl' _ _)
    refine Setoid.trans' _ hr' ?_
    by_cases hne : r = q'.1.out
    · rw [hne]
    · have := (upperMate_spec (h.inward _ hK)).2.2.2.2.2 r hr hne
      rw [this, ← surgeryGlue_of_fold h hs hK hst]
      exact Setoid.symm' _ (flagSetoid_apply₂ _ _ _ _)

include hs hx₀ in
/-- The marked segments have at most half as many ends as there are marked gaps at the lakes. -/
private theorem two_mul_markedSegmentCount_le :
    2 * markedSegmentCount hs hx₀ ≤
      Nat.card {x // gapGlue hs hx₀ x = x ∧ C.mark x.1.1 = true} := by
  classical
  set a := gapFlip hs hx₀
  set c := gapGlue hs hx₀
  have haa : ∀ x, a (a x) = x := fun x => a.symm_apply_apply x
  have hcc : ∀ x, c (c x) = x := fun x => c.symm_apply_apply x
  let M : Set (P.InwardGaps s x₀) := {x | C.mark x.1.1 = true}
  have haM : ∀ x, a x ∈ M ↔ x ∈ M := fun x => by
    show C.mark (a x).1.1 = true ↔ _
    rw [coe_gapFlip, fst_flipGap, C.mark_flip]
    rfl
  have hcM : ∀ x, c x ∈ M ↔ x ∈ M := fun x => by
    by_cases hx : C.kind x.1.1 = .glued
    · show C.mark (c x).1.1 = true ↔ _
      rw [coe_gapGlue hs hx₀ hx, fst_glueGap, C.mark_glue]
      rfl
    · rw [gapGlue_of_not hs hx₀ hx]
  have h2 := two_mul_card_fixed_classes (a := a.subtypePerm haM) (b := c.subtypePerm hcM)
    (fun x => Subtype.ext (haa x.1)) (fun x e => gapFlip_ne hs hx₀ x.1 (congrArg Subtype.val e))
    fun x => Subtype.ext (hcc x.1)
  have e : Nat.card {x : M // c.subtypePerm hcM x = x} =
      Nat.card {x // c x = x ∧ C.mark x.1.1 = true} := Nat.card_congr
    { toFun := fun x => ⟨x.1.1, congrArg Subtype.val x.2, x.1.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.2⟩, Subtype.ext x.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← e, ← h2]
  refine Nat.mul_le_mul_left 2 ?_
  have hcirc : circleSetoid (a.subtypePerm haM) (c.subtypePerm hcM) =
      (circleSetoid a c).comap Subtype.val := FlagMove.circleSetoid_subtypePerm haM hcM
  refine Nat.card_le_card_of_surjective (fun v : {q // ∃ x : M, c.subtypePerm hcM x = x ∧
      Quotient.mk (circleSetoid (a.subtypePerm haM) (c.subtypePerm hcM)) x = q} =>
    Quotient.mk ((circleSetoid a c).comap Subtype.val)
      ⟨v.2.choose.1, v.2.choose.1, Setoid.refl' _ _,
        congrArg Subtype.val v.2.choose_spec.1, v.2.choose.2⟩) fun u => ?_
  induction u using Quotient.inductionOn with
  | _ x =>
    obtain ⟨y, hy, hcy, hmy⟩ := x.2
    refine ⟨⟨Quotient.mk _ ⟨y, hmy⟩, ⟨y, hmy⟩, Subtype.ext hcy, rfl⟩, Quotient.sound ?_⟩
    set v : {q // ∃ x : M, c.subtypePerm hcM x = x ∧
      Quotient.mk (circleSetoid (a.subtypePerm haM) (c.subtypePerm hcM)) x = q} :=
        ⟨Quotient.mk _ ⟨y, hmy⟩, ⟨y, hmy⟩, Subtype.ext hcy, rfl⟩
    have hv : circleSetoid (a.subtypePerm haM) (c.subtypePerm hcM) v.2.choose ⟨y, hmy⟩ :=
      Quotient.exact v.2.choose_spec.2
    replace hv := le_of_eq hcirc hv
    exact Setoid.trans' (circleSetoid a c) hv (Setoid.symm' (circleSetoid a c) hy)

include hs hx₀ in
/-- When the surgery saves nothing some gap of the component is a strip. -/
private theorem exists_strip_of_le
    (hle : 4 * gapEuler hs hx₀ ≤
      2 * ((lakeSegmentCount hs hx₀ : ℤ) - lakeStripCount hs hx₀) + markedSegmentCount hs hx₀) :
    ∃ x, P.inwardSetoid s x₀ x ∧ P.IsStrip x := by
  classical
  set a := gapFlip hs hx₀
  set b := gapMate hs hx₀
  set c := gapGlue hs hx₀
  by_contra! hno
  have hid : ∀ x, b x = x := fun x => gapMate_of_not hs hx₀ (hno x.1 x.2)
  have hall : ∀ x y, circleSetoid a c x y := fun x y =>
    flagSetoid_le (circleSetoid_left a c) (fun z => by
      show circleSetoid a c z (b z)
      rw [hid]) (circleSetoid_right a c) (flagSetoid_gaps hs hx₀ x y)
  have hone : ∀ {Q : P.InwardGaps s x₀ → Prop}, Nat.card (Gaps.Classes a c Q) ≤ 1 := fun {Q} =>
    Finite.card_le_one_iff_subsingleton.2 ⟨fun u v => by
      induction u using Quotient.inductionOn
      induction v using Quotient.inductionOn
      exact Quotient.sound (hall _ _)⟩
  have h1 : 1 ≤ segmentCount hs hx₀ :=
    Nat.card_pos_iff.2 ⟨⟨Quotient.mk _ ⟨⟨x₀, Setoid.refl' _ _⟩, trivial⟩⟩, inferInstance⟩
  have h2 : stripCount hs hx₀ = 0 := Nat.card_eq_zero.2 (Or.inl ⟨fun u => by
    induction u using Quotient.inductionOn with
    | _ x => exact x.2 (hid _)⟩)
  have h3 : lakeSegmentCount hs hx₀ ≤ 1 := hone
  have h4 : markedSegmentCount hs hx₀ ≤ 1 := hone
  simp only [gapEuler] at hle
  omega

include hs hx₀ in
/-- **When the surgery at a component of inward gaps saves nothing a best surface has a negative
component** of the folded surface that lies over no product cell. -/
theorem IsBestSurface.exists_classKey_neg (hP : P.IsBestSurface s) (hG : C.IsGoodStage)
    (hle : 4 * gapEuler hs hx₀ ≤
      2 * ((lakeSegmentCount hs hx₀ : ℤ) - lakeStripCount hs hx₀) + markedSegmentCount hs hx₀) :
    ∃ (h : P.IsSurgeryGaps s (P.inwardSetoid s x₀)) (x : Point P.count),
      ¬ IsProductClass h hs x ∧ classKey h hs x < 0 := by
  classical
  have hA := hP.isNormal.isArcSystem
  set a := gapFlip hs hx₀
  set b := gapMate hs hx₀
  set c := gapGlue hs hx₀
  have hbb : ∀ x, b (b x) = x := fun x => b.symm_apply_apply x
  have haa : ∀ x, a (a x) = x := fun x => a.symm_apply_apply x
  have hcc : ∀ x, c (c x) = x := fun x => c.symm_apply_apply x
  have hbc := gapMate_gapGlue hs hx₀
  have hst' : ∀ x, b x ≠ x ↔ P.IsStrip x.1 := fun x => by
    rw [ne_eq, gapMate_eq_self_iff hs hx₀ hA, not_not]
  have hlk : ∀ x, c x = x ↔ C.kind x.1.1 ≠ .glued := gapGlue_eq_self_iff hs hx₀
  have hQb : ∀ x, b (b x) ≠ b x ↔ b x ≠ x := fun x => not_congr b.injective.eq_iff
  have hQc : ∀ x, b (c x) ≠ c x ↔ b x ≠ x := fun x => by
    rw [hbc]
    exact not_congr c.injective.eq_iff
  have hne' : ∀ x, b x ≠ x → b x ≠ c x := fun x hx => by
    by_cases hcx : c x = x
    · rwa [hcx]
    · exact gapMate_ne_gapGlue hs hx₀ hA hcx
  have hstrips : 4 * stripCount hs hx₀ =
      Nat.card {x // b x ≠ x} + Nat.card {x // b x ≠ x ∧ c x = x} :=
    Gaps.four_mul_card_classes hbb hcc hbc hQb hQc (fun _ h => h) hne'
  have hLS : 4 * lakeStripCount hs hx₀ = 2 * Nat.card {x // b x ≠ x ∧ c x = x} := by
    refine (Gaps.four_mul_card_classes (Q := fun x => b x ≠ x ∧ c x = x) hbb hcc hbc
      (fun x => and_congr (hQb x) ?_) (fun x => and_congr (hQc x) c.injective.eq_iff)
      (fun _ h => h.1) fun x h => hne' x h.1).trans ?_
    · rw [← hbc]
      exact b.injective.eq_iff
    · rw [two_mul, Nat.card_congr (Equiv.subtypeEquivRight
        (p := fun x => (b x ≠ x ∧ c x = x) ∧ c x = x)
        fun x => and_iff_left_of_imp And.right)]
  have hL : 2 * lakeSegmentCount hs hx₀ = Nat.card {x // c x = x} := by
    rw [← two_mul_card_fixed_classes haa (gapFlip_ne hs hx₀) hcc]
    refine congrArg (2 * ·) (Nat.card_congr (Gaps.classesEquiv.trans
      (Equiv.subtypeEquivRight fun v => ⟨?_, ?_⟩)))
    · rintro ⟨x, rfl, y, hy, hcy⟩
      exact ⟨y, hcy, Quotient.sound (Setoid.symm' _ hy)⟩
    · rintro ⟨y, hcy, rfl⟩
      exact ⟨y, rfl, y, Setoid.refl' _ _, hcy⟩
  have hl : 2 * markedSegmentCount hs hx₀ ≤ Nat.card {x // c x = x ∧ C.mark x.1.1 = true} :=
    two_mul_markedSegmentCount_le hs hx₀
  -- a strip is there
  have hst := exists_strip_of_le hs hx₀ hle
  have h := isSurgeryGaps_inwardSetoid hs hx₀ hst
  refine ⟨h, hP.exists_classKey_neg_of_le hG h ⟨x₀, Setoid.refl' _ _⟩
    (card_isProductClass_le hs hx₀ hA h) ?_⟩
  have eseg : Nat.card (Quotient (P.gapSetoid.comap
      (Subtype.val : {x // P.inwardSetoid s x₀ x} → Place P.count))) = segmentCount hs hx₀ := by
    refine Nat.card_congr (Quotient.congr (Equiv.subtypeUnivEquiv fun _ => trivial).symm
      fun x y => ?_)
    exact gapSetoid_iff hs hx₀ x y
  have eS : Nat.card {x : Place P.count // P.inwardSetoid s x₀ x ∧ P.IsStrip x} =
      Nat.card {x // b x ≠ x} := Nat.card_congr
    ((Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans
      (Equiv.subtypeEquivRight fun x => (hst' x).symm))
  have eL : Nat.card {x : Place P.count // P.inwardSetoid s x₀ x ∧ C.kind x.1 ≠ .glued} =
      Nat.card {x // c x = x} := Nat.card_congr
    ((Equiv.subtypeSubtypeEquivSubtypeInter _
        (fun x : Place P.count => C.kind x.1 ≠ .glued)).symm.trans
      (Equiv.subtypeEquivRight fun x => (hlk x).symm))
  have eM : Nat.card {x : Place P.count // P.inwardSetoid s x₀ x ∧
      (C.mark x.1 = true ∧ C.kind x.1 = .lake)} =
      Nat.card {x // c x = x ∧ C.mark x.1.1 = true} := Nat.card_congr
    ((Equiv.subtypeSubtypeEquivSubtypeInter _
        (fun x : Place P.count => C.mark x.1 = true ∧ C.kind x.1 = .lake)).symm.trans
      (Equiv.subtypeEquivRight fun x => ⟨fun e => ⟨(hlk x).2 (by rw [e.2]; decide), e.1⟩,
        fun e => ⟨e.2, by
          cases hkd : C.kind x.1.1 with
          | lake => rfl
          | glued => exact absurd hkd ((hlk x).1 e.1)
          | cap => exact absurd hkd (C.kind_ne_cap_of_mark _ e.2)⟩⟩))
  rw [eseg, eS, eL, eM]
  simp only [gapEuler] at hle
  omega

end Component

end PatternedComplex.Pattern

end NormalSurfaces.Knottedness
