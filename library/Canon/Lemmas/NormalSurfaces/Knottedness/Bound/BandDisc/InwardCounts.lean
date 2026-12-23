/-
Counts for the surgery at a band disc whose frontier gaps are inward.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.InwardSurgery
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.Piece
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Gaps.Complex
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Copies
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Labels.InwardFlags

/-!
# The Euler characteristic of a disc folded onto its facing sheet

The edge classes of the disc and the sheet are those left in place, found once on each edge, and
one for each class of the rim. The classes of the rim are half as many as their ends, the frontier
ends and the ends on the rim kept in the lakes. With the Euler characteristic one of the cut out
disc this gives that of the folded component, from those of the surface and of its copies with
the disc twice and the sheet left out.

## Main results

* `PatternedComplex.Pattern.IsFacingSheet.four_mul_eulerChar_component`: the folded component.
* `PatternedComplex.Pattern.IsFacingSheet.even_card_lake_rim`: the kept lake ends on the rim.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles

/-- Members are split by a property. -/
private theorem natCard_subtype_eq_add {X : Type*} [Finite X] (Q T : X → Prop) :
    Nat.card {x // Q x} = Nat.card {x // Q x ∧ T x} + Nat.card {x // Q x ∧ ¬ T x} :=
  (Set.ncard_inter_add_ncard_sdiff_eq_ncard {x | Q x} {x | T x}).symm

/-- Two second involutions that agree on a closed set have the same classes in it. -/
theorem Gaps.card_classes_congr {X : Type*} {p q q' : Perm X} {S : X → Prop}
    (hp : ∀ x, S (p x) ↔ S x) (hq : ∀ x, S (q x) ↔ S x) (he : ∀ x, S x → q x = q' x)
    (hq' : ∀ x, S (q' x) ↔ S x) :
    Nat.card (Gaps.Classes p q S) = Nat.card (Gaps.Classes p q' S) := by
  have e₁ := FlagMove.circleSetoid_subtypePerm (K := {x | S x}) (a := p) (b := q) hp hq
  have e₂ := FlagMove.circleSetoid_subtypePerm (K := {x | S x}) (a := p) (b := q') hp hq'
  have e : q.subtypePerm (p := fun x => x ∈ {x | S x}) hq =
      q'.subtypePerm (p := fun x => x ∈ {x | S x}) hq' :=
    Equiv.ext fun x => Subtype.ext (he x.1 x.2)
  show Nat.card (Quotient ((circleSetoid p q).comap (Subtype.val : {x | S x} → X))) =
    Nat.card (Quotient ((circleSetoid p q').comap (Subtype.val : {x | S x} → X)))
  rw [← e₁, ← e₂, e]

namespace PatternedComplex

variable {C : PatternedComplex}

/-- **The curves of a set closed along them**, each found once. -/
theorem Carrier.card_classes_curveReps (R : C.Carrier) {S : Point R.count → Prop}
    (hS : ∀ x y, circleSetoid R.arc R.flipPoint x y → (S x ↔ S y)) :
    Nat.card (Gaps.Classes R.arc R.flipPoint S) =
      Nat.card {p : Point R.count // p ∈ R.curveReps ∧ S p} := by
  classical
  have hout : ∀ p, circleSetoid R.arc R.flipPoint
      (Quotient.mk (circleSetoid R.arc R.flipPoint) p).out p := fun p =>
    Quotient.exact (Quotient.out_eq _)
  refine Nat.card_congr
    { toFun := fun c => Quotient.liftOn c
        (fun x => ⟨(Quotient.mk (circleSetoid R.arc R.flipPoint) x.1).out,
          Finset.mem_image.2 ⟨x.1, Finset.mem_univ _, rfl⟩, (hS _ _ (hout x.1)).2 x.2⟩)
        fun x y e => Subtype.ext (congrArg Quotient.out (Quotient.sound e))
      invFun := fun p => Quotient.mk _ ⟨p.1, p.2.2⟩
      left_inv := fun c => by
        induction c using Quotient.inductionOn with
        | _ x => exact Quotient.sound (hout x.1)
      right_inv := fun p => Subtype.ext ?_ }
  obtain ⟨q, -, hq⟩ := Finset.mem_image.1 p.2.1
  show (Quotient.mk _ p.1).out = p.1
  rw [← hq, Quotient.out_eq]

open Classical in
/-- **The Euler characteristic of copies** from the numbers of copies. -/
theorem Carrier.four_mul_eulerChar_blow {R : C.Carrier} {w : Point R.count → ℕ}
    (h : R.SolvesMatching w) :
    4 * (Carrier.blow h).eulerChar =
      4 * ∑ p : Point R.count with p.1 ∈ C.edgeReps, (w p : ℤ) -
        (∑ p, (w p : ℤ) + ∑ p : Point R.count with C.kind p.1 ≠ .glued, (w p : ℤ)) +
        4 * ∑ p with p ∈ R.curveReps, (w p : ℤ) := by
  have e := (Carrier.blow h).four_mul_eulerChar
  rw [Carrier.numCircles_blow h] at e
  have key : ∀ D : Finset (Fin C.size),
      ∑ p : Point R.count with p.1 ∈ D, (w p : ℤ) = ∑ d ∈ D, ∑ i, (w ⟨d, i⟩ : ℤ) := fun D => by
    exact (Finset.sum_congr (s₂ := D.sigma fun _ => Finset.univ) (Finset.ext fun p => by simp)
      fun _ _ => rfl).trans (Finset.sum_sigma D (fun _ => Finset.univ) _)
  have hall : ∑ p : Point R.count, (w p : ℤ) = ∑ d, ∑ i, (w ⟨d, i⟩ : ℤ) := Fintype.sum_sigma _
  have hk := key (Finset.univ.filter fun d => C.kind d ≠ .glued)
  have hr := key C.edgeReps
  have hc : ∑ p with p ∈ R.curveReps, (w p : ℤ) = ∑ p ∈ R.curveReps, (w p : ℤ) :=
    Finset.sum_congr (Finset.ext fun p => by simp) fun _ _ => rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
  simp only [Carrier.blow_count, Carrier.blownCount, Nat.cast_sum] at e
  rw [e, hall, hc]
  rw [hr, hk]

namespace Pattern

/-- **The edge classes of a closed set**, each found once on its edge. -/
theorem card_classes_edgeReps (P : C.Pattern) {S : Point P.count → Prop}
    (hS : ∀ x y, circleSetoid P.flipPoint P.gluePoint x y → (S x ↔ S y)) :
    Nat.card (Gaps.Classes P.flipPoint P.gluePoint S) =
      Nat.card {p : Point P.count // p.1 ∈ C.edgeReps ∧ S p} := by
  classical
  rw [Nat.card_congr (Gaps.classesEquiv (Q := S)), ← Nat.card_congr
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun p : Point P.count => p.1 ∈ C.edgeReps) S)]
  refine (Nat.card_congr
    (Equiv.subtypeEquiv (Equiv.ofBijective _ P.bijective_mk_edgeReps) fun p => ?_)).symm
  exact ⟨fun hp => ⟨p.1, rfl, hp⟩,
    fun ⟨x, hx, hx'⟩ => (hS x p.1 (Quotient.exact hx)).1 hx'⟩

namespace IsFacingSheet

variable {P : C.Pattern} {s : Point P.count → Bool} {A I u : Point P.count → Prop}
  (h : P.IsFacingSheet s A I u)
include h

/-- The disc and the sheet are apart. -/
theorem card_or (Q : Point P.count → Prop) :
    Nat.card {p // Q p ∧ (A p ∨ u p)} =
      Nat.card {p // Q p ∧ A p} + Nat.card {p // Q p ∧ u p} := by
  rw [natCard_subtype_eq_add _ A]
  exact congrArg₂ (· + ·)
    (Nat.card_congr (Equiv.subtypeEquivRight fun p =>
      ⟨fun e => ⟨e.1.1, e.2⟩, fun e => ⟨⟨e.1, Or.inl e.2⟩, e.2⟩⟩))
    (Nat.card_congr (Equiv.subtypeEquivRight fun p => ⟨fun e => ⟨e.1.1, e.1.2.resolve_left e.2⟩,
      fun e => ⟨⟨e.1, Or.inr e.2⟩, fun e' => h.disjoint p e' e.2⟩⟩))

/-- At pairs there are as many points of the sheet as of the disc. -/
theorem card_paired_eq {T : Point P.count → Prop} (hT : ∀ p, T p → P.IsPaired s A I p)
    (hTc : ∀ p, T (h.pairPerm p) ↔ T p) :
    Nat.card {p // T p ∧ u p} = Nat.card {p // T p ∧ A p} :=
  Nat.card_congr (h.pairPerm.subtypeEquiv fun p => by
    rw [hTc]
    exact and_congr_right fun hp => ((h.mem_pairPerm_iff (hT p hp)).1).symm)

/-- Pairs are seen across the sides kept. -/
theorem isPaired_gluePerm_iff (p : Point P.count) :
    P.IsPaired s A I (h.disc.gluePerm p) ↔ P.IsPaired s A I p := by
  show P.IsPaired s A I (P.pieceGlue I p) ↔ _
  by_cases hI : I p
  · rw [pieceGlue, if_pos hI]
    exact IsCutBandDisc.isPaired_gluePoint h.coorientation p
  · rw [pieceGlue, if_neg hI]

/-- The edge classes of the rim are half as many as the frontier ends and the ends kept in the
lakes. -/
theorem two_mul_card_rim :
    2 * Nat.card (Gaps.Classes P.flipPoint h.disc.gluePerm fun p => A p ∧ P.IsPaired s A I p) =
      Nat.card {p // A p ∧ ¬ I p} +
        Nat.card {p // A p ∧ C.kind p.1 = .lake ∧ I p ∧ P.IsCutRim A I p} := by
  let K : Set (Point P.count) := {p | A p ∧ P.IsPaired s A I p}
  have hf : ∀ p, P.flipPoint p ∈ K ↔ p ∈ K := fun p =>
    and_congr (h.disc.flip p) (IsCutBandDisc.isPaired_flipPoint h.coorientation p)
  have hg : ∀ p, h.disc.gluePerm p ∈ K ↔ p ∈ K := fun p =>
    and_congr (h.disc.gluePerm_mem_iff p) (h.isPaired_gluePerm_iff p)
  have e := two_mul_card_fixed_classes (a := P.flipPoint.subtypePerm hf)
    (b := h.disc.gluePerm.subtypePerm hg) (fun x => Subtype.ext (P.flipPoint_flipPoint x.1))
    (fun x e => P.flipPoint_ne x.1 (congrArg Subtype.val e))
    fun x => Subtype.ext (h.disc.pieceGlue_pieceGlue x.1)
  have hcirc : circleSetoid (P.flipPoint.subtypePerm hf) (h.disc.gluePerm.subtypePerm hg) =
      (circleSetoid P.flipPoint h.disc.gluePerm).comap Subtype.val :=
    FlagMove.circleSetoid_subtypePerm hf hg
  have hend : ∀ x : K, ∃ y : K, h.disc.gluePerm.subtypePerm hg y = y ∧
      circleSetoid (P.flipPoint.subtypePerm hf) (h.disc.gluePerm.subtypePerm hg) x y := fun x => by
    obtain ⟨a, ha, haA, haI⟩ := h.disc.isCutRim_of_isPaired h.coorientation x.2.1 x.2.2
    let T : Point P.count → Prop := fun v => A v →
      ∃ y, circleSetoid P.flipPoint h.disc.gluePerm v y ∧ A y ∧ ¬ I y
    have hflip : ∀ v, T v → T (P.flipPoint v) := fun v hv hA => by
      obtain ⟨y, hy, hy'⟩ := hv ((h.disc.flip v).1 hA)
      exact ⟨y, Setoid.trans' _ (Setoid.symm' _ (circleSetoid_left _ _ v)) hy, hy'⟩
    have hglue : ∀ v, T v → T (P.gluePoint v) := fun v hv hA => by
      by_cases hI : I (P.gluePoint v)
      · have hv' := (h.disc.mem _ hI).2
        rw [P.gluePoint_gluePoint] at hv'
        obtain ⟨y, hy, hy'⟩ := hv hv'
        refine ⟨y, Setoid.trans' _ ?_ hy, hy'⟩
        have e' := circleSetoid_right P.flipPoint h.disc.gluePerm (P.gluePoint v)
        rwa [show h.disc.gluePerm (P.gluePoint v) = v by
          show P.pieceGlue I _ = v
          rw [pieceGlue, if_pos hI, P.gluePoint_gluePoint]] at e'
      · exact ⟨_, Setoid.refl' _ _, hA, hI⟩
    have key : circleSetoid P.flipPoint P.gluePoint ≤ Setoid.ker T := circleSetoid_le
      (fun v => propext ⟨hflip v, fun e => P.flipPoint_flipPoint v ▸ hflip _ e⟩)
      fun v => propext ⟨hglue v, fun e => P.gluePoint_gluePoint v ▸ hglue _ e⟩
    obtain ⟨y, hy, hyA, hyI⟩ :=
      cast (key ha).symm (fun _ => ⟨a, Setoid.refl' _ a, haA, haI⟩ : T a) x.2.1
    refine ⟨⟨y, hyA, y, rfl, y, Setoid.refl' _ y, hyA, hyI⟩, Subtype.ext ?_, ?_⟩
    · show P.pieceGlue I y = y
      rw [pieceGlue, if_neg hyI]
    · rw [hcirc]
      exact hy
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun q => ?_), hcirc] at e
  swap
  · induction q using Quotient.inductionOn with
    | _ x =>
      obtain ⟨y, hy, hxy⟩ := hend x
      exact ⟨y, hy, Quotient.sound (Setoid.symm' _ hxy)⟩
  refine e.trans ?_
  have hfix : ∀ p, A p → (h.disc.gluePerm p = p ↔ ¬ I p ∨ C.kind p.1 = .lake) := fun p hp => by
    rw [← h.disc.pieceCross_eq_self_iff ⟨p, hp⟩, Subtype.ext_iff]
    rfl
  rw [Nat.card_congr (Equiv.subtypeEquivRight
      (q := fun x : K => h.disc.gluePerm x.1 = x.1) fun x => Subtype.ext_iff),
    Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun p => p ∈ K)
      fun p => h.disc.gluePerm p = p), natCard_subtype_eq_add _ fun p => ¬ I p]
  refine congrArg₂ (· + ·) (Nat.card_congr (Equiv.subtypeEquivRight fun p => ?_))
    (Nat.card_congr (Equiv.subtypeEquivRight fun p => ?_))
  · exact ⟨fun e => ⟨e.1.1.1, e.2⟩, fun e =>
      ⟨⟨⟨e.1, p, rfl, p, Setoid.refl' _ p, e⟩, (hfix p e.1).2 (Or.inl e.2)⟩, e.2⟩⟩
  · refine ⟨fun ⟨⟨⟨hA, hp⟩, hfx⟩, hI⟩ => ⟨hA, ((hfix p hA).1 hfx).resolve_left hI, not_not.1 hI,
      h.disc.isCutRim_of_isPaired h.coorientation hA hp⟩, fun ⟨hA, hk, hI, hr⟩ => ?_⟩
    exact ⟨⟨⟨hA, p, rfl, hr⟩, (hfix p hA).2 (Or.inr hk)⟩, fun e => e hI⟩

/-- **The ends on the rim kept in the lakes are even in number.** -/
theorem even_card_lake_rim :
    Even (Nat.card {p // A p ∧ C.kind p.1 = .lake ∧ I p ∧ P.IsCutRim A I p}) := by
  let N : Set (Point P.count) := {p | A p ∧ ¬ I p}
  have hN : ∀ p, P.arc p ∈ N ↔ p ∈ N := fun p =>
    ⟨fun e => P.arc_arc p ▸ h.disc.frontier_arc e, h.disc.frontier_arc⟩
  have e := two_mul_card_fixed_classes (a := P.arc.subtypePerm hN) (b := (1 : Perm N))
    (fun x => Subtype.ext (P.arc_arc x.1)) (fun x e => P.arc_ne x.1 (congrArg Subtype.val e))
    fun _ => rfl
  replace e := e.trans (Nat.card_congr (Equiv.subtypeUnivEquiv fun x : N => rfl))
  have := h.two_mul_card_rim
  change _ = Nat.card {p // A p ∧ ¬ I p} at e
  rw [Nat.even_iff]
  omega

/-- Pairs are seen across the folded gluing. -/
theorem isPaired_foldPerm_iff (p : Point P.count) :
    P.IsPaired s A I (h.foldPerm p) ↔ P.IsPaired s A I p := by
  by_cases hf : P.IsFolded s A I p
  · rw [h.foldPerm_of_isFolded hf]
    exact isPaired_congr (h.upperGap_pairPerm p)
  · rw [h.foldPerm_of_not hf]
    exact IsCutBandDisc.isPaired_gluePoint h.coorientation p

/-- The edge classes along the rim of the folded component are those of the rim of the disc. -/
theorem card_classes_paired :
    Nat.card (Gaps.Classes P.flipPoint h.foldPerm
        fun p => (A p ∨ u p) ∧ P.IsPaired s A I p) =
      Nat.card (Gaps.Classes P.flipPoint h.disc.gluePerm
        fun p => A p ∧ P.IsPaired s A I p) := by
  classical
  have hle : circleSetoid P.flipPoint h.disc.gluePerm ≤ circleSetoid P.flipPoint h.foldPerm :=
    circleSetoid_le (fun v => circleSetoid_left _ _ v) fun v => by
      show circleSetoid _ _ v (P.pieceGlue I v)
      by_cases hI : I v
      · rw [pieceGlue, if_pos hI, ← h.foldPerm_of_not fun e =>
          h.disc.not_side_of_isFolded h.coorientation (h.disc.mem v hI).1 e hI]
        exact circleSetoid_right _ _ v
      · rw [pieceGlue, if_neg hI]
  let π : Point P.count → Point P.count := fun v => if A v then v else h.pairPerm v
  let K : Point P.count → Option (Quotient (circleSetoid P.flipPoint h.disc.gluePerm)) := fun v =>
    if (A v ∨ u v) ∧ P.IsPaired s A I v then some (Quotient.mk _ (π v)) else none
  have hK : circleSetoid P.flipPoint h.foldPerm ≤ Setoid.ker K := by
    refine circleSetoid_le (fun v => ?_) fun v => ?_
    · show K v = K (P.flipPoint v)
      have e : π (P.flipPoint v) = P.flipPoint (π v) := by
        simp only [π, h.disc.flip, h.pairPerm_flipPoint]
        split <;> rfl
      simp only [K, h.disc.flip, h.flip, IsCutBandDisc.isPaired_flipPoint h.coorientation, e]
      split
      · exact congrArg some (Quotient.sound (circleSetoid_left _ _ _))
      · rfl
    · show K v = K (h.foldPerm v)
      have hp := h.isPaired_foldPerm_iff v
      by_cases hv : (A v ∨ u v) ∧ P.IsPaired s A I v
      swap
      · simp only [K, h.or_foldPerm_iff, hp, if_neg hv]
      simp only [K, h.or_foldPerm_iff, hp, if_pos hv]
      refine congrArg some (Quotient.sound ?_)
      obtain ⟨hm₁, hm₂⟩ := h.mem_pairPerm_iff hv.2
      by_cases hf : P.IsFolded s A I v
      · rw [h.foldPerm_of_isFolded hf]
        rcases hv.1 with hA | hu
        · simp only [π, if_pos hA, if_neg fun e => h.disjoint v hA (hm₁.1 e),
            h.pairPerm_pairPerm]
          exact Setoid.refl' _ _
        · simp only [π, if_neg fun e => h.disjoint v e hu, if_pos (hm₁.2 hu)]
          exact Setoid.refl' _ _
      · rw [h.foldPerm_of_not hf]
        have hA := h.disc.mem_gluePoint_iff (s := s) hf
        have e : π (P.gluePoint v) = P.gluePoint (π v) := by
          simp only [π, hA, h.pairPerm_gluePoint]
          split <;> rfl
        have hπA : A (π v) ∧ ¬ P.IsFolded s A I (π v) := by
          by_cases hAv : A v
          · simp only [π, if_pos hAv]
            exact ⟨hAv, hf⟩
          · simp only [π, if_neg hAv]
            exact ⟨hm₁.2 (hv.1.resolve_left hAv),
              fun e => hf ((isFolded_congr (h.upperGap_pairPerm v)).1 e)⟩
        rw [e, show P.gluePoint (π v) = h.disc.gluePerm (π v) from
          ((if_pos (IsCutBandDisc.side_of_not_isFolded hπA.1 hπA.2) :
            P.pieceGlue I (π v) = P.gluePoint (π v))).symm]
        exact circleSetoid_right _ _ _
  let f : Gaps.Classes P.flipPoint h.disc.gluePerm (fun p => A p ∧ P.IsPaired s A I p) →
      Gaps.Classes P.flipPoint h.foldPerm fun p => (A p ∨ u p) ∧ P.IsPaired s A I p :=
    Quotient.map' (fun x => ⟨x.1, Or.inl x.2.1, x.2.2⟩) fun _ _ e => hle e
  refine (Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)).symm
  · intro c c' e
    induction c using Quotient.inductionOn with
    | _ x =>
    induction c' using Quotient.inductionOn with
    | _ y =>
      have e' : K x.1 = K y.1 := hK (Quotient.exact e :)
      simp only [K, π, if_pos (And.intro (Or.inl x.2.1) x.2.2),
        if_pos (And.intro (Or.inl y.2.1) y.2.2), if_pos x.2.1, if_pos y.2.1,
        Option.some.injEq] at e'
      exact Quotient.sound (show circleSetoid P.flipPoint h.disc.gluePerm x.1 y.1 from
        Quotient.exact e')
  · intro c
    induction c using Quotient.inductionOn with
    | _ x =>
      obtain ⟨z, hz, hzf⟩ := h.exists_fold x.1 fun e => (h.pairPerm_eq_self_iff x.1).1 e x.2.2
      have hx' : K x.1 = K z := hK hz
      have hzS : (A z ∨ u z) ∧ P.IsPaired s A I z := by
        by_contra hn
        simp only [K, if_pos x.2, if_neg hn] at hx'
        exact Option.some_ne_none _ hx'
      rcases hzS.1 with hzA | hzu
      · exact ⟨Quotient.mk _ ⟨z, hzA, hzS.2⟩, Quotient.sound (Setoid.symm' _ hz)⟩
      · refine ⟨Quotient.mk _ ⟨h.pairPerm z, (h.mem_pairPerm_iff hzS.2).1.2 hzu,
          (isPaired_congr (h.upperGap_pairPerm z)).2 hzS.2⟩, Quotient.sound ?_⟩
        show circleSetoid P.flipPoint h.foldPerm (h.pairPerm z) x.1
        rw [← hzf]
        exact Setoid.trans' _ (Setoid.symm' _ (circleSetoid_right _ _ z)) (Setoid.symm' _ hz)

omit h in
/-- A point is outside the glued regions exactly when it is in a lake. -/
private theorem kind_ne_glued_iff (p : Point P.count) :
    C.kind p.1 ≠ .glued ↔ C.kind p.1 = .lake := by
  refine ⟨fun hk => ?_, fun hk => by rw [hk]; decide⟩
  cases hk' : C.kind p.1 with
  | glued => exact absurd hk' hk
  | lake => rfl
  | cap =>
    have := P.count_eq_zero_of_cap p.1 hk'
    have := p.2.2
    omega

/-- **The sides of the disc** from its points, its frontier and its sides kept in lakes. -/
private theorem four_mul_card_sides_disc :
    4 * Nat.card (Gaps.Classes P.arc h.disc.gluePerm A) =
      Nat.card {p // A p} + (Nat.card {p // A p ∧ ¬ I p} +
        Nat.card {p // (C.kind p.1 = .lake ∧ I p) ∧ A p}) := by
  refine (Gaps.four_mul_card_classes (b := P.arc) (c := h.disc.gluePerm) (Q := A) P.arc_arc
    h.disc.pieceGlue_pieceGlue (fun p => by
      show P.arc (P.pieceGlue I p) = P.pieceGlue I (P.arc p)
      by_cases hI : I p
      · rw [pieceGlue, pieceGlue, if_pos hI, if_pos ((h.disc.side_arc p).2 hI), P.arc_gluePoint]
      · rw [pieceGlue, pieceGlue, if_neg hI, if_neg (mt (h.disc.side_arc p).1 hI)])
    h.disc.arc h.disc.gluePerm_mem_iff (fun p _ => P.arc_ne p) fun p _ e => by
      have e' : P.arc p = P.pieceGlue I p := e
      by_cases hI : I p
      · rw [pieceGlue, if_pos hI] at e'
        exact P.isBorderedSurface.ne₀₂ p e'
      · rw [pieceGlue, if_neg hI] at e'
        exact P.arc_ne p e').trans (congrArg (Nat.card {p // A p} + ·) ?_)
  have hfix : ∀ p, A p → (h.disc.gluePerm p = p ↔ ¬ I p ∨ C.kind p.1 = .lake) := fun p hp => by
    rw [← h.disc.pieceCross_eq_self_iff ⟨p, hp⟩, Subtype.ext_iff]
    rfl
  rw [natCard_subtype_eq_add _ fun p => ¬ I p]
  refine congrArg₂ (· + ·) (Nat.card_congr (Equiv.subtypeEquivRight fun p => ?_))
    (Nat.card_congr (Equiv.subtypeEquivRight fun p => ?_))
  · exact ⟨fun e => ⟨e.1.1, e.2⟩, fun e => ⟨⟨e.1, (hfix p e.1).2 (Or.inl e.2)⟩, e.2⟩⟩
  · exact ⟨fun e => ⟨⟨((hfix p e.1.1).1 e.1.2).resolve_left e.2, not_not.1 e.2⟩, e.1.1⟩,
      fun e => ⟨⟨e.2, (hfix p e.2).2 (Or.inr e.1.1)⟩, fun e' => e' e.1.2⟩⟩

/-- **The sides of the folded component** from its points and its sides in lakes off the fold. -/
private theorem four_mul_card_sides_fold (hA : IsArcSystem P.arc) :
    4 * Nat.card (Gaps.Classes P.arc h.foldPerm fun p => A p ∨ u p) =
      Nat.card {p // A p ∨ u p} +
        Nat.card {p // (C.kind p.1 = .lake ∧ ¬ P.IsFolded s A I p) ∧ (A p ∨ u p)} := by
  refine (Gaps.four_mul_card_classes (b := P.arc) (c := h.foldPerm) (Q := fun p => A p ∨ u p)
    P.arc_arc
    (fun p => h.foldPerm.symm_apply_apply p) h.arc_foldPerm
    (fun p => or_congr (h.disc.arc p) (h.arc p)) h.or_foldPerm_iff (fun p _ => P.arc_ne p)
    fun p _ => (h.isPairRemoval hA).arc_ne_glue p).trans
      (congrArg (Nat.card {p // A p ∨ u p} + ·) ?_)
  refine Nat.card_congr (Equiv.subtypeEquivRight fun p => ?_)
  by_cases hf : P.IsFolded s A I p
  · refine ⟨fun e => absurd e.2 fun e' => ?_, fun e => absurd hf e.1.2⟩
    rw [h.foldPerm_of_isFolded hf] at e'
    exact (h.pairPerm_eq_self_iff p).1 e' hf.isPaired
  · rw [h.foldPerm_of_not hf]
    exact ⟨fun e => ⟨⟨(kind_ne_glued_iff p).1 fun hk => (C.glue_ne_iff p.1).2 hk
      (by rw [← fst_gluePoint, e.2]), hf⟩, e.1⟩,
      fun e => ⟨e.2, P.gluePoint_eq_self ((kind_ne_glued_iff p).2 e.1.1)⟩⟩

/-- **The folded component is one piece**: its Euler characteristic counts the classes in it. -/
private theorem eulerChar_component_eq (hconn : P.IsConnected) {x : Point P.count}
    (hx : A x ∨ u x) :
    FlagSurface.eulerChar (FlagMove.componentPerm₀ P.arc P.flipPoint h.foldPerm x)
      (FlagMove.componentPerm₁ P.arc P.flipPoint h.foldPerm x)
      (FlagMove.componentPerm₂ P.arc P.flipPoint h.foldPerm x) =
      (Nat.card (Gaps.Classes P.flipPoint h.foldPerm fun p => A p ∨ u p) : ℤ) -
        Nat.card (Gaps.Classes P.arc h.foldPerm fun p => A p ∨ u p) +
          Nat.card (Gaps.Classes P.arc P.flipPoint fun p => A p ∨ u p) := by
  have hcl : ∀ a b : Perm (Point P.count), Nat.card (Quotient ((circleSetoid a b).comap
      (Subtype.val : FlagMove.Component P.arc P.flipPoint h.foldPerm x → Point P.count))) =
      Nat.card (Gaps.Classes a b fun p => A p ∨ u p) := fun a b =>
    Nat.card_congr (Quotient.congr (Equiv.subtypeEquivRight (h.flagSetoid_iff hconn hx))
      fun _ _ => Iff.rfl)
  simp only [FlagSurface.eulerChar, numCircles, FlagMove.componentPerm₀,
    FlagMove.componentPerm₁, FlagMove.componentPerm₂, FlagMove.circleSetoid_subtypePerm, hcl]

omit h in
/-- A set closed under two involutions is a union of their classes. -/
private theorem iff_of_circleSetoid {a b : Perm (Point P.count)} {S : Point P.count → Prop}
    (ha : ∀ p, S (a p) ↔ S p) (hb : ∀ p, S (b p) ↔ S p) {v w : Point P.count}
    (e : circleSetoid a b v w) : S v ↔ S w :=
  iff_of_eq (circleSetoid_le (r := Setoid.ker _) (fun p => (propext (ha p)).symm)
    (fun p => (propext (hb p)).symm) e)

/-- Off the rim the classes of a closed set are found once on each edge. -/
private theorem card_classes_not_paired {S : Point P.count → Prop}
    (hf : ∀ p, S (P.flipPoint p) ↔ S p)
    (hg : ∀ p, ¬ P.IsPaired s A I p → (S (P.gluePoint p) ↔ S p)) :
    Nat.card (Gaps.Classes P.flipPoint P.gluePoint fun p => S p ∧ ¬ P.IsPaired s A I p) =
      Nat.card {p // (p.1 ∈ C.edgeReps ∧ ¬ P.IsPaired s A I p) ∧ S p} := by
  refine (P.card_classes_edgeReps fun v w => iff_of_circleSetoid
    (fun p => and_congr (hf p) (not_congr (IsCutBandDisc.isPaired_flipPoint h.coorientation p)))
    fun p => ?_).trans (Nat.card_congr (Equiv.subtypeEquivRight fun p =>
      ⟨fun e => ⟨⟨e.1, e.2.2⟩, e.2.1⟩, fun e => ⟨e.1.1, e.2, e.1.2⟩⟩))
  rw [IsCutBandDisc.isPaired_gluePoint h.coorientation p]
  exact and_congr_left fun hp => hg p hp

/-- **The edge classes of the disc**: those of its rim, and one on each edge off it. -/
private theorem card_classes_disc_edges :
    Nat.card (Gaps.Classes P.flipPoint h.disc.gluePerm A) =
      Nat.card (Gaps.Classes P.flipPoint h.disc.gluePerm fun p => A p ∧ P.IsPaired s A I p) +
        Nat.card {p // (p.1 ∈ C.edgeReps ∧ ¬ P.IsPaired s A I p) ∧ A p} := by
  have hpf := IsCutBandDisc.isPaired_flipPoint (A := A) (I := I) h.coorientation
  have hoff : ∀ p, ¬ P.IsPaired s A I p → ¬ P.IsFolded s A I p := fun p hp e => hp e.isPaired
  rw [Gaps.card_classes_split (Q := P.IsPaired s A I)
      fun v w => iff_of_circleSetoid hpf h.isPaired_gluePerm_iff,
    ← h.card_classes_not_paired h.disc.flip fun p hp => h.disc.mem_gluePoint_iff (hoff p hp)]
  refine congrArg _ (Gaps.card_classes_congr
    (fun p => and_congr (h.disc.flip p) (not_congr (hpf p)))
    (fun p => and_congr (h.disc.gluePerm_mem_iff p) (not_congr (h.isPaired_gluePerm_iff p)))
    (fun p hp => if_pos (IsCutBandDisc.side_of_not_isFolded hp.1 (hoff p hp.2))) fun p => ?_)
  rw [IsCutBandDisc.isPaired_gluePoint h.coorientation p]
  exact and_congr_left fun hp => h.disc.mem_gluePoint_iff (hoff p hp)

/-- **The edge classes of the folded component**: those of the rim of the disc, and one on each
edge off it. -/
private theorem card_classes_fold_edges :
    Nat.card (Gaps.Classes P.flipPoint h.foldPerm fun p => A p ∨ u p) =
      Nat.card (Gaps.Classes P.flipPoint h.disc.gluePerm fun p => A p ∧ P.IsPaired s A I p) +
        Nat.card {p // (p.1 ∈ C.edgeReps ∧ ¬ P.IsPaired s A I p) ∧ (A p ∨ u p)} := by
  have hpf := IsCutBandDisc.isPaired_flipPoint (A := A) (I := I) h.coorientation
  have hoff : ∀ p, ¬ P.IsPaired s A I p → ¬ P.IsFolded s A I p := fun p hp e => hp e.isPaired
  have hclosed : ∀ p, ¬ P.IsPaired s A I p →
      (A (P.gluePoint p) ∨ u (P.gluePoint p) ↔ A p ∨ u p) := fun p hp =>
    or_congr (h.disc.mem_gluePoint_iff (hoff p hp)) (h.sheet_gluePoint_iff (hoff p hp))
  rw [Gaps.card_classes_split (Q := P.IsPaired s A I)
      fun v w => iff_of_circleSetoid hpf h.isPaired_foldPerm_iff, ← h.card_classes_paired,
    ← h.card_classes_not_paired (fun p => or_congr (h.disc.flip p) (h.flip p)) hclosed]
  refine congrArg _ (Gaps.card_classes_congr
    (fun p => and_congr (or_congr (h.disc.flip p) (h.flip p)) (not_congr (hpf p)))
    (fun p => and_congr (h.or_foldPerm_iff p) (not_congr (h.isPaired_foldPerm_iff p)))
    (fun p hp => h.foldPerm_of_not (hoff p hp.2)) fun p => ?_)
  rw [IsCutBandDisc.isPaired_gluePoint h.coorientation p]
  exact and_congr_left fun hp => hclosed p hp

open Classical in
/-- The sheet left out and the disc twice: the copies at the members of a set. -/
private theorem sum_layerWeight (Q : Point P.count → Prop) [DecidablePred Q] :
    ∑ p with Q p, ((2 - P.layerWeight A u p : ℕ) : ℤ) + Nat.card {p // Q p ∧ u p} =
      (∑ p with Q p, ((1 : ℕ) : ℤ)) + Nat.card {p // Q p ∧ A p} := by
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.filter_filter,
    Finset.natCast_card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rcases h.layerWeight_cases p with ⟨e₁, e₂, e⟩ | ⟨e₁, e₂, e⟩ | ⟨e₁, e₂, e⟩ <;>
    simp [e, e₁, e₂]

open Classical in
/-- **The folded component**: four times its Euler characteristic and that of the copies make
four times that of the surface and eight, less two for each end on the rim kept in a lake. -/
theorem four_mul_eulerChar_component (hconn : P.IsConnected) {hA : IsArcSystem P.arc}
    (hnu : (P.selfCarrier hA).SolvesMatching fun p => 2 - P.layerWeight A u p)
    {x : Point P.count} (hx : A x ∨ u x) :
    4 * FlagSurface.eulerChar (FlagMove.componentPerm₀ P.arc P.flipPoint h.foldPerm x)
          (FlagMove.componentPerm₁ P.arc P.flipPoint h.foldPerm x)
          (FlagMove.componentPerm₂ P.arc P.flipPoint h.foldPerm x) +
        4 * (Carrier.blow hnu).eulerChar +
        2 * Nat.card {p // A p ∧ C.kind p.1 = .lake ∧ I p ∧ P.IsCutRim A I p} =
      4 * P.eulerChar + 8 := by
  let n : (Point P.count → Prop) → ℕ := fun Q => Nat.card {p // Q p}
  let X : Point P.count → Prop := fun p => A p ∨ u p
  let rp : Point P.count → Prop := fun p => p.1 ∈ C.edgeReps
  let cr : Finset (Point P.count) := (P.selfCarrier hA).curveReps
  let cv : Point P.count → Prop := fun p => p ∈ cr
  let pd : Point P.count → Prop := P.IsPaired s A I
  let lk : Point P.count → Prop := fun p => C.kind p.1 = .lake
  have hlake : ∀ p : Point P.count, C.kind p.1 ≠ .glued ↔ lk p := kind_ne_glued_iff
  have hcurve : ∀ S : Point P.count → Prop, (∀ p, S (P.arc p) ↔ S p) →
      (∀ p, S (P.flipPoint p) ↔ S p) →
      Nat.card (Gaps.Classes P.arc P.flipPoint S) = n fun p => cv p ∧ S p := fun S ha hf =>
    (P.selfCarrier hA).card_classes_curveReps fun v w => iff_of_circleSetoid ha hf
  -- the classes of the disc and of the component
  have hVA : Nat.card (Gaps.Classes P.flipPoint h.disc.gluePerm A) =
      Nat.card (Gaps.Classes P.flipPoint h.disc.gluePerm fun p => A p ∧ pd p) +
        n fun p => (rp p ∧ ¬ pd p) ∧ A p := h.card_classes_disc_edges
  have hVX : Nat.card (Gaps.Classes P.flipPoint h.foldPerm X) =
      Nat.card (Gaps.Classes P.flipPoint h.disc.gluePerm fun p => A p ∧ pd p) +
        n fun p => (rp p ∧ ¬ pd p) ∧ X p := h.card_classes_fold_edges
  have hcA := hcurve A h.disc.arc h.disc.flip
  have hcX := hcurve X (fun p => or_congr (h.disc.arc p) (h.arc p))
    fun p => or_congr (h.disc.flip p) (h.flip p)
  -- the sides of the disc and of the component
  have hEA := h.four_mul_card_sides_disc
  have hEX := h.four_mul_card_sides_fold hA
  -- the surface and the copies
  have hP : 4 * (Carrier.blow (P.solvesMatching_one hA)).eulerChar =
      4 * ∑ p : Point P.count with p.1 ∈ C.edgeReps, ((1 : ℕ) : ℤ) -
        (∑ _p : Point P.count, ((1 : ℕ) : ℤ) +
          ∑ p : Point P.count with C.kind p.1 ≠ .glued, ((1 : ℕ) : ℤ)) +
        4 * ∑ p : Point P.count with p ∈ cr, ((1 : ℕ) : ℤ) :=
    Carrier.four_mul_eulerChar_blow (P.solvesMatching_one hA)
  rw [P.blow_one hA] at hP
  have hν : 4 * (Carrier.blow hnu).eulerChar =
      4 * ∑ p : Point P.count with p.1 ∈ C.edgeReps, ((2 - P.layerWeight A u p : ℕ) : ℤ) -
        (∑ p : Point P.count, ((2 - P.layerWeight A u p : ℕ) : ℤ) +
          ∑ p : Point P.count with C.kind p.1 ≠ .glued, ((2 - P.layerWeight A u p : ℕ) : ℤ)) +
        4 * ∑ p : Point P.count with p ∈ cr,
          ((2 - P.layerWeight A u p : ℕ) : ℤ) :=
    Carrier.four_mul_eulerChar_blow hnu
  have h1 := h.sum_layerWeight fun p => p.1 ∈ C.edgeReps
  have h2 := h.sum_layerWeight fun p => C.kind p.1 ≠ .glued
  have h3 := h.sum_layerWeight fun p => p ∈ cr
  have h4 := h.sum_layerWeight fun _ => True
  simp only [true_and, Finset.filter_true] at h4
  have r4 : ∀ Q : Point P.count → Prop,
      Nat.card {p // C.kind p.1 ≠ .glued ∧ Q p} = Nat.card {p // lk p ∧ Q p} := fun Q =>
    Nat.card_congr (Equiv.subtypeEquivRight fun p => and_congr_left' (hlake p))
  rw [r4, r4] at h2
  -- the disc
  have hD : (Nat.card (Gaps.Classes P.flipPoint h.disc.gluePerm A) : ℤ) -
      Nat.card (Gaps.Classes P.arc h.disc.gluePerm A) +
        Nat.card (Gaps.Classes P.arc P.flipPoint A) = 1 := h.disc.pieceEuler_eq
  -- the component
  have hχ := h.eulerChar_component_eq hconn hx
  -- the parts
  have r0 : Nat.card {p // X p} = n A + n u := by
    have := h.card_or fun _ => True
    simpa only [n, true_and] using this
  have r1 : n (fun p => (rp p ∧ ¬ pd p) ∧ X p) = n (fun p => (rp p ∧ ¬ pd p) ∧ A p) +
      n fun p => (rp p ∧ ¬ pd p) ∧ u p := h.card_or _
  have r2 : n (fun p => cv p ∧ X p) = n (fun p => cv p ∧ A p) + n fun p => cv p ∧ u p :=
    h.card_or _
  have r3 : n (fun p => (lk p ∧ ¬ P.IsFolded s A I p) ∧ X p) =
      n (fun p => (lk p ∧ ¬ P.IsFolded s A I p) ∧ A p) +
        n fun p => (lk p ∧ ¬ P.IsFolded s A I p) ∧ u p := h.card_or _
  have split : ∀ Q R T : Point P.count → Prop, n (fun p => Q p ∧ R p) =
      n (fun p => (Q p ∧ T p) ∧ R p) + n fun p => (Q p ∧ ¬ T p) ∧ R p := fun Q R T => by
    simp only [n]
    rw [natCard_subtype_eq_add _ T]
    exact congrArg₂ (· + ·) (Nat.card_congr (Equiv.subtypeEquivRight fun _ => and_right_comm))
      (Nat.card_congr (Equiv.subtypeEquivRight fun _ => and_right_comm))
  have p1 : n (fun p => (rp p ∧ pd p) ∧ u p) = n fun p => (rp p ∧ pd p) ∧ A p :=
    h.card_paired_eq (fun p e => e.2) fun p => by
      show rp (h.pairPerm p) ∧ pd (h.pairPerm p) ↔ _
      simp only [rp, h.fst_pairPerm, pd, isPaired_congr (h.upperGap_pairPerm p)]
  have p2 : n (fun p => (lk p ∧ P.IsFolded s A I p) ∧ u p) =
      n fun p => (lk p ∧ P.IsFolded s A I p) ∧ A p :=
    h.card_paired_eq (fun p e => e.2.isPaired) fun p => by
      show lk (h.pairPerm p) ∧ P.IsFolded s A I (h.pairPerm p) ↔ _
      simp only [lk, h.fst_pairPerm, isFolded_congr (h.upperGap_pairPerm p)]
  have p3 : n (fun p => (lk p ∧ ¬ P.IsFolded s A I p) ∧ A p) = n fun p => (lk p ∧ I p) ∧ A p :=
    Nat.card_congr (Equiv.subtypeEquivRight fun p =>
      ⟨fun e => ⟨⟨e.1.1, IsCutBandDisc.side_of_not_isFolded e.2 e.1.2⟩, e.2⟩,
        fun e => ⟨⟨e.1.1, fun e' =>
          h.disc.not_side_of_isFolded h.coorientation e.2 e' e.1.2⟩, e.2⟩⟩)
  have s1 := split rp A pd
  have s2 := split rp u pd
  have s3 := split lk A (P.IsFolded s A I)
  have s4 := split lk u (P.IsFolded s A I)
  have hrim := h.two_mul_card_rim
  rw [hχ]
  simp only [n, X, rp, cv, pd, lk] at *
  omega

end IsFacingSheet

end Pattern

end PatternedComplex

end NormalSurfaces.Knottedness
