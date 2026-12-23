/-
What a band in a lake does to curves, components and cost.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Components
import Canon.Lemmas.NormalSurfaces.Knottedness.CurveBand
import Canon.Lemmas.NormalSurfaces.Knottedness.LakeOnce
import Canon.Lemmas.NormalSurfaces.Knottedness.OneCrossing

/-!
# Bands that split curves

A band in a lake along one curve, crossed oppositely at the two points, saves four when it keeps
their component whole. Else that component is cut in two and the others stay. A part of a good
stage on a marked edge costs two at least.

## Main results

* `PatternedComplex.Pattern.cost_band_add_four_le`.
* `PatternedComplex.Pattern.joined_band_of_not`.
* `PatternedComplex.IsGoodStage.two_le_cost`, `PatternedComplex.IsGoodStage.two_mul_le_cost`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles FlagSurface FlagMove

variable {C : PatternedComplex}

namespace Pattern

variable {P : C.Pattern} {p q : Point P.count}

/-- The points joined by arcs, edges and gluing. -/
abbrev Joined (P : C.Pattern) : Setoid (Point P.count) :=
  flagSetoid P.arc P.flipPoint P.gluePoint

/-- Points on one curve are joined. -/
theorem SameCurve.joined {x y : Point P.count} (h : P.SameCurve x y) : P.Joined x y :=
  flagSetoid_of_sameCurve h

/-- The arcs after a band in a lake. -/
theorem band_arc_apply (h : P.IsBandable p q) (hp : C.kind p.1 ≠ .glued) :
    (band h).arc p = q ∧ (band h).arc q = p ∧ (band h).arc (P.arc p) = P.arc q ∧
      (band h).arc (P.arc q) = P.arc p ∧
      ∀ x, x ≠ p → x ≠ P.arc p → x ≠ q → x ≠ P.arc q → (band h).arc x = P.arc x := by
  rw [show (band h).arc = repair P.arc p q from band_eq_repair_of_lake h hp]
  obtain ⟨v₁, v₂, v₃, v₄⟩ := repair_apply P.arc_arc P.arc_ne h.facing.ne
  exact ⟨v₁, v₂, v₃, v₄, fun x a b c e => repair_of_ne P.arc_arc a b c e⟩

/-- Outside the region of a band the arcs are kept. -/
theorem band_arc_of_not_sameRegion (h : P.IsBandable p q) (hp : C.kind p.1 ≠ .glued)
    {x : Point P.count} (hx : ¬ C.SameRegion p.1 x.1) : (band h).arc x = P.arc x :=
  (band_arc_apply h hp).2.2.2.2 x (fun e => hx (e ▸ Perm.SameCycle.refl _ _))
    (fun e => hx (e ▸ P.sameRegion_arc p)) (fun e => hx (e ▸ h.facing.sameRegion))
    fun e => hx (e ▸ h.facing.sameRegion.trans (P.sameRegion_arc q))

/-- Facing depends on the arcs of its region only. -/
theorem facing_congr {a b : Perm (Point P.count)} {u v : Point P.count} (hf : Facing a u v)
    (hab : ∀ x, C.SameRegion u.1 x.1 → b x = a x) : Facing b u v := by
  have hu := hab u (Perm.SameCycle.refl _ _)
  have hv := hab v hf.sameRegion
  refine ⟨hf.sameRegion, hf.ne, by rw [hu]; exact hf.arc_ne, fun r r₁ r₂ r₃ r₄ => ?_,
    by rw [hu, hv]; exact hf.side⟩
  by_cases hr : C.SameRegion u.1 r.1
  · rw [hab r hr]
    exact hf.sep r r₁ (hu ▸ r₂) r₃ (hv ▸ r₄)
  · exact iff_of_false (fun e => hr e.sameRegion.symm)
      fun e => hr (hf.sameRegion.trans e.sameRegion.symm)

/-- A band keeps facing points of another region bandable. -/
theorem IsBandable.band (h : P.IsBandable p q) (hp : C.kind p.1 ≠ .glued)
    {u v : Point P.count} (hu : C.kind u.1 ≠ .glued) (hf : Facing P.arc u v)
    (hne : ¬ C.SameRegion p.1 u.1) : (Pattern.band h).IsBandable u v :=
  ⟨facing_congr hf fun _ hx =>
    band_arc_of_not_sameRegion h hp fun e => hne (e.trans hx.symm), fun e => absurd e hu⟩

/-- A band keeps the signed numbers. -/
theorem signedCount_band (h : P.IsBandable p q) (s : Point P.count → Bool) :
    (band h).signedCount s = P.signedCount s :=
  funext fun d => show ∑ i, sideSign (s ⟨d, i⟩) = _ from rfl

/-- Joined points stay joined once the two halves of a band are. -/
theorem joined_le_band (h : P.IsBandable p q) (hp : C.kind p.1 ≠ .glued)
    (hj : (band h).Joined p (P.arc p)) : P.Joined ≤ (band h).Joined :=
  flagSetoid_le (rel_repair_of_rel P.arc_arc P.arc_ne h.facing.ne (fun x =>
      band_eq_repair_of_lake h hp ▸ flagSetoid_apply₀ (band h).arc _ _ x) hj)
    (flagSetoid_apply₁ _ _ _) (flagSetoid_apply₂ _ _ _)

/-- An equivalence holding along the old arcs and across a band holds along the new arcs. -/
theorem step_of_band (h : P.IsBandable p q) (hp : C.kind p.1 ≠ .glued)
    {r : Setoid (Point P.count)} (ha : ∀ x, r x (P.arc x)) (hpq : r p q) (x : Point P.count) :
    r x ((band h).arc x) := by
  obtain ⟨v₁, v₂, v₃, v₄, v₅⟩ := band_arc_apply h hp
  have hpq' : r (P.arc p) (P.arc q) :=
    Setoid.trans' _ (Setoid.symm' _ (ha p)) (Setoid.trans' _ hpq (ha q))
  by_cases c₁ : x = p
  · rw [c₁, v₁]; exact hpq
  by_cases c₂ : x = P.arc p
  · rw [c₂, v₃]; exact hpq'
  by_cases c₃ : x = q
  · rw [c₃, v₂]; exact Setoid.symm' _ hpq
  by_cases c₄ : x = P.arc q
  · rw [c₄, v₄]; exact Setoid.symm' _ hpq'
  rw [v₅ x c₁ c₂ c₃ c₄]
  exact ha x

/-- A band within a component joins no two. -/
theorem band_joined_le (h : P.IsBandable p q) (hp : C.kind p.1 ≠ .glued)
    (hsame : P.Joined p q) : (band h).Joined ≤ P.Joined :=
  flagSetoid_le (step_of_band h hp (flagSetoid_apply₀ _ _ _) hsame) (flagSetoid_apply₁ P.arc _ _)
    (flagSetoid_apply₂ P.arc _ _)

/-- **A component is covered by the two halves of a band.** -/
theorem joined_band_or (h : P.IsBandable p q) (hp : C.kind p.1 ≠ .glued) {x : Point P.count}
    (hx : P.Joined p x) : (band h).Joined p x ∨ (band h).Joined (P.arc p) x :=
  (flagSetoid_band_cases h hp hx).elim Or.inl And.right

/-- A component without the points of a band stays one. -/
theorem joined_band_of_not (h : P.IsBandable p q) (hp : C.kind p.1 ≠ .glued)
    {a x : Point P.count} (hx : P.Joined a x) (h₀ : ¬ (band h).Joined a p)
    (h₁ : ¬ (band h).Joined a (P.arc p)) : (band h).Joined a x :=
  (flagSetoid_band_cases h hp hx).resolve_right fun e => e.1.elim
    (fun e => h₀ (Setoid.symm' _ e)) fun e => h₁ (Setoid.symm' _ e)

/-- The cost by the components of the double. -/
theorem cost_eq_components (P : C.Pattern) : P.cost = P.crossings +
    4 * Nat.card (Quotient (flagSetoid (doublePerm P.arc) (doublePerm P.flipPoint)
      (doubleSwap P.gluePoint P.gluePoint_gluePoint))) - 4 * P.eulerChar := by
  have hχ : P.eulerChar = FlagSurface.eulerChar P.arc P.flipPoint P.gluePoint := rfl
  rw [cost, doubleDefect, FlagMove.defect, P.isBorderedSurface.eulerChar_double, hχ]
  ring

/-- Joined points are joined on each sheet of the double. -/
theorem joined_double {x y : Point P.count} (h : P.Joined x y) (i : Bool) :
    flagSetoid (doublePerm P.arc) (doublePerm P.flipPoint)
      (doubleSwap P.gluePoint P.gluePoint_gluePoint) (x, i) (y, i) := by
  have hle : P.Joined ≤ (flagSetoid (doublePerm P.arc) (doublePerm P.flipPoint)
      (doubleSwap P.gluePoint P.gluePoint_gluePoint)).comap fun z => (z, i) := by
    refine flagSetoid_le (fun z => flagSetoid_apply₀ _ _ _ (z, i))
      (fun z => flagSetoid_apply₁ _ _ _ (z, i)) fun z => ?_
    rw [Setoid.comap_rel]
    by_cases hz : P.gluePoint z = z
    · rw [hz]
    · have := flagSetoid_apply₂ (doublePerm P.arc) (doublePerm P.flipPoint)
        (doubleSwap P.gluePoint P.gluePoint_gluePoint) (z, i)
      rwa [doubleSwap_apply, if_neg hz] at this
  exact hle h

/-- **A band along one curve that keeps a component saves four.** -/
theorem cost_band_add_four_le {s : Point P.count → Bool} (hs : P.IsCoorientation s)
    (h : P.IsBandable p q) (hp : C.kind p.1 ≠ .glued) (hsame : P.SameCurve p q)
    (hpq : s p ≠ s q) (hj : (band h).Joined p (P.arc p)) :
    (band h).cost + 4 ≤ P.cost := by
  rw [cost_eq_components, cost_eq_components, eulerChar_band hs h hp hsame hpq]
  have hN : Nat.card (Quotient (flagSetoid (doublePerm (band h).arc)
        (doublePerm (band h).flipPoint) (doubleSwap (band h).gluePoint
          (band h).gluePoint_gluePoint))) ≤
      Nat.card (Quotient (flagSetoid (doublePerm P.arc) (doublePerm P.flipPoint)
        (doubleSwap P.gluePoint P.gluePoint_gluePoint))) := Setoid.card_quotient_le_of_le
    (flagSetoid_le (r := flagSetoid (doublePerm (band h).arc) (doublePerm (band h).flipPoint)
        (doubleSwap (band h).gluePoint (band h).gluePoint_gluePoint))
      (fun u => show flagSetoid _ _ _ (u.1, u.2) (doublePerm P.arc (u.1, u.2)) from
        joined_double (P := band h)
          (joined_le_band h hp hj (flagSetoid_apply₀ P.arc P.flipPoint P.gluePoint u.1)) u.2)
      (flagSetoid_apply₁ _ (doublePerm P.flipPoint) _)
      (flagSetoid_apply₂ _ _ (doubleSwap P.gluePoint P.gluePoint_gluePoint)))
  have : (band h).crossings = P.crossings := rfl
  omega

/-- Joined points are those linked by arcs, edges and gluing. -/
theorem joined_iff {x y : Point P.count} : P.Joined x y ↔
    Relation.EqvGen (fun x y => y = P.arc x ∨ y = P.flipPoint x ∨ y = P.gluePoint x) x y := by
  refine ⟨fun e => flagSetoid_le (r := Relation.EqvGen.setoid fun x y : Point P.count =>
      y = P.arc x ∨ y = P.flipPoint x ∨ y = P.gluePoint x)
    (fun _ => Relation.EqvGen.rel _ _ (Or.inl rfl))
    (fun _ => Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl)))
    (fun _ => Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl))) e, fun e => ?_⟩
  induction e with
  | rel u v huv =>
    rcases huv with rfl | rfl | rfl
    exacts [flagSetoid_apply₀ _ _ _ u, flagSetoid_apply₁ _ _ _ u, flagSetoid_apply₂ _ _ _ u]
  | refl => exact Setoid.refl' _ _
  | symm _ _ _ ih => exact Setoid.symm' _ ih
  | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'

/-- The points joined to one point make a part. -/
theorem isPartition_joined (a : Point P.count) : P.IsPartition (P.Joined a) := by
  rw [show P.Joined a = _ from funext fun x => propext joined_iff]
  exact isPartition_component a

/-- Points joined in a part are joined. -/
theorem joined_oldPoint {keep : Point P.count → Prop} (hK : P.IsPartition keep)
    {x y : Point (part hK).count} (h : (part hK).Joined x y) :
    P.Joined (oldPoint keep x) (oldPoint keep y) := by
  have hle : (part hK).Joined ≤ P.Joined.comap (oldPoint keep) := by
    refine flagSetoid_le (fun z => ?_) (fun z => ?_) fun z => ?_
    · show P.Joined (oldPoint keep z) (oldPoint keep ((part hK).arc z))
      exact (oldPoint_partArc hK z).symm ▸ flagSetoid_apply₀ _ _ _ _
    · show P.Joined (oldPoint keep z) (oldPoint keep ((part hK).flipPoint z))
      exact (oldPoint_flipPoint hK z).symm ▸ flagSetoid_apply₁ _ _ _ _
    · show P.Joined (oldPoint keep z) (oldPoint keep ((part hK).gluePoint z))
      exact (oldPoint_gluePoint hK z).symm ▸ flagSetoid_apply₂ _ _ _ _
  exact hle h

/-- The points of a part are as many as the kept ones. -/
theorem card_kept {keep : Point P.count → Prop} [DecidablePred keep] (h : P.IsPartition keep) :
    ∑ d, (part h).count d = (Finset.univ.filter keep).card := by
  classical
  have := Fintype.card_congr (partEquiv keep)
  rw [Fintype.card_sigma, Fintype.card_subtype] at this
  simp only [Fintype.card_fin] at this
  convert this
  rfl

end Pattern

/-- **A surface on a marked edge of a good stage costs two at least.** -/
theorem IsGoodStage.two_le_cost (hG : C.IsGoodStage) (Q : C.Pattern) (x : Point Q.count)
    (hm : C.mark x.1 = true) (hk : C.kind x.1 = .lake) : 2 ≤ Q.cost := by
  have hK := Pattern.isPartition_component (P := Q) x
  obtain ⟨u, hu⟩ := Pattern.exists_oldPoint _ (show (fun y => Relation.EqvGen
    (fun x y => y = Q.arc x ∨ y = Q.flipPoint x ∨ y = Q.gluePoint x) x y) x from .refl x)
  set R := Pattern.part hK
  have hu₁ : u.1 = x.1 := congrArg Sigma.fst hu
  have hQ : Q.cost = R.cost + (Pattern.part hK.compl).cost := Pattern.cost_eq_add hK
  have := (Pattern.part hK.compl).cost_nonneg
  have hcr : 1 ≤ R.crossings := by
    have e := R.two_mul_crossings
    have h₁ : R.count u.1 ≤ ∑ d with C.mark d ∧ C.kind d = .lake, R.count d :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hu₁ ▸ hm, hu₁ ▸ hk⟩)
    have h₂ := u.2.2
    change u.2.1 < R.count u.1 at h₂
    omega
  by_contra hlt
  have hc : R.IsConnected := Pattern.isConnected_component x
  have hu' : C.kind u.1 = .lake := hu₁ ▸ hk
  have e := Pattern.cost_eq_of_isConnected hc (p := u) (by rw [hu']; decide)
  have := R.doubleDefect_nonneg
  have hdef : R.cost = R.crossings + 2 * R.doubleDefect := rfl
  exact hG.crossings_ne_one (P := R) ⟨hc, by omega, u, hu'⟩ (by omega)

open Classical in
/-- **Two components on edges of a good stage cost twice their marks.** -/
theorem IsGoodStage.two_mul_le_cost (hG : C.IsGoodStage) (Q : C.Pattern) {x y : Point Q.count}
    (hx : C.kind x.1 = .lake) (hy : C.kind y.1 = .lake) (hne : ¬ Q.Joined x y) :
    2 * (if C.mark x.1 then 1 else 0) + 2 * (if C.mark y.1 then 1 else 0) ≤ Q.cost := by
  have hK := Pattern.isPartition_component (P := Q) x
  obtain ⟨u, hu⟩ := Pattern.exists_oldPoint _ (show (fun z => Relation.EqvGen
    (fun x y => y = Q.arc x ∨ y = Q.flipPoint x ∨ y = Q.gluePoint x) x z) x from .refl x)
  obtain ⟨v, hv⟩ := Pattern.exists_oldPoint (fun z => ¬ Relation.EqvGen
    (fun x y => y = Q.arc x ∨ y = Q.flipPoint x ∨ y = Q.gluePoint x) x z) (p := y)
      fun e => hne (Pattern.joined_iff.2 e)
  have hu₁ : u.1 = x.1 := congrArg Sigma.fst hu
  have hv₁ : v.1 = y.1 := congrArg Sigma.fst hv
  have e := Pattern.cost_eq_add hK
  have h₁ := (Pattern.part hK).cost_nonneg
  have h₂ := (Pattern.part hK.compl).cost_nonneg
  by_cases mx : C.mark x.1 = true <;> by_cases my : C.mark y.1 = true
  all_goals simp only [mx, my, if_true, Bool.false_eq_true, if_false]
  · have := hG.two_le_cost (Pattern.part hK) u (hu₁ ▸ mx) (hu₁ ▸ hx)
    have := hG.two_le_cost (Pattern.part hK.compl) v (hv₁ ▸ my) (hv₁ ▸ hy)
    omega
  · have := hG.two_le_cost (Pattern.part hK) u (hu₁ ▸ mx) (hu₁ ▸ hx)
    omega
  · have := hG.two_le_cost (Pattern.part hK.compl) v (hv₁ ▸ my) (hv₁ ▸ hy)
    omega
  · omega

end NormalSurfaces.Knottedness.PatternedComplex
