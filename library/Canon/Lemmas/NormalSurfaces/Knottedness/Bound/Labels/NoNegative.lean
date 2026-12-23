/-
Named components of negative linear cost give signed faces.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Competitor
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Labels.FaceBand
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Labels.FaceMap
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Labels.FlowFace
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Labels.NamedPoints

/-!
# Named components of negative linear cost

The named points of a labelling, each counted once, are a pattern. Glued in it, the named point
at one position meets the named point at the opposite position, which lies a number of places
below or above the point that faces the first one in the surface. These shifts, signed by the
crossings, are a flow on that pattern with the same zeros as the upper flow where they are
negative and as the lower flow where they are positive. A component of negative linear cost is a
disc crossing at most three marks, or has none of them, so it has a signed face, which is one of
the surface.

## Main results

* `PatternedComplex.Pattern.arc_index_add_eq`: the ends of the arcs between two darts.
* `PatternedComplex.Pattern.IsLabelling.exists_isLabelFace_of_linearCost_neg`.

This file contains auxiliary lemmas only.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles FlagSurface

variable {C : PatternedComplex} {P : C.Pattern} {s ℓ : Point P.count → Bool}

/-- Between two darts the positions of both ends of a later arc add up to no more. -/
private theorem index_add_le (hA : IsArcSystem P.arc) {d : Fin C.size} :
    ∀ (n : ℕ) (i j : Fin (P.count d)), j.1 = i.1 + n → (P.arc ⟨d, i⟩).1 = (P.arc ⟨d, j⟩).1 →
      (P.arc ⟨d, j⟩).2.1 + j.1 ≤ (P.arc ⟨d, i⟩).2.1 + i.1 := by
  intro n
  induction n with
  | zero =>
    intro i j h _
    rw [show j = i from Fin.ext h]
  | succ n ih =>
    intro i j h he
    let k : Fin (P.count d) := ⟨i.1 + n, by omega⟩
    have h₁ := hA.antitone_dartDist d (show i ≤ k from Fin.le_def.2 (Nat.le_add_right _ _))
    have h₂ := hA.antitone_dartDist d
      (show k ≤ j from Fin.le_def.2 (by simp only [k]; omega))
    simp only at h₁ h₂
    have hdd : dartDist d (P.arc ⟨d, k⟩).1 = dartDist d (P.arc ⟨d, i⟩).1 := by
      rw [← he] at h₂
      omega
    have hk : (P.arc ⟨d, k⟩).1 = (P.arc ⟨d, i⟩).1 := by
      rw [← (dartDist_spec (hA.sameRegion ⟨d, k⟩)).2, ← (dartDist_spec (hA.sameRegion ⟨d, i⟩)).2]
      exact congrArg (fun m => C.next^[m] d) hdd
    have hlt := hA.index_lt (show k < j from Fin.lt_def.2 (by simp only [k]; omega))
      (hk.trans he)
    have := ih i k rfl hk.symm
    simp only [k] at hlt this ⊢
    omega

/-- **Between two darts the positions of the two ends of the arcs add up to one number.** -/
theorem arc_index_add_eq (hA : IsArcSystem P.arc) {x y : Point P.count} (h : x.1 = y.1)
    (he : (P.arc x).1 = (P.arc y).1) :
    (P.arc x).2.1 + x.2.1 = (P.arc y).2.1 + y.2.1 := by
  have key : ∀ {x y : Point P.count}, x.1 = y.1 → (P.arc x).1 = (P.arc y).1 →
      x.2.1 ≤ y.2.1 → (P.arc y).2.1 + y.2.1 ≤ (P.arc x).2.1 + x.2.1 := by
    rintro ⟨d, i⟩ ⟨e, j⟩ h he hle
    obtain rfl : d = e := h
    exact index_add_le hA (j.1 - i.1) i j (by simp only at hle; omega) he
  have back : ∀ {x y : Point P.count}, x.1 = y.1 → (P.arc x).1 = (P.arc y).1 →
      x.2.1 ≤ y.2.1 → (P.arc x).2.1 + x.2.1 = (P.arc y).2.1 + y.2.1 := by
    intro x y h he hle
    have h₁ := key h he hle
    have h₂ := key he.symm (by rw [hA.arc_arc, hA.arc_arc]; exact h.symm) (by omega)
    rw [hA.arc_arc, hA.arc_arc] at h₂
    omega
  rcases le_total x.2.1 y.2.1 with hle | hle
  · exact back h he hle
  · exact (back h.symm he.symm hle).symm

/-- Of two named points that the named numbers pair, one in place of the facing point, the shift
is seen by the upper or the lower flow. -/
private theorem flows_of_pair {p v : Point P.count}
    (hk : C.kind p.1 = .glued) (hp : ℓ p = true) (hv : ℓ v = true) (hd : v.1 = C.glue p.1)
    (hsum : P.copiesBelow (P.labelWeight ℓ) (P.gapBefore p) +
      P.copiesBelow (P.labelWeight ℓ) (P.gapBefore v) + 1 = P.copiesOn (P.labelWeight ℓ) p.1) :
    let c := sideSign (s p) * ((v.2.1 : ℤ) - (P.gluePoint p).2.1)
    (c < 0 → 1 ≤ P.labelFlow s ℓ p) ∧ (0 < c → 1 ≤ P.labelFlow (fun q => !s q) ℓ p) ∧
      (c = 0 → v = P.gluePoint p ∧ P.labelFlow s ℓ p = 0 ∧
        P.labelFlow (fun q => !s q) ℓ p = 0) := by
  intro c
  have hwp : (P.labelWeight ℓ p : ℤ) = 1 := by simp [labelWeight, hp]
  have hwv : (P.labelWeight ℓ v : ℤ) = 1 := by simp [labelWeight, hv]
  have h₁ := copiesBelow_place (P := P) (P.labelWeight ℓ) p
  have h₂ := copiesBelow_place (P := P) (P.labelWeight ℓ) v
  have hg : v.1 = (P.gluePoint p).1 := hd.trans (P.fst_gluePoint p).symm
  have hlt : v.2.1 < (P.gluePoint p).2.1 →
      P.copiesBelow (P.labelWeight ℓ) v.place ≤
        P.copiesBelow (P.labelWeight ℓ) (P.gapBefore (P.gluePoint p)) := fun h =>
    copiesBelow_le _ hg
      (by simp only [Point.place, gapBefore, Fin.val_succ, Fin.val_castSucc]; omega)
  have hgt : (P.gluePoint p).2.1 < v.2.1 →
      P.copiesBelow (P.labelWeight ℓ) (P.gluePoint p).place ≤
        P.copiesBelow (P.labelWeight ℓ) (P.gapBefore v) := fun h =>
    copiesBelow_le _ hg.symm
      (by simp only [Point.place, gapBefore, Fin.val_succ, Fin.val_castSucc]; omega)
  have heq : v.2.1 = (P.gluePoint p).2.1 → v = P.gluePoint p := Point.ext_val hg
  have hflows : P.labelFlow s ℓ p = sideSign (s p) * P.labelDefect ℓ (P.upperGap s p) ∧
      P.labelFlow (fun q => !s q) ℓ p =
        sideSign (!s p) * P.labelDefect ℓ (P.upperGap (fun q => !s q) p) :=
    ⟨if_pos hk, if_pos hk⟩
  simp only [c]
  cases hsp : s p
  · have hu := upperGap_of_down hsp
    have hl : P.upperGap (fun q => !s q) p = p.place := upperGap_of_up (by simp [hsp])
    simp only [hflows.1, hflows.2, hu, hl, hsp, Bool.not_false, sideSign, labelDefect,
      P.glueGap_gapBefore hk, glueGap_place hk, Bool.false_eq_true, if_false, if_true]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have := hgt (by omega)
      simp only [gapBefore, Point.place] at *
      omega
    · have := hlt (by omega)
      simp only [gapBefore, Point.place] at *
      omega
    · have e := heq (by omega)
      subst e
      simp only [gapBefore, Point.place, true_and] at *
      omega
  · have hu := upperGap_of_up hsp
    have hl : P.upperGap (fun q => !s q) p = P.gapBefore p :=
      upperGap_of_down (by simp [hsp])
    simp only [hflows.1, hflows.2, hu, hl, hsp, Bool.not_true, sideSign, labelDefect,
      P.glueGap_gapBefore hk, glueGap_place hk, Bool.false_eq_true, if_false, if_true]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have := hlt (by omega)
      simp only [gapBefore, Point.place] at *
      omega
    · have := hgt (by omega)
      simp only [gapBefore, Point.place] at *
      omega
    · have e := heq (by omega)
      subst e
      simp only [gapBefore, Point.place, true_and] at *
      omega

/-- The marked points on the boundary are no more than the crossings. -/
private theorem card_marked_boundary_le (Q : C.Pattern) :
    Nat.card {v : Quotient (circleSetoid Q.flipPoint Q.gluePoint) //
      ∃ x, Quotient.mk _ x = v ∧ Q.gluePoint x = x ∧ C.mark x.1 = true} ≤ Q.crossings := by
  classical
  have hmark : circleSetoid Q.flipPoint Q.gluePoint ≤ Setoid.ker fun q => C.mark q.1 :=
    circleSetoid_le (fun x => Setoid.ker_def.2 (by rw [Q.fst_flipPoint, C.mark_flip]))
      fun x => Setoid.ker_def.2 (by rw [Q.fst_gluePoint, C.mark_glue])
  have hlake : ∀ x : Point Q.count, Q.gluePoint x = x → C.mark x.1 = true →
      C.kind x.1 = .lake := fun x hx hm => by
    have h₁ : C.kind x.1 ≠ .glued := fun hk => (C.glue_ne_iff x.1).2 hk
      ((Q.fst_gluePoint x).symm.trans (congrArg Sigma.fst hx))
    have h₂ := C.kind_ne_cap_of_mark _ hm
    cases hc : C.kind x.1 <;> simp_all
  have key : ∀ v : {v : Quotient (circleSetoid Q.flipPoint Q.gluePoint) //
      ∃ x, Quotient.mk _ x = v ∧ Q.gluePoint x = x ∧ C.mark x.1 = true},
      ∃ f : Bool → {x : Point Q.count // C.mark x.1 = true ∧ C.kind x.1 = .lake},
        Function.Injective f ∧ ∀ b, Quotient.mk _ (f b).1 = v.1 := by
    rintro ⟨v, x, rfl, hx, hm⟩
    obtain ⟨y, ⟨hyx, hy, hxy⟩, -⟩ := existsUnique_other_fixed Q.isBorderedSurface.invol₁
      Q.isBorderedSurface.ne₁ Q.isBorderedSurface.invol₂ hx
    have hmy : C.mark y.1 = true := (Setoid.ker_def.1 (hmark hxy)).symm.trans hm
    refine ⟨fun b => if b then ⟨y, hmy, hlake y hy hmy⟩ else ⟨x, hm, hlake x hx hm⟩, ?_, ?_⟩
    · rintro (_ | _) (_ | _) e <;> simp only [Bool.false_eq_true, if_false, if_true,
        Subtype.mk.injEq] at e ⊢
      · exact absurd e.symm hyx
      · exact absurd e hyx
    · rintro (_ | _)
      · rfl
      · exact Quotient.sound (Setoid.symm' _ hxy)
  choose f hf hfv using key
  have h := Nat.card_le_card_of_injective (fun vb : _ × Bool => f vb.1 vb.2) fun a b e => by
    obtain ⟨v, i⟩ := a
    obtain ⟨u, j⟩ := b
    obtain rfl : v = u := Subtype.ext (((hfv v i).symm.trans
      (congrArg (Quotient.mk _ ∘ Subtype.val) e)).trans (hfv u j))
    exact congrArg (Prod.mk v) (hf v e)
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at h
  have hcard : Nat.card {x : Point Q.count // C.mark x.1 = true ∧ C.kind x.1 = .lake} =
      ∑ d with C.mark d ∧ C.kind d = .lake, Q.count d := by
    rw [Nat.card_congr (Equiv.subtypeSigmaEquiv (fun d => Fin (Q.count d))
      fun d => C.mark d = true ∧ C.kind d = .lake), Nat.card_sigma]
    rw [Finset.sum_subtype (F := inferInstance)
      (p := fun d => C.mark d = true ∧ C.kind d = .lake) _ (by simp)]
    simp
  rw [hcard, ← two_mul_crossings] at h
  omega

/-- Points of a pattern closed under the steps of a connected one are all of them, and the linear
cost is the same. -/
private theorem linearCost_eq_of_injective {Q : C.Pattern} (hconn : P.IsConnected)
    {j : Point Q.count → Point P.count} (hj : Function.Injective j) (hfst : ∀ q, (j q).1 = q.1)
    (ha : ∀ q, j (Q.arc q) = P.arc (j q)) (hf : ∀ q, j (Q.flipPoint q) = P.flipPoint (j q))
    (hg : ∀ q, j (Q.gluePoint q) = P.gluePoint (j q)) (q₀ : Point Q.count) :
    P.linearCost = Q.linearCost := by
  have hsurj : Function.Surjective j := fun p => by
    suffices ∀ x y : Point P.count, Relation.EqvGen
        (fun x y => y = P.arc x ∨ y = P.flipPoint x ∨ y = P.gluePoint x) x y →
        ((∃ q, j q = x) ↔ ∃ q, j q = y) from (this _ _ (hconn (j q₀) p)).1 ⟨q₀, rfl⟩
    intro x y hxy
    induction hxy with
    | rel x y e =>
      rcases e with rfl | rfl | rfl
      · exact ⟨fun ⟨q, hq⟩ => ⟨Q.arc q, by rw [ha, hq]⟩,
          fun ⟨q, hq⟩ => ⟨Q.arc q, by rw [ha, hq, P.arc_arc]⟩⟩
      · exact ⟨fun ⟨q, hq⟩ => ⟨Q.flipPoint q, by rw [hf, hq]⟩,
          fun ⟨q, hq⟩ => ⟨Q.flipPoint q, by rw [hf, hq, P.flipPoint_flipPoint]⟩⟩
      · exact ⟨fun ⟨q, hq⟩ => ⟨Q.gluePoint q, by rw [hg, hq]⟩,
          fun ⟨q, hq⟩ => ⟨Q.gluePoint q, by rw [hg, hq, P.gluePoint_gluePoint]⟩⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact (linearCost_congr (P := Q) (Equiv.ofBijective j ⟨hj, hsurj⟩) hfst ha hf hg).symm

/-- The level of a point: minus its place at one side, its place less the last at the other. -/
private def sideLevel (P : C.Pattern) (s : Point P.count → Bool) (r : Point P.count) : ℤ :=
  if s r then -(r.2.1 : ℤ) else (r.2.1 : ℤ) - ((P.count r.1 : ℤ) - 1)

/-- The level is kept by flips. -/
private theorem sideLevel_flipPoint (hs : P.IsCoorientation s) (r : Point P.count) :
    sideLevel P s (P.flipPoint r) = sideLevel P s r := by
  have hv := P.val_flipPoint r
  have hn : P.count (P.flipPoint r).1 = P.count r.1 := by rw [fst_flipPoint, P.count_flip]
  have hlt := r.2.2
  simp only [sideLevel, hs.flip, hn, hv]
  cases s r <;> simp <;> omega

section Named

variable {hA : IsArcSystem P.arc} (hℓ : (P.selfCarrier hA).SolvesMatching (P.labelWeight ℓ))
  (hσ : (Carrier.blow hℓ).IsCoorientation
    ((fun a => s a.1) ∘ ((P.selfCarrier hA).copyPoint (P.labelWeight ℓ)).symm))

/-- The shift at a named point: the change of the level from it to the named point it is glued
to. -/
private def namedShift (s : Point P.count → Bool) (u : Point (Carrier.blow hℓ).count) : ℤ :=
  sideLevel P s (namedPoint hℓ ((Carrier.blow hℓ).gluePoint u)) - sideLevel P s (namedPoint hℓ u)

include hσ

/-- The shift is the signed distance to the point that faces in the surface. -/
private theorem namedShift_eq {u : Point (Carrier.blow hℓ).count} (hu : C.kind u.1 = .glued) :
    namedShift hℓ s u = sideSign (s (namedPoint hℓ u)) *
      (((namedPoint hℓ ((Carrier.blow hℓ).gluePoint u)).2.1 : ℤ) -
        (P.gluePoint (namedPoint hℓ u)).2.1) := by
  have hku : C.kind (namedPoint hℓ u).1 = .glued := by rw [fst_namedPoint]; exact hu
  have hn : P.count (namedPoint hℓ ((Carrier.blow hℓ).gluePoint u)).1 =
      P.count (namedPoint hℓ u).1 := by
    rw [fst_namedPoint, fst_namedPoint, fst_gluePoint, P.count_glue]
  have hsv : s (namedPoint hℓ ((Carrier.blow hℓ).gluePoint u)) = !s (namedPoint hℓ u) :=
    hσ.glue u hu
  have hg := P.val_gluePoint hku
  have hlt := (namedPoint hℓ u).2.2
  simp only [namedShift, sideLevel, hsv, hn, hg]
  cases s (namedPoint hℓ u) <;> simp [sideSign] <;> omega

/-- The shift has the zeros of the flows of the surface, by its sign. -/
private theorem labelFlow_of_namedShift (u : Point (Carrier.blow hℓ).count) :
    (namedShift hℓ s u < 0 → 1 ≤ P.labelFlow s ℓ (namedPoint hℓ u)) ∧
      (0 < namedShift hℓ s u → 1 ≤ P.labelFlow (fun q => !s q) ℓ (namedPoint hℓ u)) ∧
      (namedShift hℓ s u = 0 →
        namedPoint hℓ ((Carrier.blow hℓ).gluePoint u) = P.gluePoint (namedPoint hℓ u) ∧
          P.labelFlow s ℓ (namedPoint hℓ u) = 0 ∧
          P.labelFlow (fun q => !s q) ℓ (namedPoint hℓ u) = 0) := by
  have hfst : ∀ v, (namedPoint hℓ v).1 = v.1 := fst_namedPoint hℓ
  by_cases hu : C.kind u.1 = .glued
  · have hku : C.kind (namedPoint hℓ u).1 = .glued := by rw [hfst]; exact hu
    rw [namedShift_eq hℓ hσ hu]
    refine flows_of_pair hku (label_namedPoint hℓ u) (label_namedPoint hℓ _)
      (by rw [hfst, hfst, fst_gluePoint]) ?_
    rw [← val_namedPoint, ← val_namedPoint, Pattern.val_gluePoint _ hu, hfst, copiesOn,
      ← Nat.cast_sum]
    have hlt : u.2.1 < (Carrier.blow hℓ).count u.1 := u.2.2
    have hT : (Carrier.blow hℓ).count u.1 = ∑ i, P.labelWeight ℓ ⟨u.1, i⟩ := rfl
    omega
  · have hg : (Carrier.blow hℓ).gluePoint u = u := Pattern.gluePoint_eq_self _ hu
    have h0 : namedShift hℓ s u = 0 := by simp only [namedShift, hg, sub_self]
    have hku : C.kind (namedPoint hℓ u).1 ≠ .glued := by rw [hfst]; exact hu
    refine ⟨fun e => by omega, fun e => by omega, fun _ => ⟨?_, labelFlow_eq_zero hku,
      labelFlow_eq_zero hku⟩⟩
    rw [hg, P.gluePoint_eq_self hku]

/-- The shift is kept by the arcs. -/
private theorem namedShift_arc (hs : P.IsCoorientation s) (u : Point (Carrier.blow hℓ).count) :
    namedShift hℓ s ((Carrier.blow hℓ).arc u) = namedShift hℓ s u := by
  let B := Carrier.blow hℓ
  let ι : Point B.count → Point P.count := namedPoint hℓ
  have hfst : ∀ v, (ι v).1 = v.1 := fst_namedPoint hℓ
  have harc : ∀ v, ι (B.arc v) = P.arc (ι v) := namedPoint_arc hℓ
  by_cases hu : C.kind u.1 = .glued
  · have hu' : C.kind (B.arc u).1 = .glued := by rw [B.kind_arc]; exact hu
    have hd : (ι (B.gluePoint u)).1 = (P.gluePoint (ι u)).1 := by
      rw [hfst, fst_gluePoint, fst_gluePoint, hfst]
    have he : (P.arc (ι (B.gluePoint u))).1 = (P.arc (P.gluePoint (ι u))).1 := by
      rw [← harc, hfst, B.arc_gluePoint, fst_gluePoint, P.arc_gluePoint, fst_gluePoint, ← harc,
        hfst]
    have hadd := arc_index_add_eq hA hd he
    rw [namedShift_eq hℓ hσ hu', namedShift_eq hℓ hσ hu, ← B.arc_gluePoint]
    show sideSign (s (ι (B.arc u))) * (((ι (B.arc (B.gluePoint u))).2.1 : ℤ) -
      (P.gluePoint (ι (B.arc u))).2.1) = sideSign (s (ι u)) *
      (((ι (B.gluePoint u)).2.1 : ℤ) - (P.gluePoint (ι u)).2.1)
    rw [harc, harc, ← P.arc_gluePoint, hs.arc, sideSign_not]
    cases s (ι u) <;> simp only [sideSign, Bool.false_eq_true, if_false, if_true] <;> omega
  · simp only [namedShift, B, B.gluePoint_eq_self hu, B.gluePoint_eq_self
      (show C.kind (B.arc u).1 ≠ .glued by rw [B.kind_arc]; exact hu), sub_self]

end Named

/-- A connected surface that crosses fewer marks than four times its Euler characteristic has at
most three marked circles on its boundary. -/
private theorem card_marked_le_three {Q : C.Pattern} (hQ : Q.IsConnected) (c : Point Q.count → ℤ)
    (hcr : (Q.crossings : ℤ) < 4 * Q.eulerChar) :
    Nat.card {v : Quotient (circleSetoid Q.flipPoint Q.gluePoint) //
      ∃ x, Quotient.mk _ x = v ∧ Q.gluePoint x = x ∧ c x = 0 ∧ C.mark x.1 = true} ≤ 3 := by
  by_contra hgt
  have hle : Nat.card {v : Quotient (circleSetoid Q.flipPoint Q.gluePoint) //
      ∃ x, Quotient.mk _ x = v ∧ Q.gluePoint x = x ∧ c x = 0 ∧ C.mark x.1 = true} ≤
      Q.crossings := by
    refine le_trans ?_ (card_marked_boundary_le Q)
    refine Nat.card_le_card_of_injective
      (fun v => ⟨v.1, v.2.elim fun x h => ⟨x, h.1, h.2.1, h.2.2.2⟩⟩) fun a b e => ?_
    exact Subtype.ext (Subtype.mk.inj e)
  obtain ⟨⟨_, x, -, hx, -⟩⟩ := (Nat.card_pos_iff.1 (Nat.zero_lt_of_lt (not_le.1 hgt))).1
  have hχ : Q.eulerChar ≤ 1 := Q.isBorderedSurface.eulerChar_le_one hQ.flags hx
  omega

/-- **A named component of negative linear cost gives a signed face** of the upper or of the
lower flow, when the named curves keep their signs. -/
theorem IsLabelling.exists_isLabelFace_of_linearCost_neg (h : P.IsLabelling ℓ)
    {hA : IsArcSystem P.arc} (hs : P.IsCoorientation s) (hconn : P.IsConnected)
    (hP : 0 ≤ P.linearCost) (hℓ : (P.selfCarrier hA).SolvesMatching (P.labelWeight ℓ))
    (hσ : (Carrier.blow hℓ).IsCoorientation
      ((fun a => s a.1) ∘ ((P.selfCarrier hA).copyPoint (P.labelWeight ℓ)).symm))
    {p₁ : Point (Carrier.blow hℓ).count}
    (hneg : (part ((Carrier.blow hℓ).isPartition_component p₁)).linearCost < 0) :
    ∃ p₀, P.IsLabelFace s ℓ p₀ ∨ P.IsLabelFace (fun q => !s q) ℓ p₀ := by
  classical
  let B := Carrier.blow hℓ
  let hk := B.isPartition_component p₁
  let Q := part hk
  let ι : Point B.count → Point P.count := namedPoint hℓ
  have hfst : ∀ u, (ι u).1 = u.1 := fst_namedPoint hℓ
  have hinj : Function.Injective ι := namedPoint_injective hℓ
  have harc : ∀ u, ι (B.arc u) = P.arc (ι u) := namedPoint_arc hℓ
  have hflip : ∀ u, ι (B.flipPoint u) = P.flipPoint (ι u) := namedPoint_flipPoint hℓ
  let c : Point B.count → ℤ := namedShift hℓ s
  let lev : Point B.count → ℤ := fun u => sideLevel P s (ι u)
  have hflows : ∀ u, (c u < 0 → 1 ≤ P.labelFlow s ℓ (ι u)) ∧
      (0 < c u → 1 ≤ P.labelFlow (fun q => !s q) ℓ (ι u)) ∧
      (c u = 0 → ι (B.gluePoint u) = P.gluePoint (ι u) ∧ P.labelFlow s ℓ (ι u) = 0 ∧
        P.labelFlow (fun q => !s q) ℓ (ι u) = 0) := labelFlow_of_namedShift hℓ hσ
  -- the flow on the component
  let o : Point Q.count → Point B.count := oldPoint _
  have hgl : ∀ q, o (Q.gluePoint q) = B.gluePoint (o q) := oldPoint_gluePoint hk
  have har : ∀ q, o (Q.arc q) = B.arc (o q) := oldPoint_partArc hk
  have hfl : ∀ q, o (Q.flipPoint q) = B.flipPoint (o q) := oldPoint_flipPoint hk
  let j : Point Q.count → Point P.count := fun q => ι (o q)
  have hjinj : Function.Injective j := hinj.comp (oldPoint_injective _)
  have hfix : ∀ q, Q.gluePoint q = q → c (o q) = 0 := fun q hq => by
    have := hgl q
    rw [hq] at this
    simp only [c, namedShift, B, ← this, sub_self]
  have hf : IsFlowOn Q.arc Q.flipPoint Q.gluePoint (fun q => c (o q))
      fun q => lev (o q) :=
    ⟨fun q => by simp only [har]; exact namedShift_arc hℓ hσ hs _,
      fun q => by simp only [hfl, lev, hflip]; exact sideLevel_flipPoint hs _,
      fun q _ => by simp only [hgl, c, namedShift, lev, ι, B], fun q hq => (hfix q hq).ge⟩
  have hconnQ : Q.IsConnected := B.isConnected_component p₁
  by_cases hne : ∃ q, c (o q) ≠ 0
  swap
  · -- without a shift the component is the whole surface
    push Not at hne
    refine absurd hP (not_le.2 ?_)
    have hja : ∀ q, j (Q.arc q) = P.arc (j q) := fun q =>
      (congrArg ι (har q)).trans (harc _)
    have hjf : ∀ q, j (Q.flipPoint q) = P.flipPoint (j q) := fun q =>
      (congrArg ι (hfl q)).trans (hflip _)
    have hjg : ∀ q, j (Q.gluePoint q) = P.gluePoint (j q) := fun q =>
      (congrArg ι (hgl q)).trans ((hflows _).2.2 (hne q)).1
    obtain ⟨q₀, -⟩ := exists_oldPoint _
      (show Relation.EqvGen (fun x y => y = B.arc x ∨ y = B.flipPoint x ∨ y = B.gluePoint x) p₁ p₁
        from .refl _)
    rw [linearCost_eq_of_injective hconn hjinj (fun q => hfst _) hja hjf hjg q₀]
    exact hneg
  have hbord := Q.isBorderedSurface
  have hcr : (Q.crossings : ℤ) < 4 * Q.eulerChar := by
    have hneg' : Q.linearCost < 0 := hneg
    rw [linearCost] at hneg'
    omega
  obtain ⟨φ₀, hφ⟩ := hf.exists_isSignedFace (m := fun q => C.mark q.1 = true) hbord
    hconnQ.flags hne (e := 0) (M := 3)
    (Nat.le_zero.2 (Nat.card_eq_zero.2 (Or.inl
      ⟨fun ⟨_, _, y, _, hy, hy'⟩ => hy' (hfix y hy)⟩)))
    (card_marked_le_three hconnQ (fun q => c (o q)) hcr)
    (Or.inr ⟨by show ((0 : ℕ) : ℤ) + 4 ≤ 4 * Q.eulerChar; omega, le_rfl⟩)
  suffices key : ∀ t : Point P.count → Bool, P.IsCoorientation t →
      (∀ x, flagSetoid Q.arc Q.flipPoint (cutPerm Q.gluePoint hbord.invol₂
        fun q => c (o q)) φ₀ x →
        (P.labelFlow t ℓ (j x) = 0 ↔ c (o x) = 0) ∧ 0 ≤ P.labelFlow t ℓ (j x)) →
      P.IsLabelFace t ℓ (j φ₀) by
    rcases hφ.sign with hsgn | hsgn
    · refine ⟨j φ₀, Or.inr (key _ hs.not fun x hx => ?_)⟩
      obtain ⟨-, h₂, h₃⟩ := hflows (o x)
      have hx' : 0 ≤ c (o x) := hsgn x hx
      have h₄ := fun e => (h₃ e).2.2
      simp only [j]
      omega
    · refine ⟨j φ₀, Or.inl (key _ hs fun x hx => ?_)⟩
      obtain ⟨h₁, -, h₃⟩ := hflows (o x)
      have hx' : c (o x) ≤ 0 := hsgn x hx
      have h₄ := fun e => (h₃ e).2.1
      simp only [j]
      omega
  intro t ht hd
  exact hφ.map (q₀ := P.arc) (q₁ := P.flipPoint)
      (q₂ := P.gluePoint) (hq := P.gluePoint_gluePoint) (d := P.labelFlow t ℓ)
      (n := fun p => C.mark p.1 = true) j
      (fun x _ => (congrArg ι (har x)).trans (harc _))
      (fun x _ => (congrArg ι (hfl x)).trans (hflip _))
      (fun x hx => by
        show _ = P.labelCut t ℓ (j x)
        rw [h.labelCut_apply hA ht, cutPerm_apply]
        by_cases h0 : c (o x) = 0
        · have h0' : c (o (Q.gluePoint x)) = 0 := by
            have e := hgl (Q.gluePoint x)
            rw [Q.gluePoint_gluePoint, hgl] at e
            simp only [hgl, c, namedShift, B, ← e] at h0 ⊢
            omega
          rw [if_pos ⟨h0, h0'⟩, if_pos ((hd x hx).1.2 h0)]
          exact (congrArg ι (hgl x)).trans ((hflows _).2.2 h0).1
        · rw [if_neg fun e => h0 e.1, if_neg (mt (hd x hx).1.1 h0)])
      (fun x y _ _ e => hjinj e)
      (fun x _ hx => by
        refine Q.gluePoint_eq_self fun hk => ?_
        exact gluePoint_ne_iff.2 (show C.kind (j x).1 = .glued by
          rw [hfst]; exact hk) hx)
      (fun x hx => (hd x hx).1)
      (fun x _ _ hn => by
        show C.mark x.1 = true
        have e : (j x).1 = x.1 := hfst _
        rwa [← e])
      (Or.inl fun x hx => (hd x hx).2)

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
