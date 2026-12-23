/-
Values along edges and in the lakes beside parallel sheets.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.SheetHeight
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.Potentials

/-!
# Values beside the sheets

Along the edges that come into the boundary values can change by given amounts at each glued
region. Along the rim of a region values that change at points by amounts equal at both ends of an
arc are one round each face. So near the boundary the values of the sheets at one level are those
of the faces in the lakes.

## Main results

* `PatternedComplex.Pattern.exists_gapChange`: values with given changes along open edges.
* `PatternedComplex.Pattern.exists_faceValue`: values that change at points by given amounts.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv Function StateCircles

variable {C : PatternedComplex} (Q : C.Pattern)

/-- The gap seen from the other region of its cell, as a permutation. -/
def flipGapPerm : Perm (Place Q.count) :=
  Involutive.toPerm Q.flipGap Q.flipGap_flipGap

/-- The gap seen from the region glued to its region, itself on lakes and caps. -/
def gluedGap : Perm (Place Q.count) :=
  let g : Place Q.count → Place Q.count := fun x =>
    if C.kind x.1 = .glued then Q.glueGap x else x
  have hg : Involutive g := fun x => by
    by_cases hx : C.kind x.1 = .glued
    · simp [g, hx, C.kind_glue, Q.glueGap_glueGap]
    · simp [g, hx]
  hg.toPerm g

/-- In a glued region the gap is seen from the other one. -/
theorem gluedGap_of_glued {x : Place Q.count} (hx : C.kind x.1 = .glued) :
    Q.gluedGap x = Q.glueGap x :=
  if_pos hx

/-- Elsewhere the gap stays. -/
theorem gluedGap_of_ne {x : Place Q.count} (hx : C.kind x.1 ≠ .glued) : Q.gluedGap x = x :=
  if_neg hx

/-- The classes of the two permutations are segments. -/
theorem gapSetoid_of_circleSetoid {x y : Place Q.count}
    (h : circleSetoid Q.flipGapPerm Q.gluedGap x y) : Q.gapSetoid x y := by
  refine circleSetoid_le (r := Q.gapSetoid)
    (fun z => Relation.EqvGen.rel _ _ (Or.inl rfl)) (fun z => ?_) h
  by_cases hz : C.kind z.1 = .glued
  · rw [Q.gluedGap_of_glued hz]
    exact Relation.EqvGen.rel _ _ (Or.inr ⟨(C.glue_ne_iff _).2 hz, rfl⟩)
  · rw [Q.gluedGap_of_ne hz]

variable {Q}

/-- An edge that comes into the boundary has an end beside each of its gaps. -/
theorem exists_gapEnd {x : Place Q.count}
    (hx : ∃ e, circleSetoid C.flip C.glue x.1 e ∧ C.kind e ≠ .glued) :
    ∃ y, circleSetoid Q.flipGapPerm Q.gluedGap x y ∧ C.kind y.1 ≠ .glued := by
  obtain ⟨e, hxe, he⟩ := hx
  let P : Fin C.size → Prop := fun d => ∀ z : Place Q.count, z.1 = d →
    ∃ y, circleSetoid Q.flipGapPerm Q.gluedGap z y ∧ C.kind y.1 ≠ .glued
  have hmove : ∀ {z w : Place Q.count}, circleSetoid Q.flipGapPerm Q.gluedGap z w →
      (∃ y, circleSetoid Q.flipGapPerm Q.gluedGap w y ∧ C.kind y.1 ≠ .glued) →
      ∃ y, circleSetoid Q.flipGapPerm Q.gluedGap z y ∧ C.kind y.1 ≠ .glued :=
    fun h ⟨y, hy, hk⟩ => ⟨y, Setoid.trans' _ h hy, hk⟩
  have hflip : ∀ d, P d → P (C.flip d) := fun d hd z hz =>
    hmove (circleSetoid_left _ _ z) (hd _ (by
      show C.flip z.1 = d
      rw [hz, C.flip_flip]))
  have hglue : ∀ d, P d → P (C.glue d) := fun d hd z hz => by
    by_cases hk : C.kind z.1 = .glued
    · refine hmove (circleSetoid_right _ _ z) (hd _ ?_)
      rw [Q.gluedGap_of_glued hk]
      show C.glue z.1 = d
      rw [hz, C.glue_glue]
    · exact ⟨z, Setoid.refl' _ _, hk⟩
  have hP : P x.1 := by
    have := circleSetoid_le (r := Setoid.ker P) (α := C.flip) (τ := C.glue)
      (fun d => propext ⟨hflip d, fun h => C.flip_flip d ▸ hflip _ h⟩)
      (fun d => propext ⟨hglue d, fun h => C.glue_glue d ▸ hglue _ h⟩) hxe
    exact this.symm ▸ fun z hz => ⟨z, Setoid.refl' _ _, hz ▸ he⟩
  exact hP x rfl

/-- **Values with given changes along open edges**: kept by the flip, and changed by the given
amounts at the glued regions of edges that come into the boundary. -/
theorem exists_gapChange (k : Place Q.count → ZMod 2)
    (hk : ∀ x : Place Q.count, C.kind x.1 = .glued → k (Q.glueGap x) = k x)
    (hend : ∀ x : Place Q.count, C.kind x.1 = .glued → k x ≠ 0 →
      ∃ e, circleSetoid C.flip C.glue x.1 e ∧ C.kind e ≠ .glued) :
    ∃ c : Place Q.count → ZMod 2, (∀ x, c (Q.flipGap x) = c x) ∧
      ∀ x : Place Q.count, C.kind x.1 = .glued → c x + c (Q.glueGap x) = k x := by
  classical
  have ha : ∀ x, Q.flipGapPerm (Q.flipGapPerm x) = x := Q.flipGap_flipGap
  have haf : ∀ x, Q.flipGapPerm x ≠ x := fun x e => C.flip_ne x.1 (congrArg Sigma.fst e)
  have hb : ∀ x, Q.gluedGap (Q.gluedGap x) = x := fun x => Q.gluedGap.symm_apply_apply x
  obtain ⟨ε, -, hεb⟩ := exists_alternating ha haf hb
  let h : Place Q.count → ZMod 2 := fun x =>
    if ε x = true ∧ Q.gluedGap x ≠ x then k x else 0
  have hh : ∀ x : Place Q.count, C.kind x.1 = .glued → h x + h (Q.glueGap x) = k x := fun x hx => by
    have hne : Q.gluedGap x ≠ x := fun e => by
      rw [Q.gluedGap_of_glued hx] at e
      exact (C.glue_ne_iff _).2 hx (congrArg Sigma.fst e)
    have hne' : Q.gluedGap (Q.gluedGap x) ≠ Q.gluedGap x := by rw [hb]; exact hne.symm
    have e := Q.gluedGap_of_glued hx
    have hε := hεb x hne
    rw [e] at hε hne'
    cases hεx : ε x <;> simp [h, hε, hεx, hne, hne', hk x hx]
  obtain ⟨c, hcb, hca⟩ := exists_chainPotential ha haf hb (fun x => h x + h (Q.flipGapPerm x))
    (fun x => by rw [ha, add_comm]) fun x hne => by
      have hend' : ∀ z : Place Q.count, h z ≠ 0 →
          ∃ e, circleSetoid C.flip C.glue z.1 e ∧ C.kind e ≠ .glued := fun z hz => by
        simp only [h, ne_eq, ite_eq_right_iff, not_forall] at hz
        obtain ⟨⟨-, hmoved⟩, hkz⟩ := hz
        exact hend z (by_contra fun hg => hmoved (Q.gluedGap_of_ne hg)) hkz
      obtain ⟨e, hxe, he⟩ : ∃ e, circleSetoid C.flip C.glue x.1 e ∧ C.kind e ≠ .glued := by
        by_cases hx : h x = 0
        · obtain ⟨e, hxe, he⟩ := hend' (Q.flipGapPerm x) fun e => hne (by rw [hx, e, add_zero])
          exact ⟨e, Setoid.trans' _ (circleSetoid_left _ _ x.1) hxe, he⟩
        · exact hend' x hx
      obtain ⟨y, hxy, hy⟩ := exists_gapEnd ⟨e, hxe, he⟩
      exact ⟨y, hxy, Q.gluedGap_of_ne hy⟩
  refine ⟨fun x => c x + h x, fun x => ?_, fun x hx => ?_⟩
  · have e := hca x
    change c x + c (Q.flipGap x) = h x + h (Q.flipGap x) at e
    dsimp only
    revert e
    generalize c x = a, c (Q.flipGap x) = b, h x = u, h (Q.flipGap x) = v
    revert a b u v
    decide
  · have e := hcb x
    rw [Q.gluedGap_of_glued hx] at e
    dsimp only
    rw [e, ← hh x hx]
    generalize c x = a, h x = u, h (Q.glueGap x) = v
    revert a u v
    decide

variable (Q) in
/-- A value that changes as the points say returns at the other end of an arc. -/
private theorem apply_place_arc {δ : Point Q.count → ZMod 2} (hδ : ∀ p, δ (Q.arc p) = δ p)
    {δ' K : Place Q.count → ZMod 2} (hplace : ∀ p : Point Q.count, δ' p.place = δ p)
    (hzero : ∀ S : Finset (Place Q.count),
      (∀ x ∈ S, Q.chordPerm x ≠ x → Q.chordPerm x ∈ S) → ∑ x ∈ S, δ' x = 0)
    (hstep : ∀ x, K (succPlace Q.count x) = K x + δ' (succPlace Q.count x))
    (hpoint : ∀ p : Point Q.count, K p.place = K p.before + δ p) (p : Point Q.count) :
    K (Q.arc p).place = K p.before := by
  classical
  have hex : ∃ n, (succPlace Q.count)^[n] p.place = (Q.arc p).place :=
    exists_iterate_succPlace_eq (Q.sameRegion_arc p)
  set m := Nat.find hex with hm
  let f : ℕ → Place Q.count := fun i => (succPlace Q.count)^[i] p.place
  have hinj : ∀ a b, a < b → b < m → f a ≠ f b := fun a b hab hb e => by
    refine Nat.find_min hex (show m - (b - a) < m by omega) ?_
    rw [show m - (b - a) = (m - b) + a by omega, iterate_add_apply]
    simp only [f] at e
    rw [e, ← iterate_add_apply, Nat.sub_add_cancel hb.le, Nat.find_spec hex]
  have hsum : ∀ n, K (f n) = K p.place + ∑ i ∈ Finset.range n, δ' (f (i + 1)) := fun n => by
    induction n with
    | zero => simp [f]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih,
        show f (n + 1) = succPlace Q.count (f n) from iterate_succ_apply' ..]
      exact hstep _
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun e => Q.arc_ne p <| by
    have := Nat.find_spec hex
    rw [← hm, e] at this
    exact (Pattern.place_injective this).symm
  obtain ⟨n, hn⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hin : ∑ i ∈ Finset.range n, δ' (f (i + 1)) = 0 := by
    rw [← Finset.sum_image (g := fun i => f (i + 1)) fun a ha b hb e => ?_]
    · refine hzero _ fun x hx hne => ?_
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      rw [Finset.mem_range] at hi
      have hp : Q.chordPerm p.place ≠ p.place := by
        rw [chordPerm_place]
        exact fun e => Q.arc_ne p (Pattern.place_injective e)
      obtain ⟨k, hk, hke, hkb⟩ := Q.cycleBetween_chordPerm hp hne ⟨i + 1, by omega,
        by rw [coe_succPerm], fun t ht => by
          rw [coe_succPerm, chordPerm_place]
          exact Nat.find_min hex (show t < m by omega)⟩
      rw [coe_succPerm] at hke hkb
      have hkm : k < m := not_le.1 fun hle => hkb m hle (by
        rw [chordPerm_place]; exact Nat.find_spec hex)
      refine Finset.mem_image.2 ⟨k - 1, Finset.mem_range.2 (by omega), ?_⟩
      rw [Nat.sub_add_cancel hk]
      exact hke
    · simp only [Finset.coe_range, Set.mem_Iio] at ha hb
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact hinj (a + 1) (b + 1) (by omega) (by omega) e
      · exact hinj (b + 1) (a + 1) (by omega) (by omega) e.symm
  have hmf : f (n + 1) = (Q.arc p).place := hn ▸ Nat.find_spec hex
  rw [← hmf, hsum, Finset.sum_range_succ, hin, zero_add, hmf, hplace, hδ, hpoint, add_assoc,
    CharTwo.add_self_eq_zero, add_zero]

/-- **Values that change at the points by given amounts**, equal at the two ends of each arc, can
be given along the rims so as to be one round every face. -/
theorem exists_faceValue (δ : Point Q.count → ZMod 2) (hδ : ∀ p, δ (Q.arc p) = δ p) :
    ∃ K : Place Q.count → ZMod 2, (∀ d, K ⟨C.next d, 0⟩ = K ⟨d, Fin.last _⟩) ∧
      (∀ p : Point Q.count, K p.place = K p.before + δ p) ∧ ∀ x, K (Q.nextGap x) = K x := by
  classical
  let δ' : Place Q.count → ZMod 2 := fun x =>
    if h : x.2.1 = 0 then 0 else δ ⟨x.1, ⟨x.2.1 - 1, by omega⟩⟩
  have hplace : ∀ p : Point Q.count, δ' p.place = δ p := fun p => by
    refine (dif_neg (by simp [Point.place])).trans (congrArg δ ?_)
    exact Point.ext_val rfl (by simp [Point.place])
  have hchord : ∀ x, δ' (Q.chordPerm x) = δ' x := fun x => by
    by_cases hx : Q.chordPerm x = x
    · rw [hx]
    · obtain ⟨p, rfl⟩ := Q.exists_place_of_chordPerm_ne hx
      rw [chordPerm_place, hplace, hplace, hδ]
  have hfix : ∀ x, Q.chordPerm x = x → δ' x = 0 := fun x hx => dif_pos <| by_contra fun h => by
    refine Q.arc_ne ⟨x.1, ⟨x.2.1 - 1, by omega⟩⟩ ?_
    have e : Point.place (⟨x.1, ⟨x.2.1 - 1, by omega⟩⟩ : Point Q.count) = x :=
      Place.ext_val rfl (Nat.succ_pred_eq_of_ne_zero h)
    rw [← e, chordPerm_place] at hx
    exact Pattern.place_injective hx
  have hzero : ∀ S : Finset (Place Q.count),
      (∀ x ∈ S, Q.chordPerm x ≠ x → Q.chordPerm x ∈ S) → ∑ x ∈ S, δ' x = 0 := fun S hS =>
    Finset.sum_involution (fun x _ => Q.chordPerm x)
      (fun x _ => by rw [hchord, CharTwo.add_self_eq_zero])
      (fun x _ hne e => hne (hfix x e))
      (fun x hx => by
        by_cases e : Q.chordPerm x = x
        · rwa [e]
        · exact hS x hx e)
      fun x _ => Q.chordPerm.symm_apply_apply x
  obtain ⟨K, hK⟩ := exists_sub_apply_eq Q.succPerm (fun x => δ' (succPlace Q.count x)) fun z => by
    rw [show (∑ x with Q.succPerm.SameCycle z x, δ' (succPlace Q.count x)) =
      ∑ x with Q.succPerm.SameCycle z x, δ' x from
      Finset.sum_equiv Q.succPerm (fun x => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (Perm.sameCycle_apply_right).symm) fun x _ => rfl]
    refine hzero _ fun x hx hne => ?_
    obtain ⟨p, rfl⟩ := Q.exists_place_of_chordPerm_ne hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sameCycle_succPerm_iff] at hx ⊢
    rw [chordPerm_place]
    exact hx.trans (Q.sameRegion_arc p)
  have hstep : ∀ x, K (succPlace Q.count x) = K x + δ' (succPlace Q.count x) := fun x => by
    have := hK x
    rw [sub_eq_add_neg, CharTwo.neg_eq, coe_succPerm] at this
    rw [← this, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  have hcorner : ∀ d, K ⟨C.next d, 0⟩ = K ⟨d, Fin.last _⟩ := fun d => by
    have := hstep ⟨d, Fin.last _⟩
    rw [show succPlace Q.count ⟨d, Fin.last _⟩ = ⟨C.next d, 0⟩ from dif_neg (by simp)] at this
    rwa [show δ' ⟨C.next d, 0⟩ = 0 from dif_pos rfl, add_zero] at this
  have hpoint : ∀ p : Point Q.count, K p.place = K p.before + δ p := fun p => by
    have := hstep p.before
    rwa [succPlace_before, hplace] at this
  have harc : ∀ p : Point Q.count, K (Q.arc p).place = K p.before :=
    apply_place_arc Q hδ hplace hzero hstep hpoint
  refine ⟨K, hcorner, hpoint, fun x => ?_⟩
  by_cases hlt : x.2.1 < Q.count x.1
  · rw [nextGap, dif_pos hlt, harc]
    exact congrArg K (Place.ext_val rfl rfl)
  · rw [nextGap, dif_neg hlt, hcorner]
    exact congrArg K (Place.ext_val rfl (by simp only [Fin.val_last]; omega))

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
