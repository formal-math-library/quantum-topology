/-
The patterned complex of a list of coherently ordered tetrahedra, truncated at their vertices.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Complex
import Canon.Lemmas.NormalSurfaces.Knottedness.TruncatedTetrahedron
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The first stage of a hierarchy

Tetrahedra are given by their four vertices in order, so that two of them with a common face
order it in opposite senses.  Truncated at their vertices they are the cells of a patterned
complex without marks: common faces are glued, the other faces and the triangles at their
vertices are lakes, and the triangles at the other vertices are caps.

## Main definitions

* `IsStageData`: the conditions on the ordered tetrahedra.
* `stage`: the patterned complex.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles TruncatedTetrahedron

namespace Stage

variable {V : Type*} [DecidableEq V] {n : ℕ} (v : Fin n → Fin 4 → V)

/-- The vertices of the face opposite to a vertex of a tetrahedron. -/
def faceSet (p : Fin n × Fin 4) : Finset V :=
  (Finset.univ.erase p.2).image (v p.1)

/-- Two faces of different tetrahedra have the same vertices. -/
def Matched (p q : Fin n × Fin 4) : Prop :=
  q.1 ≠ p.1 ∧ faceSet v q = faceSet v p

instance (p q : Fin n × Fin 4) : Decidable (Matched v p q) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The face glued to a face. -/
def partner (p : Fin n × Fin 4) : Option (Fin n × Fin 4) :=
  ((List.finRange n).flatMap fun j => (List.finRange 4).map fun b => (j, b)).find? fun q =>
    Matched v p q

/-- A vertex lies on a face that has no partner. -/
def OnBoundary (x : V) : Prop :=
  ∃ p, partner v p = none ∧ x ∈ faceSet v p

instance (x : V) : Decidable (OnBoundary v x) :=
  inferInstanceAs (Decidable (∃ _ : Fin n × Fin 4, _))

/-- The vertices of a tetrahedron by those of another with a common face. -/
def matchFun (p q : Fin n × Fin 4) (x : Fin 4) : Fin 4 :=
  if x = p.2 then q.2
  else ((List.finRange 4).find? fun y => decide (v q.1 y = v p.1 x)).getD 0

end Stage

open Stage

variable {V : Type*} [DecidableEq V] {n : ℕ} {v : Fin n → Fin 4 → V}

/-- Tetrahedra by their ordered vertices: four different ones each, at most two tetrahedra at a
face, and these two order it in opposite senses. -/
structure IsStageData (v : Fin n → Fin 4 → V) : Prop where
  /-- A tetrahedron has four vertices. -/
  injective : ∀ i, Function.Injective (v i)
  /-- A face lies in two tetrahedra at most. -/
  matched_unique : ∀ p q q', Matched v p q → Matched v p q' → q = q'
  /-- Two tetrahedra with a common face order it in opposite senses. -/
  coherent : ∀ p q, Matched v p q → ∀ π : Perm (Fin 4),
    π p.2 = q.2 → (∀ x, x ≠ p.2 → v q.1 (π x) = v p.1 x) → Perm.sign π = -1

namespace Stage

variable (h : IsStageData v) {p q : Fin n × Fin 4}
include h

/-- A partner is a matched face. -/
theorem partner_eq_some_iff : partner v p = some q ↔ Matched v p q := by
  have hmem : ∀ r : Fin n × Fin 4,
      r ∈ (List.finRange n).flatMap fun j => (List.finRange 4).map fun b => (j, b) := fun r => by
    simp
  constructor
  · intro e
    simpa using List.find?_some e
  · intro e
    cases e' : partner v p with
    | none => exact absurd e (by simpa using List.find?_eq_none.1 e' q (hmem q))
    | some r => rw [h.matched_unique p r q (by simpa using List.find?_some e') e]

omit h in
/-- A face without partner is matched to none. -/
theorem partner_eq_none_iff : partner v p = none ↔ ∀ q, ¬ Matched v p q := by
  simp [partner, List.find?_eq_none]

omit h in
/-- Matching is symmetric. -/
theorem Matched.symm (e : Matched v p q) : Matched v q p :=
  ⟨e.1.symm, e.2.symm⟩

/-- The relabelling between matched tetrahedra carries vertices to equal ones. -/
theorem matchFun_spec (e : Matched v p q) {x : Fin 4} (hx : x ≠ p.2) :
    matchFun v p q x ≠ q.2 ∧ v q.1 (matchFun v p q x) = v p.1 x := by
  obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1
    (e.2 ▸ Finset.mem_image_of_mem (v p.1) (Finset.mem_erase.2 ⟨hx, Finset.mem_univ x⟩) :
      v p.1 x ∈ faceSet v q)
  suffices matchFun v p q x = y by
    rw [this]
    exact ⟨(Finset.mem_erase.1 hy).1, hyx⟩
  simp only [matchFun, if_neg hx]
  cases e' : (List.finRange 4).find? fun z => decide (v q.1 z = v p.1 x) with
  | none => exact absurd hyx (by simpa using List.find?_eq_none.1 e' y (List.mem_finRange y))
  | some z =>
    have hz : v q.1 z = v p.1 x := by simpa using List.find?_some e'
    exact h.injective _ (hz.trans hyx.symm)

omit h in
/-- The opposite vertices correspond. -/
theorem matchFun_opposite : matchFun v p q p.2 = q.2 := by
  simp [matchFun]

/-- The two relabellings between matched tetrahedra are inverse. -/
theorem matchFun_matchFun (e : Matched v p q) (x : Fin 4) :
    matchFun v q p (matchFun v p q x) = x := by
  by_cases hx : x = p.2
  · rw [hx, matchFun_opposite, matchFun_opposite]
  · obtain ⟨h₁, h₂⟩ := matchFun_spec h e hx
    exact h.injective _ ((matchFun_spec h e.symm h₁).2.trans h₂)

/-- The relabelling between matched tetrahedra as a permutation. -/
def matchPerm (e : Matched v p q) : Perm (Fin 4) :=
  ⟨matchFun v p q, matchFun v q p, matchFun_matchFun h e, matchFun_matchFun h e.symm⟩

/-- The relabelling is odd. -/
theorem sign_matchPerm (e : Matched v p q) : Perm.sign (matchPerm h e) = -1 :=
  h.coherent p q e _ matchFun_opposite fun _ hx => (matchFun_spec h e hx).2

omit h

/-- The dart glued to a dart of a truncated tetrahedron. -/
def glueFun (v : Fin n → Fin 4 → V) (d : Fin n × Dart) : Fin n × Dart :=
  match region d.2 with
  | .triangle _ => d
  | .hexagon a => match partner v (d.1, a) with
    | none => d
    | some q => (q.1, mapDart (matchFun v (d.1, a) q) (TruncatedTetrahedron.flip d.2))

/-- The kind of the region of a dart. -/
def kindOf (v : Fin n → Fin 4 → V) (d : Fin n × Dart) : RegionKind :=
  match region d.2 with
  | .triangle a => if OnBoundary v (v d.1 a) then .lake else .cap
  | .hexagon a => if (partner v (d.1, a)).isSome then .glued else .lake

/-- A glued dart lies on a hexagon with a partner. -/
theorem exists_matched_of_kind (h : IsStageData v) {d : Fin n × Dart}
    (hd : kindOf v d = .glued) : ∃ a q, region d.2 = .hexagon a ∧ Matched v (d.1, a) q := by
  cases hr : region d.2 with
  | triangle a => simp [kindOf, hr] at hd; split at hd <;> simp at hd
  | hexagon a =>
    cases hp : partner v (d.1, a) with
    | none => simp [kindOf, hr, hp] at hd
    | some q => exact ⟨a, q, rfl, (partner_eq_some_iff h).1 hp⟩

/-- The glue at a matched hexagon. -/
theorem glueFun_of_matched (h : IsStageData v) {d : Fin n × Dart} {a : Fin 4}
    {q : Fin n × Fin 4} (hr : region d.2 = .hexagon a) (e : Matched v (d.1, a) q) :
    kindOf v d = .glued ∧
      glueFun v d = (q.1, mapDart (matchPerm h e) (TruncatedTetrahedron.flip d.2)) ∧
      region (mapDart (matchPerm h e) (TruncatedTetrahedron.flip d.2)) = .hexagon q.2 := by
  have hp := (partner_eq_some_iff h).2 e
  refine ⟨by simp [kindOf, hr, hp], by simp [glueFun, hr, hp, matchPerm], ?_⟩
  rw [region_mapDart _ (sign_matchPerm h e), hr]
  exact congrArg Region.hexagon (matchFun_opposite (v := v) (p := (d.1, a)) (q := q))

/-- Darts that are not glued are fixed. -/
theorem glueFun_eq_self {d : Fin n × Dart} (hd : kindOf v d ≠ .glued) : glueFun v d = d := by
  cases hr : region d.2 with
  | triangle a => simp [glueFun, hr]
  | hexagon a =>
    cases hp : partner v (d.1, a) with
    | none => simp [glueFun, hr, hp]
    | some q => simp [kindOf, hr, hp] at hd

/-- The glue at a matched hexagon, seen from the other side. -/
theorem glueFun_of_matched_back (h : IsStageData v) {d : Fin n × Dart} {a : Fin 4}
    {q : Fin n × Fin 4} (hr : region d.2 = .hexagon a) (e : Matched v (d.1, a) q) :
    let d' : Fin n × Dart := (q.1, mapDart (matchPerm h e) (TruncatedTetrahedron.flip d.2))
    kindOf v d' = .glued ∧ glueFun v d' = (d.1, mapDart (matchPerm h e).symm
      (TruncatedTetrahedron.flip d'.2)) := by
  intro d'
  have h' := glueFun_of_matched h (d := d') (a := q.2) (q := (d.1, a))
    (glueFun_of_matched h hr e).2.2 e.symm
  exact ⟨h'.1, h'.2.1⟩

/-- Gluing twice does nothing. -/
theorem glueFun_glueFun (h : IsStageData v) (d : Fin n × Dart) :
    glueFun v (glueFun v d) = d := by
  by_cases hd : kindOf v d = .glued
  · obtain ⟨a, q, hr, e⟩ := exists_matched_of_kind h hd
    obtain ⟨-, h₂, h₃⟩ := glueFun_of_matched h hr e
    rw [h₂, (glueFun_of_matched_back h hr e).2]
    refine Prod.ext rfl ?_
    show mapDart _ (TruncatedTetrahedron.flip (mapDart _ (TruncatedTetrahedron.flip d.2))) = d.2
    rw [← mapDart_flip]
    show mapDart _ (mapDart _ (flipFun (flipFun d.2))) = d.2
    rw [flipFun_flipFun]
    exact mapDart_mapDart_symm (matchPerm h e) d.2
  · rw [glueFun_eq_self hd, glueFun_eq_self hd]

/-- A dart of the complex as a dart of a truncated tetrahedron. -/
def dartEquiv (n : ℕ) : Fin (n * 36) ≃ Fin n × Dart :=
  finProdFinEquiv.symm.trans
    (prodCongr (Equiv.refl _) ((finProdFinEquiv.symm : Fin (4 * (3 * 3)) ≃ _).trans
      (prodCongr (Equiv.refl _) finProdFinEquiv.symm)))

/-- A permutation of the darts of one truncated tetrahedron on the darts of the complex. -/
def lift (n : ℕ) (f : Perm Dart) : Perm (Fin (n * 36)) :=
  (dartEquiv n).trans ((prodCongr (Equiv.refl _) f).trans (dartEquiv n).symm)

/-- The turn at the corners of the complex. -/
abbrev turn (n : ℕ) : Perm (Fin (n * 36)) := lift n TruncatedTetrahedron.rot

/-- The flip of the edges of the cells of the complex. -/
abbrev reverse (n : ℕ) : Perm (Fin (n * 36)) := lift n TruncatedTetrahedron.flip

/-- A lifted permutation in coordinates. -/
theorem dartEquiv_lift (f : Perm Dart) (d : Fin (n * 36)) :
    dartEquiv n (lift n f d) = ((dartEquiv n d).1, f (dartEquiv n d).2) := by
  simp [lift, Prod.ext_iff]

/-- The gluing of the complex. -/
def gluePerm (h : IsStageData v) : Perm (Fin (n * 36)) :=
  (dartEquiv n).trans (Equiv.trans
    ⟨glueFun v, glueFun v, glueFun_glueFun h, glueFun_glueFun h⟩ (dartEquiv n).symm)

/-- The gluing in coordinates. -/
theorem dartEquiv_gluePerm (h : IsStageData v) (d : Fin (n * 36)) :
    dartEquiv n (gluePerm h d) = glueFun v (dartEquiv n d) := by
  simp [gluePerm]

end Stage

/-- The patterned complex of coherently ordered tetrahedra truncated at their vertices. -/
def stage (v : Fin n → Fin 4 → V) (h : IsStageData v) : PatternedComplex where
  size := n * 36
  rot := turn n
  flip := reverse n
  kind d := kindOf v (dartEquiv n d)
  glue := gluePerm h
  mark _ := false
  rot_rot_rot d := (dartEquiv n).injective <| by
    simp only [dartEquiv_lift]
    exact Prod.ext rfl (rotFun_rotFun_rotFun _)
  rot_ne d e := by
    have := congrArg (fun d => (dartEquiv n d).2) e
    simp only [dartEquiv_lift] at this
    exact TruncatedTetrahedron.rot_ne _ this
  flip_flip d := (dartEquiv n).injective <| by
    simp only [dartEquiv_lift]
    exact Prod.ext rfl (flipFun_flipFun _)
  flip_ne d e := by
    have := congrArg (fun d => (dartEquiv n d).2) e
    simp only [dartEquiv_lift] at this
    exact TruncatedTetrahedron.flip_ne _ this
  kind_next d := by
    simp only [kindOf, dartEquiv_lift, region_rot_flip]
  glue_glue d := (dartEquiv n).injective <| by
    simp only [dartEquiv_gluePerm, glueFun_glueFun h]
  glue_ne_iff d := by
    refine ⟨fun e => by_contra fun hk => e ((dartEquiv n).injective ?_), fun hk e => ?_⟩
    · rw [dartEquiv_gluePerm, glueFun_eq_self hk]
    · obtain ⟨a, q, hr, e'⟩ := exists_matched_of_kind h hk
      have := congrArg Prod.fst (dartEquiv_gluePerm h d)
      rw [e, (glueFun_of_matched h hr e').2.1] at this
      exact e'.1 this.symm
  kind_glue d := by
    by_cases hk : kindOf v (dartEquiv n d) = .glued
    · obtain ⟨a, q, hr, e⟩ := exists_matched_of_kind h hk
      obtain ⟨-, h₂, h₃⟩ := glueFun_of_matched h hr e
      rw [dartEquiv_gluePerm, h₂, (glueFun_of_matched_back h hr e).1, hk]
    · rw [dartEquiv_gluePerm, glueFun_eq_self hk]
  next_glue_next d hk := (dartEquiv n).injective <| by
    obtain ⟨a, q, hr, e⟩ := exists_matched_of_kind h hk
    simp only [dartEquiv_lift, dartEquiv_gluePerm]
    rw [(glueFun_of_matched h hr e).2.1,
      (glueFun_of_matched h (d := ((dartEquiv n d).1, _))
        ((region_rot_flip _).trans hr) e).2.1]
    refine Prod.ext rfl ?_
    show TruncatedTetrahedron.rot (TruncatedTetrahedron.flip (mapDart _
      (TruncatedTetrahedron.flip (TruncatedTetrahedron.rot _)))) = mapDart _ _
    rw [← mapDart_flip]
    show TruncatedTetrahedron.rot (mapDart _ (flipFun (flipFun _))) = _
    rw [flipFun_flipFun]
    exact rot_mapDart_rot _ (sign_matchPerm h e) _
  glue_not_sameCycle d hk hc := by
    have step : ∀ k : ℕ, (dartEquiv n
        (((turn n * reverse n) ^ k) d)).1 =
        (dartEquiv n d).1 := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', Perm.mul_apply, Perm.mul_apply, dartEquiv_lift,
          dartEquiv_lift, ih]
    obtain ⟨k, hc⟩ := hc.exists_nat_pow_eq
    obtain ⟨a, q, hr, e⟩ := exists_matched_of_kind h hk
    have := step k
    rw [hc, dartEquiv_gluePerm, (glueFun_of_matched h hr e).2.1] at this
    exact e.1 this
  mark_flip _ := rfl
  mark_glue _ := rfl
  kind_ne_cap_of_mark _ e := by simp at e

/-- Iterates of a lifted permutation in coordinates. -/
theorem Stage.dartEquiv_lift_iterate (f : Perm Dart) (k : ℕ) (d : Fin (n * 36)) :
    dartEquiv n ((⇑(lift n f))^[k] d) = ((dartEquiv n d).1, (⇑f)^[k] (dartEquiv n d).2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', dartEquiv_lift, ih]

/-- Classes counted by a surjective map with the classes as fibres. -/
private theorem card_quotient_eq_card {X Y : Type*} (s : Setoid X) (f : X → Y)
    (hf : Function.Surjective f) (hs : ∀ a b, s a b ↔ f a = f b) :
    Nat.card (Quotient s) = Nat.card Y := by
  have e : s = Setoid.ker f := Setoid.ext hs
  exact e ▸ Nat.card_congr (Setoid.quotientKerEquivOfSurjective f hf)

/-- The cycles of a lifted permutation are counted by a map that it keeps and whose fibres are
its cycles on one tetrahedron. -/
private theorem card_sameCycle_lift {β : Type*} (g : Perm Dart) (f : Dart → β)
    (hf : Function.Surjective f) (hinv : ∀ x, f (g x) = f x)
    (hfib : ∀ x y, f x = f y → ∃ k : ℕ, (⇑g)^[k] x = y) :
    Nat.card (Quotient (Perm.SameCycle.setoid (lift n g))) = n * Nat.card β := by
  rw [card_quotient_eq_card _ (fun d => ((dartEquiv n d).1, f (dartEquiv n d).2)),
    Nat.card_prod, Nat.card_fin]
  · rintro ⟨i, b⟩
    obtain ⟨x, rfl⟩ := hf b
    exact ⟨(dartEquiv n).symm (i, x), by simp⟩
  · intro a b
    constructor
    · intro h
      obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [ih ⟨k, by simp⟩, pow_succ', Perm.mul_apply, dartEquiv_lift, hinv]
    · intro e
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      obtain ⟨k, hk⟩ := hfib _ _ e₂
      refine ⟨k, ?_⟩
      rw [zpow_natCast, Perm.coe_pow]
      exact (dartEquiv n).injective ((dartEquiv_lift_iterate g k a).trans (Prod.ext e₁ hk))

/-- The first stage has twelve corners in each tetrahedron. -/
private theorem card_corners :
    Nat.card (Quotient (Perm.SameCycle.setoid (turn n))) = n * 12 := by
  refine (card_sameCycle_lift TruncatedTetrahedron.rot (fun x => (x.1, x.2.1))
    (fun b => ⟨(b.1, b.2, 0), rfl⟩) tail_rot fun x y e => ?_).trans (by simp)
  obtain ⟨k, hk⟩ := exists_rot_pow_eq x y e
  exact ⟨k, hk⟩

/-- The first stage has eight regions in each tetrahedron. -/
private theorem card_regions :
    Nat.card (Quotient (Perm.SameCycle.setoid (turn n * reverse n))) = n * 8 := by
  let e : Region → Fin 4 ⊕ Fin 4 := fun
    | .triangle a => .inl a
    | .hexagon a => .inr a
  have he : Function.Injective e := fun a b => by
    cases a <;> cases b <;> simp [e]
  have hnext : (turn n * reverse n) =
      lift n (TruncatedTetrahedron.rot * TruncatedTetrahedron.flip) := Perm.ext fun d =>
    (dartEquiv n).injective <| by
      simp only [Perm.mul_apply, dartEquiv_lift]
  rw [hnext]
  refine (card_sameCycle_lift (n := n)
    (TruncatedTetrahedron.rot * TruncatedTetrahedron.flip) (fun x => e (region x)) ?_
    (fun x => congrArg e (region_rot_flip x)) fun x y hxy => ?_).trans (by simp)
  · rintro (a | a)
    · obtain ⟨x, hx⟩ := (exists_region_eq a).1
      exact ⟨x, by simp [hx, e]⟩
    · obtain ⟨x, hx⟩ := (exists_region_eq a).2
      exact ⟨x, by simp [hx, e]⟩
  · obtain ⟨k, hk⟩ := exists_next_pow_eq x y (he hxy)
    exact ⟨k, hk⟩

/-- The first stage has one cell for each tetrahedron. -/
private theorem numCircles_cells :
    numCircles (turn n) (reverse n) = n := by
  refine (card_quotient_eq_card _ (fun d => (dartEquiv n d).1)
    (fun i => ⟨(dartEquiv n).symm (i, (0, 0, 0)), by simp⟩) fun a b => ?_).trans (by simp)
  constructor
  · intro hab
    induction hab with
    | rel x y hxy => rcases hxy with rfl | rfl <;> simp [dartEquiv_lift]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro e
    have hbase : ∀ d, circleSetoid (turn n) (reverse n) d
        ((dartEquiv n).symm ((dartEquiv n d).1, (0, 0, 0))) := by
      intro d
      have hr : ∀ (i : Fin n) (x : Dart) (k : ℕ), circleSetoid (turn n) (reverse n)
          ((dartEquiv n).symm (i, (⇑TruncatedTetrahedron.rot)^[k] x))
          ((dartEquiv n).symm (i, x)) := by
        intro i x k
        induction k with
        | zero => exact Setoid.refl' _ _
        | succ k ih =>
          refine Setoid.trans' _ (Setoid.symm' _ (Relation.EqvGen.rel _ _ (Or.inl ?_))) ih
          exact (dartEquiv n).injective (by
            simp [dartEquiv_lift, Function.iterate_succ_apply'])
      have hf : ∀ (i : Fin n) (x : Dart), circleSetoid (turn n) (reverse n)
          ((dartEquiv n).symm (i, TruncatedTetrahedron.flip x))
          ((dartEquiv n).symm (i, x)) := fun i x =>
        Setoid.symm' _ (Relation.EqvGen.rel _ _ (Or.inr ((dartEquiv n).injective (by
          simp [dartEquiv_lift]))))
      obtain ⟨i, x, rfl⟩ : ∃ i x, d = (dartEquiv n).symm (i, x) :=
        ⟨(dartEquiv n d).1, (dartEquiv n d).2, by simp⟩
      simp only [apply_symm_apply]
      obtain ⟨p, q, r, s, rfl | rfl⟩ := exists_word x
      · exact Setoid.trans' _ (hr _ _ _) (Setoid.trans' _ (hf _ _) (Setoid.trans' _ (hr _ _ _)
          (Setoid.trans' _ (hf _ _) (Setoid.trans' _ (hr _ _ _) (Setoid.trans' _ (hf _ _)
            (hr _ _ _))))))
      · exact Setoid.trans' _ (hr _ _ _) (Setoid.trans' _ (hf _ _) (Setoid.trans' _ (hr _ _ _)
          (Setoid.trans' _ (hf _ _) (hr _ _ _))))
    have hb := hbase b
    rw [← e] at hb
    exact Setoid.trans' _ (hbase a) (Setoid.symm' _ hb)

/-- The first stage has eighteen edges in each tetrahedron. -/
private theorem numCircles_edges :
    numCircles (reverse n) (reverse n) = n * 18 := by
  let L : Finset Dart :=
    Finset.univ.filter fun x => code x < code (TruncatedTetrahedron.flip x)
  let low : Dart → L := fun x =>
    if hx : code x < code (TruncatedTetrahedron.flip x) then ⟨x, by simp [L, hx]⟩
    else ⟨TruncatedTetrahedron.flip x, by
      simpa [L, show TruncatedTetrahedron.flip (TruncatedTetrahedron.flip x) = x from
        flipFun_flipFun x] using (code_flip_lt_iff x).2 hx⟩
  have hlow : ∀ x, (low x).1 = x ∨ (low x).1 = TruncatedTetrahedron.flip x := fun x => by
    simp only [low]; split <;> simp
  refine (card_quotient_eq_card _ (fun d => ((dartEquiv n d).1, low (dartEquiv n d).2))
    ?_ fun a b => ?_).trans (by
      rw [Nat.card_prod, Nat.card_fin, Nat.card_eq_finsetCard, card_lower])
  · rintro ⟨i, x, hx⟩
    exact ⟨(dartEquiv n).symm (i, x), by
      simp only [L, Finset.mem_filter] at hx; simp [low, hx.2]⟩
  · constructor
    · intro hab
      induction hab with
      | rel x y hxy =>
        obtain rfl : y = (reverse n) x := hxy.elim id id
        refine Prod.ext (by simp [dartEquiv_lift]) (Subtype.ext ?_)
        simp only [low]
        have := code_flip_lt_iff (dartEquiv n x).2
        have hff : TruncatedTetrahedron.flip (TruncatedTetrahedron.flip (dartEquiv n x).2) =
          (dartEquiv n x).2 := flipFun_flipFun _
        simp only [dartEquiv_lift, hff]
        split <;> split <;> first | rfl | (exfalso; omega)
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    · intro e
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      have hstep : ∀ d, circleSetoid (reverse n) (reverse n) d
          ((dartEquiv n).symm ((dartEquiv n d).1, (low (dartEquiv n d).2).1)) := fun d => by
        rcases hlow (dartEquiv n d).2 with e' | e' <;> rw [e']
        · simp only [Prod.mk.eta, symm_apply_apply]
          exact Setoid.refl' _ _
        · exact Relation.EqvGen.rel _ _ (Or.inl ((dartEquiv n).injective (by
            simp [dartEquiv_lift])))
      have hb := hstep b
      dsimp only at e₁ e₂
      rw [← e₁, ← e₂] at hb
      exact Setoid.trans' _ (hstep a) (Setoid.symm' _ hb)

/-- Every cell of the first stage is bounded by a sphere. -/
theorem isSpherical_stage (h : IsStageData v) : (stage v h).IsSpherical := by
  show (Nat.card (Quotient (Perm.SameCycle.setoid (turn n))) : ℤ) +
      Nat.card (Quotient (Perm.SameCycle.setoid
        (turn n * reverse n))) =
    2 * numCircles (turn n) (reverse n) +
      numCircles (reverse n) (reverse n)
  rw [card_corners, card_regions, numCircles_cells, numCircles_edges]
  push_cast
  ring

/-- Every corner of a cell of the first stage is on a triangle. -/
theorem isVertexCapped_stage (h : IsStageData v) : (stage v h).IsVertexCapped :=
  show ∀ d : Fin (n * 36), kindOf v (dartEquiv n d) ≠ .glued ∨
      kindOf v (dartEquiv n (turn n d)) ≠ .glued ∨
      kindOf v (dartEquiv n (turn n
        (turn n d))) ≠ .glued from fun d => by
    have key : ∀ (i : Fin n) (x : Dart) (a : Fin 4), region x = .triangle a →
        kindOf v (i, x) ≠ .glued := fun i x a hx => by
      simp only [kindOf, hx]; split <;> simp
    simp only [dartEquiv_lift]
    obtain ⟨a, e | e | e⟩ := exists_rot_triangle (dartEquiv n d).2
    · exact Or.inl (key _ _ a e)
    · exact Or.inr (Or.inl (key _ _ a e))
    · exact Or.inr (Or.inr (key _ _ a e))

end NormalSurfaces.Knottedness
