/-
Copies of faces of a labelling flow.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Labels.FaceBand
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Labels.FaceMap
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Labels.FlowFace

/-!
# Copies of faces

A copy of a positive face of the flow of a labelling is an image of its points under a map that
commutes with arcs, flips and inner gluing and on which a flow is the one of the face, plus the
name of the copy here less the name there. The face itself is one for the lower flow of the
others. When all of a copy is named it is a positive face with as many points; when it is named in
part, some of it is a face with fewer points.

## Main definitions

* `PatternedComplex.Pattern.faceSize`: the number of points of a face.
* `PatternedComplex.Pattern.IsLayer`: the copies.

## Main results

* `PatternedComplex.Pattern.IsLabelling.isLayer_id`: the face as a copy of itself.
* `PatternedComplex.Pattern.IsLayer.isLabelFace_image`: a copy that is all named.
* `PatternedComplex.Pattern.IsLayer.exists_smaller`: a copy that is named in part.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles FlagSurface

variable {C : PatternedComplex} (P : C.Pattern) (s s' ℓ ℓ' : Point P.count → Bool)

/-- The number of points of the face of a point. -/
noncomputable def faceSize (p₀ : Point P.count) : ℕ :=
  Nat.card {p // P.InLabelFace s ℓ p₀ p}

/-- A copy of a face: its map commutes with arcs, flips and inner gluing, and the flow on it is
that of the face plus the name here less the name there. -/
structure IsLayer (p₀ : Point P.count) (ψ : Point P.count → Point P.count) : Prop where
  /-- It follows the arcs. -/
  arc : ∀ p, P.InLabelFace s ℓ p₀ p → ψ (P.arc p) = P.arc (ψ p)
  /-- It follows the flips. -/
  flip : ∀ p, P.InLabelFace s ℓ p₀ p → ψ (P.flipPoint p) = P.flipPoint (ψ p)
  /-- It follows the gluing inside the face. -/
  glue : ∀ p, P.InLabelFace s ℓ p₀ p → P.InLabelFace s ℓ p₀ (P.gluePoint p) →
    ψ (P.gluePoint p) = P.gluePoint (ψ p)
  /-- It keeps the darts. -/
  fst : ∀ p, P.InLabelFace s ℓ p₀ p → (ψ p).1 = p.1
  /-- It takes different points to different points. -/
  injOn : ∀ p q, P.InLabelFace s ℓ p₀ p → P.InLabelFace s ℓ p₀ q → ψ p = ψ q → p = q
  /-- The flow on it. -/
  flow : ∀ p, P.InLabelFace s ℓ p₀ p → C.kind p.1 = .glued →
    P.labelFlow s' ℓ' (ψ p) = P.labelFlow s ℓ p + P.labelWeight ℓ' (ψ p) -
      P.labelWeight ℓ' (P.gluePoint (ψ p))

variable {P s s' ℓ ℓ'} {p₀ : Point P.count} {ψ : Point P.count → Point P.count}

/-- The face is its own copy for the lower flow of the others. -/
theorem IsLabelling.isLayer_id (p₀ : Point P.count) :
    P.IsLayer s (fun q => !s q) ℓ (fun q => !ℓ q) p₀ id where
  arc _ _ := rfl
  flip _ _ := rfl
  glue _ _ _ := rfl
  fst _ _ := rfl
  injOn _ _ _ _ e := e
  flow p _ hk := by
    have := labelFlow_add (s := s) (ℓ := ℓ) hk
    simp only [id_eq, labelFlow_not, labelWeight_not]
    omega

/-- Classes round the points of a face are no more than those round points that lie in it. -/
private theorem card_classes_le {r : Perm (Point P.count)}
    {V : Quotient (circleSetoid (FlagMove.componentPerm₁ P.arc P.flipPoint r p₀)
      (FlagMove.componentPerm₂ P.arc P.flipPoint r p₀)) → Prop}
    {W : Quotient (circleSetoid P.flipPoint r) → Prop}
    (hVW : ∀ x, V (Quotient.mk _ x) → W (Quotient.mk _ x.1)) :
    Nat.card {v // V v} ≤ Nat.card {v // W v ∧
      ∃ x, flagSetoid P.arc P.flipPoint r p₀ x ∧ Quotient.mk _ x = v} := by
  refine Nat.card_le_card_of_injective (fun v => ⟨Quotient.mk _ v.1.out.1,
    hVW _ (by rw [Quotient.out_eq]; exact v.2), v.1.out.1, v.1.out.2, rfl⟩) fun v w e => ?_
  refine Subtype.ext ?_
  rw [← Quotient.out_eq v.1, ← Quotient.out_eq w.1]
  refine Quotient.sound ?_
  show circleSetoid (P.flipPoint.subtypePerm _) (r.subtypePerm _) _ _
  rw [FlagMove.circleSetoid_subtypePerm]
  exact (Quotient.exact (congrArg Subtype.val e) : circleSetoid P.flipPoint r v.1.out.1 w.1.out.1)

/-- A function on a face that vanishes on its fixed points only at lakes without flow has at most
two ends and one mark in it. -/
private theorem IsLabelFace.card_ends_marks_le (hf : P.IsLabelFace s ℓ p₀)
    {c : FlagMove.Component P.arc P.flipPoint (P.labelCut s ℓ) p₀ → ℤ}
    (hc : ∀ x, FlagMove.componentPerm₂ P.arc P.flipPoint (P.labelCut s ℓ) p₀ x = x →
      (c x = 0 → P.gluePoint x.1 = x.1 ∧ P.labelFlow s ℓ x.1 = 0) ∧
      (c x ≠ 0 → P.labelFlow s ℓ x.1 ≠ 0)) :
    let r₁ := FlagMove.componentPerm₁ P.arc P.flipPoint (P.labelCut s ℓ) p₀
    let r₂ := FlagMove.componentPerm₂ P.arc P.flipPoint (P.labelCut s ℓ) p₀
    Nat.card {v : Quotient (circleSetoid r₁ r₂) //
      (∃ x, Quotient.mk _ x = v ∧ r₂ x = x ∧ c x = 0) ∧
        ∃ y, Quotient.mk _ y = v ∧ r₂ y = y ∧ c y ≠ 0} ≤ 2 ∧
    Nat.card {v : Quotient (circleSetoid r₁ r₂) //
      ∃ x, Quotient.mk _ x = v ∧ r₂ x = x ∧ c x = 0 ∧ C.mark x.1.1 = true ∧
        ∀ z, circleSetoid r₁ r₂ x z → P.labelFlow s ℓ z.1 = 0} ≤ 1 := by
  intro r₁ r₂
  let r := P.labelCut s ℓ
  have hv : ∀ {x y}, circleSetoid r₁ r₂ x y → circleSetoid P.flipPoint r x.1 y.1 :=
    NormalSurfaces.circleSetoid_map Subtype.val (fun _ => rfl) fun _ => rfl
  refine ⟨le_trans (card_classes_le
    (W := IsLakeEnd P.flipPoint P.gluePoint r (P.labelFlow s ℓ)) ?_) hf.ends,
    le_trans (card_classes_le (W := IsLakeMark P.flipPoint P.gluePoint r (P.labelFlow s ℓ)
      fun p => C.mark p.1 = true) ?_) hf.marks⟩
  · rintro x ⟨⟨y, hy, hfy, hcy⟩, z, hz, hfz, hcz⟩
    obtain ⟨e₁, e₂⟩ := (hc y hfy).1 hcy
    exact ⟨⟨y.1, Quotient.sound (hv (Quotient.exact hy)), e₁, e₂⟩,
      z.1, Quotient.sound (hv (Quotient.exact hz)), (hc z hfz).2 hcz⟩
  · rintro x ⟨y, hy, hfy, hcy, hmy, hall⟩
    obtain ⟨e₁, e₂⟩ := (hc y hfy).1 hcy
    refine ⟨⟨y.1, Quotient.sound (hv (Quotient.exact hy)), e₁, e₂, hmy⟩, fun z hz => ?_⟩
    have hzx : circleSetoid P.flipPoint r z x.1 := Quotient.exact hz
    have hzA : P.InLabelFace s ℓ p₀ z := Setoid.trans' _ x.2 (Setoid.symm' _
      ((circleSetoid_le (flagSetoid_apply₁ _ _ _) (flagSetoid_apply₂ _ _ _)) hzx))
    refine hall ⟨z, hzA⟩ (Setoid.trans' _ (Quotient.exact hy) ?_)
    show circleSetoid (P.flipPoint.subtypePerm _) (r.subtypePerm _) x ⟨z, hzA⟩
    rw [FlagMove.circleSetoid_subtypePerm]
    exact Setoid.symm' _ hzx

/-- A circle on which two maps agree is a circle of both. -/
private theorem circleSetoid_of_uncut {X : Type*} {r₁ r₂ r₂' : Perm X}
    (hr₂ : ∀ x, r₂ (r₂ x) = x) {x y : X}
    (heq : ∀ w, circleSetoid r₁ r₂' x w → r₂' w = r₂ w) (hxy : circleSetoid r₁ r₂ x y) :
    circleSetoid r₁ r₂' x y := by
  suffices ∀ u v, circleSetoid r₁ r₂ u v →
      (circleSetoid r₁ r₂' x u ↔ circleSetoid r₁ r₂' x v) from
    (this x y hxy).1 (Setoid.refl' _ x)
  intro u v huv
  induction huv with
  | rel u v huv =>
    rcases huv with rfl | rfl
    · exact ⟨fun e => Setoid.trans' _ e (circleSetoid_left _ _ _),
        fun e => Setoid.trans' _ e (Setoid.symm' _ (circleSetoid_left _ _ _))⟩
    · have st : ∀ w, circleSetoid r₁ r₂' x w → circleSetoid r₁ r₂' x (r₂ w) := fun w hw =>
        heq w hw ▸ Setoid.trans' _ hw (circleSetoid_right r₁ r₂' w)
      exact ⟨st u, fun e => by simpa only [hr₂] using st _ e⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

namespace IsLayer

variable (hl : P.IsLayer s s' ℓ ℓ' p₀ ψ) (h : P.IsLabelling ℓ) (h' : P.IsLabelling ℓ')
  (hA : IsArcSystem P.arc) (hs : P.IsCoorientation s) (hs' : P.IsCoorientation s')

include hl

/-- A copy keeps lakes and glued regions. -/
theorem kind_eq {p : Point P.count} (hp : P.InLabelFace s ℓ p₀ p) :
    C.kind (ψ p).1 = C.kind p.1 := by
  rw [hl.fst p hp]

/-- Outside glued regions a copy has no flow and stays under the gluing. -/
theorem of_not_glued {p : Point P.count} (hp : P.InLabelFace s ℓ p₀ p)
    (hk : C.kind p.1 ≠ .glued) :
    P.gluePoint (ψ p) = ψ p ∧ P.labelFlow s' ℓ' (ψ p) = 0 :=
  ⟨P.gluePoint_eq_self (by rwa [hl.kind_eq hp]), labelFlow_eq_zero (by rwa [hl.kind_eq hp])⟩

include h h' hA hs hs'

/-- **A copy that is all named is a positive face** with as many points. -/
theorem isLabelFace_image (hf : P.IsLabelFace s ℓ p₀)
    (hpos : ∀ q, P.InLabelFace s ℓ p₀ q → 0 ≤ P.labelFlow s ℓ q)
    (hG : ∀ q, P.InLabelFace s ℓ p₀ q → ℓ' (ψ q) = true) :
    P.IsLabelFace s' ℓ' (ψ p₀) ∧
      (∀ q, P.InLabelFace s' ℓ' (ψ p₀) q ↔ ∃ p, P.InLabelFace s ℓ p₀ p ∧ ψ p = q) ∧
      (∀ q, P.InLabelFace s' ℓ' (ψ p₀) q → 0 ≤ P.labelFlow s' ℓ' q) ∧
      P.faceSize s' ℓ' (ψ p₀) = P.faceSize s ℓ p₀ := by
  have hw : ∀ q, P.InLabelFace s ℓ p₀ q → (P.labelWeight ℓ' (ψ q) : ℤ) = 1 := fun q hq => by
    simp [labelWeight, hG q hq]
  have hin : ∀ q, P.InLabelFace s ℓ p₀ q → P.labelFlow s ℓ q = 0 →
      P.labelFlow s' ℓ' (ψ q) = 0 := by
    intro q hq h0
    by_cases hk : C.kind q.1 = .glued
    · have hg := (h.inLabelFace_gluePoint hA hs h0).2 hq
      rw [hl.flow q hq hk, h0, ← hl.glue q hq hg, hw _ hg, hw q hq]
      rfl
    · exact (hl.of_not_glued hq hk).2
  have hle : ∀ q, P.InLabelFace s ℓ p₀ q → P.labelFlow s ℓ q ≤ P.labelFlow s' ℓ' (ψ q) := by
    intro q hq
    by_cases hk : C.kind q.1 = .glued
    · have : P.labelWeight ℓ' (P.gluePoint (ψ q)) ≤ 1 := by unfold labelWeight; split <;> omega
      rw [hl.flow q hq hk, hw q hq]
      omega
    · rw [labelFlow_eq_zero hk, (hl.of_not_glued hq hk).2]
  have hzero : ∀ q, P.InLabelFace s ℓ p₀ q →
      (P.labelFlow s' ℓ' (ψ q) = 0 ↔ P.labelFlow s ℓ q = 0) := fun q hq =>
    ⟨fun e => by have := hle q hq; have := hpos q hq; omega, hin q hq⟩
  have hcut : ∀ q, P.InLabelFace s ℓ p₀ q → ψ (P.labelCut s ℓ q) = P.labelCut s' ℓ' (ψ q) := by
    intro q hq
    rw [h.labelCut_apply hA hs, h'.labelCut_apply hA hs']
    simp only [hzero q hq]
    split
    next h0 =>
      by_cases hk : C.kind q.1 = .glued
      · exact hl.glue q hq ((h.inLabelFace_gluePoint hA hs h0).2 hq)
      · rw [P.gluePoint_eq_self hk, (hl.of_not_glued hq hk).1]
    next => rfl
  have hset : ∀ q, P.InLabelFace s' ℓ' (ψ p₀) q ↔ ∃ p, P.InLabelFace s ℓ p₀ p ∧ ψ p = q :=
    fun q => ⟨exists_preimage_of_flagSetoid hl.arc hl.flip hcut,
      fun ⟨p, hp, e⟩ => e ▸ flagSetoid_of_preimage hl.arc hl.flip hcut hp⟩
  refine ⟨IsSignedFace.map hf ψ hl.arc hl.flip hcut hl.injOn
    (fun q hq e => ?_) hzero
    (fun q hq _ e => by rwa [hl.fst q hq] at e)
    (Or.inl fun q hq => (hpos q hq).trans (hle q hq)), hset, fun q hq => ?_, ?_⟩
  · by_contra hne
    refine gluePoint_ne_iff.2 ?_ e
    rw [hl.kind_eq hq]
    exact gluePoint_ne_iff.1 hne
  · obtain ⟨p, hp, rfl⟩ := (hset q).1 hq
    exact (hpos p hp).trans (hle p hp)
  · refine (Nat.card_eq_of_bijective (fun q : {q // P.InLabelFace s ℓ p₀ q} =>
      (⟨ψ q.1, (hset _).2 ⟨q.1, q.2, rfl⟩⟩ : {q // P.InLabelFace s' ℓ' (ψ p₀) q}))
      ⟨fun a b e => Subtype.ext (hl.injOn _ _ a.2 b.2 (congrArg Subtype.val e)), ?_⟩).symm
    rintro ⟨q, hq⟩
    obtain ⟨p, hp, rfl⟩ := (hset q).1 hq
    exact ⟨⟨p, hp⟩, rfl⟩

omit hs' in
/-- A copy with no change of name across the inner gluing has one name. -/
private theorem name_eq (hconst : ∀ q, P.InLabelFace s ℓ p₀ q → P.labelFlow s ℓ q = 0 →
      (P.labelWeight ℓ' (ψ q) : ℤ) - P.labelWeight ℓ' (P.gluePoint (ψ q)) = 0)
    {a b : Point P.count} (ha : P.InLabelFace s ℓ p₀ a) (hb : P.InLabelFace s ℓ p₀ b) :
    ℓ' (ψ a) = ℓ' (ψ b) := by
  refine (h.forall_inLabelFace hA hs (Q := fun q => ℓ' (ψ q) = ℓ' (ψ a))
    (fun q hq e => by rw [hl.arc q hq, h'.arc, e])
    (fun q hq e => by rw [hl.flip q hq, h'.flip, e]) (fun q hq h0 e => ?_) ha rfl hb).symm
  have h1 := hconst q hq h0
  rw [hl.glue q hq ((h.inLabelFace_gluePoint hA hs h0).2 hq), ← e]
  revert h1
  simp only [labelWeight]
  cases ℓ' (ψ q) <;> cases ℓ' (P.gluePoint (ψ q)) <;> simp

/-- The change of the name of a copy across the inner gluing of a face, and one on the frontier. -/
private def nameChange (P : C.Pattern) (s ℓ ℓ' : Point P.count → Bool)
    (ψ : Point P.count → Point P.count) (q : Point P.count) : ℤ :=
  if P.labelFlow s ℓ q = 0 then P.labelWeight ℓ' (ψ q) - P.labelWeight ℓ' (P.gluePoint (ψ q))
  else 1

omit h h' hA hs hs' in
/-- Off glued regions there is no change. -/
private theorem nameChange_eq_zero {q : Point P.count} (hq : P.InLabelFace s ℓ p₀ q)
    (hk : C.kind q.1 ≠ .glued) : nameChange P s ℓ ℓ' ψ q = 0 := by
  simp only [nameChange, if_pos (labelFlow_eq_zero hk), (hl.of_not_glued hq hk).1, sub_self]

omit hl h' hs' in
/-- What the cut gluing moves is glued and without flow. -/
private theorem flow_eq_zero_of_moved
    {x : FlagMove.Component P.arc P.flipPoint (P.labelCut s ℓ) p₀}
    (hx : FlagMove.componentPerm₂ P.arc P.flipPoint (P.labelCut s ℓ) p₀ x ≠ x) :
    P.labelFlow s ℓ x.1 = 0 ∧ C.kind x.1.1 = .glued := by
  have h0 : P.labelFlow s ℓ x.1 = 0 :=
    by_contra fun h0 => hx (Subtype.ext ((h.labelCut_apply hA hs x.1).trans (if_neg h0)))
  exact ⟨h0, by_contra fun hk => hx (Subtype.ext (((h.labelCut_apply hA hs x.1).trans
    (if_pos h0)).trans (P.gluePoint_eq_self hk)))⟩

omit h' hs' in
/-- The name over the gluing is that of the glued point of the face. -/
private theorem weight_gluePoint (x : FlagMove.Component P.arc P.flipPoint (P.labelCut s ℓ) p₀)
    (h0 : P.labelFlow s ℓ x.1 = 0) : P.labelWeight ℓ' (P.gluePoint (ψ x.1)) =
      P.labelWeight ℓ' (ψ (FlagMove.componentPerm₂ P.arc P.flipPoint (P.labelCut s ℓ) p₀ x).1) := by
  rw [show (FlagMove.componentPerm₂ P.arc P.flipPoint (P.labelCut s ℓ) p₀ x).1 = P.gluePoint x.1
    from (h.labelCut_apply hA hs x.1).trans (if_pos h0),
    hl.glue x.1 x.2 ((h.inLabelFace_gluePoint hA hs h0).2 x.2)]

omit hs' in
/-- The change of the name is a flow on the face. -/
private theorem isFlowOn_nameChange :
    IsFlowOn (FlagMove.componentPerm₀ P.arc P.flipPoint (P.labelCut s ℓ) p₀)
      (FlagMove.componentPerm₁ P.arc P.flipPoint (P.labelCut s ℓ) p₀)
      (FlagMove.componentPerm₂ P.arc P.flipPoint (P.labelCut s ℓ) p₀)
      (fun x => nameChange P s ℓ ℓ' ψ x.1) (fun x => -(P.labelWeight ℓ' (ψ x.1) : ℤ)) := by
  refine ⟨fun x => ?_, fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · show nameChange P s ℓ ℓ' ψ (P.arc x.1) = nameChange P s ℓ ℓ' ψ x.1
    have hz : P.labelFlow s ℓ (P.arc x.1) = P.labelFlow s ℓ x.1 := (h.isFlowOn hA hs).apply₀ x.1
    simp only [nameChange, hz, hl.arc x.1 x.2, ← P.arc_gluePoint, labelWeight, h'.arc]
  · show -(P.labelWeight ℓ' (ψ (P.flipPoint x.1)) : ℤ) = -P.labelWeight ℓ' (ψ x.1)
    simp only [labelWeight, hl.flip x.1 x.2, h'.flip]
  · obtain ⟨h0, -⟩ := flow_eq_zero_of_moved h hA hs hx
    simp only [nameChange, if_pos h0, hl.weight_gluePoint h hA hs x h0]
    ring
  · simp only [nameChange]
    split
    next h0 => rw [hl.weight_gluePoint h hA hs x h0, hx, sub_self]
    next => exact zero_le_one

omit hs' in
/-- A component of the cut of the change of the name, of a copy named in part, has a change
inside the face. -/
private theorem exists_change_inside {a b : Point P.count} (ha : P.InLabelFace s ℓ p₀ a)
    (hb : P.InLabelFace s ℓ p₀ b) (hab : ℓ' (ψ a) ≠ ℓ' (ψ b))
    {r₂ : Perm (FlagMove.Component P.arc P.flipPoint (P.labelCut s ℓ) p₀)}
    (hr₂ : r₂ = FlagMove.componentPerm₂ P.arc P.flipPoint (P.labelCut s ℓ) p₀)
    {rK : Perm (FlagMove.Component P.arc P.flipPoint (P.labelCut s ℓ) p₀)}
    (hrK : ∀ x, rK x = if nameChange P s ℓ ℓ' ψ x.1 = 0 then r₂ x else x)
    (x₀ : FlagMove.Component P.arc P.flipPoint (P.labelCut s ℓ) p₀) :
    ∃ z, flagSetoid (FlagMove.componentPerm₀ P.arc P.flipPoint (P.labelCut s ℓ) p₀)
        (FlagMove.componentPerm₁ P.arc P.flipPoint (P.labelCut s ℓ) p₀) rK x₀ z ∧
      P.labelFlow s ℓ z.1 = 0 ∧ nameChange P s ℓ ℓ' ψ z.1 ≠ 0 := by
  by_contra hno
  push Not at hno
  let r₀ := FlagMove.componentPerm₀ P.arc P.flipPoint (P.labelCut s ℓ) p₀
  let r₁ := FlagMove.componentPerm₁ P.arc P.flipPoint (P.labelCut s ℓ) p₀
  let K := fun x => flagSetoid r₀ r₁ rK x₀ x
  have h2 : ∀ z, K z → K (r₂ z) := fun z hz => by
    by_cases h0 : P.labelFlow s ℓ z.1 = 0
    · have := Setoid.trans' _ hz (flagSetoid_apply₂ r₀ r₁ rK z)
      rwa [hrK, if_pos (hno z hz h0)] at this
    · rwa [show r₂ z = z from
        by_contra fun e => h0 (flow_eq_zero_of_moved h hA hs (hr₂ ▸ e)).1]
  have hinv : ∀ z, r₂ (r₂ z) = z := hr₂ ▸ (((h.isFlowOn hA hs).isBorderedSurface_cut
    P.isBorderedSurface).component p₀).invol₂
  let T := Setoid.ker K
  have hle : flagSetoid r₀ r₁ r₂ ≤ T := flagSetoid_le
    (fun z => propext (FlagMove.apply_mem_class_iff (flagSetoid_apply₀ r₀ r₁ rK) x₀ z).symm)
    (fun z => propext (FlagMove.apply_mem_class_iff (flagSetoid_apply₁ r₀ r₁ rK) x₀ z).symm)
    (fun z => propext ⟨h2 z, fun e => by simpa only [hinv] using h2 _ e⟩)
  refine hab (hl.name_eq h h' hA hs (fun q hq h0 => ?_) ha hb)
  have hall : K ⟨q, hq⟩ := cast (hle (hr₂ ▸ FlagMove.isConnected_component P.arc P.flipPoint
    (P.labelCut s ℓ) p₀ x₀ ⟨q, hq⟩)) (Setoid.refl' _ x₀)
  simpa only [nameChange, if_pos h0] using hno ⟨q, hq⟩ hall h0

omit hs' in
/-- A component with changes of one sign, one of them inside the face, is all named. -/
private theorem weight_eq_one
    {rK : Perm (FlagMove.Component P.arc P.flipPoint (P.labelCut s ℓ) p₀)}
    (hrK : ∀ x, rK x = if nameChange P s ℓ ℓ' ψ x.1 = 0 then
      FlagMove.componentPerm₂ P.arc P.flipPoint (P.labelCut s ℓ) p₀ x else x)
    {z : FlagMove.Component P.arc P.flipPoint (P.labelCut s ℓ) p₀}
    (hz0 : P.labelFlow s ℓ z.1 = 0) (hzne : nameChange P s ℓ ℓ' ψ z.1 ≠ 0)
    (hp : 0 ≤ nameChange P s ℓ ℓ' ψ z.1)
    {x : FlagMove.Component P.arc P.flipPoint (P.labelCut s ℓ) p₀}
    (hx : flagSetoid (FlagMove.componentPerm₀ P.arc P.flipPoint (P.labelCut s ℓ) p₀)
      (FlagMove.componentPerm₁ P.arc P.flipPoint (P.labelCut s ℓ) p₀) rK z x) :
    (P.labelWeight ℓ' (ψ x.1) : ℤ) = 1 := by
  let χ := fun y : FlagMove.Component P.arc P.flipPoint (P.labelCut s ℓ) p₀ =>
    (P.labelWeight ℓ' (ψ y.1) : ℤ)
  have hz1 : χ z = 1 := by
    simp only [χ, nameChange, if_pos hz0, labelWeight] at hp hzne ⊢
    split_ifs at hp hzne ⊢ <;> simp_all
  let T := Setoid.ker fun y => χ y = 1
  refine cast ((flagSetoid_le (r := T) (fun y => ?_) (fun y => ?_) fun y => ?_) hx) hz1
  · show (χ y = 1) = _
    simp only [χ, FlagMove.componentPerm₀, Perm.subtypePerm_apply, labelWeight, hl.arc y.1 y.2,
      h'.arc]
  · show (χ y = 1) = _
    simp only [χ, FlagMove.componentPerm₁, Perm.subtypePerm_apply, labelWeight, hl.flip y.1 y.2,
      h'.flip]
  · show (χ y = 1) = (χ (rK y) = 1)
    rw [hrK]
    split
    next h0 =>
      by_cases h1 : P.labelFlow s ℓ y.1 = 0
      · simp only [nameChange, if_pos h1, hl.weight_gluePoint h hA hs y h1] at h0
        simp only [χ]
        rw [show (P.labelWeight ℓ' (ψ y.1) : ℤ) = P.labelWeight ℓ' (ψ (FlagMove.componentPerm₂
          P.arc P.flipPoint (P.labelCut s ℓ) p₀ y).1) by omega]
      · rw [by_contra fun e => h1 (flow_eq_zero_of_moved h hA hs e).1]
    next => rfl

omit h h' hA hs hs' in
/-- Where the face has no flow, the flow on the copy is the change of the name. -/
private theorem labelFlow_image {q : Point P.count} (hq : P.InLabelFace s ℓ p₀ q)
    (h0 : P.labelFlow s ℓ q = 0) :
    P.labelFlow s' ℓ' (ψ q) = nameChange P s ℓ ℓ' ψ q := by
  by_cases hk : C.kind q.1 = .glued
  · rw [hl.flow q hq hk, h0, nameChange, if_pos h0]
    ring
  · rw [(hl.of_not_glued hq hk).2, hl.nameChange_eq_zero hq hk]

omit h h' hA hs hs' in
/-- A part of a copy that is closed under arcs, flips and a cut and misses a point is a face with
fewer points. -/
private theorem faceSize_image_lt
    {x₀ w : FlagMove.Component P.arc P.flipPoint (P.labelCut s ℓ) p₀}
    {rK : Perm (FlagMove.Component P.arc P.flipPoint (P.labelCut s ℓ) p₀)}
    (hcut : ∀ x, flagSetoid (FlagMove.componentPerm₀ P.arc P.flipPoint (P.labelCut s ℓ) p₀)
      (FlagMove.componentPerm₁ P.arc P.flipPoint (P.labelCut s ℓ) p₀) rK x₀ x →
        ψ (rK x).1 = P.labelCut s' ℓ' (ψ x.1))
    (hout : ¬ flagSetoid (FlagMove.componentPerm₀ P.arc P.flipPoint (P.labelCut s ℓ) p₀)
      (FlagMove.componentPerm₁ P.arc P.flipPoint (P.labelCut s ℓ) p₀) rK x₀ w) :
    P.faceSize s' ℓ' (ψ x₀.1) < P.faceSize s ℓ p₀ ∧
      ∀ q, P.InLabelFace s' ℓ' (ψ x₀.1) q → ∃ p, P.InLabelFace s ℓ p₀ p ∧ ψ p = q := by
  classical
  let Φ := FlagMove.Component P.arc P.flipPoint (P.labelCut s ℓ) p₀
  let K : Φ → Prop := fun x => flagSetoid (FlagMove.componentPerm₀ P.arc P.flipPoint
    (P.labelCut s ℓ) p₀) (FlagMove.componentPerm₁ P.arc P.flipPoint (P.labelCut s ℓ) p₀) rK x₀ x
  have hle : P.faceSize s' ℓ' (ψ x₀.1) ≤ Nat.card {x : Φ // K x} := by
    refine Nat.card_le_card_of_surjective (fun x : {x : Φ // K x} => (⟨ψ x.1.1,
      flagSetoid_of_preimage (ι := fun x : Φ => ψ x.1) (fun w _ => hl.arc w.1 w.2)
        (fun w _ => hl.flip w.1 w.2) hcut x.2⟩ : {q // P.InLabelFace s' ℓ' (ψ x₀.1) q})) ?_
    rintro ⟨q, hq⟩
    obtain ⟨x, hx, rfl⟩ := exists_preimage_of_flagSetoid (ι := fun x : Φ => ψ x.1)
      (fun w _ => hl.arc w.1 w.2) (fun w _ => hl.flip w.1 w.2) hcut hq
    exact ⟨⟨x, hx⟩, rfl⟩
  refine ⟨hle.trans_lt ?_, fun q hq => ?_⟩
  swap
  · obtain ⟨x, -, rfl⟩ := exists_preimage_of_flagSetoid (ι := fun x : Φ => ψ x.1)
      (fun w _ => hl.arc w.1 w.2) (fun w _ => hl.flip w.1 w.2) hcut hq
    exact ⟨x.1, x.2, rfl⟩
  have : Fintype Φ := Fintype.ofFinite Φ
  simp only [Nat.card_eq_fintype_card, faceSize]
  exact (Fintype.card_subtype_lt (p := K) hout).trans_le
    (Fintype.card_le_of_injective (fun x : Φ => (⟨x.1, x.2⟩ : {q // P.InLabelFace s ℓ p₀ q}))
      fun x y e => Subtype.ext (congrArg (fun q => q.1) e))

omit hl h h' hA hs hs' in
/-- The other side of a side with a value is outside a part where values have one sign. -/
private theorem not_other_side {X : Type*} {r₂ : X → X} {c : X → ℤ} {K : X → Prop} {z : X}
    (hsign : (∀ y, K y → 0 ≤ c y) ∨ ∀ y, K y → c y ≤ 0) (hneg : c (r₂ z) = -c z) (hne : c z ≠ 0)
    (hz : K z) : ¬ K (r₂ z) := fun hzK => by
  rcases hsign with hp | hn
  · have := hp z hz
    have := hp _ hzK
    omega
  · have := hn z hz
    have := hn _ hzK
    omega

/-- **A copy that is named in part holds a face with fewer points.** -/
theorem exists_smaller (hf : P.IsLabelFace s ℓ p₀)
    (hpos : ∀ q, P.InLabelFace s ℓ p₀ q → 0 ≤ P.labelFlow s ℓ q)
    {a b : Point P.count} (ha : P.InLabelFace s ℓ p₀ a) (hb : P.InLabelFace s ℓ p₀ b)
    (hab : ℓ' (ψ a) ≠ ℓ' (ψ b)) :
    ∃ p₁, P.IsLabelFace s' ℓ' p₁ ∧ P.faceSize s' ℓ' p₁ < P.faceSize s ℓ p₀ ∧
      ∀ q, P.InLabelFace s' ℓ' p₁ q → ∃ p, P.InLabelFace s ℓ p₀ p ∧ ψ p = q := by
  classical
  -- the face cut out, and the change of the name on it
  let r := P.labelCut s ℓ
  let Φ := FlagMove.Component P.arc P.flipPoint r p₀
  let r₀ : Perm Φ := FlagMove.componentPerm₀ P.arc P.flipPoint r p₀
  let r₁ : Perm Φ := FlagMove.componentPerm₁ P.arc P.flipPoint r p₀
  let r₂ : Perm Φ := FlagMove.componentPerm₂ P.arc P.flipPoint r p₀
  let cm : Φ → ℤ := fun x => nameChange P s ℓ ℓ' ψ x.1
  have hbd : IsBorderedSurface r₀ r₁ r₂ :=
    ((h.isFlowOn hA hs).isBorderedSurface_cut P.isBorderedSurface).component p₀
  have hflow := hl.isFlowOn_nameChange h h' hA hs
  have hne : ∃ x, cm x ≠ 0 := by
    by_contra hno
    push Not at hno
    refine hab (hl.name_eq h h' hA hs (fun q hq h0 => ?_) ha hb)
    simpa only [cm, nameChange, if_pos h0] using hno ⟨q, hq⟩
  -- ends and marks
  let m : Φ → Prop := fun x => C.mark x.1.1 = true ∧
    ∀ z, circleSetoid r₁ r₂ x z → P.labelFlow s ℓ z.1 = 0
  obtain ⟨hends, hmarks⟩ := hf.card_ends_marks_le (c := cm) fun x hfx => by
    constructor <;> intro hc
    · have h0 : P.labelFlow s ℓ x.1 = 0 :=
        by_contra fun h0 => by simp [cm, nameChange, h0] at hc
      exact ⟨(((h.labelCut_apply hA hs x.1).trans (if_pos h0)).symm).trans
        (congrArg Subtype.val hfx), h0⟩
    · refine fun h0 => hc ?_
      simp only [cm, nameChange, if_pos h0, hl.weight_gluePoint h hA hs x h0, hfx, sub_self]
  obtain ⟨x₀, hK⟩ := hflow.exists_isSignedFace (m := m) hbd
    (FlagMove.isConnected_component P.arc P.flipPoint r p₀) hne hends hmarks
    (Or.inl ⟨by rw [show FlagSurface.eulerChar r₀ r₁ r₂ = 1 from hf.eulerChar]; omega, le_rfl⟩)
  -- the smaller face
  let rK := cutPerm r₂ hbd.invol₂ cm
  let K : Φ → Prop := fun x => flagSetoid r₀ r₁ rK x₀ x
  have hrK : ∀ x, rK x = if cm x = 0 then r₂ x else x := fun x => by
    rw [cutPerm_apply]
    by_cases hx : r₂ x = x
    · simp [hx]
    · have : cm (r₂ x) = -cm x := hflow.apply₂ hbd.invol₂ hx
      simp [this]
  have hsign : (∀ y, K y → 0 ≤ cm y) ∨ ∀ y, K y → cm y ≤ 0 := hK.sign
  obtain ⟨z, hz, hz0, hzne⟩ := hl.exists_change_inside h h' hA hs ha hb hab rfl hrK x₀
  have hfrontier : ∀ x, K x → P.labelFlow s ℓ x.1 ≠ 0 →
      (∀ y, K y → 0 ≤ cm y) ∧ cm x = 1 ∧ 0 < P.labelFlow s' ℓ' (ψ x.1) := fun x hx h0 => by
    have hc1 : cm x = 1 := if_neg h0
    have hp : ∀ y, K y → 0 ≤ cm y := hsign.resolve_right fun hn => by
      have := hn x hx
      omega
    refine ⟨hp, hc1, ?_⟩
    have hk : C.kind x.1.1 = .glued := by_contra fun hk => h0 (labelFlow_eq_zero hk)
    have hw : (P.labelWeight ℓ' (ψ x.1) : ℤ) = 1 := hl.weight_eq_one h h' hA hs hrK hz0 hzne
      (hp z hz) (Setoid.trans' _ (Setoid.symm' _ hz) hx)
    have : P.labelWeight ℓ' (P.gluePoint (ψ x.1)) ≤ 1 := by unfold labelWeight; split <;> omega
    have := hpos x.1 x.2
    rw [hl.flow x.1 x.2 hk, hw]
    omega
  have hzero : ∀ x, K x → (P.labelFlow s' ℓ' (ψ x.1) = 0 ↔ cm x = 0) := fun x hx => by
    by_cases h0 : P.labelFlow s ℓ x.1 = 0
    · rw [hl.labelFlow_image x.2 h0]
    · obtain ⟨-, e₁, e₂⟩ := hfrontier x hx h0
      omega
  have hcut : ∀ x, K x → ψ (rK x).1 = P.labelCut s' ℓ' (ψ x.1) := fun x hx => by
    rw [hrK, h'.labelCut_apply hA hs']
    simp only [hzero x hx]
    split
    next hc =>
      have h0 : P.labelFlow s ℓ x.1 = 0 :=
        by_contra fun h0 => by simp [cm, nameChange, h0] at hc
      have hv₂ : (r₂ x).1 = P.gluePoint x.1 := (h.labelCut_apply hA hs x.1).trans (if_pos h0)
      rw [hv₂, hl.glue x.1 x.2 (hv₂ ▸ (r₂ x).2)]
    next => rfl
  refine ⟨ψ x₀.1, IsSignedFace.map hK (fun x => ψ x.1) (fun x _ => hl.arc x.1 x.2)
    (fun x _ => hl.flip x.1 x.2) hcut
    (fun x y _ _ e => Subtype.ext (hl.injOn _ _ x.2 y.2 e)) (fun x hx e => ?_) hzero
    (fun x hx hall e => ?_) ?_, ?_⟩
  · by_contra hne'
    exact gluePoint_ne_iff.2 (show C.kind (ψ x.1).1 = .glued by
      rw [hl.kind_eq x.2]; exact (flow_eq_zero_of_moved h hA hs hne').2) e
  · refine ⟨by rwa [hl.fst x.1 x.2] at e, fun y hy => ?_⟩
    -- without values in the corner it is the whole corner
    have hy0 := hall y (circleSetoid_of_uncut hbd.invol₂
      (fun w hw => by rw [hrK, if_pos (hall w hw)]) hy)
    by_contra h0
    simp [nameChange, h0] at hy0
  · rcases hsign with hp | hn
    · refine Or.inl fun x hx => ?_
      by_cases h0 : P.labelFlow s ℓ x.1 = 0
      · rw [hl.labelFlow_image x.2 h0]
        exact hp x hx
      · exact (hfrontier x hx h0).2.2.le
    · refine Or.inr fun x hx => ?_
      by_cases h0 : P.labelFlow s ℓ x.1 = 0
      · rw [hl.labelFlow_image x.2 h0]
        exact hn x hx
      · have := hn x hx
        have := (hfrontier x hx h0).2.1
        omega
  · -- the other side of a side with a value is outside
    have hmv : r₂ z ≠ z := fun e => hzne (by
      simp only [nameChange, if_pos hz0, hl.weight_gluePoint h hA hs z hz0]
      rw [show FlagMove.componentPerm₂ P.arc P.flipPoint (P.labelCut s ℓ) p₀ z = z from e,
        sub_self])
    have hout : ¬ K (r₂ z) := not_other_side hsign (hflow.apply₂ hbd.invol₂ hmv) hzne hz
    exact hl.faceSize_image_lt hcut hout

end IsLayer

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
