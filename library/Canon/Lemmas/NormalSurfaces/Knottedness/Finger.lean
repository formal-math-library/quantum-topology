/-
A curve of a least surface crossing a bridge crosses no lake at its ends.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.CurveBand
import Canon.Lemmas.NormalSurfaces.Knottedness.EdgeEnds
import Canon.Lemmas.NormalSurfaces.Knottedness.GoodStage
import Canon.Lemmas.NormalSurfaces.Knottedness.NearBand
import Canon.Lemmas.NormalSurfaces.Knottedness.VertexDisc

/-!
# Fingers

At the end of a bridge on the boundary all regions round the bridge are glued and one lake follows
at every tail. If a curve crosses the bridge and a lake at its end, the surface may be banded to
the link of that vertex, and the curve then crosses the bridge twice in a row. Deleting these two
points keeps the cost and leaves fewer points on bridges.

## Main results

* `PatternedComplex.isBridge_iff_endSetoid`: the bridges at such a vertex.
* `PatternedComplex.Pattern.IsLeastSurface.not_finger`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles

variable {C : PatternedComplex}

/-- An edge from a bridge is a bridge from both ends. -/
theorem IsBridge.flip {e : Fin C.size} (h : C.IsBridge e) : C.IsBridge (C.flip e) :=
  ⟨h.2, by rw [C.flip_flip]; exact h.1⟩

/-- The other two darts at the tail of a bridge are none, and one of them is of a lake or cap. -/
theorem IsBridge.not_rot (hcap : C.IsVertexCapped) {b : Fin C.size} (h : C.IsBridge b) :
    C.kind (C.rot b) = .glued ∧ C.kind (C.rot (C.rot b)) ≠ .glued ∧ ¬ C.IsBridge (C.rot b) ∧
      ¬ C.IsBridge (C.rot (C.rot b)) := by
  have h₁ : C.kind (C.rot b) = .glued := (kind_rot b).trans h.2
  have h₂ : C.kind (C.rot (C.rot b)) ≠ .glued :=
    (hcap b).resolve_left (not_not.2 h.1) |>.resolve_left (not_not.2 h₁)
  exact ⟨h₁, h₂, fun e => h₂ ((kind_rot _).trans e.2), fun e => h₂ e.1⟩

/-- Two ends of one edge at one vertex are joined through the gluing. -/
theorem vertexSetoid_of_endSetoid {d e : Fin C.size} (h : C.endSetoid d e) :
    C.vertexSetoid d e := by
  induction h with
  | rel x y hxy =>
    obtain ⟨hk, rfl⟩ := hxy
    refine Setoid.trans' _ (Relation.EqvGen.rel _ _ (Or.inr ⟨hk, rfl⟩)) ?_
    exact Setoid.symm' _ (vertexSetoid_rot _)
  | refl x => exact Setoid.refl' _ x
  | symm _ _ _ ih => exact Setoid.symm' _ ih
  | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'

variable (hcap : C.IsVertexCapped) (hst : C.HasSteadyBridges) {x : Fin C.size}
  (hx : C.IsBridge x)

section
include hst hx

/-- The ends of a bridge are ends of bridges. -/
theorem isBridge_of_endSetoid {e : Fin C.size} (h : C.endSetoid x e) : C.IsBridge e := by
  have hle : C.endSetoid ≤ Setoid.ker C.IsBridge := fun a b hab => by
    induction hab with
    | rel a b hab =>
      obtain ⟨hk, rfl⟩ := hab
      refine propext ⟨fun e => ⟨(hst a hk).trans e.2, by rw [C.flip_flip, C.kind_glue, hk]⟩,
        fun e => ⟨hk, (hst a hk).symm.trans e.1⟩⟩
    | refl => rfl
    | symm _ _ _ ih => exact Eq.symm ih
    | trans _ _ _ _ _ ih ih' => exact Eq.trans ih ih'
  exact cast (hle h : C.IsBridge x = C.IsBridge e) hx

end

include hcap hst hx

/-- At the end of a bridge every tail has a dart of that end. -/
theorem exists_endSetoid_of_vertexSetoid {e : Fin C.size} (h : C.vertexSetoid x e) :
    ∃ b, C.endSetoid x b ∧ (e = b ∨ e = C.rot b ∨ e = C.rot (C.rot b)) := by
  let K : Fin C.size → Prop := fun d =>
    ∃ b, C.endSetoid x b ∧ (d = b ∨ d = C.rot b ∨ d = C.rot (C.rot b))
  have hrot : ∀ d, K d → K (C.rot d) := by
    rintro d ⟨b, hb, e | e | e⟩ <;> rw [e]
    exacts [⟨b, hb, Or.inr (Or.inl rfl)⟩, ⟨b, hb, Or.inr (Or.inr rfl)⟩,
      ⟨b, hb, Or.inl (C.rot_rot_rot b)⟩]
  have hglue : ∀ d, C.kind d = .glued → K d → K (C.next (C.glue d)) := by
    intro d hk ⟨b, hb, hd⟩
    have hbb := isBridge_of_endSetoid hst hx hb
    rcases hd with rfl | rfl | rfl
    · exact ⟨C.flip (C.glue d), Setoid.trans' _ hb (Relation.EqvGen.rel _ _ ⟨hk, rfl⟩),
        Or.inr (Or.inl rfl)⟩
    · refine ⟨C.glue (C.flip b), Setoid.trans' _ hb (Setoid.symm' _ (Relation.EqvGen.rel _ _
        ⟨(C.kind_glue _).trans hbb.2, by rw [C.glue_glue, C.flip_flip]⟩)), Or.inl ?_⟩
      have := C.next_glue_next (C.flip b) hbb.2
      rwa [C.flip_flip] at this
    · exact absurd hk (hbb.not_rot hcap).2.1
  have hle : ∀ d d', C.vertexSetoid d d' → (K d ↔ K d') := fun d d' hdd => Iff.of_eq
    (eq_of_vertexSetoid (g := K) (fun a => propext ⟨fun h => by
      have := hrot _ (hrot _ h)
      rwa [C.rot_rot_rot] at this, hrot a⟩) (fun a hk => propext ⟨fun h => by
      have := hglue _ (kind_next_glue hk) h
      rwa [next_glue_next_glue hk] at this, hglue a hk⟩) hdd)
  exact (hle x e h).1 ⟨x, Setoid.refl' _ x, Or.inl rfl⟩

/-- **The bridges at the end of a bridge** are those of its end. -/
theorem isBridge_iff_endSetoid {e : Fin C.size} (h : C.vertexSetoid x e) :
    C.IsBridge e ↔ C.endSetoid x e := by
  refine ⟨fun he => ?_, isBridge_of_endSetoid hst hx⟩
  obtain ⟨b, hb, rfl | rfl | rfl⟩ := exists_endSetoid_of_vertexSetoid hcap hst hx h
  · exact hb
  · exact absurd he ((isBridge_of_endSetoid hst hx hb).not_rot hcap).2.2.1
  · exact absurd he ((isBridge_of_endSetoid hst hx hb).not_rot hcap).2.2.2

/-- No pattern starts at the end of a bridge. -/
theorem mark_eq_false_of_vertexSetoid
    (hmark : ∀ d, C.mark d = true → C.kind d = .lake ∧ C.kind (C.flip d) = .lake) {e : Fin C.size}
    (h : C.vertexSetoid x e) : C.mark e = false := by
  refine Bool.eq_false_iff.2 fun he => ?_
  obtain ⟨b, hb, rfl | rfl | rfl⟩ := exists_endSetoid_of_vertexSetoid hcap hst hx h
  all_goals have hbb := isBridge_of_endSetoid hst hx hb
  · exact absurd ((hmark _ he).1.symm.trans hbb.1) (by decide)
  · exact absurd ((hmark _ he).1.symm.trans (hbb.not_rot hcap).1) (by decide)
  · refine absurd ((hmark _ he).2.symm.trans ?_) (show RegionKind.lake ≠ RegionKind.glued by decide)
    rw [← kind_rot, C.rot_rot_rot]
    exact hbb.1

namespace Pattern

variable {P : C.Pattern}

omit hcap hst hx in
open Classical in
/-- When a curve crosses a bridge and a lake at its end, the curve of the first point on the bridge
has a first point there. -/
theorem IsLeastSurface.exists_isFirst_sameCurve (h : P.IsLeastSurface) (hC : C.IsGoodStage)
    {i : Fin (P.count x)} (hk : C.kind (C.rot (C.rot x)) = .lake)
    {u : Point P.count} (hu : C.SameRegion (C.rot (C.rot x)) u.1)
    (hsame : P.SameCurve ⟨x, i⟩ u) :
    ∃ c, P.SameCurve ⟨x, ⟨0, i.pos⟩⟩ c ∧ C.SameRegion (C.rot (C.rot x)) c.1 ∧
      P.IsFirst (C.rot (C.rot x)) c := by
  set a := C.rot (C.rot x) with ha
  have hrxa : C.rot.SameCycle x a := sameCycle_rot_iff.2 (Or.inr (Or.inr rfl))
  -- the curve of the first point on the bridge crosses the lake too
  let z₀ : Point P.count := ⟨x, ⟨0, i.pos⟩⟩
  obtain ⟨w, hw, hwa⟩ : ∃ w, P.SameCurve z₀ w ∧ C.SameRegion a w.1 := by
    by_cases hs : P.SameCurve z₀ ⟨x, i⟩
    · exact ⟨u, hs.trans hsame, hu⟩
    obtain ⟨ℓ, hℓ⟩ := exists_curveLabel hC.spherical z₀
    have hne := h.ne_of_dart hC.spherical hℓ (d := x) (i := i) (j := ⟨0, i.pos⟩) (Nat.zero_le _)
      (SameCurve.refl _)
    rw [← hℓ.eq_of_sameCurve' hs hsame, ← hℓ.apply_tail_eq hrxa] at hne
    obtain ⟨v, hv, hva, -⟩ := hℓ.exists_before hu hne
    exact ⟨v, hv, hva⟩
  -- its first point there
  obtain ⟨c, hc, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun r => P.SameCurve z₀ r ∧ C.SameRegion a r.1) (rimPos a)
    ⟨w, by simp [hw, hwa]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc hmin
  obtain ⟨hsc, hca⟩ := hc
  have hfirst : P.IsFirst a c := ⟨hca, fun r hr hlt => by
    by_contra hle
    have hS : ¬ P.SameCurve r c := fun e =>
      (not_le.2 hlt) (hmin r ⟨hsc.trans e.symm, hr⟩)
    obtain ⟨ℓ, hℓ⟩ := exists_curveLabel hC.spherical r
    have hne : rimPos a c < rimPos a (P.arc r) := by
      refine lt_of_le_of_ne (not_lt.1 hle) fun e => hS ?_
      rw [eq_of_rimPos_eq hca (hr.trans (P.sameRegion_arc r)) e]
      exact P.sameCurve_arc r
    have := h.ne_of_lake hC.spherical hℓ hk hca hr (SameCurve.refl r) hlt.le hne
    rw [← hℓ.eq_of_sameCurve' hS (hsc.symm : P.SameCurve c z₀), hℓ.apply_tail_eq hrxa] at this
    obtain ⟨v, hv, hvx, hle'⟩ := hℓ.exists_before (a := x) (z := z₀) (Perm.SameCycle.refl _ _) this
    have hz1 : rimPos x z₀ = 1 := rimPos_self z₀
    have hv1 : 1 ≤ rimPos x v := by unfold rimPos; omega
    have hv0 : v = z₀ := eq_of_rimPos_eq hvx (Perm.SameCycle.refl _ _) (by omega)
    exact hS ((hv0 ▸ hv).trans hsc)⟩
  exact ⟨c, hsc, hca, hfirst⟩

omit hcap hst hx in
/-- The link of the vertex may be banded to the surface at a first point on its lake. -/
theorem isBandable_vertexDisc (hC : C.IsGoodStage) {a : Fin C.size} (hk : C.kind a = .lake)
    {c : Point P.count} (hca : C.SameRegion a c.1) (hfirst : P.IsFirst a c) :
    (beside (isOuter_vertexDisc hC.separateCaps hC.regular hk) P).IsBandable
      (outerPoint (isOuter_vertexDisc hC.separateCaps hC.regular hk)
        (vertexPoint hC.separateCaps hC.regular hk (Setoid.refl' _ a)))
      (innerPoint (isOuter_vertexDisc hC.separateCaps hC.regular hk) c) := by
  have hva : C.vertexSetoid a a := Setoid.refl' _ a
  let hD := isOuter_vertexDisc hC.separateCaps hC.regular hk
  let q₀ := vertexPoint hC.separateCaps hC.regular hk hva
  have hlo₀ : q₀.2.1 < vertexLow a q₀.1 := by
    show 0 < vertexLow a a
    simp [vertexLow]
  obtain ⟨hh, harc⟩ := arc_vertexPoint hC.separateCaps hC.regular hk hva
  have hpos := fun {y : Point P.count} => rimPos_outerPoint_lt (P := P) hD (a := a) (q := q₀)
    rfl hlo₀ (x := y)
  refine isBandable_beside hD (a := a) (q := q₀) (c := c) (by rw [hk]; decide)
      (Perm.SameCycle.refl _ _) hfirst
    (Or.inl fun y hy => hpos hy) fun e => ?_
  rw [harc] at e
  have hnext : C.next (C.next.symm a) = a := Equiv.apply_symm_apply _ _
  have hreg : C.SameRegion a (C.next.symm a) := by
    conv_lhs => rw [← hnext]
    exact (sameRegion_iterate_next 1 _).symm
  have hlast : vertexLow a (C.next.symm a) ≤ (headPoint (tail := C.vertexSetoid a) hh).2.1 := by
    show _ ≤ markCount _ _ (C.next.symm a) - 1
    have hc := count_vertexDisc hC.separateCaps hC.regular hk (C.next.symm a)
    rw [hnext] at hc
    have h1 : vertexLow a a = 1 := by simp [vertexLow]
    rw [h1] at hc
    exact Nat.le_sub_one_of_lt (lt_of_lt_of_eq (Nat.lt_succ_self _) hc.symm)
  have := rimPos_innerPoint_lt (P := P) hD (q := headPoint hh) hnext hlast hca
  have := hpos hca
  have e' := (between_place_iff (p := outerPoint hD q₀) (q := innerPoint hD c)
    (r := outerPoint hD (headPoint hh)) (d := a) (Perm.SameCycle.refl _ _) hca hreg).1 e
  omega

omit hcap hst hx in
open Classical in
/-- The link of a vertex at the end of a bridge has no crossings. -/
theorem crossings_vertexDisc_eq_zero (hC : C.IsGoodStage) (hx : C.IsBridge x) {a : Fin C.size}
    (hk : C.kind a = .lake) (hvx : C.vertexSetoid a x) :
    (vertexDisc hC.separateCaps hC.regular hk).crossings = 0 := by
  set D := vertexDisc hC.separateCaps hC.regular hk
  have hVx : ∀ {e}, C.vertexSetoid a e ↔ C.vertexSetoid x e := fun {e} =>
    ⟨Setoid.trans' _ (Setoid.symm' _ hvx), Setoid.trans' _ hvx⟩
  have hnextflip : ∀ e, C.vertexSetoid a (C.next e) ↔ C.vertexSetoid a (C.flip e) := fun e =>
    ((isRunMarking_vertex hC.separateCaps hC.regular hk).tail_flip e).symm
  show (∑ d with _, D.count d) / 2 = 0
  suffices hzero : ∀ d, C.mark d = true → D.count d = 0 by
    rw [Finset.sum_eq_zero fun d hd => hzero d (Finset.mem_filter.1 hd).2.1, Nat.zero_div]
  intro d hd
  rw [count_vertexDisc]
  have h₀ := mark_eq_false_of_vertexSetoid (e := d) hC.capped hC.steady hx hC.marksOnSeams
  have h₁ := mark_eq_false_of_vertexSetoid (e := C.flip d) hC.capped hC.steady hx hC.marksOnSeams
  rw [C.mark_flip] at h₁
  simp only [vertexLow]
  simp only [hnextflip]
  simp only [hVx]
  rw [if_neg fun e => Bool.false_ne_true ((h₀ e).symm.trans hd),
    if_neg fun e => Bool.false_ne_true ((h₁ e).symm.trans hd)]

omit hcap hst hx in
open Classical in
/-- The link of a vertex at the end of a bridge meets that bridge once and no other. -/
theorem count_vertexDisc_of_isBridge (hC : C.IsGoodStage) (hx : C.IsBridge x) {a : Fin C.size}
    (hk : C.kind a = .lake) (hvx : C.vertexSetoid a x) {e : Fin C.size} (he : C.IsBridge e) :
    (vertexDisc hC.separateCaps hC.regular hk).count e =
      if circleSetoid C.flip C.glue x e then 1 else 0 := by
  have hVx : ∀ {e}, C.vertexSetoid a e ↔ C.vertexSetoid x e := fun {e} =>
    ⟨Setoid.trans' _ (Setoid.symm' _ hvx), Setoid.trans' _ hvx⟩
  have hnextflip : ∀ e, C.vertexSetoid a (C.next e) ↔ C.vertexSetoid a (C.flip e) := fun e =>
    ((isRunMarking_vertex hC.separateCaps hC.regular hk).tail_flip e).symm
  rw [count_vertexDisc]
  have h₀ : C.vertexSetoid a e ↔ C.endSetoid x e := hVx.trans
    ⟨fun h => (isBridge_iff_endSetoid hC.capped hC.steady hx h).1 he,
      fun h => vertexSetoid_of_endSetoid h⟩
  have h₁ : C.vertexSetoid a (C.next e) ↔ C.endSetoid x (C.flip e) :=
    (hnextflip e).trans (hVx.trans
      ⟨fun h => (isBridge_iff_endSetoid hC.capped hC.steady hx h).1 he.flip,
        fun h => vertexSetoid_of_endSetoid h⟩)
  simp only [vertexLow, h₀, h₁]
  by_cases hc : circleSetoid C.flip C.glue x e
  · rw [if_pos hc]
    have hne : C.endSetoid x e → ¬ C.endSetoid x (C.flip e) := fun h h' =>
      not_endSetoid_flip_self e (Setoid.trans' _ (Setoid.symm' _ h) h')
    rcases endSetoid_or_flip hc with h | h
    · rw [if_pos h, if_neg (hne h)]
    · have h' : C.endSetoid x (C.flip e) := C.flip_flip x ▸ endSetoid_flip h
      rw [if_pos h', if_neg fun h => hne h h']
  · have hedge := fun {y} (hy : C.endSetoid x y) => circleSetoid_of_endSetoid hy
    rw [if_neg hc, if_neg fun h => hc (hedge h), if_neg fun h => hc ?_]
    exact Setoid.trans' _ (hedge h) (Setoid.symm' _ (circleSetoid_left C.flip C.glue e))

omit hcap hst hx in
open Classical in
/-- **A curve of a least surface crossing a bridge crosses no lake at its ends.** -/
theorem IsLeastSurface.not_finger (h : P.IsLeastSurface) (hC : C.IsGoodStage)
    {i : Fin (P.count x)} (hx : C.IsBridge x) (hk : C.kind (C.rot (C.rot x)) = .lake)
    {u : Point P.count} (hu : C.SameRegion (C.rot (C.rot x)) u.1) :
    ¬ P.SameCurve ⟨x, i⟩ u := by
  intro hsame
  set a := C.rot (C.rot x) with ha
  let z₀ : Point P.count := ⟨x, ⟨0, i.pos⟩⟩
  obtain ⟨c, hsc, hca, hfirst⟩ := h.exists_isFirst_sameCurve hC hk hu hsame
  -- beside the link of the vertex
  have hva : C.vertexSetoid a a := Setoid.refl' _ a
  have hvx : C.vertexSetoid a x := by
    have := vertexSetoid_rot a
    rwa [ha, C.rot_rot_rot] at this
  let D := vertexDisc hC.separateCaps hC.regular hk
  let hD := isOuter_vertexDisc hC.separateCaps hC.regular hk
  let q₀ := vertexPoint hC.separateCaps hC.regular hk hva
  let q := vertexPoint hC.separateCaps hC.regular hk hvx
  have hband : (beside hD P).IsBandable (outerPoint hD q₀) (innerPoint hD c) :=
    isBandable_vertexDisc hC hk hca hfirst
  obtain ⟨s, hs, hn⟩ := h.1
  obtain ⟨t, ht, htn, htc⟩ : ∃ t, D.IsCoorientation t ∧ C.IsNull (D.signedCount t) ∧
      t q₀ ≠ s c := by
    have h₁ := isCoorientation_vertexDisc hC.separateCaps hC.regular hk
    have h₂ := isNull_signedCount_vertexDisc hC.separateCaps hC.regular hk
    by_cases e : markSide q₀ = s c
    · refine ⟨_, h₁.not, ?_, ?_⟩
      · have e' := signedCount_not D markSide
        rw [show D.signedCount (fun p => !markSide p) = -D.signedCount markSide from e']
        exact h₂.neg
      · show (!markSide q₀) ≠ s c
        rw [e]
        exact Bool.not_ne_self _
    · exact ⟨_, h₁, h₂, e⟩
  obtain ⟨vi, vo⟩ := besideSign_apply (P := P) hD s t
  have hsign : besideSign hD s t (outerPoint hD q₀) ≠ besideSign hD s t (innerPoint hD c) := by
    rw [vo, vi]
    exact htc
  have hkq : C.kind (outerPoint (P := P) hD q₀).1 ≠ .glued := by
    show C.kind a ≠ _
    rw [hk]
    decide
  have hW := isCoorientation_band (isCoorientation_beside hD hs ht) hband hsign
  have hcostW := cost_band_le_of_not_connected hband hkq (not_flagSetoid_beside hD c q₀)
  have hne : ¬ (beside hD P).SameCurve (outerPoint hD q₀) (innerPoint hD c) := fun e =>
    not_flagSetoid_beside hD c q₀ (flagSetoid_of_sameCurve e)
  obtain ⟨-, hkeep⟩ := sameCurve_band_of_not hband hkq hne
  have hqq : D.SameCurve q q₀ := by
    have hx₁ : C.vertexSetoid a (C.rot x) := Setoid.trans' _ hvx (vertexSetoid_rot x)
    exact (sameCurve_vertexPoint_rot hC.separateCaps hC.regular hk hvx hx₁).trans
      (sameCurve_vertexPoint_rot hC.separateCaps hC.regular hk hx₁ hva)
  have hpair : (band hband).SameCurve (outerPoint hD q) (innerPoint hD z₀) :=
    (hkeep (sameCurve_outerPoint hD hqq)).trans ((sameCurve_band_self hband hkq).trans
      (hkeep (sameCurve_innerPoint hD (hsc.symm : P.SameCurve c z₀))))
  have hlox : vertexLow a x = 1 := by simp [vertexLow, hvx]
  obtain ⟨Q, t', ht', hsig, hdef, hcount⟩ := exists_deletePair hC.spherical hW
    (p := outerPoint hD q) (q := innerPoint hD z₀) rfl
    (show vertexLow a x + 0 = (if 0 < vertexLow a x then 0 else P.count x + 0) + 1 by
      rw [hlox]; rfl) hpair
  have hnQ : ¬ C.IsNull (Q.signedCount t') := by
    rw [hsig, show (band hband).signedCount (besideSign hD s t) =
      (beside hD P).signedCount (besideSign hD s t) from rfl, signedCount_beside]
    intro e
    have := e.sub htn
    rw [add_sub_cancel_right] at this
    exact hn this
  -- no marks at the vertex, and one point less on each dart of the bridge
  have hcr : D.crossings = 0 := crossings_vertexDisc_eq_zero hC hx hk hvx
  have hbr : ∀ e, C.IsBridge e →
      D.count e = if circleSetoid C.flip C.glue x e then 1 else 0 :=
    fun _ he => count_vertexDisc_of_isBridge hC hx hk hvx he
  have hcount' : ∀ e, Q.count e =
      if circleSetoid C.flip C.glue x e then P.count e + D.count e - 2
        else P.count e + D.count e := fun e => hcount e
  refine h.false_of_rank_lt ht' hnQ (rank_lt_of_bridges_lt ?_ ?_)
  · have hle : Q.crossings ≤ (band hband).crossings := crossings_le_of_count_le fun e => by
      rw [hcount]
      split_ifs <;> omega
    have e₁ := cost_beside (P := P) hD
    have e₂ := cost_vertexDisc hC.separateCaps hC.regular hk hC.discLinks
    rw [hcr, Nat.cast_zero] at e₂
    have e₃ : D.cost = 0 := e₂
    have : Q.cost ≤ (band hband).cost := by
      unfold cost
      omega
    omega
  · refine Finset.sum_lt_sum (fun e he => ?_) ⟨x, by simp [hx], ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      rw [hcount', hbr e he]
      split_ifs <;> omega
    · rw [hcount', hbr x hx, if_pos (Setoid.refl' _ x), if_pos (Setoid.refl' _ x)]
      have := i.pos
      omega

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
