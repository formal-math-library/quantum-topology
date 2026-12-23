/-
The quads over the frontier of a band disc.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.Coherent
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.Plain
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.FrontierRims
import Canon.Lemmas.NormalSurfaces.Knottedness.Unglue

/-!
# The quads over the frontier of a band disc

Let the sheet above each frontier side of a band disc turn its lower side to the disc. Then each
frontier side has a quad above it in the complex cut along the surface, between its upper copy and
the lower copy of that sheet. The quad is named by the side seen from the end at which the dart
crosses the surface downwards. Ungluing the quads and their partners leaves the upper copy of the
disc on one side of them.

## Main definitions

* `PatternedComplex.Pattern.IsBallRim`: band discs with such sheets above their frontiers.
* `PatternedComplex.Pattern.IsRimQuadDart`, `PatternedComplex.Pattern.rimRegions`: the quads, and
  with those glued to them.

## Main results

* `IsBallRim.cutNext_quad`: the four darts of a quad.
* `IsBallRim.isUngluable_rimRegions`, `IsBallRim.along_mem_rimRegions_iff`,
  `IsBallRim.seg_upperGap_mem_rimRegions_iff`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} (P : C.Pattern) (s : Point P.count → Bool)
  (A : Point P.count → Prop)

/-- A band disc the sheets above whose frontier sides turn their lower sides to it. -/
structure IsBallRim : Prop where
  /-- The band disc. -/
  disc : P.IsBandDisc s A
  /-- The surface is two-sided. -/
  coorient : P.IsCoorientation s
  /-- The upper gap at a frontier side is the lower gap of the sheet above it. -/
  sheet : ∀ p, P.IsFrontier A p → ∃ q, P.lowerGap s q = P.upperGap s p

/-- A dart of the quad over a frontier side. -/
def IsRimQuadDart (u : P.CutDart) : Prop :=
  ∃ p, P.IsFrontier A p ∧ s p = false ∧ ∃ i < 4, u = P.cutNext^[i] (.along p)

open Classical in
/-- The quads over the frontier and the regions glued to them. -/
noncomputable def rimRegions : Finset (Fin (C.cut P).size) :=
  Finset.univ.filter fun d =>
    P.IsRimQuadDart s A ((cutEquiv P).symm d) ∨
      P.IsRimQuadDart s A (P.cutGlue ((cutEquiv P).symm d))

variable {P s A}

/-- Membership of the regions to be unglued, by the darts of the cut complex. -/
theorem mem_rimRegions {u : P.CutDart} :
    cutEquiv P u ∈ P.rimRegions s A ↔
      P.IsRimQuadDart s A u ∨ P.IsRimQuadDart s A (P.cutGlue u) := by
  simp [rimRegions]

namespace IsBallRim

variable (h : P.IsBallRim s A)
include h

/-- The other end of a frontier side is frontier. -/
theorem isFrontier_arc {p : Point P.count} (hp : P.IsFrontier A p) : P.IsFrontier A (P.arc p) :=
  ⟨(h.disc.arc p).2 hp.1, fun e => hp.2 (by rwa [← P.arc_gluePoint, h.disc.arc] at e)⟩

/-- Some frontier side is crossed downwards. -/
theorem exists_frontier_down : ∃ r, P.IsFrontier A r ∧ s r = false := by
  obtain ⟨p, hp⟩ := h.disc.exists_frontier
  cases hs : s p
  · exact ⟨p, hp, hs⟩
  · exact ⟨P.arc p, h.isFrontier_arc hp, by rw [h.coorient.arc, hs]; rfl⟩

/-- The upper gap of a rim point is the lower gap of another point. -/
theorem exists_sheet {p : Point P.count} (hp : P.IsRim A p) :
    ∃ q, P.lowerGap s q = P.upperGap s p := by
  obtain ⟨⟨a, ha, hA⟩, b, hb, hn⟩ := hp
  let S : Point P.count → Prop := fun x => ∃ q, P.lowerGap s q = P.upperGap s x
  have hnot : P.IsCoorientation fun q => !s q :=
    ⟨fun q => congrArg (fun b => !b) (h.coorient.flip q),
      fun q => congrArg (fun b => !b) (h.coorient.arc q),
      fun q hq => congrArg (fun b => !b) (h.coorient.glue q hq)⟩
  have hflip : ∀ x, S x → S (P.flipPoint x) := fun x ⟨q, e⟩ => by
    refine ⟨P.flipPoint q, ?_⟩
    rw [lowerGap, upperGap_flipPoint hnot, upperGap_flipPoint h.coorient, ← e]
    rfl
  have hglue : ∀ x, S x → S (P.gluePoint x) := fun x ⟨q, e⟩ => by
    by_cases hk : C.kind x.1 = .glued
    · have hq : C.kind q.1 = .glued := by
        rw [(adjacent_of_upperGap_eq_lowerGap e.symm).1.symm, hk]
      refine ⟨P.gluePoint q, ?_⟩
      rw [lowerGap, upperGap_gluePoint hnot hq, upperGap_gluePoint h.coorient hk, ← e]
      rfl
    · rw [P.gluePoint_eq_self hk]
      exact ⟨q, e⟩
  have hle : circleSetoid P.flipPoint P.gluePoint ≤ Setoid.ker S :=
    circleSetoid_le (fun x => propext ⟨hflip x, fun e => P.flipPoint_flipPoint x ▸ hflip _ e⟩)
      fun x => propext ⟨hglue x, fun e => P.gluePoint_gluePoint x ▸ hglue _ e⟩
  obtain ⟨c, hc, hf⟩ : ∃ c, circleSetoid P.flipPoint P.gluePoint p c ∧ P.IsFrontier A c := by
    by_contra hno
    let T : Point P.count → Prop := fun x => A x ∧ circleSetoid P.flipPoint P.gluePoint p x
    have tflip : ∀ x, T x → T (P.flipPoint x) := fun x ⟨hx, e⟩ =>
      ⟨(h.disc.flip x).2 hx, Setoid.trans' _ e (circleSetoid_left _ _ x)⟩
    have tglue : ∀ x, T x → T (P.gluePoint x) := fun x ⟨hx, e⟩ =>
      ⟨by_contra fun e' => hno ⟨x, e, hx, e'⟩, Setoid.trans' _ e (circleSetoid_right _ _ x)⟩
    have tle : circleSetoid P.flipPoint P.gluePoint ≤ Setoid.ker T :=
      circleSetoid_le (fun x => propext ⟨tflip x, fun e => P.flipPoint_flipPoint x ▸ tflip _ e⟩)
        fun x => propext ⟨tglue x, fun e => P.gluePoint_gluePoint x ▸ tglue _ e⟩
    exact hn (Eq.mp (tle (Setoid.trans' _ (Setoid.symm' _ ha) hb)) ⟨hA, ha⟩).1
  exact Eq.mpr (hle hc) (h.sheet c hf)

/-- Above a rim point that the dart crosses upwards lies a point crossed upwards too. -/
theorem exists_above_up {p : Point P.count} (hp : P.IsRim A p) (hup : s p = true) :
    ∃ q, s q = true ∧ P.gapBefore q = p.place ∧ P.lowerGap s q = P.upperGap s p := by
  obtain ⟨q, e⟩ := h.exists_sheet hp
  obtain ⟨hd, ⟨-, hq, hn⟩ | ⟨hp', -⟩⟩ := adjacent_of_upperGap_eq_lowerGap e.symm
  · exact ⟨q, hq, (place_eq_gapBefore hd.symm hn).symm, e⟩
  · rw [hup] at hp'
    cases hp'

/-- Below a rim point that the dart crosses downwards lies a point crossed downwards too. -/
theorem exists_above_down {p : Point P.count} (hp : P.IsRim A p) (hd : s p = false) :
    ∃ q, s q = false ∧ q.place = P.gapBefore p ∧ P.lowerGap s q = P.upperGap s p := by
  obtain ⟨q, e⟩ := h.exists_sheet hp
  obtain ⟨hd', ⟨hp', -⟩ | ⟨-, hq, hn⟩⟩ := adjacent_of_upperGap_eq_lowerGap e.symm
  · rw [hd] at hp'
    cases hp'
  · exact ⟨q, hq, place_eq_gapBefore hd' hn, e⟩

/-- **The quad over a frontier side**, read from the end that the dart crosses downwards. -/
theorem cutNext_quad {p : Point P.count} (hp : P.IsFrontier A p) (hd : s p = false) :
    ∃ q, s q = true ∧ P.gapBefore q = P.upperGap s (P.arc p) ∧
      P.cutNext (.along p) = .seg (P.upperGap s (P.arc p)) ∧
      P.cutNext (.seg (P.upperGap s (P.arc p))) = .along q ∧
      P.cutNext (.along q) = .seg (P.upperGap s p) ∧
      P.cutNext (.seg (P.upperGap s p)) = .along p := by
  have hu : s (P.arc p) = true := by rw [h.coorient.arc, hd]; rfl
  obtain ⟨q, hqu, hq, -⟩ := h.exists_above_up (h.isFrontier_arc hp).isRim hu
  have hst : P.IsStrip (P.upperGap s p) := h.disc.strip p hp
  refine ⟨q, hqu, by rw [upperGap_of_up hu, hq], ?_, ?_, ?_, ?_⟩
  · rw [upperGap_of_up hu]
    rfl
  · obtain ⟨e₁, e₂⟩ := P.gapBefore_eq_iff.1 hq
    rw [upperGap_of_up hu]
    exact P.cutNext_seg_eq_along e₁ e₂
  · show CutDart.seg (P.arc q).place = _
    refine congrArg CutDart.seg ?_
    rw [← stripMate_eq hq, ← upperGap_of_up hu, upperGap_arc h.coorient hst, hst.stripMate.2]
  · rw [upperGap_of_down hd]
    exact P.cutNext_seg_eq_along rfl rfl

/-- The darts of a quad, listed. -/
theorem exists_quad_cases {u : P.CutDart} (hu : P.IsRimQuadDart s A u) :
    ∃ p, P.IsFrontier A p ∧ s p = false ∧ ∃ q, s q = true ∧
      P.gapBefore q = P.upperGap s (P.arc p) ∧
      (u = .along p ∨ u = .seg (P.upperGap s (P.arc p)) ∨ u = .along q ∨
        u = .seg (P.upperGap s p)) := by
  obtain ⟨p, hp, hd, i, hi, rfl⟩ := hu
  obtain ⟨q, hq, hg, e₁, e₂, e₃, -⟩ := h.cutNext_quad hp hd
  refine ⟨p, hp, hd, q, hq, hg, ?_⟩
  match i, hi with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl e₁)
  | 2, _ => exact Or.inr (Or.inr (Or.inl ((congrArg P.cutNext e₁).trans e₂)))
  | 3, _ =>
    exact Or.inr (Or.inr (Or.inr ((congrArg P.cutNext ((congrArg P.cutNext e₁).trans e₂)).trans
      e₃)))

/-- The quads are whole regions. -/
theorem isRimQuadDart_cutNext_iff (u : P.CutDart) :
    P.IsRimQuadDart s A (P.cutNext u) ↔ P.IsRimQuadDart s A u := by
  have hfwd : ∀ u, P.IsRimQuadDart s A u → P.IsRimQuadDart s A (P.cutNext u) := by
    rintro u ⟨p, hp, hd, i, hi, rfl⟩
    rw [← Function.iterate_succ_apply' P.cutNext]
    by_cases hi' : i + 1 < 4
    · exact ⟨p, hp, hd, i + 1, hi', rfl⟩
    · obtain ⟨q, -, -, e₁, e₂, e₃, e₄⟩ := h.cutNext_quad hp hd
      refine ⟨p, hp, hd, 0, by omega, ?_⟩
      rw [show i.succ = 4 by omega]
      exact (congrArg P.cutNext ((congrArg P.cutNext ((congrArg P.cutNext e₁).trans e₂)).trans
        e₃)).trans e₄
  refine ⟨fun hu => ?_, hfwd u⟩
  obtain ⟨n, hn⟩ :=
    (Perm.SameCycle.refl (C.cut P).next (cutEquiv P u)).apply_left.exists_nat_pow_eq
  have key : ∀ m, ∃ w, ((C.cut P).next ^ m) ((C.cut P).next (cutEquiv P u)) = cutEquiv P w ∧
      P.IsRimQuadDart s A w := fun m => by
    induction m with
    | zero => exact ⟨_, cut_next P u, hu⟩
    | succ m ih =>
      obtain ⟨w, hw, hw'⟩ := ih
      exact ⟨_, by rw [pow_succ', Perm.mul_apply, hw, cut_next], hfwd w hw'⟩
  obtain ⟨w, hw, hw'⟩ := key n
  rwa [(cutEquiv P).injective (hn.symm.trans hw)]

omit h in
/-- The quads are glued regions. -/
theorem cutKind_of_isRimQuadDart {u : P.CutDart} (hu : P.IsRimQuadDart s A u) :
    P.cutKind u = .glued := by
  obtain ⟨p, hp, hd, i, -, rfl⟩ := hu
  induction i with
  | zero => exact hp.kind_eq
  | succ i ih => rw [Function.iterate_succ_apply', P.cutKind_cutNext, ih]

/-- **The quads and their partners may be unglued.** -/
theorem isUngluable_rimRegions : (C.cut P).IsUngluable (P.rimRegions s A) := by
  refine ⟨fun d hd => ?_, fun d hd => ?_, fun d hd => ?_⟩ <;>
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d <;> rw [mem_rimRegions] at hd
  · rw [cut_kind]
    rcases hd with hd | hd
    · exact cutKind_of_isRimQuadDart hd
    · rw [← P.cutKind_cutGlue]
      exact cutKind_of_isRimQuadDart hd
  · rw [cut_next, mem_rimRegions, h.isRimQuadDart_cutNext_iff]
    refine hd.imp_right fun hd => ?_
    have hk : P.cutKind u = .glued := by
      rw [← P.cutKind_cutGlue]
      exact cutKind_of_isRimQuadDart hd
    rw [← h.isRimQuadDart_cutNext_iff, P.cutNext_cutGlue_cutNext u hk]
    exact hd
  · rw [cut_glue, mem_rimRegions, P.cutGlue_cutGlue]
    exact hd.symm

/-- A point that the dart crosses downwards begins a quad exactly if it is on the frontier. -/
theorem isRimQuadDart_along_iff {p : Point P.count} (hd : s p = false) :
    P.IsRimQuadDart s A (.along p) ↔ P.IsFrontier A p := by
  refine ⟨fun hu => ?_, fun hp => ⟨p, hp, hd, 0, by omega, rfl⟩⟩
  obtain ⟨a, ha, -, q, hq, -, e | e | e | e⟩ := h.exists_quad_cases hu <;> cases e
  · exact ha
  · rw [hd] at hq
    cases hq

/-- The segment on the upper side of a point of the disc is in a quad exactly on the frontier. -/
theorem isRimQuadDart_seg_upperGap_iff {a : Point P.count} (ha : A a) :
    P.IsRimQuadDart s A (.seg (P.upperGap s a)) ↔ P.IsFrontier A a := by
  refine ⟨fun hu => ?_, fun hf => ?_⟩
  · obtain ⟨p, hp, -, q, -, -, e | e | e | e⟩ := h.exists_quad_cases hu
    · cases e
    · exact h.disc.apart _ a (h.isFrontier_arc hp).isRim ha (CutDart.seg.inj e).symm ▸
        h.isFrontier_arc hp
    · cases e
    · exact h.disc.apart _ a hp.isRim ha (CutDart.seg.inj e).symm ▸ hp
  · cases hd : s a
    · obtain ⟨q, -, -, e₁, e₂, e₃, -⟩ := h.cutNext_quad hf hd
      exact ⟨a, hf, hd, 3, by omega,
        ((congrArg P.cutNext ((congrArg P.cutNext e₁).trans e₂)).trans e₃).symm⟩
    · obtain ⟨q, -, -, e₁, -⟩ :=
        h.cutNext_quad (h.isFrontier_arc hf) (by rw [h.coorient.arc, hd]; rfl)
      rw [P.arc_arc] at e₁
      exact ⟨P.arc a, h.isFrontier_arc hf, by rw [h.coorient.arc, hd]; rfl, 1, by omega, e₁.symm⟩

/-- The region before a point of the disc, seen from the glued region, is glued to no quad. -/
theorem not_isRimQuadDart_cutGlue_along {p : Point P.count} (hA : A p) (hd : s p = false) :
    ¬ P.IsRimQuadDart s A (P.cutGlue (.along p)) := by
  by_cases hk : C.kind p.1 = .glued
  · rw [cutGlue, if_pos hk, h.isRimQuadDart_along_iff (by
      rw [h.coorient.glue _ (by rw [P.kind_arc, hk]), h.coorient.arc, hd]; rfl)]
    exact fun e => e.2 (by rw [P.gluePoint_gluePoint, h.disc.arc]; exact hA)
  · rw [cutGlue, if_neg hk, h.isRimQuadDart_along_iff hd]
    exact fun e => hk e.kind_eq

/-- **On the upper side of the disc only the frontier is unglued.** -/
theorem along_mem_rimRegions_iff {p : Point P.count} (hA : A p) (hd : s p = false) :
    cutEquiv P (.along p) ∈ P.rimRegions s A ↔ P.IsFrontier A p := by
  rw [mem_rimRegions, h.isRimQuadDart_along_iff hd]
  exact or_iff_left (h.not_isRimQuadDart_cutGlue_along hA hd)

/-- The segment on the upper side of a point of the disc is unglued only on the frontier. -/
theorem seg_upperGap_mem_rimRegions_iff {a : Point P.count} (ha : A a) :
    cutEquiv P (.seg (P.upperGap s a)) ∈ P.rimRegions s A ↔ P.IsFrontier A a := by
  rw [mem_rimRegions, h.isRimQuadDart_seg_upperGap_iff ha]
  refine or_iff_left_of_imp fun hu => ?_
  by_contra hf
  by_cases hk : C.kind a.1 = .glued
  · have hg : A (P.gluePoint a) := not_not.1 fun e => hf ⟨ha, e⟩
    rw [cutGlue, if_pos (by rw [kind_upperGap, hk])] at hu
    change P.IsRimQuadDart s A (.seg (P.glueGap (P.upperGap s a))) at hu
    rw [← upperGap_gluePoint h.coorient hk, h.isRimQuadDart_seg_upperGap_iff hg] at hu
    exact hu.2 (by rwa [P.gluePoint_gluePoint])
  · have := cutKind_of_isRimQuadDart hu
    rw [P.cutKind_cutGlue] at this
    exact hk (by rw [← kind_upperGap (P := P) (s := s) a]; exact this)

/-- No quad is glued to a quad. -/
theorem not_isRimQuadDart_cutGlue {u : P.CutDart} (hu : P.IsRimQuadDart s A u) :
    ¬ P.IsRimQuadDart s A (P.cutGlue u) := by
  have hstep : ∀ w, P.cutKind w = .glued →
      (P.IsRimQuadDart s A (P.cutGlue (P.cutNext w)) ↔ P.IsRimQuadDart s A (P.cutGlue w)) :=
    fun w hw => by rw [← h.isRimQuadDart_cutNext_iff, P.cutNext_cutGlue_cutNext w hw]
  obtain ⟨p, hp, hd, i, hi, rfl⟩ := hu
  clear hi
  induction i with
  | zero => exact h.not_isRimQuadDart_cutGlue_along hp.1 hd
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    refine fun e => ih ((hstep _ ?_).1 e)
    have hk : ∀ j, P.cutKind (P.cutNext^[j] (.along p)) = .glued := fun j => by
      induction j with
      | zero => exact hp.kind_eq
      | succ j ih' => rw [Function.iterate_succ_apply', P.cutKind_cutNext, ih']
    exact hk i

end IsBallRim

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
