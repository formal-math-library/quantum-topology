/-
The surface beside the disc round a vertex of three lakes.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.CornerLakes

/-!
# A least surface beside a corner of lakes

The disc round the vertex at a tail of three lakes, laid beside a least surface, is a union as
the bands at the corner need. So no curve of a least surface crosses the three lakes at a tail.

## Main results

* `PatternedComplex.Pattern.IsLeastSurface.exists_isCornerUnion`.
* `PatternedComplex.Pattern.IsLeastSurface.not_crosses_corner`: the rule `corner` of normal
  crossings.

This file contains auxiliary lemmas only.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles

variable {C : PatternedComplex}

namespace Pattern

variable {P : C.Pattern}

omit P in
/-- The three darts at a tail of lakes are all darts of the vertex. -/
theorem vertexSetoid_iff_of_lakes {d e : Fin C.size}
    (h : ∀ x, C.rot.SameCycle d x → C.kind x = .lake) :
    C.vertexSetoid d e ↔ C.rot.SameCycle d e := by
  constructor
  · intro he
    refine (eq_of_vertexSetoid (g := fun x => C.rot.SameCycle d x) (fun x => propext
      Perm.sameCycle_apply_right) (fun x hx => propext (iff_of_false (fun o => ?_) fun o => ?_))
      he) ▸ Perm.SameCycle.refl _ _
    · have := h _ o
      rw [kind_next_glue hx] at this
      cases this
    · have := h _ o
      rw [hx] at this
      cases this
  · intro he
    rcases sameCycle_rot_iff.1 he with rfl | rfl | rfl
    exacts [Setoid.refl' _ _, vertexSetoid_rot d,
      Setoid.trans' _ (vertexSetoid_rot d) (vertexSetoid_rot _)]

/-- The copy beside an outer disc joins what the pattern joins. -/
theorem joined_innerPoint {D : C.Pattern} {lo : Fin C.size → ℕ} (hO : D.IsOuter lo)
    {p p' : Point P.count} (hpp : P.Joined p p') :
    (beside hO P).Joined (innerPoint hO p) (innerPoint hO p') := by
  let U := beside hO P
  have hle : P.Joined ≤ U.Joined.comap (innerPoint hO) := by
    refine FlagSurface.flagSetoid_le (fun x => ?_) (fun x => ?_) fun x => ?_
    · show U.Joined (innerPoint hO x) (innerPoint hO (P.arc x))
      rw [← besideArc_innerPoint hO x]
      exact FlagSurface.flagSetoid_apply₀ U.arc _ _ _
    · show U.Joined (innerPoint hO x) (innerPoint hO (P.flipPoint x))
      rw [← (flipPoint_beside hO).1 x]
      exact FlagSurface.flagSetoid_apply₁ _ U.flipPoint _ _
    · show U.Joined (innerPoint hO x) (innerPoint hO (P.gluePoint x))
      rw [← (gluePoint_beside hO).1 x]
      exact FlagSurface.flagSetoid_apply₂ _ _ U.gluePoint _
  exact hle hpp

/-- Points of the copy beside an outer disc on one curve are on one curve of the pattern. -/
theorem sameCurve_of_innerPoint {D : C.Pattern} {lo : Fin C.size → ℕ} (hO : D.IsOuter lo)
    {p p' : Point P.count} (hpp : (beside hO P).SameCurve (innerPoint hO p) (innerPoint hO p')) :
    P.SameCurve p p' := by
  let U := beside hO P
  let ψ : Point U.count → Option (Quotient (circleSetoid P.arc P.flipPoint)) := fun x =>
    Sum.elim (fun p => some (Quotient.mk _ p)) (fun _ => none) ((besideEquiv hO).symm x)
  have hψi : ∀ p, ψ (innerPoint hO p) = some (Quotient.mk _ p) := fun p =>
    congrArg (Sum.elim _ _) ((besideEquiv hO).symm_apply_apply (Sum.inl p))
  have hψo : ∀ v, ψ (outerPoint (P := P) hO v) = none := fun v =>
    congrArg (Sum.elim _ _) ((besideEquiv hO).symm_apply_apply (Sum.inr v))
  have step : ∀ (f : Point U.count → Point U.count) (g : Point P.count → Point P.count)
      (g' : Point D.count → Point D.count),
      (∀ p, f (innerPoint hO p) = innerPoint hO (g p)) → (∀ p, P.SameCurve p (g p)) →
      (∀ v, f (outerPoint (P := P) hO v) = outerPoint hO (g' v)) →
      ∀ x, ψ x = ψ (f x) := fun f g g' h₁ h₂ h₃ x => by
    obtain ⟨p | v, rfl⟩ := (besideEquiv hO).surjective x
    · show ψ (innerPoint hO p) = ψ (f (innerPoint hO p))
      rw [h₁, hψi, hψi]
      exact congrArg some (Quotient.sound (h₂ p))
    · show ψ (outerPoint hO v) = ψ (f (outerPoint hO v))
      rw [h₃, hψo, hψo]
  have e := circleSetoid_le (r := Setoid.ker ψ)
    (step U.arc P.arc D.arc (besideArc_innerPoint hO) P.sameCurve_arc (besideArc_outerPoint hO))
    (step U.flipPoint P.flipPoint D.flipPoint (flipPoint_beside hO).1
      P.sameCurve_flipPoint (flipPoint_beside hO).2) hpp
  exact Quotient.exact (Option.some.inj ((hψi p).symm.trans (Eq.trans e (hψi p'))))

open scoped Classical in
/-- A weight seen alike from both ends of an edge, summed over the points of a vertex disc: each
dart at the vertex carries two of them. -/
theorem sum_count_vertexDisc_mul (hsep : C.HasSeparateCaps) (hreg : C.HasRegularVertices)
    {v : Fin C.size} (hv : C.kind v = .lake) {f : Fin C.size → ℕ}
    (hf : ∀ x, f (C.flip x) = f x) :
    ∑ x, (vertexDisc hsep hreg hv).count x * f x =
      2 * ∑ x ∈ Finset.univ.filter (C.vertexSetoid v), f x := by
  have hlow : ∀ x, vertexLow v (C.next x) = vertexLow v (C.flip x) := fun x =>
    if_congr ((isRunMarking_vertex hsep hreg hv).tail_flip x).symm rfl rfl
  have hr : ∑ x, vertexLow v (C.next x) * f x = ∑ x, vertexLow v x * f x := by
    refine (Finset.sum_congr rfl fun x _ => ?_).trans
      (Equiv.sum_comp C.flip fun x => vertexLow v x * f x)
    rw [hlow, hf]
  simp only [count_vertexDisc hsep hreg hv, add_mul, Finset.sum_add_distrib, hr]
  simp only [vertexLow, ite_mul, one_mul, zero_mul, ← Finset.sum_filter, two_mul]

/-- The crossings are half the points on marked darts, when these are all in lakes. -/
theorem crossings_eq_of_sum {D : C.Pattern} {m : ℕ}
    (hseam : ∀ x, C.mark x = true → C.kind x = .lake)
    (h : ∑ x, D.count x * (if C.mark x then 1 else 0) = 2 * m) : D.crossings = m := by
  have h₁ := D.two_mul_crossings
  rw [Finset.sum_filter] at h₁
  have h₃ : ∑ x, (if C.mark x ∧ C.kind x = .lake then D.count x else 0) =
      ∑ x, D.count x * (if C.mark x then 1 else 0) := Finset.sum_congr rfl fun x _ => by
    by_cases hm : C.mark x = true
    · simp [hm, hseam x hm]
    · simp [hm]
  omega

section Vertex

variable (hsep : C.HasSeparateCaps) (hreg : C.HasRegularVertices) {v : Fin C.size}
  (hv : C.kind v = .lake) {e : Fin C.size} (he : C.vertexSetoid v e)
include hsep hreg hv he

/-- Beside a pattern the point of a vertex disc at a tail comes first on its dart. -/
theorem val_outerPoint_vertexPoint :
    (outerPoint (P := P) (isOuter_vertexDisc hsep hreg hv)
      (vertexPoint hsep hreg hv he)).2.1 = 0 := by
  refine if_pos ?_
  show 0 < vertexLow v e
  simp [vertexLow, he]

/-- Beside a pattern the short arc at a tail of a vertex disc holds no point. -/
theorem not_between_arc_vertexPoint
    (hlo : vertexLow v ((vertexDisc hsep hreg hv).arc (vertexPoint hsep hreg hv he)).1 = 0)
    (y : Point (beside (isOuter_vertexDisc hsep hreg hv) P).count) :
    ¬ Between (outerPoint (P := P) (isOuter_vertexDisc hsep hreg hv)
        ((vertexDisc hsep hreg hv).arc (vertexPoint hsep hreg hv he))).place
      (outerPoint (P := P) (isOuter_vertexDisc hsep hreg hv) (vertexPoint hsep hreg hv he)).place
      y.place := by
  let D := vertexDisc hsep hreg hv
  let w := D.arc (vertexPoint hsep hreg hv he)
  obtain ⟨hh, e'⟩ := arc_vertexPoint hsep hreg hv he
  have hfst : w.1 = C.next.symm e := congrArg Sigma.fst (show w = headPoint hh from e')
  refine not_between_of_short
    (Or.inr ⟨?_, ?_, val_outerPoint_vertexPoint hsep hreg hv he⟩) y
  · show e = C.next w.1
    rw [hfst, Equiv.apply_symm_apply]
  · have hc : D.count w.1 = 1 := by
      rw [show D.count w.1 = _ from count_vertexDisc hsep hreg hv w.1, hlo, hfst,
        Equiv.apply_symm_apply]
      simp [vertexLow, he]
    show (if w.2.1 < vertexLow v w.1 then w.2.1 else P.count w.1 + w.2.1) + 1 =
      P.count w.1 + D.count w.1
    have := w.2.2
    change w.2.1 < D.count w.1 at this
    rw [show vertexLow v w.1 = 0 from hlo, if_neg (Nat.not_lt_zero _)]
    omega

end Vertex

/-- The disc round a vertex in lakes alone is one curve. -/
theorem sameCurve_vertexDisc_of_lakes (hsep : C.HasSeparateCaps) (hreg : C.HasRegularVertices)
    {d : Fin C.size} (hv : C.kind d = .lake) (hd : ∀ x, C.rot.SameCycle d x → C.kind x = .lake)
    (w w' : Point (vertexDisc hsep hreg hv).count) :
    (vertexDisc hsep hreg hv).SameCurve w w' := by
  have h₀ : C.vertexSetoid d d := Setoid.refl' _ _
  have h₁ : C.vertexSetoid d (C.rot d) := vertexSetoid_rot d
  have h₂ : C.vertexSetoid d (C.rot (C.rot d)) := Setoid.trans' _ h₁ (vertexSetoid_rot _)
  have e₁ := sameCurve_vertexPoint_rot hsep hreg hv h₀ h₁
  have key : ∀ w, (vertexDisc hsep hreg hv).SameCurve (vertexPoint hsep hreg hv h₀) w := fun w => by
    obtain ⟨x, hx, hp⟩ := exists_vertexPoint hsep hreg hv w
    have hb : (vertexDisc hsep hreg hv).SameCurve (vertexPoint hsep hreg hv h₀)
        (vertexPoint hsep hreg hv hx) := by
      rcases sameCycle_rot_iff.1 ((vertexSetoid_iff_of_lakes hd).1 hx) with rfl | rfl | rfl
      exacts [Setoid.refl' _ _, e₁, e₁.trans (sameCurve_vertexPoint_rot hsep hreg hv h₁ h₂)]
    rcases hp with rfl | rfl
    exacts [hb, hb.trans ((vertexDisc hsep hreg hv).sameCurve_arc _)]
  exact (key w).symm.trans (key w')

omit P in
/-- The three darts at a tail of lakes, in their order. -/
theorem exists_corner_darts {d : Fin C.size} (hd : ∀ x, C.rot.SameCycle d x → C.kind x = .lake)
    (hbr : ∀ x, ¬ C.SameRegion x (C.flip x)) :
    ∃ e : Fin 3 → Fin C.size, e 0 = d ∧ (∀ k, e (k + 1) = C.rot (e k)) ∧
      (∀ k, C.vertexSetoid d (e k)) ∧ (∀ x, C.vertexSetoid d x → ∃ k, e k = x) ∧
      (∀ k, ¬ C.SameRegion (e k) (e (k + 1))) ∧ ∀ k l, C.SameRegion (e k) (e l) → k = l := by
  let e : Fin 3 → Fin C.size := ![d, C.rot d, C.rot (C.rot d)]
  have hrot : ∀ k, e (k + 1) = C.rot (e k) := fun k => by
    rcases fin3_cases k with rfl | rfl | rfl
    exacts [rfl, rfl, (C.rot_rot_rot d).symm]
  have heV : ∀ k, C.vertexSetoid d (e k) := fun k => by
    rcases fin3_cases k with rfl | rfl | rfl
    exacts [Setoid.refl' _ _, vertexSetoid_rot d,
      Setoid.trans' _ (vertexSetoid_rot d) (vertexSetoid_rot _)]
  have hcover : ∀ x, C.vertexSetoid d x → ∃ k, e k = x := fun x hx => by
    rcases sameCycle_rot_iff.1 ((vertexSetoid_iff_of_lakes hd).1 hx) with rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  have hnext : ∀ k, ¬ C.SameRegion (e k) (e (k + 1)) := fun k o => by
    rw [hrot] at o
    exact hbr (e k) (o.trans (sameRegion_flip_rot (e k)).symm)
  have hinj : ∀ k l, C.SameRegion (e k) (e l) → k = l := fun k l o => by
    rcases fin3_cases k with rfl | rfl | rfl <;>
      rcases fin3_cases l with rfl | rfl | rfl
    all_goals first
      | rfl
      | exact absurd o (hnext 0)
      | exact absurd o.symm (hnext 0)
      | exact absurd o (hnext 1)
      | exact absurd o.symm (hnext 1)
      | exact absurd o (hnext 2)
      | exact absurd o.symm (hnext 2)
  exact ⟨e, rfl, hrot, heV, hcover, hnext, hinj⟩

/-- Between a corner point and the pattern beside it there is only the pattern. -/
theorem between_corner (hsep : C.HasSeparateCaps) (hreg : C.HasRegularVertices) {d : Fin C.size}
    (hv : C.kind d = .lake) {e : Fin 3 → Fin C.size} (heV : ∀ k, C.vertexSetoid d (e k))
    (hcover : ∀ x, C.vertexSetoid d x → ∃ k, e k = x)
    (hnext : ∀ k, ¬ C.SameRegion (e k) (e (k + 1)))
    (hinj : ∀ k l, C.SameRegion (e k) (e l) → k = l) (hrot : ∀ k, e (k + 1) = C.rot (e k))
    {K : Point (beside (isOuter_vertexDisc hsep hreg hv) P).count → Prop}
    (hcase : ∀ x, K x ∨ ∃ v, x = outerPoint (P := P) (isOuter_vertexDisc hsep hreg hv) v)
    (hout : ∀ v, ¬ K (outerPoint (P := P) (isOuter_vertexDisc hsep hreg hv) v)) (k : Fin 3)
    {q x : Point (beside (isOuter_vertexDisc hsep hreg hv) P).count} (hqK : K q)
    (hq' : C.SameRegion (e k) q.1)
    (hb : Between (outerPoint (P := P) (isOuter_vertexDisc hsep hreg hv)
      (vertexPoint hsep hreg hv (heV k))).place q.place x.place) : K x := by
  let D := vertexDisc hsep hreg hv
  have hO : D.IsOuter (vertexLow d) := isOuter_vertexDisc hsep hreg hv
  let u : Fin 3 → Point D.count := fun k => vertexPoint hsep hreg hv (heV k)
  let a : Fin 3 → Point (beside hO P).count := fun k => outerPoint (P := P) hO (u k)
  rcases hcase x with hx | ⟨v, rfl⟩
  · exact hx
  obtain ⟨y, hy, hp⟩ := exists_vertexPoint hsep hreg hv v
  obtain ⟨l, rfl⟩ := hcover y hy
  have hvr : C.SameRegion (e k) v.1 := hb.sameRegion
  obtain rfl : k = l := by
    refine hinj k l (hvr.trans ?_)
    rcases hp with rfl | rfl
    exacts [Perm.SameCycle.refl _ _, (D.sameRegion_arc (u l)).symm]
  rcases hp with rfl | rfl
  · exact absurd hb (not_between_left hq')
  obtain ⟨hh, e'⟩ := arc_vertexPoint hsep hreg hv (heV k)
  have hlo : vertexLow d (D.arc (u k)).1 = 0 := by
    have hfst : (D.arc (u k)).1 = C.next.symm (e k) :=
      congrArg Sigma.fst (show D.arc (u k) = headPoint hh from e')
    refine if_neg fun o => ?_
    obtain ⟨l, hl⟩ := hcover _ o
    have hkl : k = l := hinj k l (hl ▸ D.sameRegion_arc (u k))
    subst hkl
    have hloop : C.next (e k) = e k := by
      conv_lhs => rw [hl, hfst, Equiv.apply_symm_apply]
    have hff : C.flip (e k) = C.rot (C.rot (e k)) := C.rot.injective (by
      rw [C.rot_rot_rot, ← next_apply, hloop])
    refine hnext (k + 1) ?_
    rw [hrot (k + 1), hrot k, ← hff]
    exact (sameRegion_flip_rot _).symm
  have hxq : a k ≠ q := fun o => hout (u k) (by
    show K (a k)
    rw [o]
    exact hqK)
  have hmq : outerPoint (P := P) hO (D.arc (u k)) ≠ q := fun o => hout (D.arc (u k)) (by
    show K (outerPoint (P := P) hO (D.arc (u k)))
    rw [show outerPoint (P := P) hO (D.arc (u k)) = q from o]
    exact hqK)
  exact absurd (between_rotate hq' hxq hmq hb)
    (not_between_arc_vertexPoint hsep hreg hv (heV k) hlo q)

omit P in
open Classical in
/-- A weight seen alike from both ends of an edge, summed over a disc at a corner. -/
theorem sum_count_corner (hsep : C.HasSeparateCaps) (hreg : C.HasRegularVertices) {d : Fin C.size}
    (hv : C.kind d = .lake) {e : Fin 3 → Fin C.size} (heV : ∀ k, C.vertexSetoid d (e k))
    (hcover : ∀ x, C.vertexSetoid d x → ∃ k, e k = x) (heinj : Injective e)
    (f : Fin C.size → ℕ) (hf : ∀ x, f (C.flip x) = f x) :
    ∑ x, (vertexDisc hsep hreg hv).count x * f x = 2 * ∑ k, f (e k) := by
  rw [sum_count_vertexDisc_mul hsep hreg hv hf, show Finset.univ.filter (C.vertexSetoid d) =
    Finset.univ.image e from Finset.ext fun x => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨hcover x, fun ⟨k, hk⟩ => hk ▸ heV k⟩,
    Finset.sum_image fun k _ l _ o => heinj o]

omit P in
/-- The side of the marked edge of a vertex disc and its opposite are null coorientations. -/
theorem isCoorientation_markSide_or_not (hsep : C.HasSeparateCaps) (hreg : C.HasRegularVertices)
    {d : Fin C.size} (hv : C.kind d = .lake) (c : Bool) :
    (vertexDisc hsep hreg hv).IsCoorientation (fun q => if c then markSide q else !markSide q) ∧
      C.IsNull ((vertexDisc hsep hreg hv).signedCount
        fun q => if c then markSide q else !markSide q) := by
  have h₁ := isCoorientation_vertexDisc hsep hreg hv
  have h₂ := isNull_signedCount_vertexDisc hsep hreg hv
  cases c
  · exact ⟨h₁.not, (signedCount_not (vertexDisc hsep hreg hv) markSide).symm ▸ h₂.neg⟩
  · exact ⟨h₁, h₂⟩

open Classical in
/-- A least surface beside the disc round the vertex at a tail of three lakes. -/
theorem IsLeastSurface.exists_isCornerUnion (h : P.IsLeastSurface) (hG : C.IsGoodStage)
    {d : Fin C.size} (hd : ∀ x, C.rot.SameCycle d x → C.kind x = .lake) :
    ∃ (U : C.Pattern) (a : Fin 3 → Point U.count) (K : Point U.count → Prop)
      (σ : Bool → Point U.count → Bool) (ι : Point P.count → Point U.count),
      P.IsCornerUnion U a K σ ∧ (a 0).1 = d ∧ (∀ p, (ι p).1 = p.1 ∧ K (ι p)) ∧
        ∀ p p', P.SameCurve p p' → U.SameCurve (ι p) (ι p') := by
  obtain ⟨s, hs, hn⟩ := h.1
  have hsep := hG.separateCaps
  have hreg := hG.regular
  have hv : C.kind d = .lake := hd d (Perm.SameCycle.refl _ _)
  have hV : ∀ {x}, C.vertexSetoid d x ↔ C.rot.SameCycle d x := fun {x} =>
    vertexSetoid_iff_of_lakes hd
  have hnotglued : ∀ x, C.vertexSetoid d x → C.kind x ≠ .glued := fun x hx => by
    rw [hd x (hV.1 hx)]
    decide
  let D := vertexDisc hsep hreg hv
  have hO : D.IsOuter (vertexLow d) := isOuter_vertexDisc hsep hreg hv
  let U := beside hO P
  obtain ⟨e, he0, hrot, heV, hcover, hnext, hinj⟩ := exists_corner_darts hd hG.bridgeless
  let u : Fin 3 → Point D.count := fun k => vertexPoint hsep hreg hv (heV k)
  let a : Fin 3 → Point U.count := fun k => outerPoint (P := P) hO (u k)
  let K : Point U.count → Prop := fun x => ∃ p, x = innerPoint hO p
  let t : Bool → Point D.count → Bool := fun c q => if c then markSide q else !markSide q
  have ht : ∀ c, D.IsCoorientation (t c) ∧ C.IsNull (D.signedCount (t c)) :=
    isCoorientation_markSide_or_not hsep hreg hv
  let σ : Bool → Point U.count → Bool := fun c => besideSign hO s (t c)
  have hcase : ∀ x : Point U.count, K x ∨ ∃ v, x = outerPoint (P := P) hO v := fun x => by
    obtain ⟨p | v, rfl⟩ := (besideEquiv hO).surjective x
    exacts [Or.inl ⟨p, rfl⟩, Or.inr ⟨v, rfl⟩]
  have hout : ∀ v, ¬ K (outerPoint (P := P) hO v) := fun v ⟨p, hp⟩ =>
    Sum.inr_ne_inl ((besideEquiv hO).injective (a₁ := Sum.inr v) (a₂ := Sum.inl p) hp)
  have hclosed : ∀ x y, U.Joined x y → (K x ↔ K y) := fun x y hxy => by
    rcases hcase x with hx | ⟨v, rfl⟩ <;> rcases hcase y with hy | ⟨w, rfl⟩
    · exact iff_of_true hx hy
    · obtain ⟨p, rfl⟩ := hx
      exact absurd (Setoid.symm' _ hxy) (not_flagSetoid_beside hO p w)
    · obtain ⟨p, rfl⟩ := hy
      exact absurd hxy (not_flagSetoid_beside hO p v)
    · exact iff_of_false (hout v) (hout w)
  have hfirst : ∀ k, (a k).2.1 = 0 := fun k => val_outerPoint_vertexPoint hsep hreg hv (heV k)
  have harcD : ∀ k, D.arc (u (k + 1)) = D.flipPoint (u k) := fun k => by
    obtain ⟨hh, e₁⟩ := arc_vertexPoint hsep hreg hv (heV (k + 1))
    obtain ⟨hh', e₂⟩ := flipPoint_vertexPoint hsep hreg hv (heV k)
    refine e₁.trans ((headPoint_congr ?_ hh hh').trans e₂.symm)
    rw [Equiv.symm_apply_eq, hrot, next_flip]
  have hcurveD : ∀ v v', D.SameCurve v v' := sameCurve_vertexDisc_of_lakes hsep hreg hv hd
  have hbetween : ∀ k q x, K q → C.SameRegion (a k).1 q.1 →
      Between (a k).place q.place x.place → K x := fun k q x hqK hq' hb =>
    between_corner hsep hreg hv heV hcover hnext hinj hrot hcase hout k hqK hq' hb
  have honce : ∀ x y, K x → C.kind x.1 = .lake → C.SameRegion x.1 y.1 → x ≠ y →
      U.SameCurve x y → U.arc x = y := by
    rintro _ y ⟨p, rfl⟩ hk hr hne hxy
    obtain ⟨p', rfl⟩ := (hclosed _ _ hxy.joined).1 ⟨p, rfl⟩
    show besideArc hO (innerPoint hO p) = _
    rw [besideArc_innerPoint, h.eq_arc_of_sameCurve hG.spherical hk hr
      (fun o => hne (congrArg _ o)) (sameCurve_of_innerPoint hO hxy)]
  have heinj : Injective e := fun k l o => hinj k l (o ▸ Perm.SameCycle.refl _ _)
  have hends := sum_count_corner hsep hreg hv heV hcover heinj
  have hcost : D.cost = ∑ k, (if C.mark (a k).1 then 1 else 0 : ℤ) := by
    have h₂ := hends (fun x => if C.mark x then 1 else 0) fun x => by simp only [C.mark_flip]
    rw [show D.cost = (D.crossings : ℤ) from cost_vertexDisc hsep hreg hv hG.discLinks,
      show D.crossings = ∑ k, (if C.mark (e k) then 1 else 0) from
        crossings_eq_of_sum (fun x hx => (hG.marksOnSeams x hx).1) h₂]
    push_cast
    rfl
  refine ⟨U, a, K, σ, innerPoint hO, ⟨hfirst, hrot, fun k => hd _ (hV.1 (heV k)), hinj,
    fun k => ?_, fun k => hout (u k), fun k x hx => ?_, hclosed, ?_, hbetween, honce,
    fun c => isCoorientation_beside hO hs (ht c).1, fun c hc => hn ?_,
    fun c k => ?_, ?_, ?_, ?_, ?_, fun x hx => ?_⟩, he0, fun p => ⟨rfl, p, rfl⟩,
    fun p p' => sameCurve_innerPoint hO⟩
  · show besideArc hO (outerPoint (P := P) hO (u (k + 1))) = _
    rw [besideArc_outerPoint, harcD]
    exact ((flipPoint_beside hO).2 (u k)).symm
  · obtain ⟨v, rfl⟩ := (hcase x).resolve_left hx
    exact sameCurve_outerPoint hO (hcurveD _ _)
  · rintro _ _ ⟨p, rfl⟩ ⟨p', rfl⟩
    exact joined_innerPoint hO (h.isConnected.flags p p')
  · rw [show U.signedCount (σ c) = _ from signedCount_beside hO s (t c)] at hc
    simpa using hc.sub (ht c).2
  · refine ((besideSign_apply hO s (t c)).2 (u k)).trans ?_
    have hm : markSide (u k) = true := markSide_tailPoint (heV k)
    cases c <;> simp [t, hm]
  · rintro c _ ⟨p, rfl⟩
    exact ((besideSign_apply hO s (t c)).1 p).trans ((besideSign_apply hO s (t false)).1 p).symm
  · rw [show U.cost = _ from cost_beside hO, hcost]
  · rw [← hcost]
    intro o
    have hdisc := (isExact_vertexDisc hsep hreg hv hG.discLinks).isDisc
      (isConnected_vertexDisc hsep hreg hv) ⟨u 0, hd _ (hV.1 (heV 0))⟩
    rw [show D.cost = (D.crossings : ℤ) from cost_vertexDisc hsep hreg hv hG.discLinks] at o
    exact hG.crossings_ne_one hdisc (by exact_mod_cast o)
  · show ∑ x, (P.count x + D.count x) ≤ _
    rw [Finset.sum_add_distrib]
    have : ∑ x, D.count x * 1 = 2 * ∑ _ : Fin 3, 1 := hends (fun _ => 1) fun _ => rfl
    simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    omega
  · have h₀ : ∀ y, C.kind y = .glued → vertexLow d y = 0 := fun y hy =>
      if_neg fun o => hnotglued y o hy
    show P.count x + D.count x = _
    rw [show D.count x = _ from count_vertexDisc hsep hreg hv x, h₀ x hx,
      h₀ _ (by rw [next_apply, C.kind_next, hx])]
    rfl

/-- **Three lakes at a corner are not all crossed by one curve of a least surface.** -/
theorem IsLeastSurface.not_crosses_corner (h : P.IsLeastSurface) (hG : C.IsGoodStage)
    (p : Point P.count) {d : Fin C.size} (h₀ : C.kind d = .lake)
    (h₁ : C.kind (C.rot d) = .lake) (h₂ : C.kind (C.rot (C.rot d)) = .lake) :
    ¬ (C.Crosses (P.curveDarts p) d ∧ C.Crosses (P.curveDarts p) (C.rot d) ∧
      C.Crosses (P.curveDarts p) (C.rot (C.rot d))) := by
  rintro ⟨c₀, c₁, c₂⟩
  obtain ⟨U, a, K, σ, ι, hU, ha, hι, hcurve⟩ := h.exists_isCornerUnion hG (d := d) fun e he => by
    rcases sameCycle_rot_iff.1 he with rfl | rfl | rfl <;> assumption
  have ha₁ : (a 1).1 = C.rot d := (hU.rot 0).trans (congrArg C.rot ha)
  have ha₂ : (a 2).1 = C.rot (C.rot d) := (hU.rot 1).trans (congrArg C.rot ha₁)
  refine hU.false_of_meets h hG (hι p).2 fun k => ?_
  have key : ∀ e, C.Crosses (P.curveDarts p) e →
      ∃ x, U.SameCurve (ι p) x ∧ C.SameRegion e x.1 := fun e ⟨x, hx, hex⟩ => by
    classical
    obtain ⟨j, hj⟩ := (Finset.mem_filter.1 hx).2
    exact ⟨ι ⟨x, j⟩, hcurve _ _ hj, (hι ⟨x, j⟩).1.symm ▸ hex⟩
  rcases fin3_cases k with rfl | rfl | rfl
  · exact ha ▸ key d c₀
  · exact ha₁ ▸ key _ c₁
  · exact ha₂ ▸ key _ c₂

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
