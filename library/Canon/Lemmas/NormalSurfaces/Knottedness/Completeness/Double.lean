/-
The complex cut along the double of a surface.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.BundleProductSet
import Canon.Lemmas.NormalSurfaces.Knottedness.CarrierVector
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.LeastFacts
import Canon.Lemmas.NormalSurfaces.Knottedness.EdgeClasses
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.UsefulRestrict

/-!
# Cutting along a double

The double of a surface has two parallel copies of each of its arcs.  Cutting along it gives the
complex cut along the surface and, apart from it, the cells between the two copies: a product
over the surface, with the ends at the copies.  So the first part is useful when the cut along the
surface is, and the product may be dropped unless the surface is a sphere or a disc that crosses
the pattern less than four times.

## Main definitions

* `Pattern.IsDouble`: a pattern of two parallel copies of the arcs of another.
* `Pattern.IsDouble.innerGaps`: the gaps between two copies.

## Main results

* `Carrier.isDouble_blow`: twice a weight blows up to a double.
* `Pattern.IsDouble.exists_closedList_relabelling`, `Pattern.IsDouble.exists_closedList_isUseful`.
* `Pattern.IsDouble.isUsefulBase_innerGaps`: for a least surface the product may be dropped.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles Finset

variable {C : PatternedComplex}

namespace Pattern

variable {P Q : C.Pattern}

/-- `Q` has two points for each point of `P`, the second after the first, and its arcs join the
first copy at one end of an arc of `P` to the second at the other. -/
structure IsDouble (Q P : C.Pattern) : Prop where
  /-- There are twice as many points. -/
  count : ∀ d, Q.count d = 2 * P.count d
  /-- A first copy is joined to the second copy of the other end. -/
  arc : ∀ (p : Point P.count) (q : Point Q.count), q.1 = p.1 → q.2.1 = 2 * p.2.1 →
    (Q.arc q).1 = (P.arc p).1 ∧ (Q.arc q).2.1 = 2 * (P.arc p).2.1 + 1

namespace IsDouble

variable (h : Q.IsDouble P)
include h

/-- The first copy of a point. -/
def lower (p : Point P.count) : Point Q.count :=
  ⟨p.1, ⟨2 * p.2.1, by have := p.2.2; rw [h.count]; omega⟩⟩

/-- The second copy of a point. -/
def upper (p : Point P.count) : Point Q.count :=
  ⟨p.1, ⟨2 * p.2.1 + 1, by have := p.2.2; rw [h.count]; omega⟩⟩

/-- A gap of the surface as a gap of its double outside the copies. -/
def outerGap (x : Place P.count) : Place Q.count :=
  ⟨x.1, ⟨2 * x.2.1, by have := x.2.2; rw [h.count]; omega⟩⟩

/-- The gap between the two copies of a point. -/
def innerGap (p : Point P.count) : Place Q.count :=
  ⟨p.1, ⟨2 * p.2.1 + 1, by have := p.2.2; rw [h.count]; omega⟩⟩

/-- A point of the double is a first or a second copy. -/
theorem eq_lower_or_upper (q : Point Q.count) : ∃ p, q = h.lower p ∨ q = h.upper p := by
  obtain ⟨d, i⟩ := q
  have hi : i.1 < 2 * P.count d := h.count d ▸ i.2
  refine ⟨⟨d, ⟨i.1 / 2, by omega⟩⟩, ?_⟩
  rcases Nat.even_or_odd' i.1 with ⟨k, hk | hk⟩
  · exact .inl (Point.ext_val rfl (show i.1 = 2 * (i.1 / 2) by omega))
  · exact .inr (Point.ext_val rfl (show i.1 = 2 * (i.1 / 2) + 1 by omega))

/-- A gap of the double is outside the copies or between two of them. -/
theorem eq_outerGap_or_innerGap (y : Place Q.count) :
    (∃ x, y = h.outerGap x) ∨ ∃ p, y = h.innerGap p := by
  obtain ⟨d, i⟩ := y
  have hi : i.1 < 2 * P.count d + 1 := h.count d ▸ i.2
  rcases Nat.even_or_odd' i.1 with ⟨k, hk | hk⟩
  · exact .inl ⟨⟨d, ⟨k, by omega⟩⟩, Place.ext_val rfl hk⟩
  · exact .inr ⟨⟨d, ⟨k, by omega⟩⟩, Place.ext_val rfl hk⟩

/-- The gaps between copies tell the points apart. -/
theorem innerGap_injective : Function.Injective h.innerGap := fun p q e => by
  refine Point.ext_val (congrArg (fun z : Place Q.count => z.1) e) ?_
  have := congrArg (fun z : Place Q.count => (z.2 : ℕ)) e
  simp only [innerGap] at this
  omega

/-- No gap is both outside and between the copies. -/
theorem outerGap_ne_innerGap (x : Place P.count) (p : Point P.count) :
    h.outerGap x ≠ h.innerGap p := fun e => by
  have := congrArg (fun z : Place Q.count => (z.2 : ℕ)) e
  simp only [outerGap, innerGap] at this
  omega

/-- No point is both a first and a second copy. -/
theorem lower_ne_upper (p q : Point P.count) : h.lower p ≠ h.upper q := fun e => by
  have := congrArg (fun z : Point Q.count => (z.2 : ℕ)) e
  simp only [lower, upper] at this
  omega

/-- The arc at a first copy ends at a second. -/
theorem arc_lower (p : Point P.count) : Q.arc (h.lower p) = h.upper (P.arc p) :=
  Point.ext_val (h.arc p _ rfl rfl).1 (h.arc p _ rfl rfl).2

/-- The arc at a second copy ends at a first. -/
theorem arc_upper (p : Point P.count) : Q.arc (h.upper p) = h.lower (P.arc p) := by
  conv_lhs => rw [← P.arc_arc p, ← h.arc_lower, Q.arc_arc]

/-- Seen from the other side the first copy is the second. -/
theorem flipPoint_lower (p : Point P.count) :
    Q.flipPoint (h.lower p) = h.upper (P.flipPoint p) := by
  refine Point.ext_val (by simp [lower, upper]) ?_
  have := p.2.2
  have := Q.val_flipPoint (h.lower p)
  have := P.val_flipPoint p
  simp only [lower, upper, h.count] at *
  omega

/-- Seen from the other side the second copy is the first. -/
theorem flipPoint_upper (p : Point P.count) :
    Q.flipPoint (h.upper p) = h.lower (P.flipPoint p) := by
  conv_lhs => rw [← P.flipPoint_flipPoint p, ← h.flipPoint_lower, Q.flipPoint_flipPoint]

/-- Seen from the glued region the second copy is the first. -/
theorem gluePoint_upper {p : Point P.count} (hk : C.kind p.1 = .glued) :
    Q.gluePoint (h.upper p) = h.lower (P.gluePoint p) := by
  refine Point.ext_val (by simp [lower, upper]) ?_
  have := p.2.2
  have := Q.val_gluePoint (p := h.upper p) hk
  have := P.val_gluePoint hk
  simp only [lower, upper, h.count] at *
  omega

/-- A gap between copies seen from the other side. -/
theorem flipGap_innerGap (p : Point P.count) :
    Q.flipGap (h.innerGap p) = h.innerGap (P.flipPoint p) := by
  refine Place.ext_val (by simp [innerGap]) ?_
  have := p.2.2
  have := P.val_flipPoint p
  simp only [flipGap, reverseGap, innerGap, h.count] at *
  omega

/-- A gap between copies seen from the glued region. -/
theorem glueGap_innerGap {p : Point P.count} (hk : C.kind p.1 = .glued) :
    Q.glueGap (h.innerGap p) = h.innerGap (P.gluePoint p) := by
  refine Place.ext_val (by simp [innerGap]) ?_
  have := p.2.2
  have := P.val_gluePoint hk
  simp only [glueGap, reverseGap, innerGap, h.count] at *
  omega

/-- A gap between copies ends at the second copy. -/
theorem gapBefore_upper (p : Point P.count) : Q.gapBefore (h.upper p) = h.innerGap p :=
  Place.ext_val rfl rfl

/-- A gap between copies starts at the first copy. -/
theorem place_lower (p : Point P.count) : (h.lower p).place = h.innerGap p :=
  Place.ext_val rfl rfl

/-- The gaps between copies are strips. -/
theorem isStrip_innerGap (p : Point P.count) : Q.IsStrip (h.innerGap p) := by
  refine ⟨h.lower p, h.upper p, h.place_lower p, h.gapBefore_upper p, ?_⟩
  rw [h.arc_lower, h.arc_upper]
  exact ⟨rfl, rfl⟩

/-- Across a gap between copies lies the one between the other ends. -/
theorem stripMate_innerGap (p : Point P.count) :
    Q.stripMate (h.innerGap p) = h.innerGap (P.arc p) := by
  rw [stripMate_eq (h.gapBefore_upper p), h.arc_upper, h.place_lower]

/-- The gaps between two copies. -/
noncomputable def innerGaps : Finset (Place Q.count) :=
  univ.map ⟨h.innerGap, h.innerGap_injective⟩

/-- A gap between two copies. -/
theorem mem_innerGaps {y : Place Q.count} : y ∈ h.innerGaps ↔ ∃ p, h.innerGap p = y := by
  simp [innerGaps]

/-- The gaps between copies are parallel. -/
theorem isParallelGap_innerGap (p : Point P.count) : Q.IsParallelGap (h.innerGap p) := by
  intro y hy
  suffices key : ∀ u v, Q.gapChainSetoid u v → (u ∈ h.innerGaps ↔ v ∈ h.innerGaps) by
    obtain ⟨q, rfl⟩ := h.mem_innerGaps.1 ((key _ _ hy).1 (h.mem_innerGaps.2 ⟨p, rfl⟩))
    exact h.isStrip_innerGap q
  intro u v huv
  induction huv with
  | rel u v huv =>
    rcases huv with rfl | ⟨hs, rfl⟩
    · refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> obtain ⟨q, hq⟩ := h.mem_innerGaps.1 hu
      · exact h.mem_innerGaps.2 ⟨_, (h.flipGap_innerGap q).symm.trans (congrArg Q.flipGap hq)⟩
      · exact h.mem_innerGaps.2 ⟨_, (h.flipGap_innerGap q).symm.trans
          ((congrArg Q.flipGap hq).trans (Q.flipGap_flipGap u))⟩
    · refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> obtain ⟨q, hq⟩ := h.mem_innerGaps.1 hu
      · exact h.mem_innerGaps.2 ⟨_, (h.stripMate_innerGap q).symm.trans (congrArg _ hq)⟩
      · exact h.mem_innerGaps.2 ⟨_, (h.stripMate_innerGap q).symm.trans
          ((congrArg Q.stripMate hq).trans hs.stripMate.2)⟩
  | refl u => exact Iff.rfl
  | symm u v _ ih => exact ih.symm
  | trans u v w _ _ ih ih' => exact ih.trans ih'

/-- **The gaps between copies are closed in the bundle.** -/
theorem isBundleClosed_innerGaps : Q.IsBundleClosed h.innerGaps where
  parallel x hx := by
    obtain ⟨p, rfl⟩ := h.mem_innerGaps.1 hx
    exact h.isParallelGap_innerGap p
  step x hx y hxy := by
    obtain ⟨p, rfl⟩ := h.mem_innerGaps.1 hx
    obtain ⟨-, -, rfl | rfl | ⟨hk, rfl⟩⟩ := hxy
    · exact h.mem_innerGaps.2 ⟨_, (h.flipGap_innerGap p).symm⟩
    · exact h.mem_innerGaps.2 ⟨_, (h.stripMate_innerGap p).symm⟩
    · exact h.mem_innerGaps.2 ⟨_, (h.glueGap_innerGap hk).symm⟩

/-- Within the bundle the gaps between copies are glued as the points are. -/
theorem glueIn_innerGap (p : Point P.count) :
    Q.glueIn (h.innerGap p) = h.innerGap (P.gluePoint p) := by
  by_cases hk : C.kind p.1 = .glued
  · have hp : Q.IsParallelGap (Q.glueGap (h.innerGap p)) := by
      rw [h.glueGap_innerGap hk]
      exact h.isParallelGap_innerGap _
    rw [glueIn, if_pos ⟨h.isParallelGap_innerGap p, hk, hp⟩, h.glueGap_innerGap hk]
  · rw [glueIn, if_neg fun hc => hk hc.2.1, P.gluePoint_eq_self hk]

/-- Strips in the bundle between copies follow the arcs. -/
theorem mateIn_innerGap (p : Point P.count) :
    Q.mateIn (h.innerGap p) = h.innerGap (P.arc p) := by
  rw [mateIn, if_pos (h.isParallelGap_innerGap p), h.stripMate_innerGap]

/-- **Between the copies of a connected surface lies one component of the bundle.** -/
theorem innerGaps_mem_bundleClasses (hc : P.IsConnected) (p₀ : Point P.count) :
    h.innerGaps ∈ Q.bundleClasses := by
  classical
  have hB := h.isBundleClosed_innerGaps
  refine mem_image.2 ⟨h.innerGap p₀, mem_filter.2 ⟨mem_univ _, h.isParallelGap_innerGap p₀⟩,
    Finset.ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · suffices key : ∀ u v, Q.bundleSetoid u v → (u ∈ h.innerGaps ↔ v ∈ h.innerGaps) from
      (key _ _ (mem_filter.1 hy).2).1 (h.mem_innerGaps.2 ⟨p₀, rfl⟩)
    intro u v huv
    induction huv with
    | rel u v huv =>
      obtain ⟨hu, hv, rfl | rfl | ⟨hk, rfl⟩⟩ := huv
      · exact hB.mem_flipGap_iff u
      · simpa [mateIn, hu] using hB.mem_mateIn_iff u
      · simpa [glueIn, hu, hk, hv] using hB.mem_glueIn_iff u
    | refl u => exact Iff.rfl
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih ih' => exact ih.trans ih'
  · obtain ⟨q, rfl⟩ := h.mem_innerGaps.1 hy
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    have hle : ∀ a b, Relation.EqvGen
        (fun x y => y = P.arc x ∨ y = P.flipPoint x ∨ y = P.gluePoint x) a b →
        Q.bundleSetoid (h.innerGap a) (h.innerGap b) := by
      intro a b hab
      induction hab with
      | rel a b hab =>
        have step : ∀ b, (h.innerGap b = Q.flipGap (h.innerGap a) ∨
            h.innerGap b = Q.stripMate (h.innerGap a) ∨
            (C.kind a.1 = .glued ∧ h.innerGap b = Q.glueGap (h.innerGap a))) →
            Q.bundleSetoid (h.innerGap a) (h.innerGap b) := fun b hb =>
          .rel _ _ ⟨h.isParallelGap_innerGap a, h.isParallelGap_innerGap b, hb⟩
        rcases hab with rfl | rfl | rfl
        · exact step _ (.inr (.inl (h.stripMate_innerGap a).symm))
        · exact step _ (.inl (h.flipGap_innerGap a).symm)
        · by_cases hk : C.kind a.1 = .glued
          · exact step _ (.inr (.inr ⟨hk, (h.glueGap_innerGap hk).symm⟩))
          · rw [P.gluePoint_eq_self hk]
      | refl a => exact .refl _
      | symm a b _ ih => exact .symm _ _ ih
      | trans a b c _ _ ih ih' => exact .trans _ _ _ ih ih'
    exact hle _ _ (hc p₀ q)

/-- **The base between the copies has the Euler characteristic of the surface.** -/
theorem baseEuler_innerGaps : Q.baseEuler h.innerGaps = P.eulerChar := by
  have hB := h.isBundleClosed_innerGaps
  let e' : Point P.count ≃ {x // x ∈ h.innerGaps} :=
    Equiv.ofBijective (fun p => ⟨h.innerGap p, h.mem_innerGaps.2 ⟨p, rfl⟩⟩)
      ⟨fun p q e => h.innerGap_injective (congrArg Subtype.val e), fun x => by
        obtain ⟨p, hp⟩ := h.mem_innerGaps.1 x.2
        exact ⟨p, Subtype.ext hp⟩⟩
  have key : ∀ {a : Place Q.count → Place Q.count} {a' : Point P.count → Point P.count}
      (ha : ∀ x, x ∈ h.innerGaps ↔ a x ∈ h.innerGaps),
      (∀ p, a (h.innerGap p) = h.innerGap (a' p)) →
      ∀ x, a' (e'.symm x) = e'.symm ⟨a x.1, (ha x.1).1 x.2⟩ := by
    intro a a' ha hcomm x
    obtain ⟨p, rfl⟩ := e'.surjective x
    rw [Equiv.symm_apply_apply, Equiv.eq_symm_apply]
    exact Subtype.ext (hcomm p).symm
  rw [baseEuler,
    card_quotient_comap_eq_numCircles hB.mem_flipGap_iff hB.mem_glueIn_iff e'.symm
      (key hB.mem_flipGap_iff h.flipGap_innerGap) (key hB.mem_glueIn_iff h.glueIn_innerGap),
    card_quotient_comap_eq_numCircles hB.mem_mateIn_iff hB.mem_glueIn_iff e'.symm
      (key hB.mem_mateIn_iff h.mateIn_innerGap) (key hB.mem_glueIn_iff h.glueIn_innerGap),
    card_quotient_comap_eq_numCircles hB.mem_flipGap_iff hB.mem_mateIn_iff e'.symm
      (key hB.mem_flipGap_iff h.flipGap_innerGap) (key hB.mem_mateIn_iff h.mateIn_innerGap),
    eulerChar]
  have hcomm : numCircles P.flipPoint P.arc = numCircles P.arc P.flipPoint :=
    Nat.card_congr (Quotient.congr (Equiv.refl _) fun x y =>
      ⟨fun hxy => circleSetoid_le (fun z => circleSetoid_right _ _ z)
        (fun z => circleSetoid_left _ _ z) hxy,
      fun hxy => circleSetoid_le (fun z => circleSetoid_right _ _ z)
        (fun z => circleSetoid_left _ _ z) hxy⟩)
  omega

/-- The marked gaps of lakes between the copies are two for each crossing. -/
theorem card_marked_innerGaps :
    {x ∈ h.innerGaps | C.kind x.1 = .lake ∧ C.mark x.1 = true}.card = 2 * P.crossings := by
  classical
  rw [innerGaps, filter_map, card_map, P.two_mul_crossings]
  rw [show (univ.filter ((fun x : Place Q.count => C.kind x.1 = .lake ∧ C.mark x.1 = true) ∘
      (⟨h.innerGap, h.innerGap_injective⟩ : Point P.count ↪ Place Q.count))) =
      (univ.filter fun d => C.mark d = true ∧ C.kind d = .lake).sigma fun _ => univ by
    ext ⟨d, i⟩
    simp [innerGap, and_comm]]
  simp

/-- **Between the copies of a connected surface lies a product that may be dropped** exactly when
the surface is no sphere and, as a disc, crosses the pattern four times. -/
theorem isUsefulBase_innerGaps_iff (hc : P.IsConnected) (p₀ : Point P.count)
    (hV : (C.cut Q).IsProductSet (Q.bundleVerticals h.innerGaps)) :
    (C.cut Q).IsUsefulBase (Q.bundleVerticals h.innerGaps) hV ↔
      P.eulerChar ≤ 0 ∨ (P.eulerChar = 1 ∧ 4 ≤ P.crossings) := by
  rw [isUsefulBase_bundleClass_iff (h.innerGaps_mem_bundleClasses hc p₀) hV,
    h.baseEuler_innerGaps, h.card_marked_innerGaps]
  omega

/-- **Between the copies of a least surface of a good stage lies a product that may be
dropped.** -/
theorem isUsefulBase_innerGaps (hG : C.IsGoodStage) (hP : P.IsLeastSurface)
    (hV : (C.cut Q).IsProductSet (Q.bundleVerticals h.innerGaps)) :
    (C.cut Q).IsUsefulBase (Q.bundleVerticals h.innerGaps) hV := by
  obtain ⟨p₀, hp₀⟩ := hP.exists_lake_point hG
  refine (h.isUsefulBase_innerGaps_iff hP.isConnected p₀ hV).2 ?_
  have hle : P.eulerChar ≤ 1 := P.isBorderedSurface.eulerChar_le_one hP.isConnected.flags
    (φ₀ := p₀) (P.gluePoint_eq_self (by rw [hp₀]; decide))
  rcases hle.lt_or_eq with hlt | heq
  · exact .inl (by omega)
  · exact .inr ⟨heq, hP.four_le_crossings_of_isDisc hG ⟨hP.isConnected, heq, p₀, hp₀⟩⟩

/-- A dart of the cut along the surface as one of the cut along its double. -/
def doubleDart : P.CutDart → Q.CutDart
  | .seg x => .seg (h.outerGap x)
  | .along p => .along (h.lower p)
  | .beside p => .beside (h.lower p)

/-- Different darts stay different. -/
theorem doubleDart_injective : Function.Injective h.doubleDart := by
  have key : ∀ {p q : Point P.count}, h.lower p = h.lower q → p = q := fun {p q} e => by
    refine Point.ext_val (congrArg (fun z : Point Q.count => z.1) e) ?_
    have := congrArg (fun z : Point Q.count => (z.2 : ℕ)) e
    simp only [lower] at this
    omega
  rintro (x | p | p) (y | q | q) e <;> simp [doubleDart] at e
  · refine congrArg CutDart.seg (Place.ext_val (congrArg (fun z : Place Q.count => z.1) e) ?_)
    have := congrArg (fun z : Place Q.count => (z.2 : ℕ)) e
    simp only [outerGap] at this
    omega
  · exact congrArg CutDart.along (key e)
  · exact congrArg CutDart.beside (key e)

/-- The next darts along the rims correspond. -/
theorem cutNext_doubleDart (u : P.CutDart) :
    Q.cutNext (h.doubleDart u) = h.doubleDart (P.cutNext u) := by
  rcases u with x | p | p
  · by_cases hx : x.2.1 < P.count x.1
    · rw [P.cutNext_seg_eq_along (q := ⟨x.1, ⟨x.2.1, hx⟩⟩) rfl rfl]
      exact Q.cutNext_seg_eq_along rfl rfl
    · have := x.2.2
      rw [P.cutNext_seg_eq_seg (y := ⟨C.next x.1, 0⟩) (by omega) rfl rfl]
      exact Q.cutNext_seg_eq_seg (by simp only [outerGap, h.count]; omega) rfl
        (by simp [outerGap])
  · refine congrArg CutDart.seg (Place.ext_val (h.arc p _ rfl rfl).1 ?_)
    have e := (h.arc p (h.lower p) rfl rfl).2
    simp only [Point.place, outerGap, Fin.val_succ]
    omega
  · show CutDart.beside (Q.arc (Q.flipPoint (h.lower p))) = _
    rw [h.flipPoint_lower, h.arc_upper]
    rfl

/-- The flipped darts correspond. -/
theorem cutFlip_doubleDart (u : P.CutDart) :
    Q.cutFlip (h.doubleDart u) = h.doubleDart (P.cutFlip u) := by
  rcases u with x | p | p
  · refine congrArg CutDart.seg (Place.ext_val rfl ?_)
    simp only [outerGap, h.count]
    omega
  · rfl
  · rfl

/-- The glued darts correspond. -/
theorem cutGlue_doubleDart (u : P.CutDart) :
    Q.cutGlue (h.doubleDart u) = h.doubleDart (P.cutGlue u) := by
  rcases u with x | p | p
  · by_cases hk : C.kind x.1 = .glued
    · simp only [doubleDart, cutGlue, outerGap, hk, ↓reduceIte]
      refine congrArg CutDart.seg (Place.ext_val rfl ?_)
      simp only [h.count]
      omega
    · simp [doubleDart, cutGlue, outerGap, hk]
  · by_cases hk : C.kind p.1 = .glued
    · have hk' : C.kind (P.arc p).1 = .glued := (P.kind_arc p).trans hk
      simp only [doubleDart, cutGlue, h.arc_lower, h.gluePoint_upper hk', hk, ↓reduceIte]
      simp [lower, hk]
    · simp [doubleDart, cutGlue, lower, hk]
  · rfl

/-- The kinds correspond. -/
theorem cutKind_doubleDart (u : P.CutDart) : Q.cutKind (h.doubleDart u) = P.cutKind u := by
  rcases u with x | p | p <;> rfl

/-- The marks correspond. -/
theorem cutMark_doubleDart (u : P.CutDart) : Q.cutMark (h.doubleDart u) = P.cutMark u := by
  rcases u with x | p | p <;> rfl

/-- Off the cells between the copies the darts are those of the cut along the surface. -/
theorem exists_doubleDart_iff (u : Q.CutDart) :
    (∃ v, h.doubleDart v = u) ↔
      cutEquiv Q u ∉ (C.cut Q).productDarts (Q.bundleVerticals h.innerGaps) := by
  have hrot : ∀ p, (C.cut Q).rot (cutEquiv Q (.seg (h.innerGap p))) =
      cutEquiv Q (.along (h.upper (P.flipPoint p))) := fun p => by
    rw [cut_rot, show Q.cutFlip (.seg (h.innerGap p)) = .seg (Q.flipGap (h.innerGap p)) from rfl,
      h.flipGap_innerGap, Q.cutNext_seg_eq_along (q := h.upper (P.flipPoint p)) rfl rfl]
  have hrot2 : ∀ p, (C.cut Q).rot ((C.cut Q).rot (cutEquiv Q (.seg (h.innerGap p)))) =
      cutEquiv Q (.beside (h.upper (P.arc p))) := fun p => by
    rw [hrot, cut_rot]
    show cutEquiv Q (.beside (Q.arc (Q.flipPoint (h.upper (P.flipPoint p))))) = _
    rw [h.flipPoint_upper, P.flipPoint_flipPoint, h.arc_lower]
  constructor
  · rintro ⟨v, rfl⟩ hm
    simp only [productDarts, mem_union, Finset.mem_image, mem_bundleVerticals,
      mem_innerGaps] at hm
    rcases hm with (⟨_, ⟨p, rfl⟩, e⟩ | ⟨_, ⟨_, ⟨p, rfl⟩, rfl⟩, e⟩) |
        ⟨_, ⟨_, ⟨p, rfl⟩, rfl⟩, e⟩
    · rcases v with x | q | q <;> simp [doubleDart] at e
      exact h.outerGap_ne_innerGap x p e.symm
    · rw [hrot] at e
      rcases v with x | q | q <;> simp [doubleDart] at e
      exact h.lower_ne_upper q _ e.symm
    · rw [hrot2] at e
      rcases v with x | q | q <;> simp [doubleDart] at e
      exact h.lower_ne_upper q _ e.symm
  · intro hm
    simp only [productDarts, mem_union, Finset.mem_image, mem_bundleVerticals,
      mem_innerGaps] at hm
    push Not at hm
    rcases u with y | q | q
    · obtain ⟨x, rfl⟩ | ⟨p, rfl⟩ := h.eq_outerGap_or_innerGap y
      · exact ⟨.seg x, rfl⟩
      · exact absurd rfl (hm.1.1 _ ⟨p, rfl⟩)
    · obtain ⟨p, rfl | rfl⟩ := h.eq_lower_or_upper q
      · exact ⟨.along p, rfl⟩
      · refine absurd ?_ (hm.1.2 _ ⟨_, ⟨P.flipPoint p, rfl⟩, rfl⟩)
        rw [hrot, P.flipPoint_flipPoint]
    · obtain ⟨p, rfl | rfl⟩ := h.eq_lower_or_upper q
      · exact ⟨.beside p, rfl⟩
      · refine absurd ?_ (hm.2 _ ⟨_, ⟨P.arc p, rfl⟩, rfl⟩)
        rw [hrot2, P.arc_arc]

/-- **Off the cells between the copies the cut along the double is the cut along the
surface.** -/
theorem exists_closedList_relabelling :
    ∃ (L : List (Fin (C.cut Q).size)) (hL : (C.cut Q).IsClosedList L),
      (∀ d, d ∈ L ↔ d ∉ (C.cut Q).productDarts (Q.bundleVerticals h.innerGaps)) ∧
      ∃ e : Fin (C.cut P).size ≃ Fin ((C.cut Q).restrict L hL).size, IsRelabelling e := by
  let φ : Fin (C.cut P).size → Fin (C.cut Q).size := fun d =>
    cutEquiv Q (h.doubleDart ((cutEquiv P).symm d))
  have hrot : ∀ d, (C.cut Q).rot (φ d) = φ ((C.cut P).rot d) := fun d => by
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
    simp [φ, h.cutFlip_doubleDart, h.cutNext_doubleDart]
  have hflip : ∀ d, (C.cut Q).flip (φ d) = φ ((C.cut P).flip d) := fun d => by
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
    simp [φ, h.cutFlip_doubleDart]
  have hglue : ∀ d, (C.cut Q).glue (φ d) = φ ((C.cut P).glue d) := fun d => by
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
    simp [φ, h.cutGlue_doubleDart]
  have hinj : Function.Injective φ := fun a b e =>
    (cutEquiv P).symm.injective (h.doubleDart_injective ((cutEquiv Q).injective e))
  have hmem : ∀ d, d ∈ List.ofFn φ ↔ ∃ a, φ a = d := fun d => List.mem_ofFn
  have hL : (C.cut Q).IsClosedList (List.ofFn φ) :=
    ⟨List.nodup_ofFn.2 hinj,
      fun d hd => by obtain ⟨a, rfl⟩ := (hmem d).1 hd; exact (hmem _).2 ⟨_, (hrot a).symm⟩,
      fun d hd => by obtain ⟨a, rfl⟩ := (hmem d).1 hd; exact (hmem _).2 ⟨_, (hflip a).symm⟩,
      fun d hd => by obtain ⟨a, rfl⟩ := (hmem d).1 hd; exact (hmem _).2 ⟨_, (hglue a).symm⟩⟩
  refine ⟨_, hL, fun d => ?_, finCongr (List.length_ofFn).symm, ?_⟩
  · obtain ⟨u, rfl⟩ := (cutEquiv Q).surjective d
    rw [hmem, ← h.exists_doubleDart_iff]
    exact ⟨fun ⟨a, ha⟩ => ⟨_, (cutEquiv Q).injective ha⟩,
      fun ⟨v, hv⟩ => ⟨cutEquiv P v, by simp [φ, hv]⟩⟩
  · have hget : ∀ a, (List.ofFn φ).get (finCongr (List.length_ofFn).symm a) = φ a := fun a => by
      simp
    refine ⟨fun d => hL.get_injective ?_, fun d => hL.get_injective ?_,
      fun d => hL.get_injective ?_, fun d => ?_, fun d => ?_⟩
    · exact (get_restrict_rot hL _).trans
        ((congrArg _ (hget d)).trans ((hrot d).trans (hget _).symm))
    · exact (get_restrict_flip hL _).trans
        ((congrArg _ (hget d)).trans ((hflip d).trans (hget _).symm))
    · exact (get_restrict_glue hL _).trans
        ((congrArg _ (hget d)).trans ((hglue d).trans (hget _).symm))
    · refine (congrArg (C.cut Q).kind (hget d)).trans ?_
      obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
      simp [φ, h.cutKind_doubleDart]
    · refine (congrArg (C.cut Q).mark (hget d)).trans ?_
      obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
      simp [φ, h.cutMark_doubleDart]

/-- **The cut along the double is useful off the cells between the copies** when the cut along
the surface is. -/
theorem exists_closedList_isUseful (hu : (C.cut P).IsUseful) :
    ∃ (L : List (Fin (C.cut Q).size)) (hL : (C.cut Q).IsClosedList L),
      (∀ d, d ∈ L ↔ d ∉ (C.cut Q).productDarts (Q.bundleVerticals h.innerGaps)) ∧
      ((C.cut Q).restrict L hL).IsUseful := by
  obtain ⟨L, hL, hmem, e, he⟩ := h.exists_closedList_relabelling
  exact ⟨L, hL, hmem, he.isUseful hu⟩

end IsDouble

end Pattern

/-- **Twice a weight blows up to the double** of what the weight blows up to. -/
theorem Carrier.isDouble_blow {R : C.Carrier} {w : Point R.count → ℕ}
    (hw : R.SolvesMatching w) : (blow hw.two_mul).IsDouble (blow hw) where
  count d := by
    simp only [blow_count, blownCount, Finset.mul_sum]
  arc := by
    intro p q h₁ h₂
    obtain ⟨⟨x, c⟩, rfl⟩ := (R.copyPoint w).surjective p
    have hstart : ∀ y, R.copyStart (fun p => 2 * w p) y = 2 * R.copyStart w y := fun y =>
      (Finset.mul_sum _ _ _).symm
    have hc : 2 * c.1 < 2 * w x := by have := c.2; omega
    obtain rfl : q = R.copyPoint (fun p => 2 * w p) ⟨x, ⟨2 * c.1, hc⟩⟩ := by
      refine Point.ext_val h₁ ?_
      rw [h₂, copyPoint_val, copyPoint_val, hstart]
      simp only
      omega
    rw [blow_arc_copyPoint, blow_arc_copyPoint]
    refine ⟨rfl, ?_⟩
    have := c.2
    rw [copyPoint_val, copyPoint_val, hstart]
    simp only [Fin.val_cast, Fin.val_rev]
    omega

end NormalSurfaces.Knottedness.PatternedComplex
