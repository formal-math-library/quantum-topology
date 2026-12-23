/-
Chords on a vertical strand: the geometry that the tests of `Canon.Tangle.QTangleChord` use,
stated on plain sets of chords so that it does not depend on that file.
-/
import Canon.Tangle.QTangleProduct
import Canon.Lemmas.NonAssocWord
import Canon.Lemmas.Tangle.ProductGeneric
import Canon.Lemmas.Tangle.ProductWords
import Canon.Lemmas.Tangle.ElementaryWords
import Canon.Lemmas.Tangle.MarkedExamples
import Canon.Lemmas.Tangle.EvenExamples
import Canon.Lemmas.Tangle.StrandExamples
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Sign.Basic

/-!
# Chords on a vertical strand

A vertical strand directed downwards, over the point `x = 1/2` of the bottom line, is the
simplest support of chord diagrams: the space of chord diagrams on it is the classical algebra of
chord diagrams on a line.  This file collects what is needed to compute there.

* The strand of height `1` and the strand of height `2` as q-tangle diagrams, the second a product
  of the first with itself.
* A point that slides along the strand without meeting a marked point stays on the same side of
  every marked point; a path that runs along the strand descends.
* The pattern of two chords on the strand, read from the signs of the differences of the heights
  of their feet, does not change when a foot slides; the pattern of two chords that cross.
-/

open Set

namespace TangleB.ChordStrand

/-! ### The strands -/

/-- The point of height `z` on the vertical line over the point `x = 1/2` of the plane `y = 0`. -/
noncomputable def pt (z : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, 0, z)

/-- Points of the vertical line are told apart by their heights. -/
theorem pt_injective : Function.Injective pt := fun _ _ h => congrArg (fun q => q.2.2) h

/-- The height of a point of the vertical line. -/
@[simp] theorem pt_snd_snd (z : ℝ) : (pt z).2.2 = z := rfl

/-- The tangle `T` is a vertical strand over `x = 1/2`, run downwards at constant speed. -/
def IsStrand (T : TangleB 1 0) : Prop :=
  ∀ t, T.arc 0 t = pt (T.height * (1 - t))

/-- The vertical strand of height `2` over `x = 1/2`, directed downwards. -/
noncomputable def tallStrand : TangleB 1 0 :=
  verticalStrands 1 2 one_pos two_pos (fun _ => 1 / 2) (fun i j _ => Subsingleton.elim i j)
    fun _ => ⟨by norm_num, by norm_num⟩

/-- The strand of height `1` of the library is a vertical strand over `x = 1/2`. -/
theorem isStrand_strands : IsStrand (strands [true]) := by
  intro t
  show Curve.strand (1 / 2 + ((0 : ℕ) : ℝ)) 1 true t = pt (1 * (1 - t))
  simp [Curve.strand, pt]

/-- The strand of height `2` is a vertical strand over `x = 1/2`. -/
theorem isStrand_tallStrand : IsStrand tallStrand := by
  intro t
  exact verticalStrands_arc 1 2 one_pos two_pos _ _ _ 0 t

/-- The strand of height `1` has height `1`. -/
@[simp] theorem strands_height : (strands [true]).height = 1 := rfl

/-- The strand of height `2` has height `2`. -/
@[simp] theorem tallStrand_height : tallStrand.height = 2 := rfl

/-- The strand of height `2` is a product of the strand of height `1` with itself. -/
theorem isProduct_strand : (strands [true]).IsProduct (strands [true]) tallStrand := by
  refine (isProduct_strands_self (k := 1) (T₀ := strands [true]) (T := tallStrand)
    (p := fun _ => 1 / 2) (fun i t => ?_) (fun i t => ?_) rfl rfl ?_).1
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [isStrand_strands t, strands_height, one_mul]
    rfl
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [isStrand_tallStrand t, tallStrand_height]
    rfl
  · show (1 : ℝ) = max 1 (([true].length : ℕ) : ℝ)
    simp

/-- The strand of height `1` as a q-tangle diagram, with the word `+` on both lines. -/
noncomputable def strandQ : QDiagram 1 0 :=
  ⟨(strands [true], NonAssocWord.of true, NonAssocWord.of true), hasGenericProjection_strands _,
    by rw [NonAssocWord.toList_toFreeMonoid_of, strands_topWord],
    by rw [NonAssocWord.toList_toFreeMonoid_of, strands_botWord]⟩

/-- The strand of height `2` as a q-tangle diagram, with the word `+` on both lines. -/
noncomputable def tallStrandQ : QDiagram 1 0 :=
  ⟨(tallStrand, NonAssocWord.of true, NonAssocWord.of true),
    isProduct_strand.hasGenericProjection (hasGenericProjection_strands _)
      (hasGenericProjection_strands _),
    by rw [NonAssocWord.toList_toFreeMonoid_of, isProduct_strand.topWord_eq, strands_topWord],
    by rw [NonAssocWord.toList_toFreeMonoid_of, isProduct_strand.botWord_eq, strands_botWord]⟩

/-- The tangle of the strand of height `1`. -/
@[simp] theorem strandQ_tangle : strandQ.tangle = strands [true] := rfl

/-- The tangle of the strand of height `2`. -/
@[simp] theorem tallStrandQ_tangle : tallStrandQ.tangle = tallStrand := rfl

/-- As q-tangle diagrams, the strand of height `2` is a product of the strand of height `1` with
itself. -/
theorem isProduct_strandQ : strandQ.IsProduct strandQ tallStrandQ :=
  ⟨rfl, isProduct_strand, rfl, rfl⟩

/-! ### Points and directions of a strand -/

/-- The points of a vertical strand are the points of the vertical line between the bottom and
the top of the box. -/
theorem IsStrand.mem_carrier_iff {T : TangleB 1 0} (hT : IsStrand T) {q : ℝ × ℝ × ℝ} :
    q ∈ T.carrier ↔ ∃ z ∈ Icc (0 : ℝ) T.height, q = pt z := by
  have hh := T.height_pos
  simp only [carrier, mem_union, mem_iUnion, mem_image, mem_range, IsEmpty.exists_iff, or_false]
  constructor
  · rintro ⟨i, t, ht, rfl⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact ⟨T.height * (1 - t), ⟨mul_nonneg hh.le (by linarith [ht.2]),
      by nlinarith [ht.1, ht.2]⟩, hT t⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨0, 1 - z / T.height, ⟨by rw [sub_nonneg, div_le_one hh]; exact hz.2,
      by linarith [div_nonneg hz.1 hh.le]⟩, ?_⟩
    rw [hT]
    congr 1
    field_simp
    ring

/-- The oriented image of a vertical strand: its points, each with the rays that point
downwards. -/
theorem IsStrand.mem_orientedCarrier_iff {T : TangleB 1 0} (hT : IsStrand T)
    {q v : ℝ × ℝ × ℝ} :
    (q, v) ∈ T.orientedCarrier ↔
      (∃ z ∈ Icc (0 : ℝ) T.height, q = pt z) ∧ v.1 = 0 ∧ v.2.1 = 0 ∧ v.2.2 < 0 := by
  rw [mem_orientedCarrier_of_strands (p := fun _ => 1 / 2) (d := fun _ => true) (fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    funext t
    rw [hT t]
    simp [Curve.strand, pt])]
  constructor
  · rintro ⟨i, h1, h2, h3, h4, h5, h6⟩
    exact ⟨⟨q.2.2, h3, Prod.ext h1 (Prod.ext h2 rfl)⟩, h4, h5, by simpa using h6⟩
  · rintro ⟨⟨z, hz, rfl⟩, h4, h5, h6⟩
    exact ⟨0, rfl, rfl, hz, h4, h5, by simpa using h6⟩

/-! ### Sliding a point along a strand -/

/-- A continuous path in a vertical strand passes through every point of the strand whose height
lies between the heights of its ends. -/
theorem IsStrand.exists_eq_of_mem_uIcc {T : TangleB 1 0} (hT : IsStrand T)
    {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ContinuousOn γ (Icc 0 1))
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ T.carrier) {w : ℝ × ℝ × ℝ} (hw : w ∈ T.carrier)
    (hz : w.2.2 ∈ uIcc (γ 0).2.2 (γ 1).2.2) : ∃ t ∈ Icc (0 : ℝ) 1, γ t = w := by
  have hc : ContinuousOn (fun t => (γ t).2.2) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (continuous_snd.comp continuous_snd).comp_continuousOn hγ
  obtain ⟨t, ht, e⟩ := intermediate_value_uIcc hc hz
  rw [uIcc_of_le zero_le_one] at ht
  refine ⟨t, ht, ?_⟩
  obtain ⟨z, -, e₁⟩ := hT.mem_carrier_iff.1 (hmem t ht)
  obtain ⟨z', -, e₂⟩ := hT.mem_carrier_iff.1 hw
  have e' : (γ t).2.2 = w.2.2 := e
  rw [e₁, e₂] at e' ⊢
  exact congrArg pt e'

/-- A point that slides along a vertical strand and meets no marked point other than its start
stays on the same side of every other marked point: the height of such a point is not between the
heights of the two ends of the slide. -/
theorem IsStrand.notMem_uIcc_of_slide {T : TangleB 1 0} (hT : IsStrand T)
    {C : Finset (Sym2 (ℝ × ℝ × ℝ))} {p p' : ℝ × ℝ × ℝ} {γ : ℝ → ℝ × ℝ × ℝ}
    (hγ : ContinuousOn γ (Icc 0 1)) (h0 : γ 0 = p) (h1 : γ 1 = p')
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, (γ t ∈ T.carrier ∧ 0 < (γ t).2.2 ∧ (γ t).2.2 < T.height) ∧
      ∀ s ∈ C, γ t ∈ s → γ t = p)
    {s : Sym2 (ℝ × ℝ × ℝ)} (hs : s ∈ C) {w : ℝ × ℝ × ℝ} (hw : w ∈ s) (hwT : w ∈ T.carrier)
    (hne : w ≠ p) : w.2.2 ∉ uIcc p.2.2 p'.2.2 := by
  intro hz
  rw [← h0, ← h1] at hz
  obtain ⟨t, ht, rfl⟩ := hT.exists_eq_of_mem_uIcc hγ (fun t ht => (hmem t ht).1.1) hwT hz
  exact hne ((hmem t ht).2 s hs hw)

/-- On a vertical strand a point slides along the straight segment from the height `u` to the
height `u'` when no marked point other than its start has its height between them. -/
theorem IsStrand.exists_slide {T : TangleB 1 0} (hT : IsStrand T)
    (C : Finset (Sym2 (ℝ × ℝ × ℝ))) {u u' : ℝ} (hu : u ∈ Ioo (0 : ℝ) T.height)
    (hu' : u' ∈ Ioo (0 : ℝ) T.height) (hfree : ∀ s ∈ C, ∀ z ∈ uIcc u u', pt z ∈ s → z = u) :
    ∃ γ : ℝ → ℝ × ℝ × ℝ, ContinuousOn γ (Icc 0 1) ∧ γ 0 = pt u ∧ γ 1 = pt u' ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (γ t ∈ T.carrier ∧ 0 < (γ t).2.2 ∧ (γ t).2.2 < T.height) ∧
        ∀ s ∈ C, γ t ∈ s → γ t = pt u := by
  refine ⟨fun t => pt (u + t * (u' - u)), ?_, by simp, by simp, fun t ht => ?_⟩
  · exact (by unfold pt; fun_prop : Continuous fun t : ℝ => pt (u + t * (u' - u))).continuousOn
  · have hz : u + t * (u' - u) ∈ uIcc u u' := by
      rcases le_total u u' with h | h
      · rw [uIcc_of_le h]
        constructor <;> nlinarith [ht.1, ht.2]
      · rw [uIcc_of_ge h]
        constructor <;> nlinarith [ht.1, ht.2]
    have hI : uIcc u u' ⊆ Ioo (0 : ℝ) T.height := by
      intro z hz'
      rcases le_total u u' with h | h
      · rw [uIcc_of_le h] at hz'
        exact ⟨by linarith [hu.1, hz'.1], by linarith [hu'.2, hz'.2]⟩
      · rw [uIcc_of_ge h] at hz'
        exact ⟨by linarith [hu'.1, hz'.1], by linarith [hu.2, hz'.2]⟩
    refine ⟨⟨hT.mem_carrier_iff.2 ⟨_, ⟨(hI hz).1.le, (hI hz).2.le⟩, rfl⟩, (hI hz).1, (hI hz).2⟩,
      fun s hs hin => congrArg pt (hfree s hs _ hz hin)⟩

/-! ### Paths that run along a strand -/

/-- A path that runs along a vertical strand in its direction descends: its start is higher than
its middle point and its end lower, and a marked point of the strand other than the middle point,
all of which the path avoids, has its height neither between nor at those of the two ends. -/
theorem IsStrand.around_heights {T : TangleB 1 0} (hT : IsStrand T) {F : Set (ℝ × ℝ × ℝ)}
    {x p y : ℝ × ℝ × ℝ} {γ : ℝ → ℝ × ℝ × ℝ}
    (hrun : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ γ t ∧ (γ t, deriv γ t) ∈ T.orientedCarrier)
    (h0 : γ 0 = x) (h2 : γ (1 / 2) = p) (h1 : γ 1 = y)
    (hav : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ F → γ t = p) :
    y.2.2 < p.2.2 ∧ p.2.2 < x.2.2 ∧
      ∀ w ∈ F, w ∈ T.carrier → w ≠ p → w.2.2 ∉ Icc y.2.2 x.2.2 := by
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => (γ t).2.2) (deriv γ t).2.2 t := fun t ht =>
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t
        (hrun t ht).1.hasDerivAt
  have hcont : ContinuousOn (fun t => (γ t).2.2) (Icc 0 1) := fun t ht =>
    (hd t ht).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn (fun t => (γ t).2.2) (Icc 0 1) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 1) hcont fun t ht => by
      rw [interior_Icc] at ht
      rw [(hd t ⟨ht.1.le, ht.2.le⟩).deriv]
      exact (hT.mem_orientedCarrier_iff.1 (hrun t ⟨ht.1.le, ht.2.le⟩).2).2.2.2
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have m2 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨?_, ?_, fun w hwF hwT hne hz => ?_⟩
  · rw [← h1, ← h2]
    exact hanti m2 m1 (by norm_num)
  · rw [← h0, ← h2]
    exact hanti m0 m2 (by norm_num)
  · rw [← h0, ← h1] at hz
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc' zero_le_one hcont hz
    have hgt : γ t ∈ T.carrier := by
      rw [← image_fst_orientedCarrier]
      exact ⟨_, (hrun t ht).2, rfl⟩
    obtain ⟨z, -, e₁⟩ := hT.mem_carrier_iff.1 hgt
    obtain ⟨z', -, e₂⟩ := hT.mem_carrier_iff.1 hwT
    have e' : γ t = w := by
      have e'' : (γ t).2.2 = w.2.2 := e
      rw [e₁, e₂] at e'' ⊢
      exact congrArg pt e''
    exact hne (e' ▸ hav t ht (e' ▸ hwF))

/-- On a vertical strand the straight descent from the height `z + δ` to the height `z - δ` runs
along the strand in its direction, through the point of height `z` at half time, and meets no
marked point other than that one when none has its height within `δ` of `z`. -/
theorem IsStrand.exists_around {T : TangleB 1 0} (hT : IsStrand T) (F : Set (ℝ × ℝ × ℝ))
    {z δ : ℝ} (hδ : 0 < δ) (h0 : 0 ≤ z - δ) (h1 : z + δ ≤ T.height)
    (hfree : ∀ z' ∈ Icc (z - δ) (z + δ), pt z' ∈ F → z' = z) :
    ∃ γ : ℝ → ℝ × ℝ × ℝ,
      (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ γ t ∧ (γ t, deriv γ t) ∈ T.orientedCarrier) ∧
      InjOn γ (Icc 0 1) ∧ γ 0 = pt (z + δ) ∧ γ (1 / 2) = pt z ∧ γ 1 = pt (z - δ) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ F → γ t = pt z := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => pt (z + δ - 2 * δ * t)) (0, 0, -(2 * δ)) t := by
    intro t
    unfold pt
    refine (hasDerivAt_const t _).prodMk ((hasDerivAt_const t _).prodMk ?_)
    simpa using ((hasDerivAt_id t).const_mul (2 * δ)).const_sub (z + δ)
  refine ⟨fun t => pt (z + δ - 2 * δ * t), fun t ht => ⟨(hd t).differentiableAt, ?_⟩,
    fun t _ t' _ e => ?_, congrArg pt (by ring), congrArg pt (by ring), congrArg pt (by ring),
    fun t ht hin => ?_⟩
  · rw [(hd t).deriv, hT.mem_orientedCarrier_iff]
    exact ⟨⟨_, ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩, rfl⟩, rfl, rfl,
      by show -(2 * δ) < 0; linarith⟩
  · have e' : z + δ - 2 * δ * t = z + δ - 2 * δ * t' := pt_injective e
    have e'' : δ * (t - t') = 0 := by linarith
    rcases mul_eq_zero.1 e'' with h | h
    · exact absurd h hδ.ne'
    · linarith
  · exact congrArg pt (hfree _ ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩ hin)

/-- Moving a point of the vertical line up moves its height. -/
theorem pt_add (z h : ℝ) : pt z + (0, 0, h) = pt (z + h) := by
  simp [pt]

/-- A point of the vertical line strictly inside the box of a vertical strand is a point of the
strand that is not an end point. -/
theorem IsStrand.pt_inner {T : TangleB 1 0} (hT : IsStrand T) {z : ℝ}
    (hz : z ∈ Ioo (0 : ℝ) T.height) :
    pt z ∈ T.carrier ∧ 0 < (pt z).2.2 ∧ (pt z).2.2 < T.height :=
  ⟨hT.mem_carrier_iff.2 ⟨z, ⟨hz.1.le, hz.2.le⟩, rfl⟩, hz.1, hz.2⟩

/-! ### Sets of chords on a strand -/

/-- One chord between two different points of a vertical strand, off its end points: the chord is
not degenerate, its feet are such points, and no point lies on two chords. -/
theorem IsStrand.chords_single {T : TangleB 1 0} (hT : IsStrand T) {a b : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) T.height) (hb : b ∈ Ioo (0 : ℝ) T.height) (hab : a ≠ b) :
    (∀ s ∈ ({s(pt a, pt b)} : Finset (Sym2 (ℝ × ℝ × ℝ))), ¬ s.IsDiag ∧
        ∀ p ∈ s, p ∈ T.carrier ∧ 0 < p.2.2 ∧ p.2.2 < T.height) ∧
      ∀ s ∈ ({s(pt a, pt b)} : Finset (Sym2 (ℝ × ℝ × ℝ))),
        ∀ s' ∈ ({s(pt a, pt b)} : Finset (Sym2 (ℝ × ℝ × ℝ))), ∀ p, p ∈ s → p ∈ s' → s = s' := by
  refine ⟨fun s hs => ?_, fun s hs s' hs' _ _ _ => ?_⟩
  · rw [Finset.mem_singleton.1 hs]
    exact ⟨fun h => hab (pt_injective (Sym2.mk_isDiag_iff.1 h)),
      Sym2.ball.2 ⟨hT.pt_inner ha, hT.pt_inner hb⟩⟩
  · rw [Finset.mem_singleton.1 hs, Finset.mem_singleton.1 hs']

/-- Two chords between four different points of a vertical strand, off its end points: the chords
are not degenerate, their feet are such points, and no point lies on two chords. -/
theorem IsStrand.chords_pair {T : TangleB 1 0} (hT : IsStrand T) {a b c d : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) T.height) (hb : b ∈ Ioo (0 : ℝ) T.height)
    (hc : c ∈ Ioo (0 : ℝ) T.height) (hd : d ∈ Ioo (0 : ℝ) T.height)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (∀ s ∈ ({s(pt a, pt b), s(pt c, pt d)} : Finset (Sym2 (ℝ × ℝ × ℝ))), ¬ s.IsDiag ∧
        ∀ p ∈ s, p ∈ T.carrier ∧ 0 < p.2.2 ∧ p.2.2 < T.height) ∧
      ∀ s ∈ ({s(pt a, pt b), s(pt c, pt d)} : Finset (Sym2 (ℝ × ℝ × ℝ))),
        ∀ s' ∈ ({s(pt a, pt b), s(pt c, pt d)} : Finset (Sym2 (ℝ × ℝ × ℝ))),
          ∀ p, p ∈ s → p ∈ s' → s = s' := by
  have key : ∀ p, p ∈ s(pt a, pt b) → p ∈ s(pt c, pt d) → False := by
    intro p hp hp'
    rcases Sym2.mem_iff.1 hp with rfl | rfl <;> rcases Sym2.mem_iff.1 hp' with h | h
    · exact hac (pt_injective h)
    · exact had (pt_injective h)
    · exact hbc (pt_injective h)
    · exact hbd (pt_injective h)
  refine ⟨fun s hs => ?_, fun s hs s' hs' p hp hp' => ?_⟩
  · rcases Finset.mem_insert.1 hs with rfl | hs
    · exact ⟨fun h => hab (pt_injective (Sym2.mk_isDiag_iff.1 h)),
        Sym2.ball.2 ⟨hT.pt_inner ha, hT.pt_inner hb⟩⟩
    · rw [Finset.mem_singleton.1 hs]
      exact ⟨fun h => hcd (pt_injective (Sym2.mk_isDiag_iff.1 h)),
        Sym2.ball.2 ⟨hT.pt_inner hc, hT.pt_inner hd⟩⟩
  · rcases Finset.mem_insert.1 hs with rfl | hs <;> rcases Finset.mem_insert.1 hs' with rfl | hs'
    · rfl
    · rw [Finset.mem_singleton.1 hs'] at hp'
      exact (key p hp hp').elim
    · rw [Finset.mem_singleton.1 hs] at hp
      exact (key p hp' hp).elim
    · rw [Finset.mem_singleton.1 hs, Finset.mem_singleton.1 hs']

/-! ### Counting chords -/

/-- The ends of a path that passes once through each of its points and meets no marked point
other than its middle point are not marked. -/
theorem notMem_marked_of_around {F : Set (ℝ × ℝ × ℝ)} {γ : ℝ → ℝ × ℝ × ℝ} {p : ℝ × ℝ × ℝ}
    (hinj : InjOn γ (Icc 0 1)) (h2 : γ (1 / 2) = p)
    (hav : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ F → γ t = p) : γ 0 ∉ F ∧ γ 1 ∉ F := by
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have m2 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have e := hinj m0 m2 ((hav 0 m0 h).trans h2.symm)
    norm_num at e
  · have e := hinj m1 m2 ((hav 1 m1 h).trans h2.symm)
    norm_num at e

/-- A chord from `r` to a point that is neither `r` nor a foot of a chord of `E` is a new chord:
with it the set has one chord more. -/
theorem card_insert_chord {E : Finset (Sym2 (ℝ × ℝ × ℝ))} {r x : ℝ × ℝ × ℝ}
    (hx : x ∉ {u | u = r ∨ ∃ s ∈ E, u ∈ s}) : (insert s(r, x) E).card = E.card + 1 :=
  Finset.card_insert_of_notMem fun h => hx (Or.inr ⟨_, h, Sym2.mem_mk_right r x⟩)

/-- Sliding a foot of a chord to a point that is no foot of another chord keeps the number of
chords. -/
theorem card_slide {I : Set (ℝ × ℝ × ℝ)} {C : Finset (Sym2 (ℝ × ℝ × ℝ))} {p q p' : ℝ × ℝ × ℝ}
    {γ : ℝ → ℝ × ℝ × ℝ} (hpq : s(p, q) ∈ C) (h1 : γ 1 = p')
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ I ∧ ∀ s ∈ C, γ t ∈ s → γ t = p) :
    (insert s(p', q) (C.erase s(p, q))).card = C.card := by
  rw [Finset.card_insert_of_notMem, Finset.card_erase_of_mem hpq]
  · exact Nat.sub_add_cancel (Finset.card_pos.2 ⟨_, hpq⟩)
  · intro h
    have h' := Finset.mem_erase.1 h
    have e := (hmem 1 ⟨zero_le_one, le_rfl⟩).2 _ h'.2 (h1 ▸ Sym2.mem_mk_left p' q)
    rw [h1] at e
    exact h'.1 (by rw [e])

/-- A function on a set of generators of a free module that vanishes, after linear extension, on
a set of elements gives a linear functional on the quotient by their span, with the same values on
the classes of the generators. -/
theorem exists_linearMap_quotient_span {R X : Type*} [CommRing R] (S : Set (X →₀ R)) (f : X → R)
    (hf : ∀ z ∈ S, Finsupp.lift R R X f z = 0) :
    ∃ φ : ((X →₀ R) ⧸ Submodule.span R S) →ₗ[R] R,
      ∀ x, φ (Submodule.Quotient.mk (Finsupp.single x 1)) = f x := by
  refine ⟨(Submodule.span R S).liftQ (Finsupp.lift R R X f)
    (Submodule.span_le.2 fun z hz => LinearMap.mem_ker.2 (hf z hz)), fun x => ?_⟩
  rw [Submodule.liftQ_apply]
  simp [Finsupp.lift_apply]

/-- The linear extension of a function on the generators takes its value at a generator. -/
theorem lift_single_one {R X : Type*} [CommRing R] (f : X → R) (x : X) :
    Finsupp.lift R R X f (Finsupp.single x 1) = f x := by
  simp [Finsupp.lift_apply]

/-! ### Two chords on a strand: sliding a foot -/

/-- A height that is not between two others lies on the same side of both. -/
theorem lt_iff_of_notMem_uIcc {a b u : ℝ} (h : u ∉ uIcc a b) :
    (u < a ↔ u < b) ∧ (a < u ↔ b < u) := by
  rcases lt_or_ge u (min a b) with h' | h'
  · have ha := min_le_left a b
    have hb := min_le_right a b
    exact ⟨⟨fun _ => by linarith, fun _ => by linarith⟩,
      ⟨fun _ => by linarith, fun _ => by linarith⟩⟩
  · have h'' : max a b < u := by
      by_contra hc
      exact h ⟨h', not_lt.1 hc⟩
    have ha := le_max_left a b
    have hb := le_max_right a b
    exact ⟨⟨fun _ => by linarith, fun _ => by linarith⟩,
      ⟨fun _ => by linarith, fun _ => by linarith⟩⟩

/-- The differences of two heights to a height that is not between them have the same sign. -/
theorem sign_sub_eq_of_notMem_uIcc {a b u : ℝ} (h : u ∉ uIcc a b) :
    SignType.sign (a - u) = SignType.sign (b - u) := by
  rcases lt_trichotomy u a with h' | rfl | h'
  · rw [sign_pos (sub_pos.2 h'), sign_pos (sub_pos.2 ((lt_iff_of_notMem_uIcc h).1.1 h'))]
  · exact (h left_mem_uIcc).elim
  · rw [sign_neg (sub_neg.2 h'), sign_neg (sub_neg.2 ((lt_iff_of_notMem_uIcc h).2.1 h'))]

/-- A set of two chords on a vertical strand, one of them with a foot that slides: the other
chord is not touched, and its feet do not have their heights between those of the two ends of the
slide. -/
theorem IsStrand.slide_pair {T : TangleB 1 0} (hT : IsStrand T)
    {C : Finset (Sym2 (ℝ × ℝ × ℝ))} (hfeet : ∀ s ∈ C, ∀ u ∈ s, u ∈ T.carrier)
    (hdisj : ∀ s ∈ C, ∀ s' ∈ C, ∀ u, u ∈ s → u ∈ s' → s = s')
    {p q p' : ℝ × ℝ × ℝ} {γ : ℝ → ℝ × ℝ × ℝ} (hpq : s(p, q) ∈ C)
    (hγ : ContinuousOn γ (Icc 0 1)) (h0 : γ 0 = p) (h1 : γ 1 = p')
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, (γ t ∈ T.carrier ∧ 0 < (γ t).2.2 ∧ (γ t).2.2 < T.height) ∧
      ∀ s ∈ C, γ t ∈ s → γ t = p) (h2 : C.card = 2) :
    ∃ s', s' ≠ s(p, q) ∧ s' ≠ s(p', q) ∧ C = {s(p, q), s'} ∧
      insert s(p', q) (C.erase s(p, q)) = {s(p', q), s'} ∧
      ∀ u ∈ s', u.2.2 ∉ uIcc p.2.2 p'.2.2 := by
  obtain ⟨s', hs', hne⟩ : ∃ s' ∈ C, s' ≠ s(p, q) := by
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 h2
    rcases Finset.mem_insert.1 hpq with h | h
    · exact ⟨y, by simp, fun e => hxy (h.symm.trans e.symm)⟩
    · rw [Finset.mem_singleton] at h
      exact ⟨x, by simp, fun e => hxy (e.trans h)⟩
  have hC : C = {s(p, q), s'} := by
    refine (Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_).symm
    · rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hpq
      · rw [Finset.mem_singleton.1 hx]
        exact hs'
    · rw [h2, Finset.card_pair hne.symm]
  have herase : C.erase s(p, q) = {s'} := by
    rw [hC, Finset.erase_insert (fun h => hne (Finset.mem_singleton.1 h).symm)]
  refine ⟨s', hne, fun e => ?_, hC, by rw [herase], fun u hu =>
    hT.notMem_uIcc_of_slide hγ h0 h1 hmem hs' hu (hfeet s' hs' u hu) ?_⟩
  · have e' := (hmem 1 ⟨zero_le_one, le_rfl⟩).2 s' hs' (by
      rw [h1, e]
      exact Sym2.mem_mk_left _ _)
    rw [h1] at e'
    exact hne (by rw [e, e'])
  · rintro rfl
    exact hne (hdisj s' hs' _ hpq u hu (Sym2.mem_mk_left _ _))

/-! ### Two chords that cross -/

/-- The sign that tells where the point `u` lies, by its height, relative to the feet of the
chord `s`: `-1` when it is strictly between them, `1` when it is above both or below both, and
`0` when it is at the height of a foot. -/
noncomputable def side (u : ℝ × ℝ × ℝ) (s : Sym2 (ℝ × ℝ × ℝ)) : SignType :=
  Sym2.lift ⟨fun a b => SignType.sign (a.2.2 - u.2.2) * SignType.sign (b.2.2 - u.2.2),
    fun _ _ => mul_comm _ _⟩ s

/-- The sign of a point relative to a chord with given feet. -/
theorem side_mk (u a b : ℝ × ℝ × ℝ) :
    side u s(a, b) = SignType.sign (a.2.2 - u.2.2) * SignType.sign (b.2.2 - u.2.2) :=
  rfl

/-- The sign that tells how two chords lie relative to each other by the heights of their feet:
the product of the signs of the two feet of the second relative to the first.  It is `-1` when
exactly one foot of the second is strictly between the feet of the first and the other foot is
above both or below both. -/
noncomputable def link (s s' : Sym2 (ℝ × ℝ × ℝ)) : SignType :=
  Sym2.lift ⟨fun c d => side c s * side d s, fun _ _ => mul_comm _ _⟩ s'

/-- The sign of two chords, the second with given feet. -/
theorem link_mk (s : Sym2 (ℝ × ℝ × ℝ)) (c d : ℝ × ℝ × ℝ) :
    link s s(c, d) = side c s * side d s :=
  rfl

/-- The sign of two chords does not depend on their order. -/
theorem link_comm (s s' : Sym2 (ℝ × ℝ × ℝ)) : link s s' = link s' s := by
  induction s using Sym2.ind with | _ a b =>
  induction s' using Sym2.ind with | _ c d =>
  have h : ∀ x y : ℝ, SignType.sign (x - y) = -SignType.sign (y - x) := fun x y => by
    rw [← neg_sub, Left.sign_neg]
  rw [link_mk, link_mk, side_mk, side_mk, side_mk, side_mk, h c.2.2 a.2.2, h d.2.2 a.2.2,
    h c.2.2 b.2.2, h d.2.2 b.2.2]
  generalize SignType.sign (a.2.2 - c.2.2) = s₁
  generalize SignType.sign (b.2.2 - c.2.2) = s₂
  generalize SignType.sign (a.2.2 - d.2.2) = s₃
  generalize SignType.sign (b.2.2 - d.2.2) = s₄
  revert s₁ s₂ s₃ s₄
  decide

/-- A chord does not cross itself. -/
theorem link_self_ne (s : Sym2 (ℝ × ℝ × ℝ)) : link s s ≠ -1 := by
  induction s using Sym2.ind with | _ a b =>
  rw [link_mk, side_mk, side_mk, sub_self, sign_zero, zero_mul, zero_mul]
  decide

/-- The set `C` consists of two chords that cross, by the heights of their feet: exactly one foot
of one chord is strictly between the feet of the other. -/
def Crossed (C : Finset (Sym2 (ℝ × ℝ × ℝ))) : Prop :=
  C.card = 2 ∧ ∃ s ∈ C, ∃ s' ∈ C, link s s' = -1

/-- Two different chords cross exactly when their sign is `-1`. -/
theorem crossed_pair {s s' : Sym2 (ℝ × ℝ × ℝ)} (h : s ≠ s') :
    Crossed {s, s'} ↔ link s s' = -1 := by
  constructor
  · rintro ⟨-, u, hu, v, hv, e⟩
    have hu' : u = s ∨ u = s' := by simpa using hu
    have hv' : v = s ∨ v = s' := by simpa using hv
    rcases hu' with hu' | hu' <;> rcases hv' with hv' | hv' <;> rw [hu', hv'] at e
    · exact (link_self_ne _ e).elim
    · exact e
    · rw [link_comm] at e
      exact e
    · exact (link_self_ne _ e).elim
  · exact fun e => ⟨Finset.card_pair h, s, by simp, s', by simp, e⟩

/-- Two different chords on the vertical line cross exactly when the product of the signs of the
four differences of the heights of a foot of one and a foot of the other is `-1`. -/
theorem crossed_pt_pair {a b c d : ℝ} (h : s(pt a, pt b) ≠ s(pt c, pt d)) :
    Crossed {s(pt a, pt b), s(pt c, pt d)} ↔
      SignType.sign (a - c) * SignType.sign (b - c) *
        (SignType.sign (a - d) * SignType.sign (b - d)) = -1 :=
  crossed_pair h

/-- Sliding a foot along a vertical strand does not change whether two chords cross. -/
theorem IsStrand.crossed_slide {T : TangleB 1 0} (hT : IsStrand T)
    {C : Finset (Sym2 (ℝ × ℝ × ℝ))} (hfeet : ∀ s ∈ C, ∀ u ∈ s, u ∈ T.carrier)
    (hdisj : ∀ s ∈ C, ∀ s' ∈ C, ∀ u, u ∈ s → u ∈ s' → s = s')
    {p q p' : ℝ × ℝ × ℝ} {γ : ℝ → ℝ × ℝ × ℝ} (hpq : s(p, q) ∈ C)
    (hγ : ContinuousOn γ (Icc 0 1)) (h0 : γ 0 = p) (h1 : γ 1 = p')
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, (γ t ∈ T.carrier ∧ 0 < (γ t).2.2 ∧ (γ t).2.2 < T.height) ∧
      ∀ s ∈ C, γ t ∈ s → γ t = p) :
    Crossed (insert s(p', q) (C.erase s(p, q))) ↔ Crossed C := by
  have hcard := card_slide (I := {u | u ∈ T.carrier ∧ 0 < u.2.2 ∧ u.2.2 < T.height}) hpq h1 hmem
  by_cases h2 : C.card = 2
  · obtain ⟨s', hne, hne', hC, hC', hside⟩ := hT.slide_pair hfeet hdisj hpq hγ h0 h1 hmem h2
    rw [hC', crossed_pair hne'.symm]
    conv_rhs => rw [hC, crossed_pair hne.symm]
    suffices e : link s(p', q) s' = link s(p, q) s' by rw [e]
    clear hC hC' hne hne' hcard
    induction s' using Sym2.ind with | _ c d =>
    rw [link_mk, link_mk, side_mk, side_mk, side_mk, side_mk,
      sign_sub_eq_of_notMem_uIcc (hside c (Sym2.mem_mk_left c d)),
      sign_sub_eq_of_notMem_uIcc (hside d (Sym2.mem_mk_right c d))]
  · exact ⟨fun h => (h2 (hcard ▸ h.1)).elim, fun h => (h2 h.1).elim⟩

/-- Signs around two feet: for a point just above and a point just below each of two different
heights `p` and `q`, with `q` not between the two points at `p` and `p` not between the two points
at `q`, the point above `p` and the point below `q` lie in the same way relative to `p` and `q`,
and so do the point below `p` and the point above `q`. -/
theorem sign_mul_sign_around {p q x₁ x₂ x₃ x₄ : ℝ} (h₂ : x₂ < p) (h₁ : p < x₁)
    (hq : q ∉ Icc x₂ x₁) (h₄ : x₄ < q) (h₃ : q < x₃) (hp : p ∉ Icc x₄ x₃) :
    SignType.sign (x₁ - p) * SignType.sign (x₁ - q) =
        SignType.sign (x₄ - p) * SignType.sign (x₄ - q) ∧
      SignType.sign (x₂ - p) * SignType.sign (x₂ - q) =
        SignType.sign (x₃ - p) * SignType.sign (x₃ - q) := by
  rcases lt_trichotomy p q with h | rfl | h
  · have hq' : x₁ < q := by
      by_contra hc
      exact hq ⟨by linarith, not_lt.1 hc⟩
    have hp' : p < x₄ := by
      by_contra hc
      exact hp ⟨not_lt.1 hc, by linarith⟩
    rw [sign_pos (sub_pos.2 h₁), sign_neg (sub_neg.2 hq'), sign_pos (sub_pos.2 hp'),
      sign_neg (sub_neg.2 h₄), sign_neg (sub_neg.2 h₂), sign_neg (show x₂ - q < 0 by linarith),
      sign_pos (show 0 < x₃ - p by linarith), sign_pos (sub_pos.2 h₃)]
    exact ⟨rfl, rfl⟩
  · exact (hq ⟨h₂.le, h₁.le⟩).elim
  · have hq' : q < x₂ := by
      by_contra hc
      exact hq ⟨not_lt.1 hc, by linarith⟩
    have hp' : x₃ < p := by
      by_contra hc
      exact hp ⟨by linarith, not_lt.1 hc⟩
    rw [sign_pos (sub_pos.2 h₁), sign_pos (show 0 < x₁ - q by linarith),
      sign_neg (show x₄ - p < 0 by linarith), sign_neg (sub_neg.2 h₄), sign_neg (sub_neg.2 h₂),
      sign_pos (sub_pos.2 hq'), sign_neg (sub_neg.2 hp'), sign_pos (sub_pos.2 h₃)]
    exact ⟨rfl, rfl⟩

/-- On a vertical strand, let a chord from `r` end just before or just after a foot of a chord
with feet `p` and `q`.  The diagram in which it ends just before `p` has two crossing chords
exactly when the one in which it ends just after `q` has, and likewise for just after `p` and
just before `q`: the number of crossings satisfies the four-term relation. -/
theorem IsStrand.crossed_fourTerm {T : TangleB 1 0} (hT : IsStrand T)
    {E : Finset (Sym2 (ℝ × ℝ × ℝ))} {p q r x₁ x₂ x₃ x₄ : ℝ × ℝ × ℝ} (hpq : s(p, q) ∈ E)
    (hne : p ≠ q) (hp : p ∈ T.carrier) (hq : q ∈ T.carrier)
    (hA : ∃ γ : ℝ → ℝ × ℝ × ℝ,
      (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ γ t ∧ (γ t, deriv γ t) ∈ T.orientedCarrier) ∧
      InjOn γ (Icc 0 1) ∧ γ 0 = x₁ ∧ γ (1 / 2) = p ∧ γ 1 = x₂ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ {u | u = r ∨ ∃ s ∈ E, u ∈ s} → γ t = p)
    (hB : ∃ γ : ℝ → ℝ × ℝ × ℝ,
      (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ γ t ∧ (γ t, deriv γ t) ∈ T.orientedCarrier) ∧
      InjOn γ (Icc 0 1) ∧ γ 0 = x₃ ∧ γ (1 / 2) = q ∧ γ 1 = x₄ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ {u | u = r ∨ ∃ s ∈ E, u ∈ s} → γ t = q) :
    (Crossed (insert s(r, x₁) E) ↔ Crossed (insert s(r, x₄) E)) ∧
      (Crossed (insert s(r, x₂) E) ↔ Crossed (insert s(r, x₃) E)) := by
  obtain ⟨γ, hrun, hinj, h0, h2, h1, hav⟩ := hA
  obtain ⟨γ', hrun', hinj', h0', h2', h1', hav'⟩ := hB
  obtain ⟨hx₂, hx₁, hF⟩ := hT.around_heights hrun h0 h2 h1 hav
  obtain ⟨hx₄, hx₃, hF'⟩ := hT.around_heights hrun' h0' h2' h1' hav'
  have hq' := hF q (Or.inr ⟨_, hpq, Sym2.mem_mk_right p q⟩) hq (Ne.symm hne)
  have hp' := hF' p (Or.inr ⟨_, hpq, Sym2.mem_mk_left p q⟩) hp hne
  have n := notMem_marked_of_around hinj h2 hav
  have n' := notMem_marked_of_around hinj' h2' hav'
  rw [h0, h1] at n
  rw [h0', h1'] at n'
  have c₁ := card_insert_chord n.1
  have c₂ := card_insert_chord n.2
  have c₃ := card_insert_chord n'.1
  have c₄ := card_insert_chord n'.2
  by_cases hE : E.card = 1
  · obtain ⟨e, rfl⟩ := Finset.card_eq_one.1 hE
    obtain rfl : s(p, q) = e := Finset.mem_singleton.1 hpq
    have key := sign_mul_sign_around hx₂ hx₁ hq' hx₄ hx₃ hp'
    have d : ∀ x, x ∉ {u | u = r ∨ ∃ s ∈ ({s(p, q)} : Finset (Sym2 (ℝ × ℝ × ℝ))), u ∈ s} →
        s(r, x) ≠ s(p, q) := fun x hx e =>
      hx (Or.inr ⟨_, Finset.mem_singleton_self _, e ▸ Sym2.mem_mk_right r x⟩)
    rw [crossed_pair (d _ n.1), crossed_pair (d _ n'.2), crossed_pair (d _ n.2),
      crossed_pair (d _ n'.1), link_mk, link_mk, link_mk, link_mk]
    simp only [side_mk]
    rw [mul_mul_mul_comm, key.1, mul_mul_mul_comm (SignType.sign (r.2.2 - p.2.2))
      (SignType.sign (x₂.2.2 - p.2.2)), key.2, mul_mul_mul_comm (SignType.sign (r.2.2 - p.2.2))
      (SignType.sign (x₄.2.2 - p.2.2)), mul_mul_mul_comm (SignType.sign (r.2.2 - p.2.2))
      (SignType.sign (x₃.2.2 - p.2.2))]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · exact ⟨⟨fun h => (hE (by have := h.1; omega)).elim, fun h => (hE (by have := h.1; omega)).elim⟩,
      ⟨fun h => (hE (by have := h.1; omega)).elim, fun h => (hE (by have := h.1; omega)).elim⟩⟩

/-! ### Two chords side by side -/

/-- The set `C` consists of two chords that lie side by side along the vertical line: both feet
of one chord are above both feet of the other. -/
def Parallel (C : Finset (Sym2 (ℝ × ℝ × ℝ))) : Prop :=
  C.card = 2 ∧ ∃ s ∈ C, ∃ s' ∈ C, ∀ u ∈ s, ∀ v ∈ s', v.2.2 < u.2.2

/-- Two different chords lie side by side exactly when the feet of one are above the feet of the
other. -/
theorem parallel_pair {s s' : Sym2 (ℝ × ℝ × ℝ)} (h : s ≠ s') :
    Parallel {s, s'} ↔
      (∀ u ∈ s, ∀ v ∈ s', v.2.2 < u.2.2) ∨ ∀ u ∈ s', ∀ v ∈ s, v.2.2 < u.2.2 := by
  have hself : ∀ t : Sym2 (ℝ × ℝ × ℝ), ¬ ∀ u ∈ t, ∀ v ∈ t, v.2.2 < u.2.2 := by
    intro t ht
    induction t using Sym2.ind with | _ a b =>
    exact lt_irrefl _ (ht a (Sym2.mem_mk_left a b) a (Sym2.mem_mk_left a b))
  constructor
  · rintro ⟨-, u, hu, v, hv, e⟩
    have hu' : u = s ∨ u = s' := by simpa using hu
    have hv' : v = s ∨ v = s' := by simpa using hv
    rcases hu' with hu' | hu' <;> rcases hv' with hv' | hv' <;> rw [hu', hv'] at e
    · exact (hself _ e).elim
    · exact Or.inl e
    · exact Or.inr e
    · exact (hself _ e).elim
  · rintro (e | e)
    · exact ⟨Finset.card_pair h, s, by simp, s', by simp, e⟩
    · exact ⟨Finset.card_pair h, s', by simp, s, by simp, e⟩

/-- Sliding a foot along a vertical strand does not change whether two chords lie side by
side. -/
theorem IsStrand.parallel_slide {T : TangleB 1 0} (hT : IsStrand T)
    {C : Finset (Sym2 (ℝ × ℝ × ℝ))} (hfeet : ∀ s ∈ C, ∀ u ∈ s, u ∈ T.carrier)
    (hdisj : ∀ s ∈ C, ∀ s' ∈ C, ∀ u, u ∈ s → u ∈ s' → s = s')
    {p q p' : ℝ × ℝ × ℝ} {γ : ℝ → ℝ × ℝ × ℝ} (hpq : s(p, q) ∈ C)
    (hγ : ContinuousOn γ (Icc 0 1)) (h0 : γ 0 = p) (h1 : γ 1 = p')
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, (γ t ∈ T.carrier ∧ 0 < (γ t).2.2 ∧ (γ t).2.2 < T.height) ∧
      ∀ s ∈ C, γ t ∈ s → γ t = p) :
    Parallel (insert s(p', q) (C.erase s(p, q))) ↔ Parallel C := by
  have hcard := card_slide (I := {u | u ∈ T.carrier ∧ 0 < u.2.2 ∧ u.2.2 < T.height}) hpq h1 hmem
  by_cases h2 : C.card = 2
  · obtain ⟨s', hne, hne', hC, hC', hside⟩ := hT.slide_pair hfeet hdisj hpq hγ h0 h1 hmem h2
    rw [hC', parallel_pair hne'.symm]
    conv_rhs => rw [hC, parallel_pair hne.symm]
    have e1 : ∀ v ∈ s', (v.2.2 < p'.2.2 ↔ v.2.2 < p.2.2) := fun v hv =>
      (lt_iff_of_notMem_uIcc (hside v hv)).1.symm
    have e2 : ∀ v ∈ s', (p'.2.2 < v.2.2 ↔ p.2.2 < v.2.2) := fun v hv =>
      (lt_iff_of_notMem_uIcc (hside v hv)).2.symm
    simp only [Sym2.ball]
    constructor
    · rintro (⟨k1, k2⟩ | k)
      · exact Or.inl ⟨fun v hv => (e1 v hv).1 (k1 v hv), k2⟩
      · exact Or.inr fun u hu => ⟨(e2 u hu).1 (k u hu).1, (k u hu).2⟩
    · rintro (⟨k1, k2⟩ | k)
      · exact Or.inl ⟨fun v hv => (e1 v hv).2 (k1 v hv), k2⟩
      · exact Or.inr fun u hu => ⟨(e2 u hu).2 (k u hu).1, (k u hu).2⟩
  · exact ⟨fun h => (h2 (hcard ▸ h.1)).elim, fun h => (h2 h.1).elim⟩

/-! ### The four diagrams of a four-term relation on a strand -/

/-- On a vertical strand take a chord between the heights `q + 2d` and `q` and a point of height
`r` above `q + 3d`.  The descent from `q + 3d` to `q + d` passes the upper foot and the descent
from `q + d` to `q - d` passes the lower foot, both running along the strand in its direction
without meeting the other foot or the point of height `r`. -/
theorem IsStrand.exists_around_pair {T : TangleB 1 0} (hT : IsStrand T) {q d r : ℝ}
    (hd : 0 < d) (hq : 0 ≤ q - d) (hr : q + 3 * d < r) (hrT : r ≤ T.height) :
    (∃ γ : ℝ → ℝ × ℝ × ℝ,
      (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ γ t ∧ (γ t, deriv γ t) ∈ T.orientedCarrier) ∧
      InjOn γ (Icc 0 1) ∧ γ 0 = pt (q + 3 * d) ∧ γ (1 / 2) = pt (q + 2 * d) ∧
      γ 1 = pt (q + d) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        γ t ∈ {u | u = pt r ∨ ∃ s ∈ ({s(pt (q + 2 * d), pt q)} : Finset (Sym2 (ℝ × ℝ × ℝ))),
          u ∈ s} → γ t = pt (q + 2 * d)) ∧
    ∃ γ : ℝ → ℝ × ℝ × ℝ,
      (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ γ t ∧ (γ t, deriv γ t) ∈ T.orientedCarrier) ∧
      InjOn γ (Icc 0 1) ∧ γ 0 = pt (q + d) ∧ γ (1 / 2) = pt q ∧
      γ 1 = pt (q - d) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        γ t ∈ {u | u = pt r ∨ ∃ s ∈ ({s(pt (q + 2 * d), pt q)} : Finset (Sym2 (ℝ × ℝ × ℝ))),
          u ∈ s} → γ t = pt q := by
  have hmem : ∀ z : ℝ, pt z ∈ {u | u = pt r ∨
      ∃ s ∈ ({s(pt (q + 2 * d), pt q)} : Finset (Sym2 (ℝ × ℝ × ℝ))), u ∈ s} →
      z = r ∨ z = q + 2 * d ∨ z = q := by
    rintro z (e | ⟨s, hs, hin⟩)
    · exact Or.inl (pt_injective e)
    · rw [Finset.mem_singleton.1 hs] at hin
      rcases Sym2.mem_iff.1 hin with e | e
      · exact Or.inr (Or.inl (pt_injective e))
      · exact Or.inr (Or.inr (pt_injective e))
  constructor
  · obtain ⟨γ, hrun, hinj, h0, h2, h1, hav⟩ := hT.exists_around
      {u | u = pt r ∨ ∃ s ∈ ({s(pt (q + 2 * d), pt q)} : Finset (Sym2 (ℝ × ℝ × ℝ))), u ∈ s}
      (z := q + 2 * d) hd (by linarith) (by linarith) (fun z' hz' hin => by
        rcases hmem z' hin with e | e | e
        · linarith [hz'.2]
        · exact e
        · linarith [hz'.1])
    exact ⟨γ, hrun, hinj, h0.trans (congrArg pt (by ring)), h2, h1.trans (congrArg pt (by ring)),
      hav⟩
  · obtain ⟨γ, hrun, hinj, h0, h2, h1, hav⟩ := hT.exists_around
      {u | u = pt r ∨ ∃ s ∈ ({s(pt (q + 2 * d), pt q)} : Finset (Sym2 (ℝ × ℝ × ℝ))), u ∈ s}
      (z := q) hd hq (by linarith) (fun z' hz' hin => by
        rcases hmem z' hin with e | e | e
        · linarith [hz'.2]
        · linarith [hz'.2]
        · exact e)
    exact ⟨γ, hrun, hinj, h0, h2, h1, hav⟩

/-! ### The three patterns of two chords on the vertical line -/

/-- Two chords on the vertical line are different when a foot of one is no foot of the other. -/
theorem pair_ne {a b c d : ℝ} (hac : a ≠ c) (had : a ≠ d) : s(pt a, pt b) ≠ s(pt c, pt d) := by
  intro h
  rcases Sym2.eq_iff.1 h with ⟨e, -⟩ | ⟨e, -⟩
  · exact hac (pt_injective e)
  · exact had (pt_injective e)

/-- Two chords on the vertical line, the feet of one above the feet of the other, lie side by
side. -/
theorem parallel_of_lt {a b c d : ℝ} (hac : c < a) (hbc : c < b) (had : d < a) (hbd : d < b) :
    Parallel {s(pt a, pt b), s(pt c, pt d)} :=
  (parallel_pair (pair_ne hac.ne' had.ne')).2 (Or.inl (Sym2.ball.2
    ⟨Sym2.ball.2 ⟨hac, had⟩, Sym2.ball.2 ⟨hbc, hbd⟩⟩))

/-- Two chords on the vertical line, the feet of one above the feet of the other, do not
cross. -/
theorem not_crossed_of_lt {a b c d : ℝ} (hac : c < a) (hbc : c < b) (had : d < a) (hbd : d < b) :
    ¬ Crossed {s(pt a, pt b), s(pt c, pt d)} := by
  rw [crossed_pt_pair (pair_ne hac.ne' had.ne'), sign_pos (sub_pos.2 hac), sign_pos (sub_pos.2 hbc),
    sign_pos (sub_pos.2 had), sign_pos (sub_pos.2 hbd)]
  decide

/-- Two chords on the vertical line with feet at heights `d < b < c < a`, one chord from `a` to
`b` and one from `c` to `d`, cross. -/
theorem crossed_of_lt {a b c d : ℝ} (hac : c < a) (hbc : b < c) (hbd : d < b) :
    Crossed {s(pt a, pt b), s(pt c, pt d)} := by
  rw [crossed_pt_pair (pair_ne hac.ne' (by linarith : d < a).ne'), sign_pos (sub_pos.2 hac),
    sign_neg (sub_neg.2 hbc), sign_pos (show 0 < a - d by linarith), sign_pos (sub_pos.2 hbd)]
  decide

/-- Two chords on the vertical line, one from `a` to `b` and one with a foot strictly between
`b` and `a` and the other foot below `a`, do not lie side by side. -/
theorem not_parallel_of_nested {a b c d : ℝ} (hac : c < a) (hbc : b < c) (had : d < a) :
    ¬ Parallel {s(pt a, pt b), s(pt c, pt d)} := by
  rw [parallel_pair (pair_ne hac.ne' had.ne')]
  rintro (h | h)
  · have := h (pt b) (Sym2.mem_mk_right _ _) (pt c) (Sym2.mem_mk_left _ _)
    exact lt_asymm hbc this
  · have := h (pt c) (Sym2.mem_mk_left _ _) (pt a) (Sym2.mem_mk_left _ _)
    exact lt_asymm hac this

/-- On a vertical strand, a chord between the heights `q + 2d` and `q` and a chord from the
height `r` above `q + 3d` to one of the heights `q + 3d`, `q + d` and `q - d`, all inside the
box: the chords are not degenerate, their feet are points of the strand off its end points, and
no point lies on two chords. -/
theorem IsStrand.chords_family {T : TangleB 1 0} (hT : IsStrand T) {q d r x : ℝ} (hd : 0 < d)
    (hq : 0 < q - d) (hr : q + 3 * d < r) (hrT : r < T.height)
    (hx : x = q + 3 * d ∨ x = q + d ∨ x = q - d) :
    (∀ s ∈ ({s(pt r, pt x), s(pt (q + 2 * d), pt q)} : Finset (Sym2 (ℝ × ℝ × ℝ))),
        ¬ s.IsDiag ∧ ∀ p ∈ s, p ∈ T.carrier ∧ 0 < p.2.2 ∧ p.2.2 < T.height) ∧
      ∀ s ∈ ({s(pt r, pt x), s(pt (q + 2 * d), pt q)} : Finset (Sym2 (ℝ × ℝ × ℝ))),
        ∀ s' ∈ ({s(pt r, pt x), s(pt (q + 2 * d), pt q)} : Finset (Sym2 (ℝ × ℝ × ℝ))),
          ∀ p, p ∈ s → p ∈ s' → s = s' := by
  rcases hx with rfl | rfl | rfl <;>
    exact hT.chords_pair ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by intro h; linarith)
      (by intro h; linarith) (by intro h; linarith) (by intro h; linarith) (by intro h; linarith)
      (by intro h; linarith)

end TangleB.ChordStrand
