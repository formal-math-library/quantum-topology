/-
The waves and two points as a diagram of the trefoil.
-/
import Canon.HeegaardFloer.Holomorphic.KnotFiltered
import Canon.Lemmas.FloerAnalysis.CLS.CrossingFamilies
import Canon.Lemmas.FloerAnalysis.Diagram.GenusOneDiagrams
import Canon.Lemmas.Manifold3.PointedEquator
import Canon.Lemmas.Manifold3.TrefoilDiagram.PushedArcs
import Canon.Models.FurtherTheory.TrefoilDiagram.Splitting

/-!
# The diagram of the trefoil

The torus knot `(2 t, 3 t)` pushed off the Clifford torus meets it in two points, with the centred
coordinates `(-π / 5, π / 5)` and `(π / 5, -π / 5)`.  Between them its lower arc misses the lower
wave and its upper arc the upper wave.  So the waves with these points as basepoints are a
diagram of the knot, with the knot passing from the lower solid torus to the upper one at the
first point, for the standard orientation of the sphere and of the surface.

## Main definitions

* `FurtherTheory.TrefoilDiagram.wPoint`, `FurtherTheory.TrefoilDiagram.zPoint`: the basepoints.

## Main results

* `FurtherTheory.TrefoilDiagram.isKnotDiagram`: the diagram is compatible with the knot.
* `FurtherTheory.TrefoilDiagram.isComplexHeegaardDiagram`: the torus with the angle `θ₁ + i θ₂`
  is a complex structure of the diagram.
* `FurtherTheory.TrefoilDiagram.isDiagramOf`: so it is a doubly pointed diagram of the knot.
-/

noncomputable section

namespace FurtherTheory.TrefoilDiagram

open Metric Set Topology HeegaardFloer
open scoped Manifold ContDiff Real

/-- The first basepoint `(-π / 5, π / 5)`. -/
def wPoint : AngleTorus := pt (-(π / 5)) (π / 5)

/-- The second basepoint `(π / 5, -π / 5)`. -/
def zPoint : AngleTorus := pt (π / 5) (-(π / 5))

/-- The point of two angles on the Clifford torus is the embedded point of the torus. -/
theorem cliffordAngles_eq_embedding (a b : ℝ) :
    Manifold3.TrefoilDiagram.cliffordAngles a b = embedding (pt (a - π) (b - π)) := by
  refine Subtype.ext ?_
  rw [Manifold3.TrefoilDiagram.coe_cliffordAngles, coe_embedding_pt, add_sub_cancel,
    add_sub_cancel]
  ext i
  fin_cases i <;> simp [Knot.torusPoint] <;> ring

/-- Below the fixed point the amplitude wins at the angle `π / 5`. -/
theorem pi_div_five_lt : π / 5 < 4 / 3 * Real.sin (π / 5) :=
  lt_four_thirds_sin ⟨by positivity, by linarith [sigma_mem.1, Real.pi_pos]⟩

/-- The lower arc of the torus knot misses the lower wave. -/
theorem lower_avoid {t : ℝ} (ht : |t| ≤ 2 * π / 5) :
    |3 * t - 4 / 3 * Real.sin (2 * t)| < π := by
  have hπ := Real.pi_pos
  have h3 := Real.pi_gt_three
  have key : ∀ s ∈ Icc 0 (2 * π / 5), |3 * s - 4 / 3 * Real.sin (2 * s)| < π := by
    intro s hs
    have h0 : 0 ≤ Real.sin (2 * s) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hs.1]) (by linarith [hs.2])
    have h1 := Real.sin_le_one (2 * s)
    refine abs_lt.2 ⟨by linarith [hs.1], ?_⟩
    rcases le_or_gt s (π / 3) with hle | hgt
    · rcases hs.1.eq_or_lt with h | h
      · rw [← h]
        simpa using hπ
      · linarith [Real.sin_pos_of_pos_of_lt_pi (show 0 < 2 * s by linarith) (by linarith [hs.2])]
    · have h5 : Real.sin (π / 5) ≤ Real.sin (2 * s) := by
        rw [← Real.sin_pi_sub (2 * s)]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith)
          (by linarith [hs.2])
      linarith [pi_div_five_lt, hs.2]
  rcases le_total 0 t with h | h
  · exact key t ⟨h, (le_abs_self t).trans ht⟩
  · have h' := key (-t) ⟨by linarith, (neg_le_abs t).trans ht⟩
    rwa [mul_neg, mul_neg, Real.sin_neg, mul_neg, ← neg_add', ← sub_eq_add_neg, abs_neg] at h'

/-- The upper arc of the torus knot misses the upper wave. -/
theorem upper_avoid {t : ℝ} (ht : t ∈ Icc (2 * π / 5) (8 * π / 5)) :
    2 * t - π - 4 / 3 * Real.sin (3 * t) ∈ Ioo 0 (2 * π) := by
  have hπ := Real.pi_pos
  have h3 := Real.pi_gt_three
  have key : ∀ s ∈ Icc (2 * π / 5) π,
      2 * s - π - 4 / 3 * Real.sin (3 * s) ∈ Ioo 0 (2 * π) := by
    intro s hs
    refine ⟨?_, by linarith [hs.2, Real.neg_one_le_sin (3 * s)]⟩
    rcases lt_or_ge s (π / 2) with h1 | h1
    · have h : Real.sin (π / 5) ≤ -Real.sin (3 * s) := by
        rw [← Real.sin_sub_pi]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith)
          (by linarith [hs.1])
      linarith [pi_div_five_lt, hs.1]
    rcases lt_or_ge s (2 * π / 3) with h2 | h2
    · have e : Real.sin (3 * s) = Real.sin (3 * s - 2 * π) := (Real.sin_sub_two_pi _).symm
      have h : Real.sin (3 * s - 2 * π) < 0 :=
        Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
      linarith
    · set u := 3 * s - 2 * π with hu
      have e : Real.sin (3 * s) = Real.sin u := (Real.sin_sub_two_pi _).symm
      rw [e]
      rcases le_or_gt u (π / 2) with h4 | h4
      · rcases (show 0 ≤ u by linarith).eq_or_lt with h5 | h5
        · rw [← h5, Real.sin_zero]
          linarith
        · linarith [Real.sin_lt h5]
      · linarith [Real.sin_le_one u]
  rcases le_total t π with h | h
  · exact key t ⟨ht.1, h⟩
  · have h' := key (2 * π - t) ⟨by linarith [ht.2], by linarith⟩
    have e : Real.sin (3 * (2 * π - t)) = -Real.sin (3 * t) := by
      rw [show 3 * (2 * π - t) = -(3 * t) + ((3 : ℤ) : ℝ) * (2 * π) by push_cast; ring,
        Real.sin_add_int_mul_two_pi, Real.sin_neg]
    rw [e] at h'
    exact ⟨by linarith [h'.2], by linarith [h'.1]⟩

/-- The first basepoint is off both waves. -/
theorem wPoint_notMem (k : Fin 1) :
    wPoint ∉ range (lowerCurve k) ∧ wPoint ∉ range (upperCurve k) := by
  have h := pi_div_five_lt
  have h1 := Real.sin_le_one (π / 5)
  have h3 := Real.pi_gt_three
  refine ⟨pt_notMem_range_lowerCurve (-1) ?_, pt_notMem_range_upperCurve 0 ?_⟩ <;>
    simp only [Real.sin_neg, Int.cast_neg, Int.cast_one, Int.cast_zero] <;>
    constructor <;> linarith

/-- The second basepoint is off both waves. -/
theorem zPoint_notMem (k : Fin 1) :
    zPoint ∉ range (lowerCurve k) ∧ zPoint ∉ range (upperCurve k) := by
  have h := pi_div_five_lt
  have h1 := Real.sin_le_one (π / 5)
  have h3 := Real.pi_gt_three
  refine ⟨pt_notMem_range_lowerCurve 0 ?_, pt_notMem_range_upperCurve (-1) ?_⟩ <;>
    simp only [Real.sin_neg, Int.cast_neg, Int.cast_one, Int.cast_zero] <;>
    constructor <;> linarith

/-- The two basepoints differ. -/
theorem wPoint_ne_zPoint : wPoint ≠ zPoint := by
  intro h
  obtain ⟨⟨m, hm⟩, -⟩ := pt_eq_iff.1 h
  have h1 : ((-1 : ℤ) : ℝ) < m ∧ (m : ℝ) < (0 : ℤ) := by
    constructor <;> push_cast <;> nlinarith [Real.pi_pos]
  exact absurd h1.2 (by
    have := Int.cast_lt.1 h1.1
    exact_mod_cast (show ¬m < 0 by omega))

/-- The knot crosses the torus at the two basepoints. -/
theorem knot_eq_basepoints :
    Manifold3.TrefoilDiagram.knot 0 (2 * π / 5) = embedding wPoint ∧
      Manifold3.TrefoilDiagram.knot 0 (-(2 * π / 5)) = embedding zPoint := by
  rw [Manifold3.TrefoilDiagram.knot_two_pi_div_five,
    Manifold3.TrefoilDiagram.knot_neg_two_pi_div_five, cliffordAngles_eq_embedding,
    cliffordAngles_eq_embedding]
  constructor <;> refine congrArg embedding (pt_eq_iff.2 ?_)
  · exact ⟨⟨0, by push_cast; ring⟩, 0, by push_cast; ring⟩
  · exact ⟨⟨-1, by push_cast; ring⟩, -1, by push_cast; ring⟩

/-- The waves are curve families that cross. -/
theorem isCurveFamily_and_crosses : CurveFamily.IsCurveFamily lowerCurve ∧
    CurveFamily.IsCurveFamily upperCurve ∧ CurveFamily.Crosses lowerCurve upperCurve := by
  refine ⟨⟨fun _ _ _ h => congrArg Prod.fst h, fun i j h => absurd (Subsingleton.elim i j) h,
    fun i => (contMDiff_lowerCurve i).of_le (WithTop.coe_le_coe.2 le_top),
    velocity_lowerCurve_ne_zero⟩,
    ⟨fun _ _ _ h => congrArg Prod.snd h, fun i j h => absurd (Subsingleton.elim i j) h,
      fun i => (contMDiff_upperCurve i).of_le (WithTop.coe_le_coe.2 le_top),
      velocity_upperCurve_ne_zero⟩,
    fun i j _ _ h => transverse i j h⟩

/-- The circles of the one-member families, as the images of the waves. -/
theorem circleSet_eq :
    Manifold3.circleSet lowerCircle = embedding '' range (lowerCurve 0) ∧
      Manifold3.circleSet upperCircle = embedding '' range (upperCurve 0) := by
  constructor <;> ext p <;>
    simp [Manifold3.mem_circleSet, Fin.exists_fin_one, lowerCircle, upperCircle]

/-- A point of the lower circle is one of the wave. -/
theorem embedding_mem_circleSet_lower {q : AngleTorus} :
    embedding q ∈ Manifold3.circleSet lowerCircle ↔ q ∈ range (lowerCurve 0) := by
  rw [circleSet_eq.1, embedding_injective.mem_set_image]

/-- A point of the upper circle is one of the wave. -/
theorem embedding_mem_circleSet_upper {q : AngleTorus} :
    embedding q ∈ Manifold3.circleSet upperCircle ↔ q ∈ range (upperCurve 0) := by
  rw [circleSet_eq.2, embedding_injective.mem_set_image]

/-- Crossing charts are carried along embeddings. -/
private theorem exists_isCrossingChart_image {X M : Type*} [TopologicalSpace X]
    [TopologicalSpace M] {f : X → M} (hf : IsEmbedding f) {S A B : Set X} {p : X}
    {c : OpenPartialHomeomorph S ℂ} (hc : Manifold3.IsCrossingChart S A B p c) :
    ∃ c' : OpenPartialHomeomorph (f '' S) ℂ,
      Manifold3.IsCrossingChart (f '' S) (f '' A) (f '' B) (f p) c' := by
  refine ⟨(hf.homeomorphImage S).symm.transOpenPartialHomeomorph c, hc.1, ?_, fun z hz => ?_⟩
  · change f (c.symm 0 : X) = f p
    rw [hc.2.1]
  · have h := hc.2.2 z hz
    change (f (c.symm z : X) ∈ f '' A ↔ z.im = 0) ∧ (f (c.symm z : X) ∈ f '' B ↔ z.re = 0)
    rw [hf.injective.mem_set_image, hf.injective.mem_set_image]
    exact h

/-- **The diagram is compatible with the knot.** -/
theorem isKnotDiagram :
    Manifold3.IsKnotDiagram 1 1 solidTorusLe solidTorusGe lowerCircle upperCircle
      ![embedding wPoint] ![embedding zPoint] Manifold3.TrefoilDiagram.knot := by
  have hπ := Real.pi_pos
  obtain ⟨hw, hz⟩ := knot_eq_basepoints
  have hmem : ∀ q, embedding q ∈ solidTorusLe ∩ solidTorusGe := fun q =>
    isSurfaceComplexStructure.range_eq ▸ mem_range_self q
  refine Manifold3.isKnotDiagram_one_of_isPushedArc isHeegaardDiagram (fun p hp => ?_)
    ⟨hmem _, ?_⟩ ⟨hmem _, ?_⟩ (embedding_injective.ne wPoint_ne_zPoint) (s := -(2 * π / 5))
    (t := 2 * π / 5) (by linarith) (by linarith) hz hw ?_ ?_
  · obtain ⟨q, hq, rfl⟩ := circleSet_eq.1.subset hp.1
    have hq' := embedding_mem_circleSet_upper.1 hp.2
    obtain ⟨ha, hb, hab⟩ := isCurveFamily_and_crosses
    have := FloerAnalysis.GenusOneDiagrams.riemannSurface_angleTorus
    obtain ⟨c, hc⟩ := FloerAnalysis.MOV.exists_isCrossingChart_of_crosses ha hb hab
      (p := q) ⟨mem_iUnion.2 ⟨0, hq⟩, mem_iUnion.2 ⟨0, hq'⟩⟩
    have e : ∀ f : Fin 1 → Circle → AngleTorus,
        embedding '' Manifold3.circleSet f = Manifold3.circleSet fun i u => embedding (f i u) := by
      intro f
      ext p
      simp [Manifold3.mem_circleSet]
    show ∃ c, Manifold3.IsCrossingChart (solidTorusLe ∩ solidTorusGe)
      (Manifold3.circleSet fun i u => embedding (lowerCurve i u))
      (Manifold3.circleSet fun i u => embedding (upperCurve i u)) (embedding q) c
    rw [← e, ← e, ← isSurfaceComplexStructure.range_eq, ← image_univ]
    exact exists_isCrossingChart_image isSurfaceComplexStructure.isEmbedding hc
  · rw [mem_union, embedding_mem_circleSet_lower, embedding_mem_circleSet_upper, not_or]
    exact wPoint_notMem 0
  · rw [mem_union, embedding_mem_circleSet_lower, embedding_mem_circleSet_upper, not_or]
    exact zPoint_notMem 0
  · rw [← hz, ← hw]
    refine Manifold3.TrefoilDiagram.isPushedArc_lower_of_forall_notMem fun t ht h => ?_
    rw [cliffordAngles_eq_embedding, embedding_mem_circleSet_lower] at h
    refine pt_notMem_range_lowerCurve (-1) ?_ h
    have h' := abs_lt.1 (lower_avoid ht)
    rw [Real.sin_sub_pi]
    push_cast
    constructor <;> linarith
  · rw [← hz, ← hw]
    refine Manifold3.TrefoilDiagram.isPushedArc_upper_of_forall_notMem fun t ht ht' h => ?_
    rw [cliffordAngles_eq_embedding, embedding_mem_circleSet_upper] at h
    refine pt_notMem_range_upperCurve 0 ?_ h
    have h' := upper_avoid ⟨ht, ht'⟩
    rw [Real.sin_sub_pi]
    push_cast
    constructor <;> linarith [h'.1, h'.2]

/-- **The torus with the angle `θ₁ + i θ₂` is a complex structure of the diagram**, for the
standard orientation of the sphere and the surface oriented as the boundary of the lower solid
torus. -/
theorem isComplexHeegaardDiagram :
    IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) 1 1 solidTorusLe solidTorusGe
      lowerCircle upperCircle ![embedding wPoint] embedding :=
  ⟨isKnotDiagram.isPointed.1, isSurfaceComplexStructure, isSmoothEmbedding_lowerCircle,
    isSmoothEmbedding_upperCircle, exists_isHeegaardCrossing⟩

/-- **The waves and the two points are a doubly pointed diagram of the knot.** -/
theorem isDiagramOf :
    IsKnotFilteredComplex.IsDiagramOf (range ∘ lowerCurve) (range ∘ upperCurve) wPoint zPoint
      Manifold3.TrefoilDiagram.knot := by
  refine ⟨solidTorusLe, solidTorusGe, lowerCircle, upperCircle, embedding, isKnotDiagram,
    isComplexHeegaardDiagram, fun k => ?_, fun k => ?_⟩
  · exact ((preimage_image_eq _ embedding_injective).symm.trans
      (congrArg (embedding ⁻¹' ·) (range_comp embedding (lowerCurve k)).symm))
  · exact ((preimage_image_eq _ embedding_injective).symm.trans
      (congrArg (embedding ⁻¹' ·) (range_comp embedding (upperCurve k)).symm))

end FurtherTheory.TrefoilDiagram
