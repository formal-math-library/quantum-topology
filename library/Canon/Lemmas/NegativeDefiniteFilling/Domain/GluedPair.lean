/-
Pairs on the two pieces of a gluing with one class on the seam, glued to a pair of the gluing.
-/
import Canon.Lemmas.NegativeDefiniteFilling.Domain.CollarFrame
import Canon.Lemmas.NegativeDefiniteFilling.Domain.Pushforward
import Canon.Lemmas.NegativeDefiniteFilling.Domain.SeamIsotopy
import Canon.Lemmas.NegativeDefiniteFilling.Domain.StructurePaths
import Mathlib.Geometry.Manifold.Metrizable

/-!
# Gluing pairs along a seam

Let two pairs of the pieces of a gluing along a three-manifold restrict to one class of it.  Off one
point of each component their readings in the frame of the bicollar are joined by a path of positive
structures, and each pair is deformed near its end to arrive at the middle of the path.  Together
they are a pair of the gluing, with more punctures on the seam, which agrees with each pair off its
collar and is isotopic to it off the seam and the punctures.

## Main definitions

* `FloerAnalysis.IsDeformedTo j S S' U`: the pair `S'` read through `j` is isotopic to `S` on `U`.

## Main results

* `FloerAnalysis.exists_gluedPair`: the pair of the gluing.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold
open FloerAnalysis.LoopSurgery

noncomputable section

namespace FloerAnalysis

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- A family of structures serves on smaller sets. -/
theorem IsAlmostComplexFamilyOn.mono_set {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
    {oX : Manifold.Orientation (𝓡∂ 4) X} {U V : Set X}
    {H : ℝ → ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}
    (h : IsAlmostComplexFamilyOn oX U H) (hVU : V ⊆ U) : IsAlmostComplexFamilyOn oX V H :=
  ⟨h.1.mono (prod_mono subset_rfl fun _ hx => hVU hx), fun t ht x hx => h.2 t ht x (hVU hx)⟩

/-- The pair `S'` of the target, read on `U` through `j`, is isotopic there to the pair `S`, and
neither has a puncture on `U`. -/
def IsDeformedTo {Z X : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanHalfSpace 4) Z]
    [IsManifold (𝓡∂ 4) ∞ Z] [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold (𝓡∂ 4) ∞ X] {oZ : Manifold.Orientation (𝓡∂ 4) Z}
    {oX : Manifold.Orientation (𝓡∂ 4) X} (j : Z → X) (S : AlmostComplexPair oZ)
    (S' : AlmostComplexPair oX) (U : Set Z) : Prop :=
  ∃ H : ℝ → ∀ z : Z, TangentSpace (𝓡∂ 4) z →L[ℝ] TangentSpace (𝓡∂ 4) z,
    IsAlmostComplexFamilyOn oZ U H ∧ (∀ z ∈ U, H 0 z = S.J z) ∧
      (∀ z ∈ U, j z ∉ S'.punctures) ∧
      ∀ z ∈ U, ∀ v, mfderiv (𝓡∂ 4) (𝓡∂ 4) j z (H 1 z v) =
        S'.J (j z) (mfderiv (𝓡∂ 4) (𝓡∂ 4) j z v)

/-- Finitely many interior points stay off a thin collar. -/
theorem exists_pos_forall_notMem {X Y : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] (P : Finset X)
    (hP : ∀ p ∈ P, (𝓡∂ 4).IsInteriorPoint p) {c : EuclideanHalfSpace 1 × Y → X}
    (hc : Injective c) (hbd : ∀ p, halfLineCoord p.1 = 0 → c p ∈ (𝓡∂ 4).boundary X) :
    ∃ r : ℝ, 0 < r ∧ ∀ p, halfLineCoord p.1 < r → c p ∉ P := by
  classical
  let s : Finset ℝ := insert 1 ((P.preimage c hc.injOn).image fun p => halfLineCoord p.1)
  have hne : s.Nonempty := Finset.insert_nonempty _ _
  refine ⟨s.min' hne, (Finset.lt_min'_iff _ _).2 fun t ht => ?_, fun p hp hpP => ?_⟩
  · rcases Finset.mem_insert.1 ht with rfl | ht
    · exact one_pos
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ht
      refine lt_of_le_of_ne (halfLineCoord_nonneg _) fun h0 => ?_
      exact ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).1
        (hP _ (Finset.mem_preimage.1 hp)) (hbd p h0.symm)
  · exact absurd (s.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
      (Finset.mem_preimage.2 hpP)))) (not_le.2 hp)

variable {A B C : BordismB.ClosedOrientedManifold 3} {W₁ : BordismB A B} {W₂ : BordismB B C}
  {W : BordismB A C} {j₁ : W₁.carrier → W.carrier} {j₂ : W₂.carrier → W.carrier}
  {e : ∀ y : B.carrier, E3 →L[ℝ] TangentSpace (𝓡 3) y}

/-- Homologous fields are homotopic off a finite set, which has a point of each component. -/
theorem _root_.SmoothEulerStructure.Homologous.exists_finset
    {u v : ∀ y : B.carrier, TangentSpace (𝓡 3) y} (h : SmoothEulerStructure.Homologous (𝓡 3) u v) :
    ∃ (Z : Finset B.carrier) (F : ℝ → ∀ y : B.carrier, TangentSpace (𝓡 3) y),
      ContinuousOn (fun p : ℝ × B.carrier => (⟨p.2, F p.1 p.2⟩ : TangentBundle (𝓡 3) B.carrier))
        (Icc 0 1 ×ˢ (Z : Set B.carrier)ᶜ) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∉ Z, F t y ≠ 0) ∧ ∀ y ∉ Z, F 0 y = u y ∧ F 1 y = v y := by
  have : LocallyConnectedSpace B.carrier := ChartedSpace.locallyConnectedSpace E3 _
  have : Finite (ConnectedComponents B.carrier) := finite_of_compact_of_discrete
  choose F hF hF0 hF1 using h
  let p : ConnectedComponents B.carrier → B.carrier := Quotient.out
  have hy : ∀ y ∉ (finite_range p).toFinset, y ∈ connectedComponent (p y) \ {p y} := fun y hy =>
    ⟨ConnectedComponents.coe_eq_coe.1 (Quotient.out_eq (y : ConnectedComponents B.carrier)) ▸
      mem_connectedComponent, fun h => hy ((finite_range p).mem_toFinset.2 ⟨y, h.symm⟩)⟩
  refine ⟨_, fun t y => F (p y) t y, fun q hq => ?_, fun t ht y h => (hF0 _ t ht y (hy y h)).1,
    fun y h => hF1 _ y (hy y h)⟩
  have hO : ∀ᶠ y : ℝ × B.carrier in 𝓝 q, (y.2 : ConnectedComponents B.carrier) = q.2 :=
    (ConnectedComponents.continuous_coe.comp continuous_snd).continuousAt
      ((isOpen_discrete {(q.2 : ConnectedComponents B.carrier)}).mem_nhds rfl)
  refine ((hF (p q.2) q ⟨hq.1, hy _ hq.2⟩).mono_of_mem_nhdsWithin ?_).congr_of_eventuallyEq ?_ rfl
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hO] with y h h'
    exact ⟨h.1, h' ▸ hy _ h.2⟩
  · filter_upwards [mem_nhdsWithin_of_mem_nhds hO] with y h'
    exact congrArg (fun c => (⟨y.2, F (p c) y.1 y.2⟩ : TangentBundle (𝓡 3) B.carrier)) h'

/-- The readings on the seam of two pairs with one class there are joined off finitely many
points. -/
theorem exists_seamPath (he : IsPositiveFrame B.orientation e)
    (S₁ : AlmostComplexPair W₁.orientation) (S₂ : AlmostComplexPair W₂.orientation)
    (hmid : SmoothEulerStructure.Homologous (𝓡 3)
      (endField (fun y => W₁.outCollar (halfLineMk 0, y)) e
        (fun y => collarFrame 1 W₁.outCollar e (halfLineMk 0, y)) S₁.J)
      (endField (fun y => W₂.inCollar (halfLineMk 0, y)) e
        (fun y => collarFrame (-1) W₂.inCollar e (halfLineMk 0, y)) S₂.J)) :
    ∃ (P : Finset B.carrier) (G : ℝ → B.carrier → TubeVector →L[ℝ] TubeVector),
      ContinuousOn (uncurry G) (univ ×ˢ (P : Set B.carrier)ᶜ) ∧
      (∀ u, ∀ y ∉ P, (∀ v, G u y (G u y v) = -v) ∧ IsPositiveTubeMap (G u y)) ∧
      (∀ y ∉ P, G 0 y = tubeRead (collarFrame 1 W₁.outCollar e (halfLineMk 0, y))
        (S₁.J (W₁.outCollar (halfLineMk 0, y)))) ∧
      ∀ y ∉ P, G 1 y = tubeRead (collarFrame (-1) W₂.inCollar e (halfLineMk 0, y))
        (S₂.J (W₂.inCollar (halfLineMk 0, y))) := by
  classical
  obtain ⟨P, F, hF, hF0, hF01⟩ := hmid.exists_finset
  let i₁ : B.carrier → W₁.carrier := fun y => W₁.outCollar (halfLineMk 0, y)
  let i₂ : B.carrier → W₂.carrier := fun y => W₂.inCollar (halfLineMk 0, y)
  have h0c : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  have hb₁ : IsBoundaryPiece i₁ := isBoundaryPiece_outEnd W₁ h0c
  have hb₂ : IsBoundaryPiece i₂ := isBoundaryPiece_inEnd W₂ h0c
  have hf₁ := isEndFrame_outEnd W₁ (halfLineMk 0) he
  have hf₂ := isEndFrame_inEnd W₂ (halfLineMk 0) he
  let Z : Set B.carrier := (P : Set B.carrier)ᶜ
  let M₁ : Z → TubeVector →L[ℝ] TubeVector := fun y =>
    tubeRead (collarFrame 1 W₁.outCollar e (halfLineMk 0, y.1)) (S₁.J (i₁ y))
  let M₂ : Z → TubeVector →L[ℝ] TubeVector := fun y =>
    tubeRead (collarFrame (-1) W₂.inCollar e (halfLineMk 0, y.1)) (S₂.J (i₂ y))
  have hM : Continuous M₁ ∧ Continuous M₂ := by
    constructor
    · refine continuousOn_univ.1 ((hf₁.reading.comp continuous_subtype_val).continuousOn_tubeRead
        fun v => ?_)
      exact S₁.isAlmostComplex.1.comp (f := fun y : Z => ((0 : ℝ),
          (⟨i₁ y, collarFrame 1 W₁.outCollar e (halfLineMk 0, y.1) v⟩ :
            TangentBundle (𝓡∂ 4) W₁.carrier)))
        (continuous_const.prodMk (hf₁.reading.continuous.comp
          (continuous_subtype_val.prodMk continuous_const))).continuousOn
        fun y _ => ⟨left_mem_Icc.2 zero_le_one, IsEndFrame.notMem_punctures hb₁ S₁ y.1⟩
    · refine continuousOn_univ.1 ((hf₂.reading.comp continuous_subtype_val).continuousOn_tubeRead
        fun v => ?_)
      exact S₂.isAlmostComplex.1.comp (f := fun y : Z => ((0 : ℝ),
          (⟨i₂ y, collarFrame (-1) W₂.inCollar e (halfLineMk 0, y.1) v⟩ :
            TangentBundle (𝓡∂ 4) W₂.carrier)))
        (continuous_const.prodMk (hf₂.reading.continuous.comp
          (continuous_subtype_val.prodMk continuous_const))).continuousOn
        fun y _ => ⟨left_mem_Icc.2 zero_le_one, IsEndFrame.notMem_punctures hb₂ S₂ y.1⟩
  -- the homotopy in the coordinates of the frame
  let u : unitInterval × Z → TubeVector := fun p =>
    (collarFrame 1 W₁.outCollar e (halfLineMk 0, p.2.1)).inverse
      (mfderiv (𝓡 3) (𝓡∂ 4) i₁ p.2.1 (F p.1 p.2))
  have hu : Continuous u := by
    refine continuousOn_univ.1 fun p _ => (hf₁.reading.comp
      (continuous_subtype_val.comp continuous_snd :
        Continuous fun p : unitInterval × Z => p.2.1)).continuousWithinAt_inverse ?_
    refine Continuous.continuousWithinAt ?_
    exact (hb₁.1.continuous_tangentMap (by simp)).comp (hF.comp_continuous
      (f := fun p : unitInterval × Z => ((p.1 : ℝ), (p.2 : B.carrier))) (by fun_prop)
      fun p => ⟨p.1.2, p.2.2⟩)
  have hcoord : ∀ (p : unitInterval × Z) x, e p.2.1 x = F p.1 p.2 → (u p).1 = x :=
    fun p x hx => by
      show ((collarFrame 1 W₁.outCollar e (halfLineMk 0, p.2.1)).inverse _).1 = x
      rw [← hx, ← hf₁.tangent, hf₁.reading.inverse_apply]
  obtain ⟨G, hG, hGsq, hGpos, hG0, hG1⟩ := exists_path_of_upright hM.1
    hM.2
    (fun y => hf₁.reading.tubeRead_sq y.1 (IsEndFrame.J_sq hb₁ S₁ y.1))
    (fun y => hf₂.reading.tubeRead_sq y.1 (IsEndFrame.J_sq hb₂ S₂ y.1))
    (fun y => (hf₁.reading.isPositiveTubeMap_iff y.1 (IsEndFrame.J_sq hb₁ S₁ y.1)).2
      (S₁.isAlmostComplex.2 0 (left_mem_Icc.2 zero_le_one) _
        (IsEndFrame.notMem_punctures hb₁ S₁ y.1)).2)
    (fun y => (hf₂.reading.isPositiveTubeMap_iff y.1 (IsEndFrame.J_sq hb₂ S₂ y.1)).2
      (S₂.isAlmostComplex.2 0 (left_mem_Icc.2 zero_le_one) _
        (IsEndFrame.notMem_punctures hb₂ S₂ y.1)).2)
    (F := fun p => (u p).1) hu.fst
    (fun p h0 => by
      obtain ⟨x, hx⟩ := (he.bijective p.2.1).2 (F p.1 p.2)
      rw [hcoord p x hx] at h0
      exact hF0 p.1 p.1.2 p.2.1 p.2.2 (by rw [← hx, h0, map_zero]))
    (fun z => hcoord (0, z) _ (hF01 z.1 z.2).1.symm)
    (fun z => hcoord (1, z) _ (hF01 z.1 z.2).2.symm)
  refine ⟨P, fun s y => if hy : y ∉ P then G s ⟨y, hy⟩ else 0, ?_, fun s y hy => ?_,
    fun y hy => ?_, fun y hy => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (hG.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk fun q => q.2.2))).congr fun q => ?_
    exact (dif_pos (show q.1.2 ∉ P from q.2.2) :
      (if hy : q.1.2 ∉ P then G q.1.1 ⟨q.1.2, hy⟩ else 0) = G q.1.1 ⟨q.1.2, q.2.2⟩).symm
  · simp only [dif_pos hy]
    exact ⟨hGsq s _, hGpos s _⟩
  · exact (dif_pos hy).trans (hG0 ⟨y, hy⟩)
  · exact (dif_pos hy).trans (hG1 ⟨y, hy⟩)

variable (h : BordismB.IsGluing W₁ W₂ W j₁ j₂)
include h

/-- **Pairs with one class on the seam glue.** -/
theorem exists_gluedPair [Nonempty B.carrier] (he : IsPositiveFrame B.orientation e)
    (S₁ : AlmostComplexPair W₁.orientation) (S₂ : AlmostComplexPair W₂.orientation)
    (hmid : SmoothEulerStructure.Homologous (𝓡 3)
      (endField (fun y => W₁.outCollar (halfLineMk 0, y)) e
        (fun y => collarFrame 1 W₁.outCollar e (halfLineMk 0, y)) S₁.J)
      (endField (fun y => W₂.inCollar (halfLineMk 0, y)) e
        (fun y => collarFrame (-1) W₂.inCollar e (halfLineMk 0, y)) S₂.J)) :
    ∃ S : AlmostComplexPair W.orientation,
      IsDeformedTo j₁ S₁ S
        ((S₁.punctures : Set W₁.carrier) ∪ W₁.outCollar '' {p | p.1.1 0 = 0})ᶜ ∧
      IsDeformedTo j₂ S₂ S
        ((S₂.punctures : Set W₂.carrier) ∪ W₂.inCollar '' {p | p.1.1 0 = 0})ᶜ ∧
      (∀ w ∉ range W₁.outCollar, ∀ v, S.J (j₁ w) (mfderiv (𝓡∂ 4) (𝓡∂ 4) j₁ w v) =
        mfderiv (𝓡∂ 4) (𝓡∂ 4) j₁ w (S₁.J w v)) ∧
      ∀ w ∉ range W₂.inCollar, ∀ v, S.J (j₂ w) (mfderiv (𝓡∂ 4) (𝓡∂ 4) j₂ w v) =
        mfderiv (𝓡∂ 4) (𝓡∂ 4) j₂ w (S₂.J w v) := by
  classical
  have : Nonempty W₁.carrier := .map (fun y => W₁.outCollar (halfLineMk 0, y)) ‹Nonempty B.carrier›
  have : Nonempty W₂.carrier := .map (fun y => W₂.inCollar (halfLineMk 0, y)) ‹Nonempty B.carrier›
  obtain ⟨Z, G, hG, hGs, hG0, hG1⟩ := exists_seamPath he S₁ S₂ hmid
  -- a thin collar, and the width over each point
  obtain ⟨r₁, hr₁, hP₁⟩ := exists_pos_forall_notMem S₁.punctures S₁.isInterior
    W₁.injective_outCollar fun p hp => by
      rw [W₁.boundary_eq]; exact Or.inr ⟨p, hp, rfl⟩
  obtain ⟨r₂, hr₂, hP₂⟩ := exists_pos_forall_notMem S₂.punctures S₂.isInterior
    W₂.injective_inCollar fun p hp => by
      rw [W₂.boundary_eq]; exact Or.inl ⟨p, hp, rfl⟩
  have : TopologicalSpace.MetrizableSpace B.carrier := Manifold.metrizableSpace (𝓡 3) B.carrier
  let _ : MetricSpace B.carrier := TopologicalSpace.metrizableSpaceMetric B.carrier
  set r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  let δ : B.carrier → ℝ := fun y => r / 4 * ∏ x ∈ Z, min 1 (dist y x)
  have hδc : Continuous δ := by fun_prop
  have hδ0 : ∀ y, 0 ≤ δ y := fun y =>
    mul_nonneg (by linarith) (Finset.prod_nonneg fun x _ => le_min zero_le_one dist_nonneg)
  have hδr : ∀ y, δ y ≤ r / 4 := fun y => mul_le_of_le_one_right (by linarith)
    (Finset.prod_le_one (fun x _ => le_min zero_le_one dist_nonneg) fun x _ => min_le_left _ _)
  have hδx : ∀ y ∈ Z, δ y = 0 := fun y hy =>
    mul_eq_zero_of_right _ (Finset.prod_eq_zero hy (by simp))
  have hδne : ∀ y ∉ Z, δ y ≠ 0 := fun y hy => mul_ne_zero (by linarith)
    (Finset.prod_ne_zero_iff.2 fun x hx =>
      (lt_min one_pos (dist_pos.2 (ne_of_mem_of_not_mem hx hy).symm)).ne')
  obtain ⟨H₁, hH₁, hH₁0, hH₁1, hH₁out, hH₁K⟩ := exists_seamIsotopy W₁.isOpenEmbedding_outCollar
    (isTubeReading_outCollar W₁ he) S₁ hr
    (fun p hp => hP₁ p (hp.trans_le (min_le_left _ _))) hδc hδ0 hδr hδx hδne
    (K := fun u y => G ((1 - u) / 2) y)
    (hG.comp (f := fun q : ℝ × B.carrier => ((1 - q.1) / 2, q.2)) (by fun_prop)
      fun q hq => ⟨trivial, hq.2⟩)
    (fun u y hy => (hGs _ y hy).1) (fun u y hy => (hGs _ y hy).2)
    fun y hy => by rw [sub_self, zero_div]; exact hG0 y hy
  obtain ⟨H₂, hH₂, hH₂0, hH₂1, hH₂out, hH₂K⟩ := exists_seamIsotopy W₂.isOpenEmbedding_inCollar
    (isTubeReading_inCollar W₂ he) S₂ hr
    (fun p hp => hP₂ p (hp.trans_le (min_le_right _ _))) hδc hδ0 hδr hδx hδne
    (K := fun u y => G ((u + 1) / 2) y)
    (hG.comp (f := fun q : ℝ × B.carrier => ((q.1 + 1) / 2, q.2)) (by fun_prop)
      fun q hq => ⟨trivial, hq.2⟩)
    (fun u y hy => (hGs _ y hy).1) (fun u y hy => (hGs _ y hy).2)
    fun y hy => by rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num]; exact hG1 y hy
  -- the field of the gluing
  let Q : Finset W.carrier := Z.image fun y => j₁ (W₁.outCollar (halfLineMk 0, y))
  let J : ∀ x : W.carrier, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x := fun x =>
    if x ∈ Q then 0 else if x ∈ range j₁ then
      (pushforwardJ j₁ (H₁ 1) (invFun j₁ x) : E4 →L[ℝ] E4)
    else (pushforwardJ j₂ (H₂ 1) (invFun j₂ x) : E4 →L[ℝ] E4)
  have hJ₁ : ∀ w, j₁ w ∉ Q → J (j₁ w) = pushforwardJ j₁ (H₁ 1) w := fun w hw => by
    have key : ∀ z, z = w → (pushforwardJ j₁ (H₁ 1) z : E4 →L[ℝ] E4) =
        pushforwardJ j₁ (H₁ 1) w := fun z hz => by rw [hz]
    exact ((if_neg hw).trans (if_pos (mem_range_self w))).trans
      (key _ (leftInverse_invFun h.injective_left w))
  have hJ₂ : ∀ w, j₂ w ∉ Q → ∀ v, J (j₂ w) (mfderiv (𝓡∂ 4) (𝓡∂ 4) j₂ w v) =
      mfderiv (𝓡∂ 4) (𝓡∂ 4) j₂ w (H₂ 1 w v) := fun w hw v => by
    by_cases hr : j₂ w ∈ range j₁
    · obtain ⟨w', hw'⟩ := hr
      obtain ⟨y, rfl, rfl⟩ := (h.eq_iff w' w).1 hw'
      have hy : y ∉ Z := fun hy => hw (hw' ▸ Finset.mem_image_of_mem _ hy)
      have hA₂ := isTubeReading_inCollar W₂ he
      have hA₁ := isTubeReading_outCollar W₁ he
      have h0c : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
      have hfr : ∀ x, (mfderiv (𝓡∂ 4) (𝓡∂ 4) j₂ (W₂.inCollar (halfLineMk 0, y))
            (collarFrame (-1) W₂.inCollar e (halfLineMk 0, y) x) : E4) =
          mfderiv (𝓡∂ 4) (𝓡∂ 4) j₁ (W₁.outCollar (halfLineMk 0, y))
            (collarFrame 1 W₁.outCollar e (halfLineMk 0, y) x) := fun x => by
        rw [mfderiv_right_collarFrame h, mfderiv_left_collarFrame h]
        have key : ∀ s, s = 0 → (bicollarFrame W₁ W₂ j₁ j₂ e (s, y) x : E4) =
            bicollarFrame W₁ W₂ j₁ j₂ e ((0 : ℝ), y) x := fun s hs => by rw [hs]
        exact (key (halfLineCoord (halfLineMk 0)) h0c).trans
          (key (-halfLineCoord (halfLineMk 0)) (by rw [h0c, neg_zero])).symm
      obtain ⟨x, rfl⟩ := (hA₂.bijective (halfLineMk 0, y)).2 v
      have hw₁ : j₁ (W₁.outCollar (halfLineMk 0, y)) ∉ Q := fun h' => hw (hw' ▸ h')
      have key : ∀ z, z = j₁ (W₁.outCollar (halfLineMk 0, y)) → ∀ u : E4,
          ((J z : E4 →L[ℝ] E4) u : E4) = (J (j₁ (W₁.outCollar (halfLineMk 0, y))) :
            E4 →L[ℝ] E4) u := fun z hz u => by rw [hz]
      refine (key _ hw'.symm _).trans ?_
      rw [hfr x, hJ₁ _ hw₁]
      refine (pushforwardJ_mfderiv h.preserves_left (H₁ 1) _ _).trans ?_
      rw [← hA₁.apply_tubeRead, ← hA₂.apply_tubeRead, hH₁K y hy, hH₂K y hy]
      show _ = (mfderiv (𝓡∂ 4) (𝓡∂ 4) j₂ _ _ : E4)
      rw [hfr]
      norm_num
      rfl
    · have key : ∀ z, z = w → (pushforwardJ j₂ (H₂ 1) z : E4 →L[ℝ] E4) =
          pushforwardJ j₂ (H₂ 1) w := fun z hz => by rw [hz]
      have e1 : J (j₂ w) = pushforwardJ j₂ (H₂ 1) w := ((if_neg hw).trans (if_neg hr)).trans
        (key _ (leftInverse_invFun h.injective_right w))
      rw [e1, pushforwardJ_mfderiv h.preserves_right]
  -- the punctures
  let P : Finset W.carrier := Q ∪ (S₁.punctures.image j₁ ∪ S₂.punctures.image j₂)
  have hQ₁ : ∀ {w}, j₁ w ∈ Q ↔ w ∈ (fun y => W₁.outCollar (halfLineMk 0, y)) '' Z := by
    simp [Q, h.injective_left.eq_iff]
  have hQ₂ : ∀ {w}, j₂ w ∈ Q ↔ w ∈ (fun y => W₂.inCollar (halfLineMk 0, y)) '' Z := fun {w} => by
    have hs := fun y => (h.eq_iff _ (W₂.inCollar (halfLineMk 0, y))).2 ⟨y, rfl, rfl⟩
    simp [Q, hs, h.injective_right.eq_iff]
  have hint : ∀ x ∈ P, (𝓡∂ 4).IsInteriorPoint x := fun x hx => by
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
      exact h.isInteriorPoint_seam y
    refine ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => ?_
    rcases Finset.mem_union.1 hx with hx | hx <;> obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    · exact ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).1 (S₁.isInterior p hp)
        ((h.left_mem_boundary_iff p).1 hb).1
    · exact ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).1 (S₂.isInterior p hp)
        ((h.right_mem_boundary_iff p).1 hb).1
  have hne : ∀ {x}, x ∉ P → x ∉ Q := fun hx h' => hx (Finset.mem_union_left _ h')
  have hsub₁ : ∀ w, j₁ w ∉ P →
      w ∉ (S₁.punctures : Set W₁.carrier) ∪ (fun y => W₁.outCollar (halfLineMk 0, y)) '' Z :=
    fun w hw hp => hp.elim (fun hp => hw (Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem j₁ hp)))) fun hp => hne hw (hQ₁.2 hp)
  have hsub₂ : ∀ w, j₂ w ∉ P →
      w ∉ (S₂.punctures : Set W₂.carrier) ∪ (fun y => W₂.inCollar (halfLineMk 0, y)) '' Z :=
    fun w hw hp => hp.elim (fun hp => hw (Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem j₂ hp)))) fun hp => hne hw (hQ₂.2 hp)
  have e₁ : ∀ w, j₁ w ∉ Q → ∀ v, J (j₁ w) (mfderiv (𝓡∂ 4) (𝓡∂ 4) j₁ w v) =
      mfderiv (𝓡∂ 4) (𝓡∂ 4) j₁ w (H₁ 1 w v) := fun w hw v => by
    rw [hJ₁ w hw, pushforwardJ_mfderiv h.preserves_left]
  have hzero : ∀ p ∈ P, J p = 0 := fun p hp => by
    by_cases hpx : p ∈ Q
    · exact if_pos hpx
    rcases Finset.mem_union.1 ((Finset.mem_union.1 hp).resolve_left hpx) with hp | hp <;>
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    · have hz : H₁ 1 q = 0 := (hH₁out 1 q fun ⟨z, hz, hzq⟩ =>
        hP₁ z (lt_of_lt_of_le hz (min_le_left _ _)) (hzq ▸ hq)).trans (S₁.eq_zero q hq)
      rw [hJ₁ q hpx, pushforwardJ, hz]
      ext v
      simp
    · refine ContinuousLinearMap.ext fun v => ?_
      obtain ⟨u, rfl⟩ := (isInvertible_mfderiv_of_preserves h.preserves_right q).surjective v
      have hz : H₂ 1 q = 0 := (hH₂out 1 q fun ⟨z, hz, hzq⟩ =>
        hP₂ z (lt_of_lt_of_le hz (min_le_right _ _)) (hzq ▸ hq)).trans (S₂.eq_zero q hq)
      rw [hJ₂ q hpx, hz]
      simp
  let S : AlmostComplexPair W.orientation :=
    { punctures := P
      isInterior := hint
      J := J
      eq_zero := hzero
      isAlmostComplex := isAlmostComplexFamilyOn_of_pieces h.preserves_left h.contMDiff_left
        h.injective_left h.preserves_right h.contMDiff_right h.injective_right h.range_union
        (hH₁1.mono_set fun w hw => hsub₁ w hw) (hH₂1.mono_set fun w hw => hsub₂ w hw)
        (fun w hw v => e₁ w (hne hw) v) fun w hw v => hJ₂ w (hne hw) v }
  have h0 := halfLineCoord_mk_of_nonneg (le_refl 0)
  have hU₁ : ∀ w ∈ ((S₁.punctures : Set W₁.carrier) ∪ W₁.outCollar '' {p | p.1.1 0 = 0})ᶜ,
      j₁ w ∉ P := fun w hw hp => by
    rcases Finset.mem_union.1 hp with hp | hp
    · exact (hQ₁.1 hp).elim fun y hy => hw (Or.inr ⟨_, h0, hy.2⟩)
    rcases Finset.mem_union.1 hp with hp | hp <;> obtain ⟨q, hq, hqw⟩ := Finset.mem_image.1 hp
    · exact hw (Or.inl (h.injective_left hqw ▸ hq))
    · obtain ⟨y, hy, -⟩ := (h.eq_iff _ _).1 hqw.symm
      exact hw (Or.inr ⟨_, h0, hy.symm⟩)
  have hU₂ : ∀ w ∈ ((S₂.punctures : Set W₂.carrier) ∪ W₂.inCollar '' {p | p.1.1 0 = 0})ᶜ,
      j₂ w ∉ P := fun w hw hp => by
    rcases Finset.mem_union.1 hp with hp | hp
    · exact (hQ₂.1 hp).elim fun y hy => hw (Or.inr ⟨_, h0, hy.2⟩)
    rcases Finset.mem_union.1 hp with hp | hp <;> obtain ⟨q, hq, hqw⟩ := Finset.mem_image.1 hp
    · obtain ⟨y, -, hy⟩ := (h.eq_iff _ _).1 hqw
      exact hw (Or.inr ⟨_, h0, hy.symm⟩)
    · exact hw (Or.inl (h.injective_right hqw ▸ hq))
  refine ⟨S, ⟨H₁, hH₁, fun w hw => hH₁0 w fun hm => hw (Or.inr hm), hU₁,
      fun w hw v => (e₁ w (hne (hU₁ w hw)) v).symm⟩,
    ⟨H₂, hH₂, fun w hw => hH₂0 w fun hm => hw (Or.inr hm), hU₂,
      fun w hw v => (hJ₂ w (hne (hU₂ w hw)) v).symm⟩, fun w hw v => ?_, fun w hw v => ?_⟩
  · show J (j₁ w) _ = _
    rw [e₁ w fun hh => (hQ₁.1 hh).elim fun y hy => hw ⟨_, hy.2⟩,
      hH₁out 1 w fun hm => hw (image_subset_range _ _ hm)]
  · show J (j₂ w) _ = _
    rw [hJ₂ w fun hh => (hQ₂.1 hh).elim fun y hy => hw ⟨_, hy.2⟩,
      hH₂out 1 w fun hm => hw (image_subset_range _ _ hm)]

end FloerAnalysis

end
