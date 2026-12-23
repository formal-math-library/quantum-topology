/-
The frame of a rectangle, read at the turned points.
-/
import Canon.Lemmas.Links5.Proofs.PuncturedStrip.Decay
import Canon.Lemmas.Links5.Proofs.TurnedRectangle.Inverse
import Canon.Lemmas.Links5.Proofs.TurnedRectangle.Operator
import Canon.Lemmas.Links5.Proofs.TurnedRectangle.Structure

/-!
# The frame of a turned rectangle

A frame along a rectangle of the dual height, read at the turned points, is a frame along the
turned rectangle: its four edges and its four ends are those of the rectangle, one further.

## Main definition

* `Links5.endRep`: a representative in the coordinate of an end.

## Main results

* `Links5.forall_hasEnd_endRep`: the four ends of a frame.
* `Links5.hasEnd_endRep_turnedRep`: the ends of the turned frame.
* `Links5.isRectangleFrame_turnedRep`: **the turned frame**.
-/

open Set Complex FloerTheory.RectangleSigns
open HeegaardFloer hiding halfPlanePoint
open FloerAnalysis hiding rectangleStrip vertexPoint
open FloerAnalysis.Orientation (EndLimit endRegion)
open FloerAnalysis.Punctured (moveTime)
open FloerAnalysis.StripTurn (turn contDiff_turn)
open FarFloer.Signs (IsFramedOn turnRep turnRep_turnRep hasEnd_turnRep scaleBy_mul_scaleBy
  contDiffOn_cornerPoint)
open FarFloer.ContactIndependence (frameStructure scaleBy halfPlanePoint)
open Published5 (rectangleStrip vertexPoint vertexRep IsRectangleFrame isRectangleLinearization_iff)
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace Links5

variable {h k : ℝ}

/-- Far down the points of the ends depend smoothly on their coordinates. -/
theorem contDiffOn_endPoint (h : ℝ) (j : Fin 4) :
    ContDiffOn ℝ ∞ (endPoint h j) {q | q.2 < 0} := by
  have hc : ∀ c, ContDiffOn ℝ ∞ (puncturePoint c) {q | q.2 < 0} := fun c => by
    rw [← vertexPoint_eq_puncturePoint]
    exact contDiffOn_cornerPoint.add contDiffOn_const
  fin_cases j
  exacts [contDiffOn_id, hc 0, hc h, contDiff_turn.contDiffOn]

/-- Far down the derivatives of these points are smooth. -/
theorem contDiffOn_endFactor (j : Fin 4) : ContDiffOn ℝ ∞ (endFactor j) {q | q.2 < 0} := by
  fin_cases j
  exacts [contDiffOn_const, contDiffOn_cornerDerivative, contDiffOn_cornerDerivative,
    contDiffOn_const]

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {r : StripRep d X} {K K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {z : X}

/-- The representative `r` in the coordinate of the end `j` of the rectangle of height `h`. -/
def endRep (r : StripRep d X) (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (h : ℝ) (j : Fin 4) :
    StripRep d X :=
  (r.map ∘ endPoint h j, r.frame ∘ endPoint h j, r.coframe ∘ endPoint h j, fun q =>
    (scaleBy (conj (endFactor j q)) (frameStructure r K (endPoint h j q))).comp
      (r.potential (endPoint h j q)))

/-- The representative in the coordinates of the four ends. -/
theorem endRep_eq (r : StripRep d X) (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (h : ℝ) :
    endRep r K h 0 = r ∧ endRep r K h 1 = vertexRep r K 0 ∧ endRep r K h 2 = vertexRep r K h ∧
      endRep r K h 3 = turnRep r := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun q => ?_)))
    show (scaleBy (conj (1 : ℂ)) _).comp (r.potential q) = r.potential q
    ext w : 1
    simp [scaleBy]
  · rw [vertexRep, vertexPoint_eq_puncturePoint]
    rfl
  · rw [vertexRep, vertexPoint_eq_puncturePoint]
    rfl
  · refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun q => ?_)))
    show (scaleBy (conj (-1 : ℂ)) _).comp (r.potential (turn q)) = -r.potential (turn q)
    ext w : 1
    simp [scaleBy]

/-- **The four ends of a frame** are ends in the coordinates that tend to `t → -∞`. -/
theorem forall_hasEnd_endRep {x y v w : X} :
    (∀ j, (endRep r K h j).HasEnd (![x, y, v, w] j) (-1)) ↔
      r.HasEnd x (-1) ∧ (vertexRep r K 0).HasEnd y (-1) ∧ (vertexRep r K h).HasEnd v (-1) ∧
        r.HasEnd w 1 := by
  obtain ⟨e₀, e₁, e₂, e₃⟩ := endRep_eq r K h
  have h3 : (turnRep r).HasEnd w (-1) ↔ r.HasEnd w 1 :=
    ⟨fun hw => by simpa [turnRep_turnRep] using hasEnd_turnRep hw, fun hw => hasEnd_turnRep hw⟩
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  show (endRep r K h 0).HasEnd x _ ∧ (endRep r K h 1).HasEnd y _ ∧ (endRep r K h 2).HasEnd v _ ∧
    (endRep r K h 3).HasEnd w _ ↔ _
  rw [e₀, e₁, e₂, e₃, h3]

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- A frame read at the points of a smooth map is a frame. -/
theorem isFramedOn_comp {S S' : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ × ℝ} {r' : StripRep d X}
    (hr : IsFramedOn r S) (hf : ContDiffOn ℝ ∞ f S') (hm : MapsTo f S' S)
    (h₁ : r'.map = r.map ∘ f) (h₂ : r'.frame = r.frame ∘ f) (h₃ : r'.coframe = r.coframe ∘ f) :
    IsFramedOn r' S' := by
  refine ⟨fun p hp => ?_, ?_⟩
  · rw [h₂, h₃]
    exact hr.1 _ (hm hp)
  · rw [h₁, h₂]
    exact hr.2.comp (f := fun a : (ℝ × ℝ) × (Fin d → ℂ) => (f a.1, a.2))
      ((hf.comp contDiff_fst.contDiffOn fun a ha => ha.1).prodMk
        contDiff_snd.contDiffOn).contMDiffOn fun a ha => ⟨hm ha.1, mem_univ _⟩

/-- Deep in an end the representative in its coordinate is framed, with a smooth potential. -/
theorem exists_isFramedOn_endRep (hr : IsFramedOn r (rectangleStrip h))
    (hB : ContDiffOn ℝ ∞ r.potential (rectangleStrip h))
    (hA : ContDiffOn ℝ ∞ (frameStructure r K) (rectangleStrip h)) (j : Fin 4) :
    ∃ N : ℝ, IsFramedOn (endRep r K h j) (endRegion (-1) N) ∧
      ContDiffOn ℝ ∞ (endRep r K h j).potential (endRegion (-1) N) := by
  obtain ⟨T, hT0, hT⟩ := exists_endPoint_mem h j
  have hneg : ∀ q ∈ endRegion (-1) T, q.2 < -T := fun q hq => by
    have : T < (((-1 : ℤˣ) : ℤ) : ℝ) * q.2 := hq.2
    simp at this
    linarith
  have hm : MapsTo (endPoint h j) (endRegion (-1) T) (rectangleStrip h) := fun q hq => by
    rw [rectangleStrip_eq]
    exact hT q hq.1 (hneg q hq).le
  have hsub : endRegion (-1) T ⊆ {q | q.2 < 0} := fun q hq => by
    have := hneg q hq
    exact this.trans (by simpa using hT0)
  have hf := (contDiffOn_endPoint h j).mono hsub
  have hc := conjCLE.contDiff.comp_contDiffOn ((contDiffOn_endFactor j).mono hsub)
  exact ⟨T, isFramedOn_comp hr hf hm rfl rfl rfl,
    (((reCLM.contDiff.comp_contDiffOn hc).smul contDiffOn_const).add
      ((imCLM.contDiff.comp_contDiffOn hc).smul (hA.comp hf hm))).clm_comp (hB.comp hf hm)⟩

/-- **The ends of the turned frame** are those of the frame, one further. -/
theorem hasEnd_endRep_turnedRep (hk : 0 < k) (hK : IsTurnedStructure k K K')
    (hr : IsFramedOn r (rectangleStrip (dualHeight k)))
    (hB : ContDiffOn ℝ ∞ r.potential (rectangleStrip (dualHeight k)))
    (hA : ContDiffOn ℝ ∞ (frameStructure r K) (rectangleStrip (dualHeight k)))
    (hsq : IsComplexOn (dualHeight k) K) {j : Fin 4}
    (hAe : ∃ a, EndLimit (frameStructure r K ∘ endPoint (dualHeight k) (j + 1)) a (-1))
    (hz : (endRep r K (dualHeight k) (j + 1)).HasEnd z (-1)) :
    (endRep (turnedRep r K k) K' k j).HasEnd z (-1) := by
  obtain ⟨α, β, T, hα, hT0, h⟩ := exists_turnPoint_endPoint hk j
  obtain ⟨T', -, hT'⟩ := exists_endPoint_mem k j
  obtain ⟨M, hM0, hM⟩ := exists_lt_norm_halfPlanePoint (max (2 * |β / α|) ((|β| + 1) / α))
  obtain ⟨N, hN, hN'⟩ := exists_isFramedOn_endRep hr hB hA (j + 1)
  obtain ⟨a, ha⟩ := hAe
  refine hasEnd_comp_near (η := 1) (σ := -1) (N := N) (by simpa using hN) (by simpa using hN')
    (by simpa using hz) (endLimit_movedCoordinate_sub (β / α))
    (v := (0, -(Real.log α / Real.pi))) (fun s hs => by simpa using hs)
    (T₀ := max (max T T') M) (Φ := affineCoordinate α β) (fun q hq ht => ?_)
    ((endLimit_scaleBy_real (c := 1) ((endLimit_affineFactor (β / α)).2.congr_limit
      fun s _ => by simp) (endLimit_comp_affineCoordinate ha α β)).congr_limit fun s _ => by simp)
    fun q hq ht => ?_
  · simp only [max_le_iff] at ht
    exact ⟨by simp [affineCoordinate]; abel,
      (affineCoordinate_mem hα hq (hM q (by simpa using neg_le_neg ht.2))).1⟩
  · simp only [max_le_iff] at ht
    obtain ⟨h1, h2⟩ := h q hq (by simpa using neg_le_neg ht.1.1)
    have hp : endPoint k j q ∈ rectangleStrip k := by
      rw [rectangleStrip_eq]
      exact hT' q hq (by simpa using neg_le_neg ht.1.2)
    refine ⟨congrArg r.map h1, congrArg r.frame h1, ?_⟩
    have hs : frameStructure r K (turnPoint k (endPoint k j q)) *
        frameStructure r K (turnPoint k (endPoint k j q)) = -1 :=
      ContinuousLinearMap.ext fun w =>
        frameStructure_frameStructure hr hsq (mapsTo_turnPoint hk hp) w
    show (scaleBy (conj (endFactor j q))
        (frameStructure (turnedRep r K k) K' (endPoint k j q))).comp
      ((scaleBy (conj (turnDeriv k (equivRealProdCLM.symm (endPoint k j q))))
        (frameStructure r K (turnPoint k (endPoint k j q)))).comp
          (r.potential (turnPoint k (endPoint k j q)))) =
      scaleBy _ (frameStructure r K (endPoint (dualHeight k) (j + 1) (affineCoordinate α β q))) *
        (scaleBy (conj (endFactor (j + 1) (affineCoordinate α β q)))
          (frameStructure r K (endPoint (dualHeight k) (j + 1) (affineCoordinate α β q))) *
            r.potential (endPoint (dualHeight k) (j + 1) (affineCoordinate α β q)))
    rw [frameStructure_turnedRep hK hp, ← h1, ← ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, ← mul_assoc,
      scaleBy_mul_scaleBy hs, scaleBy_mul_scaleBy hs, ← map_mul, ← map_mul,
      mul_comm (endFactor j q), h2, mul_comm (endFactor (j + 1) _)]

/-- **The turned frame** is a frame along the turned rectangle. -/
theorem isRectangleFrame_turnedRep (hk : 0 < k) (hK : IsTurnedStructure k K K')
    {Tα Tβ Tγ Tδ : Set X} {x y v w : X} {u u' : C(Metric.closedBall (0 : ℂ) 1, X)}
    (hr : IsRectangleFrame r K (dualHeight k) Tα Tβ Tγ Tδ x y v w u)
    (hA : ContDiffOn ℝ ∞ (frameStructure r K) (rectangleStrip (dualHeight k)))
    (hAe : ∀ j, ∃ a, EndLimit (frameStructure r K ∘ endPoint (dualHeight k) j) a (-1))
    (hsq : IsComplexOn (dualHeight k) K) (hhol : IsHolomorphicOn (dualHeight k) K r)
    (hu : ∀ p ∈ rectangleStrip k, r.map (turnPoint k p) = diskExtension u' (stripPoint p)) :
    IsRectangleFrame (turnedRep r K k) K' k Tβ Tγ Tδ Tα y v w x u' := by
  have hfr := hr.isFramedOn
  have hB := hr.contDiffOn_potential
  have hs := contDiffOn_turnPoint k
  have hm := mapsTo_turnPoint hk
  have hf : IsFramedOn (turnedRep r K k) (rectangleStrip k) := isFramedOn_comp hfr hs hm rfl rfl rfl
  have hends := forall_hasEnd_endRep.2 hr.hasEnd
  refine ⟨hu, hf.1, hf.2, ?_, fun t => ?_, forall_hasEnd_endRep.1 fun j =>
    hasEnd_endRep_turnedRep hk hK hfr hB hA hsq (hAe _) ?_,
    isRectangleLinearization_iff.2
      (isTriangleLinearization_turnedRep hk hK hfr hsq hhol hr.isLinearization)⟩
  · have hc := conjCLE.contDiff.comp_contDiffOn (contDiffOn_turnDeriv k)
    exact (((reCLM.contDiff.comp_contDiffOn hc).smul contDiffOn_const).add
      ((imCLM.contDiff.comp_contDiffOn hc).smul (hA.comp hs hm))).clm_comp (hB.comp hs hm)
  · obtain ⟨⟨h₁, h₂⟩, h₃⟩ := turnStrip_edges hk (t := t)
    have hmem : t ≠ 0 → t ≠ k → ((0, t) : ℝ × ℝ) ∈ Punctured.puncturedStrip ({0, k} : Finset ℝ) :=
      fun e₀ e₁ => by
        rw [← rectangleStrip_eq]
        exact ⟨⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩, by simp [e₀, e₁]⟩
    have key : ∀ {p : ℝ × ℝ} {c : ℝ}, (turnPoint k p).1 = c →
        turnPoint k p = (c, (turnPoint k p).2) := fun h => Prod.ext h rfl
    have e := hr.image_realVectors
    refine ⟨?_, fun ht => ?_, fun h0 ht => ?_, fun ht => ?_⟩
    · show r.frame (turnPoint k (1, t)) '' _ = tangentVectors Tβ (r.map (turnPoint k (1, t)))
      rw [key h₁]
      exact (e _).2.1 h₂
    · obtain ⟨a₁, a₂, a₃⟩ := (h₃ (hmem ht.ne (ht.trans hk).ne)).1 ht
      show r.frame (turnPoint k (0, t)) '' _ = tangentVectors Tγ (r.map (turnPoint k (0, t)))
      rw [key a₁]
      exact (e _).2.2.1 a₂ a₃
    · obtain ⟨a₁, a₂⟩ := (h₃ (hmem h0.ne' ht.ne)).2.1 h0 ht
      show r.frame (turnPoint k (0, t)) '' _ = tangentVectors Tδ (r.map (turnPoint k (0, t)))
      rw [key a₁]
      exact (e _).2.2.2 a₂
    · have a₁ := (h₃ (hmem (hk.trans ht).ne' ht.ne')).2.2 ht
      show r.frame (turnPoint k (0, t)) '' _ = tangentVectors Tα (r.map (turnPoint k (0, t)))
      rw [key a₁]
      exact (e _).1
  · convert hends (j + 1) using 1
    fin_cases j <;> rfl

end Links5

end
