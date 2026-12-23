/-
The classes of rectangles near broken ones.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleAssociativity
import Canon.Lemmas.FloerAnalysis.TRI.RectangleTurnedPairs
import Canon.Lemmas.FloerAnalysis.TRI.RectangleTurnedSplice
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexClass
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexTurned

/-!
# The classes of rectangles near broken ones

A rectangle that is near a broken one, a disc at a vertex of a rectangle or two triangles, is in the
class that these are spliced to.  The first three vertices and the flat rectangles are brought to
the last vertex and the tall ones by turns.

## Main results

* `Links5.exists_class_eq_spliceFirst`, `…spliceSecond`, `…spliceThird`, `…spliceLast`: near a
  disc at one of the vertices.
* `Links5.exists_class_eq_spliceFirstPair`, `Links5.exists_class_eq_spliceSecondPair`: near two
  triangles.
-/

open Set Metric FloerAnalysis HeegaardFloer
open FloerAnalysis.CloseMaps (JoinsCloseMaps)
open scoped Real

noncomputable section

namespace Links5

variable {X : Type*} [MetricSpace X]

/-- A rectangle near one with a disc at a vertex is, turned, near the turned one with the disc at
the vertex before. -/
theorem exists_turned_mem_vertexEndSet (m : Fin 4) {h₀ : ℝ} (hh₀ : 0 < h₀)
    (U D : C(closedBall (0 : ℂ) 1, X)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ε' > 0, ∀ (ℓ : ℝ), 0 < ℓ → ∀ u : C(closedBall (0 : ℂ) 1, X),
      (ℓ, u) ∈ vertexEndSet Prod.snd Prod.fst (m + 1) h₀ U D ε' →
        (dualHeight ℓ, u.comp (turnMap (dualHeight ℓ))) ∈ vertexEndSet Prod.snd Prod.fst m
          (dualHeight h₀) (U.comp (turnMap (dualHeight h₀))) D ε := by
  obtain ⟨ε', hε', hle, hd⟩ := exists_forall_abs_dualHeight_sub_lt hh₀ hε
  have hread : ∀ h, 0 < h → ∀ (f : C(closedBall (0 : ℂ) 1, X)) s t,
      f.comp (turnMap (dualHeight h)) (rectangleReading m (dualHeight h) s t) =
        f (rectangleReading (m + 1) h s t) := fun h hh f s t => by
    rw [rectangleReading, rectangleReading, ← turnMap_comp_vertexTurn m hh]
    rfl
  refine ⟨ε', hε', fun ℓ hℓ u hu => ⟨hd _ hu.1, ?_⟩⟩
  simp only [hread _ hℓ, hread _ hh₀]
  exact hu.2.mono hε' hle

variable [CompactSpace X] {Ta Tb Tc Td : Set X} {x y z v w : X}
  {N : Set (X × X)} (hN : JoinsCloseMaps ![Ta, Tb, Tc, Td] N) (hopen : IsOpen N)
  (hdiag : ∀ p, (p, p) ∈ N) {h₀ : ℝ} (hh₀ : 0 < h₀) {U D : C(closedBall (0 : ℂ) 1, X)}
include hN hopen hdiag

/-- Rectangles near one with a disc at the last vertex are in the spliced class. -/
theorem exists_class_eq_spliceLast
    (hU : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h₀)) Ta Tb Tc Td x y z w) U)
    (hD : IsWhitneyDisk Ta Td w v D) :
    ∃ ε > 0, ∀ (ℓ : ℝ) (hℓ : 0 < ℓ) (u : C(closedBall (0 : ℂ) 1, X))
      (hu : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * ℓ)) Ta Tb Tc Td x y z v) u),
      (ℓ, u) ∈ vertexEndSet Prod.snd Prod.fst 3 h₀ U D ε →
        rectangleClassAt (tanh_heights hℓ) u hu =
          spliceRectangleLast (rectangleClassAt (tanh_heights hh₀) U hU) (Quot.mk _ ⟨D, hD⟩) := by
  obtain ⟨e, he, T₀, hclass⟩ :=
    exists_rectangleClass_eq_spliceRectangleLast hN hopen hdiag hh₀ hU hD
  refine ⟨min e (2 * (|T₀| + 1))⁻¹, lt_min he (by positivity), ?_⟩
  rintro ℓ hℓ u hu ⟨hℓe, b, δ, hδ, hb, hclose⟩
  replace hb : 2 * (|T₀| + 1) < b := lt_of_le_of_lt
    ((inv_inv (2 * (|T₀| + 1))).symm.trans_le (inv_anti₀ (lt_min he (by positivity))
      (min_le_right _ _))) hb
  refine hclass (b / 2) (by linarith [le_abs_self T₀]) ℓ hℓ u hu
    (hℓe.le.trans (min_le_left _ _)) fun s t => ?_
  rw [mul_div_cancel₀ _ two_ne_zero]
  exact (hclose s t).trans (hδ.le.trans (min_le_left _ _))

/-- Rectangles near one with a disc at the first vertex are in the spliced class. -/
theorem exists_class_eq_spliceFirst
    (hU : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h₀)) Ta Tb Tc Td w y z v) U)
    (hD : IsWhitneyDisk Ta Tb x w D) :
    ∃ ε > 0, ∀ (ℓ : ℝ) (hℓ : 0 < ℓ) (u : C(closedBall (0 : ℂ) 1, X))
      (hu : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * ℓ)) Ta Tb Tc Td x y z v) u),
      (ℓ, u) ∈ vertexEndSet Prod.snd Prod.fst 0 h₀ U (Duality.halfTurn D) ε →
        rectangleClassAt (tanh_heights hℓ) u hu =
          spliceRectangleFirst (Quot.mk _ ⟨D, hD⟩) (rectangleClassAt (tanh_heights hh₀) U hU) := by
  obtain ⟨ε, hε, hclass⟩ := exists_class_eq_spliceLast (joinsCloseMaps_turn hN) hopen hdiag
    (dualHeight_pos hh₀) (boundaryIn_turn hh₀ hU) (Duality.isWhitneyDisk_halfTurn hD)
  obtain ⟨ε', hε', hturn⟩ := exists_turned_mem_vertexEndSet 3 hh₀ U (Duality.halfTurn D) hε
  refine ⟨ε', hε', fun ℓ hℓ u hu hmem => turnClass_bijective.1 ?_⟩
  refine (turnClass_rectangleClassAt hℓ hu).trans ((hclass _ (dualHeight_pos hℓ) _
    (boundaryIn_turn hℓ hu) (hturn ℓ hℓ u hmem)).trans ?_)
  rw [← turnClass_rectangleClassAt hh₀ hU]
  exact (turnClass_spliceRectangleFirst hN hopen hdiag (Quot.mk _ ⟨D, hD⟩) _).symm

/-- Rectangles near one with a disc at the second vertex are in the spliced class. -/
theorem exists_class_eq_spliceSecond
    (hU : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h₀)) Ta Tb Tc Td x w z v) U)
    (hD : IsWhitneyDisk Tb Tc y w D) :
    ∃ ε > 0, ∀ (ℓ : ℝ) (hℓ : 0 < ℓ) (u : C(closedBall (0 : ℂ) 1, X))
      (hu : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * ℓ)) Ta Tb Tc Td x y z v) u),
      (ℓ, u) ∈ vertexEndSet Prod.snd Prod.fst 1 h₀ U (Duality.halfTurn D) ε →
        rectangleClassAt (tanh_heights hℓ) u hu =
          spliceRectangleSecond (Quot.mk _ ⟨D, hD⟩)
            (rectangleClassAt (tanh_heights hh₀) U hU) := by
  obtain ⟨ε, hε, hclass⟩ := exists_class_eq_spliceFirst (joinsCloseMaps_turn hN) hopen hdiag
    (dualHeight_pos hh₀) (boundaryIn_turn hh₀ hU) hD
  obtain ⟨ε', hε', hturn⟩ := exists_turned_mem_vertexEndSet 0 hh₀ U (Duality.halfTurn D) hε
  refine ⟨ε', hε', fun ℓ hℓ u hu hmem => turnClass_bijective.1 ?_⟩
  refine (turnClass_rectangleClassAt hℓ hu).trans ((hclass _ (dualHeight_pos hℓ) _
    (boundaryIn_turn hℓ hu) (hturn ℓ hℓ u hmem)).trans ?_)
  rw [← turnClass_rectangleClassAt hh₀ hU]
  exact (turnClass_spliceRectangleSecond hN hopen hdiag _ _).symm

/-- Rectangles near one with a disc at the third vertex are in the spliced class. -/
theorem exists_class_eq_spliceThird
    (hU : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h₀)) Ta Tb Tc Td x y w v) U)
    (hD : IsWhitneyDisk Tc Td z w D) :
    ∃ ε > 0, ∀ (ℓ : ℝ) (hℓ : 0 < ℓ) (u : C(closedBall (0 : ℂ) 1, X))
      (hu : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * ℓ)) Ta Tb Tc Td x y z v) u),
      (ℓ, u) ∈ vertexEndSet Prod.snd Prod.fst 2 h₀ U (Duality.halfTurn D) ε →
        rectangleClassAt (tanh_heights hℓ) u hu =
          spliceRectangleThird (Quot.mk _ ⟨D, hD⟩) (rectangleClassAt (tanh_heights hh₀) U hU) := by
  obtain ⟨ε, hε, hclass⟩ := exists_class_eq_spliceSecond (joinsCloseMaps_turn hN) hopen hdiag
    (dualHeight_pos hh₀) (boundaryIn_turn hh₀ hU) hD
  obtain ⟨ε', hε', hturn⟩ := exists_turned_mem_vertexEndSet 1 hh₀ U (Duality.halfTurn D) hε
  refine ⟨ε', hε', fun ℓ hℓ u hu hmem => turnClass_bijective.1 ?_⟩
  refine (turnClass_rectangleClassAt hℓ hu).trans ((hclass _ (dualHeight_pos hℓ) _
    (boundaryIn_turn hℓ hu) (hturn ℓ hℓ u hmem)).trans ?_)
  rw [← turnClass_rectangleClassAt hh₀ hU]
  exact (turnClass_spliceRectangleThird hN hopen hdiag _ _).symm

/-- Tall rectangles near two triangles are in the spliced class. -/
theorem exists_class_eq_spliceFirstPair (hU : IsWhitneyTriangle Ta Tb Tc x y w U)
    (hD : IsWhitneyTriangle Ta Tc Td w z v D) :
    ∃ ε > 0, ∀ (ℓ : ℝ) (hℓ : 0 < ℓ) (u : C(closedBall (0 : ℂ) 1, X))
      (hu : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * ℓ)) Ta Tb Tc Td x y z v) u),
      (ℓ, u) ∈ neckEndSet Prod.snd Prod.fst U D ε →
        rectangleClassAt (tanh_heights hℓ) u hu =
          spliceFirstPair (Quot.mk _ ⟨U, hU⟩) (Quot.mk _ ⟨D, hD⟩) := by
  obtain ⟨e, he, T₀, hclass⟩ := exists_rectangleClass_eq_spliceFirstPair hN hopen hdiag hU hD
  have hU' := hasLimits_stripPointIn U
  have hD' := hasLimits_stripPointIn D
  rw [hU.2.2.1 (vertexPoint 0) (by simp [vertexPoint])] at hU'
  rw [hD.1 (vertexPoint 2) (by simp [vertexPoint])] at hD'
  obtain ⟨ε, hε, hspl⟩ := exists_isSplicedAt_of_isNearSplit hU' hD'
    (U.continuous.comp GLUB.continuous_stripPointIn)
    (D.continuous.comp GLUB.continuous_stripPointIn) he
  obtain ⟨ε', hε', hT⟩ := exists_forall_lt_of_mem_neckEndSet
    (ev := (Prod.snd : ℝ × C(closedBall (0 : ℂ) 1, X) → _)) (ℓ := Prod.fst) (U₁ := U) (U₂ := D)
    (2 * T₀)
  refine ⟨min ε ε', lt_min hε hε', fun ℓ hℓ u hu hmem => ?_⟩
  have hlarge : 2 * T₀ < ℓ := hT (ℓ, u) (hmem.mono (lt_min hε hε') (min_le_right _ _))
  have hs := hspl ℓ _ (hmem.mono (lt_min hε hε') (min_le_left _ _))
  have e2 : 2 * π * (ℓ / 2) = π * ℓ := by ring
  have key := hclass (ℓ / 2) (by linarith) (by rw [e2]; exact tanh_heights hℓ) u
    (by rw [e2]; exact hu) fun s t _ _ => by
      rw [mul_div_cancel₀ _ two_ne_zero]
      exact hs.2 s t
  exact (rectangleClassAt_congr _ _ _ _ rfl (by rw [e2]) rfl).trans key

/-- Flat rectangles near two triangles are in the spliced class. -/
theorem exists_class_eq_spliceSecondPair (hU : IsWhitneyTriangle Tb Tc Td y z w U)
    (hD : IsWhitneyTriangle Ta Tb Td x w v D) :
    ∃ ε > 0, ∀ (ℓ : ℝ) (hℓ : 0 < ℓ) (u : C(closedBall (0 : ℂ) 1, X))
      (hu : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * ℓ)) Ta Tb Tc Td x y z v) u),
      (ℓ, u) ∈ lowerNeckEndSet Prod.snd Prod.fst U (turnedUpperTriangle D) ε →
        rectangleClassAt (tanh_heights hℓ) u hu =
          spliceSecondPair (Quot.mk _ ⟨U, hU⟩) (Quot.mk _ ⟨D, hD⟩) := by
  obtain ⟨ε, hε, hclass⟩ := exists_class_eq_spliceFirstPair (joinsCloseMaps_turn hN) hopen hdiag
    hU hD.rotate.rotate
  refine ⟨ε, hε, fun ℓ hℓ u hu hmem => turnClass_bijective.1 ?_⟩
  exact (turnClass_rectangleClassAt hℓ hu).trans ((hclass _ (dualHeight_pos hℓ) _
    (boundaryIn_turn hℓ hu) hmem).trans
      (turnClass_spliceSecondPair (joinsCloseMaps_turn hN) hopen hdiag (Quot.mk _ ⟨U, hU⟩)
        (Quot.mk _ ⟨D, hD⟩)).symm)

end Links5

end
