/-
The characters of classes with the vertices permuted.
-/
import Canon.Lemmas.FloerAnalysis.ISO.DualDisk
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationModuli
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.ClassTwist

/-!
# The characters of turned classes

The sign of a class of discs or triangles that a map to the circle gives is the product of the signs
of its edges.  So it does not change when the vertices are permuted.

## Main results

* `RefinedNotions.SignedNaturality.disc_classTwist_classEquiv`: discs turned round.
* `RefinedNotions.SignedNaturality.triangle_classTwist_rotateClass`: triangles in the cyclic order.
-/

open Set Metric HeegaardFloer FloerAnalysis
open FloerAnalysis.Degeneration (Gen Cls)

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {S : Type*} [TopologicalSpace S] {d : ℕ} {a b c : Fin d → Circle → S} {W : C(S, Circle)}
  {A : Set (Fin d → Circle → S)}

namespace EdgeSigns

/-- The sign of an edge does not change when the map is read through a map `f` of the disc that
carries the ends to the ends. -/
theorem edgeSign_edgeMap_comp_right {β β' : Bool} {s t s' t' : ℝ}
    {p q p' q' : SymmetricProductSpace S d}
    {Q Q' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d) → Prop}
    (h : IsEdge Q (torus (range ∘ a)) β s t p q) (h' : IsEdge Q' (torus (range ∘ a)) β' s' t' p' q')
    {f : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} (hu : Q u) (hu' : Q' (u.comp f))
    (hf : f (arc β' s' t' s') = arc β s t s ∧ f (arc β' s' t' t') = arc β s t t ∨
      f (arc β' s' t' s') = arc β s t t ∧ f (arc β' s' t' t') = arc β s t s) :
    edgeSign h' (edgeMap W A a) (Quot.mk _ ⟨u.comp f, hu'⟩) =
      edgeSign h (edgeMap W A a) (Quot.mk _ ⟨u, hu⟩) := by
  by_cases ha : a ∈ A
  · obtain ⟨Θ, hΘ⟩ := Bubble.exists_angle_closedBall ((ClassExistence.productMap W).comp u)
    rw [edgeSign_edgeMap_of_mem h ha hu hΘ, edgeSign_edgeMap_of_mem h' ha hu' (Θ := Θ.comp f)
      fun z => hΘ (f z), ContinuousMap.comp_apply, ContinuousMap.comp_apply]
    rcases hf with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂]
    exact mul_comm _ _
  · rw [edgeSign_edgeMap_of_notMem h ha, edgeSign_edgeMap_of_notMem h' ha]

end EdgeSigns

open EdgeSigns

/-- **The character of a disc turned round.** -/
theorem disc_classTwist_classEquiv {x x' : Gen a b} (φ : Cls a b x x') :
    (classTwist W A).disc (x := ⟨x'.1, x'.2.symm⟩) (x' := ⟨x.1, x.2.symm⟩)
        (Duality.classEquiv φ) = (classTwist W A).disc φ := by
  obtain ⟨u, hu⟩ := φ
  have hb (β : Bool) : (arc β (-1) 1 (-1) : ℂ) = -Complex.I := coe_arc_bottom (by norm_num) le_rfl
  have ht (β : Bool) : (arc β (-1) 1 1 : ℂ) = Complex.I := coe_arc_top le_rfl (by norm_num)
  have hf (β β' : Bool) : Duality.negDisk (arc β (-1) 1 (-1)) = arc β' (-1) 1 1 ∧
      Duality.negDisk (arc β (-1) 1 1) = arc β' (-1) 1 (-1) :=
    ⟨Subtype.ext ((congrArg _ (hb β)).trans ((neg_neg _).trans (ht β').symm)),
      Subtype.ext ((congrArg _ (ht β)).trans (hb β').symm)⟩
  exact (congrArg₂ (· * ·)
    (edgeSign_edgeMap_comp_right (isEdge_disc false) (isEdge_disc true) hu
      (Duality.isWhitneyDisk_halfTurn hu) (.inr (hf _ _)))
    (edgeSign_edgeMap_comp_right (isEdge_disc true) (isEdge_disc false) hu
      (Duality.isWhitneyDisk_halfTurn hu) (.inr (hf _ _)))).trans (mul_comm _ _)

/-- **The character of a triangle in the cyclic order.** -/
theorem triangle_classTwist_rotateClass {x : Gen a b} {y : Gen b c} {v : Gen a c}
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x.1 y.1 v.1) :
    (classTwist W A).triangle (x := ⟨v.1, v.2.symm⟩) (y := x) (v := ⟨y.1, y.2.symm⟩)
        (rotateClass ψ) = (classTwist W A).triangle (x := x) (y := y) (v := v) ψ := by
  obtain ⟨u, hu⟩ := ψ
  have h₀ (β : Bool) {t : ℝ} (ht : -1 ≤ t) (ht' : t ≤ 1) : arc β (-1) t (-1) = vertexPoint 2 :=
    Subtype.ext ((coe_arc_bottom ht ht').trans (by simp [vertexPoint]))
  have h₁ (β : Bool) {s : ℝ} (hs : -1 ≤ s) (hs' : s ≤ 1) : arc β s 1 1 = vertexPoint 0 :=
    Subtype.ext ((coe_arc_top hs hs').trans (by simp [vertexPoint]))
  have h₂ {s t : ℝ} (hs : -1 ≤ s) (hs' : s ≤ 0) (ht : 0 ≤ t) (ht' : t ≤ 1) :
      arc false s t 0 = vertexPoint 1 :=
    Subtype.ext ((coe_arc_eq (w := -1) hs (hs'.trans ht) ht' ⟨hs', ht⟩ (by simp) (by simp)
      (by simp)).trans (by simp [vertexPoint]))
  have e₁ := edgeSign_edgeMap_comp_right (W := W) (A := A) isEdge_triangle_upper
    isEdge_triangle_right (f := vertexShift) hu hu.rotate (.inr ⟨by
      rw [h₀ _ (by norm_num) le_rfl, h₁ _ (by norm_num) (by norm_num)]
      exact vertexShift_vertexPoint 2, by
      rw [h₁ _ le_rfl (by norm_num), h₂ (by norm_num) le_rfl (by norm_num) le_rfl]
      exact vertexShift_vertexPoint 0⟩)
  have e₂ := edgeSign_edgeMap_comp_right (W := W) (A := A) isEdge_triangle_right
    isEdge_triangle_lower (f := vertexShift) hu hu.rotate (.inr ⟨by
      rw [h₀ _ (by norm_num) (by norm_num), h₁ _ le_rfl (by norm_num)]
      exact vertexShift_vertexPoint 2, by
      rw [h₂ le_rfl (by norm_num) le_rfl (by norm_num), h₀ _ (by norm_num) le_rfl]
      exact vertexShift_vertexPoint 1⟩)
  have e₃ := edgeSign_edgeMap_comp_right (W := W) (A := A) isEdge_triangle_lower
    isEdge_triangle_upper (f := vertexShift) hu hu.rotate (.inl ⟨by
      rw [h₂ (by norm_num) le_rfl (by norm_num) le_rfl, h₀ _ (by norm_num) (by norm_num)]
      exact vertexShift_vertexPoint 1, by
      rw [h₁ _ (by norm_num) (by norm_num), h₂ le_rfl (by norm_num) le_rfl (by norm_num)]
      exact vertexShift_vertexPoint 0⟩)
  exact (congrArg₂ (· * ·) (congrArg₂ (· * ·) e₁ e₂) e₃).trans
    ((mul_assoc _ _ _).trans (mul_comm _ _))

end RefinedNotions.SignedNaturality
