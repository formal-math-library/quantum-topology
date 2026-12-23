import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.ArrowAlgebra

/-!
# Local 2-arrows in the algebra of 2-arrows

A combination of diagrams with paths added on both sides, as an element of the algebra of all
2-arrows with a given rightmost object. Two such elements with disjoint supports commute, in the
sense that either can be stacked below the other.

## Main statements

* `Canon.TwoPresentation.localArrow_slide`: distant local 2-arrows slide past each other.
* `Canon.TwoPresentation.localArrow_eq_of_congr`: congruent combinations give equal local 2-arrows.
-/

noncomputable section

namespace Canon

universe w

namespace TwoPresentation

open GradedTwoQuiver

variable {k L X Γ : Type*} [CommRing k] [AddCommGroup X] [AddCommGroup Γ]
  {S : TwoPresentation.{w} k L X Γ} {lam : X} {u v x y z : List L}
  {a b : S.quiver.DiagramAlgebra k}

variable (S lam) in
/-- A combination of diagrams starting at `x`, with the paths `u` and `v` added on its two sides,
as a 2-arrow. -/
def localArrow (u v x : List L) : S.quiver.DiagramAlgebra k →ₗ[k] S.Arrows lam :=
  LinearMap.mulLeft k (S.idArrow lam (u ++ x ++ v)) ∘ₗ (S.toArrows lam).toLinearMap ∘ₗ
    (S.quiver.whisker k u v).toLinearMap

lemma localArrow_apply (u v x : List L) (a : S.quiver.DiagramAlgebra k) :
    S.localArrow lam u v x a =
      S.idArrow lam (u ++ x ++ v) * S.toArrows lam (S.quiver.whisker k u v a) :=
  rfl

/-- The identity of the top path is absorbed by a local 2-arrow. -/
lemma localArrow_mul_idArrow (u v : List L) (ha : a ∈ S.quiver.diagrams k x y) :
    S.localArrow lam u v x a * S.idArrow lam (u ++ y ++ v) = S.localArrow lam u v x a := by
  rw [localArrow_apply, idArrow_mul_toArrows (whisker_mem_diagrams u v ha), arrow_mul_idArrow]

/-- The identity of the bottom path is absorbed by a local 2-arrow. -/
lemma idArrow_mul_localArrow (u v x : List L) (a : S.quiver.DiagramAlgebra k) :
    S.idArrow lam (u ++ x ++ v) * S.localArrow lam u v x a = S.localArrow lam u v x a := by
  rw [localArrow_apply, ← mul_assoc, idArrow_mul_self]

/-- The identity of the top path in front of a following 2-arrow. -/
lemma localArrow_mul_idArrow_mul (u v : List L) (ha : a ∈ S.quiver.diagrams k x y)
    (c : S.Arrows lam) :
    S.localArrow lam u v x a * (S.idArrow lam (u ++ y ++ v) * c) =
      S.localArrow lam u v x a * c := by
  rw [← mul_assoc, localArrow_mul_idArrow u v ha]

lemma localArrow_one (u v x : List L) :
    S.localArrow lam u v x 1 = S.idArrow lam (u ++ x ++ v) := by
  simp [localArrow_apply]

/-- Local 2-arrows in the same place multiply by stacking. -/
lemma localArrow_mul (u v : List L) (ha : a ∈ S.quiver.diagrams k x y)
    (b : S.quiver.DiagramAlgebra k) :
    S.localArrow lam u v x a * S.localArrow lam u v y b = S.localArrow lam u v x (a * b) := by
  rw [localArrow_apply u v y b, localArrow_mul_idArrow_mul u v ha, localArrow_apply,
    localArrow_apply, map_mul, map_mul, mul_assoc]

/-- A combination placed inside added paths. -/
lemma localArrow_whisker (u v s t x : List L) (a : S.quiver.DiagramAlgebra k) :
    S.localArrow lam u v (s ++ x ++ t) (S.quiver.whisker k s t a) =
      S.localArrow lam (u ++ s) (t ++ v) x a := by
  simp [localArrow_apply, whisker_whisker]

/-- The element of a slice is a local 2-arrow. -/
lemma sliceArrow_eq_localArrow (u v : List L) (g : S.quiver.Gen) :
    S.sliceArrow lam ⟨u, g, v⟩ =
      S.localArrow lam u v (S.quiver.source g) (S.quiver.slice k [] g []) := by
  rw [localArrow_apply, whisker_slice, toArrows_slice, List.nil_append, List.append_nil]
  exact (idArrow_mul_sliceArrow (S := S) ⟨u, g, v⟩).symm

/-- Congruent combinations give equal local 2-arrows. -/
lemma localArrow_eq_of_congr (u : List L) (h : S.Congr (lam + S.quiver.pathWeight v) x y a b)
    (ha : a ∈ S.quiver.diagrams k x y) (hb : b ∈ S.quiver.diagrams k x y) :
    S.localArrow lam u v x a = S.localArrow lam u v x b :=
  h.toArrows_whisker ha hb

/-- A relation gives a vanishing local 2-arrow. -/
lemma localArrow_eq_zero (u : List L)
    (h : a ∈ S.relations (lam + S.quiver.pathWeight v) x y)
    (ha : a ∈ S.quiver.diagrams k x y) : S.localArrow lam u v x a = 0 := by
  rw [localArrow_eq_of_congr (b := 0) u (by simpa [Congr] using h) ha (zero_mem _), map_zero]

/-- Local 2-arrows separated by the path `m` slide past each other. -/
lemma localArrow_slide {p p' q q' : List L} (u m v : List L)
    (ha : a ∈ S.quiver.diagrams k p p') (hb : b ∈ S.quiver.diagrams k q q') :
    S.localArrow lam u (m ++ q ++ v) p a * S.localArrow lam (u ++ p' ++ m) v q b =
      S.localArrow lam (u ++ p ++ m) v q b * S.localArrow lam u (m ++ q' ++ v) p a := by
  have h₁ := whisker_mem_diagrams u (m ++ q ++ v) ha
  have h₂ := whisker_mem_diagrams (u ++ p' ++ m) v hb
  have h₃ := whisker_mem_diagrams (u ++ p ++ m) v hb
  have h₄ := whisker_mem_diagrams u (m ++ q' ++ v) ha
  simp only [List.append_assoc] at h₁ h₂ h₃ h₄
  have h := (congr_iff_toArrows
    (x := u ++ p ++ m ++ q ++ v) (y := u ++ p' ++ m ++ q' ++ v)
    (by simpa using mul_mem_diagrams h₁ h₂) (by simpa using mul_mem_diagrams h₃ h₄)).1
    (slide (S := S) (lam := lam) (u := u) (m := m) (v := v) ha hb)
  have e₁ : u ++ p' ++ m ++ q ++ v = u ++ p' ++ (m ++ q ++ v) := by simp
  have e₂ : u ++ p ++ m ++ q' ++ v = u ++ p ++ (m ++ q' ++ v) := by simp
  rw [localArrow_apply (u ++ p' ++ m), e₁, localArrow_mul_idArrow_mul u _ ha,
    localArrow_apply u (m ++ q' ++ v) p a, ← e₂, localArrow_mul_idArrow_mul _ v hb,
    localArrow_apply, localArrow_apply, mul_assoc, mul_assoc, ← map_mul, ← map_mul]
  simpa only [List.append_assoc] using h

/-- Two closed combinations in the same place commute. -/
lemma localArrow_commute (u v : List L) (ha : a ∈ S.quiver.diagrams k [] [])
    (hb : b ∈ S.quiver.diagrams k [] []) :
    Commute (S.localArrow lam u v [] a) (S.localArrow lam u v [] b) := by
  simpa [Commute, SemiconjBy] using localArrow_slide (lam := lam) u [] v ha hb

end TwoPresentation

end Canon

end
