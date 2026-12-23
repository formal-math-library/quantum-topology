import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.LocalArrows

/-!
# Interchange in the algebra of 2-arrows

The interchange of local 2-arrows specialised to slices and to closed diagrams.

## Main statements

* `Canon.TwoPresentation.sliceArrow_swap`: a slice moves above one to its right.
* `Canon.TwoPresentation.idArrow_mul_toArrows_comm`: closed diagrams commute.
-/

noncomputable section

namespace Canon

universe w

namespace TwoPresentation

open GradedTwoQuiver

variable {k L X Γ : Type*} [CommRing k] [AddCommGroup X] [AddCommGroup Γ]
  {S : TwoPresentation.{w} k L X Γ} {lam : X}

lemma idArrow_mul_sliceArrow_eq {x : List L} (l : List L) (g : S.quiver.Gen) (r : List L)
    (h : x = l ++ S.quiver.source g ++ r) :
    S.idArrow lam x * S.sliceArrow lam ⟨l, g, r⟩ = S.sliceArrow lam ⟨l, g, r⟩ := by
  subst h
  exact idArrow_mul_sliceArrow ⟨l, g, r⟩

lemma sliceArrow_mul_idArrow_eq {x : List L} (l : List L) (g : S.quiver.Gen) (r : List L)
    (h : x = l ++ S.quiver.target g ++ r) :
    S.sliceArrow lam ⟨l, g, r⟩ * S.idArrow lam x = S.sliceArrow lam ⟨l, g, r⟩ := by
  subst h
  exact sliceArrow_mul_idArrow ⟨l, g, r⟩

/-- Two slices separated by the path `m` can be stacked in either order. -/
lemma sliceArrow_swap {g h : S.quiver.Gen} {u v r l r' l' : List L} (m : List L)
    (hr : r = m ++ S.quiver.source h ++ v) (hl : l = u ++ S.quiver.target g ++ m)
    (hl' : l' = u ++ S.quiver.source g ++ m) (hr' : r' = m ++ S.quiver.target h ++ v) :
    S.sliceArrow lam ⟨u, g, r⟩ * S.sliceArrow lam ⟨l, h, v⟩ =
      S.sliceArrow lam ⟨l', h, v⟩ * S.sliceArrow lam ⟨u, g, r'⟩ := by
  subst hr hl hl' hr'
  simp only [sliceArrow_eq_localArrow]
  exact localArrow_slide (S := S) u m v (by simpa using slice_mem_diagrams [] g [])
    (by simpa using slice_mem_diagrams [] h [])

/-- Composable combinations multiply in the algebra of 2-arrows. -/
lemma idArrow_mul_toArrows_mul {x y z : List L} {a b : S.quiver.DiagramAlgebra k}
    (ha : a ∈ S.quiver.diagrams k x y) (hb : b ∈ S.quiver.diagrams k y z) :
    S.idArrow lam x * S.toArrows lam (a * b) =
      (S.idArrow lam x * S.toArrows lam a) * (S.idArrow lam y * S.toArrows lam b) := by
  rw [idArrow_mul_toArrows (mul_mem_diagrams ha hb), idArrow_mul_toArrows ha,
    idArrow_mul_toArrows hb, arrow_mul]

/-- Closed diagrams commute. -/
lemma idArrow_mul_toArrows_comm {a b : S.quiver.DiagramAlgebra k}
    (ha : a ∈ S.quiver.diagrams k [] []) (hb : b ∈ S.quiver.diagrams k [] []) :
    (S.idArrow lam [] * S.toArrows lam a) * (S.idArrow lam [] * S.toArrows lam b) =
      (S.idArrow lam [] * S.toArrows lam b) * (S.idArrow lam [] * S.toArrows lam a) := by
  simpa [localArrow_apply, Commute, SemiconjBy] using localArrow_commute (lam := lam) [] [] ha hb

end TwoPresentation

end Canon

end
