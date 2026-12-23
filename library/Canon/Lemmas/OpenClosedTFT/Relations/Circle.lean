/-
The circle is a commutative Frobenius object in the category of words.
-/
import Canon.Lemmas.OpenClosedTFT.Relations.Generators
import Canon.CategoryTheory.Monoidal.Frobenius

/-!
# The Frobenius relations of the circle

Both sides of every relation are connected of genus zero with the same boundary circles, hence
equal.

## Main results

* `OpenClosedWord.PlanarGenerators.one_mulC` and the other laws of a Frobenius object.
* `OpenClosedWord.PlanarGenerators.mul_commC`: the multiplication is commutative.
-/

open CategoryTheory MonoidalCategory OpenClosedTFT OpenClosedTFT.SurfaceDatum Equiv

attribute [local instance] Circles.listFintype Intervals.listFintype Intervals.decEq

noncomputable section

namespace OpenClosedWord

/-- The word of one circle has a circle. -/
theorem nonempty_circle : Nonempty (Circles circle.seq ⊕ Intervals circle.seq) :=
  ⟨Sum.inl (Sum.inl ⟨rfl⟩)⟩

/-- The word of two circles has a circle. -/
theorem nonempty_circle_tensor :
    Nonempty (Circles (circle ⊗ circle).seq ⊕ Intervals (circle ⊗ circle).seq) :=
  ⟨Sum.inl (Sum.inl ⟨rfl⟩)⟩

/-- Two pairs of planar data between words of circles, glued as in the first Frobenius equation,
are linked. -/
theorem linkedCircles (x : ((planarPair (l := circle) (l' := circle ⊗ circle) (m := circle)
    (m' := circle) 1 1).disjointUnion (planarPair (l := circle) (l' := circle)
      (m := circle ⊗ circle) (m' := circle) 1 1)).Comp) :
    Relation.EqvGen (((planarPair (l := circle) (l' := circle ⊗ circle) (m := circle)
      (m' := circle) 1 1).disjointUnion (planarPair (l := circle) (l' := circle)
        (m := circle ⊗ circle) (m' := circle) 1 1)).glueRel
      (middleSwap _ (Circles (circle ⊗ circle ⊗ circle).seq) _)
      (middleSwap _ (Intervals (circle ⊗ circle ⊗ circle).seq) _)) x (Sum.inl (Sum.inl ())) := by
  rcases x with (⟨⟩ | ⟨⟩) | (⟨⟩ | ⟨⟩)
  · exact .refl _
  · exact .trans _ _ _ (eqvGen_circle (Sum.inr (Sum.inr (Sum.inl ⟨rfl⟩)) :
      Circles (circle ⊗ circle ⊗ circle).seq))
      (.symm _ _ (eqvGen_circle (Sum.inr (Sum.inl ⟨rfl⟩) :
        Circles (circle ⊗ circle ⊗ circle).seq)))
  · exact .symm _ _ (eqvGen_circle (Sum.inl ⟨rfl⟩ : Circles (circle ⊗ circle ⊗ circle).seq))
  · exact .symm _ _
      (eqvGen_circle (Sum.inr (Sum.inl ⟨rfl⟩) : Circles (circle ⊗ circle ⊗ circle).seq))

/-- Two pairs of planar data between words of circles, glued as in the second Frobenius equation,
are linked. -/
theorem linkedCircles' (x : ((planarPair (l := circle) (l' := circle) (m := circle)
    (m' := circle ⊗ circle) 1 1).disjointUnion (planarPair (l := circle ⊗ circle) (l' := circle)
      (m := circle) (m' := circle) 1 1)).Comp) :
    Relation.EqvGen (((planarPair (l := circle) (l' := circle) (m := circle)
      (m' := circle ⊗ circle) 1 1).disjointUnion (planarPair (l := circle ⊗ circle) (l' := circle)
        (m := circle) (m' := circle) 1 1)).glueRel
      (middleSwap _ (Circles (circle ⊗ circle ⊗ circle).seq) _)
      (middleSwap _ (Intervals (circle ⊗ circle ⊗ circle).seq) _)) x (Sum.inr (Sum.inl ())) := by
  rcases x with (⟨⟩ | ⟨⟩) | (⟨⟩ | ⟨⟩)
  · exact eqvGen_circle (Sum.inl ⟨rfl⟩ : Circles (circle ⊗ circle ⊗ circle).seq)
  · exact eqvGen_circle (Sum.inr (Sum.inl ⟨rfl⟩) : Circles (circle ⊗ circle ⊗ circle).seq)
  · exact .refl _
  · exact .trans _ _ _
      (.symm _ _ (eqvGen_circle (Sum.inr (Sum.inr (Sum.inl ⟨rfl⟩)) :
        Circles (circle ⊗ circle ⊗ circle).seq)))
      (eqvGen_circle (Sum.inr (Sum.inl ⟨rfl⟩) : Circles (circle ⊗ circle ⊗ circle).seq))

namespace PlanarGenerators

variable (G : PlanarGenerators)

/-- The multiplication of circles is associative. -/
theorem mul_assocC :
    G.mulC ▷ circle ≫ G.mulC = (α_ _ _ _).hom ≫ circle ◁ G.mulC ≫ G.mulC := by
  have hl : IsPlanar ((G.mulC ⊗ₘ 𝟙 circle) ≫ G.mulC) 1 :=
    G.isPlanar_mulC.tensor_comp isPlanar_id_circle G.isPlanar_mulC nonempty_circle
      nonempty_circle 2 (by decide) (by decide)
  have hr : IsPlanar ((𝟙 circle ⊗ₘ G.mulC) ≫ G.mulC) 1 :=
    isPlanar_id_circle.tensor_comp G.isPlanar_mulC G.isPlanar_mulC nonempty_circle
      nonempty_circle 2 (by decide) (by decide)
  rw [← tensorHom_id, ← id_tensorHom]
  exact (hl.eq hr).trans (Category.id_comp _).symm

/-- The unit of the circle is neutral on the left. -/
theorem one_mulC : G.oneC ▷ circle ≫ G.mulC = (λ_ circle).hom := by
  have h : IsPlanar ((G.oneC ⊗ₘ 𝟙 circle) ≫ G.mulC) 1 :=
    G.isPlanar_oneC.tensor_comp isPlanar_id_circle G.isPlanar_mulC nonempty_circle
      nonempty_circle 2 (by decide) (by decide)
  rw [← tensorHom_id]
  exact IsPlanar.eq h isPlanar_id_circle

/-- The unit of the circle is neutral on the right. -/
theorem mul_oneC : circle ◁ G.oneC ≫ G.mulC = (ρ_ circle).hom := by
  have h : IsPlanar ((𝟙 circle ⊗ₘ G.oneC) ≫ G.mulC) 1 :=
    isPlanar_id_circle.tensor_comp G.isPlanar_oneC G.isPlanar_mulC nonempty_circle
      nonempty_circle 2 (by decide) (by decide)
  rw [← id_tensorHom]
  exact IsPlanar.eq h isPlanar_id_circle

/-- The comultiplication of circles is coassociative. -/
theorem comul_assocC :
    G.comulC ≫ circle ◁ G.comulC = G.comulC ≫ G.comulC ▷ circle ≫ (α_ _ _ _).hom := by
  have hl : IsPlanar (G.comulC ≫ (𝟙 circle ⊗ₘ G.comulC)) 1 :=
    G.isPlanar_comulC.comp_tensor isPlanar_id_circle G.isPlanar_comulC nonempty_circle
      nonempty_circle 2 (by decide) (by decide)
  have hr : IsPlanar (G.comulC ≫ (G.comulC ⊗ₘ 𝟙 circle)) 1 :=
    G.isPlanar_comulC.comp_tensor G.isPlanar_comulC isPlanar_id_circle nonempty_circle
      nonempty_circle 2 (by decide) (by decide)
  rw [← tensorHom_id, ← id_tensorHom]
  exact (hl.eq hr).trans (congrArg (G.comulC ≫ ·) (Category.comp_id _).symm)

/-- The counit of the circle is neutral on the left. -/
theorem counit_comulC : G.comulC ≫ G.counitC ▷ circle = (λ_ circle).inv := by
  have h : IsPlanar (G.comulC ≫ (G.counitC ⊗ₘ 𝟙 circle)) 1 :=
    G.isPlanar_comulC.comp_tensor G.isPlanar_counitC isPlanar_id_circle nonempty_circle
      nonempty_circle 2 (by decide) (by decide)
  rw [← tensorHom_id]
  exact IsPlanar.eq h isPlanar_id_circle

/-- The counit of the circle is neutral on the right. -/
theorem comul_counitC : G.comulC ≫ circle ◁ G.counitC = (ρ_ circle).inv := by
  have h : IsPlanar (G.comulC ≫ (𝟙 circle ⊗ₘ G.counitC)) 1 :=
    G.isPlanar_comulC.comp_tensor isPlanar_id_circle G.isPlanar_counitC nonempty_circle
      nonempty_circle 2 (by decide) (by decide)
  rw [← id_tensorHom]
  exact IsPlanar.eq h isPlanar_id_circle

/-- The first Frobenius equation of the circle. -/
theorem mul_comulC : G.mulC ≫ G.comulC =
    G.comulC ▷ circle ≫ (α_ _ _ _).hom ≫ circle ◁ G.mulC := by
  have hl : IsPlanar (G.mulC ≫ G.comulC) 1 :=
    G.isPlanar_mulC.comp G.isPlanar_comulC nonempty_circle 2 (by decide) (by decide)
  let f₀ := G.comulC ⊗ₘ 𝟙 circle
  let f : circle ⊗ circle ⟶ circle ⊗ circle ⊗ circle := f₀
  have hr : IsPlanar (f ≫ (𝟙 circle ⊗ₘ G.mulC)) 1 :=
    isPlanar_comp_of_isLinked (l := circle ⊗ circle) (m := circle ⊗ circle ⊗ circle)
      (n := circle ⊗ circle) (G.isPlanar_comulC.tensor isPlanar_id_circle)
      (isPlanar_id_circle.tensor G.isPlanar_mulC)
      (fun x y => .trans _ _ _ (linkedCircles x) (.symm _ _ (linkedCircles y))) ⟨Sum.inl ()⟩
      (windows_planarPair _ _) (windows_planarPair _ _) 2 (by decide)
      (eq_totalChar_add 1 1 1 1 (by decide))
  rw [← tensorHom_id, ← id_tensorHom]
  exact (hl.eq hr).trans (congrArg (f ≫ ·) (Category.id_comp _).symm)

/-- The second Frobenius equation of the circle. -/
theorem mul_comulC' : G.mulC ≫ G.comulC =
    circle ◁ G.comulC ≫ (α_ _ _ _).inv ≫ G.mulC ▷ circle := by
  have hl : IsPlanar (G.mulC ≫ G.comulC) 1 :=
    G.isPlanar_mulC.comp G.isPlanar_comulC nonempty_circle 2 (by decide) (by decide)
  let f₀ := 𝟙 circle ⊗ₘ G.comulC
  let f : circle ⊗ circle ⟶ (circle ⊗ circle) ⊗ circle := f₀
  have hr : IsPlanar (f ≫ (G.mulC ⊗ₘ 𝟙 circle)) 1 :=
    isPlanar_comp_of_isLinked (l := circle ⊗ circle) (m := circle ⊗ circle ⊗ circle)
      (n := circle ⊗ circle) (isPlanar_id_circle.tensor G.isPlanar_comulC)
      (G.isPlanar_mulC.tensor isPlanar_id_circle)
      (fun x y => .trans _ _ _ (linkedCircles' x) (.symm _ _ (linkedCircles' y))) ⟨Sum.inl ()⟩
      (windows_planarPair _ _) (windows_planarPair _ _) 2 (by decide)
      (eq_totalChar_add 1 1 1 1 (by decide))
  rw [← tensorHom_id, ← id_tensorHom]
  exact (hl.eq hr).trans (congrArg (f ≫ ·) (Category.id_comp _).symm)

/-- The multiplication of circles is commutative. -/
theorem mul_commC : (β_ circle circle).hom ≫ G.mulC = G.mulC :=
  IsPlanar.eq (G.isPlanar_mulC.braiding_comp nonempty_circle_tensor 2 (by decide) (by decide))
    G.isPlanar_mulC

end PlanarGenerators

end OpenClosedWord
