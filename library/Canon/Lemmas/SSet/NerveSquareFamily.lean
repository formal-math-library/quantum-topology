import Canon.Lemmas.SSet.NerveSquare

/-!
# Families of squares in a nerve

A commutative square of endofunctors of a category `D` gives, naturally in the object, a square in
`D`, hence a map `N D ⟶ Fun(Δ¹ × Δ¹, N D)` of simplicial sets.
-/

noncomputable section

namespace SSet.NerveSquare

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite

universe u

variable {D : Type u} [SmallCategory D] {A U V B : D ⥤ D} {t : A ⟶ U} {l : A ⟶ V} {r : U ⟶ B}
  {b : V ⟶ B} (w : t ≫ r = l ≫ b)

variable (t l r b) in
/-- The family of squares of a commutative square of endofunctors, before currying. -/
def familyMap : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ nerve D ⟶ nerve D where
  app n := ↾fun p ↦ Functor.prod' (Functor.prod' ((stdSimplex.isoNerve.{u} 1).hom.app n p.1.1)
    ((stdSimplex.isoNerve.{u} 1).hom.app n p.1.2)) p.2 ⋙
      Functor.uncurry.obj (squareDiagram t l r b w)
  naturality _ _ _ := rfl

variable (t l r b) in
/-- The map `N D ⟶ Fun(Δ¹ × Δ¹, N D)` of a commutative square of endofunctors. -/
def family : nerve D ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj (nerve D) :=
  curry (familyMap t l r b w)

/-- A square of endofunctors, read at an object, is the square of the components. -/
theorem prod'_uncurry_squareDiagram (c : D) :
    Functor.prod' (𝟭 _) ((Functor.const _).obj c) ⋙
        Functor.uncurry.obj (squareDiagram t l r b w) =
      squareDiagram (t.app c) (l.app c) (r.app c) (b.app c) (NatTrans.congr_app w c) := by
  refine CategoryTheory.Functor.ext ?_ ?_
  · rintro ⟨⟨i⟩, ⟨j⟩⟩
    fin_cases i <;> fin_cases j <;> rfl
  · rintro ⟨⟨i⟩, ⟨j⟩⟩ ⟨⟨i'⟩, ⟨j'⟩⟩ ⟨⟨⟨f⟩⟩, ⟨⟨g⟩⟩⟩
    fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
      first
      | exact absurd f (by decide)
      | exact absurd g (by decide)
      | (refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm;
         simp [squareDiagram]; rfl)

/-- At an object the family gives the square of the components. -/
theorem family_app_vertex (c : D) :
    (family t l r b w).app (op ⦋0⦌) (nerveEquiv.symm c) =
      square (t.app c) (l.app c) (r.app c) (b.app c) (NatTrans.congr_app w c) := by
  show _ = diagramVertex (squareMap _ _ _ _ _)
  rw [family]
  trans yonedaEquiv (yonedaEquiv.symm (nerveEquiv.symm c : (nerve D) _⦋0⦌) ≫
    curry (familyMap t l r b w))
  · refine Eq.trans ?_ (yonedaEquiv_comp _ _).symm
    exact (congrArg _ (Equiv.apply_symm_apply _ _)).symm
  rw [diagramVertex, ← curry_natural_left]
  erw [yonedaEquiv_symm_zero]
  refine congrArg (fun f ↦ yonedaEquiv (curry f)) ?_
  ext n ⟨⟨p, q⟩, x⟩
  show Functor.prod' ((stdSimplex.isoNerve.{u} 1).hom.app n p)
      ((stdSimplex.isoNerve.{u} 1).hom.app n q) ⋙
      (Functor.prod' (𝟭 _) ((Functor.const _).obj c) ⋙
        Functor.uncurry.obj (squareDiagram t l r b w)) = _
  rw [prod'_uncurry_squareDiagram w c]
  rfl

/-- Evaluating the family at the corner `(0, 0)` gives the nerve of its first functor, and at
`(1, 1)` that of its last one. -/
theorem family_comp_evalAt :
    family t l r b w ≫ evalAt (nerve D) (unitSquareVertex 0 0) = nerveMap A ∧
      family t l r b w ≫ evalAt (nerve D) (unitSquareVertex 1 1) = nerveMap B := by
  have e : ∀ k, family t l r b w ≫ evalAt (nerve D) k =
      lift (const k) (𝟙 _) ≫ familyMap t l r b w := by
    intro k
    rw [evalAt, family, ← Category.assoc, comp_lift, comp_const, Category.comp_id,
      show lift (const k) (curry (familyMap t l r b w)) =
        lift (const k) (𝟙 (nerve D)) ≫ _ ◁ curry (familyMap t l r b w) by
          rw [lift_whiskerLeft, Category.id_comp],
      Category.assoc, whiskerLeft_curry_ihom_ev_app]
  constructor <;>
  · rw [e]
    ext n x
    refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun k k' g ↦ ?_)
    · rfl
    · refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      show ((squareDiagram t l r b w).map (𝟙 _)).app _ ≫ _ = _
      rw [CategoryTheory.Functor.map_id, NatTrans.id_app]
      erw [Category.id_comp]
      rfl

end SSet.NerveSquare
