import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Composite.Covering
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Composite.Transfer
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.TrivialFibrationInvariance

/-!
# The bar cylinder of boxes

The boxes over the bar index, nested in the box over `φ`, form a cylinder of cut boxes over the
bar cylinder. A section over the maps into `k` equivalent on cut boxes to a section `t` is
composite when the values of `t` along these cylinders are colimits.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial Limits

universe u

namespace Canon.Bordism.BarBoxes

open MultiSimplex

variable {n : ℕ} {k : MultiSimplex n} (I : IntervalGrid (fun i ↦ (k i).len) 0) (φ : one n ⟶ k)

/-- The boxes with the box over `φ` as cone point. -/
noncomputable def cylinder : Fin 2 × BarBoxes I φ ⥤ CutBoxes k I :=
  Functor.uncurry.obj (ComposableArrows.mk₁ (toTop I φ))

theorem cylinder_comp_toOver :
    cylinder I φ ⋙ CutBoxes.toOver k I = (𝟭 (Fin 2)).prod (toBarIndex I φ) ⋙ barCylinder φ ⋙
      (wideSubcategoryInclusion (activeOver k)).op := by
  refine CategoryTheory.Functor.hext (fun x ↦ ?_) ?_
  · obtain ⟨i, x⟩ := x
    match i with
    | 0 => rfl
    | 1 => rfl
  · rintro ⟨i, x⟩ ⟨j, y⟩ ⟨h, f⟩
    match i, j with
    | 0, 0 => rfl
    | 0, 1 => rfl
    | 1, 0 => exact absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)
    | 1, 1 => rfl

theorem isActive_cylinder_map {x y : Fin 2 × BarBoxes I φ} (g : x ⟶ y) :
    IsActive ((cylinder I φ).map g).1 := by
  obtain ⟨i, x⟩ := x
  obtain ⟨j, y⟩ := y
  obtain ⟨h, g⟩ := g
  match i, j with
  | 0, 0 =>
    show IsActive (indexMap (leOfHom g) ≫ 𝟙 _)
    rw [Category.comp_id]
    exact isActive_indexMap _
  | 0, 1 =>
    show IsActive (𝟙 _ ≫ endsMap x.index ≫ 𝟙 _)
    exact fun _ ↦ ⟨rfl, rfl⟩
  | 1, 0 => exact absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)
  | 1, 1 => exact fun _ ↦ ⟨rfl, rfl⟩

/-- The maps onto the end points of the indices of the cylinder. -/
noncomputable def cylinderEnds :
    cylinder I φ ⋙ CutBoxes.toOver k I ⋙ (Over.forget k).op ⟶
      (Functor.const (Fin 2 × BarBoxes I φ)).obj (op (one n)) where
  app x := (endsMap ((cylinder I φ).obj x).index).op
  naturality _ _ g :=
    ((congrArg Quiver.Hom.op (endsMap_comp (isActive_cylinder_map I φ g))).trans
      (Category.comp_id _).symm)

variable {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}}
  (t : NerveSection (nerveMap (CutBoxes.toOver k I ⋙ (Over.forget k).op)) F)

/-- The values of a section at the boxes, pushed to the unit cell, with the value at the box over
`φ` as cone point. -/
noncomputable def cylinderValues :
    SSet.uliftFunctor.{u, 0}.obj (nerve (BarBoxes I φ)) ⊗ Δ[1] ⟶ F.obj (op (one n)) :=
  nerveCylinder _ ≫ NerveSection.pushforwardNerve
    (G := cylinder I φ ⋙ CutBoxes.toOver k I ⋙ (Over.forget k).op)
    (t.pullback (nerveMap (cylinder I φ))) (cylinderEnds I φ)

/-- The value of a section at the box over `φ`, pushed to the unit cell. -/
noncomputable def topValue : (F.obj (op (one n))) _⦋0⦌ :=
  (F.map (show (CutBoxes.toOver k I ⋙ (Over.forget k).op).obj (top I φ) ⟶ op (one n) from
    (endsMap (top I φ).index).op)).app _ (t.app (m := op ⦋0⦌) (ComposableArrows.mk₀ (top I φ)))

variable {I}

/-- A section over the maps into `k` which on cut boxes is equivalent to `t` is composite if, for
every map from the unit cell, the values of `t` at the boxes over the bar index have its value at
the box over that map as colimit. -/
theorem isCompositeAlgebra_of_cylinderValues [SSet.Quasicategory (F.obj (op (one n)))]
    {s : NerveSection (nerveMap (Over.forget k).op) F}
    {t : NerveSection (nerveMap (CutBoxes.toOver k I ⋙ (Over.forget k).op)) F}
    (he : t.IsEquivalentTo fun {m} c ↦ s.app (m := m) (c ⋙ CutBoxes.toOver k I))
    (hfinal : ∀ (φ : one n ⟶ k) (b : (BarIndex φ)ᵒᵖ), IsWeakEquivalence
      (terminal.from (nerve (StructuredArrow b (toBarIndex I φ)))))
    (hcol : ∀ φ, SSet.IsColimitCylinder (cylinderValues I φ t) (topValue I φ t)) :
    IsCompositeAlgebra s := by
  rw [isCompositeAlgebra_iff_cylinder]
  intro φ x hx
  have : Nonempty (BarBoxes I φ) :=
    ⟨(exists_subset_union (K := ∅) Set.finite_empty (φ := φ)
      (finPiFinEquiv fun _ ↦ (0 : Fin 1)) (Set.empty_subset _)).choose⟩
  obtain ⟨z, hz⟩ := exists_isColimitCylinder_barMap_of_isEquivalentTo he φ (toBarIndex I φ)
    (hfinal φ) (cylinder I φ) (cylinder_comp_toOver I φ) (top I φ)
    (sectR_one_uncurry_mk₁ (toTop I φ)) (cylinderEnds I φ) (fun _ ↦ rfl) (hcol φ)
  obtain ⟨H, hH, -⟩ := hz.exists_homotopy
  rwa [const_barIndex_injective (hx.symm.trans (hH ▸ H.h₁))]

end Canon.Bordism.BarBoxes
