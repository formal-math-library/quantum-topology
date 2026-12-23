/-
The sphere with two punctures, its fillings by balls and its cylinders.
-/
import Canon.DefectTQFT.RT.Theory
import Canon.Lemmas.Supplements.CollarDrawings.BallModel
import Canon.Lemmas.Supplements.CollarDrawings.Beside
import Canon.Lemmas.Supplements.CollarDrawings.Gluing
import Canon.Lemmas.Supplements.CollarDrawings.Identity

/-!
# The sphere with two punctures

Both ends of a drawing from the line `X` to the line `Y` are led to the boundary of a solid ball,
the lower one along a bent strand.  Near the boundary one adds drawings by gluing cylinders over the
sphere.

## Main definitions

* `Supplements.BallModel.surface X Y`: the sphere with a negative puncture of colour `X` and a
  positive one of colour `Y`.
* `Supplements.BallModel.filling D N`: the solid ball with the drawing `D`, and with the drawing
  `N` between `D` and the boundary.
* `Supplements.BallModel.cylinder U`: the cylinder over the sphere with the drawing `U`.

## Main results

* `Supplements.BallModel.exists_marks`, `Supplements.BallModel.exists_cube`: the punctures, and
  the place of `D` in the ball.
* `Supplements.BallModel.map_cylinder`: **the action of the cylinders** on the fillings.
-/

universe v u

open BordismB CategoryTheory DGGPR FurtherTheorems.GeneralisedOrbifolds MonoidalCategory RibbonGraphB
  Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace Supplements

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A ribbon diagram that draws an expression in elementary graphs. -/
def drawing {X Y : FreeMonoidalCategory (C × Bool)} (T : RibbonDiagramB C X Y) :
    Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y) :=
  T.isDrawn.choose

theorem figure_drawing {X Y : FreeMonoidalCategory (C × Bool)} (T : RibbonDiagramB C X Y) :
    (drawing T).figure = T.figure :=
  T.isDrawn.choose_spec

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The lower and the upper half of vertical ribbons are vertical ribbons. -/
theorem cylinder_sup (A : Boundary C) :
    A.cylinder.map (squeeze false) ⊔ A.cylinder.map (squeeze true) = A.cylinder := by
  rw [Figure.map_squeeze, Figure.map_squeeze]
  refine Prod.ext (Subset.antisymm ?_ ?_)
    ((congrArg₂ (· ∪ ·) (image_empty _) (image_empty _)).trans (union_empty _))
  · rintro _ (⟨_, ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩ |
      ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩)
    · refine ⟨a, ha, t / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, x / 2, by positivity, y, hy,
        w / 2, ?_⟩
      simp [squeeze, level, squeezeL_apply]
      ring
    · refine ⟨a, ha, (1 + t) / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, x / 2, by positivity,
        y, hy, w / 2, ?_⟩
      simp [squeeze, level, squeezeL_apply]
      ring
  · rintro _ ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩
    obtain h | h := le_total t (1 / 2)
    · refine Or.inl ⟨_, ⟨a, ha, 2 * t, ⟨by linarith [ht.1], by linarith⟩, 2 * x, by positivity, y,
        hy, 2 * w, rfl⟩, ?_⟩
      simp [squeeze, level, squeezeL_apply]
      ring
    · refine Or.inr ⟨_, ⟨a, ha, 2 * t - 1, ⟨by linarith, by linarith [ht.2]⟩, 2 * x, by positivity,
        y, hy, 2 * w, rfl⟩, ?_⟩
      simp [squeeze, level, squeezeL_apply]
      ring

namespace BallModel

section Sphere

variable {C : Type u} (B : BallModel) (X Y : C)

/-- The row of the two punctures. -/
abbrev row : FreeMonoidalCategory (C × Bool) :=
  (FreeMonoidalCategory.of (Y, true)).tensor (.of (X, false))

/-- The sphere with a negative puncture of colour `X` and a positive one of colour `Y`. -/
def surface : DecoratedSurface C :=
  B.disc.surface B.sphere (RibbonDiagramB.boundary (row X Y))

/-- The punctures. -/
theorem exists_marks : ∃ p q, (B.surface X Y).marks = {p, q} ∧ p.positive = false ∧ p.colour = X ∧
    q.positive = true ∧ q.colour = Y := by
  let P := RibbonDiagramB.boundary (row X Y)
  have hp : Boundary.movePt Block.rHalf ((1 / 2, 1 / 2), (1, 0), X, false) ∈ P.pts :=
    Or.inr ⟨_, rfl, rfl⟩
  have hq : Boundary.movePt Block.lHalf ((1 / 2, 1 / 2), (1, 0), Y, true) ∈ P.pts :=
    Or.inl ⟨_, rfl, rfl⟩
  refine ⟨_, _, Subset.antisymm ?_ (pair_subset ⟨⟨_, hp⟩, rfl⟩ ⟨⟨_, hq⟩, rfl⟩), rfl, rfl, rfl, rfl⟩
  rintro _ ⟨⟨a, ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩⟩, rfl⟩
  exacts [Or.inr rfl, Or.inl rfl]

end Sphere

variable (B : BallModel) {X Y : C}

/-- The solid ball with the drawing `D`, whose lower end is led to the boundary along a bent strand,
and with the drawing `N` between `D` and the boundary. -/
def filling (D : RibbonDiagramB C (.of (X, true)) (.of (Y, true)))
    (N : RibbonDiagramB C (row X Y) (row X Y)) : DecoratedCobordism .empty (B.surface X Y) where
  toBordismB := B.ball
  graph := PlaneDisc.collarGraph B.sphere B.disc B.ball one_pos (drawing (beside (.cup X) D N))
  weight := 0

/-- The cylinder over the sphere with the drawing `U`. -/
def cylinder (U : RibbonDiagramB C (row X Y) (row X Y)) :
    DecoratedCobordism (B.surface X Y) (B.surface X Y) where
  toBordismB := .cylinder _
  graph := PlaneDisc.cylinderGraph B.sphere B.disc exists_isCylinderReparam.choose_spec
    (drawing (U.comp (.id _)))
  weight := 0

variable (X Y) in
/-- **The place of a drawing in the ball.**  Outside of it there are no coupons if `N` has none. -/
theorem exists_cube : ∃ (β : ℝ × ℝ × ℝ → B.ball.carrier)
    (T : RibbonDiagramB C (row X Y) (row X Y) → ManifoldFigure C (𝓡∂ (2 + 1)) B.ball.carrier),
    IsOrientedCube B.ball.orientation β ∧ (∀ N, N.figure.2 = ∅ → (T N).2 = ∅) ∧
      ∀ (D : RibbonDiagramB C (.of (X, true)) (.of (Y, true))) N,
        ManifoldFigure.part (B.filling D N).graph.figure (β '' Icc 0 1) =
            Figure.image (𝓡∂ (2 + 1)) β D.figure ∧
          ManifoldFigure.part (B.filling D N).graph.figure (β '' Icc 0 1)ᶜ = T N := by
  obtain ⟨β, T, hβ, hT, h⟩ := PlaneDisc.exists_part_collarGraph_beside B.sphere B.disc B.ball
    (.cup X) (.of (Y, true)) (row X Y)
  have hcup : (RibbonDiagramB.cup X).figure.2 = ∅ := by
    simp [RibbonDiagramB.figure, Boundary.arcsFigure, arcFigure, Prod.snd_iSup]
  exact ⟨β, T, hβ, fun N => hT N hcup, fun D N => h D N _ (figure_drawing _)⟩

/-- Without a drawing the cylinder is the identity of the sphere. -/
theorem isMappingCylinder_cylinder_id : (B.cylinder (.id (row X Y))).IsMappingCylinder
    (Diffeomorph.refl (𝓡 2) (B.surface X Y).surface.carrier ∞) :=
  PlaneDisc.isMappingCylinder_cylinderGraph B.sphere B.disc _
    ((figure_drawing _).trans (cylinder_sup _))

/-- Without a drawing the cylinder has no coupons. -/
theorem figure_cylinder_id : (B.cylinder (.id (row X Y))).graph.figure.2 = ∅ := by
  have h : (drawing (C := C) ((RibbonDiagramB.id (row X Y)).comp (.id _))).figure =
      (RibbonDiagramB.boundary (row X Y)).cylinder := (figure_drawing _).trans (cylinder_sup _)
  refine eq_empty_iff_forall_notMem.2 fun w hw => ?_
  obtain ⟨w₀, hw₀, -⟩ := (PlaneDisc.figure_cylinderGraph B.sphere B.disc
    exists_isCylinderReparam.choose_spec _).le.2 hw
  exact h.le.2 hw₀

/-- The cylinders are cylinders over the sphere. -/
theorem exists_isCylinderMap (U : RibbonDiagramB C (row X Y) (row X Y)) :
    ∃ ψ, CGP.IsCylinderMap (B.cylinder U).toBordismB id ψ :=
  ⟨_, CGP.isCylinderMap_cylinder _⟩

section Maps

variable {k : Type v} [Field k] [Preadditive C] [Linear k C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {obj : DecoratedSurface C → ModuleCat.{v} k}
  (map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T))
  (u : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty)

/-- **The action of the cylinders.**  In every theory that respects composition, identities and
graphical calculus, the cylinder with the drawing `U` takes one filling to another if it does so
with their values. -/
theorem map_cylinder
    (hcomp : ∀ {S T U : DecoratedSurface C} (M : DecoratedCobordism S T)
      (N : DecoratedCobordism T U) (P : DecoratedCobordism S U), M.IsGluing N P →
        map P = map M ≫ map N)
    (hid : ∀ (S : DecoratedSurface C) (M : DecoratedCobordism S S),
      M.IsMappingCylinder (Diffeomorph.refl _ S.surface.carrier _) → map M = 𝟙 (obj S))
    (hcalc : ∀ {S T : DecoratedSurface C} (M N : DecoratedCobordism S T),
      IsEqualInCalculus k θ M N → map M = map N)
    {D D' : RibbonDiagramB C (.of (X, true)) (.of (Y, true))}
    {N N' U : RibbonDiagramB C (row X Y) (row X Y)}
    (h : η_ X Xᘁ ≫ (D.eval θ ▷ Xᘁ) ≫ N.eval θ ≫ U.eval θ =
      η_ X Xᘁ ≫ (D'.eval θ ▷ Xᘁ) ≫ N'.eval θ) :
    (map (B.cylinder U)).hom (DefectTQFT.fillingVector map u (B.filling D N)) =
      DefectTQFT.fillingVector map u (B.filling D' N') := by
  have key : ∀ (D : RibbonDiagramB C (.of (X, true)) (.of (Y, true)))
      (N U : RibbonDiagramB C (row X Y) (row X Y)), ∃ H : Diagram Boundary.empty _,
      H.figure = ((beside (.cup X) D N).comp (U.comp (.id _))).figure ∧
      map (B.filling D N) ≫ map (B.cylinder U) =
        map (S := .empty) (T := B.surface X Y)
          ⟨B.ball, PlaneDisc.collarGraph B.sphere B.disc B.ball two_pos H, 0⟩ := fun D N U => by
    obtain ⟨H, hH⟩ := (drawing (beside (.cup X) D N)).exists_isStack (drawing (U.comp (.id _)))
    have hH' : H.figure = (drawing (beside (.cup X) D N)).figure.map (squeeze false) ⊔
        (drawing (U.comp (.id _))).figure.map (squeeze true) := Prod.ext hH.1 hH.2
    rw [figure_drawing, figure_drawing] at hH'
    exact ⟨H, hH', (hcomp _ _ _ (PlaneDisc.isGluing_collarGraph _ _ _ _ hH 0)).symm⟩
  obtain ⟨H, hH, e⟩ := key D N U
  obtain ⟨H', hH', e'⟩ := key D' N' (.id _)
  rw [hid _ _ B.isMappingCylinder_cylinder_id, Category.comp_id] at e'
  let P (D : RibbonDiagramB C (.of (X, true)) (.of (Y, true)))
      (N : RibbonDiagramB C (row X Y) (row X Y)) :
      RibbonDiagramB C FreeMonoidalCategory.unit (row X Y) :=
    (RibbonDiagramB.cup X).comp ((D.tensor (.id _)).comp N)
  have hP : ∀ D N, (P D N).eval θ = η_ X Xᘁ ≫ (D.eval θ ▷ Xᘁ) ≫ N.eval θ := fun D N =>
    congrArg (fun f => η_ X Xᘁ ≫ f ≫ N.eval θ) (tensorHom_id (D.eval θ : X ⟶ Y) Xᘁ)
  have hrel := PlaneDisc.isSkeinRelation_collarGraph (θ := θ) B.sphere B.disc B.ball two_pos
    (X := fun _ => row X Y) (![1, -1] : Fin 2 → k) ![P D N, P D' N'] ![U, .id _] ![H, H']
    (Fin.forall_fin_two.2 ⟨hH, hH'⟩) (by
      have h₁ : ((P D N).comp U).eval θ = (P D' N').eval θ := by
        refine (congrArg (· ≫ U.eval θ) (hP D N)).trans (Eq.trans ?_ (h.trans (hP D' N').symm))
        exact (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))
      have h₂ : ((P D' N').comp (.id _)).eval θ = (P D' N').eval θ := Category.comp_id _
      rw [Fin.sum_univ_two]
      refine (congrArg₂ (1 • · + -1 • ·) h₁ h₂).trans ?_
      simp)
  have hmap := hcalc (S := .empty) (T := B.surface X Y)
    ⟨B.ball, PlaneDisc.collarGraph B.sphere B.disc B.ball two_pos H, 0⟩
    ⟨B.ball, PlaneDisc.collarGraph B.sphere B.disc B.ball two_pos H', 0⟩
    ⟨BordismB.Equiv.refl _, Submodule.subset_span (Or.inr ⟨B.ball, 0, 2, ![1, -1], _, hrel, by
      simp [sub_eq_add_neg]⟩)⟩
  have hfin : map (B.filling D N) ≫ map (B.cylinder U) = map (B.filling D' N') :=
    e.trans (hmap.trans e'.symm)
  exact congrArg (fun f => (u.hom ≫ f).hom (1 : k)) hfin

end Maps

end BallModel

end Supplements

end
