import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.CompositeCylinder
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.CellProjection
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Cylinder
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ConstantCylinder
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitInvariance
import Canon.Other.Proofs.Lemmas.Category.SliceCocartesian
import Canon.Other.Proofs.Lemmas.HigherCategory.EquivalenceEdge

/-!
# The cylinder of the cellular maps under a map, in its own value

The values at the maps under `d` push forward to the value at the source of `d`. The cylinder of
the cellular maps actively under `d` there goes to the one in the unit cell along the end points,
and in a cell it is, for an algebra, invertibly homotopic to a restricted bar construction.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial Limits

universe u

namespace Canon

open MultiSimplex

variable {n : ℕ} {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {k : MultiSimplex n}

namespace MultiSimplex

/-- The arrows to `d`, as a natural transformation to the source of `d`. -/
def overTransform (d : (Over k)ᵒᵖ) :
    Over.forget d ⋙ (Over.forget k).op ⟶ (Functor.const (Over d)).obj (op d.unop.left) where
  app f := f.hom.unop.left.op
  naturality _ _ h := Quiver.Hom.unop_inj
    ((congrArg (fun e ↦ e.unop.left) (Over.w h)).trans (Category.id_comp _).symm)

/-- The cellular maps actively under `d`, as arrows to `d`. -/
def valueSource (d : (Over k)ᵒᵖ) : (activeUnder d).FullSubcategory ⥤ Over d :=
  (activeUnder d).ι ⋙ CostructuredArrow.toOver (cellularOver k).ι.op d

/-- Their arrows to `d`. -/
noncomputable def valueTransform (d : (Over k)ᵒᵖ) :
    valueSource d ⟶ (Functor.const _).obj (Over.mk (𝟙 d)) where
  app _ := Over.mkIdTerminal.from _
  naturality _ _ _ := Over.mkIdTerminal.hom_ext _ _

/-- The cylinder of the cellular maps actively under `d`, among the arrows to `d`. -/
noncomputable def valueCylinder (d : (Over k)ᵒᵖ) :
    Fin 2 × (activeUnder d).FullSubcategory ⥤ Over d :=
  Functor.uncurry.obj (ComposableArrows.mk₁ (valueTransform d))

instance (d : (Over k)ᵒᵖ) : Subsingleton (Over.mk (𝟙 d) ⟶ Over.mk (𝟙 d)) :=
  ⟨fun _ _ ↦ Over.mkIdTerminal.hom_ext _ _⟩

theorem valueCylinder_comp_forget (d : (Over k)ᵒᵖ) :
    valueCylinder d ⋙ Over.forget d =
      activeCylinder d ⋙ (wideSubcategoryInclusion (activeOver k)).op := by
  refine CategoryTheory.Functor.hext (fun x ↦ ?_) ?_
  · obtain ⟨i, x⟩ := x
    match i with
    | 0 => rfl
    | 1 => rfl
  · rintro ⟨i, x⟩ ⟨j, y⟩ ⟨h, f⟩
    match i, j with
    | 0, 0 => rfl
    | 0, 1 =>
      refine heq_of_eq ?_
      show ((valueTransform d).app x).left ≫ 𝟙 d =
        Quiver.Hom.op (x.obj.hom.unop) ≫ 𝟙 d
      exact congrArg (· ≫ 𝟙 d) ((Category.comp_id _).symm.trans
        (Over.w ((valueTransform d).app x)))
    | 1, 0 => exact absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)
    | 1, 1 => rfl

end MultiSimplex

/-- The values at the arrows to `d`, pushed forward to the value at the source of `d`. -/
def NerveSection.valuePush (s : NerveSection (nerveMap (Over.forget k).op) F) (d : (Over k)ᵒᵖ) :
    SSet.uliftFunctor.{u, 0}.obj (nerve (Over d)) ⟶ F.obj (op d.unop.left) :=
  NerveSection.pushforwardNerve (G := Over.forget d ⋙ (Over.forget k).op)
    (s.pullback (nerveMap (Over.forget d))) (overTransform d)

/-- The cylinder of the cellular maps actively under `d` in the value at the source of `d`. -/
noncomputable def NerveSection.valueCylinderMap (s : NerveSection (nerveMap (Over.forget k).op) F)
    (d : (Over k)ᵒᵖ) :
    SSet.uliftFunctor.{u, 0}.obj (nerve (activeUnder d).FullSubcategory) ⊗ Δ[1] ⟶
      F.obj (op d.unop.left) :=
  nerveCylinder _ ≫ SSet.uliftFunctor.{u, 0}.map (nerveMap (valueCylinder d)) ≫ s.valuePush d

namespace NerveSection

variable (s : NerveSection (nerveMap (Over.forget k).op) F) (d : (Over k)ᵒᵖ)

/-- The cone point of the cylinder. -/
theorem ι₁_valueCylinderMap : SSet.ι₁ ≫ s.valueCylinderMap d =
    SSet.const ((s.valuePush d).app _ ⟨ComposableArrows.mk₀ (Over.mk (𝟙 d))⟩) := by
  rw [valueCylinderMap, valueCylinder, ← Category.assoc (nerveCylinder _),
    ← Category.assoc SSet.ι₁, ι₁_nerveCylinder_mk₁]
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_
  exact app_eq_map_const (s.valuePush d) _ (Over.mk (𝟙 d)) (fun _ ↦ rfl)
    fun f ↦ Subsingleton.elim (α := Over.mk (𝟙 d) ⟶ Over.mk (𝟙 d)) _ _

/-- Pushed along the end points the cylinder is the one in the value at the unit cell. -/
theorem valueCylinderMap_endsMap :
    s.valueCylinderMap d ≫ F.map (endsMap d.unop.left).op =
      s.cylinderMap (activeCylinder d) := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨σ, e⟩ ↦ ?_
  let x : ComposableArrows (Fin 2 × (activeUnder d).FullSubcategory) m.unop.len :=
    Functor.prod' (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv e)).toFunctor σ.down
  have key : ∀ (y y' : ComposableArrows (Over k)ᵒᵖ m.unop.len), y = y' →
      ∀ (a : op y.right.unop.left ⟶ op (one n)) (a' : op y'.right.unop.left ⟶ op (one n)),
      HEq a a' → (F.map a).app m (s.app y) = (F.map a').app m (s.app y') := by
    rintro y _ rfl a a' h
    rw [eq_of_heq h]
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp
    ((overTransform d).app ((valueCylinder d).obj x.right)) (endsMap d.unop.left).op) m)
      (s.app (show ComposableArrows (Over k)ᵒᵖ m.unop.len from
        x ⋙ valueCylinder d ⋙ Over.forget d))).symm.trans ?_
  refine key (x ⋙ valueCylinder d ⋙ Over.forget d)
    (x ⋙ activeCylinder d ⋙ (wideSubcategoryInclusion (activeOver k)).op)
    (congrArg (x ⋙ ·) (valueCylinder_comp_forget d)) _ _ ?_
  show HEq (((overTransform d).app ((valueCylinder d).obj x.right)) ≫ (endsMap d.unop.left).op)
    ((endsTransform k).app ((activeCylinder d).obj x.right))
  generalize x.right = p
  obtain ⟨i, X⟩ := p
  match i with
  | 0 => exact heq_of_eq (Quiver.Hom.unop_inj (endsMap_comp X.property))
  | 1 => exact heq_of_eq (Category.id_comp _)

/-- Pushed along an arrow out of `d` the cylinder is that of the composed arrows. -/
theorem valuePush_map {d' : (Over k)ᵒᵖ} (e : d ⟶ d') :
    s.valuePush d ≫ F.map e.unop.left.op =
      SSet.uliftFunctor.{u, 0}.map (nerveMap (Over.map e)) ≫ s.valuePush d' := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    (F.map_comp ((overTransform d).app σ.down.right) e.unop.left.op) m) _).symm

end NerveSection

end Canon
