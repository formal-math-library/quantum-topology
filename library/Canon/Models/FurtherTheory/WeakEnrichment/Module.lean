import Canon.InfinityCat.MonoidalFunctorModule
import Canon.Lemmas.InfinityCat.MonoidNerveEdges
import Canon.Models.FurtherTheory.WeakEnrichment.Parts

/-!
# The simplicial set `M^⊛` of a weak enrichment

For a fibration of infinity-operads `r : O ⟶ LM^⊗` the simplicial set `M^⊛` is the
infinity-category `leftModuleOfFunctor` of a map: that which includes the part of `O` over
`N(Δᵒᵖ × {1})`, the monoidal infinity-category of `r`, in the part over `N(Δᵒᵖ × [1])`.

## Main results

* `FurtherTheory.WeakEnrichment.moduleIso`: the isomorphism of `lmNaturalInert r` with
  `leftModuleOfFunctor (totalMap r) (algebraInclusion r)`.
* `FurtherTheory.WeakEnrichment.existsUnique_module`: the universal property of the latter.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed (curry uncurry)
open InfinityCat

noncomputable section

namespace FurtherTheory.WeakEnrichment

variable {O : SSet.{u}} (r : O ⟶ lmNerve.{u})

variable {r} in
/-- The map of `M^⊛` to the pullback along the inclusion of the monoidal infinity-category. -/
def toModule (hr : IsFibrationOfOperads lmProj r) :
    (lmNaturalInert r : SSet.{u}) ⟶ leftModuleOfFunctor (totalMap r) (algebraInclusion r) :=
  pullback.lift (toAlgebraPart r) (Subcomplex.lift _ (range_curry_toTotal hr)) (by
    rw [selfTensored.toOperad, Subcomplex.lift_ι_assoc, curry_toTotal_arrowEnd])

/-! ### From objects of the pullback to inert edges -/

/-- The map that sends an object of the pullback to its edge of `O`. -/
def moduleArrow : leftModuleOfFunctor (totalMap r) (algebraInclusion r) ⟶
    (ihom (Δ[1] : SSet.{u})).obj O :=
  leftModuleOfFunctor.arrow (totalMap r) (algebraInclusion r) ≫
    (ihom (Δ[1] : SSet.{u})).map (pullback.fst r lcutGammaNerve.{u})

/-- The map of the pullback to `N(Δᵒᵖ)`. -/
def moduleBase : leftModuleOfFunctor (totalMap r) (algebraInclusion r) ⟶
    nerve (AsSmall.{u} SimplexCategoryᵒᵖ) :=
  leftModuleOfFunctor.toAlgebra (totalMap r) (algebraInclusion r) ≫ pullback.snd _ _

theorem toAlgebra_algebraInclusion :
    leftModuleOfFunctor.toAlgebra (totalMap r) (algebraInclusion r) ≫ algebraInclusion r =
      leftModuleOfFunctor.arrow (totalMap r) (algebraInclusion r) ≫ arrowEnd _ 1 :=
  pullback.condition.trans (Category.assoc _ _ _).symm

theorem arrow_map_snd : leftModuleOfFunctor.arrow (totalMap r) (algebraInclusion r) ≫
    (ihom (Δ[1] : SSet.{u})).map (pullback.snd r lcutGammaNerve.{u}) =
      curry ((Δ[1] : SSet.{u}) ◁ moduleBase r ≫ intervalTimesDeltaOp) := by
  rw [← MonoidalClosed.curry_uncurry
    (leftModuleOfFunctor.arrow (totalMap r) (algebraInclusion r) ≫ _)]
  refine congrArg curry (eq_intervalTimesDeltaOp _ _ ?_ ?_)
  · rw [InfinityCat.lift_const_uncurry, Category.assoc, map_arrowEnd, ← Category.assoc,
      ← toAlgebra_algebraInclusion, Category.assoc, algebraInclusion_snd, moduleBase,
      Category.assoc]
  · rw [← MonoidalClosed.uncurry_natural_right, Category.assoc, ← Functor.map_comp]
    refine congrArg uncurry ?_
    change (pullback.snd _ _ ≫ Subcomplex.ι _) ≫ (ihom (Δ[1] : SSet.{u})).map (totalMap r) = _
    rw [Category.assoc, selfTensored.ι_map, selfTensored.toBase, ← Category.assoc, ← Category.assoc,
      ← pullback.condition, Category.assoc (pullback.fst _ _), algebraInclusion_totalMap]
    rfl

/-- The map of the pullback to the edges of `O` over `([n], 0) ⟶ ([n], 1)`. -/
def ofModule : leftModuleOfFunctor (totalMap r) (algebraInclusion r) ⟶ lmNatural r :=
  pullback.lift (moduleArrow r) (moduleBase r) (by
    rw [moduleArrow, Category.assoc, ← Functor.map_comp, pullback.condition, Functor.map_comp,
      ← Category.assoc, arrow_map_snd, ← MonoidalClosed.curry_natural_right, Category.assoc,
      MonoidalClosed.curry_natural_left])

variable {r}

theorem range_ofModule (hr : IsFibrationOfOperads lmProj r) :
    Subcomplex.range (ofModule r) ≤ lmNaturalInert r := by
  rintro n _ ⟨x, rfl⟩
  refine (mem_fullSubcomplex_iff_vertices _ _).2 fun v => ?_
  rw [← NatTrans.naturality_apply]
  let y := (leftModuleOfFunctor (totalMap r) (algebraInclusion r)).map v.op x
  have h : IsCoCartesianEdge (totalMap r) (ihomEdge
      ((leftModuleOfFunctor.arrow (totalMap r) (algebraInclusion r)).app _ y)) :=
    selfTensored.isCoCartesianEdge_vertex
      ((pullback.snd _ (selfTensored.toOperad (totalMap r))).app _ y)
  have h' := (isCoCartesianEdge_totalMap_iff hr (y := (moduleBase r).app _ y) (by
    rw [← ihomEdge_map_app, ← NatTrans.comp_app_apply, arrow_map_snd, ihomEdge_app,
      MonoidalClosed.uncurry_curry, ← Category.assoc, lift_whiskerLeft, const_comp,
      SSet.yonedaEquiv_comp, yonedaEquiv_lift_id_const])).1 h
  rw [← ihomEdge_map_app, ← edgeOfArrowVertex_eq] at h'
  rw [show (pullback.fst _ _ : lmNatural r ⟶ _).app _ ((ofModule r).app _ y) =
    (moduleArrow r).app _ y from congrArg (fun φ => φ.app (op ⦋0⦌) y)
      (pullback.lift_fst _ _ _ : ofModule r ≫ pullback.fst _ _ = moduleArrow r)]
  exact h'

/-! ### The isomorphism -/

/-- The map to the pullback is one over the monoidal infinity-category. -/
theorem toModule_toAlgebra (hr : IsFibrationOfOperads lmProj r) :
    toModule hr ≫ leftModuleOfFunctor.toAlgebra _ _ = toAlgebraPart r :=
  pullback.lift_fst _ _ _

theorem toModule_arrow (hr : IsFibrationOfOperads lmProj r) :
    toModule hr ≫ leftModuleOfFunctor.arrow _ _ = curry (toTotal r) := by
  rw [leftModuleOfFunctor.arrow, toModule, pullback.lift_snd_assoc, Subcomplex.lift_ι]

/-- The map to the pullback keeps the inert edges of `O`. -/
theorem toModule_moduleArrow (hr : IsFibrationOfOperads lmProj r) :
    toModule hr ≫ moduleArrow r = arrowPart r := by
  rw [moduleArrow, ← Category.assoc, toModule_arrow, ← MonoidalClosed.curry_natural_right,
    toTotal, pullback.lift_fst, MonoidalClosed.curry_uncurry]

theorem toModule_moduleBase (hr : IsFibrationOfOperads lmProj r) :
    toModule hr ≫ moduleBase r = basePart r := by
  rw [moduleBase, ← Category.assoc, toModule_toAlgebra, toAlgebraPart, pullback.lift_snd]

/-- The simplicial set `M^⊛` of a weak enrichment `r : O ⟶ LM^⊗` is the pullback of the coCartesian
edges that forget a marked vertex along the inclusion of the monoidal infinity-category. -/
def moduleIso (hr : IsFibrationOfOperads lmProj r) :
    (lmNaturalInert r : SSet.{u}) ≅ leftModuleOfFunctor (totalMap r) (algebraInclusion r) where
  hom := toModule hr
  inv := Subcomplex.lift (ofModule r) (range_ofModule hr)
  hom_inv_id := by
    rw [← cancel_mono (lmNaturalInert r).ι, Category.assoc, Subcomplex.lift_ι, Category.id_comp]
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, ofModule, pullback.lift_fst, toModule_moduleArrow, arrowPart]
    · rw [Category.assoc, ofModule, pullback.lift_snd, toModule_moduleBase, basePart, lmNaturalProj]
  inv_hom_id := by
    have h₁ : Subcomplex.lift (ofModule r) (range_ofModule hr) ≫ arrowPart r = moduleArrow r := by
      rw [arrowPart, Subcomplex.lift_ι_assoc, ofModule, pullback.lift_fst]
    have h₂ : Subcomplex.lift (ofModule r) (range_ofModule hr) ≫ basePart r = moduleBase r := by
      rw [basePart, Subcomplex.lift_ι_assoc, ofModule, lmNaturalProj, pullback.lift_snd]
    refine pullback.hom_ext ?_ ?_
    · rw [Category.id_comp, Category.assoc]
      refine (congrArg (_ ≫ ·) (toModule_toAlgebra hr)).trans (pullback.hom_ext ?_ ?_)
      · rw [Category.assoc, toAlgebraPart, pullback.lift_fst, ← Category.assoc, h₁, moduleArrow,
          Category.assoc, map_arrowEnd, ← Category.assoc, ← toAlgebra_algebraInclusion,
          Category.assoc, algebraInclusion_fst]
        rfl
      · rw [Category.assoc, toAlgebraPart, pullback.lift_snd, h₂]
        rfl
    · rw [← cancel_mono (selfTensored (totalMap r)).ι, Category.id_comp, Category.assoc,
        Category.assoc]
      refine (congrArg (_ ≫ ·) (toModule_arrow hr)).trans (MonoidalClosed.uncurry_injective ?_)
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, toTotal, pullback.lift_fst, ← MonoidalClosed.uncurry_natural_left, h₁,
          moduleArrow, MonoidalClosed.uncurry_natural_right]
        rfl
      · rw [Category.assoc, toTotal, pullback.lift_snd, ← Category.assoc,
          ← MonoidalCategory.whiskerLeft_comp, h₂, ← MonoidalClosed.uncurry_natural_right]
        exact (MonoidalClosed.uncurry_curry _).symm.trans (congrArg uncurry (arrow_map_snd r).symm)

/-- **The universal property of the source.**  A map from `K` to the construction over `N(Δᵒᵖ)` is
a map from `Δ[1] × K` to `O` over `LM^⊗` whose edges at the vertices of `K` are inert. -/
theorem existsUnique_module (hr : IsFibrationOfOperads lmProj r) {K : SSet.{u}}
    (κ : K ⟶ nerve (AsSmall.{u} SimplexCategoryᵒᵖ)) (H : (Δ[1] : SSet.{u}) ⊗ K ⟶ O) :
    (∃! g : K ⟶ leftModuleOfFunctor (totalMap r) (algebraInclusion r),
        g ≫ moduleBase r = κ ∧ uncurry (g ≫ moduleArrow r) = H) ↔
      H ≫ r = (Δ[1] : SSet.{u}) ◁ κ ≫ intervalTimesDeltaOp ≫ lcutGammaNerve ∧
        ∀ k : K _⦋0⦌, IsInertOver (r ≫ lmProj)
          (SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const k) ≫ H)) := by
  have hinv : (moduleIso hr).inv ≫ arrowPart r = moduleArrow r := by
    rw [Iso.inv_comp_eq]
    exact (toModule_moduleArrow hr).symm
  have hinv' : (moduleIso hr).inv ≫ basePart r = moduleBase r := by
    rw [Iso.inv_comp_eq]
    exact (toModule_moduleBase hr).symm
  constructor
  · rintro ⟨g, ⟨rfl, rfl⟩, -⟩
    refine ⟨?_, fun k => ?_⟩
    · rw [← MonoidalClosed.uncurry_natural_right, Category.assoc, ← hinv, Category.assoc,
        arrowPart_map, ← hinv', MonoidalClosed.uncurry_natural_left,
        MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
        MonoidalClosed.uncurry_curry]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    · rw [← ihomEdge_app, ← edgeOfArrowVertex_eq, ← hinv]
      exact (vertex_mem_fullSubcomplex_iff_pred _ _).1
        ((moduleIso hr).inv.app _ (g.app _ k)).2
  · rintro ⟨h₁, h₂⟩
    let h : K ⟶ lmNatural r := pullback.lift (curry H) κ (by
      rw [← MonoidalClosed.curry_natural_right, h₁, MonoidalClosed.curry_natural_left])
    have hle : Subcomplex.range h ≤ lmNaturalInert r := by
      rintro n _ ⟨x, rfl⟩
      refine (mem_fullSubcomplex_iff_vertices _ _).2 fun v => ?_
      rw [← NatTrans.naturality_apply, show (pullback.fst _ _ : lmNatural r ⟶ _).app _
        (h.app _ (K.map v.op x)) = (curry H).app _ (K.map v.op x) from
          congrArg (fun φ => φ.app (op ⦋0⦌) (K.map v.op x))
            (pullback.lift_fst _ _ _ : h ≫ pullback.fst _ _ = curry H),
        edgeOfArrowVertex_eq, ihomEdge_app, MonoidalClosed.uncurry_curry]
      exact h₂ _
    have ha : Subcomplex.lift h hle ≫ arrowPart r = curry H := by
      rw [arrowPart, Subcomplex.lift_ι_assoc, pullback.lift_fst]
    have hb : Subcomplex.lift h hle ≫ basePart r = κ := by
      rw [basePart, lmNaturalProj, Subcomplex.lift_ι_assoc, pullback.lift_snd]
    refine ⟨Subcomplex.lift h hle ≫ (moduleIso hr).hom, ⟨?_, ?_⟩, ?_⟩
    · rw [Category.assoc]
      exact (congrArg (_ ≫ ·) (toModule_moduleBase hr)).trans hb
    · rw [Category.assoc]
      refine (congrArg (fun φ => uncurry (_ ≫ φ)) (toModule_moduleArrow hr)).trans ?_
      rw [ha, MonoidalClosed.uncurry_curry]
    · rintro g ⟨hg₁, hg₂⟩
      rw [← Iso.comp_inv_eq, ← cancel_mono (lmNaturalInert r).ι, Subcomplex.lift_ι]
      refine pullback.hom_ext ?_ ?_
      · rw [pullback.lift_fst, ← hg₂, MonoidalClosed.curry_uncurry, ← hinv]
        simp only [arrowPart, Category.assoc]
      · rw [pullback.lift_snd, ← hg₁, ← hinv']
        simp only [basePart, lmNaturalProj, Category.assoc]

end FurtherTheory.WeakEnrichment
