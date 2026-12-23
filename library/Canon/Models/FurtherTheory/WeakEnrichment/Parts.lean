import Canon.Lemmas.FurtherTheory.MonoidalFunctorModule.InertLift
import Canon.Models.FurtherTheory.WeakEnrichment.Interval

/-!
# The parts of a weak enrichment over the interval

For a fibration of infinity-operads `r : O ⟶ LM^⊗` the simplicial set `lmNaturalInert r`, the
source's `M^⊛`, consists of the inert edges of `O` over the edges `([n], 0) ⟶ ([n], 1)` of the
interval over `N(Δᵒᵖ)`. The part of `O` over `N(Δᵒᵖ × [1])` maps to `N(Δᵒᵖ)` by `([n], 0) ↦ [n + 2]`
and `([n], 1) ↦ [n + 1]`, and the inert edges are then the coCartesian edges that forget a marked
vertex.

## Main definitions

* `FurtherTheory.WeakEnrichment.total r`, `totalMap r`: the part of `O` over `N(Δᵒᵖ × [1])`.
* `FurtherTheory.WeakEnrichment.algebraPart r`, `algebraInclusion r`: its part over `N(Δᵒᵖ × {1})`.

## Main results

* `FurtherTheory.WeakEnrichment.isCoCartesianEdge_totalMap_iff`: the inert edges.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed (curry uncurry)
open InfinityCat
open FoundationalLemmas.LocalizationFibre (isCocartesianEdge_iff)

noncomputable section

namespace FurtherTheory.WeakEnrichment

variable {O : SSet.{u}} (r : O ⟶ lmNerve.{u})

/-- The part of `O` over `N(Δᵒᵖ × [1])`, for a map `r : O ⟶ LM^⊗`. -/
abbrev total : SSet.{u} := pullback r lcutGammaNerve.{u}

/-- The map of the part over `N(Δᵒᵖ × [1])` to `N(Δᵒᵖ)`, by `([n], 0) ↦ [n + 2]` and
`([n], 1) ↦ [n + 1]`. -/
def totalMap : total r ⟶ NDelta.{u} 1 := pullback.snd r lcutGammaNerve ≫ shiftMap

/-- The part of `O` over `N(Δᵒᵖ × {1})`: the monoidal infinity-category of `r`. -/
abbrev algebraPart : SSet.{u} := pullback r (deltaOpArrowEnd 1 ≫ lcutGammaNerve.{u})

/-- The inclusion of the part over `N(Δᵒᵖ × {1})`. -/
def algebraInclusion : algebraPart r ⟶ total r :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ deltaOpArrowEnd 1)
    (by rw [pullback.condition, Category.assoc])

theorem algebraInclusion_fst : algebraInclusion r ≫ pullback.fst _ _ = pullback.fst _ _ :=
  pullback.lift_fst _ _ _

theorem algebraInclusion_snd :
    algebraInclusion r ≫ pullback.snd _ _ = pullback.snd _ _ ≫ deltaOpArrowEnd 1 :=
  pullback.lift_snd _ _ _

theorem algebraInclusion_totalMap :
    algebraInclusion r ≫ totalMap r = pullback.snd _ _ ≫ markMap := by
  rw [algebraInclusion, totalMap, pullback.lift_snd_assoc, Category.assoc, deltaOpArrowEnd_shiftMap]

/-! ### The inert edges are the coCartesian ones -/

/-- The edge `([n], 0) ⟶ ([n], 1)` lies over an inert morphism of `LM^⊗`. -/
theorem exists_inert_edge (y : (nerve (AsSmall.{u} SimplexCategoryᵒᵖ)) _⦋0⦌) :
    ∃ (a b : LM) (f : a ⟶ b), FinPointed.inert ((LM.toAss ⋙ Ass.toFinPointed).map f) ∧
      lcutGammaNerve.{u}.app _ (intervalTimesDeltaOp.app (op ⦋1⦌)
        (stdSimplex.objEquiv.symm (𝟙 _), (nerve (AsSmall.{u} SimplexCategoryᵒᵖ)).σ 0 y)) =
          lmEdge f := by
  obtain ⟨t, rfl⟩ := ComposableArrows.mk₀_surjective y
  refine ⟨_, _, LCut.gammaApp (AsSmall.down.obj t).unop.len,
    fun j => ⟨some (Fin.castSucc j), dif_pos j.isLt, fun i hi => ?_⟩, ?_⟩
  · cases i with
    | none => exact absurd (show none = some j from hi) (by simp)
    | some k =>
      change LCut.thetaFun _ k = some j at hi
      unfold LCut.thetaFun at hi
      split_ifs at hi with h
      exact congrArg some (Fin.ext (congrArg Fin.val (Option.some.inj hi) :))
  · refine ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl
      (Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm))
    refine Eq.trans (show _ = lcutGammaFunctor.map (X := (AsSmall.down.obj t, 0))
      (Y := (AsSmall.down.obj t, 1)) (𝟙 _, homOfLE (by decide : (0 : Fin 2) ≤ 1)) from rfl) ?_
    simp only [lcutGammaFunctor, Functor.uncurry_obj_map, CategoryTheory.Functor.map_id]
    rfl

variable {r}

/-- Over `([n], 0) ⟶ ([n], 1)` the edges that are coCartesian over `N(Δᵒᵖ)` are the inert ones. -/
theorem isCoCartesianEdge_totalMap_iff (hr : IsFibrationOfOperads lmProj r) {e : (total r) _⦋1⦌}
    {y : (nerve (AsSmall.{u} SimplexCategoryᵒᵖ)) _⦋0⦌}
    (he : (pullback.snd r lcutGammaNerve.{u}).app _ e = intervalTimesDeltaOp.app (op ⦋1⦌)
      (stdSimplex.objEquiv.symm (𝟙 _), (nerve (AsSmall.{u} SimplexCategoryᵒᵖ)).σ 0 y)) :
    IsCoCartesianEdge (totalMap r) e ↔
      IsInertOver (r ≫ lmProj) ((pullback.fst r lcutGammaNerve.{u}).app _ e) := by
  obtain ⟨a, b, f, hf, hfe⟩ := exists_inert_edge y
  have sq := IsPullback.of_hasPullback r lcutGammaNerve.{u}
  have hir : InnerFibration r := ⟨hr.1.1⟩
  have hrf : r.app _ ((pullback.fst r lcutGammaNerve.{u}).app _ e) = lmEdge f :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) e).trans
      ((congrArg (lcutGammaNerve.{u}.app (op ⦋1⦌)) he).trans hfe)
  constructor
  · intro h
    obtain ⟨e', he'₁, he'₂, he'₃⟩ := exists_lift_of_inert hr f hf
      (O.δ 1 ((pullback.fst r lcutGammaNerve.{u}).app _ e))
      ((δ_naturality_apply r 1 _).trans ((congrArg (lmNerve.{u}.δ 1) hrf).trans
        (ULift.ext _ _ (ComposableArrows.ext₀ rfl))))
    have h' := isCoCartesianEdge_app_of_lift hir sq
      (h.of_comp (Straightening.innerFibration_of_isPullback sq hir)
        (he ▸ isCoCartesianEdge_shiftMap y)) he'₃ he'₁ (by rw [he'₂, he, hfe])
    refine ⟨?_, (isCocartesianEdge_iff _ _).2 (h'.comp_of_app (hrf ▸ (isCocartesianEdge_iff _ _).1
      (isCocartesianEdge_uliftFunctor_nerveMap (LM.toAss ⋙ Ass.toFinPointed) f
        (LM.isCoCartesian_of_inert _ hf))))⟩
    rw [NatTrans.comp_app_apply, hrf]
    exact hf
  · exact fun h => IsCoCartesianEdge.comp_of_app (IsCoCartesianEdge.of_isPullback sq
      ((isCocartesianEdge_iff _ _).1 (isCocartesianEdge_of_comp_uliftFunctor_nerveMap r
        (LM.toAss ⋙ Ass.toFinPointed) f (LM.isCoCartesian_of_inert _ hf) hrf h.2)))
      (he ▸ isCoCartesianEdge_shiftMap y)

/-- The two ways to take the edge of a vertex of `Fun(Δ[1], X)` agree. -/
theorem edgeOfArrowVertex_eq {X : SSet.{u}} (v : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌) :
    edgeOfArrowVertex v = ihomEdge v := by
  rw [edgeOfArrowVertex, MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc,
    SSet.yonedaEquiv_symm_zero, comp_const]
  rfl

/-! ### From inert edges to objects of the pullback -/

variable (r)

/-- The map that sends an object of `M^⊛` to its inert edge of `O`. -/
def arrowPart : (lmNaturalInert r : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj O :=
  (lmNaturalInert r).ι ≫ pullback.fst _ _

/-- The map of `M^⊛` to `N(Δᵒᵖ)`. -/
def basePart : (lmNaturalInert r : SSet.{u}) ⟶ nerve (AsSmall.{u} SimplexCategoryᵒᵖ) :=
  (lmNaturalInert r).ι ≫ lmNaturalProj r

theorem arrowPart_map : arrowPart r ≫ (ihom (Δ[1] : SSet.{u})).map r =
    basePart r ≫ curry (intervalTimesDeltaOp ≫ lcutGammaNerve.{u}) := by
  rw [arrowPart, basePart, Category.assoc, pullback.condition, Category.assoc, lmNaturalProj]

/-- The inert edges of the objects of `M^⊛`, in the part of `O` over `N(Δᵒᵖ × [1])`. -/
def toTotal : (Δ[1] : SSet.{u}) ⊗ (lmNaturalInert r : SSet.{u}) ⟶ total r :=
  pullback.lift (uncurry (arrowPart r)) ((Δ[1] : SSet.{u}) ◁ basePart r ≫ intervalTimesDeltaOp) (by
    rw [← MonoidalClosed.uncurry_natural_right, arrowPart_map, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry, Category.assoc])

/-- The map of `M^⊛` to the monoidal infinity-category of `r`. -/
def toAlgebraPart : (lmNaturalInert r : SSet.{u}) ⟶ algebraPart r :=
  pullback.lift (arrowPart r ≫ arrowEnd O 1) (basePart r) (by
    rw [Category.assoc, ← map_arrowEnd, ← Category.assoc, arrowPart_map, Category.assoc,
      curry_arrowEnd, ← Category.assoc (lift _ _), intervalTimesDeltaOp_end])

theorem toTotal_totalMap : toTotal r ≫ totalMap r =
    uncurry ((basePart r ≫ markMap) ≫ NDelta.markedArrow) := by
  rw [totalMap, toTotal, pullback.lift_snd_assoc, Category.assoc, intervalTimesDeltaOp_shiftMap,
    ← MonoidalClosed.uncurry_natural_left, Category.assoc]

theorem curry_toTotal_arrowEnd :
    curry (toTotal r) ≫ arrowEnd _ 1 = toAlgebraPart r ≫ algebraInclusion r := by
  rw [curry_arrowEnd]
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, toTotal, pullback.lift_fst, InfinityCat.lift_const_uncurry, Category.assoc,
      algebraInclusion, pullback.lift_fst, toAlgebraPart, pullback.lift_fst]
  · rw [Category.assoc, toTotal, pullback.lift_snd, Category.assoc, algebraInclusion,
      pullback.lift_snd, toAlgebraPart, pullback.lift_snd_assoc, ← intervalTimesDeltaOp_end,
      ← Category.assoc, lift_whiskerLeft, Category.id_comp, ← Category.assoc (basePart r),
      comp_lift, comp_const, Category.comp_id]

variable {r} in
theorem range_curry_toTotal (hr : IsFibrationOfOperads lmProj r) :
    Subcomplex.range (curry (toTotal r)) ≤ selfTensored (totalMap r) := by
  refine selfTensored.range_le _ ?_ fun x => ?_
  · rw [← MonoidalClosed.curry_natural_right, toTotal_totalMap, MonoidalClosed.curry_uncurry,
      ← Category.assoc _ (arrowEnd _ 1), curry_toTotal_arrowEnd, Category.assoc (toAlgebraPart r),
      algebraInclusion_totalMap, toAlgebraPart, pullback.lift_snd_assoc]
  · rw [ihomEdge_app, MonoidalClosed.uncurry_curry]
    refine (isCoCartesianEdge_totalMap_iff hr (y := (basePart r).app _ x) ?_).2 ?_
    · rw [← SSet.yonedaEquiv_comp, Category.assoc, toTotal, pullback.lift_snd, ← Category.assoc,
        lift_whiskerLeft, const_comp, SSet.yonedaEquiv_comp, yonedaEquiv_lift_id_const]
    · rw [← SSet.yonedaEquiv_comp, Category.assoc, toTotal, pullback.lift_fst, ← ihomEdge_app,
        ← edgeOfArrowVertex_eq]
      exact (vertex_mem_fullSubcomplex_iff_pred _ _).1 x.2

end FurtherTheory.WeakEnrichment
