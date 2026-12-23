import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Descent.OpenValues
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.MappingSimplexColimit

/-!
# Colimits over a diagram of open subsets

If at each open subset the values over its discs form a colimit, then the values at a diagram of
open subsets of `U` have the value at `U` as colimit exactly when the values at the discs lying in
its members do: colimits of colimits are colimits.

## Main definitions

* `Canon.DiscsAndOpens.discsCylinder`

## Main results

* `Canon.DiscsAndOpens.isColimitCylinder_openValues_iff`

See more: Lurie, *Higher topos theory*, Section 4.2.3.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial TopologicalSpace
open CartesianMonoidalCategory (fst snd)

universe u

namespace Canon

/-- The cocone at an open subset of topological chiral homology is a colimit. -/
theorem DiscAlgebra.IsChiralHomologyExtension.isColimitCocone_openCocone {n : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : SymmetricMonoidalQuasicategory.{u}} {M : FramedSubmanifold n E} {A : DiscAlgebra n S}
    {H : NerveSection (DiscsAndOpens.toGamma M).toNerve S.diagram}
    (hH : A.IsChiralHomologyExtension M H) (U : Opens M.carrier) :
    SSet.IsColimitCocone_o (A.openCocone H hH.restrict U) := by
  obtain ⟨η, hη, hapex, hleg⟩ := hH.colimit U
  have e : η = A.openCocone H hH.restrict U := by
    refine SSet.CoconeSimplex.ext hapex
      (NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_))
    obtain ⟨⟨⟨σ⟩, w⟩, t⟩ := p
    refine Eq.trans ?_ (hleg σ (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv t)) w)
    refine congrArg (η.hom.app m) (Prod.ext rfl ?_)
    exact ((congrArg SSet.stdSimplex.objEquiv.symm (Equiv.apply_symm_apply
      SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.objEquiv t))).trans
        (Equiv.symm_apply_apply _ t)).symm
  exact e ▸ hη

namespace DiscsAndOpens

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : FramedSubmanifold n E} {S : SymmetricMonoidalQuasicategory.{u}}
  (H : NerveSection (toGamma M).toNerve S.diagram)

/-- The value of a section at an open subset. -/
noncomputable abbrev openValue (U : Opens M.carrier) : S.underlying _⦋0⦌ :=
  H.app (m := op ⦋0⦌) ((ofOpens M).ofNerve.app _ (ComposableArrows.mk₀ (OpenTuple.one U)))

/-- The values over the discs in an open subset, ending at that at the open subset. -/
noncomputable def discsCylinder (U : Opens M.carrier) :
    SSet.uliftFunctor.{u, 0}.obj (discsOver (M.restrictOpen U)) ⊗ Δ[1] ⟶ S.underlying where
  app _ := ↾fun p ↦ pushedValue H (coneSimplex M U p.1.down
    (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv p.2)))
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun p ↦
    DiscAlgebra.pushedValue_coneSimplex_map g p.1.down
      (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv p.2))

theorem ι₁_discsCylinder (U : Opens M.carrier) :
    SSet.ι₁ ≫ discsCylinder H U = SSet.const (openValue H U) := by
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)
  show pushedValue H (coneSimplex M U p.down _) = _
  rw [DiscAlgebra.pushedValue_coneSimplex_one p.down _ fun _ ↦ one_ne_zero]
  rfl

/-- The values over the discs are a colimit if the cocone at the open subset is one. -/
theorem isColimitCylinder_discsCylinder {A : DiscAlgebra n S}
    (hr : ∀ {m : SimplexCategoryᵒᵖ} (σ : (LittleDiscs.nerve n).obj m),
      H.app ((inclDiscs M).app m σ) = A.toSection.app σ)
    {U : Opens M.carrier} (hc : SSet.IsColimitCocone_o (A.openCocone H hr U)) :
    SSet.IsColimitCylinder (discsCylinder H U) (openValue H U) := by
  have h₀ : SSet.ι₀ ≫ discsCylinder H U = A.discsDiagram (M.restrictOpen U) := by
    refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)
    exact DiscAlgebra.pushedValue_coneSimplex_zero hr p.down _ fun _ ↦ rfl
  let L : SSet.Homotopy (A.discsDiagram (M.restrictOpen U)) (SSet.const (openValue H U)) :=
    { h := discsCylinder H U
      rel := by ext _ ⟨⟨_, h⟩, _⟩; exact h.elim
      h₀ := h₀
      h₁ := ι₁_discsCylinder H U }
  refine ⟨_, L, rfl, ?_⟩
  have e : SSet.coconeSpace_o.ofHomotopy L = A.openCocone H hr U := SSet.CoconeSimplex.ext rfl rfl
  rw [e]
  exact hc

variable {J : Type} [SmallCategory J] (W : J ⥤ Opens M.carrier) {U : Opens M.carrier}
  (hW : ∀ j, W.obj j ≤ U)

theorem openValues_app {m : SimplexCategoryᵒᵖ} (t : (CategoryTheory.nerve J).obj m)
    (e : (Δ[1] : SSet.{u}).obj m) :
    (openValues W hW H).app m (⟨t⟩, e) = pushedValue H ((ofOpens M).ofNerve.app m
      (Functor.prod' (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv e)).toFunctor t ⋙
        oneOpens (coneOpens W hW))) :=
  rfl

theorem ι₁_openValues : SSet.ι₁ ≫ openValues W hW H = SSet.const (openValue H U) := by
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun t ↦ ?_)
  refine (openValues_app H W hW t.down _).trans ?_
  let c : (CategoryTheory.nerve (OpenTuple M.carrier)).obj (op ⦋0⦌) :=
    ComposableArrows.mk₀ (OpenTuple.one U)
  let g : op ⦋0⦌ ⟶ m := (SimplexCategory.const m.unop ⦋0⦌ 0).op
  have e : (ofOpens M).ofNerve.app m ((CategoryTheory.nerve (OpenTuple M.carrier)).map g c) =
      (nerve M).map g (openVertex M U) :=
    NatTrans.naturality_apply (ofOpens M).ofNerve g c
  refine (congrArg (pushedValue H) (Eq.trans (congrArg ((ofOpens M).ofNerve.app m) ?_) e)).trans ?_
  · exact CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq (Subtype.ext rfl)
  refine (pushedValue_map H g _ fun {i j} h a ↦ ?_).trans
    (congrArg (S.underlying.map g) (pushedValue_one H U))
  obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
  rw [Subsingleton.elim h (𝟙 i), CategoryTheory.Functor.map_id]
  exact Option.some_ne_none a

theorem ι₀_openValues_app (t : (SSet.uliftFunctor.{u, 0}.obj (CategoryTheory.nerve J)) _⦋0⦌) :
    (SSet.ι₀ ≫ openValues W hW H).app _ t = openValue H (W.obj (t.down.obj 0)) :=
  by
    refine (openValues_app H W hW t.down _).trans (Eq.trans ?_ (pushedValue_one H _))
    refine congrArg (fun c ↦ pushedValue H ((ofOpens M).ofNerve.app (op ⦋0⦌) c)) ?_
    exact ComposableArrows.ext₀ rfl

/-- A point over an edge of the triangle at the universe of the nerve. -/
noncomputable def lowerEdgePoint {m : SimplexCategoryᵒᵖ}
    (q : ((landedSimplex.{u} W hW : SSet.{u}) ⊗ Δ[1]).obj m) :
    ((SSet.mappingSimplex (coherentNerve.landingFamily
      (fun t : (CategoryTheory.nerve J) _⦋0⦌ ↦ openPart (hW (t.obj 0))) (discsToSlice M U)) :
        SSet.{0}) ⊗ Δ[1]).obj m :=
  (⟨(q.1.1.1.down, q.1.1.2.down), fun i ↦ q.1.2 i⟩,
    SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv q.2))

/-- The last face of the triangle carries the values at the members. -/
theorem δ_zero_openTriangle :
    (landedSimplex.{u} W hW : SSet.{u}) ◁ SSet.stdSimplex.δ 0 ≫ openTriangle W hW H =
      ((landedSimplex.{u} W hW).ι ≫ fst _ _) ▷ Δ[1] ≫ openValues W hW H := by
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun q ↦ ?_)
  obtain ⟨x, e⟩ := q
  show pushedValue H (triangleSimplex W hW (x, (SSet.stdSimplex.δ 0).app m e)) =
    (openValues W hW H).app m (⟨x.1.1.down⟩, e)
  rw [openValues_app]
  refine congrArg (pushedValue H) ?_
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (coherentNerve.δ_zero_triangle
    (j := discsToSlice M U) (isPartFamily_openPart W hW)) m)
    (lowerEdgePoint W hW (x, e))
  exact h.trans (partCylinder_openPart W hW x.1.1.down (SSet.stdSimplex.objEquiv e))

/-- The long face of the triangle carries the values over the discs. -/
theorem δ_one_openTriangle :
    (landedSimplex.{u} W hW : SSet.{u}) ◁ SSet.stdSimplex.δ 1 ≫ openTriangle W hW H =
      ((landedSimplex.{u} W hW).ι ≫ snd _ _) ▷ Δ[1] ≫ discsCylinder H U := by
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun q ↦ ?_)
  obtain ⟨x, e⟩ := q
  show pushedValue H (triangleSimplex W hW (x, (SSet.stdSimplex.δ 1).app m e)) =
    pushedValue H (coneSimplex M U x.1.2.down
      (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv e)))
  refine congrArg (pushedValue H) ?_
  rw [coneSimplex_eq_toConst]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (coherentNerve.δ_one_triangle
    (j := discsToSlice M U) (isPartFamily_openPart W hW)) m)
    (lowerEdgePoint W hW (x, e))

/-- The discs lying in one member, at the universe of the nerve. -/
noncomputable def lowerDiscs
    (t : (SSet.uliftFunctor.{u, 0}.obj (CategoryTheory.nerve J)) _⦋0⦌) :
    (landedFamily W hW t : SSet.{u}) ⟶
      SSet.uliftFunctor.{u, 0}.obj (landedDiscs (hW (t.down.obj 0)) : SSet.{0}) where
  app m := ↾fun x ↦ (⟨⟨x.1.down, x.2⟩⟩ :
    (SSet.uliftFunctor.{u, 0}.obj (landedDiscs (hW (t.down.obj 0)) : SSet.{0})).obj m)

instance (t : (SSet.uliftFunctor.{u, 0}.obj (CategoryTheory.nerve J)) _⦋0⦌) :
    IsIso (lowerDiscs W hW t) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro m
  rw [isIso_iff_bijective]
  refine ⟨fun x y h ↦ ?_, fun y ↦ ⟨⟨⟨y.down.1⟩, y.down.2⟩, rfl⟩⟩
  exact Subtype.ext (ULift.ext _ _ (congrArg (fun z ↦ z.down.1) h))

/-- The discs lying in one member, as the discs in it. -/
noncomputable def toMemberDiscs
    (t : (SSet.uliftFunctor.{u, 0}.obj (CategoryTheory.nerve J)) _⦋0⦌) :
    (landedFamily W hW t : SSet.{u}) ⟶
      SSet.uliftFunctor.{u, 0}.obj (discsOver (M.restrictOpen (W.obj (t.down.obj 0)))) :=
  lowerDiscs W hW t ≫ SSet.uliftFunctor.{u, 0}.map (landedIso (hW (t.down.obj 0))).hom

instance (t : (SSet.uliftFunctor.{u, 0}.obj (CategoryTheory.nerve J)) _⦋0⦌) :
    IsIso (toMemberDiscs W hW t) := by
  unfold toMemberDiscs
  infer_instance

/-- Over one member the triangle runs through the discs in it. -/
theorem triangle_fibre (t : (CategoryTheory.nerve J) _⦋0⦌) {m : SimplexCategoryᵒᵖ}
    (x : (landedDiscs (hW (t.obj 0)) : SSet.{0}).obj m) (e : (Δ[1] : SSet.{0}).obj m) :
    (coherentNerve.triangle (j := discsToSlice M U) (isPartFamily_openPart W hW)).app m
        ((SSet.mappingSimplex.fibre (coherentNerve.landingFamily
          (fun t : (CategoryTheory.nerve J) _⦋0⦌ ↦ openPart (hW (t.obj 0)))
            (discsToSlice M U)) t).app m x, (SSet.stdSimplex.δ 2).app m e) =
      coneSimplex M (W.obj (t.obj 0)) ((landedIso (hW (t.obj 0))).hom.app m x) e := by
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (coherentNerve.fibre_δ_two_triangle
    (j := discsToSlice M U) (isPartFamily_openPart W hW) t (landedIncl (hW (t.obj 0))) rfl) m)
    ((x, e) : ((landedDiscs (hW (t.obj 0)) : SSet.{0}) ⊗ Δ[1]).obj m)
  have h₂ : ((discsToSlice M (W.obj (t.obj 0))).app m
      ((landedIso (hW (t.obj 0))).hom.app m x)).1 =
        ((landedToSlice (hW (t.obj 0))).app m x).1 := by
    rw [← landedIso_hom_discsToSlice, NatTrans.comp_app]
    rfl
  rw [coneSimplex_eq_toConst]
  refine h₁.trans ?_
  show (nerve M).map (SSet.overVertex.collapseMap m.unop (SSet.stdSimplex.objEquiv e)).op
      ((coherentNerve.toPart (openPart (hW (t.obj 0)))).app m
        ((landedIncl (hW (t.obj 0))).app m x)).1 =
    (nerve M).map (SSet.overVertex.collapseMap m.unop (SSet.stdSimplex.objEquiv e)).op
      ((discsToSlice M (W.obj (t.obj 0))).app m ((landedIso (hW (t.obj 0))).hom.app m x)).1
  rw [h₂]
  rfl

/-- Over one member the first face of the triangle is the cylinder over the discs in it. -/
theorem fibre_δ_two_openTriangle
    (t : (SSet.uliftFunctor.{u, 0}.obj (CategoryTheory.nerve J)) _⦋0⦌) :
    SSet.mappingSimplex.fibre (landedFamily W hW) t ▷ Δ[1] ≫
        _ ◁ SSet.stdSimplex.δ 2 ≫ openTriangle W hW H =
      toMemberDiscs W hW t ▷ Δ[1] ≫ discsCylinder H (W.obj (t.down.obj 0)) := by
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun q ↦ ?_)
  obtain ⟨x, e⟩ := q
  have h := triangle_fibre W hW t.down
    (⟨x.1.down, x.2⟩ : (landedDiscs (hW (t.down.obj 0)) : SSet.{0}).obj m)
    (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv e))
  have h' : triangleSimplex W hW ((SSet.mappingSimplex.fibre (landedFamily W hW) t).app m x,
      (SSet.stdSimplex.δ 2).app m e) = coneSimplex M (W.obj (t.down.obj 0))
        ((landedIso (hW (t.down.obj 0))).hom.app m ⟨x.1.down, x.2⟩)
          (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv e)) := by
    unfold triangleSimplex
    rw [← h]
    exact congrArg _ (Prod.ext (Subtype.ext (Prod.ext rfl rfl)) rfl)
  exact congrArg (pushedValue H) h'

/-- If the values over the discs of each open subset form a colimit, the values at a diagram of
open subsets of `U` have that at `U` as colimit exactly when those over the discs lying in its
members do. -/
theorem isColimitCylinder_openValues_iff
    (hc : ∀ V, SSet.IsColimitCylinder (discsCylinder H V) (openValue H V)) :
    SSet.IsColimitCylinder (openValues W hW H) (openValue H U) ↔
      SSet.IsColimitCylinder
        (((landedSimplex.{u} W hW).ι ≫ snd _ _) ▷ Δ[1] ≫ discsCylinder H U) (openValue H U) := by
  rw [← δ_one_openTriangle H W hW]
  have := S.isQuasicategory (SegalGamma.mk 1)
  refine SSet.isColimitCylinder_mappingSimplex_iff (landedFamily_le W hW) _ (fun t ↦ ?_) _ rfl
    (ι₁_openValues H W hW) (openTriangle W hW H) rfl (δ_zero_openTriangle H W hW)
  rw [fibre_δ_two_openTriangle, ι₀_openValues_app]
  exact (SSet.IsColimitCylinder.precomp_iff_rightAnodyne (ι₁_discsCylinder H _)
    (toMemberDiscs W hW t) (SSet.rightAnodyne.of_isIso _)).2 (hc _)

end DiscsAndOpens

end Canon
