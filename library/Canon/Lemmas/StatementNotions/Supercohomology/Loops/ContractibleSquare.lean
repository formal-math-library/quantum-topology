import Canon.Lemmas.FusionFieldTheory.FixedPoints.MapFibration
import Canon.Lemmas.FusionFieldTheory.FixedPoints.MapPullback
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.SquareAutomorphisms
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Kan.HoPullback
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Kan.SuperspaceReplacement
import Canon.Lemmas.SSet.HomSpaceNerve
import Canon.Lemmas.StatementNotions.Supercohomology.ReducedPairs

/-!
# Maps to a fibre product of contractible superspaces

Let `F` be the homotopy fibre product of contractible superspaces `D` and `Z` over `W`.  The classes
of maps of superspaces from `X` to `F` are the classes of loops of maps from `X` to `W`.  A point of
`F` gives a point of `W` that `Bℤ/2` fixes up to homotopy only.  But `W` is equivalent to a Kan
complex with a strictly fixed vertex in the component of this point.  So the loops can be taken at
the constant maps to this vertex.

## Main results

* `StatementNotions.isWeakEquivalence_lift_mapSpacePost`: maps to a fibre product along a fibration.
* `StatementNotions.exists_fixedVertex`: the fixed vertex.
* `StatementNotions.exists_equiv_aut_constMap`: the classes of maps to `F` are classes of loops at
  constant maps, naturally in `X`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherFusion HomotopicalAlgebra FusionFieldTheory FurtherProofs
open FurtherProofs.MultifusionClassification (mapSpaceComp)
open scoped SSet.modelCategoryQuillen

namespace StatementNotions

section Square

variable {F D Z W : Superspace.{u}} [SSet.KanComplex F.X] [SSet.KanComplex D.X]
  [SSet.KanComplex Z.X] [SSet.KanComplex W.X] {f : F ⟶ D} {g : F ⟶ Z} {p : D ⟶ W} {z : Z ⟶ W}

/-- A square of superspaces gives squares of spaces of maps. -/
theorem mapSpacePost_square (h : f ≫ p = g ≫ z) (X : Superspace.{u}) :
    Superspace.mapSpacePost X f ≫ Superspace.mapSpacePost X p =
      Superspace.mapSpacePost X g ≫ Superspace.mapSpacePost X z :=
  congrArg (Superspace.mapSpacePost X) h

/-- The space of maps to a fibre product along a fibration is the homotopy fibre product. -/
theorem isWeakEquivalence_lift_mapSpacePost [Fibration p.hom] (h : f ≫ p = g ≫ z)
    (h' : IsPullback f.hom g.hom p.hom z.hom) (X : Superspace.{u}) :
    IsWeakEquivalence (hoPullback.lift (mapSpacePost_square h X)) := by
  let _ := tensorModObj BZTwo.{u}.X (homotopyFixedPoints.universalSpace BZTwo.{u}.X) X.X
  have : Fibration (Superspace.mapSpacePost X p) :=
    fibration_equivariantPostcomp (isLevelwiseFree_universalSpace_tensor X) p.hom
  have hX : IsPullback (Superspace.mapSpacePost X f) (Superspace.mapSpacePost X g)
      (Superspace.mapSpacePost X p) (Superspace.mapSpacePost X z) :=
    isPullback_equivariantPostcomp h'
  exact isWeakEquivalence_hoPullback_lift_of_fibration_fst hX

/-- A weak equivalence of bases keeps homotopy fibre products of spaces of maps. -/
theorem isWeakEquivalence_lift_comp {V : Superspace.{u}} [SSet.KanComplex V.X] {w : W ⟶ V}
    (hw : IsEquivariantWeakEquivalence w) (h : f ≫ p = g ≫ z) {X : Superspace.{u}}
    (hX : IsWeakEquivalence (hoPullback.lift (mapSpacePost_square h X)))
    (h' : f ≫ p ≫ w = g ≫ z ≫ w) :
    IsWeakEquivalence (hoPullback.lift (mapSpacePost_square h' X)) := by
  have hp : Superspace.mapSpacePost X p ≫ Superspace.mapSpacePost X w =
    𝟙 _ ≫ Superspace.mapSpacePost X (p ≫ w) := rfl
  have hz : Superspace.mapSpacePost X z ≫ Superspace.mapSpacePost X w =
    𝟙 _ ≫ Superspace.mapSpacePost X (z ≫ w) := rfl
  have e : hoPullback.lift (mapSpacePost_square h X) ≫ hoPullback.map _ _ _ hp hz =
      hoPullback.lift (mapSpacePost_square h' X) :=
    (hoPullback.lift_map _ _ _ _ hp hz).trans
      (hoPullback.lift_congr _ (Category.comp_id _) (Category.comp_id _))
  have := kanComplex_mapSpace X (Y := V)
  have := kanComplex_mapSpace X (Y := D)
  have := kanComplex_mapSpace X (Y := Z)
  have := kanComplex_mapSpace X (Y := W)
  rw [← e]
  exact hX.comp (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _)
    (isWeakEquivalence_id _) (isWeakEquivalence_mapSpacePost X w hw) _ _)

end Square

/-- A simplicial set with one simplex in every degree is a point. -/
theorem isIso_toUnit_of_subsingleton {X : SSet.{u}} [∀ n, Subsingleton (X.obj n)] (x : X _⦋0⦌) :
    IsIso (toUnit X) :=
  ⟨SSet.const x, by ext; exact Subsingleton.elim _ _, toUnit_unique _ _⟩

instance : IsIso (toUnit (Superspace.lift.obj (classifyingSuperspace .point)).X) :=
  isIso_toUnit_of_subsingleton ⟨(Functor.const _).obj (SingleObj.star _)⟩

variable {F D Z W : Superspace.{1}}

/-- A contractible superspace is weakly equivalent to the point. -/
theorem isEquivariantWeakEquivalence_collapse_of (hD : IsWeakEquivalence (toUnit D.X)) :
    IsEquivariantWeakEquivalence (collapse D) := by
  refine .of_comp_right (isWeakEquivalence_of_isIso (toUnit _)) ?_
  rwa [toUnit_unique ((collapse D).hom ≫ toUnit _) (toUnit D.X)]

variable [SSet.KanComplex D.X] [SSet.KanComplex Z.X]

/-- The maps to a contractible superspace form a contractible space. -/
theorem isWeakEquivalence_toUnit_mapSpace (hD : IsWeakEquivalence (toUnit D.X))
    (X : Superspace.{1}) : IsWeakEquivalence (toUnit (Superspace.mapSpace X D)) := by
  have : SSet.KanComplex (Superspace.lift.obj (classifyingSuperspace .point)).X :=
    kanComplex_of_isIso (toUnit _)
  refine (isWeakEquivalence_toUnit_iff (isWeakEquivalence_mapSpacePost X (collapse D)
    (isEquivariantWeakEquivalence_collapse_of hD))).2 ?_
  have (n : SimplexCategoryᵒᵖ) : Subsingleton ((Superspace.mapSpace X
      (Superspace.lift.obj (classifyingSuperspace .point))).obj n) := ⟨fun a b =>
    Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun t => by
      ext
      exact Subsingleton.elim _ _))⟩
  have := isIso_toUnit_of_subsingleton (Superspace.toMapSpace (collapse X))
  exact isWeakEquivalence_of_isIso _

/-- **A fixed vertex.**  Let `Z` be contractible.  Then `W` is equivalent to a Kan complex with a
fixed vertex in the component of the image of `Z`. -/
theorem exists_fixedVertex (hZ : IsWeakEquivalence (toUnit Z.X)) (z : Z ⟶ W) :
    ∃ (V : Superspace.{1}) (_ : SSet.KanComplex V.X) (w : W ⟶ V)
      (o : Superspace.lift.obj (classifyingSuperspace .point) ⟶ V),
      IsEquivariantWeakEquivalence w ∧ ∀ c, SSet.π₀.mk (Superspace.toMapSpace o) =
        SSet.π₀.mk ((Superspace.mapSpacePost _ (z ≫ w)).app _ c) := by
  obtain ⟨B, V, _, hV, v, w, r, -, hw, h⟩ := exists_kanReplacement_span (collapse Z) z
    (isEquivariantWeakEquivalence_collapse_of hZ)
  refine ⟨V, hV, w, v ≫ r, hw, fun c => ?_⟩
  let s := CartesianMonoidalCategory.lift (𝟙 (Superspace.mapSpace Z V)) (SSet.const c) ≫
    mapSpaceComp _
  have hs (m) : s.app _ m = (mapSpaceComp _).app _ (m, c) :=
    congrArg (fun c => (mapSpaceComp _).app _ (m, c)) (SSet.const_app_vertex c m)
  have h' := congrArg (SSet.mapπ₀ s) h
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, hs, hs] at h'
  refine .trans (congrArg _ ?_) h'
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun t => ?_))
  ext x
  exact congrArg ((v ≫ r).hom.app _) (Subsingleton.elim _ _)

variable [SSet.KanComplex F.X] [SSet.KanComplex W.X] {f : F ⟶ D} {g : F ⟶ Z} {p : D ⟶ W}
  {z : Z ⟶ W}

/-- **The classes of maps to the homotopy fibre product of contractible superspaces are loops** at
the constant maps to a fixed vertex, naturally in the source. -/
theorem exists_equiv_aut_constMap (h : f ≫ p = g ≫ z)
    (hX : ∀ X, IsWeakEquivalence (hoPullback.lift (mapSpacePost_square h X)))
    (hD : IsWeakEquivalence (toUnit D.X)) (hZ : IsWeakEquivalence (toUnit Z.X))
    (x : (Superspace.mapSpace (Superspace.lift.obj (classifyingSuperspace .point)) F) _⦋0⦌) :
    ∃ (V : Superspace.{1}) (_ : SSet.KanComplex V.X)
      (o : Superspace.lift.obj (classifyingSuperspace .point) ⟶ V)
      (e : ∀ X, SSet.π₀ (Superspace.mapSpace X F) ≃ Aut (constMap o X)),
      ∀ {X Y : Superspace.{1}} (φ : X ⟶ Y) (a : SSet.π₀ (Superspace.mapSpace Y F)),
        e X (SSet.mapπ₀ (Superspace.mapSpacePre φ F) a) =
          (mapCatPre φ V).mapAut (constMap o Y) (e Y a) := by
  obtain ⟨V, _, w, o, hw, ho⟩ := exists_fixedVertex hZ z
  have h' : f ≫ p ≫ w = g ≫ z ≫ w := by rw [← Category.assoc, h, Category.assoc]
  have := kanComplex_mapSpace (Superspace.lift.obj (classifyingSuperspace .point)) (Y := V)
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq _ (ho ((Superspace.mapSpacePost _ g).app _ x))
  let x' : Δ[0] ⟶ Superspace.mapSpace (Superspace.lift.obj (classifyingSuperspace .point)) F :=
    SSet.yonedaEquiv.symm x
  have hx : (Superspace.mapSpacePost _ (z ≫ w)).app _ ((Superspace.mapSpacePost _ g).app _ x) =
      SSet.yonedaEquiv (x' ≫ Superspace.mapSpacePost _ f ≫ Superspace.mapSpacePost _ (p ≫ w)) := by
    rw [← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact (congrArg (fun m => m.app _ x) (mapSpacePost_square h' _)).symm
  let k (X : Superspace.{1}) : SSet.Edge (Superspace.toMapSpace (collapse X ≫ o))
      (SSet.yonedaEquiv ((x' ≫ Superspace.mapSpacePre (collapse X) F) ≫
        Superspace.mapSpacePost X f ≫ Superspace.mapSpacePost X (p ≫ w))) :=
    (γ.ofEq rfl hx).map (Superspace.mapSpacePre (collapse X) V)
  have h₁ (X) := kanComplex_mapSpace X (Y := V)
  have h₂ (X) := kanComplex_mapSpace X (Y := D)
  have h₃ (X) := kanComplex_mapSpace X (Y := Z)
  refine ⟨V, inferInstance, o, fun X => squareAutEquiv (mapSpacePost_square h' X)
    (isWeakEquivalence_lift_comp hw h (hX X) h') (isWeakEquivalence_toUnit_mapSpace hD X)
    (isWeakEquivalence_toUnit_mapSpace hZ X) (x' ≫ Superspace.mapSpacePre (collapse X) F) (k X),
    fun {X Y} φ a => ?_⟩
  have hx' : (x' ≫ Superspace.mapSpacePre (collapse Y) F) ≫ Superspace.mapSpacePre φ F =
      x' ≫ Superspace.mapSpacePre (collapse X) F := Category.assoc _ _ _
  have hk : (k X).edge = (Superspace.mapSpacePre φ V).app _ (k Y).edge := rfl
  have hf : Superspace.mapSpacePre φ F ≫ Superspace.mapSpacePost X f =
    Superspace.mapSpacePost Y f ≫ Superspace.mapSpacePre φ D := rfl
  have hg : Superspace.mapSpacePre φ F ≫ Superspace.mapSpacePost X g =
    Superspace.mapSpacePost Y g ≫ Superspace.mapSpacePre φ Z := rfl
  have hp : Superspace.mapSpacePost Y (p ≫ w) ≫ Superspace.mapSpacePre φ V =
    Superspace.mapSpacePre φ D ≫ Superspace.mapSpacePost X (p ≫ w) := rfl
  have hz : Superspace.mapSpacePost Y (z ≫ w) ≫ Superspace.mapSpacePre φ V =
    Superspace.mapSpacePre φ Z ≫ Superspace.mapSpacePost X (z ≫ w) := rfl
  exact squareAutEquiv_map (mapSpacePost_square h' Y) _ _ _ _ (k Y) (mapSpacePost_square h' X) _ _ _
    hf hg hp hz hx' (γ' := k X) hk a

end StatementNotions
