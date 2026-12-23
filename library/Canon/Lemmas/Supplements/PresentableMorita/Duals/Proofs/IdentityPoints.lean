import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.FamilyValues
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.LiftsAlong
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.PointLifts

/-!
# The points of the identity of an algebra

The points of the identity bimodule of an algebra are the objects of the infinity-category of its
points, which has a tensor product.  A point whose object has duals has a right adjoint, as a
bimodule with a point.

## Main definitions and results

* `Supplements.lastLine n`: the shapes `(1, …, 1, k)` over `(1, …, 1, 0)`.
* `Supplements.PointedMorita.exists_pointLifts`
* `Supplements.PointedMorita.exists_pointValues`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open HigherCat HigherCat.Bridge InfinityCat InfinityCat.Rectification FurtherTheory
open AdditionalLemmas.InfinityTwo (homValue_ext)
open CobordismLurie.AnyUniverse (cellsFunctor)

noncomputable section

namespace Supplements

variable {n : ℕ}

/-- The shapes `(1, …, 1, k)` over `(1, …, 1, 0)`. -/
def lastLine (n : ℕ) :
    SimplexCategoryᵒᵖ ⥤ (Over (DeltaN.of.{u} ((lastShape n).obj ⦋0⦌)))ᵒᵖ :=
  ((lastShape n ⋙ DeltaN.lift.{u} n).toOver _ (fun k => (DeltaN.lift.{u} n).map
    ((lastShape n).map (SimplexCategory.const k ⦋0⦌ 0))) fun {k l} f => by
      refine ((DeltaN.lift.{u} n).map_comp _ _).symm.trans (congrArg (DeltaN.lift.{u} n).map
        (((lastShape n).map_comp _ _).symm.trans (congrArg (lastShape n).map ?_)))
      exact SimplexCategory.isTerminalZero.hom_ext _ _).op

/-- The value of a composite. -/
theorem app_eq_of_eq_comp {X Y Z : SSet.{u}} {d : X ⟶ Z} {g : X ⟶ Y} {c : Y ⟶ Z} (h : d = g ≫ c)
    (x : X _⦋0⦌) : d.app (op ⦋0⦌) x = c.app (op ⦋0⦌) (g.app (op ⦋0⦌) x) := by
  subst h
  rfl

/-- The identity of a shape. -/
def identityShape (I : Fin n → SimplexCategory) : (NDelta.over.{u} I) _⦋0⦌ :=
  nerveEquiv.symm (op (Over.mk (𝟙 (DeltaN.of.{u} I))))

/-- Equal shapes have equal identities. -/
theorem overMap_eqToHom_identityShape {I J : Fin n → SimplexCategory} (e : I = J) :
    (NDelta.overMap.{u} (eqToHom e)).app _ (identityShape I) = identityShape J := by
  subst e
  rw [eqToHom_refl, NDelta.overMap_id]
  rfl

/-- Equal vertices have the same fibre. -/
theorem exists_fibre_iso_of_eq {X S : SSet.{u}} (p : X ⟶ S) {v v' : S _⦋0⦌} (e : v = v') :
    ∃ i : (fibre p v : SSet.{u}) ≅ (fibre p v' : SSet.{u}),
      i.hom ≫ (fibre p v').ι = (fibre p v).ι := by
  subst e
  exact ⟨Iso.refl _, Category.id_comp _⟩

/-- The image of an object, as a point of the space of chains. -/
theorem map_chainPoint {X X' : SimplicialObject SSet.{u}} (φ : X ⟶ X') (x : X _⦋1⦌ _⦋0⦌) :
    (((Functor.whiskerRight φ chainSpaces).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (chainPoint x) =
      chainPoint ((φ.app (op ⦋1⦌)).app (op ⦋0⦌) x) :=
  Subtype.ext (homValue_ext fun _ _ z =>
    NatTrans.naturality_apply (φ.app (op ⦋1⦌)) (SSet.stdSimplex.objEquiv z).op x)

variable {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {w : W ⟶ V}

/-- The two forms of the diagram of an algebra. -/
theorem valueDiagram_eq {I : Fin n → SimplexCategory} {Q : ∀ I : Fin n → SimplexCategory,
      (NDelta.over.{u} I ⟶ (deltaPower q n (1 : ℕ) : SSet.{u})) → Prop}
    (s : (predAlg (deltaPower.proj q n (1 : ℕ)) Q I : SSet.{u}) _⦋0⦌) :
    lift (lift (SSet.const unitVertex) (𝟙 _)) (SSet.const s) ≫
      algFamily (𝟙 (predAlg (deltaPower.proj q n (1 : ℕ)) Q I : SSet.{u})) = valueDiagram s := by
  have e := lift_const_comp_algFamily (𝟙 (predAlg (deltaPower.proj q n (1 : ℕ)) Q I : SSet.{u})) s
  rw [← homVertexEquiv_symm_app_eq_lift_comp_uncurry] at e
  have l {A O X : SSet.{u}} (v : A _⦋0⦌) (g : O ⟶ (ihom A).obj X) :
      lift (SSet.const v) (𝟙 O) ≫ MonoidalClosed.uncurry g = g ≫ SSet.evalAt X v := by
    rw [MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp, SSet.evalAt,
      comp_lift_assoc, SSet.comp_const, Category.comp_id]
  have e' : lift (lift (SSet.const unitVertex) (𝟙 (NDelta.over.{u} I))) (SSet.const s) =
      lift (SSet.const unitVertex) (𝟙 (NDelta.over.{u} I)) ≫ lift (𝟙 _) (SSet.const s) := by
    rw [comp_lift, Category.comp_id, SSet.comp_const]
  rw [e', Category.assoc, e, powerValues, l, Category.assoc, Category.assoc]
  rfl

/-- The values of the diagram of an algebra lie over the sets of cells. -/
theorem proj_algDiagram {I : Fin n → SimplexCategory} (s : (composite q (1 : ℕ) I) _⦋0⦌)
    (A : (Over (DeltaN.of.{u} I))ᵒᵖ) : q.app _ ((algDiagram s).app _ (nervePoint A)) =
      NFin.pt ((FinPtd.ofGamma.{u}.obj (1 : ℕ)).card * DeltaN.numCells A.unop.left.shape) := by
  have e : algDiagram s ≫ q = lift (SSet.const unitVertex) (𝟙 _) ≫
      deltaPowerBase (1 : ℕ) (NDelta.overProj.{u} I) := by
    rw [algDiagram, Category.assoc, algFamily_comp_base, lift_fst_assoc]
  rw [← NatTrans.comp_app_apply, e]
  exact (IsMonoidalFibration.app_lift_const unitVertex _ (nervePoint A)).trans
    (ComposableArrows.ext₀ rfl)

/-- The shape `(1, …, 1)` has one cell. -/
theorem numCells_lastShape_one (n : ℕ) : DeltaN.numCells ((lastShape n).obj ⦋1⦌) = 1 :=
  Finset.prod_eq_one fun i _ => by
    show ((if (i : ℕ) + 1 < n then (Functor.const _).obj ⦋1⦌
      else 𝟭 SimplexCategory).obj ⦋1⦌).len = 1
    split_ifs <;> rfl

namespace PointedMorita

variable (P : PointedMorita q w n) (h : IsPointing q w) (hn : 1 ≤ n)

include h hn

/-- **The points of the identity of an algebra** are the lifts of its diagram, and those with duals
have right adjoints. -/
theorem exists_pointLifts {s : lastFamily (P.plain.obj (1 : ℕ)) _⦋0⦌ _⦋0⦌}
    {A : NDelta.over.{u} ((lastShape n).obj ⦋0⦌) ⟶ V}
    (hA : NDelta.overMap (eqToHom (op_injective (op_initFunctor_cellIndex ⦋0⦌)).symm) ≫
      cellDiagram (((P.plainι.app (1 : ℕ)).app
        (op ((cellIndexFunctor n (n + 1)).obj (⦋0⦌, ⦋0⦌)))).app _ s) = A) :
    q.app _ (A.app _ (nervePoint ((lastLine n).obj (op ⦋1⦌)))) = NFin.pt 1 ∧
    ∃ e : (fibre ((Functor.whiskerRight ((cellsFunctor n).map (P.forget.app (1 : ℕ)))
        pointsOf).app (op ⦋1⦌)) (((lastFamily (P.plain.obj (1 : ℕ))).σ 0).app _ s) : SSet.{u}) ⟶
          (liftDiagram w A).obj ((lastLine n).obj (op ⦋1⦌)), IsEquivalence e ∧
      ∀ t, HasAdjointCells ((lastLine n ⋙ liftDiagram w A) ⋙ chainSpaces)
        (chainPoint (e.app (op ⦋0⦌) t)) → HasRightAdjointArrow t.1 := by
  obtain ⟨α, β, hαβ, -, hβ, -⟩ := P.exists_family_iso_diagrams h hn
  let h' := h.isMonoidalFibration
  let s' : (composite q (1 : ℕ) ((lastShape n).obj ⦋0⦌)) _⦋0⦌ := (β.hom.app (op ⦋0⦌)).app _ s
  obtain rfl : algDiagram s' = A := (valueDiagram_eq s').trans ((hβ 0 s).trans hA)
  let X₂ := lastLine n ⋙ h'.restrictedPoints hn s'
  let ψ : X₂ ⟶ (lastShape n).op ⋙ h'.liftedFamily hn (1 : ℕ) :=
    Functor.whiskerLeft (lastLine n) (h'.restrictedPointsIncl hn s')
  let τ : X₂ ⟶ lastLine n ⋙ liftDiagram w (algDiagram s') :=
    Functor.whiskerLeft (lastLine n) (h'.toLiftDiagram hn s')
  have sq : IsPullback (α.hom.app (op ⦋1⦌)) ((Functor.whiskerRight
      ((cellsFunctor n).map (P.forget.app (1 : ℕ))) pointsOf).app (op ⦋1⦌))
      (h'.forgetAlg (1 : ℕ) ((lastShape n).obj ⦋1⦌)) (β.hom.app (op ⦋1⦌)) :=
    show IsPullback (α.hom.app (op ⦋1⦌)) _ ((Functor.whiskerLeft (lastShape n).op
      (h'.forgetFamily hn (1 : ℕ))).app (op ⦋1⦌)) (β.hom.app (op ⦋1⦌)) from
        IsPullback.of_horiz_isIso ⟨NatTrans.congr_app hαβ (op ⦋1⦌)⟩
  have hv : (β.hom.app (op ⦋1⦌)).app _ (((lastFamily (P.plain.obj (1 : ℕ))).σ 0).app _ s) =
      h'.restrictions hn s' ((lastLine n).obj (op ⦋1⦌)) := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (β.hom.naturality (SimplexCategory.σ (0 : Fin 1)).op) (op ⦋0⦌)) s).trans ?_
    exact congrArg (fun t : ⦋1⦌ ⟶ ⦋0⦌ => ((h'.compositeFamily hn (1 : ℕ)).map
      ((lastShape n).map t).op).app (op ⦋0⦌) s') (SimplexCategory.isTerminalZero.hom_ext _ _)
  obtain ⟨i, hi⟩ := exists_fibre_iso_of_eq (h'.forgetAlg (1 : ℕ) ((lastShape n).obj ⦋1⦌)) hv
  let ε := (fibreIsoOfIsPullback sq (((lastFamily (P.plain.obj (1 : ℕ))).σ 0).app _ s)) ≪≫ i
  have hε : ε.hom ≫ (fibre (h'.forgetAlg (1 : ℕ) ((lastShape n).obj ⦋1⦌))
      (h'.restrictions hn s' ((lastLine n).obj (op ⦋1⦌)))).ι =
        (fibre _ _).ι ≫ α.hom.app (op ⦋1⦌) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hi).trans (fibreIsoOfIsPullback_hom_ι sq _))
  have q₂ (a) := h'.quasicategory_restrictedPoints hn s' ((lastLine n).obj a)
  have q₁ (a) := quasicategory_liftDiagram h'.fibration (algDiagram s') ((lastLine n).obj a)
  have hτ (a) := h'.isEquivalence_toLiftDiagram hn s' ((lastLine n).obj a)
  have hε' : IsEquivalence ε.hom := by
    have := q₂ (op ⦋1⦌)
    have : SSet.Quasicategory (fibre (h'.forgetAlg (1 : ℕ) ((lastShape n).obj ⦋1⦌))
      (h'.restrictions hn s' ((lastLine n).obj (op ⦋1⦌))) : SSet.{u}) := this
    have := quasicategory_of_iso ε.symm
    exact isEquivalence_of_isIso ε.hom
  refine ⟨(proj_algDiagram s' _).trans (congrArg NFin.pt ((congrArg (_ * ·)
    (numCells_lastShape_one n)).trans rfl)),
    ε.hom ≫ (h'.toLiftDiagram hn s').app ((lastLine n).obj (op ⦋1⦌)),
    hε'.comp (hτ (op ⦋1⦌)), fun t ht => ?_⟩
  have h₁ : HasAdjointCells (X₂ ⋙ chainSpaces) (chainPoint (Φ := X₂) (ε.hom.app (op ⦋0⦌) t)) :=
    HasAdjointCells.of_map (Functor.whiskerRight τ chainSpaces) (kanComplex_chainSpaces q₂)
      (kanComplex_chainSpaces q₁) (fun a _ => isWeakEquivalence_classifyingSegalSpace_map (hτ a) _)
      ((congrArg (HasAdjointCells _) (map_chainPoint τ _)).mpr ht)
  have := h'.quasicategory_lifted (1 : ℕ) ((lastShape n).obj ⦋0⦌)
  have : SSet.Quasicategory (lastFamily (P.pointed.obj (1 : ℕ)) _⦋0⦌) :=
    quasicategory_of_iso (X := h'.lifted (1 : ℕ) ((lastShape n).obj ⦋0⦌))
      (α.app (op ⦋0⦌)).symm
  have h₂ := hasRightAdjointArrow_of_hasAdjointCells (ψ ≫ α.inv) h₁
  refine (congrArg HasRightAdjointArrow ?_).mp h₂
  refine (congrArg ((α.inv.app (op ⦋1⦌)).app (op ⦋0⦌))
    (ConcreteCategory.congr_hom (NatTrans.congr_app hε (op ⦋0⦌)) t)).trans ?_
  exact ((α.app (op ⦋1⦌)).app (op ⦋0⦌)).hom_inv_id_apply t.1

/-- **The points of an arrow** are the points of its value at the identities. -/
theorem exists_pointValues (N : lastFamily (P.plain.obj (1 : ℕ)) _⦋1⦌ _⦋0⦌) :
    ∃ v : V _⦋0⦌, q.app _ v = NFin.pt 1 ∧
      ∃ e : (fibre ((Functor.whiskerRight ((cellsFunctor n).map (P.forget.app (1 : ℕ)))
        pointsOf).app (op ⦋1⦌)) N : SSet.{u}) ⟶ fibre w v, IsEquivalence e ∧
          ∀ t, (e.app (op ⦋0⦌) t).1 = (cellDiagram (((P.pointedι.app (1 : ℕ)).app
            (op ((cellIndexFunctor n (n + 1)).obj (⦋1⦌, ⦋0⦌)))).app _ t.1)).app _
              (identityShape _) := by
  obtain ⟨α, β, hαβ, hα, -, -⟩ := P.exists_family_iso_diagrams h hn
  let h' := h.isMonoidalFibration
  let I := (lastShape n).obj ⦋1⦌
  let s : (composite q (1 : ℕ) I) _⦋0⦌ := (β.hom.app (op ⦋1⦌)).app _ N
  let v := identityPlace.{u} (1 : ℕ) I
  have sq : IsPullback (α.hom.app (op ⦋1⦌)) ((Functor.whiskerRight
      ((cellsFunctor n).map (P.forget.app (1 : ℕ))) pointsOf).app (op ⦋1⦌))
      (h'.forgetAlg (1 : ℕ) I) (β.hom.app (op ⦋1⦌)) :=
    show IsPullback (α.hom.app (op ⦋1⦌)) _ ((Functor.whiskerLeft (lastShape n).op
      (h'.forgetFamily hn (1 : ℕ))).app (op ⦋1⦌)) (β.hom.app (op ⦋1⦌)) from
        IsPullback.of_horiz_isIso ⟨NatTrans.congr_app hαβ (op ⦋1⦌)⟩
  let i : (fibre _ N : SSet.{u}) ≅ (fibre (h'.forgetAlg (1 : ℕ) I) s : SSet.{u}) :=
    fibreIsoOfIsPullback sq N
  have hi : i.hom ≫ (fibre (h'.forgetAlg (1 : ℕ) I) s).ι = (fibre _ N).ι ≫ α.hom.app (op ⦋1⦌) :=
    fibreIsoOfIsPullback_hom_ι sq N
  have := (h'.isCoCartesianFibration_forgetAlg (1 : ℕ) I).1
  have := h'.quasicategory_composite (1 : ℕ) I
  have := quasicategory_fibre (h'.forgetAlg (1 : ℕ) I) s
  have := quasicategory_of_iso i.symm
  have := h'.fibration.1
  have := h'.quasicategory_base
  have := quasicategory_fibre w ((pointAt v).app _ s)
  have hb : IsEquivalence (fibreMapOver (pointAt v) (pointAt v)
      (h'.forgetAlg_comp_pointAt (1 : ℕ) I v).symm s) :=
    isEquivalence_of_trivialFibration _ fun k => h'.rlp_fibrePointAt
      (isStronglyInitial_identityPlace _ _) s _ (MorphismProperty.monomorphisms.infer_property _)
  have hv : (pointAt v).app _ s = (algDiagram s).app _ (identityShape I) :=
    (IsMonoidalFibration.app_lift_const v _ s).trans
      (IsMonoidalFibration.app_lift_lift_const unitVertex _ (identityShape I) s).symm
  refine ⟨(pointAt v).app _ s, ?_, i.hom ≫ _, (isEquivalence_of_isIso i.hom).comp hb, fun t => ?_⟩
  · refine (congrArg (q.app (op ⦋0⦌)) hv).trans ((proj_algDiagram s (op (Over.mk (𝟙 _)))).trans ?_)
    exact congrArg NFin.pt ((congrArg (_ * ·) (numCells_lastShape_one n)).trans rfl)
  · let t' : (h'.lifted (1 : ℕ) I) _⦋0⦌ := (α.hom.app (op ⦋1⦌)).app _ t.1
    have e₁ : (pointAt v).app _ t' = (valueDiagram t').app _ (identityShape I) := by
      rw [← valueDiagram_eq]
      exact (IsMonoidalFibration.app_lift_const v _ t').trans
        (IsMonoidalFibration.app_lift_lift_const unitVertex _ (identityShape I) t').symm
    have e₂ := ConcreteCategory.congr_hom (NatTrans.congr_app hi (op ⦋0⦌)) t
    have e₃ : (valueDiagram t').app _ (identityShape I) =
        (cellDiagram (((P.pointedι.app (1 : ℕ)).app
          (op ((cellIndexFunctor n (n + 1)).obj (⦋1⦌, ⦋0⦌)))).app _ t.1)).app _
            ((NDelta.overMap (eqToHom (op_injective (op_initFunctor_cellIndex ⦋1⦌)).symm)).app _
              (identityShape I)) :=
      app_eq_of_eq_comp (hα 1 t.1) (identityShape I)
    rw [overMap_eqToHom_identityShape] at e₃
    exact (congrArg ((pointAt v).app (op ⦋0⦌)) e₂).trans (e₁.trans e₃)

end PointedMorita

end Supplements

end
