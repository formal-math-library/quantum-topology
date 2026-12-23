import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.IsoInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.LevelwiseVertices

/-!
# Vertices of homotopically constant simplicial spaces

The powers of a Kan complex `K` by the simplices form a homotopically constant simplicial space
whose vertices are `K`. A levelwise weak equivalence from it to a discretely fibrant simplicial
space is a weak equivalence on vertices, as the powers are discretely fibrant.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open SSet.modelCategoryQuillen

universe u

namespace Canon

namespace SimplicialSpace

variable {K : SSet.{u}}

/-- The powers of a simplicial set by the simplices. -/
noncomputable def simplexPowers (K : SSet.{u}) : SimplicialSpace.{u} where
  obj p := (ihom (SSet.stdSimplex.obj p.unop)).obj K
  map g := (MonoidalClosed.pre (SSet.stdSimplex.map g.unop)).app K
  map_id p := by
    erw [SSet.stdSimplex.map_id, MonoidalClosed.pre_id]
    rfl
  map_comp f g := by
    erw [SSet.stdSimplex.map_comp, MonoidalClosed.pre_map]
    rfl

/-- The maps out of a shape restricted to one of its simplices. -/
noncomputable abbrev simplexRestrict {A : SSet.{u}} (K : SSet.{u}) {p : SimplexCategoryᵒᵖ}
    (x : A.obj p) : (ihom A).obj K ⟶ (ihom (SSet.stdSimplex.obj p.unop)).obj K :=
  (MonoidalClosed.pre ((SSet.yonedaEquiv (X := A) (n := p.unop)).symm x)).app K

theorem simplexRestrict_map {A : SSet.{u}} (K : SSet.{u}) {p p' : SimplexCategoryᵒᵖ} (f : p ⟶ p')
    (x : A.obj p) : simplexRestrict K (A.map f x) =
      simplexRestrict K x ≫ (simplexPowers K).map f := by
  change (MonoidalClosed.pre ((SSet.yonedaEquiv (X := A) (n := p'.unop)).symm (A.map f x))).app K =
    _ ≫ (MonoidalClosed.pre (SSet.stdSimplex.map f.unop)).app K
  rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map,
    SSet.yonedaEquiv_symm_naturality_left f.unop x]
  rfl

/-- A simplex of a shape restricts maps out of the shape to that simplex. -/
noncomputable def simplexRestriction (A : SSet.{u}) (K : SSet.{u}) :
    discreteSpace A ⋙ tensorRight ((ihom A).obj K) ⟶ simplexPowers K where
  app p :=
    { app := fun q ↦ ↾fun z : A.obj p × ((ihom A).obj K).obj q ↦ (simplexRestrict K z.1).app q z.2
      naturality := fun q _ g ↦ ConcreteCategory.hom_ext _ _
        fun z : A.obj p × ((ihom A).obj K).obj q ↦
          NatTrans.naturality_apply (simplexRestrict K z.1) g z.2 }
  naturality p _ f := SSet.hom_ext fun q ↦ ConcreteCategory.hom_ext _ _
    fun z : A.obj p × ((ihom A).obj K).obj q ↦
      ConcreteCategory.congr_hom (NatTrans.congr_app (simplexRestrict_map K f z.1) q) z.2

/-- Maps out of a shape, as maps out of its discrete simplicial space into the powers. -/
noncomputable def simplexPowersMaps (A K : SSet.{u}) :
    (ihom A).obj K ⟶ mapSpace (discreteSpace A) (simplexPowers K) :=
  mapSpace.homEquiv.symm (simplexRestriction A K)

/-- The correspondence respects restriction. -/
theorem simplexPowersMaps_precomp {A B : SSet.{u}} (i : A ⟶ B) (K : SSet.{u}) :
    (MonoidalClosed.pre i).app K ≫ simplexPowersMaps A K =
      simplexPowersMaps B K ≫ mapSpace.precomp (discreteSpaceMap i) (simplexPowers K) := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ NatTrans.ext (funext fun p ↦ ?_)
  refine SSet.hom_ext fun q ↦ ?_
  ext ⟨x, t⟩
  change ((MonoidalClosed.pre ((SSet.yonedaEquiv (X := A) (n := p.unop)).symm x)).app K).app q
      ((SSet.yonedaEquiv.symm (((MonoidalClosed.pre i).app K).app l σ)).app q t) =
    ((MonoidalClosed.pre ((SSet.yonedaEquiv (X := B) (n := p.unop)).symm (i.app p x))).app K).app q
      ((SSet.yonedaEquiv.symm σ).app q t)
  rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, MonoidalClosed.pre_map]
  rfl

/-- The value of a map out of a discrete simplicial space into the powers at two simplices is its
value at restricted arguments at the simplex itself. -/
theorem simplexPowers_value_map {A K : SSet.{u}} {l : SimplexCategoryᵒᵖ}
    (φ : (mapSpace (discreteSpace A) (simplexPowers K)).obj l) {p q a : SimplexCategoryᵒᵖ}
    (x : A.obj p) (t : (SSet.stdSimplex.{u}.obj l.unop).obj q) (s : p ⟶ a) (r : q ⟶ a) :
    (uncurry ((SSet.yonedaEquiv (n := a.unop)).symm ((φ.app a).app a
      (show A.obj a × (SSet.stdSimplex.{u}.obj l.unop).obj a from
        (A.map s x, (SSet.stdSimplex.{u}.obj l.unop).map r t))))).app a
          (SSet.stdSimplex.objEquiv.symm (𝟙 a.unop), SSet.stdSimplex.objEquiv.symm (𝟙 a.unop)) =
      (uncurry ((SSet.yonedaEquiv (n := q.unop)).symm ((φ.app p).app q
        (show A.obj p × (SSet.stdSimplex.{u}.obj l.unop).obj q from (x, t))))).app a
          (SSet.stdSimplex.objEquiv.symm s.unop, SSet.stdSimplex.objEquiv.symm r.unop) := by
  let w : ((simplexPowers K).obj p).obj q := (φ.app p).app q
    (show A.obj p × (SSet.stdSimplex.{u}.obj l.unop).obj q from (x, t))
  let z : ((discreteSpace A ⋙ tensorRight (SSet.stdSimplex.{u}.obj l.unop)).obj p).obj q := (x, t)
  have e : (φ.app a).app a (show A.obj a × (SSet.stdSimplex.{u}.obj l.unop).obj a from
      (A.map s x, (SSet.stdSimplex.{u}.obj l.unop).map r t)) =
      ((simplexPowers K).map s).app a (((simplexPowers K).obj p).map r w) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality s) a)
      (((discreteSpace A ⋙ tensorRight (SSet.stdSimplex.{u}.obj l.unop)).obj p).map r z)).trans
      (congrArg (fun y ↦ ((simplexPowers K).map s).app a y)
          (NatTrans.naturality_apply (φ.app p) r z))
  have e₁ : (SSet.yonedaEquiv (n := a.unop)).symm (((simplexPowers K).obj p).map r w) =
      SSet.stdSimplex.map r.unop ≫ (SSet.yonedaEquiv (n := q.unop)).symm w :=
    (SSet.yonedaEquiv_symm_naturality_left r.unop w).symm
  have e₂ : uncurry ((SSet.yonedaEquiv (n := a.unop)).symm
      (((simplexPowers K).map s).app a (((simplexPowers K).obj p).map r w))) =
      SSet.stdSimplex.map s.unop ▷ _ ≫ SSet.stdSimplex.obj p.unop ◁ SSet.stdSimplex.map r.unop ≫
        uncurry ((SSet.yonedaEquiv (n := q.unop)).symm w) := by
    refine (congrArg uncurry (SSet.yonedaEquiv_symm_comp (n := a.unop)
      (((simplexPowers K).obj p).map r w) ((simplexPowers K).map s)).symm).trans ?_
    exact (uncurry_pre_app _ _ _).trans
      (congrArg (_ ≫ ·) ((congrArg uncurry e₁).trans (uncurry_natural_left _ _)))
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app ((congrArg (fun z ↦ uncurry
    ((SSet.yonedaEquiv (n := a.unop)).symm z)) e).trans e₂) a) _).trans ?_
  refine congrArg ((uncurry ((SSet.yonedaEquiv (n := q.unop)).symm w)).app a) (Prod.ext ?_ ?_)
  · exact SSet.stdSimplex.objEquiv.injective (Category.id_comp s.unop)
  · exact SSet.stdSimplex.objEquiv.injective (Category.id_comp r.unop)

/-- The values at the simplex itself of a map out of a discrete simplicial space into the
powers. -/
noncomputable def simplexPowersValue {A K : SSet.{u}} {l : SimplexCategoryᵒᵖ}
    (φ : (mapSpace (discreteSpace A) (simplexPowers K)).obj l) :
    A ⊗ SSet.stdSimplex.{u}.obj l.unop ⟶ K where
  app p := ↾fun z : A.obj p × (SSet.stdSimplex.{u}.obj l.unop).obj p ↦
    (uncurry ((SSet.yonedaEquiv (n := p.unop)).symm ((φ.app p).app p z))).app p
      (SSet.stdSimplex.objEquiv.symm (𝟙 p.unop), SSet.stdSimplex.objEquiv.symm (𝟙 p.unop))
  naturality p p' g := ConcreteCategory.hom_ext _ _
    fun z : A.obj p × (SSet.stdSimplex.{u}.obj l.unop).obj p ↦ by
    refine (simplexPowers_value_map φ z.1 z.2 g g).trans ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply
      (uncurry ((SSet.yonedaEquiv (n := p.unop)).symm ((φ.app p).app p z))) g _)
    exact congrArg ((uncurry ((SSet.yonedaEquiv (n := p.unop)).symm ((φ.app p).app p z))).app p')
      (Prod.ext (SSet.stdSimplex.objEquiv.injective (Category.comp_id g.unop).symm)
        (SSet.stdSimplex.objEquiv.injective (Category.comp_id g.unop).symm))

/-- Maps out of a shape are the maps out of its discrete simplicial space into the powers. -/
instance isIso_simplexPowersMaps (A K : SSet.{u}) : IsIso (simplexPowersMaps A K) := by
  have : ∀ l, IsIso ((simplexPowersMaps A K).app l) := fun l ↦ by
    refine (isIso_iff_bijective _).2 (Function.bijective_iff_has_inverse.2
      ⟨fun φ ↦ (SSet.yonedaEquiv (n := l.unop)) (curry (simplexPowersValue φ)), fun σ ↦ ?_,
        fun φ ↦ ?_⟩)
    · refine Eq.trans (congrArg SSet.yonedaEquiv ?_) (Equiv.apply_symm_apply SSet.yonedaEquiv σ)
      refine uncurry_injective ((uncurry_curry _).trans (NatTrans.ext (funext fun p ↦
        ConcreteCategory.hom_ext _ _ ?_)))
      rintro ⟨x, t⟩
      let τ : (SSet.stdSimplex.{u}.obj p.unop ⟶ (ihom A).obj K) :=
        SSet.stdSimplex.map (SSet.stdSimplex.objEquiv t) ≫ (SSet.yonedaEquiv (n := l.unop)).symm σ
      have hτ : (SSet.yonedaEquiv (n := p.unop)).symm
          (((SSet.yonedaEquiv (n := l.unop)).symm σ).app p t) = τ :=
        (SSet.yonedaEquiv_symm_comp t ((SSet.yonedaEquiv (n := l.unop)).symm σ)).symm
      change (uncurry ((SSet.yonedaEquiv (n := p.unop)).symm ((simplexRestrict K x).app p
        (((SSet.yonedaEquiv (n := l.unop)).symm σ).app p t)))).app p _ = _
      rw [← SSet.yonedaEquiv_symm_comp, hτ, uncurry_pre_app, uncurry_natural_left]
      refine congrArg ((uncurry ((SSet.yonedaEquiv (n := l.unop)).symm σ)).app p)
        (Prod.ext ?_ (SSet.stdSimplex.objEquiv.injective
          (Category.id_comp (SSet.stdSimplex.objEquiv t))))
      exact (SSet.yonedaEquiv_symm_app_objEquiv_symm x (𝟙 p.unop)).trans
        (A.map_id_apply _ x)
    · refine NatTrans.ext (funext fun p ↦ SSet.hom_ext fun q ↦ ConcreteCategory.hom_ext _ _ ?_)
      rintro ⟨x, t⟩
      change ((MonoidalClosed.pre ((SSet.yonedaEquiv (X := A) (n := p.unop)).symm x)).app K).app q
        (((SSet.yonedaEquiv (n := l.unop)).symm ((SSet.yonedaEquiv (n := l.unop))
          (curry (simplexPowersValue φ)))).app q t) = (φ.app p).app q (x, t)
      rw [Equiv.symm_apply_apply]
      refine (SSet.yonedaEquiv (n := q.unop)).symm.injective (uncurry_injective ?_)
      rw [← SSet.yonedaEquiv_symm_comp, uncurry_pre_app, ← SSet.yonedaEquiv_symm_comp t,
        uncurry_natural_left, uncurry_curry]
      refine NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ ?_)
      rintro ⟨s, r⟩
      exact simplexPowers_value_map φ x t (SSet.stdSimplex.objEquiv s).op
        (SSet.stdSimplex.objEquiv r).op
  exact NatIso.isIso_of_isIso_app _

/-- The powers of a Kan complex are discretely fibrant. -/
theorem isDiscretelyFibrant_simplexPowers (K : SSet.{u}) [SSet.KanComplex K] :
    (simplexPowers K).IsDiscretelyFibrant := fun A B c _ ↦
  (HomotopicalAlgebra.fibration_iff _).2 ((MorphismProperty.arrow_mk_iso_iff _
    (Arrow.isoMk (@asIso _ _ _ _ (simplexPowersMaps B K) (isIso_simplexPowersMaps B K))
      (@asIso _ _ _ _ (simplexPowersMaps A K) (isIso_simplexPowersMaps A K))
      (simplexPowersMaps_precomp c K).symm)).1
    (mem_fibrations ((MonoidalClosed.pre c).app K)))

variable {M : SimplicialSpace.{u}} (h : simplexPowers K ⟶ M)

/-- The vertices of the powers, carried along a map out of them. -/
noncomputable def constantVertexMap : K ⟶ M.levelVertices where
  app p := ↾fun x ↦ (h.app p).app (op ⦋0⦌)
    (ihomVertex ((SSet.yonedaEquiv (X := K) (n := p.unop)).symm x))
  naturality p p' g := by
    ext x
    change (h.app p').app _ (ihomVertex ((SSet.yonedaEquiv (X := K) (n := p'.unop)).symm
        (K.map g x))) =
      (h.app p ≫ M.map g).app _ (ihomVertex ((SSet.yonedaEquiv (X := K) (n := p.unop)).symm x))
    rw [← h.naturality g]
    refine congrArg ((h.app p').app _) ?_
    exact (congrArg ihomVertex (SSet.yonedaEquiv_symm_naturality_left g.unop x).symm).trans
      (pre_app_ihomVertex _ _).symm

/-- The map of vertices factors through the vertices of the powers. -/
theorem constantVertexMap_eq :
    constantVertexMap h = constantVertexMap (𝟙 (simplexPowers K)) ≫ levelVerticesMap h :=
  rfl

/-- The vertices of the powers are the simplicial set. -/
instance isIso_constantVertexMap_id : IsIso (constantVertexMap (𝟙 (simplexPowers K))) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro p
  exact (isIso_iff_bijective _).2
    (((homVertexEquiv.trans SSet.yonedaEquiv).bijective).comp
      (SSet.yonedaEquiv (X := K) (n := p.unop)).symm.bijective)

/-- The map of vertices is a weak equivalence. -/
theorem isWeakEquivalence_constantVertexMap [SSet.KanComplex K] (hM : M.IsDiscretelyFibrant)
    (hh : IsLevelwiseWeakEquivalence h) : IsWeakEquivalence (constantVertexMap h) := by
  have : SSet.KanComplex (simplexPowers K).levelVertices :=
    kanComplex_of_iso (asIso (constantVertexMap (𝟙 (simplexPowers K))))
  rw [constantVertexMap_eq]
  exact (IsWeakEquivalence.of_isIso _).comp
    (isWeakEquivalence_levelVerticesMap (isDiscretelyFibrant_simplexPowers K) hM hh)

end SimplicialSpace

end Canon
