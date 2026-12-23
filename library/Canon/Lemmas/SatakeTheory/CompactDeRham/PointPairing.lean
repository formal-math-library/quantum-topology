import Canon.Lemmas.LanglandsSatake.Weight.ClauseHolonomic
import Canon.Lemmas.LanglandsStatement.Whittaker.DerivedPresentation

/-!
# The pairing of complexes on the point

On the point the maps from the structure module `O` to a bounded complex with holonomic cohomology
are the functionals on the maps back. As `O` is projective, the maps from `O` to the cohomology of
such a complex `V` in degree `j` are the functionals on the maps `V ⟶ O⟦-j⟧`.

## Main results

* `SatakeTheory.exists_homology_dualEquiv`: cohomology as a dual.
* `SatakeTheory.hasNatDuality_holUnit`: the duality of `O` with itself.
-/

universe w v u t

open CategoryTheory DerivedCategory AlgebraicGeometry DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison LanglandsStatement

noncomputable section

namespace SatakeTheory

section Homology

variable {k : Type t} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [HasDerivedCategory.{w} C] {P T : C} [Projective P] {Q : ObjectProperty (DerivedCategory C)}
  [Q.IsStableUnderShift ℤ]

/-- With a natural duality between a projective `P` and `T`, both in degree zero, the maps from `P`
to the cohomology of `V` in degree `j` are the functionals on the maps `V ⟶ T⟦-j⟧`. -/
theorem exists_homology_dualEquiv (hP : Q ((singleFunctor C 0).obj P))
    (h : HasNatDuality Q k ((singleFunctor C 0).obj P) ((singleFunctor C 0).obj T)) (j : ℤ)
    [(homologyFunctor C j).Linear k] :
    ∃ π : ∀ V, Q V → (P ⟶ (homologyFunctor C j).obj V) ≃ₗ[k]
        Module.Dual k (V ⟶ ((singleFunctor C 0).obj T)⟦-j⟧),
      ∀ ⦃V W⦄ (hV : Q V) (hW : Q W) (φ : V ⟶ W) (x : P ⟶ (homologyFunctor C j).obj V)
        (y : W ⟶ ((singleFunctor C 0).obj T)⟦-j⟧),
        π W hW (x ≫ (homologyFunctor C j).map φ) y = π V hV x (φ ≫ y) := by
  obtain ⟨Φ, hbij, hnat⟩ := h
  obtain ⟨τ, hτ⟩ := exists_trace_of_natBijective hP Φ hbij hnat
  let S := shiftFunctor (DerivedCategory C) j
  let σ : S ⋙ homologyFunctor C 0 ≅ homologyFunctor C j :=
    (homologyFunctor C 0).shiftIso j 0 j (add_zero j)
  let σ' : shiftFunctor (DerivedCategory C) (-j) ⋙ homologyFunctor C j ≅ homologyFunctor C 0 :=
    (homologyFunctor C 0).shiftIso (-j) j 0 (neg_add_cancel j)
  have : (homologyFunctor C 0).Linear k := Functor.linear_of_iso k σ'
  let ε : (((singleFunctor C 0).obj T)⟦-j⟧)⟦j⟧ ≅ (singleFunctor C 0).obj T :=
    (shiftFunctorCompIsoId (DerivedCategory C) (-j) j (neg_add_cancel j)).app _
  -- maps from `P` to a shift are maps from `P` to the cohomology
  let θ (V : DerivedCategory C) : ((singleFunctor C 0).obj P ⟶ V⟦j⟧) ≃ₗ[k]
      (P ⟶ (homologyFunctor C j).obj V) := LinearEquiv.ofBijective
    { toFun := fun f => ((singleHomologyIso P).inv ≫ (homologyFunctor C 0).map f) ≫ σ.hom.app V
      map_add' := fun f g => by simp
      map_smul' := fun c f => by simp }
    ((σ.app V).homToEquiv.bijective.comp
      (Function.bijective_iff_existsUnique _ |>.2 fun φ => existsUnique_map_homologyFunctor φ))
  have hθ : ∀ {V W : DerivedCategory C} (φ : V ⟶ W) f,
      θ W (f ≫ S.map φ) = θ V f ≫ (homologyFunctor C j).map φ := fun {V W} φ f => by
    change ((singleHomologyIso P).inv ≫ (homologyFunctor C 0).map (f ≫ S.map φ)) ≫ σ.hom.app W =
      (((singleHomologyIso P).inv ≫ (homologyFunctor C 0).map f) ≫ σ.hom.app V) ≫ _
    simpa using congrArg (((singleHomologyIso P).inv ≫ (homologyFunctor C 0).map f) ≫ ·)
      (σ.hom.naturality φ)
  -- maps to a shift of `T`
  let β (V : DerivedCategory C) : (V ⟶ ((singleFunctor C 0).obj T)⟦-j⟧) ≃ₗ[k]
      (V⟦j⟧ ⟶ (singleFunctor C 0).obj T) :=
    { toEquiv := (Functor.FullyFaithful.ofFullyFaithful S).homEquiv.trans
        ((Iso.refl (S.obj V)).homCongr ε)
      map_add' := fun y y' => by simp [S]
      map_smul' := fun c y => by simp [S] }
  let μ (V : DerivedCategory C) (hV : Q V) : ((singleFunctor C 0).obj P ⟶ V⟦j⟧) ≃ₗ[k]
      Module.Dual k (V⟦j⟧ ⟶ (singleFunctor C 0).obj T) := LinearEquiv.ofBijective
    { toFun := fun x => τ.comp (Linear.leftComp k _ x)
      map_add' := fun x x' => LinearMap.ext fun y => by simp
      map_smul' := fun c x => LinearMap.ext fun y => by simp } (hτ _ (Q.le_shift j _ hV))
  refine ⟨fun V hV => (θ V).symm.trans ((μ V hV).trans (β V).dualMap), fun V W hV hW φ x y => ?_⟩
  obtain ⟨f, rfl⟩ := (θ V).surjective x
  change τ ((θ W).symm (θ V f ≫ (homologyFunctor C j).map φ) ≫ β W y) =
    τ ((θ V).symm (θ V f) ≫ β V (φ ≫ y))
  rw [← hθ, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, Category.assoc]
  simp [β, S]

end Homology

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- On the point the structure module is in natural duality with itself. -/
theorem hasNatDuality_holUnit :
    HasNatDuality (holonomicComplexes (point (k := k)).obj) k (holUnit (k := k)).obj
      (holUnit (k := k)).obj := by
  have : SmoothOfRelativeDimension 0 (point (k := k)).obj.hom :=
    inferInstanceAs (SmoothOfRelativeDimension 0 (𝟙 _))
  have : IsProper (point (k := k)).obj.hom := inferInstanceAs (IsProper (𝟙 _))
  have := isIso_sectionsSupportedInι (structureModule (point (k := k)).obj)
    (dimensionLocus_eq_top (point (k := k)).obj 0)
  let e : (singleFunctor _ 0).obj (structureModule (point (k := k)).obj) ≅
      (singleFunctor _ 0).obj (structureModuleOfDim (point (k := k)).obj 0) :=
    (singleFunctor _ 0).mapIso (asIso (sectionsSupportedInι (structureModule (point (k := k)).obj)
      (dimensionLocus (point (k := k)).obj 0))).symm
  exact (LanglandsSatake.hasNatDuality_structureModuleOfDim (point (k := k)).obj 0).of_iso e
    (e ≪≫ ((shiftFunctorZero' _ _ (by simp)).app _).symm)

end SatakeTheory

end
