import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Basic
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Homotopy
import Mathlib.AlgebraicTopology.SimplicialSet.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Lifting properties of restrictions of mapping spaces

For diagrams of simplicial sets the cotensor by a simplicial set turns lifting against a
restriction of mapping spaces into lifting against a map of diagrams. So the maps of diagrams
along which restriction has a given lifting property are closed under the small object argument,
restriction turns pushouts into pullbacks, and it inherits lifting properties along
pushout-products with inclusions of subcomplexes.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits HomotopicalAlgebra

universe u

namespace Canon.mapSpace

variable {J : Type} [SmallCategory J] {X X' Z : J ⥤ SSet.{u}} {A B L : SSet.{u}}

/-- Maps into a mapping space are maps into the cotensor of the target. -/
noncomputable def cotensorEquiv (K : SSet.{u}) :
    (K ⟶ mapSpace X Z) ≃ (X ⟶ Z ⋙ ihom K) :=
  homEquiv.trans
    { toFun := fun φ ↦
        { app := fun j ↦ curry ((β_ K (X.obj j)).hom ≫ φ.app j)
          naturality := fun i j a ↦ by
            change X.map a ≫ curry _ = curry _ ≫ (ihom K).map (Z.map a)
            rw [← curry_natural_left, ← curry_natural_right]
            congr 1
            rw [BraidedCategory.braiding_naturality_right_assoc, Category.assoc]
            exact congrArg _ (φ.naturality a) }
      invFun := fun ψ ↦
        { app := fun j ↦ (β_ (X.obj j) K).hom ≫ uncurry (ψ.app j)
          naturality := fun i j a ↦ by
            change X.map a ▷ K ≫ _ = _
            rw [BraidedCategory.braiding_naturality_left_assoc, Category.assoc,
              ← uncurry_natural_left, ← uncurry_natural_right]
            exact congrArg (_ ≫ uncurry ·) (ψ.naturality a) }
      left_inv := fun φ ↦ by
        ext j : 2
        simp [SymmetricCategory.symmetry_assoc]
      right_inv := fun ψ ↦ by
        ext j : 2
        simp [SymmetricCategory.symmetry_assoc] }

/-- Restriction of mapping spaces corresponds to composition with the map restricted along. -/
theorem cotensorEquiv_precomp (f : X ⟶ X') {K : SSet.{u}} (ψ : K ⟶ mapSpace X' Z) :
    cotensorEquiv K (ψ ≫ precomp f Z) = f ≫ cotensorEquiv K ψ := by
  ext j : 2
  change curry ((β_ K (X.obj j)).hom ≫ f.app j ▷ K ≫ (homEquiv ψ).app j) =
    f.app j ≫ curry ((β_ K (X'.obj j)).hom ≫ (homEquiv ψ).app j)
  rw [← curry_natural_left, BraidedCategory.braiding_naturality_right_assoc]

/-- Composition of a map into a mapping space corresponds to restriction of the cotensor. -/
theorem cotensorEquiv_comp {K : SSet.{u}} (i : K ⟶ L) (ψ : L ⟶ mapSpace X Z) :
    cotensorEquiv K (i ≫ ψ) =
      cotensorEquiv L ψ ≫ Functor.whiskerLeft Z (MonoidalClosed.pre i) := by
  ext j : 2
  change curry ((β_ K (X.obj j)).hom ≫ (X.obj j ◁ i) ≫ (homEquiv ψ).app j) =
    curry ((β_ L (X.obj j)).hom ≫ (homEquiv ψ).app j) ≫ (MonoidalClosed.pre i).app (Z.obj j)
  rw [curry_pre_app, BraidedCategory.braiding_naturality_left_assoc]

/-- Lifting against restriction of mapping spaces is lifting against the restriction of
cotensors. -/
theorem hasLiftingProperty_precomp_iff (i : B ⟶ L) (f : X ⟶ X') :
    HasLiftingProperty i (precomp f Z) ↔
      HasLiftingProperty f (Functor.whiskerLeft Z (MonoidalClosed.pre i)) := by
  constructor
  · intro h
    refine ⟨fun {u v} w ↦ ?_⟩
    have sq : CommSq ((cotensorEquiv B).symm v) i (precomp f Z) ((cotensorEquiv L).symm u) :=
      ⟨(cotensorEquiv B).injective (by
        rw [cotensorEquiv_precomp, cotensorEquiv_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply, w.w])⟩
    refine CommSq.HasLift.mk' ⟨cotensorEquiv L sq.lift, ?_, ?_⟩
    · rw [← cotensorEquiv_precomp, sq.fac_right, Equiv.apply_symm_apply]
    · rw [← cotensorEquiv_comp, sq.fac_left, Equiv.apply_symm_apply]
  · intro h
    refine ⟨fun {u v} w ↦ ?_⟩
    have sq : CommSq (cotensorEquiv L v) f (Functor.whiskerLeft Z (MonoidalClosed.pre i))
        (cotensorEquiv B u) :=
      ⟨by rw [← cotensorEquiv_comp, ← cotensorEquiv_precomp, w.w]⟩
    refine CommSq.HasLift.mk' ⟨(cotensorEquiv L).symm sq.lift, ?_, ?_⟩
    · exact (cotensorEquiv B).injective (by
        rw [cotensorEquiv_comp, Equiv.apply_symm_apply, sq.fac_right])
    · exact (cotensorEquiv L).injective (by
        rw [cotensorEquiv_precomp, Equiv.apply_symm_apply, sq.fac_left])

/-- The maps along which restriction lifts against given maps are saturated. -/
theorem rlp_precomp_of_llp_rlp {I : MorphismProperty (J ⥤ SSet.{u})}
    {W : MorphismProperty SSet.{u}}
    (hI : ∀ ⦃S T : J ⥤ SSet.{u}⦄ (f : S ⟶ T), I f → W.rlp (precomp f Z))
    {η : X ⟶ X'} (hη : I.rlp.llp η) : W.rlp (precomp η Z) := fun _ _ i hi ↦
  (hasLiftingProperty_precomp_iff i η).2
    (hη _ fun _ _ f hf ↦ (hasLiftingProperty_precomp_iff i f).1 (hI f hf i hi))

/-- Restriction of mapping spaces turns pushouts into pullbacks. -/
theorem isPullback_precomp {P Q R S : J ⥤ SSet.{u}} {a : P ⟶ Q} {b : P ⟶ R} {c : Q ⟶ S}
    {d : R ⟶ S} (sq : IsPushout a b c d) (Z : J ⥤ SSet.{u}) :
    IsPullback (precomp c Z) (precomp d Z) (precomp a Z) (precomp b Z) := by
  have w : precomp c Z ≫ precomp a Z = precomp d Z ≫ precomp b Z :=
    (cotensorEquiv _).injective (by
      rw [← Category.id_comp (precomp c Z), ← Category.id_comp (precomp d Z)]
      simp only [Category.assoc]
      rw [← Category.assoc, ← Category.assoc (𝟙 _) (precomp d Z), cotensorEquiv_precomp,
        cotensorEquiv_precomp, cotensorEquiv_precomp, cotensorEquiv_precomp, ← Category.assoc,
        ← Category.assoc, sq.w])
  refine .of_isLimit' ⟨w⟩ (PullbackCone.IsLimit.mk w
    (fun s ↦ (cotensorEquiv s.pt).symm (sq.desc (cotensorEquiv s.pt s.fst)
      (cotensorEquiv s.pt s.snd) (by
        rw [← cotensorEquiv_precomp, ← cotensorEquiv_precomp, s.condition])))
    (fun s ↦ (cotensorEquiv s.pt).injective ?_) (fun s ↦ (cotensorEquiv s.pt).injective ?_)
    fun s m hm hm' ↦ (cotensorEquiv s.pt).injective (sq.hom_ext ?_ ?_))
  · rw [cotensorEquiv_precomp, Equiv.apply_symm_apply, sq.inl_desc]
  · rw [cotensorEquiv_precomp, Equiv.apply_symm_apply, sq.inr_desc]
  · rw [← cotensorEquiv_precomp, hm, Equiv.apply_symm_apply, sq.inl_desc]
  · rw [← cotensorEquiv_precomp, hm', Equiv.apply_symm_apply, sq.inr_desc]

/-- Natural families out of an iterated tensor are those out of the tensor with a product. -/
noncomputable def assocEquiv (X Z : J ⥤ SSet.{u}) (K C : SSet.{u}) :
    ((X ⋙ tensorRight K) ⋙ tensorRight C ⟶ Z) ≃ (X ⋙ tensorRight (K ⊗ C) ⟶ Z) where
  toFun φ :=
    { app := fun j ↦ (α_ (X.obj j) K C).inv ≫ φ.app j
      naturality := fun i j a ↦ by
        change X.map a ▷ (K ⊗ C) ≫ _ = _
        rw [associator_inv_naturality_left_assoc, Category.assoc]
        exact congrArg _ (φ.naturality a) }
  invFun ψ :=
    { app := fun j ↦ (α_ (X.obj j) K C).hom ≫ ψ.app j
      naturality := fun i j a ↦ by
        change X.map a ▷ K ▷ C ≫ _ = _
        rw [associator_naturality_left_assoc, Category.assoc]
        exact congrArg _ (ψ.naturality a) }
  left_inv φ := NatTrans.ext (funext fun j ↦ Iso.hom_inv_id_assoc _ _)
  right_inv ψ := NatTrans.ext (funext fun j ↦ Iso.inv_hom_id_assoc _ _)

/-- Maps into a mapping space out of a tensor are maps out of the product into a mapping
space. -/
noncomputable def tensorEquiv (X Z : J ⥤ SSet.{u}) (K C : SSet.{u}) :
    (C ⟶ mapSpace (X ⋙ tensorRight K) Z) ≃ (K ⊗ C ⟶ mapSpace X Z) :=
  homEquiv.trans ((assocEquiv X Z K C).trans homEquiv.symm)

/-- The maps out of tensors corresponding under the tensor correspondence. -/
theorem homEquiv_tensorEquiv {K C : SSet.{u}} (ψ : C ⟶ mapSpace (X ⋙ tensorRight K) Z) (j : J) :
    (homEquiv (tensorEquiv X Z K C ψ)).app j = (α_ (X.obj j) K C).inv ≫ (homEquiv ψ).app j := by
  simp [tensorEquiv, assocEquiv]

/-- The tensor correspondence is natural in the diagram. -/
theorem tensorEquiv_precomp (f : X ⟶ X') {K C : SSet.{u}}
    (ψ : C ⟶ mapSpace (X' ⋙ tensorRight K) Z) :
    tensorEquiv X Z K C (ψ ≫ precomp (Functor.whiskerRight f (tensorRight K)) Z) =
      tensorEquiv X' Z K C ψ ≫ precomp f Z := by
  refine homEquiv.injective (NatTrans.ext (funext fun j ↦ ?_))
  rw [homEquiv_tensorEquiv]
  change (α_ (X.obj j) K C).inv ≫ f.app j ▷ K ▷ C ≫ (homEquiv ψ).app j =
    f.app j ▷ (K ⊗ C) ≫ (homEquiv (tensorEquiv X' Z K C ψ)).app j
  rw [homEquiv_tensorEquiv, associator_inv_naturality_left_assoc]

/-- The tensor correspondence is natural in the simplicial sets. -/
theorem tensorEquiv_comp {K K' C C' : SSet.{u}} (i : K ⟶ K') (j : C ⟶ C')
    (ψ : C' ⟶ mapSpace (X ⋙ tensorRight K') Z) :
    tensorEquiv X Z K C
        (j ≫ ψ ≫ precomp (Functor.whiskerLeft X ((tensoringRight SSet.{u}).map i)) Z) =
      (i ⊗ₘ j) ≫ tensorEquiv X Z K' C' ψ := by
  refine homEquiv.injective (NatTrans.ext (funext fun x ↦ ?_))
  rw [homEquiv_tensorEquiv]
  change (α_ (X.obj x) K C).inv ≫ (X.obj x ⊗ K) ◁ j ≫ (X.obj x ◁ i) ▷ C' ≫ (homEquiv ψ).app x =
    X.obj x ◁ (i ⊗ₘ j) ≫ (homEquiv (tensorEquiv X Z K' C' ψ)).app x
  rw [homEquiv_tensorEquiv, MonoidalCategory.tensorHom_def', MonoidalCategory.whiskerLeft_comp,
    Category.assoc, associator_inv_naturality_middle_assoc, associator_inv_naturality_right_assoc]

/-- The source of the pushout-product of a map of diagrams and a map of simplicial sets. -/
noncomputable abbrev boxObj (f : X ⟶ X') (i : B ⟶ L) : J ⥤ SSet.{u} :=
  pushout (Functor.whiskerLeft X ((tensoringRight SSet.{u}).map i))
    (Functor.whiskerRight f (tensorRight B))

/-- The pushout-product of a map of diagrams and a map of simplicial sets. -/
noncomputable def box (f : X ⟶ X') (i : B ⟶ L) : boxObj f i ⟶ X' ⋙ tensorRight L :=
  pushout.desc (Functor.whiskerRight f (tensorRight L))
    (Functor.whiskerLeft X' ((tensoringRight SSet.{u}).map i))
    (by ext j : 2; exact (whisker_exchange (f.app j) i).symm)

/-- If a map to a diagram extends along the pushout-product, restriction lifts against the second
factor. -/
theorem hasLiftingProperty_of_box (f : X ⟶ X') (i : B ⟶ L)
    (h : ∀ u : boxObj f i ⟶ Z, ∃ v, box f i ≫ v = u) :
    HasLiftingProperty i (precomp f Z) := by
  refine ⟨fun {u v} w ↦ ?_⟩
  obtain ⟨l, hl⟩ := h (pushout.desc (homEquiv v) (homEquiv u)
    (by rw [← homEquiv_comp, ← w.w]; rfl))
  refine CommSq.HasLift.mk' ⟨homEquiv.symm l, homEquiv.injective ?_, homEquiv.injective ?_⟩
  · rw [homEquiv_comp, Equiv.apply_symm_apply]
    have := pushout.inr _ _ ≫= hl
    rwa [box, pushout.inr_desc_assoc, pushout.inr_desc] at this
  · change Functor.whiskerRight f (tensorRight L) ≫ homEquiv (homEquiv.symm l) = _
    rw [Equiv.apply_symm_apply]
    have := pushout.inl _ _ ≫= hl
    rwa [box, pushout.inl_desc_assoc, pushout.inl_desc] at this

open SSet.Subcomplex in
/-- Restriction along a pushout-product with a subcomplex inclusion lifts against a subcomplex
inclusion when restriction along the diagram factor lifts against their union product. -/
theorem hasLiftingProperty_precomp_box (f : X ⟶ X') (A : L.Subcomplex) {M : SSet.{u}}
    (C : M.Subcomplex) (h : HasLiftingProperty (A.unionProd C).ι (precomp f Z)) :
    HasLiftingProperty C.ι (precomp (box f A.ι) Z) := by
  refine ⟨fun {u v} w ↦ ?_⟩
  let v₁ := tensorEquiv X Z L M (v ≫ precomp (pushout.inl _ _) Z)
  let v₂ := tensorEquiv X' Z A M (v ≫ precomp (pushout.inr _ _) Z)
  let u' := tensorEquiv X' Z L C u
  have hL : precomp (box f A.ι) Z ≫ precomp (pushout.inl _ _) Z =
      precomp (Functor.whiskerRight f (tensorRight L)) Z := by
    rw [← precomp_comp, box, pushout.inl_desc]
  have hA : precomp (box f A.ι) Z ≫ precomp (pushout.inr _ _) Z =
      precomp (Functor.whiskerLeft X' ((tensoringRight SSet.{u}).map A.ι)) Z := by
    rw [← precomp_comp, box, pushout.inr_desc]
  have hu : A.ι ▷ C.toSSet ≫ u' = A.toSSet ◁ C.ι ≫ v₂ := by
    have h₁ := tensorEquiv_comp A.ι (𝟙 C.toSSet) u
    have h₂ := tensorEquiv_comp (X := X') (Z := Z) (𝟙 A.toSSet) C.ι
      (v ≫ precomp (pushout.inr _ _) Z)
    rw [tensorHom_id] at h₁
    rw [id_tensorHom] at h₂
    rw [← h₁, ← h₂, Category.id_comp, ← hA, reassoc_of% w.w]
    congr 2
  let g := (unionProd.isPushout A C).desc u' v₂ hu
  have key : g ≫ precomp f Z = (A.unionProd C).ι ≫ v₁ := by
    refine (unionProd.isPushout A C).hom_ext ?_ ?_
    · rw [IsPushout.inl_desc_assoc, unionProd.ι₁_ι_assoc, ← tensorEquiv_precomp,
        ← hL, reassoc_of% w.w]
      have h₂ := tensorEquiv_comp (X := X) (Z := Z) (𝟙 L) C.ι
        (v ≫ precomp (pushout.inl _ _) Z)
      rw [id_tensorHom] at h₂
      rw [← h₂]
      congr 2
    · rw [IsPushout.inr_desc_assoc, unionProd.ι₂_ι_assoc, ← tensorEquiv_precomp]
      have h₁ := tensorEquiv_comp (X := X) (Z := Z) A.ι (𝟙 M)
        (v ≫ precomp (pushout.inl _ _) Z)
      rw [tensorHom_id] at h₁
      rw [← h₁, Category.id_comp, Category.assoc, Category.assoc, ← precomp_comp,
        ← precomp_comp, pushout.condition]
  have sq : CommSq g (A.unionProd C).ι (precomp f Z) v₁ := ⟨key⟩
  refine CommSq.HasLift.mk' ⟨(tensorEquiv X' Z L M).symm sq.lift, ?_, ?_⟩
  · refine (tensorEquiv X' Z L C).injective ?_
    have h₂ := tensorEquiv_comp (X := X') (Z := Z) (𝟙 L) C.ι
      ((tensorEquiv X' Z L M).symm sq.lift)
    rw [id_tensorHom, Equiv.apply_symm_apply, show Functor.whiskerLeft X'
      ((tensoringRight SSet.{u}).map (𝟙 L)) = 𝟙 _ by ext j : 2; simp, precomp_id,
      Category.comp_id] at h₂
    rw [h₂, ← unionProd.ι₁_ι A C, Category.assoc, sq.fac_left, IsPushout.inl_desc]
  · refine (isPullback_precomp (IsPushout.of_hasPushout _ _) Z).hom_ext ?_ ?_
    · rw [Category.assoc, hL]
      refine (tensorEquiv X Z L M).injective ?_
      rw [tensorEquiv_precomp, Equiv.apply_symm_apply, sq.fac_right]
    · rw [Category.assoc, hA]
      refine (tensorEquiv X' Z A M).injective ?_
      have h₁ := tensorEquiv_comp (X := X') (Z := Z) A.ι (𝟙 M)
        ((tensorEquiv X' Z L M).symm sq.lift)
      rw [tensorHom_id, Category.id_comp, Equiv.apply_symm_apply] at h₁
      rw [h₁, ← unionProd.ι₂_ι A C, Category.assoc, sq.fac_left, IsPushout.inr_desc]

end Canon.mapSpace
