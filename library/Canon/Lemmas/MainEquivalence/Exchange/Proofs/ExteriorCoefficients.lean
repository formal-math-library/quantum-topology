import Canon.Lemmas.MainEquivalence.Crystals.Proofs.SchemePoints
import Canon.Lemmas.MainEquivalence.Exchange.ProductAlgebras
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.ExteriorColours
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.ProductCoefficients

/-!
# Coefficients in terms of exterior products

Let `Spec A` be smooth over `Spec S` and let `ψ` be a function on it.  One compact crystal on
`Spec A` sees whether the coefficient of a crystal for `ψ` over `Spec S` is zero.  Its exterior
products with the crystals on a smooth affine scheme `Spec B` see the coefficients of crystals on
`Spec B × Spec A` over `Spec B × Spec S`.

## Main definitions

* `SatakeTheory.MainEquivalence.HasNoCoefficientAlong`: crystals on a product `T × Spec A` that have
  no coefficient along a map `Spec B ⟶ T`.

## Main results

* `SatakeTheory.MainEquivalence.exists_exterior_coefficient`: the compact crystal.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedGeometry MonoidalCategory
  CartesianMonoidalCategory LanglandsSpectral InfinityCat InfinityCat.Operators
open DerivedGeometry.ClassicalPrestack (ofFunctor)
open DerivedGeometry.Prestack (schemeDeRham isStableCategory_qcoh)
open LanglandsStatement (testScheme testHom)
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint SatakeTheory.CoarseFunctor.Frame
open Algebra.TensorProduct (productMap)
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

namespace SatakeTheory.MainEquivalence

/-- A spectrum is a product if the algebra is a tensor product. -/
theorem isIso_lift_testHom {k : Type u} [Field k] {R A A' : CommAlgCat.{u} k} {a : R ⟶ A'}
    {s : A ⟶ A'} (h : Function.Bijective (productMap a.hom s.hom)) :
    IsIso (lift (testHom a) (testHom s)) := by
  have : PreservesLimitsOfSize.{0, 0} (algSpec (CommRingCat.of k)) := preservesLimitsOfSize_algSpec
  have sq := (CommAlgCat.isPushout_of_bijective_productMap h).op.flip.map (algSpec (.of k))
  let c := isProductOfIsTerminalIsPullback _ _ _ _
    (CommAlgCat.isInitialSelf.op.isTerminalObj (algSpec (.of k))) sq.isLimit
  let e := c.conePointUniqueUpToIso (tensorProductIsBinaryProduct (testScheme R) (testScheme A))
  have he : lift (testHom a) (testHom s) = e.hom := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · exact (lift_fst _ _).trans (c.conePointUniqueUpToIso_hom_comp _ ⟨.left⟩).symm
    · exact (lift_snd _ _).trans (c.conePointUniqueUpToIso_hom_comp _ ⟨.right⟩).symm
  rw [he]
  infer_instance

variable {k : Type u} [Field k] [CharZero k]

/-- Inverse images along isomorphisms are equivalences. -/
theorem isEquivalence_colourPullback_of_isIso {X Y : Prestack k} (f : X ⟶ Y) [IsIso f] :
    (colourPullback f).IsEquivalence := by
  obtain ⟨i, -⟩ := exists_colourPullback_id (IsIso.hom_inv_id f)
  obtain ⟨j, -⟩ := exists_colourPullback_id (IsIso.inv_hom_id f)
  exact (CategoryTheory.Equivalence.mk (colourPullback f) (colourPullback (inv f)) j.symm
    i).isEquivalence_functor

/-- Inverse images along identities. -/
theorem nonempty_colourPullback_id (X : Prestack k) :
    Nonempty (colourPullback (𝟙 X) ≅ 𝟭 (sheafColours X)) := by
  obtain ⟨i, -⟩ := exists_colourPullback_id (Category.comp_id (𝟙 X))
  exact ⟨(colourPullbackIso (Category.comp_id (𝟙 X))).symm ≪≫ i⟩

/-- The inverse image of crystals along a map of affine schemes. -/
abbrev affinePullback {A B : CommAlgCat.{u} k} (f : A ⟶ B) :
    sheafColours ((schemeDeRham k).obj (testScheme A)) ⥤
      sheafColours ((schemeDeRham k).obj (testScheme B)) :=
  colourPullback ((schemeDeRham k).map (testHom f))

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

section Points

variable {W : Over (Spec (CommRingCat.of k))} {A : CommAlgCat.{u} k} [Algebra.Smooth k A]
  (i : testScheme A ⟶ W)

/-- The complex of a crystal on a scheme at a map from a smooth affine scheme. -/
theorem nonempty_chartComplex_colour_iso (M : SchemeCrystals W) :
    Nonempty ((moduleCrystalColour k A).obj ((chartComplex (schemePoint i)).obj M) ≅
      (colourPullback ((schemeDeRham k).map i)).obj
        ((toSheafColours ((schemeDeRham k).obj W)).obj M)) := by
  have h : (chartComplex (schemePoint i)).obj M =
      (moduleCrystal k A).inv.obj ((schemeInverse i).obj M) :=
    congrArg (fun t => (moduleCrystal k A).inv.obj
      ((StableHomotopy.map _ (isStableCategory_qcoh _) t).obj M)) (pointRestriction_schemePoint i)
  let c : (moduleCrystal k A).obj ((moduleCrystal k A).inv.obj ((schemeInverse i).obj M)) ≅
    (schemeInverse i).obj M := (moduleCrystal k A).asEquivalence.counitIso.app _
  rw [h]
  exact ⟨(toSheafColours ((deRhamSpec k).obj (op (CommAlgCat.of k A)))).mapIso c ≪≫
    (toSheafColoursIso ((schemeDeRham k).map i)).app M⟩

/-- Maps to a crystal on an affine scheme are maps to its complex. -/
theorem subsingleton_hom_chartComplex_iff [IsIso i] {M : SchemeCrystals W}
    {Y : sheafColours ((schemeDeRham k).obj W)}
    {X : DerivedCategory (ModuleCat.{u} (differentialOperators k A))}
    (e : (colourPullback ((schemeDeRham k).map i)).obj Y ≅ (moduleCrystalColour k A).obj X) :
    Subsingleton (X ⟶ (chartComplex (schemePoint i)).obj M) ↔
      Subsingleton (Y ⟶ (toSheafColours ((schemeDeRham k).obj W)).obj M) := by
  have := isEquivalence_colourPullback_of_isIso ((schemeDeRham k).map i)
  obtain ⟨e'⟩ := nonempty_chartComplex_colour_iso i M
  have h₁ := (Functor.FullyFaithful.ofFullyFaithful (moduleCrystalColour k A)).homEquiv
    (X := X) (Y := (chartComplex (schemePoint i)).obj M)
  have h₂ := (Functor.FullyFaithful.ofFullyFaithful
    (colourPullback ((schemeDeRham k).map i))).homEquiv (X := Y) (Y := (toSheafColours _).obj M)
  exact h₁.subsingleton_congr.trans ((e.symm.homCongr e').subsingleton_congr.trans
    h₂.subsingleton_congr.symm)

end Points

/-- No maps from twisted inverse images. -/
theorem subsingleton_hom_of_isZero_directImage {S A : Type u} [CommRing S] [Algebra k S]
    [Algebra.Smooth k S] [CommRing A] [Algebra k A] (f : S →ₐ[k] A) (ψ : A)
    {M : DerivedCategory (ModuleCat.{u} (differentialOperators k A))}
    (h : IsZero ((directImage f).obj ((exponentialTwist ψ).obj M)))
    (K : DerivedCategory (ModuleCat.{u} (differentialOperators k S))) :
    Subsingleton ((exponentialTwist ψ).inv.obj ((derivedPullback f).obj K) ⟶ M) := by
  let adj : derivedPullback f ⋙ (exponentialTwist (k := k) ψ).inv ⊣
      exponentialTwist ψ ⋙ directImage f :=
    (directImageAdjunction f).comp (exponentialTwist ψ).asEquivalence.symm.toAdjunction
  exact (adj.homEquiv K M).subsingleton_congr.2 ⟨fun a b => h.eq_of_tgt a b⟩

/-- Tensor products with an inverse twist. -/
theorem nonempty_tensor_twist_inv {A : Type u} [CommRing A] [Algebra k A] [Algebra.Smooth k A]
    (ψ : A) {L : sheafColours ((deRhamSpec k).obj (op (CommAlgCat.of k A)))}
    {F K : DerivedCategory (ModuleCat.{u} (differentialOperators k A))}
    (e : L ⊗ (moduleCrystalColour k A).obj F ≅ (moduleCrystalColour k A).obj K) :
    Nonempty (L ⊗ (moduleCrystalColour k A).obj ((exponentialTwist ψ).inv.obj F) ≅
      (moduleCrystalColour k A).obj ((exponentialTwist ψ).inv.obj K)) := by
  obtain ⟨P, hP⟩ := exists_tensor_exponentialTwist (k := k) ψ
  let E := exponentialTwist (k := k) ψ
  let V := moduleCrystalColour k A
  let K' := V.objPreimage (L ⊗ V.obj (E.inv.obj F))
  let e' : V.obj K' ≅ L ⊗ V.obj (E.inv.obj F) := V.objObjPreimageIso _
  obtain ⟨i⟩ := hP K'
  obtain ⟨j⟩ := hP (E.inv.obj F)
  let c : E.obj (E.inv.obj F) ≅ F := E.asEquivalence.counitIso.app F
  let a : V.obj (E.obj K') ≅ V.obj K := i ≪≫ whiskerLeftIso P e' ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (β_ P L) _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso L (j.symm ≪≫ V.mapIso c) ≪≫ e
  exact ⟨e'.symm ≪≫ V.mapIso (E.asEquivalence.unitIso.app K' ≪≫ E.inv.mapIso (V.preimageIso a))⟩

section Exterior

variable {R S A S' A' : CommAlgCat.{u} k} [Algebra.Smooth k S] [Algebra.Smooth k A]
  [Algebra.Smooth k S'] [Algebra.Smooth k A'] {f : S ⟶ A} {i : R ⟶ S'} {j : S ⟶ S'} {g : S' ⟶ A'}
  {s : A ⟶ A'} {ψ : A}

/-- Inverse images of twisted complexes. -/
theorem nonempty_derivedPullback_twist_inv (w : j ≫ g = f ≫ s)
    (D : DerivedCategory (ModuleCat.{u} (differentialOperators k S))) :
    Nonempty ((derivedPullback s.hom).obj ((exponentialTwist ψ).inv.obj
        ((derivedPullback f.hom).obj D)) ≅
      (exponentialTwist (s.hom ψ)).inv.obj ((derivedPullback g.hom).obj
        ((derivedPullback j.hom).obj D))) := by
  let E := exponentialTwist (k := k) ψ
  let E' := exponentialTwist (k := k) (s.hom ψ)
  obtain ⟨b₁⟩ := nonempty_exponentialTwist_comp_derivedPullback s.hom ψ
  let X := (derivedPullback f.hom).obj D
  have hw : s.hom.comp f.hom = g.hom.comp j.hom := congrArg CommAlgCat.Hom.hom w.symm
  let b₂ : (derivedPullback s.hom).obj X ≅
      (derivedPullback g.hom).obj ((derivedPullback j.hom).obj D) :=
    (derivedPullbackComp f.hom s.hom).app D ≪≫ eqToIso (by rw [hw]) ≪≫
      (derivedPullbackComp j.hom g.hom).symm.app D
  exact ⟨E'.asEquivalence.unitIso.app _ ≪≫ E'.inv.mapIso (b₁.symm.app (E.inv.obj X) ≪≫
      (derivedPullback s.hom).mapIso (E.asEquivalence.counitIso.app X) ≪≫ b₂)⟩

/-- Exterior products at a point of the product. -/
def exteriorPointIso {Z : Over (Spec (CommRingCat.of k))} {v : testScheme A' ⟶ testScheme R ⊗ Z}
    (h₁ : v ≫ fst _ _ = testHom (i ≫ g)) {c : testScheme A' ⟶ Z} (h₂ : v ≫ snd _ _ = c)
    (N : sheafColours ((schemeDeRham k).obj (testScheme R)))
    (C : sheafColours ((schemeDeRham k).obj Z)) :
    (colourPullback ((schemeDeRham k).map v)).obj (exteriorColours N C) ≅
      (affinePullback g).obj ((affinePullback i).obj N) ⊗
        (colourPullback ((schemeDeRham k).map c)).obj C :=
  (Functor.Monoidal.μIso (colourPullback ((schemeDeRham k).map v)) _ _).symm ≪≫ β_ _ _ ≪≫
    ((colourPullbackIso (by
        rw [← Functor.map_comp, h₁, ← Functor.map_comp, ← Functor.map_comp, ← op_comp])).app N ≪≫
      (colourPullbackIso rfl).symm.app N ⊗ᵢ
      (colourPullbackIso (by rw [← Functor.map_comp, h₂])).app C)

/-- **Exterior products with a twisted inverse image** are twisted inverse images. -/
theorem exists_exterior_iso (w : j ≫ g = f ≫ s) {v : testScheme A' ⟶ testScheme R ⊗ testScheme A}
    (h₁ : v ≫ fst _ _ = testHom (i ≫ g)) (h₂ : v ≫ snd _ _ = testHom s)
    (N : sheafColours ((schemeDeRham k).obj (testScheme R)))
    (D : DerivedCategory (ModuleCat.{u} (differentialOperators k S))) :
    ∃ K : DerivedCategory (ModuleCat.{u} (differentialOperators k S')),
      Nonempty ((colourPullback ((schemeDeRham k).map v)).obj (exteriorColours N
          ((moduleCrystalColour k A).obj
            ((exponentialTwist ψ).inv.obj ((derivedPullback f.hom).obj D)))) ≅
        (moduleCrystalColour k A').obj ((exponentialTwist (s.hom ψ)).inv.obj
          ((derivedPullback g.hom).obj K))) := by
  let V := moduleCrystalColour k S'
  let L := (affinePullback i).obj N
  let D' := (derivedPullback j.hom).obj D
  let K := V.objPreimage (L ⊗ V.obj D')
  let a := derivedPullbackCompColours g.hom
  obtain ⟨t⟩ := nonempty_tensor_twist_inv (s.hom ψ) (L := (affinePullback g).obj L)
    (F := (derivedPullback g.hom).obj D') (K := (derivedPullback g.hom).obj K)
    (whiskerLeftIso _ (a.app D') ≪≫ Functor.Monoidal.μIso (affinePullback g) _ _ ≪≫
      (affinePullback g).mapIso (V.objObjPreimageIso (L ⊗ V.obj D')).symm ≪≫ a.symm.app K)
  obtain ⟨b⟩ := nonempty_derivedPullback_twist_inv (ψ := ψ) w D
  exact ⟨K, ⟨exteriorPointIso h₁ h₂ N _ ≪≫ whiskerLeftIso _
    ((derivedPullbackCompColours s.hom).symm.app _ ≪≫ (moduleCrystalColour k A').mapIso b) ≪≫ t⟩⟩

end Exterior

variable {T : Over (Spec (CommRingCat.of k))} {S A : CommAlgCat.{u} k} [Algebra.Smooth k S]

/-- A crystal `G` on `T × Spec A`, where `Spec A` lies over `Spec S`, **has no coefficient along** a
map `b : Spec B ⟶ T`: for the function `ψ` the coefficient over `B ⊗ S` of its restriction to
`Spec B × Spec A` is zero. -/
def HasNoCoefficientAlong (f : S ⟶ A) (ψ : A) (G : SchemeCrystals (T ⊗ testScheme A))
    {B : CommAlgCat.{u} k} (b : testScheme B ⟶ T) : Prop :=
  ∃ (S' A' : CommAlgCat.{u} k) (i : B ⟶ S') (j : S ⟶ S') (g : S' ⟶ A') (s : A ⟶ A')
    (_ : Algebra.Smooth k S') (h : Algebra.Smooth k A'), j ≫ g = f ≫ s ∧
      Function.Bijective (productMap i.hom j.hom) ∧
      Function.Bijective (productMap (i ≫ g).hom s.hom) ∧
      haveI : Algebra.Smooth k ((ofFunctor ((Scheme.schemePoints (.of k)).obj
        (T ⊗ testScheme A))).p.obj ⟨A', lift (testHom (i ≫ g) ≫ b) (testHom s)⟩) := h
      IsZero ((coefficient (X := ofFunctor ((Scheme.schemePoints (.of k)).obj (T ⊗ testScheme A)))
        ⟨A', lift (testHom (i ≫ g) ≫ b) (testHom s)⟩ g.hom (s.hom ψ)).obj G)

/-- **Coefficients along smooth maps in terms of exterior products**: one compact crystal `C` sees
whether coefficients are zero, also on products with smooth affine schemes. -/
theorem exists_exterior_coefficient [hA : Algebra.Smooth k A] (f : S ⟶ A)
    (hf : f.hom.toRingHom.Smooth) (ψ : A) :
    ∃ C : SchemeCrystals (testScheme A), factorsFiniteSums.{u} _ C ∧
      (∀ M : SchemeCrystals (testScheme A),
        haveI : Algebra.Smooth k ((ofFunctor ((Scheme.schemePoints (.of k)).obj
          (testScheme A))).p.obj ⟨A, 𝟙 _⟩) := hA
        (∀ n : ℤ, Subsingleton (C ⟶ M⟦n⟧)) →
          IsZero ((coefficient (X := ofFunctor ((Scheme.schemePoints (.of k)).obj (testScheme A)))
            ⟨A, 𝟙 _⟩ f.hom ψ).obj M)) ∧
      ∀ (R : CommAlgCat.{u} k) [Algebra.Smooth k R]
        (G : SchemeCrystals (testScheme R ⊗ testScheme A)),
        HasNoCoefficientAlong f ψ G (𝟙 (testScheme R)) → ∀ N,
          Subsingleton (exteriorColours N ((toSheafColours _).obj C) ⟶
            (toSheafColours _).obj G) := by
  let D := ModuleCat.of (differentialOperators k S) (differentialOperators k S)
  let K₀ := (DerivedCategory.singleFunctor _ 0).obj D
  let C₀ := (exponentialTwist (k := k) ψ).inv.obj ((derivedPullback f.hom).obj K₀)
  let adj : derivedPullback f.hom ⋙ (exponentialTwist (k := k) ψ).inv ⊣
      exponentialTwist ψ ⋙ directImage f.hom :=
    (directImageAdjunction f.hom).comp (exponentialTwist ψ).asEquivalence.symm.toAdjunction
  let Φ : DerivedCategory (ModuleCat.{u} (differentialOperators k A)) ⥤
    SchemeCrystals (testScheme A) := moduleCrystal k A
  refine ⟨Φ.obj C₀, ?_, fun M h => ?_, fun R _ G ⟨S', A', i, j, g, s, _, _, w, _, h₂, h₃⟩ N => ?_⟩
  · have : Φ.IsEquivalence := isEquivalence_moduleCrystal k A
    have : Φ.asEquivalence.inverse.Additive := Functor.additive_of_preserves_binary_products _
    have : (exponentialTwist (k := k) ψ).Additive := Functor.additive_of_preserves_binary_products _
    have (J : Type u) : PreservesColimitsOfShape (Discrete J) (directImage f.hom) :=
      preservesCoproducts_directImage f.hom hf J
    exact Triangulated.factorsFiniteSums_obj Φ.asEquivalence.toAdjunction
      (Triangulated.factorsFiniteSums_obj adj DerivedCategory.factorsFiniteSums_free)
  · refine (isZero_obj_iff_subsingleton adj _).2 fun n => ?_
    let V : SchemeCrystals (testScheme A) ⥤ sheafColours ((schemeDeRham k).obj (testScheme A)) :=
      toSheafColours _
    have : V.IsEquivalence := isEquivalence_underlyingToColours (sheafTensor _)
    obtain ⟨i⟩ := nonempty_chartComplex_shift_iso (schemePoint (𝟙 (testScheme A))) M n
    obtain ⟨j⟩ := nonempty_colourPullback_id ((schemeDeRham k).obj (testScheme A))
    rw [← CategoryTheory.Functor.map_id] at j
    exact ((Iso.refl _).homCongr i).subsingleton_congr.1
      ((subsingleton_hom_chartComplex_iff (𝟙 (testScheme A)) (j.app (V.obj (Φ.obj C₀)))).2
        ((Functor.FullyFaithful.ofFullyFaithful V).homEquiv.subsingleton_congr.1 (h n)))
  · have : IsIso (lift (testHom (i ≫ g) ≫ 𝟙 (testScheme R)) (testHom s)) := by
      rw [Category.comp_id]
      exact isIso_lift_testHom h₂
    obtain ⟨K, ⟨e⟩⟩ := exists_exterior_iso (ψ := ψ) w
      ((lift_fst _ _).trans (Category.comp_id _)) (lift_snd _ (testHom s)) N K₀
    exact (subsingleton_hom_chartComplex_iff _ e).1
      (subsingleton_hom_of_isZero_directImage g.hom (s.hom ψ) h₃ K)

end SatakeTheory.MainEquivalence

end
