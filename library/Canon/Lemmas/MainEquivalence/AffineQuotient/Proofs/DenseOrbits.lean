import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.NonzeroProducts
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.OrbitPoints
import Canon.Lemmas.MainEquivalence.Reducible.HorizontalIdeals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.SheafPullback

/-!
# Sections that vanish at a point of a dense orbit

Let a connected reductive group act on an affine scheme, and let the orbit of a point be dense.  A
section of a vector bundle on the quotient that vanishes at this point is zero: the ideals of its
coefficients vanish on the orbit, so on the affine scheme, and sheaves on the quotient are direct
summands of direct images from there.

## Main results

* `MainEquivalence.IsAffineQuotient.exists_torsor_point`: the affine scheme is the torsor over its
  quotient.
* `MainEquivalence.IsAffineQuotient.eq_zero_of_map_eq_zero`: maps of sheaves on the quotient are
  determined on the affine scheme.
* `MainEquivalence.IsAffineQuotient.eq_zero_of_orbitMap`: sections that vanish at a point of a dense
  orbit.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits DerivedGeometry DerivedGeometry.Prestack SSet Opposite
  Simplicial InfinityCat MonoidalCategory Pretriangulated InfinityCat.LeftLocalization
open LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
  SatakeTheory.DerivedFoundations SatakeTheory.MainEquivalence.PointIdeals

namespace MainEquivalence

section Ideals

/-- An ideal is zero if its image under an isomorphism is. -/
theorem map_iso_eq_bot_iff {k : Type u} [CommRing k] {A B : CommAlgCat.{u} k} (i : A ≅ B)
    {I : Ideal A} : I.map i.hom.hom = ⊥ ↔ I = ⊥ :=
  Ideal.map_eq_bot_iff_of_injective (f := i.hom.hom) (CommAlgCat.algEquivOfIso i).injective

/-- An ideal carried by an edge over an injective map is zero if its image is. -/
theorem eq_bot_of_edge {k : Type u} [Field k] {W : SSet.{u + 1}} {p : W ⟶ animatedAlgebras k}
    {J : ∀ z : W _⦋0⦌, Ideal (pointRing (animatedAlgebras.piZero k) p z)}
    (hJ : ∀ ⦃z z' : W _⦋0⦌⦄ (e : Edge z z'),
      (J z).map (pointMap (animatedAlgebras.piZero k) p e).hom = J z')
    {x y : DiscretePoint p} (e : Edge x.pt y.pt)
    (he : Function.Injective (DiscretePoint.hom (x := x) (y := y) e).hom) (hy : J y.pt = ⊥) :
    J x.pt = ⊥ :=
  (map_iso_eq_bot_iff x.ringIso).1 ((Ideal.map_eq_bot_iff_of_injective he).1
    ((map_idealAt hJ e).trans ((map_iso_eq_bot_iff y.ringIso).2 hy)))

/-- At a point over a field an ideal is zero or the unit ideal. -/
theorem eq_bot_of_isField {k : Type u} [Field k] {W : SSet.{u + 1}} {p : W ⟶ animatedAlgebras k}
    (x : DiscretePoint p) (hx : IsField x.R)
    {I : Ideal (pointRing (animatedAlgebras.piZero k) p x.pt)} (hI : I ≠ ⊤) : I = ⊥ :=
  have := Ring.isField_iff_isSimpleOrder_ideal.1
    ((CommAlgCat.algEquivOfIso x.ringIso).toMulEquiv.isField hx)
  (eq_bot_or_eq_top I).resolve_right hI

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {Z : Prestack k} {c : AffineCoaction k H R}
  {ζ : (ClassicalPrestack.quotient (affineAction c)).animatedPoints ⟶ Z.obj}

/-- The map from a point of an affine scheme to a translate, in the quotient. -/
theorem nonempty_hom_orbitMap (c : AffineCoaction k H R) (v : R →ₐ[k] k) {B : CommAlgCat.{u} k}
    (g : H →ₐ[k] B) :
    Nonempty (quotientPoint c (.of k k) v ⟶ quotientPoint c B (g.comp (orbitMap c v))) :=
  ⟨ActedFunctor.QuotientPoint.Hom.mk (A := affineAction c) (CommAlgCat.ofHom (Algebra.ofId k B))
    (HopfAlgebra.Points.ofAlgHom k H g)
    (CommAlgCat.hom_ext (translate_ofId_comp (A := B) (v := v) g))⟩

/-- Ideals carried by edges vanish on the affine scheme if they are not the unit ideal at a point
with a dense orbit. -/
theorem eq_bot_of_injective_orbitMap {v : R →ₐ[k] k} (hv : Function.Injective (orbitMap c v))
    {J : ∀ z : Z.points _⦋0⦌, Ideal (pointRing (animatedAlgebras.piZero k) Z.proj z)}
    (hJ : ∀ ⦃z z' : Z.points _⦋0⦌⦄ (e : Edge z z'),
      (J z).map (pointMap (animatedAlgebras.piZero k) Z.proj e).hom = J z')
    (hx : J (imagePoint ζ (quotientPoint c (.of k k) v)) ≠ ⊤) :
    J (imagePoint ζ (quotientPoint c (.of k R) (AlgHom.id k R))) = ⊥ := by
  obtain ⟨d⟩ := nonempty_hom_orbitMap c v (B := .of k H) (AlgHom.id k H)
  rw [AlgHom.id_comp] at d
  refine eq_bot_of_edge hJ (x := discreteImage ζ (quotientPoint c (.of k R) (AlgHom.id k R)))
    (y := discreteImage ζ (quotientPoint c (.of k H) (orbitMap c v)))
    (imageEdge ζ (quotientPointMap c (B := .of k H) (orbitMap c v))) ?_ ?_
  · rw [hom_imageEdge]
    exact hv
  · refine (hJ (imageEdge ζ d)).symm.trans ?_
    rw [eq_bot_of_isField (discreteImage ζ (quotientPoint c (.of k k) v)) (Field.toIsField k) hx]
    exact Ideal.map_bot

end Ideals

variable {k : Type u} [Field k] [CharZero k] {Z : Prestack k}

section Units

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours

/-- The structure sheaf of an affine scheme that is not empty is not zero. -/
theorem id_unit_ne_zero {S : Prestack k} {A : CommAlgCat.{u} k} [Nontrivial A]
    {y : S.points _⦋0⦌} (hy : IsStronglyInitial y)
    (hA : S.proj.app _ y = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ A)) : 𝟙 (𝟙_ (ColoursQCoh hm S)) ≠ 0 := by
  obtain ⟨v, hv, hvA⟩ := SatakeTheory.Tori.exists_dgPoint_of_isStronglyInitial hy hA
  have hR : IsOverResolution v A :=
    hvA.trans (algebraVertex_algebraOf ((resolvedPoints k).app (op ⦋0⦌) (nerveEquiv.symm A)))
  intro h
  let L := toColours hm S
  obtain ⟨e⟩ := nonempty_toColours_unitObject_iso hm S
  have h₀ : (𝟙 (unitObject S) : unitObject S ⟶ unitObject S) = 0 := L.map_injective (by
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero, ← cancel_mono e.hom,
      ← cancel_epi e.inv]
    simpa using h)
  have h₁ : functionAt hR (1 : End (unitObject S)) = 0 :=
    (congrArg (functionAt hR) h₀).trans (map_zero _)
  exact one_ne_zero ((map_one _).symm.trans h₁)

/-- A section of a sheaf that vanishes at a point does not split there. -/
theorem not_isSplitMono_of_map_eq_zero {A : CommAlgCat.{u} k} [Nontrivial A] {z : Z.points _⦋0⦌}
    (hA : Z.proj.app _ z = discreteVertex A) {E : ColoursQCoh hm Z} {κ : 𝟙_ _ ⟶ E}
    (hκ : (pullbackColourMap hm (pointSlice.toBase Z z)).map κ = 0) :
    ¬ IsSplitMono ((pullbackColourMap hm (pointSlice.toBase Z z)).map κ) := by
  intro ⟨⟨r, hr⟩⟩
  rw [hκ, zero_comp] at hr
  let F := pullbackColourMap hm (pointSlice.toBase Z z)
  let e : 𝟙_ _ ≅ F.obj (𝟙_ _) := Functor.Monoidal.εIso F
  refine id_unit_ne_zero (hm := hm) (A := A) (y := pointSlice.identityPoint Z z)
    (HomInitial.isStronglyInitial_identity z) ?_ ?_
  · rw [← Hom.points_proj (pointSlice.toBase Z z)]
    refine ((congrArg (Z.proj.app _) (pointSlice.toBase_identityPoint Z z)).trans hA).trans ?_
    exact congrArg ((animatedAlgebras.ofAlgebraFunctor k).app _) (ComposableArrows.ext₀ rfl)
  · rw [← cancel_mono e.hom, zero_comp, Category.id_comp, ← Category.comp_id e.hom, ← hr, comp_zero]

end Units

variable {H R : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [CommRing R]
  [Algebra k R] {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj} {c : AffineCoaction k H R}
  {ζ : (ClassicalPrestack.quotient (affineAction c)).animatedPoints ⟶ Z.obj} {f : Z ⟶ BG}

/-- The identity of an affine scheme is the initial point of the torsor over its quotient. -/
theorem IsAffineQuotient.exists_torsor_point (hη : IsClassifyingStack k H η)
    (h : IsAffineQuotient η c ζ f) :
    ∃ y : (torsor η f).points _⦋0⦌, IsStronglyInitial y ∧
      (Hom.points (torsor.proj η f)).app _ y =
        imagePoint ζ (quotientPoint c (.of k R) (AlgHom.id k R)) := by
  have hT := isEquivalence_toAnimated (k := k)
  have := animatedAlgebras.quasicategory k
  have := hη.1.innerFibration
  have : Quasicategory BG.obj.left := quasicategory_of_innerFibration BG.obj.hom
  let a : (affineAction c).space.Elements :=
    Functor.elementsMk _ (.of k R) (CommAlgCat.ofHom (AlgHom.id k R))
  have ha : IsInitial a :=
    Functor.Elements.isInitialOfCorepresentableBy (.coyoneda (op (CommAlgCat.of k R)))
  obtain ⟨ηc, e, hc, he, hce⟩ := exists_isEquivalenceOver_spec_quotientFibre η ζ f.hom h.comp_points
    hη.2.1 h.isUniversalMapTo h.leftFibrations_points (isStronglyInitial_ofAlgebraFunctor_ground k)
    (fun V hV => isDerivedStack_relativeMaps_of_isEquivalence hT hη.2.1 hV
      (leftFibrations_sliceEnd _))
    (isInitialOver_torsorArrows_of_finiteType hη) ha (Prestack.isDerivedStack_spec hT _)
  have h₁ : Quasicategory (pullback f.hom.left (sliceEnd (torsorVertex H η)) : SSet.{u + 1}) :=
    quasicategory_of_leftFibrations (MorphismProperty.comp_mem leftHornInclusions.rlp _ _
      (MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) f.hom.left
        (sliceEnd (torsorVertex H η)) h.leftFibrations_points)
      (MorphismProperty.comp_mem leftHornInclusions.rlp _ _
        (leftFibrations_sliceEnd (torsorVertex H η)) hη.1))
  have := quasicategory_of_leftFibrations (Prestack.Spec
    ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ a.1))).property
  have h₂ := he.isEquivalence.isStronglyInitial_app
    (AffineOpenPoints.isStronglyInitial_identityPoint _)
  obtain ⟨ε, hε⟩ := hce.areNaturallyEquivalent.exists_edge (ComposableArrows.mk₀ a)
  rw [← hc] at h₂
  obtain ⟨I⟩ := hε.nonempty_invStruct
  have h₃ := IsStronglyInitial.of_invStruct h₂ I
  let t := torsorVertex H η
  let p := Hom.points (pointSlice.toBase BG t)
  let j : InfinityCat.LeftLocalization.slice t ⟶ (pointSlice BG t).points := altSliceOfSlice t
  have hj : IsIso j := isIso_altSliceOfSlice t
  have hp : j ≫ p = sliceEnd t := altSlice.lift_forget' _ _ _ _
  let i : pullback f.hom.left (sliceEnd t) ⟶ pullback (Hom.points f) p :=
    pullback.map _ _ _ _ (𝟙 _) j (𝟙 _) (by simp [Hom.points]) (by simp [hp])
  have : IsIso i := pullback.map_isIso _ _ _ _ _ _ _ _ _
  have hi : i ≫ Hom.points (torsor.proj η f) = pullback.fst f.hom.left (sliceEnd t) :=
    (pullback.lift_fst _ _ _).trans (Category.comp_id _)
  refine ⟨_, (isStronglyInitial_app_iff_of_isIso i _).2 h₃, ?_⟩
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app hi (op ⦋0⦌)) _).trans ?_
  have hq : (quotientFibreMap η ζ f.hom h.comp_points).left ≫ pullback.fst _ _ =
      nerveMap (affineAction c).atlasFunctor ≫ ζ.left := pullback.lift_fst _ _ _
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app hq (op ⦋0⦌)) _).trans
    (congrArg (ζ.left.app _) (ComposableArrows.ext₀ rfl))

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftPullback isTriangulated_pullbackColourMap

/-- A map of sheaves on the quotient vanishes if its inverse image on the affine scheme does. -/
theorem IsAffineQuotient.eq_zero_of_map_eq_zero [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)]
    (hη : IsClassifyingStack k H η) (h : IsAffineQuotient η c ζ f)
    (hH : HopfAlgebra.IsReductive k H) {K K' : ColoursQCoh hm Z} {a : K ⟶ K'}
    (ha : (pullbackColourMap hm (pointSlice.toBase Z
      (imagePoint ζ (quotientPoint c (.of k R) (AlgHom.id k R))))).map a = 0) : a = 0 := by
  obtain ⟨y, hy, hyw⟩ := h.exists_torsor_point hη
  have hl := pointSlice.leftFibrations_points Z
    (imagePoint ζ (quotientPoint c (.of k R) (AlgHom.id k R)))
  obtain ⟨j₀, hj₀, -⟩ := hl.exists_map_of_isStronglyInitial (Hom.points (torsor.proj η f)) hy
    (pointSlice.identityPoint Z _) ((pointSlice.toBase_identityPoint Z _).trans hyw.symm)
  have hj₁ : j₀ ≫ (pointSlice Z _).proj = (torsor η f).proj := by
    rw [← Hom.points_proj (pointSlice.toBase Z _), ← Category.assoc, hj₀, Hom.points_proj]
  let j : torsor η f ⟶ pointSlice Z _ := ObjectProperty.homMk (Over.homMk j₀ hj₁)
  have hj : j ≫ pointSlice.toBase Z _ = torsor.proj η f :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext hj₀)
  obtain ⟨Γ, adj, -⟩ := exists_torsor_adjunction f hη
  obtain ⟨r⟩ := nonempty_retract_torsor f hη hH adj
  have : (pullbackColourMap hm (torsor.proj η f)).Faithful := faithful_of_retract r
  refine (pullbackColourMap hm (torsor.proj η f)).map_injective ?_
  rw [Functor.map_zero, ← pullbackColourMap_comp hm hj, Functor.comp_map, ha, Functor.map_zero]

/-- **Sections that vanish at a point of a dense orbit are zero.** The ideals `J` are those of the
coefficients of the section. -/
theorem IsAffineQuotient.eq_zero_of_orbitMap [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)]
    (hη : IsClassifyingStack k H η) (h : IsAffineQuotient η c ζ f)
    (hH : HopfAlgebra.IsReductive k H) {v : R →ₐ[k] k} (hv : Function.Injective (orbitMap c v))
    {E : ColoursQCoh hm Z} {κ : 𝟙_ _ ⟶ E}
    {J : ∀ z : Z.points _⦋0⦌, Ideal (pointRing (animatedAlgebras.piZero k) Z.proj z)}
    (hJ : ∀ ⦃z z' : Z.points _⦋0⦌⦄ (e : Edge z z'),
      (J z).map (pointMap (animatedAlgebras.piZero k) Z.proj e).hom = J z')
    (h₁ : ∀ z, J z = ⊤ → IsSplitMono ((pullbackColourMap hm (pointSlice.toBase Z z)).map κ))
    (h₂ : ∀ z, J z = ⊥ → (pullbackColourMap hm (pointSlice.toBase Z z)).map κ = 0)
    (hκ : (pullbackColourMap hm (pointSlice.toBase Z
      (imagePoint ζ (quotientPoint c (.of k k) v)))).map κ = 0) : κ = 0 :=
  h.eq_zero_of_map_eq_zero hη hH (h₂ _ (eq_bot_of_injective_orbitMap hv hJ fun h' =>
    not_isSplitMono_of_map_eq_zero (A := .of k k)
      (discreteImage ζ (quotientPoint c (.of k k) v)).over hκ (h₁ _ h')))

end MainEquivalence

end
