import Canon.ClassicalLanglands.DModule.DirectImage
import Canon.Lemmas.Algebra.Homology.ExtEquivalence
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.RestrictionComplex
import Canon.Lemmas.ClassicalLanglands.SixOperations.DerivedFibre
import Canon.Lemmas.ClassicalLanglands.SixOperations.DirectImageRestrictionDerived
import Canon.Lemmas.ClassicalLanglands.SixOperations.ShriekPullbackZero
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferStalkInduced

/-!
# Vanishing on opens and inverse images

Direct and inverse images respect supports, and the extraordinary inverse image along an open
immersion kills exactly the complexes bounded above that vanish on its image. This needs no
duality.

## Main results

* `SatakeTheory.ClosedImmersion.isZero_shriekPullback_directImage`
* `SatakeTheory.ClosedImmersion.isZero_restrict_of_isZero_shriekPullback`
-/

noncomputable section

universe w w' w₁ w₂ w₃ u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands

namespace SatakeTheory.ClosedImmersion

section Vanishing

variable {X Y : TopCat.{u}} {k : Type u} [Field k] {f : X ⟶ Y}
  {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} (α : constRing Y k ⟶ R.obj)
  (T : RelativeBimodule f S.obj R.obj) {U : Opens X} {D : Opens Y}
  [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} S)]
  [HasDerivedCategory.{w₁} (SheafOfModules.{u} (restrictSheafRing D R))]
  [HasDerivedCategory.{w₂} (SheafOfModules.{u} (restrictSheafRing U S))]

/-- A derived tensor product vanishes over the preimage of an open where the complex does. -/
theorem isZero_restrict_derivedTensor (hUD : U ≤ (Opens.map f).obj D)
    {A : DerivedCategory (SheafOfModules.{u} R)}
    (hA : IsZero ((restrictModules D R).mapDerivedCategory.obj A)) :
    IsZero ((restrictModules U S).mapDerivedCategory.obj
      ((RelativeBimodule.derivedTensor α T).obj A)) := by
  let g : (Opens.toTopCat X).obj U ⟶ (Opens.toTopCat Y).obj D :=
    TopCat.ofHom ⟨fun x => ⟨f x.1, hUD x.2⟩, by fun_prop⟩
  have w : g ≫ D.inclusion' = U.inclusion' ≫ f := rfl
  exact (Functor.map_isZero _ hA).of_iso
    ((RelativeBimodule.derivedTensorRestrictIso D α T w).app A)

/-- A derived direct image vanishes over an open on whose preimage the complex does. -/
theorem isZero_restrict_kInjectiveDerived_pushforward {X Y : TopCat.{u}} (f : X ⟶ Y) (V : Opens Y)
    {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    {S : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
    (φ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
    [(SheafOfModules.pushforward.{u} φ).Additive]
    [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
    [HasDerivedCategory.{w'} (SheafOfModules.{u} S)]
    [HasDerivedCategory.{w₁} (SheafOfModules.{u} (restrictSheafRing ((Opens.map f).obj V) R))]
    [HasDerivedCategory.{w₂} (SheafOfModules.{u} (restrictSheafRing V S))]
    [(DerivedCategory.Qh (C := SheafOfModules.{u} R)).IsLeftAdjoint]
    {A : DerivedCategory (SheafOfModules.{u} R)}
    (hA : IsZero ((restrictModules ((Opens.map f).obj V) R).mapDerivedCategory.obj A)) :
    IsZero ((restrictModules V S).mapDerivedCategory.obj
      ((DerivedCategory.Qh.rightAdjoint ⋙ (SheafOfModules.pushforward.{u} φ).mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).obj A)) := by
  have := isLeftAdjoint_Qh_sheafOfModules (restrictSheafRing ((Opens.map f).obj V) R)
  have : (SheafOfModules.pushforward.{u} (preimageRestrictRingMap f V φ)).Additive := ⟨rfl⟩
  let T := restrictSheafRing ((Opens.map f).obj V) R
  have : (DerivedCategory.Qh (C := SheafOfModules.{u} T)).rightAdjoint.Additive :=
    (Adjunction.ofIsLeftAdjoint DerivedCategory.Qh).right_adjoint_additive
  refine IsZero.of_iso ?_ ((derivedPushforwardRestrictModulesIso f V φ).app A)
  exact (DerivedCategory.Qh.rightAdjoint ⋙
    (SheafOfModules.pushforward.{u} (preimageRestrictRingMap f V φ)).mapHomotopyCategory
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).map_isZero hA

/-- A derived tensor product followed by a derived direct image vanishes over an open on whose
preimage the complex does. -/
theorem isZero_restrict_derivedTensor_pushforward {X Y : TopCat.{u}} (f : X ⟶ Y) (V : Opens Y)
    {R' R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    {S : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} (α : constRing X k ⟶ R'.obj)
    (T : RelativeBimodule (𝟙 X) R.obj R'.obj)
    (φ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
    [(SheafOfModules.pushforward.{u} φ).Additive]
    [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
    [HasDerivedCategory.{w'} (SheafOfModules.{u} S)]
    [HasDerivedCategory.{w₃} (SheafOfModules.{u} R')]
    [HasDerivedCategory.{w₁} (SheafOfModules.{u} (restrictSheafRing ((Opens.map f).obj V) R'))]
    [HasDerivedCategory.{w₂} (SheafOfModules.{u} (restrictSheafRing V S))]
    [(DerivedCategory.Qh (C := SheafOfModules.{u} R)).IsLeftAdjoint]
    {A : DerivedCategory (SheafOfModules.{u} R')}
    (hA : IsZero ((restrictModules ((Opens.map f).obj V) R').mapDerivedCategory.obj A)) :
    IsZero ((restrictModules V S).mapDerivedCategory.obj
      ((DerivedCategory.Qh.rightAdjoint ⋙ (SheafOfModules.pushforward.{u} φ).mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).obj
          ((RelativeBimodule.derivedTensor α T).obj A))) := by
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (restrictSheafRing ((Opens.map f).obj V) R))
  have h := isZero_restrict_derivedTensor (U := (Opens.map f).obj V)
    (D := (Opens.map f).obj V) α T le_rfl hA
  exact isZero_restrict_kInjectiveDerived_pushforward f V φ h

end Vanishing

section Operations

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Y))]

/-- The direct image vanishes over an open on whose preimage the complex does. -/
theorem isZero_restrict_directImage [CharZero k] [Smooth X.hom] [Smooth Y.hom]
    (V : Y.left.Opens)
    [HasDerivedCategory.{w₁}
      (SheafOfModules.{u} (restrictSheafRing V (differentialOperatorSheaf Y)))]
    [HasDerivedCategory.{w₂} (SheafOfModules.{u}
      (restrictSheafRing ((Opens.map f.left.base).obj V) (differentialOperatorSheaf X)))]
    {A : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hA : IsZero ((restrictModules ((Opens.map f.left.base).obj V)
      (differentialOperatorSheaf X)).mapDerivedCategory.obj A)) :
    IsZero ((restrictModules V (differentialOperatorSheaf Y)).mapDerivedCategory.obj
      ((directImage f).obj A)) := by
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj))
  have := isLeftAdjoint_Qh_sheafOfModules
    (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj)
  have : (SheafOfModules.pushforward.{u} (operatorsToPushforward f)).Additive := ⟨rfl⟩
  exact isZero_restrict_derivedTensor_pushforward f.left.base V (constantsHom X)
    (transferBimoduleLeft f) (operatorsToPushforward f) hA

end Operations

/-- Along an isomorphism of rings derived extension of scalars reflects zero objects. -/
theorem isZero_of_isZero_derivedExtendScalars {A B : CommRingCat.{u}} (φ : A ⟶ B) [IsIso φ]
    [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
    {K : DerivedCategory (ModuleCat.{u} A)}
    (h : IsZero ((ModuleCat.derivedExtendScalars φ).obj K)) : IsZero K := by
  have : (ModuleCat.restrictScalars.{u} φ.hom).IsEquivalence :=
    ModuleCat.restrictScalars_isEquivalence_of_ringEquiv (asIso φ).commRingCatIsoToRingEquiv
  let G := (ModuleCat.restrictScalars.{u} φ.hom).mapDerivedCategory
  refine (IsZero.iff_id_eq_zero K).2 ?_
  let e := G.objObjPreimageIso K
  rw [← cancel_mono e.inv, zero_comp, Category.id_comp]
  exact (((ModuleCat.derivedExtendScalarsAdj φ).homEquiv _ _).symm.injective
    (h.eq_of_src _ _))

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))}
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- `Lf^*` kills the complexes vanishing on an open containing the image. -/
theorem isZero_derivedInverseImage_of_isZero_restrict (f : X ⟶ Y) {V : Opens Y.left.toTopCat}
    (hf : ∀ x, f.left x ∈ V)
    [HasDerivedCategory.{w₁}
      (SheafOfModules.{u} (restrictSheafRing V (differentialOperatorSheaf Y)))]
    {A : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y))}
    (hA : IsZero ((restrictModules V (differentialOperatorSheaf Y)).mapDerivedCategory.obj A)) :
    IsZero ((derivedInverseImage f).obj A) := by
  let := HasDerivedCategory.standard (SheafOfModules.{u}
    (restrictSheafRing ((Opens.map f.left.base).obj V) (differentialOperatorSheaf X)))
  refine isZero_derived_of_forall_isZero_restrictModules
    (D := fun _ : PUnit.{1} => (Opens.map f.left.base).obj V)
    (eq_top_iff.2 fun x _ => Opens.mem_iSup.2 ⟨⟨⟩, hf x⟩) fun _ => ?_
  exact isZero_restrict_derivedTensor (D := V) (constantsHom Y)
    (transferBimodule f) le_rfl hA

/-- `f^!` kills the complexes vanishing on an open containing the image. -/
theorem isZero_shriekPullback_of_isZero_restrict (f : X ⟶ Y) [Smooth X.hom] [Smooth Y.hom]
    [QuasiCompact X.hom] {V : Opens Y.left.toTopCat} (hf : ∀ x, f.left x ∈ V)
    [HasDerivedCategory.{w₁}
      (SheafOfModules.{u} (restrictSheafRing V (differentialOperatorSheaf Y)))]
    {A : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y))}
    (hA : IsZero ((restrictModules V (differentialOperatorSheaf Y)).mapDerivedCategory.obj A)) :
    IsZero ((shriekPullback f).obj A) :=
  (isZero_shriekPullback_iff f A).2 (isZero_derivedInverseImage_of_isZero_restrict f hf hA)

attribute [local instance] sectionsAlgebra

variable [CharZero k]

/-- Along an open immersion `Lj^*` kills, among the complexes bounded above, only those vanishing
on the image. -/
theorem isZero_restrict_of_isZero_derivedInverseImage (j : X ⟶ Y) [IsOpenImmersion j.left]
    [Smooth Y.hom] [HasDerivedCategory.{w₁}
      (SheafOfModules.{u} (restrictSheafRing j.left.opensRange (differentialOperatorSheaf Y)))]
    {A : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y))} (b : ℤ) (hb : A.IsLE b)
    (hA : IsZero ((derivedInverseImage j).obj A)) :
    IsZero ((restrictModules j.left.opensRange
      (differentialOperatorSheaf Y)).mapDerivedCategory.obj A) := by
  suffices H : ∀ n, IsZero ((restrictModules j.left.opensRange (differentialOperatorSheaf Y)).obj
      ((DerivedCategory.homologyFunctor _ n).obj A)) by
    let B := (restrictModules j.left.opensRange
      (differentialOperatorSheaf Y)).mapDerivedCategory.obj A
    suffices IsIso (0 : B ⟶ B) from
      (IsZero.iff_id_eq_zero B).2 ((cancel_epi (0 : B ⟶ B)).1 (by simp))
    rw [DerivedCategory.isIso_iff]
    intro n
    have hn := (H n).of_iso
      (((restrictModules j.left.opensRange _).mapDerivedHomologyIso n).app A)
    exact ⟨0, hn.eq_of_src _ _, hn.eq_of_src _ _⟩
  intro n
  let M := (DerivedCategory.homologyFunctor _ n).obj A
  suffices H : ∀ x, IsZero
      ((SheafOfModules.stalkAb (differentialOperatorSheaf Y) (j.left x)).obj M) by
    refine (IsZero.iff_id_eq_zero _).2 (SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun W =>
      ModuleCat.hom_ext (LinearMap.ext fun s => ?_)))
    refine TopCat.Presheaf.section_ext (C := AddCommGrpCat.{u}) (⟨M.val.presheaf, M.isSheaf⟩ :
      TopCat.Sheaf AddCommGrpCat.{u} Y.left.toTopCat) _ _ _ fun y hy => ?_
    obtain ⟨y', hy', rfl⟩ := hy
    obtain ⟨x, hx⟩ := y'.2
    have := AddCommGrpCat.subsingleton_of_isZero (hx ▸ H x)
    exact this.elim _ _
  intro x
  let := HasDerivedCategory.standard (ModuleCat.{u} (Y.left.presheaf.stalk (j.left x)))
  let := HasDerivedCategory.standard (ModuleCat.{u} (X.left.presheaf.stalk x))
  obtain ⟨V, hxV, hV, m, ⟨c⟩⟩ := exists_isAffineOpen_coordinateSystem Y (j.left x)
  let := stalkPullbackModule j x
  have hι := isInducedRight_transferStalk j hV c (x := x) hxV
  obtain ⟨e⟩ := (transferBimodule j).nonempty_extendScalars_iso_stalkTensor (j.left.stalkMap x) hι
  have h := (transferBimodule j).isZero_derivedExtendScalars_stalk (constantsHom Y)
    (j.left.stalkMap x) (ρ := stalkCoeff Y (j.left x)) e
    (fun N hN =>
      letI : Module.Projective (OperatorStalk Y (j.left x)) N :=
        (IsProjective.iff_projective (R := OperatorStalk Y (j.left x)) N).2 hN
      (stalkFrame Y hV c hxV).isFlatLeft_of_projective (M := N))
    A b hb fun i => Functor.map_isZero _ (Functor.map_isZero _ hA)
  have h' := ((DerivedCategory.homologyFunctor _ n).map_isZero
    (isZero_of_isZero_derivedExtendScalars _ h)).of_iso
      (((stalkScalars (stalkCoeff Y (j.left x))).mapDerivedHomologyIso n).app A).symm
  exact (forget₂ (ModuleCat.{u} _) AddCommGrpCat.{u}).map_isZero h'

/-- Along an open immersion `j^!` kills, among the complexes bounded above, only those vanishing
on the image. -/
theorem isZero_restrict_of_isZero_shriekPullback (j : X ⟶ Y) [IsOpenImmersion j.left]
    [Smooth X.hom] [QuasiCompact X.hom] [Smooth Y.hom] [HasDerivedCategory.{w₁}
      (SheafOfModules.{u} (restrictSheafRing j.left.opensRange (differentialOperatorSheaf Y)))]
    {A : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y))} (b : ℤ) (hb : A.IsLE b)
    (hA : IsZero ((shriekPullback j).obj A)) :
    IsZero ((restrictModules j.left.opensRange
      (differentialOperatorSheaf Y)).mapDerivedCategory.obj A) :=
  isZero_restrict_of_isZero_derivedInverseImage j b hb ((isZero_shriekPullback_iff j A).1 hA)

/-- **`j^! g_*` vanishes** when the images of `j` and `g` are disjoint. -/
theorem isZero_shriekPullback_directImage {Z : Over (Spec (CommRingCat.of k))} [Smooth Z.hom]
    [HasDerivedCategory.{w₁} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
    [Smooth X.hom] [Smooth Y.hom] [QuasiCompact X.hom] (j : X ⟶ Y) (g : Z ⟶ Y)
    {V : Opens Y.left.toTopCat} (hj : ∀ x, j.left x ∈ V) (hg : ∀ z, g.left z ∉ V)
    (M : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Z))) :
    IsZero ((shriekPullback j).obj ((directImage g).obj M)) := by
  let W := (Opens.map g.left.base).obj V
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (restrictSheafRing V (differentialOperatorSheaf Y)))
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (restrictSheafRing W (differentialOperatorSheaf Z)))
  refine isZero_shriekPullback_of_isZero_restrict j hj ?_
  let V' : Y.left.Opens := V
  let : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u} (restrictSheafRing V' (differentialOperatorSheaf Y))) :=
    HasDerivedCategory.standard _
  refine isZero_restrict_directImage g V' ?_
  let D : PEmpty.{1} → Opens ((Opens.toTopCat Z.left.toTopCat).obj W) := PEmpty.elim
  let : ∀ i, HasDerivedCategory.{u + 1} (SheafOfModules.{u}
      (restrictSheafRing (D i) (restrictSheafRing W (differentialOperatorSheaf Z)))) :=
    fun i => i.elim
  exact isZero_derived_of_forall_isZero_restrictModules (D := D)
    (eq_top_iff.2 fun x _ => (hg x.1 x.2).elim) fun i => i.elim

end SatakeTheory.ClosedImmersion

end
