import Canon.Lemmas.MainEquivalence.Action.Proofs.GlobalSections
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.LanglandsDatum
import Canon.Lemmas.MainEquivalence.Kunneth.ExteriorValues
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.PulledBackSheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.Proofs.Main

/-!
# Langlands functors of products of groups

Let a group be a product.  The vacuum coefficient in one factor takes half-twisted crystals for the
product to those for the other factor, and the Langlands functors take it to the direct image of
sheaves on local systems.  If the left adjoint of the Langlands functor of one factor is fully
faithful, then the sheaf `c (e O)` of the product is the inverse image of that of the other factor.

## Main definitions and results

* `SatakeTheory.MainEquivalence.LanglandsDatum.FactorFunctors`: coefficients in the two factors.
* `SatakeTheory.MainEquivalence.LanglandsDatum.FactorFunctors.eq_pullbackClass_of_iso`,
  `SatakeTheory.MainEquivalence.LanglandsDatum.FactorFunctors.eq_pullbackClass`: the sheaf `c (e O)`
  of a product.
* `SatakeTheory.MainEquivalence.LanglandsDatum.FactorFunctors.isIso_unit`: the left adjoint of the
  Langlands functor of a product is fully faithful if those of the factors are.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsTheory LanglandsSpectral HopfAlgebra SatakeTheory.CoarseFunctor

noncomputable section

namespace SatakeTheory.MainEquivalence.LanglandsDatum

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H Hd : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [CommRing Hd]
  [HopfAlgebra k Hd] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)}

/-- The Langlands functor on homotopy categories. -/
abbrev functor (D : LanglandsDatum X P Pd) : D.Crystals ⥤ D.Sheaves :=
  StableHomotopy.map _ _ D.c

/-- The vacuum coefficient on homotopy categories. -/
abbrev coefficient (D : LanglandsDatum X P Pd) :
    D.Crystals ⥤ StableHomotopy (isStableCategory_qcoh (Prestack.point k)) :=
  StableHomotopy.map _ _ D.coeff

section Sections

variable [ConnectedSpace (PrimeSpectrum Hd)] (hGd : IsReductive k Hd) (D : LanglandsDatum X P Pd)

include hGd

/-- The vacuum coefficient is the functor of global sections of the values. -/
theorem exists_coefficient_iso :
    ∃ Γ, Nonempty (hoPull (toPoint D.LS) ⊣ Γ) ∧ Nonempty (D.coefficient ≅ D.functor ⋙ Γ) := by
  have : Algebra.Smooth k Hd := hGd.1
  obtain ⟨Γ, -, ⟨adj⟩, h⟩ := exists_areNaturallyEquivalent_sections
    (isPerfectArtinStack_localSystems (X := X) hGd D.isClassifyingStack) D.hasLanglandsLaws
  obtain ⟨i⟩ := StableHomotopy.nonempty_iso (hC := isStableCategory_halfTwisted D.L)
    (hD := isStableCategory_qcoh _) h
  rw [StableHomotopy.map_comp (hD := isStableCategory_qcoh D.LS)] at i
  exact ⟨_, ⟨adj⟩, ⟨i⟩⟩

/-- The left adjoint of the vacuum coefficient takes the ground field to the vacuum object. -/
theorem nonempty_iso_vacuum
    {w : StableHomotopy (isStableCategory_qcoh (Prestack.point k)) ⥤ D.Crystals}
    (adj : w ⊣ D.coefficient) : Nonempty (w.obj (unitObject (Prestack.point k)) ≅ D.vacuum) := by
  obtain ⟨Γ, ⟨a⟩, ⟨i⟩⟩ := exists_coefficient_iso hGd D
  exact ⟨((adj.ofNatIsoRight i).leftAdjointUniq (a.comp D.adj)).app _ ≪≫
    eqToIso (congrArg D.e.obj (hoPull_obj_unitObject _))⟩

end Sections

variable {H₁ Hd₁ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁]
  [CommRing Hd₁] [HopfAlgebra k Hd₁] {Λ₁ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁]
  [Module.Finite ℤ Λ₁] {P₁ : Pinning k H₁ Λ₁} {Pd₁ : Pinning k Hd₁ (Module.Dual ℤ Λ₁)}
  {H₂ Hd₂ : Type u} [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [CommRing Hd₂]
  [HopfAlgebra k Hd₂] {Λ₂ : Type u} [AddCommGroup Λ₂] [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂]
  {P₂ : Pinning k H₂ Λ₂} {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)}

set_option genInjectivity false in
/-- **The coefficients in the two factors of a product.**  The functors `κ₁` and `κ₂` take
half-twisted crystals for `D` to those for `D₁` and `D₂`, and the Langlands functors take them to
direct images.  The left adjoint `l` of `κ₁` is the exterior product with the vacuum object of `D₂`,
so `κ₂` takes its values to multiples of this object. -/
structure FactorFunctors (π₁ : Hd₁ →ₐc[k] Hd) (π₂ : Hd₂ →ₐc[k] Hd) (D : LanglandsDatum X P Pd)
    (D₁ : LanglandsDatum X P₁ Pd₁) (D₂ : LanglandsDatum X P₂ Pd₂) where
  /-- The map to the first classifying stack. -/
  q₁ : D.BG ⟶ D₁.BG
  /-- The map to the second classifying stack. -/
  q₂ : D.BG ⟶ D₂.BG
  /-- Direct images of sheaves on the local systems of the first factor. -/
  R₁ : D.Sheaves ⥤ D₁.Sheaves
  /-- Direct images of sheaves on the local systems of the second factor. -/
  R₂ : D.Sheaves ⥤ D₂.Sheaves
  /-- The exterior product with the vacuum object of the second factor. -/
  l : D₁.Crystals ⥤ D.Crystals
  /-- The vacuum coefficient in the second factor. -/
  κ₁ : D.Crystals ⥤ D₁.Crystals
  /-- The vacuum coefficient in the first factor. -/
  κ₂ : D.Crystals ⥤ D₂.Crystals
  /-- Multiples of the vacuum object of the second factor. -/
  w : StableHomotopy (isStableCategory_qcoh (Prestack.point k)) ⥤ D₂.Crystals
  isInduced₁ : IsInducedClassifyingMap π₁ D.η D₁.η q₁
  isInduced₂ : IsInducedClassifyingMap π₂ D.η D₂.η q₂
  /-- Direct images are right adjoint to inverse images. -/
  adj₁ : hoPull (localSystemsMap X q₁) ⊣ R₁
  /-- Direct images are right adjoint to inverse images. -/
  adj₂ : hoPull (localSystemsMap X q₂) ⊣ R₂
  /-- The exterior product is left adjoint to the coefficient. -/
  adj : l ⊣ κ₁
  /-- Langlands functors take the first coefficient to direct images. -/
  iso₁ : κ₁ ⋙ D₁.functor ≅ D.functor ⋙ R₁
  /-- Langlands functors take the second coefficient to direct images. -/
  iso₂ : κ₂ ⋙ D₂.functor ≅ D.functor ⋙ R₂
  /-- Multiples are left adjoint to the vacuum coefficient. -/
  adjW : w ⊣ D₂.coefficient
  /-- The coefficient in the first factor of an exterior product. -/
  iso : l ⋙ κ₂ ≅ D₁.coefficient ⋙ w

namespace FactorFunctors

variable [ConnectedSpace (PrimeSpectrum Hd₁)] [ConnectedSpace (PrimeSpectrum Hd₂)]
  {π₁ : Hd₁ →ₐc[k] Hd} {π₂ : Hd₂ →ₐc[k] Hd}
  {D : LanglandsDatum X P Pd} {D₁ : LanglandsDatum X P₁ Pd₁} {D₂ : LanglandsDatum X P₂ Pd₂}
  (F : FactorFunctors π₁ π₂ D D₁ D₂) (hGd₁ : IsReductive k Hd₁) (hGd₂ : IsReductive k Hd₂)
  (hπ : ∀ R : CommAlgCat.{u} k, Function.Bijective fun p : HopfAlgebra.Points k Hd R =>
    (pointsPrecomp π₁ R p, pointsPrecomp π₂ R p)) {a : SheafClasses D.LS}

include F hGd₁ hGd₂ hπ

/-- **The sheaf `c (e O)` of a product** is the inverse image of that of the second factor, if the
left adjoint of the first factor is fully faithful.  Here `c` and `c₂` may be other functors than
the Langlands functors. -/
theorem eq_pullbackClass_of_iso [IsIso D₁.adj.unit] {c : D.Crystals ⥤ D.Sheaves}
    {c₂ : D₂.Crystals ⥤ D₂.Sheaves} [∀ J : Type u, Limits.PreservesColimitsOfShape (Discrete J) c₂]
    (i : F.κ₂ ⋙ c₂ ≅ c ⋙ F.R₂) (t : D.e ⋙ c ≅ Tori.tensorClass a) :
    a = pullbackClass (localSystemsMap X F.q₂) (sheafClass (c₂.obj D₂.vacuum).as.as) := by
  have : Algebra.Smooth k Hd₁ := hGd₁.1
  have : Algebra.Smooth k Hd₂ := hGd₂.1
  have := F.adjW.leftAdjoint_preservesColimits
  have hW := isPerfectArtinStack_localSystems (X := X) hGd₁ D₁.isClassifyingStack
  have hT := isPerfectArtinStack_localSystems (X := X) hGd₂ D₂.isClassifyingStack
  obtain ⟨Γ, ⟨adjΓ⟩, ⟨j⟩⟩ := exists_coefficient_iso hGd₁ D₁
  refine (_root_.MainEquivalence.eq_pullbackClass_of_pushforwards hW hT (fun B =>
    localizingClosure_fieldSheaves hW
      (localizingClosure_fieldImages_localSystems hGd₁ D₁.isClassifyingStack B)) adjΓ
    (H := F.w ⋙ c₂) (isEquivalence_underlyingPullback_lift_localSystemsMap X
      D.isClassifyingStack D₁.isClassifyingStack D₂.isClassifyingStack hπ F.isInduced₁ F.isInduced₂)
    F.adj₂ (Functor.isoWhiskerLeft (hoPull (localSystemsMap X F.q₁))
      (Functor.isoWhiskerRight t.symm F.R₂) ≪≫
        _root_.MainEquivalence.pushedValuesIso D.adj D₁.adj F.adj₁ F.adj F.iso₁ i F.iso ≪≫
          Functor.isoWhiskerRight (Functor.isoWhiskerLeft D₁.e j ≪≫
            Functor.isoWhiskerRight (asIso D₁.adj.unit).symm Γ) _)).trans (congrArg _ ?_)
  obtain ⟨v⟩ := nonempty_iso_vacuum hGd₂ D₂ F.adjW
  exact sheafClass_eq_iff.2 ⟨c₂.mapIso v⟩

variable (t : D.e ⋙ D.functor ≅ Tori.tensorClass a)

include t

/-- The sheaf `c (e O)` of a product, for the Langlands functors. -/
theorem eq_pullbackClass [IsIso D₁.adj.unit] : a = pullbackClass (localSystemsMap X F.q₂)
    (sheafClass (D₂.functor.obj D₂.vacuum).as.as) := by
  have := FurtherTheory.StableHomotopy.preservesCoproducts
    (hC := isStableCategory_halfTwisted D₂.L) (hD := isStableCategory_qcoh D₂.LS)
    (isCocomplete_halfTwisted D₂.L) D₂.preservesSmallColimits
  exact F.eq_pullbackClass_of_iso hGd₁ hGd₂ hπ F.iso₂ t

/-- **The left adjoint of the Langlands functor of a product is fully faithful** if those of the
factors are. -/
theorem isIso_unit [IsIso D₁.adj.unit] [IsIso D₂.adj.unit] : IsIso D.adj.unit := by
  have h := F.eq_pullbackClass hGd₁ hGd₂ hπ t
  have h₂ : sheafClass (D₂.functor.obj D₂.vacuum).as.as = 1 :=
    (sheafClass_eq_iff.2 ⟨(asIso D₂.adj.unit).symm.app D₂.unit⟩).trans (sheafClass_structureSheaf _)
  rw [h₂, map_one] at h
  obtain ⟨t'⟩ := Tori.nonempty_tensorClass_one_iso (Y := D.LS)
  subst h
  exact D.adj.isIso_unit_of_iso (t ≪≫ t')

end FactorFunctors

end SatakeTheory.MainEquivalence.LanglandsDatum

end
