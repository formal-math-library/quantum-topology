/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.DModule.DirectImage
import Canon.Lemmas.Algebra.Homology.DerivedCategory.RightDerivedKInjective
import Canon.Lemmas.ClassicalLanglands.SixOperations.DirectImageRestrictionKInjective
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenDirectImageHolonomic
import Canon.Lemmas.ClassicalLanglands.SixOperations.ChartTensor
import Canon.Lemmas.ClassicalLanglands.SixOperations.SplitSections

/-!
# The derived direct image of an extension from an affine chart

For a map of schemes `f : X ⟶ Y` with a map of sheaves of rings `P ⟶ f_* S` and an open `A` that is
affine over `Y`, the derived direct image of the extension from `A` of a K-injective complex is
computed by any bounded below complex that is isomorphic to it on `A` and has split sections there.
The argument is one about abelian categories: a localisation `r ⊣ j` and a left exact functor.

## Main results

* `SatakeTheory.ChartImage.boundedHomologyIn_derived_extension`
* `SatakeTheory.ChartImage.isAcyclicClass_chartPushforward`
-/

universe w w' v v' u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite ClassicalLanglands

namespace SatakeTheory.ChartImage

section Abstract

variable {𝒞 𝒲 𝒳 𝒴 : Type*} [Category* 𝒞] [Abelian 𝒞] [Category* 𝒲] [Abelian 𝒲] [Category* 𝒳]
  [Abelian 𝒳] [EnoughInjectives 𝒳] [Category* 𝒴] [Abelian 𝒴] [HasDerivedCategory 𝒲]
  [HasDerivedCategory 𝒳] [HasDerivedCategory 𝒴] [(DerivedCategory.Qh (C := 𝒲)).IsLeftAdjoint]
  [(DerivedCategory.Qh (C := 𝒳)).IsLeftAdjoint] {r : 𝒲 ⥤ 𝒳} {j : 𝒳 ⥤ 𝒲} (adj : r ⊣ j)
  [r.Additive] [j.Additive] [PreservesFiniteLimits r] [PreservesFiniteColimits r]
  {E : 𝒲 ⥤ 𝒲} [E.Additive] (ε : r ⋙ j ≅ E) {p : 𝒲 ⥤ 𝒴} [p.Additive] [PreservesFiniteLimits p]
  {L : 𝒞 ⥤ 𝒲} [L.Additive] {Q : ObjectProperty 𝒳}
  (hQ : (j ⋙ p).IsAcyclicClass Q)

include adj ε hQ in
/-- For a localisation `r ⊣ j` with `E = r ⋙ j` the derived functor of `p` at `E I`, for a
K-injective complex `I`, is `E ⋙ p` of a bounded below complex isomorphic to `I` under `r` whose
terms there are acyclic for `j ⋙ p`. -/
theorem nonempty_iso_derived_extension (M : CochainComplex 𝒞 ℤ) (a : ℤ) [M.IsStrictlyGE a]
    (hM : ∀ q, Q (r.obj (L.obj (M.X q)))) (I : CochainComplex 𝒲 ℤ)
    [CochainComplex.IsKInjective ((r.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)]
    (e : DerivedCategory.Q.obj ((r.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj M)) ≅
      DerivedCategory.Q.obj ((r.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) :
    Nonempty (DerivedCategory.Q.obj
        (((L ⋙ E ⋙ p).mapHomologicalComplex (ComplexShape.up ℤ)).obj M) ≅
      (DerivedCategory.Qh.rightAdjoint ⋙ p.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).obj (DerivedCategory.Q.obj
          ((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj I))) := by
  let K' : CochainComplex 𝒳 ℤ := (r.mapHomologicalComplex (ComplexShape.up ℤ)).obj
    ((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj M)
  have : K'.IsStrictlyGE a := inferInstance
  obtain ⟨J', hJ', i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective
    ⟨K', a, inferInstance⟩ a
  let J := ((InjectiveObject.ι _).mapCochainComplexPlus.obj J').obj
  have hJ : J.IsStrictlyGE a :=
    have := hJ'
    (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ _ _).2 this
  have hinj : ∀ q, Injective (J.X q) := fun q => (J'.obj.X q).property
  have : J.IsKInjective := CochainComplex.isKInjective_of_injective J a
  have : QuasiIso i.hom := hi
  have : PreservesFiniteLimits j :=
    have : PreservesLimitsOfSize.{0, 0} j := adj.rightAdjoint_preservesLimits
    PreservesLimitsOfSize.preservesFiniteLimits _
  have : PreservesFiniteLimits (j ⋙ p) := comp_preservesFiniteLimits _ _
  have : QuasiIso (((j ⋙ p).mapHomologicalComplex (ComplexShape.up ℤ)).map i.hom) :=
    hQ.quasiIso_map i.hom a a hM fun q => hQ.of_injective _
  obtain ⟨a₁⟩ := DerivedCategory.nonempty_iso_rightAdjointComp_obj (j ⋙ p)
    (X := DerivedCategory.Q.obj K') (asIso (DerivedCategory.Q.map i.hom))
  obtain ⟨a₂⟩ := DerivedCategory.nonempty_iso_rightAdjointComp_obj (j ⋙ p) e
  have : CochainComplex.IsKInjective ((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
    have := adj.isKInjective_mapHomologicalComplex_obj
      ((r.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)
    CochainComplex.isKInjective_of_iso (show (j.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((r.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ≅
          (E.mapHomologicalComplex (ComplexShape.up ℤ)).obj I from
      HomologicalComplex.Hom.isoOfComponents (fun q => ε.app (I.X q))
        fun q q' _ => (ε.hom.naturality (I.d q q')).symm)
  obtain ⟨a₀⟩ := DerivedCategory.nonempty_iso_rightAdjointComp_obj p
    (Iso.refl (DerivedCategory.Q.obj ((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)))
  let η : r ⋙ j ⋙ p ≅ E ⋙ p := (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight ε p
  have a₃ : ((j ⋙ p).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((r.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ≅
      (p.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
    HomologicalComplex.Hom.isoOfComponents (fun q => η.app (I.X q))
      fun q q' _ => (η.hom.naturality (I.d q q')).symm
  have a₄ : ((j ⋙ p).mapHomologicalComplex (ComplexShape.up ℤ)).obj K' ≅
      ((L ⋙ E ⋙ p).mapHomologicalComplex (ComplexShape.up ℤ)).obj M :=
    HomologicalComplex.Hom.isoOfComponents (fun q => η.app (L.obj (M.X q)))
      fun q q' _ => (η.hom.naturality (L.map (M.d q q'))).symm
  exact ⟨(DerivedCategory.Q.mapIso a₄).symm ≪≫
    asIso (DerivedCategory.Q.map (((j ⋙ p).mapHomologicalComplex (ComplexShape.up ℤ)).map i.hom)) ≪≫
      a₁.symm ≪≫ a₂ ≪≫ DerivedCategory.Q.mapIso a₃ ≪≫ a₀.symm⟩

include adj ε hQ in
/-- The derived functor of `p` at `E I` is bounded with homology in a class `H` if `E ⋙ p` of a
bounded complex, which is isomorphic to `I` under `r` and acyclic for `j ⋙ p` there, has its
homology in `H`. The complexes are given up to equality, one functor at a time, so that the kernel
need not unfold them. -/
theorem boundedHomologyIn_derived_extension (M : CochainComplex 𝒞 ℤ) (a b : ℤ) [M.IsStrictlyGE a]
    [M.IsStrictlyLE b] (hM : ∀ q, Q (r.obj (L.obj (M.X q))))
    {r' : CochainComplex 𝒲 ℤ ⥤ CochainComplex 𝒳 ℤ} {L' : CochainComplex 𝒞 ℤ ⥤ CochainComplex 𝒲 ℤ}
    {E' : CochainComplex 𝒲 ℤ ⥤ CochainComplex 𝒲 ℤ} {T : CochainComplex 𝒞 ℤ ⥤ CochainComplex 𝒴 ℤ}
    {D : DerivedCategory 𝒲 ⥤ DerivedCategory 𝒴} {I G J : CochainComplex 𝒲 ℤ}
    {I' G' : CochainComplex 𝒳 ℤ} {C : CochainComplex 𝒴 ℤ} (hI : I'.IsKInjective)
    (e : DerivedCategory.Q.obj G' ≅ DerivedCategory.Q.obj I') {H : ObjectProperty 𝒴}
    [H.IsClosedUnderIsomorphisms] (hH : ∀ i, H (C.homology i))
    (hI' : I' = r'.obj I) (hG' : G' = r'.obj G) (hG : G = L'.obj M) (hJ : J = E'.obj I)
    (hC : C = T.obj M)
    (hr : r' = r.mapHomologicalComplex (ComplexShape.up ℤ))
    (hL : L' = L.mapHomologicalComplex (ComplexShape.up ℤ))
    (hE : E' = E.mapHomologicalComplex (ComplexShape.up ℤ))
    (hT : T = (L ⋙ E ⋙ p).mapHomologicalComplex (ComplexShape.up ℤ))
    (hD : D = DerivedCategory.Qh.rightAdjoint ⋙
      p.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) :
    DerivedCategory.boundedHomologyIn H (D.obj (DerivedCategory.Q.obj J)) := by
  subst hI' hG' hG hJ hC hr hL hE hT hD
  obtain ⟨c⟩ := nonempty_iso_derived_extension adj ε hQ M a hM I e
  exact ObjectProperty.prop_of_iso _ c
    ⟨⟨⟨a, (DerivedCategory.isGE_Q_obj_iff _ _).2 inferInstance⟩, b,
      (DerivedCategory.isLE_Q_obj_iff _ _).2 inferInstance⟩, fun i =>
        H.prop_of_iso ((DerivedCategory.homologyFunctorFactors _ i).app _).symm (hH i)⟩

end Abstract

/-- A class is acyclic for a functor if it is for another one and the functor is right exact on the
short exact sequences that start in it. -/
theorem isAcyclicClass_of_epi {𝒳 𝒴 𝒵 : Type*} [Category* 𝒳] [Abelian 𝒳] [Category* 𝒴]
    [Category* 𝒵] {F : 𝒳 ⥤ 𝒴} {G : 𝒳 ⥤ 𝒵} {Q : ObjectProperty 𝒳} (hF : F.IsAcyclicClass Q)
    (hG : ∀ T : ShortComplex 𝒳, T.ShortExact → Q T.X₁ → Epi (G.map T.g)) : G.IsAcyclicClass Q where
  of_isZero := hF.of_isZero
  of_injective I _ := hF.of_injective I
  of_iso := hF.of_iso
  biprod := hF.biprod
  epi_map := hG _
  of_shortExact := hF.of_shortExact

/-- Over `U` the tensor product of a resolution of `M` by summands of free modules is any complex
isomorphic in the derived category to the derived tensor product with `M`. The complexes are given
up to equality, one functor at a time, so that the kernel need not unfold them. -/
theorem nonempty_iso_restrict_of_tensorComplex_iso {X : TopCat.{u}} {k : Type u} [Field k]
    {S R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {α : constRing X k ⟶ R.obj}
    {T : RelativeBimodule (𝟙 X) S.obj R.obj} {U : Opens X}
    [HasDerivedCategory.{w} (SheafOfModules.{u} (restrictSheafRing U S))]
    [HasDerivedCategory.{w'} (SheafOfModules.{u} S)] {M : SheafOfModules.{u} R}
    {F K K' : CochainComplex (SheafOfModules.{u} R) ℤ} (ε : F ⟶ K) (b : ℤ) [F.IsStrictlyLE b]
    {ρ : CochainComplex (SheafOfModules.{u} R) ℤ ⥤
      CochainComplex (SheafOfModules.{u} (restrictSheafRing U R)) ℤ}
    (hε : HomologicalComplex.quasiIso _ _ (ρ.map ε))
    (hF : ∀ p, ∃ (m : ℕ) (_ : HasBiproduct fun _ : Fin m => SheafOfModules.freeOn R U),
      Nonempty (Retract (F.X p) (⨁ fun _ : Fin m => SheafOfModules.freeOn R U)))
    {s s' : SheafOfModules.{u} R ⥤ CochainComplex (SheafOfModules.{u} R) ℤ}
    {τ L : CochainComplex (SheafOfModules.{u} R) ℤ ⥤ CochainComplex (SheafOfModules.{u} S) ℤ}
    {σ : CochainComplex (SheafOfModules.{u} S) ℤ ⥤
      CochainComplex (SheafOfModules.{u} (restrictSheafRing U S)) ℤ}
    {I N G : CochainComplex (SheafOfModules.{u} S) ℤ}
    {I' G' : CochainComplex (SheafOfModules.{u} (restrictSheafRing U S)) ℤ}
    (e : DerivedCategory.Q.obj N ≅ DerivedCategory.Q.obj I) (hN : N = τ.obj K')
    (hK' : K' = s'.obj M) (hK : K = s.obj M) (hG : G = L.obj F) (hG' : G' = σ.obj G)
    (hI' : I' = σ.obj I)
    (hs : s = HomologicalComplex.single _ (ComplexShape.up ℤ) 0)
    (hs' : s' = HomologicalComplex.single _ (ComplexShape.up ℤ) 0)
    (hρ : ρ = (restrictModules U R).mapHomologicalComplex (ComplexShape.up ℤ))
    (hτ : τ = RelativeBimodule.tensorComplex α T)
    (hσ : σ = (restrictModules U S).mapHomologicalComplex _)
    (hL : L = T.sheafTensorOnSheaves.mapHomologicalComplex (ComplexShape.up ℤ)) :
    Nonempty (DerivedCategory.Q.obj G' ≅ DerivedCategory.Q.obj I') := by
  subst hN hK' hK hG hG' hI' hs hs' hρ hτ hσ hL
  obtain ⟨e₀⟩ := RelativeBimodule.nonempty_iso_restrict_tensorComplex α T U ε b hε hF
  exact ⟨e₀ ≪≫ ((restrictModules U S).mapDerivedCategoryFactors.app _).symm ≪≫
    (restrictModules U S).mapDerivedCategory.mapIso e ≪≫
      (restrictModules U S).mapDerivedCategoryFactors.app I⟩

-- one path to the instances on the integers and on sheaves, as in the files imported here, so that
-- the kernel compares complexes without unfolding them
attribute [local instance high] SemilatticeInf.toPartialOrder Lattice.toSemilatticeInf
  instLatticeInt TopologicalSpace.Opens.instPartialOrder sheafToPresheaf_isRightAdjoint

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
  {P : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  (φ : P ⟶ ((Opens.map f.base).sheafPushforwardContinuous RingCat.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj S)
  (A : X.Opens)

/-- Direct image to `Y` from an open affine over it is exact on modules with split sections. -/
theorem isAcyclicClass_chartPushforward [IsAffineHom (A.ι ≫ f)] :
    (directImageModules A S ⋙ SheafOfModules.pushforward.{u} φ).IsAcyclicClass
      (HasSplitSections (X := A.toScheme) (A.ι ≫ f)) := by
  refine isAcyclicClass_of_epi
    (isAcyclicClass_pushforward_splitsOnAffines (R' := restrictSheafRing A S) (A.ι ≫ f) (𝟙 _))
    fun T hT h₁ => ?_
  refine (SheafOfModules.toSheaf P).epi_of_epi_map ?_
  let g' := (SheafOfModules.toSheaf P).map
    ((SheafOfModules.pushforward φ).map ((directImageModules A S).map T.g))
  have hloc : TopCat.Presheaf.IsLocallySurjective g'.hom := by
    refine (TopCat.Presheaf.isLocallySurjective_iff _).2 fun V s x hx ↦ ?_
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWV⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open hx V.isOpen
    obtain ⟨t, ht⟩ := HasSplitSections.app_surjective hT h₁ (hW.preimage (A.ι ≫ f)) hW le_rfl
      (((SheafOfModules.toSheaf P).obj _).obj.map (homOfLE hWV).op s)
    exact ⟨W, hWV, ⟨t, ht⟩, hxW⟩
  exact (TopCat.Sheaf.isLocallySurjective_iff_epi g').1 hloc

end SatakeTheory.ChartImage
