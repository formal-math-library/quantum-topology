import Canon.Lemmas.CategoryTheory.FourierMukai.Convolution
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Algebra
import Canon.Lemmas.MainEquivalence.Isogeny.IntegralLifting
import Canon.Lemmas.MainEquivalence.Isogeny.KernelScheme
import Mathlib.AlgebraicGeometry.Morphisms.Integral
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

/-!
# The map of a torsor to an induced torsor

The map of a torsor to the one induced along a map of groups is locally this map of groups, so it
is integral if that is.  Then over normal bases maps of torsors extend with those of the induced
torsors.

## Main results

* `AlgebraicGeometry.SchemeTorsor.isIntegralHom_of_along`
* `AlgebraicGeometry.SchemeTorsor.exists_mapOver_of_along`
* `SatakeTheory.MainEquivalence.isIntegralHom_isogenyHom`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace AlgebraicGeometry

set_option backward.isDefEq.respectTransparency.types false in
/-- Integral morphisms descend along flat covers. -/
theorem isIntegralHom_of_isPullback {P X Y Z : Scheme.{u}} {p : P ⟶ X} {q : P ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} (h : IsPullback p q f g)
    (hf : (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme) f)
    (hp : IsIntegralHom p) : IsIntegralHom g := by
  obtain ⟨h₁, h₂⟩ := IsIntegralHom.iff_universallyClosed_and_isAffineHom.1 hp
  exact IsIntegralHom.iff_universallyClosed_and_isAffineHom.2
    ⟨MorphismProperty.of_isPullback_of_descendsAlong (P := @UniversallyClosed) h hf h₁,
      MorphismProperty.of_isPullback_of_descendsAlong (P := @IsAffineHom) h hf h₂⟩

namespace SchemeTorsor

variable {B : Scheme.{u}} {G G' : Over B} [GrpObj G] [GrpObj G'] {π : G ⟶ G'} {Y : Over B}

omit [GrpObj G] in
set_option backward.isDefEq.respectTransparency.types false in
/-- The projection from a product with a smooth scheme is smooth. -/
theorem smooth_fst [Smooth G.hom] (Z : Over B) : Smooth (fst Z G).left := by
  rw [Over.fst_left]
  exact MorphismProperty.pullback_fst _ _ inferInstance

set_option backward.isDefEq.respectTransparency.types false in
/-- Torsors under smooth groups are smooth. -/
theorem smooth_proj [Smooth G.hom] (P : SchemeTorsor G Y) : Smooth P.proj.left :=
  MorphismProperty.of_isPullback_of_descendsAlong (P := @Smooth)
    (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)
    (P.isPullback.map (Over.forget B)).flip
    ⟨⟨P.surjective, P.flat⟩, P.locallyOfFinitePresentation⟩ (smooth_fst P.tot)

variable {E : SchemeTorsor G Y} {T : SchemeTorsor G' Y} {t : E.tot ⟶ T.tot}
  (ht_proj : t ≫ T.proj = E.proj)
  (ht : E.act ≫ t = lift (fst E.tot G ≫ t) (snd E.tot G ≫ π) ≫ T.act)

include ht_proj ht

/-- The map to an induced torsor is locally the map of groups. -/
theorem isPullback_act_whiskerLeft :
    IsPullback (E.tot ◁ π) E.act (lift (fst E.tot G' ≫ t) (snd E.tot G') ≫ T.act) t := by
  have h := (isPullback_map_fst t G').paste_horiz T.isPullback
  rw [ht_proj] at h
  refine (IsPullback.of_bot ?_ ?_ h).flip
  · rw [ht_proj, whiskerLeft_fst]
    exact E.isPullback
  · rw [ht]
    simp [comp_lift_assoc]

set_option backward.isDefEq.respectTransparency.types false in
/-- **The map to the torsor induced along an integral map of groups is integral.** -/
theorem isIntegralHom_of_along [IsIntegralHom π.left] : IsIntegralHom t.left := by
  have h := (isPullback_map_fst t G').paste_horiz T.isPullback
  rw [ht_proj] at h
  have hQ : (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme)
      (lift (fst E.tot G' ≫ t) (snd E.tot G') ≫ T.act).left :=
    MorphismProperty.of_isPullback (h.map (Over.forget B)).flip
      ⟨⟨E.surjective, E.flat⟩, E.locallyOfFinitePresentation⟩
  have hπ : IsIntegralHom (E.tot ◁ π).left :=
    MorphismProperty.of_isPullback
      ((FourierMukai.isPullback_snd_whiskerLeft E.tot π).map (Over.forget B)) ‹_›
  exact isIntegralHom_of_isPullback ((isPullback_act_whiskerLeft ht_proj ht).map (Over.forget B))
    hQ hπ

omit ht_proj ht

/-- **Maps of torsors extend over a normal base if the maps of induced torsors do.** -/
theorem exists_mapOver_of_along [Smooth G.hom] [IsIntegralHom π.left] {Y' Y₀ : Over B} {j : Y' ⟶ Y}
    [QuasiCompact j.left] [QuasiSeparated j.left] [IsIso (Scheme.Hom.fromNormalization j.left)]
    {g : Y ⟶ Y₀} {g' : Y' ⟶ Y₀} {E' : SchemeTorsor G Y'} {P : SchemeTorsor G Y₀}
    {P' : SchemeTorsor G' Y₀} (e : MapOver j E' E) (ht_proj : t ≫ T.proj = E.proj)
    (ht : E.act ≫ t = lift (fst E.tot G ≫ t) (snd E.tot G ≫ π) ≫ T.act) {p : P.tot ⟶ P'.tot}
    (hp_proj : p ≫ P'.proj = P.proj)
    (hp : P.act ≫ p = lift (fst P.tot G ≫ p) (snd P.tot G ≫ π) ≫ P'.act) (m : MapOver g T P')
    (m' : MapOver g' E' P) (h : m'.hom ≫ p = e.hom ≫ t ≫ m.hom) :
    ∃ n : MapOver g E P, e.hom ≫ n.hom = m'.hom ∧ n.hom ≫ p = t ≫ m.hom := by
  have hi := isIntegralHom_of_along hp_proj hp
  obtain ⟨n, ⟨h₁, h₂⟩, -⟩ :=
    existsUnique_lift_of_isPullback_over e.isPullback.flip E.smooth_proj hi h
  have hn : E.act ≫ n = lift (fst E.tot G ≫ n) (snd E.tot G) ≫ P.act := by
    have hG : Smooth (fst E.tot G ≫ E.proj).left := by
      have := E.smooth_proj
      have := smooth_fst (G := G) E.tot
      rw [Over.comp_left]
      infer_instance
    refine (existsUnique_lift_of_isPullback_over
      ((isPullback_map_fst e.hom G).paste_vert e.isPullback).flip hG hi (t := E'.act ≫ m'.hom)
      (s := E.act ≫ t ≫ m.hom) ?_).unique ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · rw [Category.assoc, h, reassoc_of% e.act_hom]
    · rw [← reassoc_of% e.act_hom, h₁]
    · rw [Category.assoc, h₂]
    · rw [m'.act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc, h₁]
    · rw [Category.assoc, hp, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, Category.assoc, h₂,
        reassoc_of% ht, m.act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc]
  refine ⟨⟨n, isPullback_of_equivariant n ?_ hn, hn⟩, h₁, h₂⟩
  rw [← hp_proj, reassoc_of% h₂, m.isPullback.w, reassoc_of% ht_proj]

end SchemeTorsor

end AlgebraicGeometry

namespace SatakeTheory.MainEquivalence

open AlgebraicGeometry HopfAlgebra LanglandsStatement
open _root_.MainEquivalence (IsIsogeny)

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H₁ H₂ : Type u} [CommRing H₁]
  [HopfAlgebra k H₁] [CommRing H₂] [HopfAlgebra k H₂] {Λ₁ Λ₂ : Type u} [AddCommGroup Λ₁]
  [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂] [Module.Free ℤ Λ₂]
  [Module.Finite ℤ Λ₂] {P₁ : Pinning k H₁ Λ₁} {P₂ : Pinning k H₂ Λ₂} {φ : H₂ →ₐc[k] H₁}
  {f : Λ₂ →+ Λ₁} [ConnectedSpace (PrimeSpectrum H₁)] [ConnectedSpace (PrimeSpectrum H₂)]

set_option backward.isDefEq.respectTransparency.types false in
/-- **Isogenies are integral.** -/
theorem isIntegralHom_isogenyHom (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂)
    (h : IsIsogeny P₁ P₂ φ f) : IsIntegralHom (isogenyHom φ).left := by
  let K := AddMonoidAlgebra k (Λ₁ ⧸ f.range)
  have := h.finite_quotient
  have hK : IsIntegralHom (hopfGroup k K).hom :=
    IsIntegralHom.SpecMap_iff.2 (algebraMap_isIntegral_iff.2 inferInstance)
  have hfst : IsIntegralHom (fst (hopfGroup k H₁) (hopfGroup k K)).left := by
    rw [Over.fst_left]
    exact MorphismProperty.pullback_fst _ _ hK
  obtain ⟨hp, h₃, h₄, h₅⟩ := isPullback_centralMul h₁ h₂ h
  exact isIntegralHom_of_isPullback (hp.map (Over.forget _)).flip ⟨⟨h₄, h₃⟩, h₅⟩ hfst

end SatakeTheory.MainEquivalence
