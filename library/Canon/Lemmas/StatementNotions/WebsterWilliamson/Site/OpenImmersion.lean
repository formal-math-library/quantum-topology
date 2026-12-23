import Canon.Lemmas.StatementNotions.WebsterWilliamson.OpenLocalisation
import Canon.Lemmas.StatementNotions.WebsterWilliamson.OpenSubsite
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.Transfer
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.DirectImage
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenSubsite

/-!
# Sheaves on an open part of a quotient stack

Let a smooth map of quotient stacks be bijective on the groups and injective on the spaces. Then the
charts of the source are the charts of the target that map to the image, an open subsite. If a sheaf
on the target vanishes off the image, it is the extension by zero of its restriction. So its
extensions are those of the restrictions.

## Main definitions

* `WebsterWilliamson.QuotientStack.imagePart`: the charts that factor through the map.
* `WebsterWilliamson.QuotientStack.IsSupportedOn`: a sheaf vanishes off the image.

## Main results

* `WebsterWilliamson.QuotientStack.isEquivalence_toImagePart`: the charts of the source are those
  that factor through the map.
* `WebsterWilliamson.QuotientStack.bijective_mapExtAddHom_of_isSupportedOn`: the extensions of a
  sheaf that vanishes off the image.
-/

universe w w'

open CategoryTheory Limits

noncomputable section

namespace WebsterWilliamson.QuotientStack

section Smooth

variable {k : Type} [CommRing k] {S T : QuotientStack k} {φ : Map S T}

/-- A point is smooth if its image is, for a map that is bijective on the groups and injective on
the spaces. -/
theorem IsSmooth.of_onPoints
    (h₁ : ∀ (A : Type) [CommRing A] [Algebra k A], Function.Bijective (φ.onGroup A))
    (h₂ : ∀ (A : Type) [CommRing A] [Algebra k A],
      Function.Injective (φ.onPoints : S.Points A → T.Points A))
    {A : Type} [CommRing A] [Algebra k A] {x : S.Points A} (hx : IsSmooth (φ.onPoints x)) :
    IsSmooth x := by
  intro B _ _ I hI y f g h
  obtain ⟨f', g', e₁, e₂, e₃⟩ := hx B I hI (φ.onPoints y) f (φ.onGroup _ g) (by
    rw [← φ.onPoints_mapPoint, ← φ.onPoints_smul, h, φ.onPoints_mapPoint])
  obtain ⟨g', rfl⟩ := (h₁ B).2 g'
  refine ⟨f', g', e₁, (h₁ _).1 ?_, h₂ _ ?_⟩
  · rw [φ.onGroup_mapGroup, e₂]
  · rw [φ.onPoints_smul, φ.onPoints_mapPoint, e₃]

end Smooth

open Chart

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {φ : Map S T} (hφ : φ.IsSmooth)

/-- A sheaf vanishes off the image of a map of quotient stacks: a section is zero near every point
that has no neighbourhood in the image. -/
def IsSupportedOn (φ : Map S T) {R : Type} [CommRing R]
    (X : Sheaf (etaleTopology T F) (ModuleCat.{0} R)) : Prop :=
  ∀ (q : Chart T F) (x : X.obj.obj (.op q)) (P : PrimeSpectrum q.ring), ∃ (q' : Chart T F)
    (f : q' ⟶ q), IsEtale f ∧ P ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom) ∧
      (q'.point ∈ Set.range φ.onPoints ∨ X.obj.map f.op x = 0)

variable (F φ) in
/-- The charts that factor through a map of quotient stacks: an element of the group carries the
point of the chart to the image of a point of the source. -/
def imagePart : ObjectProperty (Chart T F) :=
  fun q ↦ ∃ g : T.Group q.ring, g • q.point ∈ Set.range φ.onPoints

/-- Charts of the source as charts that factor through the map. -/
def toImagePart : Chart S F ⥤ (imagePart F φ).FullSubcategory :=
  (imagePart F φ).lift (chartMap hφ) fun p ↦ ⟨1, p.point, (one_smul _ _).symm⟩

/-- A chart over a chart that factors through the map factors through it. -/
theorem imagePart_of_hom ⦃p q : Chart T F⦄ (f : p ⟶ q) : imagePart F φ q → imagePart F φ p :=
  fun ⟨g, x, hx⟩ ↦ ⟨mapGroup f.algHom g * f.translation, mapPoint f.algHom x, by
    rw [φ.onPoints_mapPoint, hx, mapPoint_smul, mul_smul, f.translation_smul]⟩

/-- The charts of the source have the same topology, if they are those that factor through `φ`. -/
theorem isDenseSubsite_toImagePart [(toImagePart (F := F) hφ).IsEquivalence]
    [(imagePart F φ).ι.LocallyCoverDense (etaleTopology T F)] :
    (toImagePart hφ).IsDenseSubsite (etaleTopology S F)
      ((imagePart F φ).ι.restrictedTopology (etaleTopology T F)) where
  functorPushforward_mem_iff {p R} := by
    rw [Functor.mem_restrictedTopology_iff, ← Sieve.functorPushforward_comp]
    refine ⟨fun h ↦ ?_, (coverPreserving_chartMap hφ).cover_preserve⟩
    have h := (chartMap hφ).cover_lift (etaleTopology S F) (etaleTopology T F) h
    rwa [← (Sieve.fullyFaithfulFunctorGaloisCoinsertion
      (toImagePart hφ ⋙ (imagePart F φ).ι) p).u_l_eq R]

variable (h₁ : ∀ (A : Type) [CommRing A] [Algebra k A], Function.Bijective (φ.onGroup A))
  (h₂ : ∀ (A : Type) [CommRing A] [Algebra k A],
    Function.Injective (φ.onPoints : S.Points A → T.Points A))
include h₁ h₂

/-- The charts of the source are those that factor through the map. -/
theorem isEquivalence_toImagePart : (toImagePart (F := F) hφ).IsEquivalence where
  faithful := ⟨fun {p q f g} h ↦ by
    have h := congrArg (fun f ↦ (imagePart F φ).ι.map f) h
    exact Hom.ext congr(($h).algHom) congr(($h).power) ((h₁ _).1 congr(($h).translation))⟩
  full := ⟨fun {p q} f ↦ by
    let f' : (chartMap hφ).obj p ⟶ (chartMap hφ).obj q := (imagePart F φ).ι.map f
    obtain ⟨g, hg⟩ := (h₁ p.ring).2 f'.translation
    exact ⟨.mk f'.algHom f'.power f'.algHom_frobenius g (h₂ _ ((φ.onPoints_smul ..).trans
      ((congrArg (· • φ.onPoints p.point) hg).trans (f'.translation_smul.trans
        (φ.onPoints_mapPoint ..).symm)))) f'.level_le,
      (imagePart F φ).ι.map_injective (Hom.ext rfl rfl hg)⟩⟩
  essSurj := ⟨fun q ↦ by
    obtain ⟨g, y, hy⟩ := q.2
    obtain ⟨g, rfl⟩ := (h₁ _).2 g
    obtain ⟨x, hx⟩ : q.1.point ∈ Set.range φ.onPoints :=
      ⟨g⁻¹ • y, by rw [φ.onPoints_smul, hy, map_inv, inv_smul_smul]⟩
    let c (y : {y : T.Points q.1.ring // IsSmooth y}) : Chart T F := .mk q.1.ring y.1 y.2 q.1.level
    have hx' : IsSmooth (φ.onPoints x) := hx ▸ q.1.isSmooth
    have h : c ⟨_, hx'⟩ = c ⟨_, q.1.isSmooth⟩ := congrArg c (Subtype.ext hx)
    exact ⟨.mk q.1.ring x (.of_onPoints h₁ h₂ hx') q.1.level,
      ⟨(imagePart F φ).isoMk (eqToIso (show (chartMap hφ).obj _ = q.1 from h))⟩⟩⟩

/-- **Open parts.** Let a smooth map be bijective on the groups and injective on the spaces. The
extensions of a sheaf that vanishes off its image are those of the restrictions. -/
theorem bijective_mapExtAddHom_of_isSupportedOn {R : Type} [CommRing R]
    [PreservesFiniteColimits (inverseImage (F := F) hφ R)]
    [HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} R))]
    [HasExt.{w'} (Sheaf (etaleTopology T F) (ModuleCat.{0} R))]
    {X : Sheaf (etaleTopology T F) (ModuleCat.{0} R)} (hX : IsSupportedOn φ X)
    (Y : Sheaf (etaleTopology T F) (ModuleCat.{0} R)) (n : ℕ) :
    Function.Bijective ((inverseImage hφ R).mapExtAddHom X Y n) := by
  let P := imagePart F φ
  have hP := imagePart_of_hom (F := F) (φ := φ)
  let K := P.ι.restrictedTopology (etaleTopology T F)
  have := locallyCoverDense_ι hP (etaleTopology T F)
  have := isContinuous_ι hP (etaleTopology T F)
  -- the extension by zero is exact, and its counit is a monomorphism
  let adj := P.ι.sheafAdjunctionContinuous (ModuleCat.{0} R) K (etaleTopology T F)
  let adj' := P.ι.sheafAdjunctionCocontinuous (ModuleCat.{0} R) K (etaleTopology T F)
  have (Z : Sheaf (etaleTopology T F) (ModuleCat.{0} R)) : Mono (adj.counit.app Z) :=
    mono_counit_app hP Z
  have : (P.ι.sheafPushforwardContinuous (ModuleCat.{0} R) K (etaleTopology T F)).Additive := { }
  have := adj.left_adjoint_additive
  have := preservesFiniteLimits_extension adj adj'
  have : IsIso adj.unit :=
    (Adjunction.Triple.mk adj adj').isIso_unit_iff_isIso_counit.2 inferInstance
  -- the counit is an epimorphism on `X`
  have h : IsIso ((P.ι.sheafPushforwardContinuous (ModuleCat.{0} R) K (etaleTopology T F)).map
      (adj.counit.app X)) :=
    isIso_of_hom_comp_eq_id (adj.unit.app _) (adj.right_triangle_components X)
  have : Sheaf.IsLocallySurjective (adj.counit.app X) := ⟨fun {q} x Q ↦ by
    obtain ⟨q', f, hf, hQ, h' | h'⟩ := hX q x Q
    · have h := (isIso_iff_of_reflects_iso _ (sheafToPresheaf K (ModuleCat.{0} R))).2 h
      have h := (ConcreteCategory.isIso_iff_bijective _).1
        ((NatTrans.isIso_iff_isIso_app _).1 h (.op ⟨q', 1, by rwa [one_smul]⟩))
      exact ⟨q', f, h.2 _, hf, hQ⟩
    · exact ⟨q', f, ⟨0, (map_zero _).trans h'.symm⟩, hf, hQ⟩⟩
  have hX' : IsIso (adj.counit.app X) := isIso_of_mono_of_epi _
  -- sheaves on the source are sheaves on the subsite
  have := isEquivalence_toImagePart (F := F) hφ h₁ h₂
  have := isDenseSubsite_toImagePart (F := F) hφ
  have (q : P.FullSubcategoryᵒᵖ) : HasLimitsOfShape (StructuredArrow q (toImagePart hφ).op)
      (ModuleCat.{0} R) := hasLimitsOfShape_of_essentiallySmall.{0, 0} _ _
  let W := (toImagePart hφ).sheafPushforwardContinuous (ModuleCat.{0} R) (etaleTopology S F) K
  let adj₀ : W.inv ⋙ P.ι.sheafPullback (ModuleCat.{0} R) K (etaleTopology T F) ⊣
      inverseImage hφ R := W.asEquivalence.symm.toAdjunction.comp adj
  refine StatementNotions.WebsterWilliamson.Edge.bijective_mapExtAddHom_of_isIso_counit adj₀ ?_ Y n
  rw [Adjunction.comp_counit_app]
  exact IsIso.comp_isIso' (Functor.map_isIso _ _) hX'

end WebsterWilliamson.QuotientStack
