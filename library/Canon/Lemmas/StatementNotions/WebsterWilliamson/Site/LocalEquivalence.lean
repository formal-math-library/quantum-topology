import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.Transfer
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.DirectImage
import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv

/-!
# Locally equivalent presentations of a quotient stack

The functor of the quotient groupoids of an action is not a sheaf. So a map of quotient stacks may
be an equivalence after sheafification, although some points of the target are images only locally.
Such a map does not change the sheaves on the charts.

## Main definitions

* `WebsterWilliamson.QuotientStack.Map.IsLocalEquivalence`: the local equivalences.

## Main results

* `WebsterWilliamson.QuotientStack.Map.IsLocalEquivalence.isEquivalence_inverseImage`: the inverse
  image is an equivalence of the categories of sheaves.
* `WebsterWilliamson.QuotientStack.Map.IsLocalEquivalence.bijective_mapExtAddHom`: it does not change
  extensions.
-/

universe w w'

open CategoryTheory Limits Abelian

noncomputable section

namespace WebsterWilliamson.QuotientStack

section Points

variable {k : Type} [CommRing k] {S T : QuotientStack k}

/-- The translates of a smooth point are smooth. -/
theorem IsSmooth.smul {A : Type} [CommRing A] [Algebra k A] {x : S.Points A} (hx : IsSmooth x)
    (g : S.Group A) : IsSmooth (g • x) := by
  intro B _ _ I hI y f h hy
  obtain ⟨f', g', h₁, h₂, h₃⟩ := hx B I hI y f (h * mapGroup f g) (by
    rwa [mul_smul, ← mapPoint_smul])
  refine ⟨f', g' * (mapGroup f' g)⁻¹, h₁, ?_, ?_⟩
  · rw [map_mul, h₂, map_inv, ← mapGroup_comp, h₁, mul_inv_cancel_right]
  · rw [mapPoint_smul, mul_smul, inv_smul_smul, h₃]

/-- A map of quotient stacks is a local equivalence if it is fully faithful on the groupoids of the
points, if every point of the target comes étale locally from a point of the source, and if it does
so globally as soon as it does so modulo an ideal with square zero. -/
structure Map.IsLocalEquivalence (φ : Map S T) : Prop where
  existsUnique {A : Type} [CommRing A] [Algebra k A] (x y : S.Points A) (h : T.Group A) :
    h • φ.onPoints x = φ.onPoints y → ∃! g : S.Group A, g • x = y ∧ φ.onGroup A g = h
  exists_lift {A : Type} [CommRing A] [Algebra k A] {I : Ideal A} (hI : I ^ 2 = ⊥) (y : T.Points A)
    (x : S.Points (A ⧸ I)) (h : T.Group (A ⧸ I)) :
    h • φ.onPoints x = mapPoint (Ideal.Quotient.mkₐ k I) y →
      ∃ (x' : S.Points A) (h' : T.Group A), h' • φ.onPoints x' = y
  exists_etale {A : Type} [CommRing A] [Algebra k A] (y : T.Points A) (P : PrimeSpectrum A) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra k B) (_ : Algebra A B) (_ : IsScalarTower k A B)
      (x : S.Points B) (h : T.Group B), Algebra.Etale A B ∧
        P ∈ Set.range (PrimeSpectrum.comap (algebraMap A B)) ∧
          h • φ.onPoints x = mapPoint (IsScalarTower.toAlgHom k A B) y

namespace Map.IsLocalEquivalence

variable {φ : Map S T} (hφ : φ.IsLocalEquivalence)
include hφ

/-- A local equivalence is smooth. -/
theorem isSmooth : φ.IsSmooth := by
  intro A _ _ x hx B _ _ I hI y f g hg
  let q := Ideal.Quotient.mkₐ k I
  obtain ⟨y', h, rfl⟩ := hφ.exists_lift hI y (mapPoint f x) g (by rwa [φ.onPoints_mapPoint])
  obtain ⟨s, ⟨hs, hs'⟩, -⟩ := hφ.existsUnique (mapPoint f x) (mapPoint q y') ((mapGroup q h)⁻¹ * g)
    (by rw [mul_smul, φ.onPoints_mapPoint, hg, mapPoint_smul, inv_smul_smul, φ.onPoints_mapPoint])
  obtain ⟨f', s', h₁, h₂, h₃⟩ := hx B I hI y' f s hs
  refine ⟨f', h * φ.onGroup B s', h₁, ?_, ?_⟩
  · rw [map_mul, ← φ.onGroup_mapGroup, h₂, hs', mul_inv_cancel_left]
  · rw [mul_smul, ← φ.onPoints_mapPoint, ← φ.onPoints_smul, h₃]

/-- A point of the source of a local equivalence is smooth if its image is. -/
theorem isSmooth_of_onPoints {A : Type} [CommRing A] [Algebra k A] {x : S.Points A}
    (hx : QuotientStack.IsSmooth (φ.onPoints x)) : QuotientStack.IsSmooth x := by
  intro B _ _ I hI y f g hg
  let q := Ideal.Quotient.mkₐ k I
  obtain ⟨f', h, h₁, h₂, h₃⟩ := hx B I hI (φ.onPoints y) f (φ.onGroup _ g) (by
    rw [← φ.onPoints_mapPoint, ← φ.onPoints_smul, hg, φ.onPoints_mapPoint])
  obtain ⟨g', ⟨h₄, h₅⟩, -⟩ := hφ.existsUnique (mapPoint f' x) y h (by rw [φ.onPoints_mapPoint, h₃])
  refine ⟨f', g', h₁, ?_, h₄⟩
  refine (hφ.existsUnique (mapPoint f x) (mapPoint q y) (φ.onGroup _ g)
    (by rw [← φ.onPoints_smul, hg])).unique ⟨?_, ?_⟩ ⟨hg, rfl⟩
  · rw [← h₁, mapPoint_comp, ← mapPoint_smul, h₄]
  · rw [φ.onGroup_mapGroup, h₅, h₂]

end Map.IsLocalEquivalence

end Points

open Chart

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {φ : Map S T}

namespace Map.IsLocalEquivalence

variable (hφ : φ.IsLocalEquivalence)
include hφ

theorem faithful_chartMap : (chartMap (F := F) hφ.isSmooth).Faithful where
  map_injective {p q} f g h :=
    Hom.ext congr(($h).algHom) congr(($h).power) <|
      (hφ.existsUnique p.point (mapPoint f.algHom q.point) (φ.onGroup _ f.translation) (by
        rw [← φ.onPoints_smul, f.translation_smul])).unique ⟨f.translation_smul, rfl⟩
          ⟨g.translation_smul.trans (congrArg (mapPoint · q.point) congr(($h).algHom).symm),
            congr(($h).translation).symm⟩

theorem full_chartMap : (chartMap (F := F) hφ.isSmooth).Full where
  map_surjective {p q} f := by
    let a : q.ring →ₐ[k] p.ring := f.algHom
    obtain ⟨g, ⟨hg, hg'⟩, -⟩ := hφ.existsUnique p.point (mapPoint a q.point) f.translation
      (f.translation_smul.trans (φ.onPoints_mapPoint ..).symm)
    exact ⟨.mk a f.power f.algHom_frobenius g hg f.level_le, Hom.ext rfl rfl hg'⟩

theorem isCoverDense_chartMap :
    (chartMap (F := F) hφ.isSmooth).IsCoverDense (etaleTopology T F) where
  is_cover q P := by
    obtain ⟨B, _, _, _, _, x, h, hB, hP, hx⟩ := hφ.exists_etale q.point P
    let : Algebra F B := Algebra.compHom B (algebraMap F q.ring)
    have : IsScalarTower F q.ring B := .of_algebraMap_eq fun _ ↦ rfl
    have : IsScalarTower k F B := .of_algebraMap_eq fun c ↦
      (IsScalarTower.algebraMap_apply k q.ring B c).trans
        (congrArg (algebraMap q.ring B) (IsScalarTower.algebraMap_apply k F q.ring c))
    have : Algebra.FiniteType F B := .trans (S := q.ring) inferInstance inferInstance
    let i := IsScalarTower.toAlgHom k q.ring B
    have hi : i.toRingHom.Etale := RingHom.etale_algebraMap.2 hB
    have hx' : QuotientStack.IsSmooth (φ.onPoints x) := by
      rw [← inv_smul_eq_iff.2 hx.symm]
      exact (q.isSmooth.mapPoint i hi.formallyEtale).smul _
    let p : Chart S F := .mk B x (hφ.isSmooth_of_onPoints hx') q.level
    let f : (chartMap hφ.isSmooth).obj p ⟶ q := .mk i 0
      (fun c ↦ (IsScalarTower.algebraMap_apply F q.ring B c).symm) h hx le_rfl
    exact ⟨_, f, Presieve.in_coverByImage _ f, ⟨rfl, rfl, hi⟩, hP⟩

theorem isDenseSubsite_chartMap : (chartMap (F := F) hφ.isSmooth).IsDenseSubsite
    (etaleTopology S F) (etaleTopology T F) := by
  have := hφ.faithful_chartMap F
  have := hφ.full_chartMap F
  exact
    { isCoverDense' := hφ.isCoverDense_chartMap F
      functorPushforward_mem_iff {p R} := by
        refine ⟨fun h ↦ ?_, (coverPreserving_chartMap hφ.isSmooth).cover_preserve⟩
        have h := (chartMap hφ.isSmooth).cover_lift (etaleTopology S F) (etaleTopology T F) h
        rwa [← (Sieve.fullyFaithfulFunctorGaloisCoinsertion (chartMap hφ.isSmooth) p).u_l_eq R] }

variable (R : Type) [CommRing R]

/-- The inverse image under a local equivalence is an equivalence of the categories of sheaves. -/
theorem isEquivalence_inverseImage : (inverseImage (F := F) hφ.isSmooth R).IsEquivalence := by
  have := hφ.isDenseSubsite_chartMap F
  have (q : (Chart T F)ᵒᵖ) : HasLimitsOfShape
      (StructuredArrow q (chartMap (F := F) hφ.isSmooth).op) (ModuleCat.{0} R) :=
    hasLimitsOfShape_of_essentiallySmall.{0, 0} _ _
  exact inferInstanceAs ((chartMap (F := F) hφ.isSmooth).sheafPushforwardContinuous
    (ModuleCat.{0} R) (etaleTopology S F) (etaleTopology T F)).IsEquivalence

variable {F R}

/-- A local equivalence does not change extensions. -/
theorem bijective_mapExtAddHom [HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} R))]
    [HasExt.{w'} (Sheaf (etaleTopology T F) (ModuleCat.{0} R))]
    (X Y : Sheaf (etaleTopology T F) (ModuleCat.{0} R)) (n : ℕ) :
    Function.Bijective ((inverseImage hφ.isSmooth R).mapExtAddHom X Y n) := by
  have := hφ.isEquivalence_inverseImage F R
  let e := (inverseImage (F := F) hφ.isSmooth R).asEquivalence
  let adj : e.inverse ⊣ inverseImage hφ.isSmooth R := e.symm.toAdjunction
  exact StatementNotions.WebsterWilliamson.Edge.bijective_mapExtAddHom_of_isIso_counit adj
    (inferInstanceAs (IsIso (e.symm.counit.app X))) Y n

end Map.IsLocalEquivalence

end WebsterWilliamson.QuotientStack
