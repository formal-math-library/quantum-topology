import Canon.Lemmas.ClassicalLanglands.Picard.Descent.ZariskiGlue
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.KFlatFamily.OpenImmersion
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.ModelLineBundle

/-!
# Sheaves in a degree are recognised locally

In a family of derived categories the cohomology sheaves of an object do not depend on the
complex representing it.  So the sheaf of an object that is a sheaf in a degree is unique, and an
object whose derived inverse images along a cover by open immersions are line bundles in a degree
is a line bundle in that degree.

See more: Stacks Project, Lemma 20.52.2 (after Thomason and Trobaugh, 1990).

## Main results

* `AlgebraicGeometry.Scheme.IsDerivedQCohFamily.nonempty_homology_iso`: the cohomology sheaves.
* `AlgebraicGeometry.Scheme.IsDerivedQCohFamily.nonempty_iso_of_isSheafInDegree`: uniqueness.
* `AlgebraicGeometry.Scheme.IsDerivedQCohFamily.exists_isInvertible_of_cover`: the local criterion.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme

open SatakeTheory.RankOne _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open _root_.AlgebraicGeometry.Scheme.Modules

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)} {E : SSet.{u + 1}}
  {L : nerve (KFlatTuple P) ⟶ E} {q : E ⟶ operatorBase P} {X : P.FullSubcategory}
  {x : (familyValue q X : SSet.{u + 1}) _⦋0⦌}

namespace IsDerivedQCohFamily

variable (h : IsDerivedQCohFamily P L q)

include h

/-- Complexes representing the same object have isomorphic cohomology sheaves. -/
theorem nonempty_homology_iso {K K' : (isKFlatQuasicoherent X.obj.left).FullSubcategory}
    (hK : IsModelledOn q L x K) (hK' : IsModelledOn q L x K') (m : ℤ) :
    Nonempty (K.obj.homology m ≅ K'.obj.homology m) := by
  let G : (isKFlatQuasicoherent X.obj.left).FullSubcategory ⥤
      ULiftHom.{u + 1} X.obj.left.Modules :=
    (isKFlatQuasicoherent X.obj.left).ι ⋙
      HomologicalComplex.homologyFunctor X.obj.left.Modules (ComplexShape.up ℤ) m ⋙ ULiftHom.up
  have hG : (kFlatQuasiIso X.obj.left).IsInvertedBy G := fun A B f hf => by
    have : QuasiIso ((isKFlatQuasicoherent X.obj.left).ι.map f) := hf
    have : IsIso ((HomologicalComplex.homologyFunctor X.obj.left.Modules (ComplexShape.up ℤ) m).map
        ((isKFlatQuasicoherent X.obj.left).ι.map f)) :=
      (quasiIsoAt_iff_isIso_homologyMap _ _).1 (QuasiIso.quasiIsoAt m)
    exact Functor.map_isIso ULiftHom.up _
  obtain ⟨F, ⟨θ⟩⟩ :=
    exists_extension_of_isLocalizationAt (h.isLocalizationAt_modelLocalization X) G hG
  obtain ⟨e, he⟩ := (h.isRepresentedBy_iff x K).1 hK
  obtain ⟨e', he'⟩ := (h.isRepresentedBy_iff x K').1 hK'
  have i := (isInvertibleEdge_iff_isIso_homEquiv _).1 (he.map F)
  have i' := (isInvertibleEdge_iff_isIso_homEquiv _).1 (he'.map F)
  exact ⟨(ULiftHom.down).mapIso ((θ.app K).symm ≪≫
    (@asIso _ _ _ _ (nerve.homEquiv (e.map F)) i).symm ≪≫
    @asIso _ _ _ _ (nerve.homEquiv (e'.map F)) i' ≪≫ θ.app K')⟩

/-- **The sheaf of an object in a degree is unique.** -/
theorem nonempty_iso_of_isSheafInDegree {M M' : X.obj.left.Modules} {n : ℤ}
    (hM : IsPlacedSheaf q L M n x) (hM' : IsPlacedSheaf q L M' n x) : Nonempty (M ≅ M') := by
  obtain ⟨K, hK, -, ⟨e⟩⟩ := hM
  obtain ⟨K', hK', -, ⟨e'⟩⟩ := hM'
  obtain ⟨i⟩ := h.nonempty_homology_iso hK hK' n
  exact ⟨e.symm ≪≫ i ≪≫ e'⟩

/-- **An object that is locally a line bundle in a degree is one.** -/
theorem exists_isInvertible_of_cover {ι : Type*} {U : ι → P.FullSubcategory}
    (f : ∀ i, U i ⟶ X) [∀ i, IsOpenImmersion (f i).hom.left]
    (hf : ∀ p : X.obj.left, ∃ i, p ∈ Set.range (f i).hom.left)
    {T : ∀ i, (familyValue q X : SSet.{u + 1}) ⟶ familyValue q (U i)}
    (hT : ∀ i, IsFamilyPullback q (f i) (T i)) {n : ℤ}
    (hx : ∀ i, ∃ N : (U i).obj.left.Modules,
      N.IsInvertible ∧ IsPlacedSheaf q L N n ((T i).app _ x)) :
    ∃ M : X.obj.left.Modules, M.IsInvertible ∧ IsPlacedSheaf q L M n x := by
  obtain ⟨K, hK⟩ := h.exists_isRepresentedBy x
  have key (i : ι) (m : ℤ) : ∃ K' : (isKFlatQuasicoherent (U i).obj.left).FullSubcategory,
      IsModelledOn q L ((T i).app _ x) K' ∧
        Nonempty (K'.obj.homology m ≅
          (Modules.pullback (f i).hom.left).obj (K.obj.homology m)) := by
    obtain ⟨e, he⟩ := (hT i).exists_edge_modelLocalization h hK
    have := preservesHomology_pullback_of_isOpenImmersion (f i).hom.left
    exact ⟨_, (h.isRepresentedBy_iff _ _).2 ⟨e, he⟩,
      ⟨(K.obj.sc m).mapHomologyIso (Modules.pullback (f i).hom.left)⟩⟩
  refine ⟨K.obj.homology n, IsInvertible.of_forall_restrict (fun i => (f i).hom.left) ?_ fun i =>
    ?_,
    K, hK, fun m hm => isZero_of_pullback (fun i => (f i).hom.left) hf _ fun i => ?_,
    ⟨Iso.refl _⟩⟩
  · refine eq_top_iff.2 fun p _ => ?_
    obtain ⟨i, hi⟩ := hf p
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨i, hi⟩
  · obtain ⟨N, hN, K₁, hK₁, -, ⟨e⟩⟩ := hx i
    obtain ⟨K₂, hK₂, ⟨a⟩⟩ := key i n
    obtain ⟨b⟩ := h.nonempty_homology_iso hK₂ hK₁ n
    exact hN.of_iso ((restrictFunctorIsoPullback (f i).hom.left).app _ ≪≫ a.symm ≪≫ b ≪≫ e).symm
  · obtain ⟨N, hN, K₁, hK₁, h₀, -⟩ := hx i
    obtain ⟨K₂, hK₂, ⟨a⟩⟩ := key i m
    obtain ⟨b⟩ := h.nonempty_homology_iso hK₂ hK₁ m
    exact (h₀ m hm).of_iso (a.symm ≪≫ b)

end IsDerivedQCohFamily

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme

end
