import Canon.Lemmas.Algebra.Homology.AlternatingCech.Complexes
import Canon.Lemmas.Algebra.Homology.AlternatingCech.QuasiIso
import Canon.Lemmas.Algebra.Homology.FiniteTotalisation
import Canon.Lemmas.SatakeTheory.RankOne.ComplexTransformations

/-!
# Functors of complexes, followed by functors of their terms

Isomorphisms between composites of functors of complexes, and quasi-isomorphisms of total
complexes, for arbitrary categories.

## Main definitions and results

* `SatakeTheory.RankOne.liftTermsPostcomp`: complexes with terms in a full subcategory, followed by a
  functor of the terms.
* `SatakeTheory.RankOne.quasiIso_map_of_iso_totalOn`: total complexes of diagrams after totalisations.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

noncomputable section

open CategoryTheory Limits

namespace SatakeTheory.RankOne

section Lift

variable {C M A D : Type*} [Category C] [Category M] [Category A] [Category D]
  [HasZeroMorphisms M] [HasZeroMorphisms A] [HasZeroMorphisms D] {P : ObjectProperty A}
  {ι : Type*} {c : ComplexShape ι} {T : C ⥤ HomologicalComplex M c}
  {L : HomologicalComplex M c ⥤ HomologicalComplex M c} {R : M ⥤ A} {G : A ⥤ D}
  {hR : R.PreservesZeroMorphisms} {hRG : (R ⋙ G).PreservesZeroMorphisms}
  {hG : (P.ι ⋙ G).PreservesZeroMorphisms}
  {hT : ∀ K m, P (((T ⋙ L ⋙ R.mapHomologicalComplex c).obj K).X m)}

/-- A functor to complexes with terms in a full subcategory, followed by a functor of the terms. -/
def liftTermsPostcomp {T' : HomologicalComplex M c ⥤ HomologicalComplex D c}
    (e : L ⋙ (R ⋙ G).mapHomologicalComplex c ≅ T') :
    liftTerms P (T ⋙ L ⋙ R.mapHomologicalComplex c) hT ⋙ (P.ι ⋙ G).mapHomologicalComplex c ≅
      T ⋙ T' :=
  NatIso.ofComponents (fun K => e.app (T.obj K)) fun f => e.hom.naturality (T.map f)

end Lift

section Total

variable {A A' M D C₁ : Type*} [Category A] [Category A'] [Category M] [Category D]
  [Category C₁] {preA : Preadditive A} [preM : Preadditive M] {preD : Preadditive D}
  [abA : Abelian A] [abD : Abelian D]
  (hA : abA.toPreadditive = preA) (hD : abD.toPreadditive = preD)
  [CategoryWithHomology A] [CategoryWithHomology D]
  [EnoughInjectives D] [HasFiniteProducts D]
  [∀ K : HomologicalComplex₂ M (ComplexShape.up ℤ) (ComplexShape.up ℤ),
    K.HasTotal (ComplexShape.up ℤ)]
  [∀ K : HomologicalComplex₂ D (ComplexShape.up ℤ) (ComplexShape.up ℤ),
    K.HasTotal (ComplexShape.up ℤ)]
  {J : A ⥤ A'} {Γ : A' ⥤ CochainComplex M ℤ} {hΓ : (J ⋙ Γ).PreservesZeroMorphisms}
  {κ : Type*} [LinearOrder κ] {S : M ⥤ Finset κ ⥤ D} [S.Additive] {U : Finset (Finset κ)}
  {hU : AlternatingCech.IsUpperFamily U}
  {F₁ : CochainComplex A ℤ ⥤ C₁} {G₁ : C₁ ⥤ HomologicalComplex D (ComplexShape.up ℤ)}

include hA hD in
/-- A functor of complexes isomorphic to the total complexes of a diagram of additive functors,
after a totalisation, takes quasi-isomorphisms to quasi-isomorphisms if each member of the diagram
is exact in each degree of the totalised complexes, and these lie in finitely many degrees at most
zero. -/
theorem quasiIso_map_of_iso_totalOn
    (e : F₁ ⋙ G₁ ≅ HomologicalComplex₂.totalisation (J ⋙ Γ) ⋙ AlternatingCech.totalOn S hU)
    (G : Finset κ → M ⥤ D) [hG : ∀ s, (G s).Additive]
    (e' : ∀ s, S ⋙ (evaluation (Finset κ) D).obj s ≅ G s) (t : Finset ℤ) (ht : ∀ q ∈ t, q ≤ 0)
    (h : ∀ (M : A) (q : ℤ), q ∉ t → IsZero ((Γ.obj (J.obj M)).X q))
    (hl : ∀ s ∈ U, ∀ q, PreservesFiniteLimits ((J ⋙ Γ ⋙
      HomologicalComplex.eval M (ComplexShape.up ℤ) q) ⋙ G s))
    (hr : ∀ s ∈ U, ∀ q, PreservesFiniteColimits ((J ⋙ Γ ⋙
      HomologicalComplex.eval M (ComplexShape.up ℤ) q) ⋙ G s))
    {K L : CochainComplex A ℤ} (φ : K ⟶ L) (hφ : QuasiIso φ) :
    QuasiIso (G₁.map (F₁.map φ)) := by
  subst hA hD
  refine (quasiIso_iff_of_arrow_mk_iso (G₁.map (F₁.map φ)) _
    (Arrow.isoMk (e.app K) (e.app L) (e.hom.naturality φ).symm)).2 ?_
  refine AlternatingCech.quasiIso_mapTotal hU ((AlternatingCech.system S).map
    ((HomologicalComplex₂.totalisation (J ⋙ Γ)).map φ)) fun s hs => ?_
  have hadd : (S ⋙ (evaluation (Finset κ) D).obj s).Additive :=
    Functor.additive_of_iso (e' s).symm
  let e₂ := NatIso.mapHomologicalComplex (e' s) (ComplexShape.up ℤ)
  refine (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (e₂.app _) (e₂.app _)
    (e₂.hom.naturality ((HomologicalComplex₂.totalisation (J ⋙ Γ)).map φ)).symm)).2 ?_
  let e₃ := HomologicalComplex₂.totalisationMapIsoOfFinite (G s) (J ⋙ Γ) t h
  refine (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (e₃.app K) (e₃.app L)
    (e₃.hom.naturality φ).symm)).1 ?_
  refine ClassicalLanglands.DerivedTensor.quasiIso_total_map
    ((((J ⋙ Γ) ⋙ (G s).mapHomologicalComplex (ComplexShape.up ℤ)).mapHomologicalComplex _).map φ)
    (fun a b hb => (G s).map_isZero (h _ b fun hbs => (ht b hbs).not_gt hb))
    (fun a b hb => (G s).map_isZero (h _ b fun hbs => (ht b hbs).not_gt hb)) fun q => ?_
  have := hl s hs q
  have := hr s hs q
  have : ((J ⋙ Γ ⋙ HomologicalComplex.eval M (ComplexShape.up ℤ) q) ⋙ G s).Additive :=
    Functor.additive_of_preserves_binary_products _
  exact inferInstanceAs (QuasiIso ((((J ⋙ Γ ⋙ HomologicalComplex.eval M (ComplexShape.up ℤ) q) ⋙
    G s).mapHomologicalComplex (ComplexShape.up ℤ)).map φ))

end Total

end SatakeTheory.RankOne
