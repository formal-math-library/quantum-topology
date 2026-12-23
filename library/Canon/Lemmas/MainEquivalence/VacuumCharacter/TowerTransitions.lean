import Canon.Lemmas.ClassicalLanglands.BunUnipotent.ChartPresentation
import Canon.Lemmas.MainEquivalence.Push.ZeroSection

/-!
# Transitions of bundles in two steps

Let `B → B' → T` be homomorphisms, for instance from a Borel subgroup through one of a larger group
to their torus. A bundle for `B` over a bundle for `B'` of a given type is a bundle for `B` of this
type. Sections of it on two charts give sections of the bundle for `B'` that it induces, and the
transition of these is the image of its transition.

## Main definitions

* `MainEquivalence.BundlesOfType.induced`: the bundle for `B'`, as a bundle of the given type.

## Main results

* `AlgebraicGeometry.SchemeTorsor.TwoPieceFrame.IsTransition.comp`: transitions of induced torsors.
* `HopfAlgebra.BorelTorus.exists_isTransition_induced`: transitions in the unipotent radicals.
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
open LanglandsTheory.BunPicard LanglandsStatement MainEquivalence
open scoped MonObj

namespace AlgebraicGeometry.SchemeTorsor.TwoPieceFrame

variable {S : Scheme.{u}} {B B' T N N' Y Z : Over S} [GrpObj B] [GrpObj B'] [GrpObj T] {q : Y ⟶ Z}
  {F : SchemeTorsor T Z} {π : B ⟶ T} {i : T ⟶ B} {j : N ⟶ B} {π' : B' ⟶ T} {i' : T ⟶ B'}
  {j' : N' ⟶ B'} {c : TwoPieceFrame F q} {E : SchemeTorsor B Y} {h : E.tot ⟶ F.tot}
  {e₀ : c.piece₀ ⟶ E.tot} {e₁ : c.piece₁ ⟶ E.tot} {g : c.overlap ⟶ N}

/-- **The transition of an induced torsor.** -/
theorem IsTransition.comp (ht : c.IsTransition π i j E h e₀ e₁ g) {ρ : B ⟶ B'} [IsMonHom ρ]
    {E' : SchemeTorsor B' Y} {u : E.tot ⟶ E'.tot} (hu : u ≫ E'.proj = E.proj)
    (hu' : E.act ≫ u = lift (fst _ _ ≫ u) (snd _ _ ≫ ρ) ≫ E'.act) {h' : E'.tot ⟶ F.tot}
    (h₁ : E'.act ≫ h' = lift (fst _ _ ≫ h') (snd _ _ ≫ π') ≫ F.act)
    (h₂ : h' ≫ F.proj = E'.proj ≫ q) (h₃ : u ≫ h' = h) (hi : i ≫ ρ = i') {g' : c.overlap ⟶ N'}
    (hg : g' ≫ j' = g ≫ j ≫ ρ) : c.IsTransition π' i' j' E' h' (e₀ ≫ u) (e₁ ≫ u) g' where
  equivariant := h₁
  proj := h₂
  lift₀_proj := by rw [Category.assoc, hu, ht.lift₀_proj]
  lift₁_proj := by rw [Category.assoc, hu, ht.lift₁_proj]
  lift₀_map := by rw [Category.assoc, h₃, ht.lift₀_map]
  lift₁_map := by rw [Category.assoc, h₃, ht.lift₁_map]
  transition := by
    rw [← Category.assoc, ht.transition, Category.assoc, hu', comp_lift_assoc, lift_fst_assoc,
      lift_snd_assoc, MonObj.mul_comp, Category.assoc, Category.assoc, Category.assoc, hi, hg]

end AlgebraicGeometry.SchemeTorsor.TwoPieceFrame

namespace MainEquivalence.BundlesOfType

variable {k : Type u} [CommRing k] {X B B' T : Over (Spec (.of k))} [GrpObj B] [GrpObj B']
  [GrpObj T] {ρ : B ⟶ B'} {τ : B' ⟶ T} {π : B ⟶ T} [IsMonHom ρ] [IsMonHom τ] [IsMonHom π]
  [IsAffineHom T.hom] [Flat T.hom] [LocallyOfFinitePresentation T.hom]

/-- The map to a torsor of which the type is an inverse image. -/
theorem toType_pullbackFst_proj {F : SchemeTorsor T X} {A : CommAlgCat.{u} k}
    (E : BundlesOfType X τ ⟨A, F.pullback (fst X _)⟩) :
    (E.toType ≫ F.pullbackFst _) ≫ F.proj = E.right.torsor.proj ≫ fst X _ := by
  rw [Category.assoc, SchemeTorsor.pullbackFst_proj, reassoc_of% E.toType_proj, whiskerLeft_fst]

variable [IsAffineHom B'.hom] [Flat B'.hom] [LocallyOfFinitePresentation B'.hom]

section Induced

variable {V : BunPoint X T} (E : BundlesOfType X τ V) (E' : BundlesOfType X ρ E.right)

/-- The bundle induced by a bundle over one of type `V`, as a bundle of type `V`. -/
abbrev induced : BundlesOfType X τ V :=
  StructuredArrow.mk (E.hom ≫ (inducedFunctor X τ).map E'.hom)

/-- The map from the bundle of type `V`. -/
def toInduced : E ⟶ E.induced E' :=
  StructuredArrow.homMk E'.hom rfl

/-- The map to the type through the induced bundle. -/
theorem toInducedAlong_toType_induced (h : ρ ≫ τ = π) :
    toInducedAlong ρ E'.right.torsor ≫ (E.induced E').toType = ((E.tower h).obj E').toType :=
  (congrArg (_ ≫ ·) (hom_toType (E.toInduced E')).symm).trans
    ((Category.assoc _ _ _).symm.trans (toType_tower h E E').symm)

end Induced

/-- **The transition of a bundle over one of constant type.** -/
theorem isTransition_induced {N N' : Over (Spec (.of k))} {F : SchemeTorsor T X}
    {A : CommAlgCat.{u} k} {i : T ⟶ B} {j : N ⟶ B} {i' : T ⟶ B'} {j' : N' ⟶ B'} (h : ρ ≫ τ = π)
    (E : BundlesOfType X τ ⟨A, F.pullback (fst X _)⟩) (E' : BundlesOfType X ρ E.right)
    {c : SchemeTorsor.TwoPieceFrame F (fst X ((algSpec (.of k)).obj (.op E'.right.algebra)))}
    {e₀ : c.piece₀ ⟶ E'.right.torsor.tot} {e₁ : c.piece₁ ⟶ E'.right.torsor.tot}
    {g : c.overlap ⟶ N} (ht : c.IsTransition π i j E'.right.torsor
      (((E.tower h).obj E').toType ≫ F.pullbackFst _) e₀ e₁ g) (hi : i ≫ ρ = i')
    {g' : c.overlap ⟶ N'} (hg : g' ≫ j' = g ≫ j ≫ ρ) :
    c.IsTransition τ i' j' (inducedAlong ρ E'.right.torsor)
      ((E.induced E').toType ≫ F.pullbackFst _) (e₀ ≫ toInducedAlong ρ _)
      (e₁ ≫ toInducedAlong ρ _) g' :=
  ht.comp (toInducedAlong_proj _ _) (act_toInducedAlong _ _) (E.induced E').act_toType_pullbackFst
    (E.induced E').toType_pullbackFst_proj ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ F.pullbackFst _) (E.toInducedAlong_toType_induced E' h))) hi hg

end MainEquivalence.BundlesOfType

namespace HopfAlgebra.BorelTorus

open BunUnipotent BunUnipotent.Cospan PositiveGradedBialgebra
open scoped TensorProduct

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

variable {k H H' Λ : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {P' : BorelTorus k H' Λ} {s : H' ⧸ P'.borel →ₐc[k] H ⧸ P.borel}

theorem torusInclusion_eq : P.torusInclusion =
    algHomEquivSpec (P.torusRestriction : H ⧸ P.borel →ₐ[k] AddMonoidAlgebra k Λ) :=
  rfl

/-- A homomorphism of Borel subgroups that is the identity on a torus. -/
theorem torusInclusion_groupMap (hs : ∀ x, P.torusRestriction (s x) = P'.torusRestriction x) :
    P.torusInclusion ≫ groupMap s = P'.torusInclusion := by
  rw [torusInclusion_eq, torusInclusion_eq, ← algHomEquivSpec_comp]
  exact congrArg algHomEquivSpec (AlgHom.ext hs)

variable {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel} (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)
  {r' : AddMonoidAlgebra k Λ →ₐc[k] H' ⧸ P'.borel} (hinj' : Function.Injective P'.productHom)
  (hr' : ∀ f, P'.productHom (r' f) = f ⊗ₜ[k] 1) (h : groupMap s ≫ groupMap r' = groupMap r)

include hr hinj' hr' h

/-- A homomorphism of Borel subgroups over a torus on the unipotent radicals. -/
theorem exists_radicalPoint_groupMap {R : CommAlgCat.{u} k} (g : Points k (H ⧸ P.radical) R) :
    ∃ g' : Points k (H' ⧸ P'.radical) R,
      radicalPoint R g' ≫ P'.radicalInclusion = radicalPoint R g ≫ P.radicalInclusion ≫ groupMap s ∧
      ∀ x, pointHom g' (P'.radicalRestriction x) = pointHom g (P.radicalRestriction (s x)) := by
  obtain ⟨n, hn, -⟩ := existsUnique_radical_point hinj' hr'
    (radicalPoint R g ≫ P.radicalInclusion ≫ groupMap s) (by
      have h₁ : P.radicalInclusion ≫ groupMap s ≫ groupMap r' = 1 :=
        (congrArg (_ ≫ ·) h).trans (radicalInclusion_borelProjection hr)
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
        h₁)).trans (MonObj.comp_one _)))
  obtain ⟨g', rfl⟩ := (radicalPoint R).surjective n
  refine ⟨g', hn, fun x => ?_⟩
  have h₂ : algHomEquivSpec ((pointHom g').comp
      (P'.radicalRestriction : H' ⧸ P'.borel →ₐ[k] H' ⧸ P'.radical)) =
      algHomEquivSpec (((pointHom g).comp (P.radicalRestriction : H ⧸ P.borel →ₐ[k] _)).comp
        (s : H' ⧸ P'.borel →ₐ[k] H ⧸ P.borel)) := by
    rw [algHomEquivSpec_comp, algHomEquivSpec_comp, algHomEquivSpec_comp, Category.assoc]
    exact hn
  exact congr($(algHomEquivSpec.injective h₂) x)

/-- **The transition of a bundle over one of constant type**, in the unipotent radicals. -/
theorem exists_isTransition_induced [CharZero k] [Algebra.FiniteType k H] [Algebra.FiniteType k H']
    [DecidableEq Λ] {deg : Λ →+ ℤ}
    (hA : IsPositiveGrading deg (CharacterAction.conjugation P.isNormalised_radical).grading)
    (hinj : Function.Injective P.productHom)
    (hs : ∀ x, P.torusRestriction (s x) = P'.torusRestriction x)
    {X : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor P'.torusGroup X}
    {R₀ R₁ R : CommAlgCat.{u} k} {a₀ : R₀ ⟶ R} {a₁ : R₁ ⟶ R} (c : TwoCharts Λ X F R₀ R₁ R a₀ a₁)
    (E : BundlesOfType X (groupMap r') (constantType F))
    (E' : BundlesOfType X (groupMap s) E.right) :
    ∃ e₀ e₁ g e₀' e₁' g',
      (c.frame E'.right.algebra).IsTransition (borelProjection r) P.torusInclusion
        P.radicalInclusion E'.right.torsor (((E.tower h).obj E').toType ≫ F.pullbackFst _) e₀ e₁
        (radicalPoint _ g) ∧
      (c.frame E'.right.algebra).IsTransition (borelProjection r') P'.torusInclusion
        P'.radicalInclusion (inducedAlong (groupMap s) E'.right.torsor)
        ((E.induced E').toType ≫ F.pullbackFst _) e₀' e₁' (radicalPoint _ g') ∧
      ∀ x, pointHom g' (P'.radicalRestriction x) = pointHom g (P.radicalRestriction (s x)) := by
  obtain ⟨g, e₀, e₁, ht⟩ := exists_transition_point hA hinj hr c
    (inducesTorusTorsor_toType hinj hr F ((E.tower h).obj E'))
  obtain ⟨g', hg, hg'⟩ := exists_radicalPoint_groupMap hr hinj' hr' h g
  exact ⟨e₀, e₁, g, _, _, g', ht, E.isTransition_induced h E' ht (torusInclusion_groupMap hs) hg,
    hg'⟩

end HopfAlgebra.BorelTorus

end
