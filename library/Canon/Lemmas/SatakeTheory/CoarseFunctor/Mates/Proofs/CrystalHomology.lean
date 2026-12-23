import Canon.Lemmas.CategoryTheory.Triangulated.GluedPairLineAdjoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.CompactColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.GradedAgreement
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.DerivedColours
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.CoherentCompact

/-!
# Homology on the de Rham prestack of a smooth scheme

On a prestack that is equivalent to the de Rham prestack of a smooth separated scheme of finite type
the sheaves have homology in the category of D-modules, which detects isomorphisms and commutes with
coproducts, and there are compact generators with homology in one degree only.  So an endomorphism
of an exact functor that agrees with automorphisms on the summands of each degree is invertible.

## Main results

* `SatakeTheory.CoarseFunctor.exists_homology_of_smooth`: homology and the generators.
* `SatakeTheory.CoarseFunctor.isIso_of_agrees_of_smooth`: the criterion.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.Operators
  AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral.RankOne
open CategoryTheory.Triangulated DerivedCategory
open LanglandsStatement (schemeDeRham)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours isTriangulatedColours hasCoproductsColours

variable (hm) in
/-- **Homology on the de Rham prestack of a smooth scheme**, with compact generators that have
homology in one degree only. -/
theorem exists_homology_of_smooth (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
    [IsSeparated X.hom] [QuasiCompact X.hom] {T : Prestack k}
    {f : T ⟶ schemeDeRham X} (hf : IsPointwiseEquivalence f) :
    LocallySmall.{u} (ColoursQCoh hm T) ∧ ∃ (H : ℤ → ColoursQCoh hm T ⥤ DModule X)
      (ι : Type u) (S : ι → ColoursQCoh hm T),
      (∀ (m : ℤ) (J : Type u), PreservesColimitsOfShape (Discrete J) (H m)) ∧
      (∀ {M N : ColoursQCoh hm T} (g : M ⟶ N), (∀ m, IsIso ((H m).map g)) → IsIso g) ∧
      (∀ (i : ι) (n : ℤ), CompactLocalizing.finitelySupported.{u} _ ((S i)⟦n⟧)) ∧
      (∀ N, (∀ (i : ι) (n : ℤ) (g : (S i)⟦n⟧ ⟶ N), g = 0) → IsZero N) ∧
      ∀ (i : ι) (m n : ℤ), m + n ≠ 0 → IsZero ((H m).obj ((S i)⟦n⟧)) := by
  let := HasDerivedCategory.standard (DModule X)
  have : AlgebraicGeometry.IsNoetherian X.left := ClassicalLanglands.isNoetherian_left_of_smooth
  have : X.left.IsSeparated := ⟨by rw [← terminal.comp_from X.hom]; infer_instance⟩
  obtain ⟨E, hE, hsh⟩ := exists_derivedColours hm X hf
  obtain ⟨ι, F, hF, hgen⟩ := exists_coherent_generators (X := X)
  let S (i : ι) := (singleFunctor (DModule X) 0).obj (F i)
  let R := E.inv
  let e := E.asEquivalence
  have : e.inverse.Additive := Functor.additive_of_preserves_binary_products _
  have hc (i : ι) (n : ℤ) : CompactThick.factorsFiniteSums.{u} _ ((E.obj (S i))⟦n⟧) :=
    ObjectProperty.le_shift _ n _
      (factorsFiniteSums_obj e.toAdjunction (factorsFiniteSums_single_of_isCoherentDModule (hF i)))
  have : LocallySmall.{u} (ColoursQCoh hm T) := locallySmall_of_faithful R
  refine ⟨this, fun m => R ⋙ homologyFunctor (DModule X) m, ι, fun i => E.obj (S i),
    fun _ _ => inferInstance, fun g hg => ?_,
    fun i n => CompactLocalizing.finitelySupported_of_factorsFiniteSums (hc i n), fun N hN => ?_,
    fun i m n hmn => ?_⟩
  · have : IsIso (R.map g) := (isIso_iff _ _).2 hg
    exact isIso_of_reflects_iso g R
  · refine IsZero.of_full_of_faithful_of_isZero R _ (hgen _ fun i n g => ?_)
    obtain ⟨j⟩ := hsh (S i) n
    refine E.map_injective ((cancel_epi j.inv).1 ((cancel_mono (e.counitIso.hom.app N)).1 ?_))
    exact (hN i n _).trans (hN i n _).symm
  · obtain ⟨j⟩ := hsh (S i) n
    have h : IsZero ((homologyFunctor _ m).obj ((singleFunctor (DModule X) (-n)).obj (F i))) :=
      (lt_or_gt_of_ne (show m ≠ -n by lia)).elim (fun h => isZero_of_isGE _ (-n) m h)
        fun h => isZero_of_isLE _ (-n) m h
    exact h.of_iso ((homologyFunctor _ m).mapIso (R.mapIso j.symm ≪≫ (e.unitIso.app _).symm ≪≫
      ((singleFunctors (DModule X)).shiftIso n (-n) 0 (by lia)).app (F i)))

/-- **An endomorphism that agrees with automorphisms on the summands of each degree** is invertible,
on a prestack that is equivalent to the de Rham prestack of a smooth scheme. -/
theorem isIso_of_agrees_of_smooth (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
    [IsSeparated X.hom] [QuasiCompact X.hom] {T : Prestack k}
    {f : T ⟶ schemeDeRham X} (hf : IsPointwiseEquivalence f)
    {G : ColoursQCoh hm T ⥤ ColoursQCoh hm T} [G.CommShift ℤ] [G.IsTriangulated]
    [∀ J : Type u, PreservesColimitsOfShape (Discrete J) G]
    {β : Type u} {d : β → ℤ} {P : β → ColoursQCoh hm T → ColoursQCoh hm T}
    (hP : ∀ b N, Nonempty (P b N ≅ N⟦d b⟧)) {s : ∀ b N, P b N ⟶ G.obj N}
    (hs : ∀ N, Nonempty (IsColimit (Cofan.mk (G.obj N) fun b => s b N))) {z : G ⟶ G}
    (hz : ∀ i : ℤ, ∃ a : G ≅ G, ∀ b N, d b = i → s b N ≫ z.app N = s b N ≫ a.hom.app N) :
    IsIso z := by
  obtain ⟨_, H, ι, S, _, hH, hc, hgen, hS⟩ := exists_homology_of_smooth hm X hf
  exact isIso_of_agrees_of_homology hH S hc hgen hS hP hs hz

end SatakeTheory.CoarseFunctor
