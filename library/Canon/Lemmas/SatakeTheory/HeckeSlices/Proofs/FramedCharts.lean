import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.ModifiedCrystals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SlicePush
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.ChainSlice
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.VersalPoints

/-!
# Crystals that vanish at all framed bundles

Bundles have frames on the disc at a point of the curve, smooth locally.  So a crystal on bundles is
zero if it vanishes at all smooth charts with a frame.

## Main results

* `SatakeTheory.Transforms.isZero_of_forall_atPoint_of_smooth`: charts that reach all points detect
  crystals.
* `SatakeTheory.HeckeSlices.isZero_of_forall_discFrame`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands LanglandsStatement DerivedGeometry
open DerivedGeometry.ClassicalPrestack LanglandsStatement.PuncturedDiscData MonoidalCategory
open SatakeTheory.CoarseFunctor SatakeTheory.OneLabel SatakeTheory.Transforms

namespace SatakeTheory

/-- **A crystal is zero** if it vanishes at points from which all points receive a map smooth
locally. -/
theorem Transforms.isZero_of_forall_atPoint_of_smooth {k : Type u} [Field k] [CharZero k]
    {X : ClassicalPrestack k} {ι : Type (u + 1)} (a : ι → X.obj)
    (ha : ∀ (x : X.obj) (p : PrimeSpectrum (X.p.obj x)), ∃ (i : ι) (b : X.obj) (m : x ⟶ b),
      Nonempty (a i ⟶ b) ∧ (X.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))
    {M : Transforms.Crystals X} (h : ∀ i, IsZero ((atPoint (BasedFunctor.id _) (a i)).obj M)) :
    IsZero M := by
  have hS := fun W : Prestack k => Prestack.isStableCategory_qcoh W
  let K := (Crystals.toStable X).obj M
  let e : (Crystals.ofStable X).obj K ≅ M := (Crystals.ofStable X).asEquivalence.counitIso.app M
  have h₁ : IsZero K := (FurtherTheory.isZeroVertex_iff_isZero (hS _)).1
    (Frame.isZeroVertex_of_pointRestriction a (fun x _ => ha x) fun i =>
      (FurtherTheory.isZeroVertex_iff_isZero (hS _)).2
        (IsZero.of_full_of_faithful_of_isZero (Crystals.ofStable _) _
          ((h i).of_iso ((Crystals.pull _).mapIso e.symm ≪≫ (Crystals.pullIso _).app K).symm)))
  exact ((Crystals.ofStable X).map_isZero h₁).of_iso e.symm

namespace HeckeSlices

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V)
  (hs : IsCoordinate X.hom s) {L : StackLine (bunStack X (hopfGroup k H))}

/-- **Crystals that vanish at all charts with a frame** at a point of the curve are zero. -/
theorem isZero_of_forall_discFrame (hH : HopfAlgebra.IsReductive k H) {x : specOver (.of k k) ⟶ X}
    (hx : ⊤ ≤ x.left ⁻¹ᵁ V) {M : Transforms.Crystals (squareRootGerbe L)}
    (h : ∀ e : (squareRootGerbe L).obj, (squareRootGerbe L).HasInfinitesimalLifting e →
      Algebra.Smooth k (bundleAt e).algebra →
      ∀ hx' : ⊤ ≤ (algHomEquivSpec (Algebra.ofId k (bundleAt e).algebra) ≫ x).left ⁻¹ᵁ V,
        Nonempty (DiscFrame hV hs hx' (bundleAt e).torsor) →
          IsZero ((atPoint (BasedFunctor.id _) e).obj M)) : IsZero M := by
  obtain ⟨I, b, hsm, hlift, hreach⟩ := exists_smooth_gerbeCharts hH X L
  have key (i : I) : ∃ (a : (squareRootGerbe L).obj) (n : b i ⟶ a),
      ((squareRootGerbe L).p.map n).hom.toRingHom.Smooth ∧
        Function.Surjective (PrimeSpectrum.comap ((squareRootGerbe L).p.map n).hom.toRingHom) ∧
          IsZero ((atPoint (BasedFunctor.id _) a).obj M) := by
    have hx₁ : ⊤ ≤ (algHomEquivSpec (Algebra.ofId k (bundleAt (b i)).algebra) ≫ x).left ⁻¹ᵁ V :=
      top_le_preimage_comp hx _
    obtain ⟨W, ι, hι, hι', σ, hσ⟩ := exists_smooth_discFrame hV hs hx₁ (bundleAt (b i)).torsor
    obtain ⟨a, n, e, hn⟩ := (squareRootGerbe L).exists_lift_iso (b i) ι
    have hn' : ((squareRootGerbe L).p.map n).hom.toRingHom.Smooth := by
      rw [hn]
      exact hι.comp (.of_bijective (CommAlgCat.algEquivOfIso e).bijective)
    have hns : Function.Surjective
        (PrimeSpectrum.comap ((squareRootGerbe L).p.map n).hom.toRingHom) := by
      rw [hn]
      exact (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.1
        (RingHom.FaithfullyFlat.stableUnderComposition _ _
          (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.2 ⟨hι.flat, hι'⟩)
          (.of_bijective (CommAlgCat.algEquivOfIso e).bijective))).2
    refine ⟨a, n, hn', hns, h a ?_ (smooth_of_hom _ hn' (hsm i)) (top_le_preimage_comp hx _) ?_⟩
    · intro t t₀ p hp hp' f
      obtain ⟨g₀, hg₀⟩ := hlift i p hp hp' (n ≫ f)
      exact ((squareRootGerbe L).exists_smooth_lift hn' p hp hp' hg₀).imp fun _ h => h.2
    · have hq : ⊤ ≤ (algHomEquivSpec (Algebra.ofId k (bundleAt a).algebra) ≫ x).left ⁻¹ᵁ V :=
        top_le_preimage_comp hx _
      refine ⟨.ofMap n.point.torsor hq _ (discOverMap_comp_proj hV hs hσ hn hq ?_)⟩
      rw [← Category.assoc, ← algHomEquivSpec_comp]
      exact congrArg (algHomEquivSpec · ≫ x) (Subsingleton.elim _ _)
  choose a n hn hns ha using key
  refine isZero_of_forall_atPoint_of_smooth a (fun y p => ?_) ha
  obtain ⟨i, w, m, ⟨f⟩, hm, p, rfl⟩ := hreach y p
  obtain ⟨w', l, r, -, hl, hl'⟩ := (squareRootGerbe L).exists_pushoutPoint f (n i) (hn i) (hns i)
  obtain ⟨p', rfl⟩ := hl' p
  refine ⟨i, w', m ≫ l, ⟨r⟩, ?_, p', ?_⟩
  · rw [Functor.map_comp]
    exact hm.comp hl
  · rw [Functor.map_comp]
    rfl

end HeckeSlices

end SatakeTheory

end
