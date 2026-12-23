import Canon.Lemmas.InfinityCat.FullyFaithfulMapSpaces
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.FullyFaithfulPullback
import Canon.Lemmas.LanglandsStatement.Whittaker.AtlasRetraction
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.AtlasPullback
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.FreeAtlas

/-!
# Maps out of the structure sheaf on a free atlas

Inverse images of crystals along affine spaces over smooth affine schemes are fully faithful.  So
maps out of the structure sheaf of a prestack are those on a free atlas.

## Main results

* `BunUnipotent.IsFreeExtension.isFullyFaithful_underlyingPullback`: affine spaces.
* `SatakeTheory.CoarseFunctor.Joint.isHomotopyEquivalence_pointRestriction_structureSheaf`: atlases.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial AlgebraicGeometry DerivedGeometry InfinityCat
open BunUnipotent (IsFreeExtension)
open DerivedGeometry.Prestack (QCoh underlyingPullback isStableCategory_qcoh structureSheaf)
open DerivedGeometry.ReductionPoint (schemeDeRhamPrestackMap)
open SatakeTheory.CoarseFunctor.Frame
open SatakeTheory SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- Inverse images of crystals along affine spaces are fully faithful. -/
theorem BunUnipotent.IsFreeExtension.isFullyFaithful_underlyingPullback {A B : CommAlgCat.{u} k}
    [Algebra.Smooth k A] [Algebra.Smooth k B] {j : A ⟶ B} {n : ℕ} {x : Fin n → B}
    (h : IsFreeExtension j x) : InfinityCat.IsFullyFaithful (underlyingPullback
      (schemeDeRhamPrestackMap ((algSpec (CommRingCat.of k)).map j.op))) := by
  obtain ⟨_, _⟩ := h.full_faithful_derivedPullback
  let φ := schemeDeRhamPrestackMap ((algSpec (CommRingCat.of k)).map j.op)
  let F : StableHomotopy (isStableCategory_qcoh (LanglandsStatement.schemeDeRham
      ((algSpec (CommRingCat.of k)).obj (op A)))) ⥤ StableHomotopy (isStableCategory_qcoh
        (LanglandsStatement.schemeDeRham ((algSpec (CommRingCat.of k)).obj (op B)))) :=
    StableHomotopy.map _ _ (underlyingPullback φ)
  let E : DerivedCategory (ModuleCat.{u} (differentialOperators k A)) ⥤ StableHomotopy
      (isStableCategory_qcoh (LanglandsStatement.schemeDeRham
        ((algSpec (CommRingCat.of k)).obj (op A)))) := moduleCrystal k A
  let E' : DerivedCategory (ModuleCat.{u} (differentialOperators k B)) ⥤ StableHomotopy
      (isStableCategory_qcoh (LanglandsStatement.schemeDeRham
        ((algSpec (CommRingCat.of k)).obj (op B)))) := moduleCrystal k B
  have : E.IsEquivalence := isEquivalence_moduleCrystal k A
  have : E'.IsEquivalence := isEquivalence_moduleCrystal k B
  let e : derivedPullback j.hom ⋙ E' ≅ E ⋙ F := derivedPullbackCompModuleCrystal j.hom
  let e' : E.inv ⋙ derivedPullback j.hom ⋙ E' ≅ F := Functor.isoWhiskerLeft E.inv e ≪≫
    Functor.isoWhiskerRight E.asEquivalence.counitIso F ≪≫ F.leftUnitor
  have : F.Full := .of_iso e'
  have : F.Faithful := .of_iso e'
  have : (Prestack.sheafPullback φ).Full := inferInstanceAs F.Full
  have : (Prestack.sheafPullback φ).Faithful := inferInstanceAs F.Faithful
  exact LanglandsSpectral.isFullyFaithful_underlyingPullback_of_full_faithful φ

variable {X : ClassicalPrestack k} {a₀ : X.obj} [Algebra.Smooth k (X.p.obj a₀)]

/-- **Maps out of the structure sheaf are computed on a free atlas.** -/
theorem SatakeTheory.CoarseFunctor.Joint.isHomotopyEquivalence_pointRestriction_structureSheaf
    (ha : MainEquivalence.IsFreeAtlas X.p a₀) (G : (QCoh X.deRham : SSet.{u + 1}) _⦋0⦌) :
    InfinityFoundations.IsHomotopyEquivalence
      (mapSpaceMap (pointRestriction X a₀) (structureSheaf X.deRham) G) := by
  have := quasicategory_dgAlgebra k
  have := Prestack.quasicategory_dgPoints X.deRham
  refine ClassicalPrestack.isHomotopyEquivalence_underlyingPullback_pointFunctor X _
    (isCoCartesianFibration_moduleFamilyProj k) (fun a => Algebra.Smooth k (X.p.obj a))
    ‹Algebra.Smooth k (X.p.obj a₀)› (fun a b m => ∃ (n : ℕ) (y : Fin n → X.p.obj b),
      IsFreeExtension (X.p.map m) y) (fun a h => ?_) (fun y => ?_) (fun {a b} m h hm G => ?_) G
  · obtain ⟨c, hc, n, y, hy⟩ := ha a
    have : Algebra.Smooth k (X.p.obj ((Limits.pair a a₀).obj ⟨.left⟩)) := h
    refine ⟨c.pt, c.inl, c.inr, hy.smooth_of_smooth, ⟨n, y, hy⟩, fun f₁ f₀ => ?_⟩
    obtain ⟨t, ht₁, ht₀⟩ := Limits.BinaryCofan.IsColimit.desc' hc f₁ f₀
    exact ⟨t, ⟨ht₁, ht₀⟩, fun t' h => Limits.BinaryCofan.IsColimit.hom_ext hc
      (h.1.trans ht₁.symm) (h.2.trans ht₀.symm)⟩
  · obtain ⟨c, -, n, y, hy⟩ := ha (((ClassicalPrestack.classicalPoints X).app _ y :
      ComposableArrows X.obj 0).obj 0)
    exact ClassicalPrestack.nonempty_hom_of_freePairs _ c.inl c.inr hy
  · obtain ⟨n, y, hy⟩ := hm
    have : Algebra.Smooth k (X.p.obj a) := h
    have : Algebra.Smooth k (X.p.obj b) := hy.smooth_of_smooth
    have := fun A : CommAlgCat.{u} k => Prestack.quasicategory_qcoh
      (LanglandsStatement.schemeDeRham ((algSpec (CommRingCat.of k)).obj (op A)))
    exact InfinityCat.isFullyFaithful_iff.1 hy.isFullyFaithful_underlyingPullback _ _

end
