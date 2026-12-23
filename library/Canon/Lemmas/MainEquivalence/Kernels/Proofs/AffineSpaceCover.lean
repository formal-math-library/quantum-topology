import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Forgetful.Proofs.Conservative
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.SmoothBaseChangeDeRham
import Canon.Lemmas.MainEquivalence.Kernels.ProjectiveChart
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.CoverProducts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.AdjointableCharts
import Canon.Lemmas.SatakeTheory.Existence.Values.SmoothOverReduced

/-!
# The perfect cover of the de Rham prestack of affine space

The stack of a smooth affine open `W` of a proper scheme over the de Rham prestack of `W` is a
perfect cover: pullback along it is conservative because `W` is smooth, and it has a universal left
adjoint because the stack of the proper scheme has one. Affine space is an open part of projective
space.

## Main results

* `SatakeTheory.MainEquivalence.exists_isPerfectCover_of_isOpenImmersion`
* `SatakeTheory.MainEquivalence.exists_isPerfectCover_affineSpace`
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.CoarseFunctor InfinityCat LanglandsStatement

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- **The de Rham prestack of a smooth affine open of a proper scheme has a perfect cover.** -/
theorem exists_isPerfectCover_of_isOpenImmersion {X : Over (Spec (CommRingCat.of k))}
    [IsProper X.hom] {A : CommAlgCat.{u} k} [hA : Algebra.Smooth k A]
    (j : (algSpec (CommRingCat.of k)).obj (op A) ⟶ X) [IsOpenImmersion j.left] :
    ∃ (Y : Prestack k) (c : Y ⟶ (deRhamSpec k).obj (op A)), IsPerfectCover c := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have : _root_.IsReduced A := isReduced_of_smooth k A
  let p₀ : ReductionPoint ((algSpec (CommRingCat.of k)).obj
    (op ((CommAlgCat.nilradicalReduction k).obj A))) := ⟨⟨A, inferInstance⟩, 𝟙 _⟩
  obtain ⟨i, -⟩ := exists_toReductionPoint_eq p₀
  let p : ReductionPoint X := ⟨⟨A, inferInstance⟩, i.inv ≫ j⟩
  have : IsOpenImmersion p.2.left := inferInstanceAs (IsOpenImmersion (i.inv.left ≫ j.left))
  let W := p.2.left.opensRange
  obtain ⟨U, y, d, hy, hd, hU, -⟩ := exists_chartAt (X := X) (W := W) (p := p) rfl
  obtain ⟨F, θ, hθ, -, hcl⟩ := exists_schemeStacks_points k
  obtain ⟨s, hs⟩ := exists_isToDeRham (F.obj (openOver W))
  obtain ⟨φ, hφ, hφ'⟩ := exists_deRham_reductionPoints (θ.app (openOver W)) (hcl _)
  obtain ⟨g, hg, hgd⟩ := exists_schemeStack_map (p := p) hA ‹_› rfl hy
    (hd.trans (finiteTypePoints_app p)) hθ hs hφ'
  obtain ⟨q, _, -⟩ := exists_isIso_openι_eq p.2 (W := W) rfl
  let e : openOver W ⟶ (algSpec (CommRingCat.of k)).obj (op A) := inv q ≫ i.inv
  have : IsIso e := inferInstanceAs (IsIso (inv q ≫ i.inv))
  have : IsIso e.left := inferInstanceAs (IsIso ((Over.forget _).map e))
  have : IsAffineHom ((algSpec (CommRingCat.of k)).obj (op A)).hom :=
    inferInstanceAs (IsAffineHom (Spec.map _))
  have : Smooth ((algSpec (CommRingCat.of k)).obj (op A)).hom :=
    HasRingHomProperty.Spec_iff.2 (RingHom.smooth_algebraMap.2 hA)
  have hW : smoothSeparatedFiniteType k (openOver W) :=
    smoothSeparatedFiniteType_of_isOpenImmersion (Z := (algSpec (CommRingCat.of k)).obj (op A))
      ⟨inferInstance, inferInstance, inferInstance⟩ e
  have := quasicategory_qcoh (((smoothSeparatedFiniteType k).ι ⋙ F).obj ⟨openOver W, hW⟩)
  have := quasicategory_qcoh
    (deRham (((smoothSeparatedFiniteType k).ι ⋙ F).obj ⟨openOver W, hW⟩))
  have hs' := isConservative_underlyingPullback_toDeRham
    (F := (smoothSeparatedFiniteType k).ι ⋙ F)
    (Functor.whiskerLeft (smoothSeparatedFiniteType k).ι θ) ⟨openOver W, hW⟩ (hθ _) hs
  have := quasicategory_qcoh (F.obj (openOver W))
  have := quasicategory_qcoh (deRham (F.obj (openOver W)))
  have : (sheafPullback s).ReflectsIsomorphisms := hs'.reflectsIsomorphisms_hoFunctor
  have : (sheafPullback φ).IsEquivalence := hφ.isEquivalence_qcohHo_map
  have : (sheafPullback (s ≫ φ)).ReflectsIsomorphisms := by
    rw [sheafPullback_comp]
    exact inferInstanceAs (sheafPullback φ ⋙ sheafPullback s).ReflectsIsomorphisms
  have : IsSeparated (openOver W).hom := hW.2.1
  have : CompactSpace (openOver W).left := by
    have := hW.2.2
    exact QuasiCompact.compactSpace_of_compactSpace (openOver W).hom
  have hP : IsPerfectArtinStack (F.obj (openOver W)) :=
    isPerfectArtinStack_of_schemeOnClassicalPoints (hθ _) (hcl _)
  subst hgd
  exact ⟨_, _, (isPerfectCover_pathReplacement hP (isUniversallyLeftAdjointable_iff_forall.2
    fun A t => (hasKeptUniversalArrows_comp_iff hg (s ≫ φ) t).1
      (isUniversallyLeftAdjointable_iff_forall.1 hU A t))).comp_isIso ((schemeDeRham k).map e)⟩

/-- **The de Rham prestack of affine space has a perfect cover.** -/
theorem exists_isPerfectCover_affineSpace (k : Type u) [Field k] [CharZero k] (n : ℕ) :
    ∃ (Y : Prestack k) (c : Y ⟶ (deRhamSpec k).obj (op (.of k (MvPolynomial (Fin n) k)))),
      IsPerfectCover c := by
  obtain ⟨f, _, hf⟩ := exists_isOpenImmersion_projectiveSpace n k
  let X : Over (Spec (CommRingCat.of k)) := Over.mk (projectiveSpaceToBase n k)
  have : IsProper X.hom := inferInstanceAs (IsProper (projectiveSpaceToBase n k))
  let j : (algSpec (CommRingCat.of k)).obj (op (.of k (MvPolynomial (Fin n) k))) ⟶ X :=
    Over.homMk f hf
  have : IsOpenImmersion j.left := ‹IsOpenImmersion f›
  have : Algebra.Smooth k (MvPolynomial (Fin n) k) := {}
  exact exists_isPerfectCover_of_isOpenImmersion (hA := this) j

end SatakeTheory.MainEquivalence
