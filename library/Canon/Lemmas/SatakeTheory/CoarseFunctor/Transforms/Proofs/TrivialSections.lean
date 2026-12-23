import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.ChartSupport
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.Proofs.ShiftedCohomology
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.SmoothSplittings

/-!
# Crystals on vector bundles are seen on trivial bundles

A map of crystals on the prestack of vector bundles is invertible if it is so on trivial bundles,
and crystals that are in positive degrees on trivial bundles have no sections.

## Main results

* `SatakeTheory.Transforms.reflectsIsomorphisms_trivialBundle`
* `SatakeTheory.Transforms.eq_zero_of_trivialBundle`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.ClassicalPrestack Limits
open Pretriangulated
open scoped TensorProduct
open SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.Transforms

open Crystals

section Points

variable (k : Type u) [CommRing k] (r : ℕ)

/-- Bases of vector bundles are the maps from the trivial bundle over the base ring. -/
private theorem exists_corepresentable : ∃ v : (bundleFrames k r).obj
    ((trivialBundle k r).obj (CommAlgCat.of k k)), ∀ {y : (vectorBundles k r).obj}
      (w : (bundleFrames k r).obj y), ∃! f : (trivialBundle k r).obj (CommAlgCat.of k k) ⟶ y,
        (bundleFrames k r).map f v = w := by
  obtain ⟨F, hF, hF'⟩ := exists_isPointEquivalence_bundleFrames k r
  rw [← hF]
  refine ⟨(F.obj (CommAlgCat.of k k)).2, fun {y} w ↦ ?_⟩
  obtain ⟨(R : CommAlgCat.{u} k), φ, hφ⟩ := hF'.reachesPoints ⟨y, w⟩
  have : IsIso φ := LanglandsTheory.BunPicard.isIso_of_isHomLift_id
    (R := (elementsPrestack (vectorBundles k r) (bundleFrames k r)).p.obj ⟨y, w⟩) _ φ
  let u : CommAlgCat.of k k ⟶ R := CommAlgCat.ofHom (Algebra.ofId k R)
  refine ⟨(F.map u ≫ φ).1, (F.map u ≫ φ).2, fun f hf ↦ ?_⟩
  let g : F.obj (CommAlgCat.of k k) ⟶ ⟨y, w⟩ := ⟨f, hf⟩
  obtain ⟨v, hv⟩ := (hF'.bijective_map _ _).2 (g ≫ inv φ)
  obtain rfl : v = u := CommAlgCat.hom_ext (Subsingleton.elim _ _)
  exact congrArg Subtype.val ((IsIso.eq_comp_inv φ).1 hv).symm

/-- The trivial bundle over the base ring reaches every point of the prestack of vector bundles
smooth locally, and has smooth coproducts. -/
theorem exists_smooth_trivialBundle (x : (vectorBundles k r).obj) :
    ∃ (b : (vectorBundles k r).obj) (m : x ⟶ b)
      (n : (trivialBundle k r).obj (CommAlgCat.of k k) ⟶ b),
      ((vectorBundles k r).p.map m).hom.toRingHom.Smooth ∧
      Function.Surjective (PrimeSpectrum.comap ((vectorBundles k r).p.map m).hom.toRingHom) ∧
      ∀ {y : (vectorBundles k r).obj} (f : (trivialBundle k r).obj (CommAlgCat.of k k) ⟶ y)
        (g : x ⟶ y), ∃! t : b ⟶ y, n ≫ t = f ∧ m ≫ t = g := by
  obtain ⟨v, hv⟩ := exists_corepresentable k r
  obtain ⟨⟨b, w⟩, m, hm, hu⟩ := (hasUniversalPoints_bundleFrames k r).exists_universal x
  obtain ⟨n, hn, hn'⟩ := hv w
  refine ⟨b, m, n, ?_, fun p ↦ ?_, fun {y} f g ↦ ?_⟩
  · have h : smoothMaps k ((vectorBundles k r).p.map m ≫ 𝟙 _) := hm
    rwa [Category.comp_id] at h
  · let x : BundlePoint k r := x
    let p : PrimeSpectrum x.base := p
    let K := p.asIdeal.ResidueField
    have := x.finite
    have := x.projective
    let e : Module.Basis (Fin r) K (K ⊗[x.base] x.module) := Module.finBasisOfFinrankEq K _
      ((congrFun Module.rankAtStalk_eq_finrank_of_free ⊥).symm.trans
        ((x.extend K).rankAtStalk_eq (⊥ : PrimeSpectrum K)))
    have he : Function.Bijective fun s : Fin r → K ↦ ∑ i, s i • e i :=
      (funext e.equivFun_symm_apply) ▸ e.equivFun.symm.bijective
    obtain ⟨χ, hχ⟩ := (hu ⟨x.extend K, ⟨e, he⟩⟩).2 (x.toExtend K)
    let f : b ⟶ x.extend K := χ.1
    refine ⟨PrimeSpectrum.comap ((vectorBundles k r).p.map f).hom.toRingHom
      (⊥ : PrimeSpectrum K), PrimeSpectrum.ext (Ideal.ext fun a ↦ ?_)⟩
    have h := congrArg (fun g : x ⟶ x.extend K ↦ ((vectorBundles k r).p.map g).hom a) hχ
    refine Iff.trans ?_ (Ideal.algebraMap_residueField_eq_zero (I := p.asIdeal) (x := a))
    exact iff_of_eq (congrArg (· = 0) h)
  · let w' := (bundleFrames k r).map f v
    obtain ⟨χ, hχ⟩ := (hu ⟨y, w'⟩).2 g
    have h (t : b ⟶ y) : (bundleFrames k r).map (n ≫ t) v = (bundleFrames k r).map t w :=
      ((bundleFrames k r).map_comp_apply n t v).trans (congrArg _ hn)
    refine ⟨χ.1, ⟨(hv w').unique ((h _).trans χ.2) rfl, hχ⟩, fun t ⟨h₁, h₂⟩ ↦ ?_⟩
    let χ' :=
      CategoryOfElements.homMk ⟨b, w⟩ ⟨y, w'⟩ t
        ((h t).symm.trans (congrArg (fun f ↦ (bundleFrames k r).map f v) h₁))
    exact congrArg Subtype.val ((hu ⟨y, w'⟩).1 (a₁ := χ') (a₂ := χ) (h₂.trans hχ.symm))

end Points

variable (k : Type u) [Field k] [CharZero k] (r : ℕ)

/-- Crystals on vector bundles that are zero on trivial bundles are zero. -/
theorem isZero_of_trivialBundle {K : Crystals (vectorBundles k r)}
    (hK : IsZero ((pull (trivialBundle k r)).obj K)) : IsZero K := by
  obtain ⟨i⟩ := nonempty_pull_toStable (trivialBundle k r)
  refine IsZero.of_full_of_faithful_of_isZero (toStable _) _ (isZero_of_forall_hoPull
    (ι := PUnit) (fun _ ↦ trivialBundle k r) (fun x _ p ↦ ?_) fun _ ↦ ?_)
  · obtain ⟨b, m, n, hm, hp, -⟩ := exists_smooth_trivialBundle k r x
    exact ⟨⟨⟩, CommAlgCat.of k k, b, m, ⟨n⟩, hm, hp p⟩
  · exact ((toStable _).map_isZero hK).of_iso (i.app K)

/-- **Crystals on vector bundles are seen on trivial bundles.** -/
theorem reflectsIsomorphisms_trivialBundle :
    (pull (trivialBundle k r)).ReflectsIsomorphisms where
  reflects {K L} f hf := by
    obtain ⟨C, g, h, hT⟩ := distinguished_cocone_triangle f
    refine (Triangle.isZero₃_iff_isIso₁ _ hT).1 (isZero_of_trivialBundle k r ?_)
    exact (Triangle.isZero₃_iff_isIso₁ _ ((pull (trivialBundle k r)).map_distinguished _ hT)).2 hf

/-- Crystals on vector bundles are seen on bundles with bases. -/
theorem reflectsIsomorphisms_bundleFrames :
    (pull (elementsProj _ (bundleFrames k r))).ReflectsIsomorphisms := by
  obtain ⟨F, hF, -⟩ := exists_isPointEquivalence_bundleFrames k r
  have := reflectsIsomorphisms_trivialBundle k r
  have : (pull (elementsProj _ (bundleFrames k r)) ⋙ pull F).ReflectsIsomorphisms := by
    rwa [← pull_comp, hF]
  exact reflectsIsomorphisms_of_comp _ (pull F)

variable {k r}

section Complexes

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

instance smooth_trivialBundle : Algebra.Smooth k
    ((vectorBundles k r).p.obj ((trivialBundle k r).obj (CommAlgCat.of k k))) :=
  inferInstanceAs (Algebra.Smooth k k)

/-- The cohomology of crystals that are constant on trivial bundles. -/
theorem isZero_chartCohomology_trivialBundle {W : Crystals (vectorBundles k r)} {l i : ℤ}
    (hW : Nonempty ((pull (trivialBundle k r)).obj W ≅ (𝟙_ _)⟦l⟧)) (hi : i ≠ -l) :
    IsZero ((chartCohomology ((trivialBundle k r).obj (CommAlgCat.of k k)) i).obj
      ((toStable _).obj W)) := by
  let A := CommAlgCat.of k k
  let w : (base k).obj := A
  let a := (trivialBundle k r).obj w
  let F : (affinePoints A).toBasedCategory ⥤ᵇ (vectorBundles k r).toBasedCategory := pointPrestack a
  let G : (affinePoints A).toBasedCategory ⥤ᵇ (base k).toBasedCategory := pointPrestack w
  obtain ⟨m, -⟩ := exists_hom_pointPrestack a (universalPoint _)
  obtain ⟨n, -⟩ := exists_hom_pointPrestack w (universalPoint _)
  have j : Nonempty (toStable _ ⋙ chartComplex a ≅ pull F ⋙ affineComplex A) :=
    nonempty_affineComplex_pointPrestack a
  obtain ⟨e⟩ := nonempty_pull_iso (F := F) (G := G.comp (trivialBundle k r)) m
    ((trivialBundle k r).map n) (CommAlgCat.hom_ext (Subsingleton.elim (α := k →ₐ[k] _) _ _))
  obtain ⟨e'⟩ := hW
  obtain ⟨j⟩ := j
  obtain ⟨s⟩ := nonempty_affineComplex_unit (B := A) (LanglandsSpectral.fieldCoordinates k) l
  let d : pull F ≅ pull (trivialBundle k r) ⋙ pull G := e ≪≫ eqToIso (pull_comp _ _)
  let c : (pull F).obj W ≅ (𝟙_ _)⟦l⟧ := d.app W ≪≫ (pull G).mapIso e' ≪≫
    ((pull G).commShiftIso l).app _ ≪≫
      (shiftFunctor _ l).mapIso (Functor.Monoidal.εIso (pull G)).symm
  let t := j.app W ≪≫ (affineComplex A).mapIso c ≪≫ s
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u} (differentialOperators k A)) i
  have h : IsZero (H.obj ((DerivedCategory.singleFunctor _ (-l)).obj (functionsOf A))) := by
    rcases hi.lt_or_gt with hi | hi
    · exact DerivedCategory.isZero_of_isGE _ (-l) i hi
    · exact DerivedCategory.isZero_of_isLE _ (-l) i hi
  exact h.of_iso (H.mapIso t)

end Complexes

/-- **Crystals in positive degrees on trivial bundles** have no sections. -/
theorem eq_zero_of_trivialBundle {Z : Crystals (vectorBundles k r)} {m : ℤ} (hm : m < 0)
    (hZ : Nonempty ((pull (trivialBundle k r)).obj Z ≅ (𝟙_ _)⟦m⟧)) (f : 𝟙_ _ ⟶ Z) : f = 0 := by
  let : ∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R)) :=
    fun R _ _ ↦ (DerivedCategory.nonempty_hasDerivedCategory _).some
  have hc := exists_smooth_trivialBundle k r
  obtain ⟨t, ht⟩ := exists_tStructure_tuples (X := vectorBundles k r)
    (fun _ : PUnit.{u + 2} ↦ (trivialBundle k r).obj (CommAlgCat.of k k)) (fun x _ p ↦ by
      obtain ⟨b, m, n, hm, hp, -⟩ := hc x
      exact ⟨⟨⟩, b, m, ⟨n⟩, hm, hp p⟩) fun _ x _ ↦ by
    obtain ⟨b, m, n, hm, -, h⟩ := hc x
    exact ⟨b, n, m, smooth_of_smooth_map hm, hm, h⟩
  let T := pull (trivialBundle k r)
  have h₁ : Nonempty (T.obj (𝟙_ _) ≅ (𝟙_ _)⟦(0 : ℤ)⟧) :=
    ⟨(Functor.Monoidal.εIso T).symm ≪≫ ((shiftFunctorZero _ ℤ).app _).symm⟩
  refine (toStable _).map_injective ((t.zero' _ ((ht 0 _).1.2 fun _ i hi ↦ ?_)
    ((ht 1 _).2.2 fun _ i hi ↦ ?_)).trans (Functor.map_zero _ _ _).symm)
  · exact isZero_chartCohomology_trivialBundle h₁ (by lia)
  · exact isZero_chartCohomology_trivialBundle hZ (by lia)

end SatakeTheory.Transforms

end
