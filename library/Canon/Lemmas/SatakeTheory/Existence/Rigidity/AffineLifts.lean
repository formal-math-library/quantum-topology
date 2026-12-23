import Canon.Lemmas.LanglandsTheory.UnitLocus.Extension
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Products of affine schemes over a separated scheme

The fibre product of two affine schemes over a separated scheme is affine.

## Main results

* `SatakeTheory.exists_isPullback_testHom`: the fibre product;
* `SatakeTheory.exists_affineLifts`: pairs of points with one image;
* `SatakeTheory.exists_smooth_lift`: points of the target of a smooth cover lift locally.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ClassicalLanglands LanglandsStatement
  Opposite

namespace SatakeTheory

variable {k : Type u} [Field k] {Z : Over (Spec (CommRingCat.of k))} [IsSeparated Z.hom]

/-- **The fibre product of affine schemes over a separated scheme is affine.** -/
theorem exists_isPullback_testHom {A B : CommAlgCat.{u} k} (x : testScheme A ⟶ Z)
    (y : testScheme B ⟶ Z) :
    ∃ (E : CommAlgCat.{u} k) (a : A ⟶ E) (b : B ⟶ E), IsPullback (testHom a) (testHom b) x y := by
  have hy : IsAffineHom y.left := MorphismProperty.of_postcomp (W := @IsAffineHom)
    (W' := @IsSeparated) y.left Z.hom inferInstance (by rw [Over.w]; infer_instance)
  have hp := (IsPullback.of_hasPullback x y).map (Over.forget _)
  have : IsAffineHom (pullback.fst x y).left :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) hp.flip hy
  have : IsAffine (pullback x y).left := isAffine_of_isAffineHom (pullback.fst x y).left
  obtain ⟨E, ⟨i⟩⟩ := LanglandsTheory.UnitLocus.exists_iso_testScheme (pullback x y)
  let hf := algSpec.fullyFaithful (R := CommRingCat.of k)
  have h (p : testScheme E ⟶ testScheme A) : testHom (hf.preimage p).unop = p := hf.map_preimage p
  have h' (p : testScheme E ⟶ testScheme B) : testHom (hf.preimage p).unop = p := hf.map_preimage p
  refine ⟨E, (hf.preimage (i.inv ≫ pullback.fst x y)).unop,
    (hf.preimage (i.inv ≫ pullback.snd x y)).unop, ?_⟩
  exact (IsPullback.of_hasPullback x y).of_iso i (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [h]) (by simp [h']) (by simp) (by simp)

/-- The map of algebras of a morphism with smooth map of schemes is smooth. -/
theorem smooth_of_testHom {A B : CommAlgCat.{u} k} (a : A ⟶ B) [Smooth (testHom a).left] :
    a.hom.toRingHom.Smooth :=
  (HasRingHomProperty.Spec_iff (P := @Smooth)).1 ‹_›

/-- Points of an affine scheme over another with the same image form an affine scheme. -/
theorem exists_affineLifts {A : Type u} [CommRing A] [Algebra k A]
    (x : testScheme (CommAlgCat.of k A) ⟶ Z) [Smooth x.left] :
    ∃ (E : Type u) (_ : CommRing E) (_ : Algebra k E) (_ : Algebra A E) (_ : IsScalarTower k A E)
      (_ : Algebra.Smooth A E) (t : A →ₐ[k] E), ∀ (R : Type u) [CommRing R] [Algebra k R],
      Set.BijOn (fun e : E →ₐ[k] R => (e.comp (IsScalarTower.toAlgHom k A E), e.comp t)) Set.univ
        {f | testHom (CommAlgCat.ofHom f.1) ≫ x = testHom (CommAlgCat.ofHom f.2) ≫ x} := by
  obtain ⟨E, a, b, hp⟩ := exists_isPullback_testHom x x
  have : Smooth (testHom a).left :=
    MorphismProperty.of_isPullback (P := @Smooth) (hp.map (Over.forget _)).flip ‹_›
  have hs := smooth_of_testHom a
  let _ : Algebra A E := a.hom.toRingHom.toAlgebra
  have : IsScalarTower k A E := IsScalarTower.of_algebraMap_eq fun r => (a.hom.commutes r).symm
  let hf := algSpec.fullyFaithful (R := CommRingCat.of k)
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, hs, b.hom,
    fun R _ _ => ⟨fun e _ => ?_, fun e _ e' _ h => ?_, fun f hfx => ?_⟩⟩
  · have h := congrArg (testHom (CommAlgCat.ofHom e) ≫ ·) hp.w
    simp only [← Category.assoc, ← PuncturedDiscData.testHom_comp] at h
    exact h
  · have h₁ := congrArg (fun f => testHom (CommAlgCat.ofHom f.1)) h
    have h₂ := congrArg (fun f => testHom (CommAlgCat.ofHom f.2)) h
    have h' : testHom (CommAlgCat.ofHom e) = testHom (CommAlgCat.ofHom e') := hp.hom_ext
      ((PuncturedDiscData.testHom_comp _ _).symm.trans
        (Eq.trans h₁ (PuncturedDiscData.testHom_comp _ _)))
      ((PuncturedDiscData.testHom_comp _ _).symm.trans
        (Eq.trans h₂ (PuncturedDiscData.testHom_comp _ _)))
    exact congrArg CommAlgCat.Hom.hom (Quiver.Hom.op_inj (hf.map_injective h'))
  · let e := (hf.preimage (hp.lift _ _ hfx)).unop
    have he : testHom e = hp.lift _ _ hfx := hf.map_preimage _
    refine ⟨e.hom, trivial, Prod.ext ?_ ?_⟩
    · have h : a ≫ e = CommAlgCat.ofHom f.1 := Quiver.Hom.op_inj (hf.map_injective
        ((PuncturedDiscData.testHom_comp _ _).trans ((congrArg (· ≫ _) he).trans
          (hp.lift_fst _ _ hfx))))
      exact congrArg CommAlgCat.Hom.hom h
    · have h : b ≫ e = CommAlgCat.ofHom f.2 := Quiver.Hom.op_inj (hf.map_injective
        ((PuncturedDiscData.testHom_comp _ _).trans ((congrArg (· ≫ _) he).trans
          (hp.lift_snd _ _ hfx))))
      exact congrArg CommAlgCat.Hom.hom h

/-- Points of the target of a smooth surjective map lift locally. -/
theorem exists_smooth_lift {A : Type u} [CommRing A] [Algebra k A]
    (x : testScheme (CommAlgCat.of k A) ⟶ Z) [Smooth x.left] [Surjective x.left]
    {R : CommAlgCat.{u} k} (y : testScheme R ⟶ Z) :
    ∃ (R' : CommAlgCat.{u} k) (f : R ⟶ R') (s : CommAlgCat.of k A ⟶ R'),
      f.hom.toRingHom.Smooth ∧ Function.Surjective (PrimeSpectrum.comap f.hom.toRingHom) ∧
        testHom s ≫ x = testHom f ≫ y := by
  obtain ⟨E, a, b, hp⟩ := exists_isPullback_testHom x y
  have hp' := hp.map (Over.forget _)
  have : Smooth (testHom b).left := MorphismProperty.of_isPullback (P := @Smooth) hp' ‹_›
  have : Surjective (testHom b).left := MorphismProperty.of_isPullback (P := @Surjective) hp' ‹_›
  exact ⟨E, b, a, smooth_of_testHom b, (testHom b).left.surjective, hp.w⟩

end SatakeTheory

end
