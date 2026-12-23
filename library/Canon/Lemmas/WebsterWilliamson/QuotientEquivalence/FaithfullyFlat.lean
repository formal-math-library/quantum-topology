import Canon.Lemmas.Checks.RingTheory.SmoothEtaleCovering
import Canon.Lemmas.Supplements.WebsterWilliamson.FiniteAtlas
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.LocalEquivalence
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Torsors.SchemesSmooth
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

/-!
# Equivalences of algebraic quotient stacks

A map of quotient stacks is an equivalence of the stacks, if it is fully faithful on the groupoids
of the points, and if every point of the target comes from a point of the source after a faithfully
flat extension. For algebraic quotient stacks an étale extension is then enough, since the groups
are smooth.

## Main results

* `WebsterWilliamson.QuotientStack.Map.IsLocalEquivalence.of_faithfullyFlat`
-/

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite

open scoped MonObj

namespace WebsterWilliamson

variable {k : Type} [Field k]

/-- A quasi-compact scheme has a smooth surjective map from an affine scheme. -/
theorem exists_smooth_surjective (X : Over (Spec (.of k))) [CompactSpace X.left] :
    ∃ (A : CommAlgCat.{0} k) (j : spec k A ⟶ X), Smooth j.left ∧ Surjective j.left := by
  have : IsZariskiLocalAtSource @Smooth := HasRingHomProperty.instIsZariskiLocalAtSource
  have : MorphismProperty.ContainsIdentities @Smooth := ⟨fun _ ↦ inferInstance⟩
  obtain ⟨V, p, hp, hp', _⟩ := X.left.exists_hom_isAffine_of_isZariskiLocalAtSource @Smooth
  let U : Over (Spec (.of k)) := Over.mk (p ≫ X.hom)
  let u : U ⟶ X := Over.homMk p
  obtain ⟨⟨A⟩, ⟨e⟩⟩ := essImage_algSpec.2 (inferInstanceAs (IsAffine V) : IsAffine U.left)
  have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  exact ⟨A, e.hom ≫ u, inferInstanceAs (Smooth (e.hom.left ≫ p)),
    inferInstanceAs (Surjective (e.hom.left ≫ p))⟩

/-- A smooth surjective map to an affine scheme has a section on an étale neighbourhood of every
point. -/
theorem exists_etale_section {X : Over (Spec (.of k))} [CompactSpace X.left] {A : Type} [CommRing A]
    [Algebra k A] (f : X ⟶ spec k A) [Smooth f.left] [Surjective f.left] (p : PrimeSpectrum A) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra k B) (_ : Algebra A B) (_ : IsScalarTower k A B)
      (t : spec k B ⟶ X), Algebra.Etale A B ∧
        p ∈ Set.range (PrimeSpectrum.comap (algebraMap A B)) ∧
          t ≫ f = specMap (IsScalarTower.toAlgHom k A B) := by
  obtain ⟨C, i, hi, hi'⟩ := exists_smooth_surjective X
  obtain ⟨g, hg⟩ := specMap_surjective (i ≫ f)
  have h₁ : Smooth (specMap g).left := hg ▸ inferInstanceAs (Smooth (i.left ≫ f.left))
  have h₂ : Surjective (specMap g).left := hg ▸ inferInstanceAs (Surjective (i.left ≫ f.left))
  let := g.toRingHom.toAlgebra
  have : Algebra.Smooth A C := RingHom.smooth_algebraMap.1
    ((HasRingHomProperty.Spec_iff (P := @Smooth) (φ := CommRingCat.ofHom g.toRingHom)).1 h₁)
  obtain ⟨(c : PrimeSpectrum C), rfl⟩ := h₂.surj p
  obtain ⟨B, _, _, hB, hB', ⟨u⟩⟩ := Checks.SmoothEtale.exists_etale_algHom_over (R := A) c
  let : Algebra k B := Algebra.compHom B (algebraMap k A)
  have : IsScalarTower k A B := .of_algebraMap_eq fun _ ↦ rfl
  have hu (a : A) : u (g a) = algebraMap A B a := u.commutes a
  let u' : C →ₐ[k] B := ⟨u.toRingHom, fun c ↦ by
    rw [← g.commutes]
    exact hu _⟩
  have hu' : u'.comp g = IsScalarTower.toAlgHom k A B := AlgHom.ext hu
  exact ⟨B, _, _, _, inferInstance, specMap u' ≫ i, hB, hB', by
    rw [Category.assoc, ← hg, ← specMap_comp, hu']⟩

/-- A faithfully flat map from a quasi-compact scheme to an affine one has a section on a faithfully
flat affine scheme. -/
theorem exists_faithfullyFlat_section {X : Over (Spec (.of k))} [CompactSpace X.left] {A : Type}
    [CommRing A] [Algebra k A] (f : X ⟶ spec k A) [Flat f.left] [Surjective f.left] :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra k B) (g : A →ₐ[k] B) (t : spec k B ⟶ X),
      g.toRingHom.FaithfullyFlat ∧ t ≫ f = specMap g := by
  obtain ⟨B, i, hi, hi'⟩ := exists_smooth_surjective X
  obtain ⟨g, hg⟩ := specMap_surjective (i ≫ f)
  have h₁ : Flat (specMap g).left := hg ▸ inferInstanceAs (Flat (i.left ≫ f.left))
  have h₂ : Surjective (specMap g).left := hg ▸ inferInstanceAs (Surjective (i.left ≫ f.left))
  exact ⟨B, _, _, g, i,
    (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom g.toRingHom)).1 ⟨h₁, h₂⟩, hg.symm⟩

namespace QuotientStack.Map

variable {S T : QuotientStack k} (φ : Map S T)

variable {G H X Y : Over (Spec (.of k))} [GrpObj G] [ModObj G X] [GrpObj H] [ModObj H Y]

/-- The points of the product of the group of the target with the space of the source. -/
theorem exists_eq_lift (P : S.SchemeAction G X) (Q : T.SchemeAction H Y) {A : Type} [CommRing A]
    [Algebra k A] (t : spec k A ⟶ H ⊗ X) : ∃ (h : T.Group A) (x : S.Points A),
      lift (Q.groupEquiv A h) (P.pointEquiv A x) = t := by
  refine ⟨(Q.groupEquiv A).symm (t ≫ fst H X), (P.pointEquiv A).symm (t ≫ snd H X), ?_⟩
  rw [MulEquiv.apply_symm_apply, Equiv.apply_symm_apply]
  ext1 <;> simp

/-- The translates of the images of the points of the source are given by a morphism of schemes. -/
theorem exists_orbitMap (P : S.SchemeAction G X) (Q : T.SchemeAction H Y) :
    ∃ m : H ⊗ X ⟶ Y, ∀ (A : Type) [CommRing A] [Algebra k A] (h : T.Group A) (x : S.Points A),
      lift (Q.groupEquiv A h) (P.pointEquiv A x) ≫ m = Q.pointEquiv A (h • φ.onPoints x) := by
  obtain ⟨m, hm⟩ := exists_comp_eq_operation (R := .of k) (X := H) (Y := X) (Z := Y)
    (fun A h x ↦ Q.pointEquiv A ((Q.groupEquiv A).symm h • φ.onPoints ((P.pointEquiv A).symm x)))
    fun {A B} f h x ↦ by
      obtain ⟨h, rfl⟩ := (Q.groupEquiv A).surjective h
      obtain ⟨x, rfl⟩ := (P.pointEquiv A).surjective x
      have h₃ := Q.pointEquiv_mapPoint f.hom (h • φ.onPoints x)
      rw [mapPoint_smul, ← φ.onPoints_mapPoint] at h₃
      rw [MulEquiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact h₃.symm.trans (congrArg (Q.pointEquiv B) (congrArg₂ (fun h x ↦ h • φ.onPoints x)
        ((Q.groupEquiv B).eq_symm_apply.2 (Q.groupEquiv_mapGroup f.hom h))
        ((P.pointEquiv B).eq_symm_apply.2 (P.pointEquiv_mapPoint f.hom x))))
  refine ⟨m, fun A _ _ h x ↦ (hm (.of k A) _).trans ?_⟩
  rw [lift_fst, lift_snd]
  exact congrArg₂ (fun h x ↦ Q.pointEquiv A (h • φ.onPoints x))
    ((Q.groupEquiv A).symm_apply_apply h) ((P.pointEquiv A).symm_apply_apply x)

section

variable {φ} {P : S.SchemeAction G X} {Q : T.SchemeAction H Y} {m : H ⊗ X ⟶ Y}
  (hm : ∀ (A : Type) [CommRing A] [Algebra k A] (h : T.Group A) (x : S.Points A),
    lift (Q.groupEquiv A h) (P.pointEquiv A x) ≫ m = Q.pointEquiv A (h • φ.onPoints x))
  (h₁ : ∀ {A : Type} [CommRing A] [Algebra k A] (x y : S.Points A) (h : T.Group A),
    h • φ.onPoints x = φ.onPoints y → ∃! g : S.Group A, g • x = y ∧ φ.onGroup A g = h)
  (h₂ : ∀ {A : Type} [CommRing A] [Algebra k A] (y : T.Points A),
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra k B) (f : A →ₐ[k] B) (x : S.Points B)
      (h : T.Group B), f.toRingHom.FaithfullyFlat ∧ h • φ.onPoints x = mapPoint f y)

include hm h₁ h₂ in
/-- The morphism of the translates is smooth and surjective: after a faithfully flat extension of
the target it is a torsor for the group of the source, which is smooth. -/
theorem smooth_orbitMap [S.IsAlgebraic] [IsSeparated (H ⊗ X).hom] [LocallyOfFiniteType (H ⊗ X).hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom] :
    Smooth m.left ∧ Surjective m.left := by
  have : CompactSpace Y.left := (quasiCompact_iff_compactSpace Y.hom).1 ‹_›
  obtain ⟨C, i, hi, hi'⟩ := exists_smooth_surjective Y
  obtain ⟨D, _, _, f, x, h, hf, hx⟩ := h₂ ((Q.pointEquiv C).symm i)
  let v : spec k D ⟶ Y := specMap f ≫ i
  have hv : lift (Q.groupEquiv D h) (P.pointEquiv D x) ≫ m = v := by
    rw [hm, hx, Q.pointEquiv_mapPoint, Equiv.apply_symm_apply]
  have hf' := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom f.toRingHom)).2 hf
  have : Flat (specMap f).left := hf'.1
  have : Surjective (specMap f).left := hf'.2
  have : IsAffineHom (spec k D).hom := inferInstanceAs (IsAffineHom (Spec.map _))
  have hv₁ : Surjective v.left := inferInstanceAs (Surjective ((specMap f).left ≫ i.left))
  have hv₂ : QuasiCompact v.left :=
    have : QuasiCompact (v.left ≫ Y.hom) := by
      rw [Over.w]
      infer_instance
    .of_comp v.left Y.hom
  have h₃ : IsSeparated m.left :=
    have : IsSeparated (m.left ≫ Y.hom) := by rwa [Over.w]
    .of_comp m.left Y.hom
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  have : LocallyOfFiniteType m.left :=
    have : LocallyOfFiniteType (m.left ≫ Y.hom) := by rwa [Over.w]
    locallyOfFiniteType_of_comp m.left Y.hom
  have h₄ : LocallyOfFinitePresentation m.left := inferInstance
  have hp := (IsPullback.of_hasPullback v m).map (Over.forget _)
  have : LocallyOfFinitePresentation (pullback.fst v m).left :=
    MorphismProperty.of_isPullback hp.flip h₄
  have : IsSeparated (pullback.fst v m).left := MorphismProperty.of_isPullback hp.flip h₃
  have : IsSeparated (pullback v m).hom := by
    rw [← Over.w (pullback.fst v m)]
    infer_instance
  refine ⟨MorphismProperty.of_isPullback_of_descendsAlong (P := @Smooth)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hp
      ⟨⟨hv₁, inferInstanceAs (Flat ((specMap f).left ≫ i.left))⟩, hv₂⟩ ?_, ?_⟩
  · refine (smooth_left_iff (pullback.fst v m)).2 fun B I hI g b hg ↦ ?_
    obtain ⟨b, rfl⟩ := specMap_surjective b
    obtain ⟨h', x', hx'⟩ := exists_eq_lift P Q (A := B ⧸ I) (g ≫ pullback.snd v m)
    let q : B →ₐ[k] B ⧸ I := Ideal.Quotient.mkₐ k I
    have hg' : g ≫ pullback.fst v m = specMap q ≫ specMap b := hg
    have key : h' • φ.onPoints x' = mapPoint q (mapPoint b (h • φ.onPoints x)) := by
      apply (Q.pointEquiv _).injective
      rw [← hm, hx', Q.pointEquiv_mapPoint, Q.pointEquiv_mapPoint, ← hm, hv, ← Category.assoc,
        ← hg', Category.assoc, Category.assoc, pullback.condition]
    obtain ⟨c, ⟨hc, hc'⟩, -⟩ := h₁ x' (mapPoint q (mapPoint b x))
      ((mapGroup q (mapGroup b h))⁻¹ * h') (by
        rw [mul_smul, key, φ.onPoints_mapPoint, φ.onPoints_mapPoint, mapPoint_smul, mapPoint_smul,
          inv_smul_smul])
    obtain ⟨c, rfl⟩ := Supplements.WebsterWilliamson.surjective_mapGroup hI c
    refine ⟨pullback.lift (specMap b) (lift (Q.groupEquiv B (mapGroup b h * φ.onGroup B c))
      (P.pointEquiv B (c⁻¹ • mapPoint b x))) ?_, ?_, pullback.lift_fst _ _ _⟩
    · rw [hm, φ.onPoints_smul, map_inv, mul_smul, smul_inv_smul, φ.onPoints_mapPoint,
        ← mapPoint_smul, Q.pointEquiv_mapPoint, ← hm, hv]
    · ext1
      · rw [Category.assoc, pullback.lift_fst]
        exact hg'.symm
      · rw [Category.assoc, pullback.lift_snd, ← hx', comp_lift, ← P.pointEquiv_mapPoint,
          ← Q.groupEquiv_mapGroup, map_mul, ← φ.onGroup_mapGroup, hc', mul_inv_cancel_left,
          mapPoint_smul, map_inv, ← hc, inv_smul_smul]
  · have : Surjective ((lift (Q.groupEquiv D h) (P.pointEquiv D x)).left ≫ m.left) := by
      rw [← Over.comp_left, hv]
      exact hv₁
    exact .of_comp (lift (Q.groupEquiv D h) (P.pointEquiv D x)).left m.left

include h₁ h₂ in
/-- **Equivalences of algebraic quotient stacks.** A map of algebraic quotient stacks is a local
equivalence, if it is fully faithful on the groupoids of the points, and if every point of the
target comes from a point of the source after a faithfully flat extension. -/
theorem IsLocalEquivalence.of_faithfullyFlat [S.IsAlgebraic] [T.IsAlgebraic] :
    φ.IsLocalEquivalence := by
  obtain ⟨G, X, _, _, ⟨hG, hG'⟩, ⟨hX, hX', hX''⟩, ⟨P⟩⟩ :=
    (isAlgebraic_iff_exists_schemeAction S).1 ‹_›
  obtain ⟨H, Y, _, _, ⟨hH, hH'⟩, ⟨hY, hY', hY''⟩, ⟨Q⟩⟩ :=
    (isAlgebraic_iff_exists_schemeAction T).1 ‹_›
  obtain ⟨m, hm⟩ := φ.exists_orbitMap P Q
  have hHX : (H ⊗ X).hom = pullback.fst H.hom X.hom ≫ H.hom := rfl
  have : IsSeparated (H ⊗ X).hom := by
    rw [hHX]
    infer_instance
  have : LocallyOfFiniteType (H ⊗ X).hom := by
    rw [hHX]
    infer_instance
  obtain ⟨hm₁, hm₂⟩ := smooth_orbitMap hm h₁ h₂
  refine ⟨h₁, fun {A} _ _ I hI y x h hx ↦ ?_, fun {A} _ _ y p ↦ ?_⟩
  · obtain ⟨l, hl, hl'⟩ := (smooth_left_iff m).1 hm₁ (.of k A) I hI
      (lift (Q.groupEquiv _ h) (P.pointEquiv _ x)) (Q.pointEquiv A y) (by
        rw [hm, hx, Q.pointEquiv_mapPoint])
    obtain ⟨h', x', rfl⟩ := exists_eq_lift P Q l
    exact ⟨x', h', (Q.pointEquiv A).injective ((hm A h' x').symm.trans hl')⟩
  · let f := pullback.snd m (Q.pointEquiv A y)
    have hp := (IsPullback.of_hasPullback m (Q.pointEquiv A y)).map (Over.forget _)
    have : Smooth f.left := MorphismProperty.of_isPullback hp hm₁
    have : Surjective f.left := MorphismProperty.of_isPullback hp hm₂
    have : QuasiCompact m.left := by
      have : QuasiCompact (m.left ≫ Y.hom) := by
        rw [Over.w, hHX]
        infer_instance
      exact .of_comp m.left Y.hom
    have : QuasiCompact f.left := MorphismProperty.of_isPullback hp ‹QuasiCompact m.left›
    have : CompactSpace (spec k A).left := inferInstanceAs (CompactSpace (PrimeSpectrum A))
    have := QuasiCompact.compactSpace_of_compactSpace f.left
    obtain ⟨B, _, _, _, _, t, hB, hB', ht⟩ := exists_etale_section f p
    obtain ⟨h, x, hx⟩ := exists_eq_lift P Q (t ≫ pullback.fst m (Q.pointEquiv A y))
    exact ⟨B, _, _, _, inferInstance, x, h, hB, hB', (Q.pointEquiv B).injective (by
      rw [← hm, hx, Q.pointEquiv_mapPoint, ← ht, Category.assoc, Category.assoc,
        pullback.condition])⟩

end

end QuotientStack.Map

end WebsterWilliamson
