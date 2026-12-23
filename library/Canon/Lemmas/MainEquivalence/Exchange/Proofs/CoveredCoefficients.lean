import Canon.Lemmas.MainEquivalence.Exchange.Proofs.PieceCoefficients

/-!
# When crystals have no coefficient along a map

Let `G` be a crystal on `T × Spec A` and let `b : Spec B ⟶ T` be a map from a smooth affine scheme.
Then `G` has no coefficient along `b` if `b` avoids the support of `G`, or if smooth locally the
coefficients of the inverse images of `G` are zero.  The latter are products of crystals on the base
with crystals whose coefficients are known.

## Main results

* `SatakeTheory.MainEquivalence.hasNoCoefficientAlong_of_covering`: coefficients smooth locally.
* `SatakeTheory.MainEquivalence.hasNoCoefficientAlong_of_vanishesOff`: maps that avoid the support.
* `SatakeTheory.MainEquivalence.isZero_coefficient_of_schemeInverse`: products with crystals on the
  base.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry MonoidalCategory
  CartesianMonoidalCategory LanglandsSpectral LanglandsTheory
open DerivedGeometry.Prestack (schemeDeRham isStableCategory_qcoh)
open LanglandsStatement (testScheme testHom)
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint SatakeTheory.CoarseFunctor.Frame

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- Crystals with zero values at all field points are zero. -/
theorem isZero_of_vanishesOff_empty {Z : Over (Spec (CommRingCat.of k))}
    [LocallyOfFiniteType Z.hom] {K : SchemeCrystals Z} (h : vanishesOff Z ∅ K) : IsZero K :=
  isZero_of_forall_fieldBound K fun _ R p hp hR n _ => h R p hp hR (fun _ _ => id) n

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

section Along

variable {T : Over (Spec (CommRingCat.of k))} {S A : CommAlgCat.{u} k} [Algebra.Smooth k S]
  [Algebra.Smooth k A] {f : S ⟶ A} {ψ : A} {G : SchemeCrystals (T ⊗ testScheme A)}
  {B : CommAlgCat.{u} k} [Algebra.Smooth k B] {b : testScheme B ⟶ T}

/-- **Crystals have no coefficient along a map if they have none smooth locally.** -/
theorem hasNoCoefficientAlong_of_covering (hf : f.hom.toRingHom.Smooth)
    (h : ∀ (S' : CommAlgCat.{u} k) [Algebra.Smooth k S'] (i : B ⟶ S') (j : S ⟶ S')
      (p : PrimeSpectrum S'), ∃ (C A' : CommAlgCat.{u} k) (_ : Algebra.Smooth k C)
        (_ : Algebra.Smooth k A') (q : S' ⟶ C) (t : A ⟶ A') (g : C ⟶ A'),
        p ∈ Set.range (PrimeSpectrum.comap q.hom.toRingHom) ∧ IsPushout f (j ≫ q) t g ∧
          IsZero ((coefficient (schemePoint (lift (testHom ((i ≫ q) ≫ g) ≫ b) (testHom t))) g.hom
            (t.hom ψ)).obj G)) :
    HasNoCoefficientAlong f ψ G b := by
  obtain ⟨S', A', i, j, g, s, _, _, w, h₁, h₂⟩ := CommAlgCat.exists_smooth_productMap f B
  refine ⟨S', A', i, j, g, s, ‹_›, ‹_›, w, h₁, h₂, isZero_of_derivedPullback fun p => ?_⟩
  obtain ⟨C, A'', _, _, q, t, g', hp, sq, hz⟩ := h S' i j p
  have sq₀ := CommAlgCat.isPushout_of_productMap w h₁ h₂
  obtain ⟨m, hm, hm'⟩ := sq₀.exists_desc t (q ≫ g') (by rw [sq.w, Category.assoc])
  refine ⟨C, _, _, ‹_›, q.hom, hp, ?_⟩
  have sq₁ : IsPushout g q m g' := .of_top (by rw [hm]; exact sq) hm' sq₀
  obtain ⟨e⟩ := nonempty_derivedPullback_coefficient (smooth_of_isPushout sq₀.flip hf) sq₁
    (v := lift (testHom (i ≫ g) ≫ b) (testHom s))
    (v' := lift (testHom ((i ≫ q) ≫ g') ≫ b) (testHom t)) (ψ := s.hom ψ) (φ := t.hom ψ) (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, lift_fst, lift_fst, Category.assoc i, ← hm', ← Functor.map_comp_assoc,
          ← op_comp, Category.assoc]
      · rw [Category.assoc, lift_snd, lift_snd, ← Functor.map_comp, ← op_comp, hm])
    (by rw [← hm]; rfl) G
  exact hz.of_iso e

/-- **Crystals have no coefficient along maps that avoid their support.** -/
theorem hasNoCoefficientAlong_of_vanishesOff {U : Set T.left}
    (hG : vanishesOff _ ((fst T (testScheme A)).left ⁻¹' U) G) (hb : Set.range b.left ⊆ Uᶜ) :
    HasNoCoefficientAlong f ψ G b := by
  obtain ⟨S', A', i, j, g, s, _, _, w, h₁, h₂⟩ := CommAlgCat.exists_smooth_productMap f B
  refine ⟨S', A', i, j, g, s, ‹_›, ‹_›, w, h₁, h₂, ?_⟩
  let v := lift (testHom (i ≫ g) ≫ b) (testHom s)
  have hv : v.left ⁻¹' ((fst T (testScheme A)).left ⁻¹' U) = ∅ :=
    Set.eq_empty_of_forall_notMem fun q hq => by
      have e : v ≫ fst T (testScheme A) = testHom (i ≫ g) ≫ b := lift_fst _ _
      exact hb ⟨(testHom (i ≫ g)).left q, rfl⟩ ((congrArg (fun m => m.left q ∈ U) e).mp hq)
  have hA : Smooth (Spec.map (CommRingCat.ofHom (algebraMap k A'))) :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).2 (RingHom.smooth_algebraMap.2 ‹_›)
  have : Smooth (testScheme A').hom := hA
  have h := isZero_of_vanishesOff_empty (hv ▸ vanishesOff_sheafPullback v hG)
  exact (directImage g.hom).map_isZero ((exponentialTwist (s.hom ψ)).map_isZero
    ((toComplex (schemePoint v)).map_isZero (h.of_iso (eqToIso (Functor.congr_obj
      (congrArg (StableHomotopy.map _ _) (pointRestriction_schemePoint v)) G)))))

end Along

variable {W : ClassicalPrestack k} {F : StableHomotopy (isStableCategory_qcoh W.deRham)} {w : W.obj}
  [Algebra.Smooth k (W.p.obj w)] {Y : Over (Spec (CommRingCat.of k))} {E : SchemeCrystals Y}

/-- **Products with crystals on the base keep coefficients zero**, for crystals on a scheme. -/
theorem isZero_coefficient_of_schemeInverse {S : CommAlgCat.{u} k} [Algebra.Smooth k S]
    (f : S ⟶ W.p.obj w) (hf : f.hom.toRingHom.Smooth) (ψ : W.p.obj w)
    (v : testScheme (W.p.obj w) ⟶ Y) {N : sheafColours ((schemeDeRham k).obj (testScheme S))}
    (e : (toSheafColours _).obj ((schemeInverse v).obj E) ≅
      (colourPullback ((schemeDeRham k).map (testHom f))).obj N ⊗
        (toSheafColours _).obj ((chartRestriction w).obj F))
    (h : IsZero ((coefficient w f.hom ψ).obj F)) :
    IsZero ((coefficient (schemePoint v) f.hom ψ).obj E) := by
  have hv : chartRestriction (schemePoint v) = schemeInverse v :=
    congrArg (StableHomotopy.map _ _) (pointRestriction_schemePoint v)
  exact (isZero_twistedImage_tensor hf ψ (M := (chartRestriction w).obj F) e h).of_iso
    (((moduleCrystal k (W.p.obj w)).inv ⋙ exponentialTwist ψ ⋙ directImage f.hom).mapIso
      (eqToIso (Functor.congr_obj hv E)))

end SatakeTheory.MainEquivalence
