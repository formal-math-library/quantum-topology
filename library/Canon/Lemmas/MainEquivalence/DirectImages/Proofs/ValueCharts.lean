import Canon.Lemmas.MainEquivalence.Covectors.Proofs.AffineCharts
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ImageValues
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.ClosedExtension
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.MultipleCovectors
import Canon.Lemmas.MainEquivalence.DirectImages.SmoothProducts

/-!
# Charts of crystals that are given by another one along a closed subscheme

Let a crystal on `Spec P × Spec R` live on a closed part `Spec B × Spec R`, where it is given by a
crystal `F` on a prestack.  On a common chart of the product and of a chart of the prestack it is a
multiple of `F`, by a crystal on `Spec P`.

## Main results

* `SatakeTheory.MainEquivalence.exists_isMultiple_of_restriction`: multiples on closed subschemes.
* `SatakeTheory.MainEquivalence.exists_isMultiple_chart`: charts.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open LanglandsTheory DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
open DerivedGeometry.ClassicalPrestack LanglandsSpectral.RankOne
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint
open LanglandsStatement (testScheme testHom)
open TensorProduct
open Algebra.TensorProduct (productMap)

namespace SatakeTheory.MainEquivalence

section Maps

variable {k : Type u} [CommRing k] {P R D : CommAlgCat.{u} k}

theorem testHom_comp (f : P ⟶ R) (g : R ⟶ D) : testHom (f ≫ g) = testHom g ≫ testHom f :=
  (algSpec (CommRingCat.of k)).map_comp _ _

/-- The inverse image of a closed subset of an affine scheme. -/
theorem preimage_range_comap {P B D S : Type*} [CommRing P] [CommRing B] [CommRing D] [CommRing S]
    {q : P →+* B} {φ : P →+* D} {π : D →+* S} (hq : Function.Surjective q)
    (hπ : Function.Surjective π) (h : RingHom.ker π = (RingHom.ker q).map φ) :
    PrimeSpectrum.comap φ ⁻¹' Set.range (PrimeSpectrum.comap q) =
      Set.range (PrimeSpectrum.comap π) := by
  rw [range_comap_of_surjective _ _ hq, range_comap_of_surjective _ _ hπ, h,
    PrimeSpectrum.preimage_comap_zeroLocus, Ideal.map, PrimeSpectrum.zeroLocus_span]

end Maps

variable {k : Type u} [Field k]

/-- Affine schemes of finite type. -/
theorem isSeparatedFiniteType_of_finiteType (P : CommAlgCat.{u} k) [Algebra.FiniteType k P] :
    IsSeparatedFiniteType (testScheme P) :=
  ⟨inferInstance, HasRingHomProperty.Spec_iff.2 (RingHom.finiteType_algebraMap.2 inferInstance),
    inferInstance⟩

variable [CharZero k] {A : Type u} [CommRing A] [Algebra k A]

/-- **Multiples extend from a closed subscheme**: a crystal that lives on the inverse image of a
closed subscheme and is there a multiple by a crystal on the subscheme is one by a crystal on the
whole. -/
theorem exists_isMultiple_of_restriction {X Y V V' : Over (Spec (CommRingCat.of k))} {i : V' ⟶ X}
    {f : X ⟶ Y} {f' : V' ⟶ V} {j : V ⟶ Y} (w : i ≫ f = f' ≫ j) [IsClosedImmersion i.left]
    [IsClosedImmersion j.left] (hr : f.left ⁻¹' Set.range j.left ⊆ Set.range i.left)
    (hX : IsSeparatedFiniteType X) (hY : IsSeparatedFiniteType Y) {M G : SchemeCrystals X}
    {μ : A →ₐ[k] End M} {δ : A →ₐ[k] End G} (hG : vanishesOff X (Set.range i.left) G)
    {N : SchemeCrystals V}
    (h : IsMultiple ((schemeInverse f').obj N) (((schemeInverse i).mapEndAlgHom M).comp μ)
      (((schemeInverse i).mapEndAlgHom G).comp δ)) :
    ∃ K : SchemeCrystals Y, IsMultiple ((schemeInverse f).obj K) μ δ := by
  obtain ⟨K, -, e₀, -, hK, -⟩ := exists_closedExtension j hY (Algebra.ofId k (End N))
  obtain ⟨P, _, β, _, -, hP⟩ := exists_isMultiple μ
  have hH := hP ((schemeInverse f).obj K)
  have hH' : vanishesOff X (Set.range i.left) (P.obj ((schemeInverse f).obj K)) :=
    fun R p hp hR hU => hH.vanishesOff (vanishesOff_inverseImage f hK) R p hp hR
      (hU.trans (Set.compl_subset_compl.2 hr))
  have hw : schemeInverse f ⋙ schemeInverse i = schemeInverse j ⋙ schemeInverse f' := by
    rw [← schemeInverse_comp, ← schemeInverse_comp, w]
  have e₁ : (schemeInverse i).obj ((schemeInverse f).obj K) ≅ (schemeInverse f').obj N :=
    (eqToIso hw).app K ≪≫ (schemeInverse f').mapIso e₀.symm
  have h₁ := (hH.inverseImage i).of_iso_left e₁
  obtain ⟨e, he⟩ := h.exists_iso h₁
  obtain ⟨e, he⟩ := exists_iso_of_schemeInverse i hX hG hH' e he
  exact ⟨K, hH.of_iso_right e he⟩

variable {W : ClassicalPrestack k} {F : StableHomotopy (isStableCategory_qcoh W.deRham)}
  {α : A →ₐ[k] End F} {w w₁ v : W.obj} {m : w ⟶ v} {n : w₁ ⟶ v} {P B R D S : CommAlgCat.{u} k}
  {q : P ⟶ B} {ρ : B ⟶ W.p.obj w} {σ : R ⟶ W.p.obj w} {φ : P ⟶ D} {a : R ⟶ D} {b : W.p.obj w₁ ⟶ D}
  {l : W.p.obj v ⟶ S} {π : D ⟶ S} {G : SchemeCrystals (testScheme P ⊗ testScheme R)}
  {δ : A →ₐ[k] End G}

/-- Restrictions to a chart of two points. -/
theorem nonempty_affineRestriction_comp_iso (hb : b ≫ π = W.p.map n ≫ l) :
    Nonempty (affineRestriction w ⋙ schemeInverse (testHom (W.p.map m ≫ l)) ≅
      affineRestriction w₁ ⋙ schemeInverse (testHom b) ⋙ schemeInverse (testHom π)) := by
  obtain ⟨i⟩ := nonempty_chartRestriction_map_iso m
  obtain ⟨j⟩ := nonempty_chartRestriction_map_iso n
  have h₁ : schemeInverse (testHom b) ⋙ schemeInverse (testHom π) =
      schemeInverse (testHom (W.p.map n)) ⋙ schemeInverse (testHom l) := by
    rw [← schemeInverse_comp, ← schemeInverse_comp, ← testHom_comp, ← testHom_comp, hb]
  rw [h₁, testHom_comp, schemeInverse_comp]
  exact ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (i ≪≫ j.symm)
    (schemeInverse (testHom l)) ≪≫ Functor.associator _ _ _⟩

/-- A crystal that is given by `F` along a closed subscheme is a multiple of `F` on a chart of
both. -/
theorem exists_isMultiple_of_isMultipleBy
    (h : IsMultipleBy (colourPullback ((schemeDeRham k).map (testHom ρ)))
      (fun r => (toSheafColours _).map
        ((schemeInverse (lift (testHom ρ ≫ testHom q) (testHom σ))).map (δ r)))
      (fun r => (toSheafColours _).map ((chartRestriction w).map (α r))))
    (hφ : φ ≫ π = q ≫ ρ ≫ W.p.map m ≫ l) (ha : a ≫ π = σ ≫ W.p.map m ≫ l)
    (hb : b ≫ π = W.p.map n ≫ l) :
    ∃ N : SchemeCrystals (testScheme B), IsMultiple
      ((schemeInverse (testHom (ρ ≫ W.p.map m ≫ l))).obj N)
      (((schemeInverse (testHom π)).mapEndAlgHom _).comp
        (((affineInverse b.hom).mapEndAlgHom _).comp
          (((affineRestriction w₁).mapEndAlgHom F).comp α)))
      (((schemeInverse (testHom π)).mapEndAlgHom _).comp
        (((schemeInverse (lift (testHom φ) (testHom a))).mapEndAlgHom G).comp δ)) := by
  obtain ⟨E⟩ := nonempty_affineRestriction_comp_iso (m := m) (n := n) hb
  let i := testHom (W.p.map m ≫ l)
  have hG : schemeInverse (lift (testHom ρ ≫ testHom q) (testHom σ)) ⋙ schemeInverse i =
      schemeInverse (lift (testHom φ) (testHom a)) ⋙ schemeInverse (testHom π) := by
    rw [← schemeInverse_comp, ← schemeInverse_comp]
    refine congrArg schemeInverse (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp only [Category.assoc, lift_fst, ← testHom_comp, i, hφ]
    · simp only [Category.assoc, lift_snd, ← testHom_comp, i, ha]
  have hK : schemeInverse (testHom ρ) ⋙ schemeInverse i =
      schemeInverse (testHom (ρ ≫ W.p.map m ≫ l)) := by
    rw [← schemeInverse_comp, ← testHom_comp]
  obtain ⟨N, h₁⟩ := IsMultipleBy.exists_isMultiple
    (α := ((affineRestriction w).mapEndAlgHom F).comp α)
    (β := ((schemeInverse (lift (testHom ρ ≫ testHom q) (testHom σ))).mapEndAlgHom G).comp δ) h
  refine ⟨N, (((h₁.pullback ((schemeDeRham k).map i)).of_iso_left ((eqToIso hK).app N)).of_iso
    (E.app F) fun r => ?_).of_iso_right ((eqToIso hG).symm.app G) fun r => ?_⟩
  · rw [Iso.app_hom]
    exact E.hom.naturality (α r)
  · rw [Iso.app_hom]
    exact (eqToIso hG).symm.hom.naturality (δ r)

/-- **A crystal that is given by `F` along a closed subscheme** is a multiple of `F` on a chart of
the ambient scheme. -/
theorem exists_isMultiple_chart [Algebra.FiniteType k P] [Algebra.FiniteType k D]
    (hq : Function.Surjective q.hom) (hπ : Function.Surjective π.hom)
    (hker : RingHom.ker π.hom.toRingHom = (RingHom.ker q.hom.toRingHom).map φ.hom.toRingHom)
    (hG : vanishesOff (testScheme P ⊗ testScheme R) (Set.range (testHom q ▷ testScheme R).left) G)
    (h : IsMultipleBy (colourPullback ((schemeDeRham k).map (testHom ρ)))
      (fun r => (toSheafColours _).map
        ((schemeInverse (lift (testHom ρ ≫ testHom q) (testHom σ))).map (δ r)))
      (fun r => (toSheafColours _).map ((chartRestriction w).map (α r))))
    (hφ : φ ≫ π = q ≫ ρ ≫ W.p.map m ≫ l) (ha : a ≫ π = σ ≫ W.p.map m ≫ l)
    (hb : b ≫ π = W.p.map n ≫ l) :
    ∃ N : SchemeCrystals (testScheme P), IsMultiple ((schemeInverse (testHom φ)).obj N)
      (((affineInverse b.hom).mapEndAlgHom _).comp (((affineRestriction w₁).mapEndAlgHom F).comp α))
      (((schemeInverse (lift (testHom φ) (testHom a))).mapEndAlgHom G).comp δ) := by
  obtain ⟨N, hN⟩ := exists_isMultiple_of_isMultipleBy h hφ ha hb
  have h₁ : IsClosedImmersion (testHom π).left := IsClosedImmersion.spec_of_surjective _ hπ
  have h₂ : IsClosedImmersion (testHom q).left := IsClosedImmersion.spec_of_surjective _ hq
  have hr : (testHom φ).left ⁻¹' Set.range (testHom q).left ⊆ Set.range (testHom π).left :=
    (preimage_range_comap hq hπ hker).subset
  refine exists_isMultiple_of_restriction (i := testHom π) (f := testHom φ)
    (f' := testHom (ρ ≫ W.p.map m ≫ l)) (j := testHom q) ?_ hr
      (isSeparatedFiniteType_of_finiteType D) (isSeparatedFiniteType_of_finiteType P) ?_ hN
  · rw [← testHom_comp, ← testHom_comp, hφ]
  · refine vanishesOff_mono ?_ (vanishesOff_inverseImage (lift (testHom φ) (testHom a)) hG)
    rintro x ⟨y, hy⟩
    refine hr ⟨(fst (testScheme B) (testScheme R)).left y, ?_⟩
    have h₃ : (fst (testScheme P) (testScheme R)).left ((testHom q ▷ testScheme R).left y) =
        (testHom q).left ((fst (testScheme B) (testScheme R)).left y) :=
      congrArg (fun f : testScheme B ⊗ testScheme R ⟶ testScheme P => f.left y)
        (whiskerRight_fst (testHom q) (testScheme R))
    have h₄ : (fst (testScheme P) (testScheme R)).left ((lift (testHom φ) (testHom a)).left x) =
        (testHom φ).left x :=
      congrArg (fun f : testScheme D ⟶ testScheme P => f.left x) (lift_fst _ _)
    exact h₃.symm.trans ((congrArg _ hy).trans h₄)

end SatakeTheory.MainEquivalence

end
