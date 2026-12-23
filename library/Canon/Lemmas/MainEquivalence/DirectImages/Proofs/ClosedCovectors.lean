import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.AffineFactors
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.LocalCharts
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.SectionCovectors
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.SmoothTransport
import Canon.Lemmas.MainEquivalence.DirectImages.SmoothProducts
import Canon.Lemmas.MainEquivalence.SmoothLifts.ZeroSections

/-!
# Covectors of crystals on smooth closed subschemes

Let `Spec B` be a smooth closed subscheme of a smooth affine scheme `Spec P`, and `G` a crystal on
`Spec P × Z` that vanishes off `Spec B × Z`. A covector of `Z` whose pullback belongs to the
restriction of `G` to `Spec B × Z` at a point belongs to `G` there, too.

Near each point, up to smooth maps, the subscheme is a section of a product with a covector factor.
For sections the projection of the product sees isolated covectors.

## Main results

* `SatakeTheory.MainEquivalence.exists_section_correspondence`: smooth subschemes are sections.
* `SatakeTheory.MainEquivalence.mem_characteristicPoints_of_closed`: covectors.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.ClassicalPrestack
  MonoidalCategory CartesianMonoidalCategory LanglandsTheory Opposite
open LanglandsStatement (testScheme testHom)
open SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k]

/-- Points of a closed subscheme of an affine scheme. -/
theorem mem_range_testHom_of_ker_le {D B : CommAlgCat.{u} k} {π : D ⟶ B}
    (hπ : Function.Surjective π.hom) {x : PrimeSpectrum D} (h : RingHom.ker π.hom ≤ x.asIdeal) :
    x ∈ Set.range (testHom π).left :=
  (range_comap_of_surjective _ π.hom.toRingHom hπ).ge h

variable [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **Smooth subschemes are sections**: near a point, a smooth closed subscheme of a smooth affine
scheme is the same as a section of the product with a covector factor, up to smooth maps. -/
theorem exists_section_correspondence {P B K : CommAlgCat.{u} k} [Algebra.Smooth k P]
    [Algebra.Smooth k B] {q : P ⟶ B} (hq : Function.Surjective q.hom) (hK : IsField K) (v : B ⟶ K) :
    ∃ (Q : Over (Spec (CommRingCat.of k))) (s : testScheme B ⟶ Q ⊗ testScheme B)
      (D D' : CommAlgCat.{u} k) (a : testScheme D ⟶ testScheme P)
      (b : testScheme D ⟶ Q ⊗ testScheme B) (j : testScheme D' ⟶ testScheme D)
      (m : testScheme D' ⟶ testScheme B) (v' : testScheme K ⟶ testScheme D'),
      IsCovectorFactor Q.hom ∧ s ≫ snd _ _ = 𝟙 _ ∧ IsClosedImmersion j.left ∧ Smooth a.left ∧
        Smooth b.left ∧ j ≫ a = m ≫ testHom q ∧ m ≫ s = j ≫ b ∧
          a.left ⁻¹' Set.range (testHom q).left ⊆ Set.range j.left ∧
            b.left ⁻¹' Set.range s.left ⊆ Set.range j.left ∧ v' ≫ m = testHom v := by
  obtain ⟨d, D, B', α, β, π, m, v', hα, hβ, hπ, h₁, h₂, h₃, h₄, h₅⟩ :=
    isZeroSectionNear (v := v.hom) hK hq
  obtain ⟨Q, j, hQ, hj⟩ := exists_isOpenImmersion_affineSpace k d
  let ε : MvPolynomial (Fin d) B →ₐ[k] B :=
    { MvPolynomial.constantCoeff with commutes' := fun a => MvPolynomial.constantCoeff_C _ _ }
  let κ : MvPolynomial (Fin d) k →ₐ[k] MvPolynomial (Fin d) B :=
    MvPolynomial.mapAlgHom (Algebra.ofId k B)
  let l : B →ₐ[k] MvPolynomial (Fin d) B := IsScalarTower.toAlgHom k B _
  let τ₁ : CommAlgCat.of k (MvPolynomial (Fin d) k) ⟶ D := CommAlgCat.ofHom (β.comp κ)
  let τ₂ : B ⟶ D := CommAlgCat.ofHom (β.comp l)
  let o : CommAlgCat.of k (MvPolynomial (Fin d) k) ⟶ B := CommAlgCat.ofHom (ε.comp κ)
  have hcomp {R₁ R₂ R₃ : CommAlgCat.{u} k} (f : R₁ ⟶ R₂) (g : R₂ ⟶ R₃) :
      testHom g ≫ testHom f = testHom (f ≫ g) := ((algSpec (CommRingCat.of k)).map_comp _ _).symm
  refine ⟨Q, lift (testHom o ≫ j) (𝟙 _), D, B', testHom (CommAlgCat.ofHom α),
    lift (testHom τ₁ ≫ j) (testHom τ₂), testHom (CommAlgCat.ofHom π),
    testHom (CommAlgCat.ofHom m), testHom (CommAlgCat.ofHom v'), hQ, lift_snd _ _, ?_,
    HasRingHomProperty.Spec_iff.2 hα, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom π.toRingHom) hπ
  · have h₁ : lift (testHom τ₁ ≫ j) (testHom τ₂) =
        lift (testHom τ₁) (testHom τ₂) ≫ j ▷ testScheme B := (lift_whiskerRight _ _ _).symm
    have h₂ : Smooth (lift (testHom τ₁) (testHom τ₂)).left :=
      smooth_lift_testHom (smooth_productMap_mvPolynomial hβ)
    have h₃ : IsOpenImmersion (j ▷ testScheme B).left := prop_whiskerRight @IsOpenImmersion _ hj
    rw [h₁, Over.comp_left]
    infer_instance
  · rw [hcomp, hcomp]
    exact congrArg testHom (CommAlgCat.hom_ext (AlgHom.ext h₃))
  · rw [comp_lift, comp_lift, ← Category.assoc, ← Category.assoc, hcomp, hcomp, hcomp,
      Category.comp_id]
    have h₆ : o ≫ CommAlgCat.ofHom m = τ₁ ≫ CommAlgCat.ofHom π :=
      CommAlgCat.hom_ext (AlgHom.ext fun p => (h₄ (κ p)).symm)
    have h₇ : CommAlgCat.ofHom m = τ₂ ≫ CommAlgCat.ofHom π := CommAlgCat.hom_ext (AlgHom.ext
      fun p => ((h₄ (l p)).trans (congrArg m (MvPolynomial.constantCoeff_C _ p))).symm)
    rw [← h₆, ← h₇]
  · rintro x ⟨y, hy⟩
    refine mem_range_testHom_of_ker_le hπ (x := x) (h₁.le.trans (Ideal.map_le_iff_le_comap.2 ?_))
    intro p hp
    have h₆ : PrimeSpectrum.comap q.hom.toRingHom y = PrimeSpectrum.comap α.toRingHom x := hy
    have h₇ : p ∈ (PrimeSpectrum.comap q.hom.toRingHom y).asIdeal :=
      (congrArg (· ∈ y.asIdeal) hp).mpr y.asIdeal.zero_mem
    rw [h₆] at h₇
    exact h₇
  · rintro x ⟨y, hy⟩
    refine mem_range_testHom_of_ker_le hπ (x := x) (h₂.le.trans (Ideal.map_le_iff_le_comap.2 ?_))
    rw [MvPolynomial.ker_constantCoeff, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have h₆ : j.left ((testHom o).left y) = j.left ((testHom τ₁).left x) :=
      (congrArg (fun f : _ ⟶ Q => f.left y) (lift_fst (testHom o ≫ j) (𝟙 _))).symm.trans
        ((congrArg (fst Q _).left hy).trans
          (congrArg (fun f : _ ⟶ Q => f.left x) (lift_fst (testHom τ₁ ≫ j) (testHom τ₂))))
    have h₇ : PrimeSpectrum.comap o.hom.toRingHom y = PrimeSpectrum.comap τ₁.hom.toRingHom x :=
      j.left.isOpenEmbedding.injective h₆
    have h₈ : o.hom (MvPolynomial.X i) = 0 := (congrArg MvPolynomial.constantCoeff
      (MvPolynomial.map_X (algebraMap k B) i)).trans (MvPolynomial.constantCoeff_X _ i)
    have h₉ : MvPolynomial.X i ∈ (PrimeSpectrum.comap o.hom.toRingHom y).asIdeal :=
      (congrArg (· ∈ y.asIdeal) h₈).mpr y.asIdeal.zero_mem
    rw [h₇] at h₉
    exact (congrArg (β · ∈ x.asIdeal) (MvPolynomial.map_X (algebraMap k B) i)).mp h₉
  · rw [hcomp]
    exact congrArg testHom (CommAlgCat.hom_ext (AlgHom.ext h₅))

variable {A : Type u} [CommRing A] [Algebra k A] [IsNoetherianRing A] {P B : CommAlgCat.{u} k}
  [Algebra.Smooth k P] [Algebra.Smooth k B] {q : P ⟶ B} (hq : Function.Surjective q.hom)
  {Z : Over (Spec (CommRingCat.of k))} [Smooth Z.hom] (hZ : IsSeparatedFiniteType Z)
  {G : SchemeCrystals (testScheme P ⊗ Z)} {δ : A →ₐ[k] End G}
  (hG : vanishesOff (testScheme P ⊗ Z) (Set.range (testHom q ▷ Z).left) G)
  {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K] {χ : A →ₐ[k] CommAlgCat.of k K}
  {z : ((Scheme.schemePoints (.of k)).obj Z).obj (.of k K)} {θ : FunctorCovector z}
  {y : testScheme (.of k K) ⟶ testScheme B ⊗ Z}

include hq hZ hG

/-- **Covectors of crystals on a smooth closed subscheme** that vanish along it. -/
theorem mem_characteristicPoints_of_closed
    (h : y ∈ characteristicPoints ((Scheme.schemePoints (.of k)).map (snd (testScheme B) Z))
      (((schemeInverse (testHom q ▷ Z)).mapEndAlgHom G).comp δ) χ θ) :
    (y ≫ testHom q ▷ Z : testScheme (.of k K) ⟶ testScheme P ⊗ Z) ∈
      characteristicPoints ((Scheme.schemePoints (.of k)).map (snd (testScheme P) Z)) δ χ θ := by
  have := (algSpec.fullyFaithful (R := CommRingCat.of k)).full
  have hK : IsField (CommAlgCat.of k K) := Field.toIsField K
  obtain ⟨v, hv⟩ := (algSpec (CommRingCat.of k)).map_surjective (y ≫ fst _ _)
  obtain ⟨Q, s, D, D', a, b, j, m, v', hQ, hs, hj, ha, hb, h₁, h₂, h₃, h₄, hv'⟩ :=
    exists_section_correspondence hq hK v.unop
  let V := testScheme B
  let E := Q ⊗ V
  have := hQ.1
  have : Smooth Q.hom := hQ.2.1
  have : IsSeparated Z.hom := hZ.1
  have hV : Smooth V.hom := smooth_testScheme B
  have hP : Smooth (testScheme P).hom := smooth_testScheme P
  have hD : Smooth (testScheme D).hom := by
    rw [← Over.w a]
    infer_instance
  have hV' := isSeparatedFiniteType_testScheme B
  have hVZ := isSeparatedFiniteType_tensor hV' hZ
  have : IsProper (snd Q V).left := inferInstanceAs (IsProper (Limits.pullback.snd Q.hom V.hom))
  have hE : IsSeparatedFiniteType E := .of_isProper (snd Q V) hV'
  have hEZ := isSeparatedFiniteType_tensor hE hZ
  have : IsSeparated (E ⊗ Z).hom := hEZ.1
  have hPZ := isSeparatedFiniteType_tensor (isSeparatedFiniteType_testScheme P) hZ
  have : IsSeparated (testScheme P ⊗ Z).hom := hPZ.1
  have : Smooth E.hom := smooth_tensor Q V
  have : Smooth (E ⊗ Z).hom := smooth_tensor E Z
  have : Smooth (testScheme P ⊗ Z).hom := smooth_tensor (testScheme P) Z
  have hs' : IsClosedImmersion s.left := by
    have : IsClosedImmersion (s.left ≫ (snd Q V).left) := by
      rw [← Over.comp_left, hs]
      exact inferInstanceAs (IsClosedImmersion (𝟙 V.left))
    exact .of_comp s.left (snd Q V).left
  have : IsClosedImmersion (s ▷ Z).left := prop_whiskerRight @IsClosedImmersion Z hs'
  obtain ⟨N, β, e, he, hN, hu⟩ := exists_closedExtension (s ▷ Z) hEZ
    (((schemeInverse (testHom q ▷ Z)).mapEndAlgHom G).comp δ)
  have hp : SeesIsolatedCovectors ((Scheme.schemePoints (.of k)).map (snd Q V ▷ Z)) := by
    have hQ' : IsSeparatedFiniteType (Q ⊗ V ⊗ Z) :=
      have : IsProper (snd Q (V ⊗ Z)).left :=
        inferInstanceAs (IsProper (Limits.pullback.snd Q.hom (V ⊗ Z).hom))
      .of_isProper (snd Q (V ⊗ Z)) hVZ
    have := hQ'.1
    have : Smooth (V ⊗ Z).hom := smooth_tensor V Z
    have : Smooth (Q ⊗ V ⊗ Z).hom := smooth_tensor Q (V ⊗ Z)
    have h : snd Q V ▷ Z = (α_ Q V Z).hom ≫ snd Q (V ⊗ Z) := by ext1 <;> simp
    rw [h, Functor.map_comp]
    exact (SeesIsolatedCovectors.of_isIso _).comp (seesIsolatedCovectors_snd hQ hVZ)
      (exists_schemeImage _ hQ')
  have hp' : IsProper (snd Q V ▷ Z).left := prop_whiskerRight @IsProper Z inferInstance
  have h₅ := mem_characteristicPoints_of_section (p := snd Q V ▷ Z) (s := s ▷ Z)
    (by rw [← comp_whiskerRight, hs, id_whiskerRight]) hp hN hu he
      (exists_schemeImage _ hVZ N) h.2
  have h₆ := (mem_characteristicPoints_comp_iff ((Scheme.schemePoints (.of k)).map (snd Q V ▷ Z))
    ((Scheme.schemePoints (.of k)).map (snd V Z))).2 ⟨y, h.1, h₅⟩
  rw [← Functor.map_comp, whiskerRight_snd] at h₆
  let x : testScheme (.of k K) ⟶ testScheme D ⊗ Z := lift (v' ≫ j) (y ≫ snd _ _)
  have hb' : x ≫ b ▷ Z = y ≫ s ▷ Z := by
    have h₇ : v' ≫ j ≫ b = y ≫ fst _ _ ≫ s := by
      rw [← h₂, reassoc_of% hv', ← Category.assoc, ← hv]
      rfl
    ext1 <;> simp [x, h₇]
  have ha' : x ≫ a ▷ Z = y ≫ testHom q ▷ Z := by
    have h₇ : v' ≫ j ≫ a = y ≫ fst _ _ ≫ testHom q := by
      rw [h₁, reassoc_of% hv', ← Category.assoc, ← hv]
      rfl
    ext1 <;> simp [x, h₇]
  have h₇ : ((Scheme.schemePoints (.of k)).map (a ▷ Z)).app (.of k K) x ∈
      characteristicPoints ((Scheme.schemePoints (.of k)).map (snd (testScheme P) Z)) δ χ θ := by
    refine mem_characteristicPoints_transport hK h₁ h₂ h₃ h₄ hG hN e he
      (isSeparatedFiniteType_tensor (isSeparatedFiniteType_testScheme D) hZ) ?_
    change (x ≫ b ▷ Z : testScheme (.of k K) ⟶ E ⊗ Z) ∈ _
    rw [hb']
    exact h₆
  exact ha' ▸ h₇

end SatakeTheory.MainEquivalence

end
