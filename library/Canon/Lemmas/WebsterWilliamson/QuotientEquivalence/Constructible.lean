import Canon.Lemmas.WebsterWilliamson.Approximation.ConstructibleDescent
import Canon.Lemmas.WebsterWilliamson.Approximation.SpaceConstructible
import Canon.Lemmas.WebsterWilliamson.GaloisDescent.LocallyConstant
import Canon.Lemmas.WebsterWilliamson.QuotientEquivalence.Systems

/-!
# Constructible complexes on locally equivalent quotient stacks

A map of quotient stacks that is an equivalence after sheafification gives an equivalence of the
triangulated categories of constructible complexes.

## Main results

* `WebsterWilliamson.QuotientStack.Map.IsLocalEquivalence.inverseImage_constructibleComplex`: the
  constructible complexes are those with a constructible inverse image.
* `WebsterWilliamson.QuotientStack.Map.IsLocalEquivalence.isEquivalence_latticeInverseImage`: the
  inverse image is an equivalence of the categories of constructible complexes.
-/

open CategoryTheory DerivedCategory Supplements.WebsterWilliamson Opposite
  FurtherNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open SchemeSite in
/-- The sections of a sheaf are compatible with the inverse image under a map, if they are so étale
locally. -/
theorem IsSchemeSite.isInverseImageOnSections_of_cover {C : Type 1} [Category.{0} C]
    {J : GrothendieckTopology C} {Sp : C ⥤ TopCat.{0}} {W : MorphismProperty C}
    (hC : IsSchemeSite J Sp W) {R : Type} [CommRing R] {K : Cᵒᵖ ⥤ ModuleCat.{0} R} {p q : C}
    {f : p ⟶ q} (h : ∀ T : Sp.obj p, ∃ (p' q' : C) (a : p' ⟶ p) (b : q' ⟶ q) (g : p' ⟶ q'), W a ∧
      W b ∧ T ∈ Set.range (Sp.map a) ∧ a ≫ f = g ≫ b ∧ IsInverseImageOnSections Sp W K g) :
    IsInverseImageOnSections Sp W K f := by
  intro T
  obtain ⟨p₁, q₁, a, b, g, ha, hb, ⟨T, rfl⟩, e, hg⟩ := h T
  refine ⟨fun t ↦ ?_, fun s hs ↦ ?_⟩
  · obtain ⟨p₂, q₂, a₂, b₂, g₂, s, ha₂, hb₂, ⟨T, rfl⟩, e₂, hs⟩ := (hg T).1 (K.map a.op t)
    exact ⟨p₂, q₂, a₂ ≫ a, b₂ ≫ b, g₂, s, hC.comp_mem ha₂ ha, hC.comp_mem hb₂ hb, ⟨T, by simp⟩,
      by rw [Category.assoc, e, reassoc_of% e₂], by simpa using hs⟩
  · have h₁ := hC.vanishesAt_map a hs
    rw [← Functor.map_comp_apply, ← op_comp, e, op_comp, Functor.map_comp_apply] at h₁
    have h₂ := hC.vanishesAt_of_map hb ((hg T).2 _ h₁)
    rwa [← Functor.map_comp_apply, ← e, Functor.map_comp_apply] at h₂

/-- Let `B` be a noetherian algebra over `A`, and let a point of the spectrum of `A` be the image of
a point of the spectrum of `B`. Then the inverse image of the closure of the point is, near some
point over it, the closure of that point. -/
theorem exists_isOpen_preimage_closure {A B : Type} [CommRing A] [CommRing B] [IsNoetherianRing B]
    (f : A →+* B) (y : PrimeSpectrum B) : ∃ (P : PrimeSpectrum B) (U : Set (PrimeSpectrum B)),
      IsOpen U ∧ P ∈ U ∧ P.comap f = y.comap f ∧
        ∀ T ∈ U, T.comap f ∈ closure {y.comap f} → T ∈ closure {P} := by
  let I : Ideal B := (y.comap f).asIdeal.map f
  obtain ⟨J, hJ, hJ'⟩ := Ideal.exists_minimalPrimes_le (Ideal.map_comap_le : I ≤ y.asIdeal)
  let P : PrimeSpectrum B := ⟨J, hJ.1.1⟩
  refine ⟨P, ⋂ J' ∈ I.minimalPrimes \ {J}, (PrimeSpectrum.zeroLocus J')ᶜ,
    (Ideal.finite_minimalPrimes_of_isNoetherianRing B I).sdiff.isOpen_biInter fun J' _ ↦
      (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl, Set.mem_iInter₂.2 fun J' hJ' h ↦ ?_,
        PrimeSpectrum.ext <|
          (Ideal.comap_mono hJ').antisymm (Ideal.le_comap_map.trans (Ideal.comap_mono hJ.1.2)),
            fun T hT hT' ↦ ?_⟩
  · exact hJ'.2 ((hJ.2 hJ'.1.1 h).antisymm h).symm
  · obtain ⟨J', hJ₁, hJ₂⟩ := Ideal.exists_minimalPrimes_le
      (Ideal.map_le_iff_le_comap.2 ((PrimeSpectrum.le_iff_mem_closure _ _).2 hT') : I ≤ T.asIdeal)
    obtain rfl : J' = J := by_contra fun h ↦ Set.mem_iInter₂.1 hT J' ⟨hJ₁, h⟩ hJ₂
    exact (PrimeSpectrum.le_iff_mem_closure P T).1 hJ₂

namespace QuotientStack

open LisseEtale Weil

variable {k : Type} [Field k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]

section

variable [Algebra.IsSeparable k F] {R : Type} [CommRing R]
  {K : Sheaf (lisseEtaleTopology T F) (ModuleCat.{0} R)}

/-- If étale locally a sheaf is locally constant on a nonempty open subset of every irreducible
closed subset, then it is so. -/
theorem exists_isLocallyConstantOn_of_cover
    (hK : ∀ {p q : LisseEtale T F} (f : p ⟶ q), Weil.IsInverseImage K f) {p : LisseEtale T F}
    (h : ∀ P : PrimeSpectrum p.ring, ∃ (r : LisseEtale T F) (a : r ⟶ p), IsEtale a ∧
      P ∈ Set.range (PrimeSpectrum.comap a.algHom.toRingHom) ∧
        ∀ Z : Set (PrimeSpectrum r.ring), IsClosed Z → IsIrreducible Z →
          ∃ U, IsOpen U ∧ (Z ∩ U).Nonempty ∧ Weil.IsLocallyConstantOn K (Z ∩ U))
    {Z : Set (PrimeSpectrum p.ring)} (hZ : IsClosed Z) (hZ' : IsIrreducible Z) :
    ∃ U, IsOpen U ∧ (Z ∩ U).Nonempty ∧ Weil.IsLocallyConstantOn K (Z ∩ U) := by
  obtain ⟨x, rfl⟩ := QuasiSober.sober hZ' hZ
  obtain ⟨r, a, ha, ⟨y, rfl⟩, h⟩ := h x
  have : IsNoetherianRing r.ring := by
    let : Algebra F r.ring := r.structureMap.toRingHom.toAlgebra
    have : Algebra.FiniteType F r.ring := r.finiteType
    exact Algebra.FiniteType.isNoetherianRing F r.ring
  obtain ⟨P, U, hU, hPU, hP, h'⟩ := exists_isOpen_preimage_closure a.algHom.toRingHom y
  obtain ⟨V, hV, ⟨Q, hQ, hQV⟩, hV'⟩ := h _ isClosed_closure isIrreducible_singleton.closure
  have hPV : P ∈ V := (specializes_iff_mem_closure.2 hQ).mem_open hV hQV
  obtain ⟨r', b, hb, ⟨P, rfl⟩, hbU⟩ := exists_isEtale_range_subset (hU.inter hV) ⟨hPU, hPV⟩
  refine ⟨Set.range (PrimeSpectrum.comap (b ≫ a).algHom.toRingHom),
    (isOpenMap_spectrumMap (hb.comp ha)).isOpen_range, ⟨_, subset_closure hP, P, rfl⟩, ?_⟩
  refine (isSchemeSite T F).isLocallyConstantOn_inter_range (hb.comp ha)
    (((isSchemeSite T F).isLocallyConstantOn_preimage hK b hV').mono fun Q hQ ↦ ?_)
  exact ⟨h' _ (hbU ⟨Q, rfl⟩).1 hQ, (hbU ⟨Q, rfl⟩).2⟩

end

namespace Map.IsLocalEquivalence

variable {φ : Map S T} (hφ : φ.IsLocalEquivalence)
include hφ

section

variable [Algebra.IsSeparable k F]

/-- Étale locally, every scheme over the target of a local equivalence lies over the source. -/
theorem exists_isEtale (q : LisseEtale T F) (P : PrimeSpectrum q.ring) :
    ∃ (p : LisseEtale S F) (b : (lisseMap F hφ.isSmooth).obj p ⟶ q), IsEtale b ∧
      P ∈ Set.range (PrimeSpectrum.comap b.algHom.toRingHom) := by
  obtain ⟨B, _, _, _, _, x, h, hB, hP, hx⟩ := hφ.exists_etale q.point P
  let i := IsScalarTower.toAlgHom k q.ring B
  have hi : i.toRingHom.Etale := RingHom.etale_algebraMap.2 hB
  have hx' : QuotientStack.IsSmooth (φ.onPoints x) := by
    rw [← inv_smul_eq_iff.2 hx.symm]
    exact (q.isSmooth.mapPoint i hi.formallyEtale).smul _
  exact ⟨⟨⟨.of k B, i.comp q.structureMap, x⟩,
    .comp (RingHom.finiteType_algebraMap.2 inferInstance) q.finiteType,
      hφ.isSmooth_of_onPoints hx'⟩, .mk i rfl h hx, hi, hP⟩

/-- A map over the target of a local equivalence between schemes over the source is a map over the
source. -/
theorem exists_lisseMap_map {p q : LisseEtale S F}
    (f : (lisseMap F hφ.isSmooth).obj p ⟶ (lisseMap F hφ.isSmooth).obj q) :
    ∃ f' : p ⟶ q, (lisseMap F hφ.isSmooth).map f' = f := by
  let a : q.ring →ₐ[k] p.ring := f.algHom
  obtain ⟨g, ⟨hg, hg'⟩, -⟩ := hφ.existsUnique p.point (mapPoint a q.point) f.translation
    (f.translation_smul.trans (φ.onPoints_mapPoint ..).symm)
  exact ⟨.mk a f.comp_structureMap g hg, Hom.ext rfl hg'⟩

/-- A sheaf is constructible, if its inverse image under a local equivalence is. -/
theorem constructibleSheaf_of_inverseImage [IsAlgClosure k F] {R : Type} [CommRing R]
    {K : Sheaf (lisseEtaleTopology T F) (ModuleCat.{0} R)}
    (h : constructibleSheaf S F R ((sheafInverseImage F hφ.isSmooth R).obj K)) :
    constructibleSheaf T F R K := by
  rw [constructibleSheaf_iff] at h ⊢
  have hρ := isEtaleFibration_lisseMap (F := F) hφ.isSmooth
  have hT := isSchemeSite T F
  have hK {p q : LisseEtale T F} (f : p ⟶ q) : Weil.IsInverseImage K f := by
    refine isInverseImage_of_sections (fun {p q} f ↦ ?_) f
    refine hT.isInverseImageOnSections_of_cover fun P ↦ ?_
    obtain ⟨q', b, hb, Q, hQ⟩ := hφ.exists_isEtale q (P.comap f.algHom.toRingHom)
    obtain ⟨s, a, g, P, ha, e, rfl, -⟩ := hb.exists_pullback P Q hQ.symm
    obtain ⟨p', c, hc, P, rfl⟩ := hφ.exists_isEtale s P
    obtain ⟨g', hg'⟩ := hφ.exists_lisseMap_map (c ≫ g)
    exact ⟨_, _, c ≫ a, b, _, hc.comp ha, hb, ⟨P, rfl⟩, by rw [hg', Category.assoc, e,
      Category.assoc], hρ.isInverseImageOnSections_map (h.2 g').sections⟩
  refine ⟨fun p Z hZ hZ' ↦ exists_isLocallyConstantOn_of_cover hK (fun P ↦ ?_) hZ hZ', hK⟩
  obtain ⟨r, a, ha, hP⟩ := hφ.exists_isEtale p P
  exact ⟨_, a, ha, hP, fun Z hZ hZ' ↦ (h.1 r Z hZ hZ').imp fun U hU ↦
    ⟨hU.1, hU.2.1, (hρ.isLocallyConstantOn_iff hT).1 hU.2.2⟩⟩

end

variable [Fintype k] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [S.IsAlgebraic] [T.IsAlgebraic]
  [NeZero (ℓ : k)] [FiniteDimensional ℚ_[ℓ] E]

/-- A complex is constructible if and only if its inverse image under a local equivalence is. -/
theorem inverseImage_constructibleComplex :
    (Adic.constructibleComplex S F E).inverseImage
      (adicInverseImage F hφ.isSmooth E).mapDerivedPlus = Adic.constructibleComplex T F E := by
  have := hφ.isEquivalence_adicInverseImage F E
  ext K
  exact ⟨fun h ↦ constructibleComplex_of_inverseImage hφ.isSmooth (fun j m ↦
    hφ.constructibleSheaf_of_inverseImage (ObjectProperty.prop_of_iso (constructibleModule S F E)
      (((adicInverseImage F hφ.isSmooth E).mapDerivedPlusHomologyIso j).app K)
        ((Supplements.ModuleSystem.triangEnvelope_iff.1 h).1 j) m)) h,
          fun h ↦ constructibleComplex_inverseImage hφ.isSmooth ⟨K, h⟩⟩

/-- The inverse image under a local equivalence is an equivalence of the triangulated categories of
constructible complexes. -/
theorem isEquivalence_latticeInverseImage :
    (latticeInverseImage F hφ.isSmooth E).IsEquivalence :=
  have := hφ.isEquivalence_adicInverseImage F E
  _root_.WebsterWilliamson.ObjectProperty.isEquivalence_lift
    (adicInverseImage F hφ.isSmooth E).mapDerivedPlus hφ.inverseImage_constructibleComplex _

/-- The inverse image under a local equivalence is an equivalence of the triangulated categories of
constructible complexes with coefficients in the algebraic closure of the `ℓ`-adic numbers. -/
theorem isEquivalence_complexInverseImage :
    (complexInverseImage F hφ.isSmooth E).IsEquivalence :=
  have := hφ.isEquivalence_latticeInverseImage (F := F) (E := E)
  inferInstanceAs (ScalarExtension.mapKaroubi _ _ _).IsEquivalence

end Map.IsLocalEquivalence

end QuotientStack

end WebsterWilliamson
