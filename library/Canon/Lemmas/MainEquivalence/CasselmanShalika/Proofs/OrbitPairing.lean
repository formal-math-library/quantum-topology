import Canon.Lemmas.MainEquivalence.CasselmanShalika.OrbitLevels
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.EquivariantSupport
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.OrbitUnits
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.PointProducts
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.SeparatedImages
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.TranslatedOrbits
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.WhittakerEquivariance
import Canon.Lemmas.MainEquivalence.Torsors.CocycleNumber

/-!
# The pairing of equivariant crystals

The product of two crystals that are equivariant against inverse characters is constant on the
orbits of the translations.  So its cohomology is built from the products of their values at the
dominant translations.

## Main results

* `SatakeTheory.MainEquivalence.isFilteredBy_orbitDegrees`: this statement.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry DerivedGeometry LanglandsTheory
  LanglandsSpectral HopfAlgebra SatakeTheory.OneLabel
open DerivedGeometry.ClassicalPrestack (affineLine deRhamMap toFinal)
open LanglandsTheory.Kashiwara (avoiding)
open Multiplicative (ofAdd)
open scoped Pointwise

namespace SatakeTheory.MainEquivalence

/-- Translates of all degrees. -/
theorem IsFilteredBy.preimage_sub {T : Set ℤ} {J : Type*} {P : J → Set ℤ} (h : IsFilteredBy T P)
    (c : ℤ) : IsFilteredBy {n | n - c ∈ T} fun j => {n | n - c ∈ P j} where
  exists_mem n hn := h.exists_mem (n - c) hn
  mem_or j n hn := (h.mem_or j (n - c) hn).imp_right fun ⟨i, hi, hn⟩ => ⟨i, hi,
    hn.imp (fun hn => by rwa [sub_right_comm] at hn) fun hn => by rwa [sub_add_eq_add_sub] at hn⟩

section Products

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] {ι : Type u}
  {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {b : D.P.Base}
  {m : ι → ℤ} {e e' : sheafColours (affineLine k).deRham}
  {W W' : sheafColours (framedChains k H 1).deRham}

/-- **The product of equivariant crystals** against inverse characters is constant on the orbits. -/
theorem IsEquivariantCrystal.nonempty_tensor_iso (he : IsCharacterSheaf e)
    (he' : IsCharacterSheaf e') (hW : IsEquivariantCrystal D b m e W)
    (hW' : IsEquivariantCrystal D b m e' W') (hee' : Nonempty (e ⊗ e' ≅ 𝟙_ _))
    (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i) (ν : Y) :
    Nonempty ((colourPullback (deRhamMap (orbitPoint D b m ν))).obj (W ⊗ W') ≅
      (colourPullback (deRhamMap (toFinal _))).obj
        (loopValue W (D.tpow (ofAdd ν)) ⊗ loopValue W' (D.tpow (ofAdd ν)))) := by
  obtain ⟨i⟩ := hW.nonempty_orbitPoint_iso he hlpos ν
  obtain ⟨i'⟩ := hW'.nonempty_orbitPoint_iso he' hlpos ν
  obtain ⟨j⟩ := hee'
  let F := colourPullback (deRhamMap (functionMap (A := .of k _) (D.orbitCharacter b m ν k)))
  let G := colourPullback (deRhamMap (toFinal (orbitSpace D b m ν)))
  let Q := colourPullback (deRhamMap (orbitPoint D b m ν))
  let t (A B C D' : sheafColours (orbitSpace D b m ν).deRham) :
      (A ⊗ B) ⊗ C ⊗ D' ≅ (A ⊗ C) ⊗ B ⊗ D' :=
    ⟨tensorμ A B C D', tensorδ A B C D', tensorμ_tensorδ _ _ _ _, tensorδ_tensorμ _ _ _ _⟩
  exact ⟨(Functor.Monoidal.μIso Q W W').symm ≪≫ (i ⊗ᵢ i') ≪≫ t _ _ _ _ ≪≫
    ((Functor.Monoidal.μIso F e e' ≪≫ F.mapIso j ≪≫ (Functor.Monoidal.εIso F).symm) ⊗ᵢ
      Functor.Monoidal.μIso G _ _) ≪≫ λ_ _⟩

end Products

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hH : IsReductive k H) {P : BorelTorus k H X}
  {ι : Type u} [Finite ι] {D : CellDatum k H ι X (X →+ ℤ)} [D.P.IsReduced]
  (R : RootDecomposition P.torus D.P) (hroot : D.root = R.rootCurve)
  (hev : ∀ x l, D.P.toLinearMap x l = l x) (htor : D.torus = P.torus) {b : D.P.Base}
  (hpos : P.positiveRoots = D.P.root '' {i | b.IsPos i}) (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)

section Orbit

variable {ν : X →+ ℤ} {C M : sheafColours (framedChains k H 1).deRham}
  {A N : sheafColours (ClassicalPrestack.base k).deRham}

include hH hroot hev htor hlpos in
/-- **The direct image of a crystal that is constant on one orbit** and zero off it is a multiple of
that of the unit. -/
theorem exists_isUniversalArrowTo_of_orbit
    (hC : zeroColours (avoiding _ (reached (orbitPoint D b b.height ν))) C)
    (iC : (colourPullback (deRhamMap (orbitPoint D b b.height ν))).obj C ≅ 𝟙_ _)
    (hM : zeroColours (avoiding _ (reached (orbitPoint D b b.height ν))) M)
    (iM : (colourPullback (deRhamMap (orbitPoint D b b.height ν))).obj M ≅
      (colourPullback (deRhamMap (toFinal _))).obj A)
    {u : C ⟶ (colourPullback (deRhamMap (toFinal _))).obj N}
    (hu : (colourPullback (deRhamMap (toFinal _))).IsUniversalArrowTo u) :
    ∃ u' : M ⟶ (colourPullback (deRhamMap (toFinal _))).obj (A ⊗ N),
      (colourPullback (deRhamMap (toFinal _))).IsUniversalArrowTo u' := by
  have : Algebra.Smooth k H := hH.1
  let p := colourPullback (deRhamMap (orbitPoint D b b.height ν))
  have w : deRhamMap (orbitPoint D b b.height ν) ≫ deRhamMap (framedChains k H 1).toFinal =
      𝟙 _ ≫ deRhamMap (toFinal _) := (deRhamMap_comp_eq _ _).trans (Category.id_comp _).symm
  obtain ⟨q, -, -⟩ := exists_colourPullback_square w
  let q' : p.obj ((colourPullback (deRhamMap (framedChains k H 1).toFinal)).obj A) ≅
      (colourPullback (deRhamMap (toFinal _))).obj A :=
    q.app A ≪≫ eqToIso (colourPullback_id_obj _)
  obtain ⟨i⟩ := (isEquivalenceOnto_orbitPoint_base hH R hroot hev htor hlpos ν).nonempty_iso hM
    (zeroColours_tensor_left mem_avoiding_of_hom hC
      ((colourPullback (deRhamMap (framedChains k H 1).toFinal)).obj A))
    (iM ≪≫ (λ_ _).symm ≪≫ (iC.symm ⊗ᵢ q'.symm) ≪≫ Functor.Monoidal.μIso p _ _)
  exact ⟨_, (Functor.IsUniversalArrowTo.precomp_iff (i ≪≫ β_ _ _).hom _).2
    (isUniversalArrowTo_whiskerLeft (isUniversallyLeftAdjointable_toFinal hH) hu A)⟩

end Orbit

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {W W' : sheafColours (framedChains k H 1).deRham}

omit [ConnectedSpace (PrimeSpectrum H)] [D.P.IsReduced] in
include hev hpos in
/-- The degrees of the direct image from one orbit. -/
theorem pointDegrees_orbit {ν : X →+ ℤ} (hν : P.IsDominant ν)
    {N : sheafColours (ClassicalPrestack.base k).deRham}
    (hN : IsUnitIn (-2 * Nat.card (D.OrbitIndex b b.height ν)) N) :
    pointDegrees ((loopValue W (D.tpow (ofAdd ν)) ⊗ loopValue W' (D.tpow (ofAdd ν))) ⊗ N) =
      {n : ℤ | n + 2 * Nat.card (D.OrbitIndex b b.height (0 : X →+ ℤ)) ∈
        orbitDegrees P D W ν + orbitDegrees P D W' ν} := by
  have h₀ := D.card_orbitIndex_sub hev fun i hi => hν _ (hpos ▸ ⟨i, hi, rfl⟩)
  have h₁ : ν P.twoRho = ∑ᶠ (i) (_ : b.IsPos i), ν (D.P.root i) := by
    rw [BorelTorus.twoRho, hpos, finsum_mem_image D.P.root.injective.injOn]
    exact ν.map_finsum_mem _ (Set.toFinite _)
  rw [pointDegrees_tensor, pointDegrees_tensor, hN.pointDegrees_eq]
  rw [← h₁, sub_eq_iff_eq_add'] at h₀
  rw [h₀]
  ext n
  simp only [Set.mem_add, Set.mem_singleton_iff, Set.mem_ofPred_eq, orbitDegrees]
  constructor
  · rintro ⟨_, ⟨a, ha, a', ha', rfl⟩, _, rfl, rfl⟩
    exact ⟨a - ν P.twoRho, by simpa using ha, a' - ν P.twoRho, by simpa using ha', by ring⟩
  · rintro ⟨a, ha, a', ha', h⟩
    exact ⟨_, ⟨_, ha, _, ha', rfl⟩, _, rfl, by linear_combination h⟩

variable {e e' : sheafColours (affineLine k).deRham} (he : IsCharacterSheaf e)
  (he' : IsCharacterSheaf e')

include hH hroot hev htor hpos hlpos he he' in
/-- **The pairing of equivariant crystals** against inverse characters. -/
theorem isFilteredBy_orbitDegrees (hW : IsEquivariantCrystal D b b.height e W)
    (hW' : IsEquivariantCrystal D b b.height e' W') (hee' : Nonempty (e ⊗ e' ≅ 𝟙_ _))
    (hfin : {ν | (orbitDegrees P D W ν).Nonempty}.Finite)
    {F : sheafColours (framedChains k H 1).deRham ⥤ sheafColours (ClassicalPrestack.base k).deRham}
    (hF : HasKernel (𝟙 _) (deRhamMap (toFinal _)) W' F) :
    IsFilteredBy {n | n - 2 * Nat.card (D.OrbitIndex b b.height (0 : X →+ ℤ)) ∈
      pointDegrees (F.obj W)} fun ν : {κ // P.IsDominant κ} =>
        orbitDegrees P D W ν.1 + orbitDegrees P D W' ν.1 := by
  classical
  have : Algebra.Smooth k H := hH.1
  obtain ⟨ρ, -⟩ := exists_isSelfDual (k := k) (H := H)
  have hX := isUniversallyLeftAdjointable_toFinal hH
  obtain ⟨η, hη⟩ := hF
  have hu := hη W
  have hfin' : {ν : {κ // P.IsDominant κ} | (orbitDegrees P D W ν.1).Nonempty}.Finite :=
    Set.Finite.preimage (f := Subtype.val) Subtype.val_injective.injOn hfin
  let N := hfin'.toFinset
  obtain ⟨Z, o, ho, hZ, hZ', hZo⟩ := exists_orbitLevels hH D hev htor hpos (N.image Subtype.val)
  have hM : zeroColours (avoiding _ (⋃ j ∈ N, reached (orbitPoint D b b.height j.1))) (W ⊗ W') := by
    refine zeroColours_tensor_left mem_avoiding_of_hom (zeroColours_anti (fun Q hQ a f ha => ?_)
      (hW.zeroColours_height hH R hroot hev htor hlpos ρ
        (B := {ν | b.IsDominantCoweight ν ∧ (orbitDegrees P D W ν).Nonempty}) (fun _ h => h.1)
          fun ν hν => ?_)) W'
    · rintro ⟨ν, hν, h⟩
      exact hQ a f ha (Set.mem_iUnion₂.2 ⟨⟨ν, (BorelTorus.isDominant_iff hev hpos).2 hν.1⟩,
        hfin'.mem_toFinset.2 hν.2, h⟩)
    · by_cases h : b.IsDominantCoweight ν
      · refine pointDegrees_eq_empty_iff.1 (Set.eq_empty_of_forall_notMem fun n hn => hν ⟨h, ?_⟩)
        exact ⟨n - ν P.twoRho, by simpa [orbitDegrees] using hn⟩
      · exact hW.isZero_loopValue he h
  let c : W ⊗ W' ≅ (colourPullback (𝟙 _)).obj W ⊗ W' :=
    whiskerRightIso (eqToIso (colourPullback_id_obj W).symm) W'
  have := quasicategory_dgAlgebra k
  have := isRightAdjoint_colourPullback (isCoCartesianFamily_moduleFamilyProj k) hX
  let adj := Adjunction.ofIsRightAdjoint
    (colourPullback (deRhamMap (toFinal (framedChains k H 1))))
  have key := isFilteredBy_pointDegrees hX
    (fun j : {κ // P.IsDominant κ} => orbitPoint D b b.height j.1) (fun j => o j.1) hZ hZ' N
    (fun i hi j hj h => Subtype.ext (ho (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi))
      (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hj)) h))
    (fun j _ Q hQ hn => by
      have : Nontrivial (FramedChain.base Q) := hn
      obtain ⟨f, hf⟩ := exists_of_mem_reachedBy (Q := Q) hQ
      refine hZo j.1 j.2 Q f ?_
      simpa only [mul_inv_rev, inv_inv] using inv_mem hf) hM
    (D := fun j => {n : ℤ | n + 2 * Nat.card (D.OrbitIndex b b.height (0 : X →+ ℤ)) ∈
      orbitDegrees P D W j.1 + orbitDegrees P D W' j.1})
    (fun j _ M' hM' ⟨i⟩ => by
      obtain ⟨C, hC, ⟨iC⟩⟩ := (isEquivalenceOnto_orbitPoint_base hH R hroot hev htor hlpos
        j.1).exists_iso (b := 𝟙_ _) trivial
      have hu := adj.isUniversalArrowTo_unit C
      obtain ⟨t⟩ := hW.nonempty_tensor_iso he he' hW' hee' hlpos j.1
      exact ⟨_, pointDegrees_orbit hev hpos j.2 (isUnitIn_of_isUniversalArrowTo hH R hroot hev
          htor hlpos (fun _ _ _ h => (b.height_add h).ge) hC iC hu),
        exists_isUniversalArrowTo_of_orbit hH R hroot hev htor hlpos hC iC hM' (i ≪≫ t) hu⟩)
    (fun j hj => by
      have : orbitDegrees P D W j.1 = ∅ :=
        Set.not_nonempty_iff_eq_empty.1 fun h => hj (hfin'.mem_toFinset.2 h)
      simp [this]) ((Functor.IsUniversalArrowTo.precomp_iff c.hom _).2 hu)
  simpa using key.preimage_sub (2 * Nat.card (D.OrbitIndex b b.height (0 : X →+ ℤ)))

end SatakeTheory.MainEquivalence

end
