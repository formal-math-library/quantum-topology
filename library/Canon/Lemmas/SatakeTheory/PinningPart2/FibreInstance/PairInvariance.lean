/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Exact.ConvolutionSatake
import Canon.Lemmas.SatakeTheory.IntermediateClauses
import Canon.Lemmas.SatakeTheory.PinningPart2.FibreInstance.TwistedProduct

/-!
# The twisted product is invariant under the diagonal action of jets

The map from graphs and lattices to pairs is cartesian with the translation of graphs and with the
diagonal translation of pairs, and the module on graphs is invariant under the former.  Hence the
twisted product of two Satake modules has one inverse image along the diagonal translation of
pairs and along the projection.

## Main results

* `SatakeTheory.isInvariantAlong_pairTranslation_twistedProduct`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison DerivedCategory LanglandsStatement LanglandsSatake
open AlgebraicGeometry (JetAlgebra)

namespace SatakeTheory

attribute [local instance] MatrixRealisation.smooth_latticeAmbient smooth_prod

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) {b : ℕ} {K : Type u} [CommRing K] [Algebra k K]
  (C : ∀ j, Matrix (ρ.Slots j b) (ρ.Slots j b) K) (hC : ∀ j, ∃ D, C j * D = 1)

/-- The diagonal translation of pairs by a family and the projection have the relative dimension
of the algebra. -/
theorem smoothOfRelativeDimension_pairTranslation {d : ℕ}
    (hd : SmoothOfRelativeDimension d (baseOver k K).hom) :
    SmoothOfRelativeDimension d
        (prod.fst : (ρ.latticeAmbient b k ⨯ ρ.latticeAmbient b k) ⨯ baseOver k K ⟶ _).left ∧
      SmoothOfRelativeDimension d (pairTranslation ρ b C hC).left := by
  have hf : SmoothOfRelativeDimension d
      (prod.fst : (ρ.latticeAmbient b k ⨯ ρ.latticeAmbient b k) ⨯ baseOver k K ⟶ _).left := by
    rw [← Over.prodLeftIsoPullback_hom_fst]
    have h₁ : SmoothOfRelativeDimension d
        (pullback.fst (ρ.latticeAmbient b k ⨯ ρ.latticeAmbient b k).hom (baseOver k K).hom) :=
      (smoothOfRelativeDimension_isStableUnderBaseChange (n := d)).of_isPullback
        (IsPullback.of_hasPullback _ _).flip hd
    exact zero_add d ▸ inferInstanceAs (SmoothOfRelativeDimension (0 + d)
      ((Over.prodLeftIsoPullback (ρ.latticeAmbient b k ⨯ ρ.latticeAmbient b k)
        (baseOver k K)).hom ≫
          pullback.fst (ρ.latticeAmbient b k ⨯ ρ.latticeAmbient b k).hom (baseOver k K).hom))
  refine ⟨hf, ?_⟩
  choose D hD using id hC
  have hD' : ∀ j, D j * C j = 1 := fun j => mul_eq_one_comm.1 (hD j)
  have hDi : ∀ j, ∃ E, D j * E = 1 := fun j => ⟨C j, hD' j⟩
  have hcancel : ∀ {F G : ∀ j, Matrix (ρ.Slots j b) (ρ.Slots j b) K}
      (hF : ∀ j, ∃ E, F j * E = 1) (hG : ∀ j, ∃ E, G j * E = 1), (∀ j, F j * G j = 1) →
      prod.lift (pairTranslation ρ b F hF) prod.snd ≫
        prod.lift (pairTranslation ρ b G hG) prod.snd = 𝟙 _ := fun hF hG h => by
    rw [prod.comp_lift, translate_pair_cancel ρ b hF hG h, prod.lift_snd, prod.lift_fst_snd]
  let θ := prod.lift (pairTranslation ρ b C hC)
    (prod.snd : (ρ.latticeAmbient b k ⨯ ρ.latticeAmbient b k) ⨯ baseOver k K ⟶ _)
  have : IsIso θ := ⟨_, hcancel hC hDi hD, hcancel hDi hC hD'⟩
  have : IsIso θ.left := inferInstanceAs (IsIso ((Over.forget _).map θ))
  have h₃ : SmoothOfRelativeDimension (0 + d) (θ.left ≫
      (prod.fst : (ρ.latticeAmbient b k ⨯ ρ.latticeAmbient b k) ⨯ baseOver k K ⟶ _).left) :=
    inferInstance
  rwa [zero_add, ← Over.comp_left, prod.lift_fst] at h₃

/-- A cohomology module of the direct image of a holonomic module invariant along the maps above
`a` and `p` is invariant along them. -/
theorem isInvariantAlong_of_eq_homology [IsAlgClosed k] [CharZero k]
    [∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
    {Q : HolonomicPreservation.{u + 1} k} (I : HolonomicInputs Q) {S T S' T' : SmoothVariety k}
    (f : S ⟶ T) (f' : S' ⟶ T') (a p : T' ⟶ T) (a' p' : S' ⟶ S) (d : ℕ)
    (hda : SmoothOfRelativeDimension d a.hom.left) (hdp : SmoothOfRelativeDimension d p.hom.left)
    (ha : IsPullback a'.hom f'.hom f.hom a.hom) (hp : IsPullback p'.hom f'.hom f.hom p.hom)
    {E : SheafOfModules.{u} (differentialOperatorSheaf S.obj)} (hE : IsHolonomicDModule E)
    (h : IsInvariantAlong a'.hom p'.hom E) {n : ℤ}
    {M : SheafOfModules.{u} (differentialOperatorSheaf T.obj)}
    (hM : M = (homologyFunctor _ n).obj ((directImage f.hom).obj ((singleFunctor _ 0).obj E))) :
    IsInvariantAlong a.hom p.hom M := by
  have := S.property.1
  have := T.property.1
  have := S'.property.1
  have : SmoothOfRelativeDimension d (toSchemeHom a) := hda
  have : SmoothOfRelativeDimension d (toSchemeHom p) := hdp
  have hSa : SmoothOfRelativeDimension d (toSchemeHom a') :=
    (smoothOfRelativeDimension_isStableUnderBaseChange.{u} (n := d)).of_isPullback
      (ha.map (Over.forget _)).flip hda
  have hSp : SmoothOfRelativeDimension d (toSchemeHom p') :=
    (smoothOfRelativeDimension_isStableUnderBaseChange.{u} (n := d)).of_isPullback
      (hp.map (Over.forget _)).flip hdp
  have : Smooth a'.hom.left := SmoothOfRelativeDimension.smooth d (toSchemeHom a')
  have : Smooth p'.hom.left := SmoothOfRelativeDimension.smooth d (toSchemeHom p')
  obtain ⟨e⟩ := nonempty_transferPullback_iso_of_isInvariantAlong a'.hom p'.hom
    (isQuasicoherent_of_isHolonomic hE) h
  obtain ⟨ea⟩ := nonempty_derivedInverseImage_single_iso a'.hom E
  obtain ⟨ep⟩ := nonempty_derivedInverseImage_single_iso p'.hom E
  exact hM ▸ isInvariantAlong_homology_push I f f' a p a' p' d (ha.map (Over.forget _))
    (hp.map (Over.forget _)) ⟨_, holonomicComplexes_single _ hE⟩
    ⟨ea ≪≫ (singleFunctor _ 0).mapIso e ≪≫ ep.symm⟩ n

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) {M N : ℕ}
  {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (M + N) k))}
  (hA : ρ.IsSatakeModule P (M + N) A)
  {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient M k))}
  (hB : ρ.IsSatakeModule P M B)

include hG hA hB in
/-- **The twisted product is invariant under the diagonal translation by jets.** -/
theorem isInvariantAlong_pairTranslation_twistedProduct :
    IsInvariantAlong (pairTranslation ρ (M + N) (fun j => ρ.jetMatrix j (M + N))
        fun j => ρ.jetMatrix_rightInverse j (M + N))
      (prod.fst : (ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k) ⨯
        baseOver k (JetAlgebra k H (2 * (M + N))) ⟶ _)
      (((twistedProduct ρ M (M + N)).obj A).obj B) := by
  let : ∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
    fun _ => HasDerivedCategory.standard _
  have Q : HolonomicPreservation.{u + 1} k := holonomicPreservation
  obtain ⟨I⟩ := nonempty_holonomicInputs Q
  have : Algebra.Smooth k H := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  obtain ⟨d, hd⟩ := exists_smoothOfRelativeDimension_jets (k := k) (H := H) (2 * (M + N))
  let K := JetAlgebra k H (2 * (M + N))
  have := JetAlgebra.smooth k H (2 * (M + N))
  let C := fun j => ρ.jetMatrix j (M + N)
  let hC : ∀ j, ∃ D, C j * D = 1 := fun j => ρ.jetMatrix_rightInverse j (M + N)
  choose D hD using id hC
  have hD' : ∀ j, D j * C j = 1 := fun j => mul_eq_one_comm.1 (hD j)
  have hDi : ∀ j, ∃ E, D j * E = 1 := fun j => ⟨C j, hD' j⟩
  let S' : SmoothVariety k := ⟨_, smoothSeparated_prod (graphPairs ρ M (M + N)).property
    (smoothSeparated_baseOver (k := k) K)⟩
  let T' : SmoothVariety k := ⟨_, smoothSeparated_prod (latticePairs ρ (M + N)).property
    (smoothSeparated_baseOver (k := k) K)⟩
  have hsq := isPullback_of_translate (translate_graph_cancel ρ M (M + N) hC hDi hD)
    (translate_graph_cancel ρ M (M + N) hDi hC hD') (translate_pair_cancel ρ (M + N) hC hDi hD)
    (translate_pair_cancel ρ (M + N) hDi hC hD') (graphPairTranslation_graphPair ρ M (M + N) hC)
    (Iso.refl _) (Category.id_comp _)
  rw [Iso.refl_hom, Category.comp_id] at hsq
  obtain ⟨hp, ha⟩ := smoothOfRelativeDimension_pairTranslation ρ C hC hd
  exact isInvariantAlong_of_eq_homology I (S' := S') (T' := T') (pairVarietyHom ρ M (M + N))
    (ObjectProperty.homMk (prod.map (graphPair ρ M (M + N)) (𝟙 (baseOver k K))))
    (ObjectProperty.homMk (pairTranslation ρ (M + N) C hC)) (ObjectProperty.homMk prod.fst)
    (ObjectProperty.homMk (graphPairTranslation ρ M (M + N) C hC)) (ObjectProperty.homMk prod.fst)
    d ha hp hsq (isPullback_prod_map_left (graphPair ρ M (M + N)) (baseOver k K))
    (isHolonomicDModule_pairModule_graphLift ρ P hA hB)
    (isInvariantAlong_graphPairTranslation_externalProduct ρ P hA hB (a := M) hd
      (Nat.le_add_right M N)) (twistedProduct_obj_obj_eq ρ A B)

end SatakeTheory

end
