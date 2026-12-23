import Canon.Lemmas.SatakeTheory.Existence.InverseImage.ClosedInverse
import Canon.Lemmas.SatakeTheory.Existence.Proofs.SingleCrystals
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.PrestackWindow
import Canon.Lemmas.SatakeCategory.PushforwardIntermediate
import Canon.Lemmas.SatakeCategory.SmoothPullbackIntermediate
import Canon.MainEquivalence.TransversalPair

/-!
# Crystals of intermediate extensions near a transversal subvariety

Let a subvariety `C` of a smooth scheme be transversal to a smaller one `C'`, of codimension `a`.
Near each point of the closure of `C'` there is a closed smooth subscheme that contains `C'`, on
which the crystals of the intermediate extensions of `C` and of `C'` agree, up to a shift by `a`.

## Main results

* `MainEquivalence.exists_isIntermediateExtensionOfStructure_preimage`: intermediate extensions on a
  closed subscheme.
* `MainEquivalence.nonempty_crystal_iso_of_section`: crystals on a section of a smooth map.
* `MainEquivalence.exists_open_crystal_iso_of_isTransversalPair`: the crystals of the pair.
-/

universe w u

open CategoryTheory AlgebraicGeometry DerivedGeometry SatakeTheory DerivedCategory
open ClassicalLanglands (IsIntermediateExtensionOfStructure exists_irreducible_smooth_immersion
  exists_isIntermediateExtensionOfStructure_of_isImmersion)
open DerivedGeometry.Prestack (QCoh underlyingPullback schemeDeRham sheafPullback)
open DerivedGeometry.SmoothCrystals (fromKFlat qcQuasiIso)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)

noncomputable section

namespace MainEquivalence

/-- **Intermediate extensions on a closed subscheme.**  An irreducible subvariety with an
intermediate extension has one in every closed smooth subscheme in which it lies. -/
theorem exists_isIntermediateExtensionOfStructure_preimage {k : Type u} [Field k] [CharZero k]
    {U V : Over (Spec (CommRingCat.of k))} [Smooth U.hom] [Smooth V.hom] [CompactSpace V.left]
    (s : V ⟶ U) [IsClosedImmersion s.left] {D : Set U.left} (hD : IsLocallyClosed D)
    (hDi : IsIrreducible D) {M : SheafOfModules.{u} (differentialOperatorSheaf U)}
    (hM : IsIntermediateExtensionOfStructure U D M) (h : D ⊆ Set.range s.left) :
    ∃ N, IsIntermediateExtensionOfStructure V (s.left ⁻¹' D) N := by
  obtain ⟨Z, f, hZ, hZs, hf, hr⟩ := exists_irreducible_smooth_immersion hD hDi hM
  have : IsReduced Z.left := isReduced_of_smooth Z.hom
  obtain ⟨g, rfl⟩ := exists_lift_over_of_range_subset s f (hr.le.trans h)
  have : IsImmersion (g.left ≫ s.left) := hf
  have : IsImmersion g.left := .of_comp g.left s.left
  have e : Set.range g.left = s.left ⁻¹' D := by
    rw [← hr, Over.comp_left, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      Set.preimage_image_eq _ s.left.isClosedEmbedding.injective]
  exact e ▸ exists_isIntermediateExtensionOfStructure_of_isImmersion g

attribute [local instance 10000] CategoryTheory.instHasWeakSheafifyOfHasSheafify
attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat Y.obj ⋙ Q).IsLocalization ((qcQuasiIso Y.obj).inverseImage (fromKFlat Y.obj)))
  (hpull : ∀ {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Z.obj ⋙ Q) ⋙ E Z ≅
      ((fromKFlat Y.obj ⋙ Q) ⋙ E Y) ⋙
        (SSet.hoFunctor.map (underlyingPullback ((schemeDeRham k).map f.hom))).toFunctor))

include hE hloc hpull in
/-- **Crystals on a section of a smooth map.**  Let `s` be a section of a smooth map `f` and a
closed immersion of codimension `a`.  An inverse image along `f` and a direct image along `s` of one
D-module have the same crystals along `s`, up to a shift by `a`. -/
theorem nonempty_crystal_iso_of_section {U V Y : (smoothSeparatedFiniteType k).FullSubcategory}
    (j : U ⟶ Y) [Smooth j.hom.left] (f : U ⟶ V) [Smooth f.hom.left] (s : V ⟶ U)
    [IsClosedImmersion s.hom.left] (hsf : s ≫ f = 𝟙 V) {a : ℕ}
    (ha : ∀ p : ℕ × ℕ, ClassicalLanglands.dimensionPairLocus s.hom p ≠ ⊥ → (p.1 : ℤ) - p.2 = -a)
    {M M' : DModule Y.obj} {N : DModule V.obj}
    (φ : (transferDModule j.hom).obj M ≅ (transferDModule f.hom).obj N)
    (ψ : ((transferDModule j.hom).obj M').obj ≅
      (ClassicalLanglands.pushforwardDModule s.hom).obj N.obj) (n : ℤ) :
    Nonempty ((SSet.hoFunctor.map (underlyingPullback
        ((schemeDeRham k).map (s ≫ j).hom))).toFunctor.obj
          ((E Y).obj ((singleFunctor (DModule Y.obj) n).obj M)) ≅
      (SSet.hoFunctor.map (underlyingPullback
        ((schemeDeRham k).map (s ≫ j).hom))).toFunctor.obj
          ((E Y).obj ((singleFunctor (DModule Y.obj) (n + a)).obj M'))) := by
  let T {A B : (smoothSeparatedFiniteType k).FullSubcategory} (g : A ⟶ B) :=
    (SSet.hoFunctor.map (underlyingPullback ((schemeDeRham k).map g.hom))).toFunctor
  have hT : T (s ≫ j) = T j ⋙ T s :=
    (congrArg sheafPullback ((schemeDeRham k).map_comp s.hom j.hom)).trans
      (Prestack.sheafPullback_comp _ _)
  have hT' : T f ⋙ T s = 𝟭 _ :=
    (Prestack.sheafPullback_comp _ _).symm.trans ((congrArg sheafPullback
      (((schemeDeRham k).map_comp s.hom f.hom).symm.trans ((congrArg (fun g : V ⟶ V =>
        (schemeDeRham k).map g.hom) hsf).trans ((schemeDeRham k).map_id _)))).trans
          (Prestack.sheafPullback_id _))
  have := (hE V).isEquivalence
  have := hloc U
  have : QuasiCompact V.obj.hom := V.property.2.2
  obtain ⟨i₁⟩ := nonempty_singleCrystal_pullback_iso j (hloc Y) (hpull j).some n
  obtain ⟨i₂⟩ := nonempty_singleCrystal_pullback_iso f (hloc V) (hpull f).some n
  obtain ⟨i₃⟩ := nonempty_singleCrystal_pullback_iso j (hloc Y) (hpull j).some (n + a)
  obtain ⟨i₄⟩ := nonempty_closedCrystal_iso s.hom (c := a) (m := n + a) (n := n) (by omega) ha
    ((qcQuasiIso U.obj).inverseImage (fromKFlat U.obj)) (hpull s).some
    (F := (Functor.const (Discrete PUnit.{1})).obj N)
    (F' := (Functor.const (Discrete PUnit.{1})).obj ((transferDModule j.hom).obj M'))
    (NatIso.ofComponents fun _ => ψ.symm)
  exact ⟨(eqToIso hT).app _ ≪≫ (T s).mapIso (i₁.app M ≪≫ (E U).mapIso
    ((singleFunctor _ n).mapIso φ) ≪≫ i₂.symm.app N) ≪≫ (eqToIso hT').app _ ≪≫
      i₄.symm.app ⟨⟨⟩⟩ ≪≫ (T s).mapIso (i₃.symm.app M') ≪≫ (eqToIso hT.symm).app _⟩

variable {Y : (smoothSeparatedFiniteType k).FullSubcategory} {C C' : Set Y.obj.left}
  (hC : IsLocallyClosed C) (hCi : IsIrreducible C) (hC' : IsLocallyClosed C')
  (hCi' : IsIrreducible C') {M M' : DModule Y.obj}
  (hM : IsIntermediateExtensionOfStructure Y.obj C M.obj)
  (hM' : IsIntermediateExtensionOfStructure Y.obj C' M'.obj) {a : ℕ}
  (h : IsTransversalPair Y C C' a) (n : ℤ)

include hE hloc hpull hC hCi hC' hCi' hM hM' h

/-- **The crystals of the intermediate extensions of a transversal pair** agree near each point of
the closure of the smaller subvariety, on a closed subscheme that contains it, up to a shift. -/
theorem exists_open_crystal_iso_of_isTransversalPair {z : Y.obj.left} (hz : z ∈ closure C') :
    ∃ (U V : (smoothSeparatedFiniteType k).FullSubcategory) (j : U ⟶ Y) (s : V ⟶ U),
      IsOpenImmersion j.hom.left ∧ IsClosedImmersion s.hom.left ∧ z ∈ Set.range j.hom.left ∧
      j.hom.left ⁻¹' closure C' ⊆ Set.range s.hom.left ∧
      Nonempty ((SSet.hoFunctor.map (underlyingPullback
          ((schemeDeRham k).map (s ≫ j).hom))).toFunctor.obj
            ((E Y).obj ((singleFunctor (DModule Y.obj) n).obj M)) ≅
        (SSet.hoFunctor.map (underlyingPullback
          ((schemeDeRham k).map (s ≫ j).hom))).toFunctor.obj
            ((E Y).obj ((singleFunctor (DModule Y.obj) (n + a)).obj M'))) := by
  obtain ⟨U, V, j, f, s, hj, hf, hs, hsf, hzj, ha, hUC, hUC'⟩ := h z hz
  have (Y : (smoothSeparatedFiniteType k).FullSubcategory) : IsNoetherian Y.obj.left :=
    SmoothCrystals.isNoetherian_of_smoothSeparatedFiniteType Y.property
  have hjo := j.hom.left.isOpenEmbedding
  have hfs (v : V.obj.left) : f.hom.left (s.hom.left v) = v :=
    congrArg (fun g : V ⟶ V => g.hom.left v) hsf
  have hne' : (C' ∩ Set.range j.hom.left).Nonempty := by
    rw [Set.inter_comm]
    exact mem_closure_iff.1 hz _ hjo.isOpen_range hzj
  have hne : (C ∩ Set.range j.hom.left).Nonempty := by
    obtain ⟨_, hu, u, rfl⟩ := hne'
    obtain ⟨v, rfl⟩ := hUC' u hu
    exact ⟨_, (hUC _).2 ((congrArg (fun v => j.hom.left (s.hom.left v) ∈ C') (hfs v)).mpr hu),
      _, rfl⟩
  have hsub : j.hom.left ⁻¹' closure C' ⊆ Set.range s.hom.left := by
    rw [hjo.isOpenMap.preimage_closure_eq_closure_preimage hjo.continuous]
    exact closure_minimal hUC' s.hom.left.isClosedEmbedding.isClosed_range
  refine ⟨U, V, j, s, hj, hs, hzj, hsub, ?_⟩
  have hjM := hM.transferPullback j.hom
  have hjM' := hM'.transferPullback j.hom
  have hjC' := hC'.preimage hjo.continuous
  obtain ⟨N, hN⟩ := exists_isIntermediateExtensionOfStructure_preimage s.hom hjC'
    (hCi'.preimage hjo hne') hjM' hUC'
  have hfN := hN.transferPullback f.hom
  have hsN := hN.pushforwardDModule s.hom (hjC'.preimage s.hom.left.continuous)
  have e : f.hom.left ⁻¹' (s.hom.left ⁻¹' (j.hom.left ⁻¹' C')) = j.hom.left ⁻¹' C :=
    Set.ext fun u => (hUC u).symm
  have e' : s.hom.left '' (s.hom.left ⁻¹' (j.hom.left ⁻¹' C')) = j.hom.left ⁻¹' C' :=
    Set.image_preimage_eq_of_subset hUC'
  rw [e] at hfN
  rw [e'] at hsN
  obtain ⟨φ⟩ := hjM.nonempty_iso (hC.preimage hjo.continuous) (hCi.preimage hjo hne) hfN
  obtain ⟨ψ⟩ := hjM'.nonempty_iso hjC' (hCi'.preimage hjo hne') hsN
  exact nonempty_crystal_iso_of_section hE hloc hpull j f s hsf ha (N := ⟨N, hN.1.1.1⟩)
    ((isQuasicoherentDModule U.obj).ι.preimageIso φ) ψ n

end MainEquivalence

end
