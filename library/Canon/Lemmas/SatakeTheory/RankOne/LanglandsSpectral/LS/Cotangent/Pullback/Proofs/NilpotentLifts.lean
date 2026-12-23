import Canon.Lemmas.DerivedGeometry.Postnikov.AtlasMembers
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.Postnikov.Proofs.LoopsLifts

/-!
# Backward lifts along nilpotent surjections on `H₀`

Let `H` be a smooth algebra over a field of characteristic zero and `f` a map of connective dg
algebras that is surjective on `H₀` with nilpotent kernel there.  Formal smoothness lifts every map
from `H` to `H₀` of the target, and the tests of positive degree of the resolution of `H` are
null, so every map from the resolution to the target of `f` factors through the source up to
homotopy.  So in a left fibration with a strongly initial point over `H` every point over the
target is the end of an edge over `f`.

## Main results

* `LanglandsSpectral.exists_edge_over_of_forall_map_class_eq`: lifts from factorisations of maps of
  resolutions.
* `LanglandsSpectral.exists_edge_over_of_isStronglyInitial_of_surjective`: the backward lifts.
* `LanglandsSpectral.exists_edge_to_torsorIntersection_of_surjective`: so the self-intersection of
  the trivial torsor of a smooth group lifts backwards along such maps.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SimplicialCategory InfinityCat CommDGAlgCat
open InfinityCat.LeftLocalization InfinityCat.mappingFibration MonoidalCategory
open scoped TensorProduct
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.DerivedGeometry SatakeTheory.RankOne.DerivedGeometry
open CellExtension

/-- Being surjective with nilpotent kernel is stable under isomorphisms. -/
theorem respectsIso_surjective_and_isNilpotent_ker :
    RingHom.RespectsIso fun {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) =>
      Function.Surjective f ∧ IsNilpotent (RingHom.ker f) := by
  refine ⟨fun f e ⟨h, n, hn⟩ => ⟨e.surjective.comp h, n, ?_⟩,
    fun f e ⟨h, n, hn⟩ => ⟨h.comp e.surjective, n, ?_⟩⟩
  · rw [RingHom.ker_equiv_comp]
    exact hn
  · rw [← RingHom.comap_ker, RingEquiv.toRingHom_eq_coe]
    show Ideal.comap e (RingHom.ker f) ^ n = 0
    rw [← Ideal.map_symm e, ← Ideal.map_pow, hn]
    exact Ideal.map_bot

variable {k : Type u} [Field k] [CharZero k] {P P' : CommDGAlgCat.{u} k}
  (hP : ∀ i < 0, P.obj.deg i = ⊥) (hP' : ∀ i < 0, P'.obj.deg i = ⊥) {f : P ⟶ P'}
  (hf : Function.Surjective (homologyZeroMap f))
  (hker : IsNilpotent (RingHom.ker (homologyZeroMap f)))
  (H : Type u) [CommRing H]

include hP hP' hf hker in
/-- The map of resolutions is again surjective on `H₀` with nilpotent kernel. -/
theorem surjective_and_isNilpotent_ker_mapZeroHomology_resolutionMap :
    Function.Surjective (mapZeroHomology (resolutionMap f)) ∧
      IsNilpotent (RingHom.ker (mapZeroHomology (resolutionMap f)).toRingHom) := by
  refine (mapZeroHomology_iff_homologyZeroMap respectsIso_surjective_and_isNilpotent_ker
    (resolutionMap f)).2 ?_
  refine (respectsIso_surjective_and_isNilpotent_ker.iff_of_square
    (RingEquiv.ofBijective _ (bijective_homologyZeroMap_resolutionProj hP))
    (RingEquiv.ofBijective _ (bijective_homologyZeroMap_resolutionProj hP')) fun x => ?_).2
      ⟨hf, hker⟩
  obtain ⟨c, rfl⟩ := zeroCycleClass_surjective x
  simp only [RingEquiv.ofBijective_apply, homologyZeroMap_zeroCycleClass]
  exact congrArg (zeroCycleClass P') (Subtype.ext
    (congrArg (fun t : _ ⟶ P' => t.hom.toAlgHom c.1) (resolutionMap_proj f)))

include hP hP' hf hker in
/-- **Maps out of the resolution of a smooth algebra factor through nilpotent surjections on
`H₀`.** -/
theorem exists_map_class_eq_of_surjective [Algebra k H] [Algebra.Smooth k H]
    (φ : semifreeResolution (ofAlgebra k H) ⟶ semifreeResolution P') :
    ∃ v : semifreeResolution (ofAlgebra k H) ⟶ semifreeResolution P,
      classOfHom (homOfMap (X := resolvedAlgebra (ofAlgebra k H)) (Y := resolvedAlgebra P')
          (v ≫ resolutionMap f)) =
        classOfHom
          (homOfMap (X := resolvedAlgebra (ofAlgebra k H)) (Y := resolvedAlgebra P') φ) := by
  obtain ⟨GA⟩ := FreeGenerators.nonempty_of_isSemifree
    (isSemifree_semifreeResolution (ofAlgebra k H))
  obtain ⟨GS⟩ := FreeGenerators.nonempty_of_isSemifree (isSemifree_semifreeResolution P)
  obtain ⟨GS'⟩ := FreeGenerators.nonempty_of_isSemifree (isSemifree_semifreeResolution P')
  have hneg := eq_zero_of_isSemifree_of_neg (isSemifree_groundAlgebra k)
  let E := Factorization.extension (fromGround (ofAlgebra k H))
  let u := resolutionMap f
  have hnull : ∀ j : ℕ, 1 ≤ j → NullTests E.incl GA.classZero j := fun j hj =>
    nullTests_of_isFlatMap_of_smooth GA (isSemifree_groundAlgebra k) (isFlatMap_resolution_incl H)
      (smooth_mapZeroHomology_resolution_incl H) hj
  obtain ⟨hs, hn⟩ := surjective_and_isNilpotent_ker_mapZeroHomology_resolutionMap hP hP' hf hker
  have : Algebra.FormallySmooth k (semifreeResolution (ofAlgebra k H)).zeroHomology :=
    Algebra.FormallySmooth.of_equiv
      (AlgEquiv.ofBijective (zeroHomologyProj (k := k) H) (bijective_zeroHomologyProj H)).symm
  let ψ := Algebra.FormallySmooth.liftOfSurjective (mapZeroHomology φ) (mapZeroHomology u) hs hn
  obtain ⟨v, hv, hvψ⟩ := exists_lift_zeroHomology (E := E) GA GS hneg
    (fromGround (semifreeResolution P)) ψ
    (AlgHom.ext fun t => by
      obtain ⟨c, rfl⟩ := bijective_algebraMap_zeroHomology_groundAlgebra.2 t
      rw [AlgHom.commutes, AlgHom.commutes])
    fun j hj => hnull j (le_trans one_le_two hj)
  have h₀ : mapZeroHomology (v ≫ u) = mapZeroHomology φ := by
    refine zeroHomology_hom_ext fun c => Eq.trans (b := mapZeroHomology u
      (mapZeroHomology v (CommDGAlgCat.toZeroHomology _ c))) rfl ?_
    rw [hvψ]
    exact Algebra.FormallySmooth.liftOfSurjective_apply (mapZeroHomology φ) (mapZeroHomology u)
      hs hn (CommDGAlgCat.toZeroHomology (semifreeResolution (ofAlgebra k H)) c)
  obtain ⟨K, -, hK₀, hK₁⟩ := exists_homotopy_of_zeroHomology_eq (E := E) GA GS' hneg (v ≫ u) φ
    (groundAlgebra_hom_ext _ _) h₀ hnull
  exact ⟨v, classOfHom_eq_of_path (X := resolvedAlgebra (ofAlgebra k H))
    (Z := resolvedAlgebra P') K hK₀ hK₁⟩

/-- **Backward lifts from factorisations of maps of resolutions.** In a left fibration with a
strongly initial point over an algebra, every point over the target of `f` is the end of an edge
over `f` as soon as every map out of the resolution of that algebra factors through `f` up to
homotopy. -/
theorem exists_edge_over_of_forall_map_class_eq [Algebra k H]
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    {X : SSet.{u + 1}} {q : X ⟶ animatedAlgebras k} (hq : SSet.leftFibrations q) {i : X _⦋0⦌}
    (hi : IsStronglyInitial i)
    (ha : q.app _ i = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (nerveEquiv.symm (CommAlgCat.of k H)))
    {P P' : CommDGAlgCat.{u} k} {f : P ⟶ P'}
    (hv : ∀ φ : semifreeResolution (ofAlgebra k H) ⟶ semifreeResolution P',
      ∃ v : semifreeResolution (ofAlgebra k H) ⟶ semifreeResolution P,
        classOfHom (homOfMap (X := resolvedAlgebra (ofAlgebra k H)) (Y := resolvedAlgebra P')
            (v ≫ resolutionMap f)) =
          classOfHom
            (homOfMap (X := resolvedAlgebra (ofAlgebra k H)) (Y := resolvedAlgebra P') φ))
    (y : X _⦋0⦌) (hy : q.app _ y = (toAnimated k).app _ (algebraVertex (resolvedAlgebra P'))) :
    ∃ (x : X _⦋0⦌) (e : SSet.Edge x y),
      q.app _ e.edge = ((algebraEdge (R := resolvedAlgebra P) (S := resolvedAlgebra P')
        (resolutionMap f)).map (toAnimated k)).edge := by
  have := animatedAlgebras.quasicategory k
  refine hq.exists_edge_over_of_factor hi ha _ (fun α => ?_) y hy
  obtain ⟨η⟩ := (areNaturallyEquivalent_resolvedPoints_toAnimated k).nonempty_iso_hoFunctor
  let X := resolvedAlgebra (ofAlgebra k H)
  let χ : HomotopyCategory.mk (V := (SSet.truncation 2).obj (animatedAlgebras k : SSet.{u + 1}))
      ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm (CommAlgCat.of k H))) ≅
      modelled X :=
    (η.app (HomotopyCategory.mk (nerveEquiv.symm (CommAlgCat.of k H)))).symm ≪≫
      eqToIso (mk_resolvedPoints_toAnimated (CommAlgCat.of k H))
  obtain ⟨φ, hφ⟩ := exists_modelledMap_eq hT (X := X) (Y := resolvedAlgebra P')
    (χ.inv ≫ HomotopyCategory.homMk α.toTruncated)
  obtain ⟨v, hv⟩ := hv φ
  obtain ⟨β, hβ⟩ := TwoCells.exists_homMk_eq
    (χ.hom ≫ modelledMap (X := X) (Y := resolvedAlgebra P) v)
  refine ⟨β, (TwoCells.nonempty_compStruct_iff β _ α).2 ?_⟩
  have hγ : HomotopyCategory.homMk ((algebraEdge (R := resolvedAlgebra P)
      (S := resolvedAlgebra P') (resolutionMap f)).map (toAnimated k)).toTruncated =
      modelledMap (X := resolvedAlgebra P) (Y := resolvedAlgebra P') (resolutionMap f) := rfl
  refine ((congrArg (· ≫ _) hβ).trans (congrArg (_ ≫ ·) hγ)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  have h₁ : modelledMap (X := X) (Y := resolvedAlgebra P) v ≫
      modelledMap (X := resolvedAlgebra P) (Y := resolvedAlgebra P') (resolutionMap f) =
      modelledMap (X := X) (Y := resolvedAlgebra P') (v ≫ resolutionMap f) :=
    (modelledMap_comp (X := X) (Y := resolvedAlgebra P) (Z := resolvedAlgebra P') v
      (resolutionMap f)).symm
  have h₂ : modelledMap (X := X) (Y := resolvedAlgebra P') (v ≫ resolutionMap f) =
      modelledMap (X := X) (Y := resolvedAlgebra P') φ :=
    congrArg (hoToAnimated k).map hv
  refine (congrArg (χ.hom ≫ ·) ((h₁.trans h₂).trans hφ)).trans ?_
  exact χ.hom_inv_id_assoc _

include hP hP' hf hker in
/-- **Backward lifts of points corepresented by a smooth algebra.** In a left fibration with a
strongly initial point over a smooth algebra, every point over the target of a map that is
surjective on `H₀` with nilpotent kernel is the end of an edge over that map. -/
theorem exists_edge_over_of_isStronglyInitial_of_surjective [Algebra k H] [Algebra.Smooth k H]
    (hT : InfinityCat.IsEquivalence (toAnimated k)) {X : SSet.{u + 1}}
    {q : X ⟶ animatedAlgebras k} (hq : SSet.leftFibrations q) {i : X _⦋0⦌}
    (hi : IsStronglyInitial i)
    (ha : q.app _ i = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (nerveEquiv.symm (CommAlgCat.of k H)))
    (y : X _⦋0⦌) (hy : q.app _ y = (toAnimated k).app _ (algebraVertex (resolvedAlgebra P'))) :
    ∃ (x : X _⦋0⦌) (e : SSet.Edge x y),
      q.app _ e.edge = ((algebraEdge (R := resolvedAlgebra P) (S := resolvedAlgebra P')
        (resolutionMap f)).map (toAnimated k)).edge :=
  exists_edge_over_of_forall_map_class_eq H hT hq hi ha
    (exists_map_class_eq_of_surjective hP hP' hf hker H) y hy

include hP hP' hf hker in
/-- **Backward lifts in the self-intersection of the trivial torsor** along maps that are
surjective on `H₀` with nilpotent kernel. -/
theorem exists_edge_to_torsorIntersection_of_surjective [HopfAlgebra k H] [Algebra.Smooth k H]
    {S : Over (animatedAlgebras k : SSet.{u + 1})} (η : classifyingPoints k H ⟶ S)
    (hT : InfinityCat.IsEquivalence (toAnimated k)) (hS : SSet.leftFibrations S.hom)
    (hloop : IsInitialOver (pullback.snd (sliceEnd (torsorVertex H η)) (arrowTarget S.left) ≫
        arrowSource S.left)
      ((torsorArrows η).app _ (universalPair (Translation.torsor (CommAlgCat.of k k)))))
    (y : (pullback (sliceEnd (torsorVertex H η)) (sliceEnd (torsorVertex H η))) _⦋0⦌)
    (hy : (pullback.snd (sliceEnd (torsorVertex H η)) (sliceEnd (torsorVertex H η)) ≫
        sliceEnd (torsorVertex H η) ≫ S.hom).app _ y = resolvedPoint P') :
    ∃ d : (pullback (sliceEnd (torsorVertex H η)) (sliceEnd (torsorVertex H η))) _⦋1⦌,
      (pullback (sliceEnd (torsorVertex H η)) (sliceEnd (torsorVertex H η))).δ 0 d = y ∧
        (pullback.snd (sliceEnd (torsorVertex H η)) (sliceEnd (torsorVertex H η)) ≫
          sliceEnd (torsorVertex H η) ≫ S.hom).app _ d = (resolutionEdge f).edge := by
  obtain ⟨w, hw, he⟩ := exists_isStronglyInitial_torsorIntersection η hS hloop
  have : Algebra.Smooth k (k ⊗[k] H) := inferInstance
  obtain ⟨x, e, he⟩ := exists_edge_over_of_isStronglyInitial_of_surjective hP hP' hf hker
    (k ⊗[k] H) hT (leftFibrations_torsorIntersection η hS) hw he y hy
  exact ⟨e.edge, e.tgt_eq, he⟩

end SatakeTheory.RankOne.LanglandsSpectral

end
