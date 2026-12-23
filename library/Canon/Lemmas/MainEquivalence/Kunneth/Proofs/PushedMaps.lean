import Canon.Bridge.Proofs.DerivedGeometry.ClosedSupport.OriginDelta
import Canon.Lemmas.LanglandsTheory.RepresentationTests.FamilyLaws
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.ConstantFamilies
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.HalfTwistedPush
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.PushedColours
import Canon.Lemmas.SatakeTheory.Tori.Scalars.FullTransports
import Canon.Lemmas.SatakeTheory.Unique.Twist

/-!
# Direct images in the automorphic family

Let a map to the half-twisted sheaves on the chains of Hecke actions with a point of affine space be
pulled back from half-twisted sheaves on the local Hecke spaces on colours.  Its direct image is a
map to the automorphic family, and it has these colours.

## Main results

* `MainEquivalence.hasPulledBackColours_of_areNaturallyEquivalentOver`
* `MainEquivalence.areNaturallyEquivalentOver_push_colours`
* `MainEquivalence.exists_automorphicPush`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat LanglandsStatement SatakeTheory CartesianMonoidalCategory ClassicalLanglands
  LanglandsTheory LanglandsSpectral

noncomputable section

namespace MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H)

include hH in
/-- Sheaves on the local Hecke spaces that are equivalent to half-twisted ones are half-twisted. -/
theorem isHalfTwisted_of_areNaturallyEquivalentOver {Y : SSet.{u + 1}}
    {f g : Y ⟶ localHeckeSheaves k H X}
    (h : AreNaturallyEquivalentOver (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) f g) {y : Y _⦋0⦌} (hy : IsHalfTwisted (g.app _ y)) :
    IsHalfTwisted (f.app _ y) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have := (isCoCartesianFibration_moduleFamilyProj k).1
  have := (isCoCartesianFibration_localHeckeSheaves (X := X) hH).1
  obtain ⟨a, b, ha, hb, e, he⟩ := h.exists_fibre_edge y rfl
  have : SSet.Quasicategory (tupleFibre (pullback.fst (automorphicPoints.toAlgebras k H X)
      (toAnimated k) ≫ automorphicPoints.toOperation k H X)
      (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
      ((f ≫ sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X)).app _ y)) :=
    quasicategory_fibre (sheafFamily.proj _ _) _
  rw [← ha]
  exact isClosedUnderEquivalences_isHalfTwisted.mem_of_edge e he (hb.symm ▸ hy)

variable {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {n : ℕ}

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
variable (k H X n) in
/-- Pullback to chains with a point of affine space is undone by that at the point zero. -/
theorem exists_fromChains_comp_eq_id :
    ∃ z : datumSheaves (coordinateSpace k H X n).hom ⟶ localHeckeSheaves k H X,
      z ≫ sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X) = datumSheaves.proj (coordinateSpace k H X n).hom ∧
      datumSheaves.fromChains (coordinateSpace k H X n).hom ≫ z = 𝟙 _ :=
  have h {T : SSet.{u + 1}} (f : (automorphicPoints k H X).left ⟶ T) :
      zeroCoordinates k H X n ≫ (coordinateSpace k H X n).hom ≫ f = f :=
    (Category.assoc _ _ _).symm.trans ((zeroCoordinates_hom k H X n =≫ f).trans
      (Category.id_comp f))
  ⟨sheafFamily.pullback (zeroCoordinates k H X n) (h _) (h _), sheafFamily.pullback_proj _ _ _,
    (sheafFamilyPullback_comp (zeroCoordinates_hom k H X n) _ _ _ _ (Category.id_comp _)
      (Category.id_comp _)).trans (sheafFamily_pullback_eq_id rfl _ _)⟩

include hH in
/-- Sheaves with pulled back colours have them one by one. -/
theorem hasPulledBackColours_of_areNaturallyEquivalentOver {Y : SSet.{u + 1}}
    {Φ : Y ⟶ coordinateFamily χ hχ n} {Θ : Y ⟶ localHeckeSheaves k H X}
    (h : AreNaturallyEquivalentOver (datumSheaves.proj (coordinateSpace k H X n).hom)
      (Φ ≫ globalDatumSheaves.keepColours (keptCoordinates χ hχ n) (keptCoordinates_hom χ hχ n))
      (Θ ≫ datumSheaves.fromChains (coordinateSpace k H X n).hom)) (y : Y _⦋0⦌) :
    HasPulledBackColours χ hχ n (Φ.app _ y) := by
  have hq := (isChainDatum_coordinateSpace k H X n).isCoCartesianFibration hH
  obtain ⟨t, t₀, t₁, -, ht⟩ :=
    (CatTransfer.areNaturallyEquivalentOver_symm hq h).exists_invertibleTransformation
  exact ⟨Θ.app _ y, MapEdge.component t t₀ t₁ y,
    isInvertibleEdge_of_edge_eq (f := SSet.Edge.mk' _) rfl (ht y)⟩

variable {F : CommAlgCat.{u} k ⥤ Type u}
  (α : affineCoordinates k n ≅ F ⋙ CategoryTheory.uliftFunctor.{u + 1})
  [hE : SSet.Quasicategory (globalHeckeSheaves χ hχ)]
  [hE' : SSet.Quasicategory (coordinateFamily χ hχ n)]
  {G : (⟨coordinateFamily χ hχ n, hE'⟩ : SSet.QCat.{u + 1}) ⟶ ⟨globalHeckeSheaves χ hχ, hE⟩}
  (adj : InfinityCat.Adjunction (ObjectProperty.homMk
    (globalDatumSheaves.fromChains (globalCoordinateSpace χ hχ n).hom)) G)
  (hadj : adj.IsOver (correspondenceFamily.proj (globalOperations χ hχ) (pullback.snd _ _)
    (moduleFamilyProj k)) (globalDatumSheaves.proj (globalCoordinateSpace χ hχ n).hom))

include hH α hadj

/-- **The colours of direct images** of sheaves with pulled back colours. -/
theorem areNaturallyEquivalentOver_push_colours {Y : SSet.{u + 1}}
    {Φ : Y ⟶ coordinateFamily χ hχ n} {Θ : Y ⟶ localHeckeSheaves k H X}
    (h : AreNaturallyEquivalentOver (datumSheaves.proj (coordinateSpace k H X n).hom)
      (Φ ≫ globalDatumSheaves.keepColours (keptCoordinates χ hχ n) (keptCoordinates_hom χ hχ n))
      (Θ ≫ datumSheaves.fromChains (coordinateSpace k H X n).hom)) :
    AreNaturallyEquivalentOver (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) ((Φ ≫ G.hom) ≫ globalHeckeSheaves.keepColours χ hχ)
        Θ := by
  have hq' := (isChainDatum_coordinateSpace k H X n).isCoCartesianFibration hH
  have hq := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  have := hq'.1
  have := hq.1
  let r := globalDatumSheaves.keepColours (keptCoordinates χ hχ n) (keptCoordinates_hom χ hχ n)
  have hr : r ≫ datumSheaves.proj (coordinateSpace k H X n).hom =
      globalDatumSheaves.proj (globalCoordinateSpace χ hχ n).hom ≫
        nerveMap HeckeActionOperad.algebraPart := correspondenceFamily.keep_proj _ _ _ _ _
  let T : Y ⊗ Δ[1] ⟶ datumSheaves (coordinateSpace k H X n).hom := Φ ▷ Δ[1] ≫ adj.counit ≫ r
  have h₀ : SSet.ι₀ ≫ T = ((Φ ≫ G.hom) ≫ globalHeckeSheaves.keepColours χ hχ) ≫
      datumSheaves.fromChains (coordinateSpace k H X n).hom := by
    have h := globalDatumSheaves.fromChains_keepColours (keptCoordinates χ hχ n)
      (keptCoordinates_hom χ hχ n)
    refine (SSet.ι₀_comp_assoc _ _).trans ((Φ ≫= (Category.assoc _ _ _).symm.trans
      ((adj.ι₀_counit =≫ r).trans (Category.assoc _ _ _))).trans ?_)
    exact (Φ ≫= G.hom ≫= h).trans (by simp only [Category.assoc])
  have h₁ : SSet.ι₁ ≫ T = Φ ≫ r := by
    rw [SSet.ι₁_comp_assoc, reassoc_of% adj.ι₁_counit]
  have hT : AreNaturallyEquivalentOver (datumSheaves.proj (coordinateSpace k H X n).hom)
      (((Φ ≫ G.hom) ≫ globalHeckeSheaves.keepColours χ hχ) ≫
        datumSheaves.fromChains (coordinateSpace k H X n).hom) (Φ ≫ r) := by
    refine areNaturallyEquivalentOver_of_transformation T h₀ h₁ ?_ fun y => ?_
    · have e : adj.counit ≫ globalDatumSheaves.proj (globalCoordinateSpace χ hχ n).hom =
          fst _ _ ≫ globalDatumSheaves.proj (globalCoordinateSpace χ hχ n).hom := hadj.2.2.2.1
      have e' : T ≫ datumSheaves.proj (coordinateSpace k H X n).hom =
          fst _ _ ≫ Φ ≫ r ≫ datumSheaves.proj (coordinateSpace k H X n).hom := by
        simp only [T, Category.assoc, hr]
        rw [reassoc_of% e, whiskerRight_fst_assoc]
      have e'' : (SSet.ι₀ ≫ T) ≫ datumSheaves.proj (coordinateSpace k H X n).hom =
          Φ ≫ r ≫ datumSheaves.proj (coordinateSpace k H X n).hom :=
        (Category.assoc _ _ _).trans ((_ ≫= e').trans (SSet.ι₀_fst_assoc _ _))
      exact e'.trans (fst _ _ ≫= (e''.symm.trans (h₀ =≫ _)))
    · refine isInvertibleEdge_mk'_of_isInvertibleEdge (Eq.mp (congrArg _ ?_)
        (isInvertibleEdge_counit_colours hH α adj hadj
          (hasPulledBackColours_of_areNaturallyEquivalentOver hH h y)))
      refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
      have e : lift (SSet.const (Φ.app _ y)) (𝟙 Δ[1]) =
          lift (SSet.const y) (𝟙 Δ[1]) ≫ Φ ▷ Δ[1] := by
        rw [lift_whiskerRight, SSet.const_comp]
      exact (Category.assoc _ _ _).trans ((e =≫ _).trans (Category.assoc _ _ _))
  have h₂ := CatTransfer.areNaturallyEquivalentOver_trans hq' hT h
  obtain ⟨z, hz, hz₁⟩ := exists_fromChains_comp_eq_id k H X n
  have h₃ := CatTransfer.areNaturallyEquivalentOver_comp_right z hz h₂
  have hz₂ (f : Y ⟶ localHeckeSheaves k H X) :
      (f ≫ datumSheaves.fromChains (coordinateSpace k H X n).hom) ≫ z = f := by
    rw [Category.assoc, hz₁, Category.comp_id]
  rwa [hz₂, hz₂] at h₃

/-- **Direct images of half-twisted sheaves on chains with a point of affine space**, for sheaves
with pulled back colours. -/
theorem exists_automorphicPush {Y : SSet.{u + 1}} {q : Y ⟶ nerve HeckeActionOperad.{u + 1}}
    {Φ : Y ⟶ coordinateFamily χ hχ n}
    (hΦ : Φ ≫ globalDatumSheaves.proj (globalCoordinateSpace χ hχ n).hom = q)
    {Θ : Y ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (h : AreNaturallyEquivalentOver (datumSheaves.proj (coordinateSpace k H X n).hom)
      (Φ ≫ globalDatumSheaves.keepColours (keptCoordinates χ hχ n) (keptCoordinates_hom χ hχ n))
      ((Θ ≫ (automorphicFamily k H X).ι) ≫ datumSheaves.fromChains (coordinateSpace k H X n).hom))
    (ht : ∀ y, IsHalfTwistedDatum (globalCoordinateSpace χ hχ n).hom (Φ.app _ y)) :
    ∃ Ξ : Y ⟶ (globalAutomorphicFamily χ hχ : SSet.{u + 1}),
      Ξ ≫ (globalAutomorphicFamily χ hχ).ι = Φ ≫ G.hom ∧
      Ξ ≫ globalAutomorphicFamily.proj χ hχ = q ∧
      AreNaturallyEquivalentOver (automorphicFamily.proj k H X)
        (Ξ ≫ globalAutomorphicFamily.keepColours χ hχ) Θ := by
  have h₁ := areNaturallyEquivalentOver_push_colours hH α adj hadj h
  have := (isCoCartesianFibration_localHeckeSheaves (X := X) hH).1
  have hΞ := SSet.Subcomplex.lift_ι (Φ ≫ G.hom) (range_le_fullSubcomplex
    (P := {x | IsHalfTwistedOnCurve χ hχ x ∧
      IsHalfTwisted ((globalHeckeSheaves.keepColours χ hχ).app _ x)}) (Φ ≫ G.hom) fun y =>
    ⟨isHalfTwistedOnCurve_push hH α adj hadj (ht y),
      isHalfTwisted_of_areNaturallyEquivalentOver hH h₁
        ((vertex_mem_fullSubcomplex_iff _).1 (Θ.app _ y).2)⟩)
  refine ⟨_, hΞ, ?_, areNaturallyEquivalentOver_fullSubfamily ?_⟩
  · exact ((Category.assoc _ _ _).symm.trans (hΞ =≫ _)).trans ((Category.assoc _ _ _).trans
      ((Φ ≫= hadj.2.1).trans hΦ))
  · exact (congrArg (AreNaturallyEquivalentOver _ · _) (hΞ =≫ _)).mpr h₁

end MainEquivalence

end
