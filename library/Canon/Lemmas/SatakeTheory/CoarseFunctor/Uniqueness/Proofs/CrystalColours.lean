import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.BundleConstants
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.LocalSystemConstants
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.UnitValues
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.TuplePoint

/-!
# The universal transformation at crystals

Let `Φ` be a map from the family over the sources of a Satake map to the spectral family that keeps
the colours, and let an arrow `u` from the structure sheaf to the image of a half-twisted crystal
`A` corepresent `Φ` on modules without labels.  Then `u` gives a transformation from the orbit of
the structure sheaf to the image of that of `A`.  For crystals on the tuples of points, as colours,
it is universal for the arrows to pullbacks of modules without labels.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.CoarseFunctor.exists_universalTransformation`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.ModuleFibre SatakeTheory.Tori
  InfinityCat.Operators
open LanglandsTheory.RanTuples (Labels)
open InfinityCat.SegalFibration (mapHo)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.CoarseFunctor

open LabelledOperator ColourEmbedding

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  {j : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶ fibre (plainProj (spectralFamily.proj X BG))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  {A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌} {O : (QCoh (localSystems X BG) : SSet.{u + 1}) _⦋0⦌}

/-- **A corepresenting arrow gives a transformation of orbits that is universal at crystals** on the
tuples of points, for the arrows to pullbacks of modules without labels. -/
theorem exists_universalTransformation
    [InnerFibration (pullback.snd (plainProj (spectralFamily.proj X BG)) (nerveMap relabel))]
    (hG : HopfAlgebra.IsReductive k H) (hη : IsClassifyingStack k Hd η)
    (hW : IsPerfectArtinStack (localSystems X BG)) (hS : IsSatakeMap P Pd η S)
    (hiE : InfinityCat.IsEquivalence i)
    (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
      globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)
    (hjE : InfinityCat.IsEquivalence j)
    (hj : j ≫ (fibre _ _).ι ≫ pullback.fst _ _ = spectralFamily.fromSheaves X BG ≫ (fibre _ _).ι)
    (hO : sheafClass O = 1)
    (YA : OrbitEmbedding (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X BG)
      (pullback.fst _ _ ≫ pullback.snd _ S) (i.app _ A))
    (YB : OrbitEmbedding (plainProj (spectralFamily.proj X BG)) (representationFamily.proj X BG)
      (pullback.fst _ _ ≫ spectralFamily.keepColours X BG) (j.app _ O))
    {Φ : plainPart (satakeFamily.proj hχ S) ⟶ plainPart (spectralFamily.proj X BG)}
    (hΦ : Φ ≫ plainProj (spectralFamily.proj X BG) = plainProj (satakeFamily.proj hχ S))
    (hcc : ∀ e, IsCoCartesianEdge (plainProj (satakeFamily.proj hχ S)) e →
      IsCoCartesianEdge (plainProj (spectralFamily.proj X BG)) (Φ.app _ e))
    (hΦc : AreNaturallyEquivalentOver (representationFamily.proj X BG)
      (Φ ≫ pullback.fst _ _ ≫ spectralFamily.keepColours X BG)
      (pullback.fst _ _ ≫ pullback.snd _ S))
    -- `u` corepresents `Φ`
    (u : Edge (j.app _ O) ((InfinityCat.fibreMap Φ hΦ _).app _ (i.app _ A)))
    (hu : ∀ y : (fibre (plainProj (satakeFamily.proj hχ S))
        (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{u + 1}) _⦋0⦌,
      Function.Bijective fun g : HomotopyCategory.mk (i.app _ A) ⟶ HomotopyCategory.mk y =>
        HomotopyCategory.homMk u.toTruncated ≫ (mapHo (InfinityCat.fibreMap Φ hΦ _)).map g) :
    ∃ (θ : newColours (representationFamily.proj X BG) ⊗ Δ[1] ⟶
        relabelled (plainProj (spectralFamily.proj X BG)))
      (θ₀ : ι₀ ≫ θ = YB.orbit) (θ₁ : ι₁ ≫ θ = YA.orbit ≫ relabelledMap Φ hΦ)
      (hθ : θ ≫ pullback.snd _ _ = fst _ _ ≫ pullback.snd _ _),
      IsInvertibleTransformation (θ ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫
        spectralFamily.keepColours X BG) ∧
      -- crystals on tuples, as colours
      ∀ {m : ℕ} {J : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⟶
        fibre (pullback.snd (representationFamily.proj X BG) (nerveMap colours))
          (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))}
        (_ : J ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X BG m ≫ (fibre _ _).ι)
        (N : (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌)
        -- the pullback `x` of a module `y` without labels
        {y : Δ[0] ⟶ (fibre (plainProj (satakeFamily.proj hχ S))
          (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{u + 1})}
        {x' : Δ[0] ⟶ (fibre (plainProj (satakeFamily.proj hχ S))
          (nerveEquiv.symm (PlainOperator.moduleObject (m + 1))) : SSet.{u + 1})}
        (_ : Carries (plainProj (satakeFamily.proj hχ S)) (x := PlainOperator.moduleObject 0)
          (y := PlainOperator.moduleObject (m + 1))
          (relabelModule (⟨FinPtd.of 0, Fin.elim0⟩ : FactorisationOperad.{u + 1})
            (Fin.elim0 : Fin 0 → Fin (m + 1))) y x')
        {x : (fibre (pullback.snd (plainProj (satakeFamily.proj hχ S)) (nerveMap relabel))
          (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m)) : SSet.{u + 1}) _⦋0⦌}
        (_ : SSet.const x ≫ (fibre _ _).ι ≫ pullback.fst _ _ = x' ≫ (fibre _ _).ι),
        IsUniversalAt hΦ θ₀ θ₁ hθ
          ((underlyingPullback (spreadProj X BG (Labels.{u} m)) ≫ J).app _ N) x := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨hL, hG'⟩ := leftFibrations_chains (X := X) hG
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have hR := isCoCartesianFibration_representationFamily X BG
  have hQ₁ := isCoCartesianFibration_satakeFamily hχ hS.1 (hG' L χ hχ) hL hA
  have hQ₂ := SpectralFibration.isCoCartesianFibration_spectralFamily X BG
  have hq₁ : IsCoCartesianFibration (plainProj (satakeFamily.proj hχ S)) :=
    .of_isPullback (.of_hasPullback _ _) hQ₁
  have hq₂ : IsCoCartesianFibration (plainProj (spectralFamily.proj X BG)) :=
    .of_isPullback (.of_hasPullback _ _) hQ₂
  have hcol₁ := plainPart_colours (satakeFamily_colours_proj hχ hS.1)
  have hcol₂ := plainPart_colours (spectralFamily.keepColours_proj X BG)
  have hcc₁ := isCoCartesianEdge_plainPart_colours hQ₁
    (isCoCartesianEdge_satakeFamily_colours hχ hS.1 (hG' L χ hχ) hL hA)
  have hcc₂ := isCoCartesianEdge_plainPart_colours hQ₂
    (isCoCartesianEdge_spectralFamily_keepColours X BG)
  have hid₁ P := exists_value_satakeFamily hχ hS.1 (hG' L χ hχ) hL hA
    (PlainOperator.forgetColours.app P) (fun _ => rfl) Function.bijective_id hcol₁
  have hid₂ P := exists_value_spectralFamily X BG (PlainOperator.forgetColours.app P)
    (fun _ => rfl) Function.bijective_id hcol₂
  have := hq₁.1
  have := (hq₁.of_isPullback (.of_hasPullback _ (nerveMap relabel.{u + 1}))).1
  -- the values of colours on modules without labels
  obtain ⟨V₁, h₁⟩ := exists_actsWithValues hq₁ hR hcol₁ hcc₁ hid₁ (fst _ _) (snd _ _)
  obtain ⟨V₂, h₂⟩ := exists_actsWithValues hq₂ hR hcol₂ hcc₂ hid₂ (fst _ _) (snd _ _)
  obtain ⟨θ, θ₀, θ₁, hθ, hθc, key⟩ := exists_orbitTransformation_of_edge hΦ YA YB h₁ h₂ hq₁ hq₂ hR
    hcol₁ hcol₂ hcc₁ hcc₂ hid₁ hid₂ hcc hΦc u
  refine ⟨θ, θ₀, θ₁, hθ, hθc, fun {m J} hJ N {y x'} hx' {x} hx => ?_⟩
  obtain ⟨l, hl⟩ := key (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m)
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  obtain ⟨p⟩ := nonempty_tuplePoint X (Labels.{u} m)
  let E := hoToColours hq (tuplesDeRham X (Labels.{u} m))
  have : E.IsEquivalence := isEquivalence_underlyingToColours (qcohMonoidal hq _)
  let U := E.inv
  have : U.EssSurj := E.isEquivalence_inv.essSurj
  have hE : U ⋙ E ≅ 𝟭 _ := E.asEquivalence.counitIso
  exact (hl _ _).2 (bijective_values_of_units (U := U) p l
    (fun y => by
      obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective y
      exact hu y)
    (W := mapHo (underlyingPullback (spreadProj X BG (Labels.{u} m)) ≫ J))
    (exists_constants_halfTwisted hG hη hS hiE hi A h₁ hJ hE hx' hx)
    (hasConstants_localSystems hW hjE hj hO h₂ hJ hE) (HomotopyCategory.mk N))

end SatakeTheory.CoarseFunctor

end
