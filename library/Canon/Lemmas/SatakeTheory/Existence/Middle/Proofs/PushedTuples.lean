import Canon.Lemmas.LanglandsTheory.RepresentationTests.FamilyLaws
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.ChainsPush
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.FullSheaves

/-!
# Push-forward of sheaves on tuples

Over tuples of colours in which all labels stay apart, as over base colours, maps between sheaves
pulled back from the local Hecke spaces to the middle spaces are those between the sheaves.  So
pullback of the sheaves on tuples to the middle spaces, followed by push-forward to the local Hecke
spaces, is their pullback to these.

## Main results

* `SatakeTheory.isFinalFrom_id_fromChains_of_isSeparate`: identities of values are final.
* `SatakeTheory.automorphicPullback_fromChains`: the pullbacks to the middle spaces agree.
* `SatakeTheory.areNaturallyEquivalentOver_automorphicPullback`: sheaves on tuples pushed forward.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry Simplicial MonoidalCategory CartesianMonoidalCategory
  InfinityCat ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory
  DerivedGeometry FactorisationOperad
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace SatakeTheory

section Final

variable {𝒴 ℳ : Type*} [Category* 𝒴] [Category* ℳ]

/-- A final arrow followed by an isomorphism over the identity is final. -/
theorem IsFinalFrom.comp_iso {𝒮 : Type*} [Category* 𝒮] {Q : 𝒴 ⥤ 𝒮} {M : ℳ ⥤ 𝒮} {F : 𝒴 ⥤ ℳ} {s : 𝒮}
    {a : 𝒴} {y y' : ℳ} {c : F.obj a ⟶ y} (hc : IsFinalFrom Q M F s c) (i : y ≅ y')
    (hi : M.IsHomLift (𝟙 s) i.hom) : IsFinalFrom Q M F s (c ≫ i.hom) := by
  have := hc.isHomLift
  have hi' : M.IsHomLift (𝟙 s) i.inv := inferInstance
  refine ⟨by simpa using (inferInstance : M.IsHomLift (𝟙 s ≫ 𝟙 s) (c ≫ i.hom)), fun b d hd => ?_⟩
  obtain ⟨ψ, ⟨hψ, hψd⟩, hu⟩ := hc.existsUnique (d ≫ i.inv)
    (by simpa using (inferInstance : M.IsHomLift (𝟙 s ≫ 𝟙 s) (d ≫ i.inv)))
  refine ⟨ψ, ⟨hψ, by rw [← Category.assoc, hψd, Category.assoc, i.inv_hom_id, Category.comp_id]⟩,
    fun χ ⟨hχ, hχd⟩ => hu χ ⟨hχ, by rw [← hχd]; simp⟩⟩

variable {Q : 𝒴 ⥤ FactorisationOperad.{w}} {M : ℳ ⥤ FactorisationOperad.{w}} {F : 𝒴 ⥤ ℳ}
  (hQ : HasTuples Q) (hM : HasTuples M) (hF : F ⋙ M = Q)
  (hk : ∀ ⦃X Y : FactorisationOperad.{w}⦄ (f : X ⟶ Y) a, KeepsAt Q M F f a)

include hQ hM hF hk in
/-- The identity of a value at a tuple is final when those at its members are. -/
theorem isFinalFrom_id_of_members {X : FactorisationOperad.{w}} {a : 𝒴} (ha : Q.obj a = X)
    (h : ∀ b ⦃z : 𝒴⦄, Q.obj z = single (X.colour b) →
      IsFinalFrom Q M F (single (X.colour b)) (𝟙 (F.obj z))) :
    IsFinalFrom Q M F X (𝟙 (F.obj a)) := by
  choose A π hπ using fun b => hQ.hasImages (positionMap X b) a ha
  exact isFinalFrom_of_members hQ hM hF hk (IsHomLift.id (by subst hF; exact ha)) π
    (fun b => F.map (π b)) hπ (fun b => hk _ _ _ (hπ b))
    (fun b => h b (IsHomLift.codomain_eq Q (positionMap X b) (π b))) fun b => by simp

end Final

/-- The components of a natural equivalence over a base are isomorphisms over identities. -/
theorem exists_iso_component {D : Type u} [Category.{0} D] {A B : SSet.{u}} {q : B ⟶ nerve D}
    [Quasicategory B] {F G : A ⟶ B} {w : A ⊗ Δ[1] ⟶ B} (h₀ : ι₀ ≫ w = F) (h₁ : ι₁ ≫ w = G)
    {a : A _⦋0⦌} (ha : ∃ e : (fibre q ((F ≫ q).app _ a) : SSet.{u}) _⦋1⦌,
      e.1 = SSet.yonedaEquiv (lift (SSet.const a) (𝟙 Δ[1]) ≫ w) ∧
        InfinityCat.IsInvertibleEdge (Edge.mk' e)) :
    ∃ i : HomotopyCategory.mk (V := (truncation 2).obj B) (F.app _ a) ≅
        HomotopyCategory.mk (G.app _ a),
      i.hom = HomotopyCategory.homMk (MapEdge.component w h₀ h₁ a).toTruncated ∧
        (indexFunctor q).IsHomLift (𝟙 (nerveEquiv ((F ≫ q).app _ a))) i.hom := by
  obtain ⟨e, he, hi⟩ := ha
  let v := MapEdge.component w h₀ h₁ a
  have hv : InfinityCat.IsInvertibleEdge v := isInvertibleEdge_of_edge_eq
    (f := (Edge.mk' e).map (fibre q _).ι) he (hi.map (fibre q _).ι)
  let φ : HomotopyCategory.mk (V := (truncation 2).obj B) (F.app _ a) ⟶
    HomotopyCategory.mk (G.app _ a) := HomotopyCategory.homMk v.toTruncated
  have : IsIso φ := (isInvertibleEdge_iff_isIso_class v).1 hv
  exact ⟨asIso φ, rfl, isHomLift_homMk q v _ ((congrArg (q.app _) he.symm).trans
    ((app_fibre_edge q _ e).trans (mk₁_id_eq _).symm))⟩

/-- **The two pullbacks of sheaves on tuples** to the middle spaces agree. -/
theorem automorphicPullback_fromChains {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
    (V : Over (operationTuples X).left) :
    automorphicPullback H X ≫ middleSheaves.fromChains k H V =
      (tupleSheaves X).ι ≫ sheafFamily.pullback V.hom rfl rfl ≫ middleSheaves.fromSpace k H V := by
  have hω := (Category.assoc _ _ _).trans (congrArg (middleSpace.toChains k H V ≫ ·)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ fst _ _)
      (automorphicPoints.toTuples_hom k H X))))
  have ha := (Category.assoc _ _ _).trans (congrArg (middleSpace.toChains k H V ≫ ·)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ snd _ _)
      (automorphicPoints.toTuples_hom k H X))))
  rw [automorphicPullback, middleSheaves.fromChains, middleSheaves.fromSpace, Category.assoc,
    LanglandsTheory.sheafFamily_pullback_comp rfl _ _ _ _ hω ha,
    LanglandsTheory.sheafFamily_pullback_comp Limits.pullback.condition]

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) {W : Prestack k} [Quasicategory (DGAlgebra k)]
  {hq : IsCoCartesianFamily (moduleFamilyProj k)}
  (h : ∀ D : Prestack k, IsFullyFaithfulPullback hq (Prestack.prod.snd W D))

include hH h

/-- **Identities of pulled back sheaves are final** over tuples of colours with separate labels. -/
theorem isFinalFrom_id_fromChains_of_isSeparate {Y : FactorisationOperad.{u + 1}}
    (hY : ∀ r, (Y.colour r).isHecke = true → (Y.colour r).cluster = ⊥)
    {a : ((truncation 2).obj (localHeckeSheaves k H X)).HomotopyCategory}
    (ha : (indexFunctor (sheafFamily.proj _ _)).obj a = Y) :
    IsFinalFrom (indexFunctor (sheafFamily.proj _ _))
      (indexFunctor (middleSheaves.proj k H (spectralSpace X W)))
      (mapHomotopyCategory ((truncation 2).map (middleSheaves.fromChains k H (spectralSpace X W))))
      Y (𝟙 ((mapHomotopyCategory ((truncation 2).map
        (middleSheaves.fromChains k H (spectralSpace X W)))).obj a)) := by
  have hA := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  have hM := isCoCartesianFibration_middleSheaves (X := X) hH W
  have := hA.1
  have := hM.1
  have := quasicategory_of_innerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))
  have := quasicategory_of_innerFibration (middleSheaves.proj k H (spectralSpace X W))
  exact isFinalFrom_id_of_members (hasTuples_localHeckeSheaves hH) (hasTuples_middleSheaves hH W)
    (mapHomotopyCategory_comp_indexFunctor _ _)
    (fun _ _ _ a => KeepsTransports.keepsAt hA (middleSheaves.fromChains_proj k H _)
      (fun e _ he => isCoCartesianEdge_fromChains_app hH W he) a) ha fun b _ hz =>
    isFinalFrom_id_fromChains (leftFibrations_chains (X := X) hH).1 h
      (inferInstanceAs (Subsingleton (Fin 1))) (0 : Fin 1) (hY b) hz

/-- **Sheaves on tuples pushed forward**: a map on the sheaves on tuples that is their pullback to
the middle spaces becomes their pullback to the local Hecke spaces. -/
theorem areNaturallyEquivalentOver_automorphicPullback
    {G : middleSheaves k H (spectralSpace X W) ⟶ localHeckeSheaves k H X}
    (hG : IsRightAdjointOver (sheafFamily.proj _ _) (middleSheaves.proj k H (spectralSpace X W))
      (middleSheaves.fromChains k H (spectralSpace X W)) G)
    {T : (tupleSheaves X : SSet.{u + 1}) ⟶ middleSheaves k H (spectralSpace X W)}
    (hT : AreNaturallyEquivalentOver (middleSheaves.proj k H (spectralSpace X W))
      (automorphicPullback H X ≫ middleSheaves.fromChains k H (spectralSpace X W)) T) :
    AreNaturallyEquivalentOver (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) (T ≫ G) (automorphicPullback H X) := by
  have := (isCoCartesianFibration_middleSheaves (X := X) hH W).1
  have := quasicategory_of_innerFibration (middleSheaves.proj k H (spectralSpace X W))
  have e := CatTransfer.comp_eq_of_areNaturallyEquivalentOver hT
  obtain ⟨hi, w, h₀, h₁, hw, he⟩ := hT
  refine hG.areNaturallyEquivalentOver T _ w h₀ h₁ (hw.trans (congrArg (_ ≫ ·) e.symm)) fun b => ?_
  obtain ⟨i, hi, hib⟩ := exists_iso_component h₀ h₁ (he b)
  have key := (isFinalFrom_id_fromChains_of_isSeparate hH h (Y := b.1.1.obj 0)
    (a := HomotopyCategory.mk ((automorphicPullback H X).app _ b)) (fun r hr =>
      absurd (hr.symm.trans ((vertex_mem_fullSubcomplex_iff _).1 b.2 r)) (by decide))
        rfl).comp_iso i hib
  rw [show (middleSheaves.proj k H (spectralSpace X W)).app _ (T.app _ b) = b.1.1 from
    ConcreteCategory.congr_hom (NatTrans.congr_app e _) b]
  exact (congrArg (IsFinalFrom (indexFunctor (sheafFamily.proj _ _))
    (indexFunctor (middleSheaves.proj k H (spectralSpace X W))) (mapHomotopyCategory
      ((truncation 2).map (middleSheaves.fromChains k H (spectralSpace X W)))) _
        (a := HomotopyCategory.mk ((automorphicPullback H X).app _ b)))
          ((Category.id_comp _).trans hi)).mp key

end SatakeTheory
