import Canon.Lemmas.MainEquivalence.Hecke.Proofs.CrystalWords
import Canon.Lemmas.MainEquivalence.HighestParts.Proofs.UnipotentCharacters
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.ComparedRepresentations
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LeviSatakeMaps
import Canon.Lemmas.MainEquivalence.LeviDatum.OtherBorels

/-!
# Comparisons of words for the centraliser of a cocharacter

Let `M` be the centraliser of a dominant cocharacter of a reductive group `G`.  Words of graded
representations of the dual group of `G` and of their highest parts are compared, for the Satake
functor of `M` that belongs to that of `G`.

## Main result

* `MainEquivalence.exists_leviComparedWords`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory HopfAlgebra DerivedGeometry FDComod
  InfinityCat LanglandsStatement LanglandsSpectral LanglandsTheory SSet SatakeTheory Opposite
  SatakeTheory.MainEquivalence SatakeTheory.HeckeKernel SatakeTheory.Tori SatakeTheory.ModuleFibre
  SatakeTheory.CoarseFunctor
open ClassicalLanglands hiding schemePrestack
open DerivedGeometry.Prestack (toPoint point)
open SatakeTheory.Parabolic

namespace MainEquivalence

attribute [local instance] quasicategory_dgAlgebra

variable {k H Λ Hd A B : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hG : IsReductive k H) {P : Pinning k H Λ} (hGd : IsReductive k Hd)
  {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd) {BG BM : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj} (hη : IsClassifyingStack k Hd η)
  {θ : X.left.Modules} (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
  (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  -- the parabolic subgroup of the dual group
  {l : Module.Dual ℤ Λ →+ ℤ} {π : Hd →ₐc[k] A} {ι : A →ₐc[k] B} {ρ : B →ₐc[k] A}
  {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ} (hD : IsLeviDatum Pd.torus l π ι ρ ζ)
  {ηM : classifyingPoints k B ⟶ BM.obj} (hηM : IsClassifyingStack k B ηM)
  (x : point k ⟶ schemeDeRham X)
  -- the Levi subgroup of `G`
  {μ : Module.Dual ℤ Λ} (hμ : P.IsDominant μ.toAddMonoidHom)
  {Pd' : Pinning k B (Module.Dual ℤ Λ)} (hdual' : (leviPinning hG P hμ).IsDual Pd')
  (hPd' : Pd'.torus.comp (ι.comp π) = Pd.torus)
  -- the character of the parabolic subgroup
  (hl : Pd.IsDominant l) (hlr : Pd.toBorelTorus.radicalCoroots l = l)
  (hlμ : ∀ α ∈ Pd.positiveRoots, ∀ c, Pd.IsCoroot α c → (l α = 0 ↔ c μ = 0))
  {d : Hd} {g : GroupLike k (ParabolicFunctions Pd.torus l)} (hd : IsCellFunction Pd.torus l d g)
  (hg : IsGroupLikeElem k (ι (π d)))
  -- the other Borel subgroup
  {I Y : Type u} [Finite I] [AddCommGroup Y] {D : RootDatum I Λ Y} [D.IsReduced]
  (R : RootDecomposition P.torus D) {b : D.Base} (hb₀ : ∀ j ∈ b.support, μ (D.root j) ≤ 0)
  (hb : leviBorelTorus hG (R.toBorelTorus P.isMaximalTorus b) μ.toAddMonoidHom =
    leviBorelTorus hG P.toBorelTorus μ.toAddMonoidHom)
  -- the Satake functor of the Levi subgroup
  {S' : representationFamily X BM ⟶ (automorphicFamily k
    (H ⧸ fixedIdeal (innerAction P.torus) μ.toAddMonoidHom) X : SSet.{u + 1})}
  (hS' : IsSatakeMap (leviPinning hG P hμ).toBorelTorus Pd'.toBorelTorus ηM S')
  {Qd : Pinning k Hd (Module.Dual ℤ Λ)} (hQt : Qd.torus = Pd.torus)
  (hQ : (R.toPinning P.isMaximalTorus b).IsDual Qd)
  (hSS : IsLeviSatake (R.toPinning P.isMaximalTorus b) (leviPinning hG P hμ) (-μ.toAddMonoidHom)
    (Bialgebra.Quotient.mkBialgHom (R := k) _) Qd Pd' η ηM θ S S')
  -- the lines
  {L : StackLine (bunStack X (hopfGroup k H))} {L' : StackLine (bunStack X (hopfGroup k
    (H ⧸ fixedIdeal (innerAction P.torus) μ.toAddMonoidHom)))}
  {hp : ∀ a ∈ fixedIdeal (innerAction (R.toPinning P.isMaximalTorus b).torus) (-μ.toAddMonoidHom),
    Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal (innerAction P.torus) μ.toAddMonoidHom) a =
      0}
  (ε : StackLine.Iso (L'.tensor ((radicalLine _ hp hθ).tensor (radicalLine _ hp hθ)))
    (L.pullback (bunHopfMap X (Bialgebra.Quotient.mkBialgHom (R := k)
      (fixedIdeal (innerAction P.torus) μ.toAddMonoidHom)))))
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L'}
  {hχ' : IsDetRatio χ'} (hlG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hlM : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ')))
  (hl₁ : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hl₁' : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k)
    (H := H ⧸ fixedIdeal (innerAction P.torus) μ.toAddMonoidHom) (X := X))))
  (hF : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  (hF' : IsCoCartesianFibration (globalAutomorphicFamily.proj χ' hχ'))
  (z : RepresentationsAlone hχ S) (z' : RepresentationsAlone hχ' S')
  -- the highest parts and the dual sheaves
  (D₀ : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k l).comp Pd.torus) (ι.comp π))
  {G : _} (hR : IsRealisation η G) {G' : _} (hR' : IsRealisation ηM G')
  {V : (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp
    Pd.torus)).FullSubcategoryᵒᵖ ⥤ sheafColours BG} [V.Braided]
  (hV : DualPairing (levelValues _ ⋙ hR.sheaves) V)
  {V' : (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp
    Pd.torus)).FullSubcategoryᵒᵖ ⥤ sheafColours BM} [V'.Braided]
  (hV' : DualPairing (D₀.functor ⋙ hR'.sheaves) V')
  -- the shifts
  {J : Discrete ℕ ⥤ sheafColours (point k)} [J.Monoidal]
  (hJ : ∀ n, ∃ E, Nonempty (E ⊗ J.obj n ≅ 𝟙_ _))
  (hJ' : ∀ (Y : Prestack k) (n : ℕ) (M N : Prestack.qcohHo.obj (op Y)),
    IsShift (Prestack.QCoh Y : SSet.{u + 1}) n M.as.as N.as.as →
      Nonempty ((toSheafColours Y).obj M ⊗ (colourPullback (toPoint Y)).obj (J.obj ⟨n⟩) ≅
        (toSheafColours Y).obj N))
  -- a label with an invertible highest part
  {V₀ : (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp
    Pd.torus)).FullSubcategory} {q : ℕ} (hV₀ : HasWeight (degreeCocharacter k Hd) q V₀.obj)
  (hq : 0 < q) (i₀ : D₀.functor.obj V₀ ≅ characterObj _ hg)

include hGd hdual hη hθω hS hD hηM hdual' hPd' hl hlr hlμ hd hb₀ hb hS' hQt hQ hSS hV hV' hJ hJ' hV₀
  hq i₀ in
/-- **Comparisons of words** for the centraliser of a cocharacter. -/
theorem exists_leviComparedWords :
    ∃ (W : FDComod.{u, u} k (H ⧸ fixedIdeal (innerAction P.torus) μ.toAddMonoidHom)) (ω : Λ),
      Module.finrank k W = 1 ∧ FDComod.weightSpace (leviPinning hG P hμ).torus W ω = ⊤ ∧
      (∀ ν : Module.Dual ℤ Λ, ν ω = -l ν) ∧
      ∃ κ : LabelWord.ComparedWords (z'.readings (sourceSatakeReadings ε hS'.1 hlG hlM hl₁' hF'))
          (z.readings (inducedSatakeReadings ε hS.1 hlG hlM hl₁ hF)) (representationColours X BM)
          (representationColours X BG) V' V J (fun w a => HasDegree (x := x) a w) V₀ q,
        ∀ {w : ℕ} {a} (h : HasDegree a w), (κ.word h).IsIsoLosing hlG hlM W w := by
  have := hD.finiteType
  have := hD.connectedSpace
  have : Algebra.FiniteType k (H ⧸ fixedIdeal (innerAction P.torus) μ.toAddMonoidHom) :=
    .of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
  have hπ : Function.Surjective (Bialgebra.Quotient.mkBialgHom (R := k)
    (fixedIdeal (innerAction P.torus) μ.toAddMonoidHom)) := Ideal.Quotient.mk_surjective
  have hP : (leviPinning hG P hμ).torus.comp (Bialgebra.Quotient.mkBialgHom (R := k)
    (fixedIdeal (innerAction P.torus) μ.toAddMonoidHom)) = P.torus := DFunLike.ext _ _ fun _ => rfl
  have hμ' : (R.toPinning P.isMaximalTorus b).IsDominant (-μ.toAddMonoidHom) :=
    (R.toPinning P.isMaximalTorus b).toBorelTorus.isDominant_of_forall_simpleRoots hG fun β hβ => by
      obtain ⟨j, hj, rfl⟩ := (R.hasBasedRootDatum_toPinning P.isMaximalTorus b).image_support.ge hβ
      exact neg_nonneg.2 (hb₀ j hj)
  have hpos : (leviPinning hG P hμ).positiveRoots =
      {α ∈ (R.toPinning P.isMaximalTorus b).positiveRoots | μ α = 0} := by
    have h := positiveRoots_leviBorelTorus hG (R.toBorelTorus P.isMaximalTorus b) μ.toAddMonoidHom
    rw [hb] at h
    exact h
  have hpos' : (leviPinning hG P hμ).positiveRoots =
      {α ∈ (R.toPinning P.isMaximalTorus b).positiveRoots | (-μ.toAddMonoidHom) α = 0} :=
    hpos.trans (Set.ext fun α => and_congr_right fun _ => neg_eq_zero.symm)
  have hker : RingHom.ker (Bialgebra.Quotient.mkBialgHom (R := k)
      (fixedIdeal (innerAction P.torus) μ.toAddMonoidHom)) =
        fixedIdeal (innerAction (R.toPinning P.isMaximalTorus b).torus) (-μ.toAddMonoidHom) :=
    Ideal.mk_ker.trans (show fixedIdeal (innerAction P.torus) (-μ.toAddMonoidHom) =
      fixedIdeal (innerAction P.torus) μ.toAddMonoidHom by simp [fixedIdeal]).symm
  have hl₀ (ν) (hν : Pd.IsDominantWeight ν) : 0 ≤ l ν := by
    rw [← hlr]
    exact finsum_mem_induction (fun c : Module.Dual ℤ Λ →+ ℤ => 0 ≤ c ν) le_rfl
      (fun _ _ => add_nonneg) fun c ⟨α, hα, _, hc⟩ => hν c ⟨α, hα, hc⟩
  have hM := isReductive_levi hG P.toBorelTorus μ.toAddMonoidHom
  have h₁ := isDominant_neg_of_isDual hG hGd hdual hQ rfl hμ hμ' hpos hl hlr hlμ
    (hD.isReductive hGd) hdual'
  refine (exists_unipotentCharacter hG hμ' hπ hker hP hpos').elim fun W hW =>
    ⟨W, _, hW.1, hW.2, h₁.2.2.2, ?_⟩
  exact exists_comparedRepresentations
    (H' := H ⧸ fixedIdeal (innerAction P.torus) μ.toAddMonoidHom) (K := representationColours X BG)
    (K' := representationColours X BM) x hG hM hμ' hπ hker hP hpos' hGd (hD.isReductive hGd) hl hl₀
    hD D₀ hPd' h₁.1 hQt h₁.2.2.1 h₁.2.1 h₁.2.2.2 hQ hdual' hη hηM hθ hθω
    (isSatakeMap_of_isDual hG hGd hdual hQ rfl hQt hS) hS' hSS ε rfl hlG hlM hl₁ hl₁' hF hF' z z'
    hW.1 hW.2 hR hR' hV hV' hJ hJ' rfl rfl hV₀ hq hd hg i₀

end MainEquivalence

end
