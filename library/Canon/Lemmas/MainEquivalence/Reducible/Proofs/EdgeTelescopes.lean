import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ParabolicTelescopes
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.KilledColours

/-!
# Direct images from the local systems of a parabolic subgroup

The telescopes of `ParabolicTelescopes` for the homotopy categories of sheaves: a sheaf on the local
systems of a parabolic subgroup with a reduction at a point is known from its class.

## Main results

* `MainEquivalence.exists_telescope_directImage`: the theorem.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  SSet Simplicial InfinityCat MonoidalCategory Pretriangulated HopfAlgebra SatakeTheory
  Triangulated.CompactThick
open LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
  SatakeTheory.DerivedFoundations SatakeTheory.Parabolic SatakeTheory.Tori PositiveGradedBialgebra
open scoped TensorProduct

namespace MainEquivalence

section Adjunction

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Y Z : Prestack k}

/-- Direct images of sheaves as a functor between colours. -/
def coloursAdjunction {q : Y ⟶ Z} {R} (a : hoPull q ⊣ R) : pullbackColourMap hm q ⊣
    (CoarseFunctor.toColours hm Y).inv ⋙ R ⋙ CoarseFunctor.toColours hm Z :=
  let K := CoarseFunctor.toColours hm Y
  let L := CoarseFunctor.toColours hm Z
  ((L.asEquivalence.symm.toAdjunction.comp a).comp K.asEquivalence.toAdjunction).ofNatIsoLeft
    (Functor.isoWhiskerLeft L.inv (toColoursPull hm q) ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight L.asEquivalence.counitIso _ ≪≫ Functor.leftUnitor _)

end Adjunction

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {H B Λ : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] [CommRing B] [HopfAlgebra k B] [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {T : BorelTorus k H Λ} {l : Λ →+ ℤ} {d : H}
  {g : GroupLike k (ParabolicFunctions T.torus l)} [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (x : point k ⟶ schemeDeRham X) {BG BL BM Z : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj} {ηL : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ BL.obj}
  {ηM : classifyingPoints k B ⟶ BM.obj} {ι : ParabolicFunctions T.torus l →ₐc[k] B}
  {ρ : B →ₐc[k] ParabolicFunctions T.torus l} {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ}

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours hasCoproductsColours

/-- **Direct images from the local systems of a parabolic subgroup** with a reduction at `x` are
telescopes of multiples of direct images from the local systems of `G × 𝔾ₘ`. -/
theorem exists_telescope_directImage (hH : IsReductive k H) (hη : IsClassifyingStack k H η)
    (hl : T.IsDominant l) (hl₀ : ∃ α ∈ T.roots, l α ≠ 0) (hd : IsCellFunction T.torus l d g) {ω : Λ}
    (hω : T.torus d = AddMonoidAlgebra.single ω 1)
    (hlω : ∀ α ∈ T.positiveRoots, ∀ c, T.IsCoroot α c → (l α = 0 ↔ c ω = 0))
    (hηL : IsClassifyingStack k _ ηL)
    -- the cone
    {ζ' : (ClassicalPrestack.quotient (affineAction (invariantCoaction
      (graphHom (Bialgebra.Quotient.mkBialgHom (R := k)
        (attractorIdeal (innerAction T.torus) l)) g)))).animatedPoints ⟶ Z.obj}
    {f : Z ⟶ prod BG BL} (hf : IsAffineQuotient (productClassifyingMap η ηL) _ ζ' f)
    {𝓜 : ColoursQCoh hm (localSystems X (prod BG BL))}
    {α : (pullbackColourMap hm (localSystemsMap X f)).obj 𝓜 ⟶ 𝟙_ _}
    (hα : ∀ N, Function.Bijective fun φ : N ⟶ 𝓜 =>
      (pullbackColourMap hm (localSystemsMap X f)).map φ ≫ α)
    {P : ColoursQCoh hm (localSystems X (prod BG BL)) ⥤ ColoursQCoh hm (localSystems X BG)}
    (aP : pullbackColourMap hm (localSystemsMap X (prod.fst BG BL)) ⊣ P)
    -- the parabolic subgroup
    (hηM : IsClassifyingStack k B ηM) (hD : IsLeviDatum T.torus l
      (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction T.torus) l)) ι ρ ζ)
    (D : ParabolicStack
      (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction T.torus) l)) ι ρ η ηM)
    {m : D.stack ⟶ BL} (hm' : IsInducedClassifyingMap (groupLikeHom g⁻¹) D.toStack ηL m)
    -- the multiples of the highest weight
    {V : ℕ → FDComod.{u, u} k H} [∀ n, Simple (V n)] {v : ∀ n, V n} (hv : ∀ n, v n ≠ 0)
    (hvg : ∀ n, (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction T.torus) l)).toLinearMap.lTensor
      (V n) ((V n).coact (v n)) =
        v n ⊗ₜ[k] ((g ^ n : GroupLike k _) : ParabolicFunctions T.torus l))
    {𝒱 : ℕ → ColoursQCoh hm BG}
    (h𝒱 : ∀ n, IsRepresentationClass η (degreeZero (V n)) (toSkeleton (𝒱 n)))
    {χ : ℕ → ColoursQCoh hm BL} (hχ : ∀ n : ℕ, IsRepresentationClass ηL
      (degreeZero (characterComodule (AddMonoidAlgebra.single (n : ℤ) (1 : k))
        (AddMonoidAlgebra.isGroupLikeElem_single_one _))) (toSkeleton (χ n)))
    -- direct images
    {R : StableHomotopy (isStableCategory_qcoh (reducedSystems x D.ofLevi)) ⥤
      StableHomotopy (isStableCategory_qcoh (localSystems X BG))}
    (aR : hoPull (D.toWholeSystems X x) ⊣ R)
    (K : StableHomotopy (isStableCategory_qcoh (localSystems X BL)))
    (Y : ColoursQCoh hm (localSystems X BG))
    {M : StableHomotopy (isStableCategory_qcoh (reducedSystems x D.ofLevi))}
    (hM : sheafClass M.as.as = pullbackClass (fibreProduct.fst _ _ ≫ localSystemsMap X m :
      reducedSystems x D.ofLevi ⟶ _) (sheafClass K.as.as) *
        pullbackClass (D.toWholeSystems X x) (toSkeleton Y)) :
    let v := pullbackColourMap hm (evaluationAt x BG)
    let v' := pullbackColourMap hm (evaluationAt x BL)
    let G := pullbackColourMap hm (localSystemsMap X (prod.snd BG BL))
    ∃ (T : ColoursQCoh hm (localSystems X BG)) (s : _) (a : _ ⟶ T) (b : _ ⟶ _),
      Triangle.mk (telescopeMap.{u} (fun n => P.obj (𝓜 ⊗ G.obj (v'.obj (χ n) ⊗
        (CoarseFunctor.toColours hm _).obj K)) ⊗ v.obj (𝒱 n) ⊗ Y) s) a b ∈
          distTriang (ColoursQCoh hm (localSystems X BG)) ∧
        Nonempty (R.obj M ≅ (CoarseFunctor.toColours hm _).inv.obj T) := by
  intro v v' G
  obtain ⟨s, a, b, h⟩ := exists_telescope_parabolicSystems x hH hη hl hl₀ hd hω hlω hηL hf hα aP hηM
    hD D hm' hv hvg h𝒱 hχ (coloursAdjunction aR) ((CoarseFunctor.toColours hm _).obj K) Y
  refine ⟨_, s, a, b, h, ?_⟩
  let C := CoarseFunctor.toColours hm (reducedSystems x D.ofLevi)
  let C' := CoarseFunctor.toColours hm (localSystems X BG)
  have e : toSkeleton (C.obj M) = toSkeleton ((pullbackColourMap hm (fibreProduct.fst _ _ ≫
      localSystemsMap X m : reducedSystems x D.ofLevi ⟶ _)).obj
        ((CoarseFunctor.toColours hm _).obj K) ⊗
          (pullbackColourMap hm (D.toWholeSystems X x)).obj Y) := by
    rw [Skeleton.toSkeleton_tensorObj, LanglandsSpectral.RK1.toSkeleton_pullbackColourMap,
      LanglandsSpectral.RK1.toSkeleton_pullbackColourMap]
    exact hM
  obtain ⟨i⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 e
  exact ⟨R.mapIso (C.asEquivalence.unitIso.app M ≪≫ C.inv.mapIso i) ≪≫
    C'.asEquivalence.unitIso.app _⟩

end MainEquivalence

end
