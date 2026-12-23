import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ExteriorClasses
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ExteriorTelescopes
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ParabolicFunctions

/-!
# Direct images from the local systems of a parabolic subgroup

Let `P` be a parabolic subgroup of a connected reductive group `G` with Levi subgroup `M`, and let
`x` be a point of a curve.  The cone of a highest weight vector is a stack over the classifying
stack of `G × 𝔾ₘ`.  Let `𝓜` be the functions on the local systems with values in the cone.

The functions on the local systems of `P` with a reduction to `M` at `x` are the telescope of the
products of `𝓜` with the values at `x` of the representations of the multiples of the highest
weight.  So direct images to the local systems of `G` are telescopes, too.  Their terms are products
of these values with direct images from the local systems of `G × 𝔾ₘ`.

## Main results

* `MainEquivalence.exists_naturalTelescope_parabolicSystems`: the direct images.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  SSet Simplicial InfinityCat MonoidalCategory Pretriangulated Functor.LaxMonoidal
  Functor.OplaxMonoidal HopfAlgebra SatakeTheory Triangulated.CompactThick
open LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
  SatakeTheory.DerivedFoundations SatakeTheory.Parabolic SatakeTheory.Tori PositiveGradedBialgebra
open scoped TensorProduct

namespace MainEquivalence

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
  additiveShiftColours pretriangulatedColours hasCoproductsColours commShiftPullback
  isTriangulated_pullbackColourMap monoidalPreadditiveColours

/-- **Direct images from the local systems of a parabolic subgroup** with a reduction at `x` are
telescopes on the local systems of `G`, naturally. -/
theorem exists_naturalTelescope_parabolicSystems (hH : IsReductive k H)
    (hη : IsClassifyingStack k H η) (hηL : IsClassifyingStack k _ ηL)
    (hηM : IsClassifyingStack k B ηM)
    -- the parabolic subgroup and its character
    (hl : T.IsDominant l) (hl₀ : ∃ α ∈ T.roots, l α ≠ 0)
    (hD : IsLeviDatum T.torus l
      (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction T.torus) l)) ι ρ ζ)
    (D : ParabolicStack
      (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction T.torus) l)) ι ρ η ηM)
    (hd : IsCellFunction T.torus l d g) {ω : Λ} (hω : T.torus d = AddMonoidAlgebra.single ω 1)
    (hlω : ∀ α ∈ T.positiveRoots, ∀ c, T.IsCoroot α c → (l α = 0 ↔ c ω = 0)) {m : D.stack ⟶ BL}
    (hm' : IsInducedClassifyingMap (groupLikeHom g⁻¹) D.toStack ηL m)
    -- the cone
    {ζ' : (ClassicalPrestack.quotient (affineAction (invariantCoaction
      (graphHom (Bialgebra.Quotient.mkBialgHom (R := k)
        (attractorIdeal (innerAction T.torus) l)) g)))).animatedPoints ⟶ Z.obj}
    {f : Z ⟶ prod BG BL} (hf : IsAffineQuotient (productClassifyingMap η ηL) _ ζ' f)
    -- the multiples of the highest weight
    {V : ℕ → FDComod.{u, u} k H} [∀ n, Simple (V n)] {v : ∀ n, V n} (hv : ∀ n, v n ≠ 0)
    (hvg : ∀ n, (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction T.torus) l)).toLinearMap.lTensor
      (V n) ((V n).coact (v n)) =
        v n ⊗ₜ[k] ((g ^ n : GroupLike k _) : ParabolicFunctions T.torus l))
    {𝒱 : ℕ → ColoursQCoh hm BG}
    (h𝒱 : ∀ n, IsRepresentationClass η (degreeZero (V n)) (toSkeleton (𝒱 n)))
    {π : ∀ n, 𝒱 1 ⊗ 𝒱 n ⟶ 𝒱 (n + 1)} (hπ : ∀ n, π n ≠ 0) {χ : ℕ → ColoursQCoh hm BL}
    (hχ : ∀ n : ℕ, IsRepresentationClass ηL (degreeZero (characterComodule
      (AddMonoidAlgebra.single (n : ℤ) (1 : k)) (AddMonoidAlgebra.isGroupLikeElem_single_one _)))
        (toSkeleton (χ n)))
    (p : ∀ n, χ 1 ⊗ χ n ≅ χ (n + 1)) (e : 𝟙_ _ ≅ χ 0)
    {κ : 𝟙_ _ ⟶ (pullbackColourMap hm f).obj ((pullbackColourMap hm (prod.snd BG BL)).obj (χ 1) ⊗
      (pullbackColourMap hm (prod.fst BG BL)).obj (𝒱 1))} (hκ : κ ≠ 0)
    -- functions on the local systems on the cone
    {𝓜 : ColoursQCoh hm (localSystems X (prod BG BL))}
    {α : (pullbackColourMap hm (localSystemsMap X f)).obj 𝓜 ⟶ 𝟙_ _}
    (hα : ∀ N, Function.Bijective fun φ : N ⟶ 𝓜 =>
      (pullbackColourMap hm (localSystemsMap X f)).map φ ≫ α)
    {u : 𝓜 ⟶ 𝓜 ⊗ (pullbackColourMap hm (evaluationAt x _)).obj
      ((pullbackColourMap hm (prod.snd BG BL)).obj (χ 1) ⊗
        (pullbackColourMap hm (prod.fst BG BL)).obj (𝒱 1))}
    (hu : (pullbackColourMap hm (localSystemsMap X f)).map u ≫ functionsMap α _ =
      α ≫ valueVector x κ)
    -- direct images
    {P : ColoursQCoh hm (localSystems X (prod BG BL)) ⥤ ColoursQCoh hm (localSystems X BG)}
    (aP : pullbackColourMap hm (localSystemsMap X (prod.fst BG BL)) ⊣ P)
    (hP : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) P)
    [∀ M N, IsIso (aP.projectionMapRight M N)] {K : ℕ → ColoursQCoh hm (localSystems X BL)}
    (c : ∀ n, (pullbackColourMap hm (evaluationAt x BL)).obj (χ 1) ⊗ K n ≅ K (n + 1))
    {Q : ColoursQCoh hm (reducedSystems x D.ofLevi) ⥤ ColoursQCoh hm (localSystems X BG)}
    (aQ : pullbackColourMap hm (D.toWholeSystems X x) ⊣ Q) :
    let q := D.toWholeSystems X x
    let r : reducedSystems x D.ofLevi ⟶ localSystems X BL :=
      fibreProduct.fst _ _ ≫ localSystemsMap X m
    let v := pullbackColourMap hm (evaluationAt x BG)
    let G := pullbackColourMap hm (localSystemsMap X (prod.snd BG BL))
    let s (n : ℕ) (Y : ColoursQCoh hm (localSystems X BG)) :=
      imageStep G (u ≫ 𝓜 ◁ (exteriorIso (evaluationIso x (prod.fst BG BL))
        (evaluationIso x (prod.snd BG BL)) (χ 1) (𝒱 1)).hom) (c n).hom aP ▷ (v.obj (𝒱 n) ⊗ Y) ≫
          (α_ _ _ _).hom ≫ _ ◁ ((α_ _ _ _).inv ≫ (μ v _ _ ≫ v.map (π n)) ▷ Y)
    ∃ z : ∀ n, tensorLeft (v.obj (𝒱 n)) ⋙ tensorLeft (P.obj (𝓜 ⊗ G.obj (K n))) ⟶
        pullbackColourMap hm q ⋙ tensorLeft ((pullbackColourMap hm r).obj (K 0)) ⋙ Q,
      (∀ n Y, s n Y ≫ (z (n + 1)).app Y = (z n).app Y) ∧
        ∀ Y, ∃ b, Triangle.mk (telescopeMap.{u} (fun n => P.obj (𝓜 ⊗ G.obj (K n)) ⊗ v.obj (𝒱 n) ⊗ Y)
          fun n => s n Y) (Sigma.desc fun n => (z n.down).app Y) b ∈
            distTriang (ColoursQCoh hm (localSystems X BG)) := by
  have hj := SatakeTheory.MainEquivalence.isInducedClassifyingMap_lift
    (ρ := graphHom (Bialgebra.Quotient.mkBialgHom (R := k)
      (attractorIdeal (innerAction T.torus) l)) g)
    (by rw [graphHom_comp_includeLeft]; exact D.isInduced_toWhole)
    (by rw [graphHom_comp_includeRight]; exact hm')
  let F := pullbackColourMap hm (prod.fst BG BL)
  let G := pullbackColourMap hm (prod.snd BG BL)
  have hO (n : ℕ) := isRepresentationClass_tensorObj hη hηL (h𝒱 n) (hχ n)
  have hp (n : ℕ) : exteriorMul G F (p n).hom (π n) ≠ 0 := by
    obtain ⟨b, -⟩ := exists_isTrivialTorsorPoint k _ (isEquivalence_toAnimated k) ηL
    have : F.PreservesZeroMorphisms :=
      inferInstanceAs (pullbackColourMap hm _).PreservesZeroMorphisms
    have : F.Faithful := faithful_pullbackColourMap_fst b
    have : (tensorLeft (G.obj (χ (n + 1)))).Faithful := faithful_tensorLeft_of_isUnit (by
      rw [RK1.toSkeleton_pullbackColourMap]
      exact (isUnit_of_isRepresentationClass hηL (hχ _)).map (pullbackClass (prod.snd BG BL)))
    exact exteriorMul_ne_zero G F (p n).hom (hπ n)
  obtain ⟨hi, 𝓡, γ, a, b, _, _, hγ, h, -⟩ := exists_namedFunctions_parabolicSystems x hH hη hηL hηM
    hl hl₀ hD D hd hω hlω hj hf hv hvg hO hκ hp hα hu
  refine exists_telescope_exterior x hi hγ p e π u h aP hP c ?_ ?_ aQ
  · exact (Category.assoc _ _ _).trans (congrArg (fibreProduct.fst _ _ ≫ ·)
      ((localSystemsMap_comp _ _ _).symm.trans (congrArg (localSystemsMap X) (prod.lift_fst _ _))))
  · exact (Category.assoc _ _ _).trans (congrArg (fibreProduct.fst _ _ ≫ ·)
      ((localSystemsMap_comp _ _ _).symm.trans (congrArg (localSystemsMap X) (prod.lift_snd _ _))))

end MainEquivalence

end
