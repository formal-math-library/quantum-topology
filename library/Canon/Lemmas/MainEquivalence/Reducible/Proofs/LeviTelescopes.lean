import Canon.Lemmas.MainEquivalence.Reducible.FormProducts
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LeviSheaves
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ParabolicFunctions
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ValueTelescopes

/-!
# Direct images from the local systems of a Levi subgroup

Let `P` be a parabolic subgroup of a connected reductive group `G` with Levi subgroup `M`, and let
`x` be a point of a curve.  Direct images from the local systems of `P` with a reduction to `M` at
`x` are telescopes of products with the values at `x` of the representations of the multiples of a
highest weight.  They map to direct images from the local systems of `M`.  On the terms of the
telescope these maps are contractions with the values at `x` of multiplicative forms.

## Main results

* `MainEquivalence.exists_leviTelescope`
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

omit [IsAlgClosed k] in
/-- Products of representations of `G × 𝔾ₘ` with characters as second factors are not zero. -/
theorem exteriorMul_character_ne_zero (hηL : IsClassifyingStack k _ ηL)
    {χ₁ χ₂ χ₃ : ColoursQCoh hm BL} {n : ℤ} (hχ : IsRepresentationClass ηL
      (degreeZero (characterComodule (AddMonoidAlgebra.single n (1 : k))
        (AddMonoidAlgebra.isGroupLikeElem_single_one _))) (toSkeleton χ₃))
    (p : χ₁ ⊗ χ₂ ≅ χ₃) {𝒱₁ 𝒱₂ 𝒱₃ : ColoursQCoh hm BG} {π : 𝒱₁ ⊗ 𝒱₂ ⟶ 𝒱₃} (hπ : π ≠ 0) :
    exteriorMul (pullbackColourMap hm (prod.snd BG BL)) (pullbackColourMap hm (prod.fst BG BL))
      p.hom π ≠ 0 := by
  let F := pullbackColourMap hm (prod.fst BG BL)
  let G := pullbackColourMap hm (prod.snd BG BL)
  obtain ⟨b, -⟩ := exists_isTrivialTorsorPoint k _ (isEquivalence_toAnimated k) ηL
  have : F.PreservesZeroMorphisms := inferInstanceAs (pullbackColourMap hm _).PreservesZeroMorphisms
  have : F.Faithful := faithful_pullbackColourMap_fst b
  have : (tensorLeft (G.obj χ₃)).Faithful := faithful_tensorLeft_of_isUnit (by
    rw [RK1.toSkeleton_pullbackColourMap]
    exact (isUnit_of_isRepresentationClass hηL hχ).map (pullbackClass (prod.snd BG BL)))
  exact exteriorMul_ne_zero G F p.hom hπ

/-- **Direct images from the local systems of a Levi subgroup** and telescopes: the maps from the
terms of the telescope are contractions with values at `x` of multiplicative forms. -/
theorem exists_leviTelescope (hH : IsReductive k H)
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
    (p : ∀ n, χ 1 ⊗ χ n ≅ χ (n + 1)) (i : 𝟙_ _ ≅ χ 0)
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
    [∀ M N, IsIso (aP.projectionMapRight M N)]
    {Q : ColoursQCoh hm (reducedSystems x D.ofLevi) ⥤ ColoursQCoh hm (localSystems X BG)}
    (aQ : pullbackColourMap hm (D.toWholeSystems X x) ⊣ Q)
    {R : ColoursQCoh hm (localSystems X BM) ⥤ ColoursQCoh hm (localSystems X BG)}
    (aR : pullbackColourMap hm (localSystemsMap X (D.ofLevi ≫ D.toWhole)) ⊣ R) :
    let r' : reducedSystems x D.ofLevi ⟶ localSystems X BL :=
      fibreProduct.fst _ _ ≫ localSystemsMap X m
    let v := pullbackColourMap hm (evaluationAt x BG)
    let G := pullbackColourMap hm (localSystemsMap X (prod.snd BG BL))
    let r := pullbackColourMap hm (localSystemsMap X (D.ofLevi ≫ m))
    let q := pullbackColourMap hm (localSystemsMap X (D.ofLevi ≫ D.toWhole))
    ∃ (ε : (G ⋙ tensorLeft 𝓜 ⋙ P) ⋙ q ⟶ r)
      (e : ∀ n, (pullbackColourMap hm (D.ofLevi ≫ m)).obj (χ n) ⊗
        (pullbackColourMap hm (D.ofLevi ≫ D.toWhole)).obj (𝒱 n) ⟶ 𝟙_ _), (∀ n, e n ≠ 0) ∧
      (∀ n, exteriorMul _ _ (p n).hom (π n) ≫ e (n + 1) = (e 1 ⊗ₘ e n) ≫ (λ_ _).hom) ∧
      ∀ {K : ℕ → ColoursQCoh hm (localSystems X BL)}
        (c : ∀ n, (pullbackColourMap hm (evaluationAt x BL)).obj (χ 1) ⊗ K n ≅ K (n + 1))
        (Y : ColoursQCoh hm (localSystems X BG)),
        ∃ (y : _ ⟶ Q.obj ((pullbackColourMap hm r').obj (K 0) ⊗
            (pullbackColourMap hm (D.toWholeSystems X x)).obj Y)) (b : _),
          Triangle.mk (telescopeMap.{u} (fun n => P.obj (𝓜 ⊗ G.obj (K n)) ⊗ v.obj (𝒱 n) ⊗ Y)
            fun n => imageStep G (u ≫ 𝓜 ◁ (exteriorIso (evaluationIso x (prod.fst BG BL))
              (evaluationIso x (prod.snd BG BL)) (χ 1) (𝒱 1)).hom) (c n).hom aP ▷
                (v.obj (𝒱 n) ⊗ Y) ≫ (α_ _ _ _).hom ≫
                  _ ◁ ((α_ _ _ _).inv ≫ (μ v _ _ ≫ v.map (π n)) ▷ Y)) y b ∈
            distTriang (ColoursQCoh hm (localSystems X BG)) ∧
          ∀ {N : ColoursQCoh hm (localSystems X BM)} (φ : r.obj (K 0) ⊗ q.obj Y ⟶ N) (n : ℕ),
            Sigma.ι (fun n : ULift.{u} ℕ =>
              P.obj (𝓜 ⊗ G.obj (K n.down)) ⊗ v.obj (𝒱 n.down) ⊗ Y) ⟨n⟩ ≫
              y ≫ directImageArrow (pullbackColourMapOfEq hm
                (D.toReducedSystems_comp_toWholeSystems x)).symm aQ aR
                  ((boxIso (pullbackColourMapOfEq hm (toReducedSystems_comp x D.ofLevi m rfl)).symm
                    (pullbackColourMapOfEq hm (D.toReducedSystems_comp_toWholeSystems x)).symm
                      (K 0) Y).hom ≫ φ) =
              aR.homEquiv _ _ (δ q _ _ ≫ ε.app (K n) ▷ _ ≫ contraction r q
                (chainIso (pullbackColourMap hm (evaluationAt x BL)) p i c n).hom
                  (valueForm x _ _ (e n)) Y ≫ φ) := by
  intro r' v G r q
  have hj := SatakeTheory.MainEquivalence.isInducedClassifyingMap_lift
    (ρ := graphHom (Bialgebra.Quotient.mkBialgHom (R := k)
      (attractorIdeal (innerAction T.torus) l)) g)
    (by rw [graphHom_comp_includeLeft]; exact D.isInduced_toWhole)
    (by rw [graphHom_comp_includeRight]; exact hm')
  have hO (n : ℕ) := isRepresentationClass_tensorObj hη hηL (h𝒱 n) (hχ n)
  have hp (n : ℕ) := exteriorMul_character_ne_zero hηL (hχ (n + 1)) (p n) (hπ n)
  obtain ⟨hi, 𝓡, γ, a, b, ψ, e, hγ, h, he, he', hn⟩ := exists_namedFunctions_parabolicSystems x hH
    hη hηL hηM hl hl₀ hD D hd hω hlω hj hf hv hvg hO hκ hp hα hu
  let j : D.stack ⟶ prod BG BL := prod.lift D.toWhole m
  have ha : (D.ofLevi ≫ j) ≫ prod.snd BG BL = D.ofLevi ≫ m :=
    (Category.assoc _ _ _).trans (congrArg (D.ofLevi ≫ ·) (prod.lift_snd _ _))
  have hb : (D.ofLevi ≫ j) ≫ prod.fst BG BL = D.ofLevi ≫ D.toWhole :=
    (Category.assoc _ _ _).trans (congrArg (D.ofLevi ≫ ·) (prod.lift_fst _ _))
  have hq : (fibreProduct.fst (evaluationAt x D.stack) D.ofLevi ≫ localSystemsMap X j) ≫
      localSystemsMap X (prod.fst BG BL) = D.toWholeSystems X x :=
    (Category.assoc _ _ _).trans (congrArg (fibreProduct.fst _ _ ≫ ·)
      ((localSystemsMap_comp _ _ _).symm.trans (congrArg (localSystemsMap X) (prod.lift_fst _ _))))
  have hr : (fibreProduct.fst (evaluationAt x D.stack) D.ofLevi ≫ localSystemsMap X j) ≫
      localSystemsMap X (prod.snd BG BL) = r' :=
    (Category.assoc _ _ _).trans (congrArg (fibreProduct.fst _ _ ≫ ·)
      ((localSystemsMap_comp _ _ _).symm.trans (congrArg (localSystemsMap X) (prod.lift_snd _ _))))
  have hs := toReducedSystems_comp x D.ofLevi j rfl
  have hq' := D.toReducedSystems_comp_toWholeSystems x
  have hr' := toReducedSystems_comp x D.ofLevi m rfl
  let β (n : ℕ) := boxIso (pullbackColourMapOfEq hm ha).symm (pullbackColourMapOfEq hm hb).symm
    (χ n) (𝒱 n)
  obtain ⟨ε, hε⟩ :=
    exists_telescope_valueForms x hi hγ p i π u h aP hP hq hr aQ ha hb hs hq' hr' aR hn
  refine ⟨ε, fun n => (β n).inv ≫ e n, fun n h₀ => he n ?_, fun n => ?_, hε⟩
  · exact (cancel_epi (β n).inv).1 (h₀.trans comp_zero.symm)
  · exact exteriorMul_comp_form (pullbackColourMapOfEq hm ha) (pullbackColourMapOfEq hm hb) (he' n)

end MainEquivalence

end
