import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.FixedSections
import Canon.Lemmas.MainEquivalence.ParabolicComodules.SemiInvariantProducts
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ParabolicImages

/-!
# Telescopes on the local systems of a reductive group

Let `P` be a parabolic subgroup of a connected reductive group `G` with Levi subgroup `M`, let `x`
be a point of a curve and `𝓜` the functions on the local systems with values in the cone of a
highest weight vector.  Direct images from the local systems of `P` with a reduction to `M` at `x`
are telescopes of products of direct images of multiples of `𝓜` with the values at `x` of the
representations of the multiples of the highest weight.

## Main results

* `MainEquivalence.exists_telescope_parabolicSystems`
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

section Characters

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {BL : Prestack k}
  {ηL : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ BL.obj}

/-- The sheaves of the powers of the character of the multiplicative group multiply. -/
theorem nonempty_characters_iso (hηL : IsClassifyingStack k _ ηL) {χ : ℕ → ColoursQCoh hm BL}
    (hχ : ∀ n : ℕ, IsRepresentationClass ηL (degreeZero (characterComodule
      (AddMonoidAlgebra.single (n : ℤ) (1 : k)) (AddMonoidAlgebra.isGroupLikeElem_single_one _)))
        (toSkeleton (χ n))) :
    (∀ n, Nonempty (χ 1 ⊗ χ n ≅ χ (n + 1))) ∧ Nonempty (𝟙_ _ ≅ χ 0) := by
  obtain ⟨E, hE⟩ := exists_weightClass hηL
  have h (n : ℕ) : toSkeleton (χ n) = E (.ofAdd n) :=
    (hχ n).unique hηL (hE n _ (isWeightLine_characterComodule _))
  refine ⟨fun n => CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 ?_,
    CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 ?_⟩
  · rw [Skeleton.toSkeleton_tensorObj, h, h, h, ← map_mul, ← ofAdd_add, add_comm, Nat.cast_add]
  · rw [h, Nat.cast_zero, ofAdd_zero, map_one]
    rfl

end Characters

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
telescopes of multiples of direct images from the local systems of `G × 𝔾ₘ`. -/
theorem exists_telescope_parabolicSystems (hH : IsReductive k H) (hη : IsClassifyingStack k H η)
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
    {Q : ColoursQCoh hm (reducedSystems x D.ofLevi) ⥤ ColoursQCoh hm (localSystems X BG)}
    (aQ : pullbackColourMap hm (D.toWholeSystems X x) ⊣ Q) (K : ColoursQCoh hm (localSystems X BL))
    (Y : ColoursQCoh hm (localSystems X BG)) :
    let v := pullbackColourMap hm (evaluationAt x BG)
    let v' := pullbackColourMap hm (evaluationAt x BL)
    let G := pullbackColourMap hm (localSystemsMap X (prod.snd BG BL))
    ∃ (s : _) (a : _ ⟶ Q.obj ((pullbackColourMap hm (fibreProduct.fst _ _ ≫ localSystemsMap X m :
        reducedSystems x D.ofLevi ⟶ _)).obj K ⊗
          (pullbackColourMap hm (D.toWholeSystems X x)).obj Y)) (b : _ ⟶ _),
      Triangle.mk (telescopeMap.{u}
        (fun n => P.obj (𝓜 ⊗ G.obj (v'.obj (χ n) ⊗ K)) ⊗ v.obj (𝒱 n) ⊗ Y) s) a b ∈
          distTriang (ColoursQCoh hm (localSystems X BG)) := by
  intro v v' G
  have : Algebra.Smooth k (AddMonoidAlgebra k ℤ) := (isReductive_addMonoidAlgebra k ℤ).1
  have : Algebra.FiniteType k (H ⊗[k] AddMonoidAlgebra k ℤ) :=
    .trans (S := H) inferInstance inferInstance
  have hΓ := isClassifyingStack_productClassifyingMap hη hηL
  have := IsSmoothProjectiveCurve.connectedSpace X.hom
  have := geometricallyConnected_of_isAlgClosed X.hom
  -- products
  choose π' hπ' using fun n => exists_product_of_semiInvariant hH hl (hv 1) (hvg 1) (hv n) (hvg n)
    (hv (n + 1)) (by rw [← pow_add, add_comm 1 n]; exact hvg (n + 1))
  choose π hπ using fun n => exists_product_ne_zero hη (hπ' n) (h𝒱 1) (h𝒱 n) (h𝒱 (n + 1))
  obtain ⟨hχ', ⟨e⟩⟩ := nonempty_characters_iso hηL hχ
  let p (n : ℕ) := (hχ' n).some
  -- the vector on the cone
  obtain ⟨κ, hκ⟩ := hf.exists_section_of_graphHom hη hηL (hv 1) (hvg 1)
    (isRepresentationClass_tensorObj hη hηL (h𝒱 1) (hχ 1))
  have hf' := hasPerfectFibres_of_isAffineMorphism
    (isAffineMorphism_localSystemsMap (X := X) hf.leftFibrations_points (hf.isAffineMorphism hΓ))
  obtain ⟨u, hu⟩ := (bijective_functionsMap hf' hα _ _).2 (α ≫ valueVector x κ)
  -- direct images
  have hP' := hasPerfectFibres_localSystemsMap_fst (X := X) (V := BG)
    (isPerfectArtinStack_localSystems (isReductive_addMonoidAlgebra k ℤ) hηL)
  have hP := preservesCoproducts_directImage hP' aP
  have hP'' (M N) := isIso_projectionMapRight_of_hasPerfectFibres hP' aP M N
  let c (n : ℕ) : v'.obj (χ 1) ⊗ v'.obj (χ n) ⊗ K ≅ v'.obj (χ (n + 1)) ⊗ K :=
    (α_ _ _ _).symm ≪≫ whiskerRightIso (Functor.Monoidal.μIso v' _ _ ≪≫ v'.mapIso (p n)) K
  obtain ⟨z, -, hz⟩ := exists_naturalTelescope_parabolicSystems x hH hη hηL hηM hl hl₀ hD D hd hω
    hlω hm' hf hv hvg h𝒱 hπ hχ p e hκ hα hu aP hP c aQ
  obtain ⟨b, hb⟩ := hz Y
  let i : v'.obj (χ 0) ⊗ K ≅ K :=
    whiskerRightIso ((v'.mapIso e).symm ≪≫ (Functor.Monoidal.εIso v').symm) K ≪≫ λ_ K
  exact ⟨_, _, exists_telescope_of_iso hb (fun _ => Iso.refl _)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    (Q.mapIso (whiskerRightIso ((pullbackColourMap hm _).mapIso i) _))⟩

end MainEquivalence

end
