import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.Functions
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.LinearlyReductive
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.RepresentationSections
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.SplitPart
import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.LocalSystemsAffine
import Canon.Lemmas.MainEquivalence.LeviDatum.Dominant
import Canon.Lemmas.MainEquivalence.LeviDatum.StandardForm
import Canon.Lemmas.MainEquivalence.Parabolic.LeviData
import Canon.Lemmas.MainEquivalence.ParabolicComodules.FixedVectors
import Canon.Lemmas.MainEquivalence.ParabolicComodules.Proofs.ExteriorCharacters
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ReducedPush
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ReducedSystems

/-!
# Reductions at a point are affine over the local systems of a reductive group

Let `P` be a parabolic subgroup of a connected reductive group `G` with Levi subgroup `M`, and let
`x` be a point of a curve.  The local systems of `P` with a reduction to `M` at `x` are affine over
the local systems of a connected reductive group `Γ` with a homomorphism from `P`.

If the one-parameter group of `P` is not central, then `Γ = G × 𝔾ₘ`: the classifying stack of `P` is
the part of the quotient of a cone where a section of a vector bundle splits, and at a local system
the section is horizontal, so it is enough that it splits at `x`.  The classifying stack of `M` is
affine over that of `Γ`, so over the quotient of the cone.  If the one-parameter group is central,
then `P = M = G = Γ`.

## Main results

* `MainEquivalence.exists_openPart_of_isLeviDatum`: the classifying stack of `P` is open in a stack
  that is affine over the classifying stack of `Γ`.
* `MainEquivalence.exists_isAffineMorphism_reducedSystems`: the reductions at a point.
* `MainEquivalence.exists_push_toWholeSystems`: direct images from them keep coproducts.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  SSet Opposite Simplicial InfinityCat MonoidalCategory
open LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory
  SatakeTheory.CoarseFunctor SatakeTheory.DerivedFoundations SatakeTheory.MainEquivalence
open HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic
open scoped TensorProduct

namespace MainEquivalence

/-- Open orbits do not depend on the choice of the functions on the stabiliser. -/
theorem IsOpenOrbit.comp_bialgEquiv {k H R P P' : Type u} [CommRing k] [CommRing H]
    [HopfAlgebra k H] [CommRing R] [Algebra k R] [CommRing P] [HopfAlgebra k P] [CommRing P']
    [HopfAlgebra k P'] {c : AffineCoaction k H R} {v : R →ₐ[k] k} {π : H →ₐc[k] P} {I : Ideal R}
    (h : IsOpenOrbit c v π I) (e : P ≃ₐc[k] P') :
    IsOpenOrbit c v ((e : P →ₐc[k] P').comp π) I where
  surjective := e.surjective.comp h.surjective
  comp_orbitMap := AlgHom.ext fun r => (congrArg e (DFunLike.congr_fun h.comp_orbitMap r)).trans
    (AlgHomClass.commutes e (v r))
  exists_comp_eq hg :=
    have ⟨p, hp⟩ := h.exists_comp_eq hg
    ⟨p.comp (e.symm : P' →ₐ[k] P), AlgHom.ext fun a =>
      (congrArg p (e.symm_apply_apply (π a))).trans (DFunLike.congr_fun hp a)⟩
  coact_mem := h.coact_mem
  map_eq_top := h.map_eq_top
  flat_orbitMap := h.flat_orbitMap
  mem_range := h.mem_range

/-- A map to a prestack affine over a base is affine if it is affine over the base. -/
theorem isAffineMorphism_of_comp_affine {k : Type u} [Field k] [CharZero k] {U V W : Prestack k}
    (g : U ⟶ V) {r : V ⟶ W} (hr : IsAffineMorphism (Hom.points r))
    (h : IsAffineMorphism (Hom.points (g ≫ r))) : IsAffineMorphism (Hom.points g) :=
  (isAffineMorphism_pathReplacement_iff g).1 (isAffineMorphism_dgPointsMap _
    (pathReplacement.leftFibrations_points _) (isEquivalence_toAnimated k)
    (isAffineMorphism_pathReplacement_proj g r hr h))

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ]

/-- A one-parameter group that no root moves is central. -/
theorem fixedIdeal_eq_bot_of_roots (hH : IsReductive k H) (T : BorelTorus k H Λ) {l : Λ →+ ℤ}
    (h : ∀ α ∈ T.roots, l α = 0) : fixedIdeal (innerAction T.torus) l = ⊥ := by
  obtain ⟨ι, _, R, -, _, ⟨F⟩⟩ := hH.exists_rootDecomposition T.torus_surjective fun ξ hξ =>
    hH.mem_range_torusLieHom_of_forall_lie_eq_zero T.torus_surjective T.isMaximalTorus hξ
  have h₁ (i : ι) : l (R.root i) = 0 := h _ (F.range_root.le ⟨i, rfl⟩)
  have h₂ : (idealLie k (fixedIdeal (innerAction T.torus) l)).toSubmodule = ⊤ := by
    rw [toSubmodule_idealLie_fixed F, F.eq_torusRootSpan (W := ⊤) (fun _ _ _ => trivial)
      fun _ => trivial]
    simp [h₁]
  exact eq_bot_iff.2 ((le_generatedIdeal_idealLie _).trans (by rw [h₂, generatedIdeal_top]))

variable {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  {l : Λ →+ ℤ} {π : H →ₐc[k] A} {ι : A →ₐc[k] B} {ρ : B →ₐc[k] A}
  {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ} {BP BM : Prestack k} {ηP : classifyingPoints k A ⟶ BP.obj}
  {ηM : classifyingPoints k B ⟶ BM.obj}

/-- **The classifying stack of a proper parabolic subgroup** is open in a stack that is affine over
the classifying stack of a reductive group. -/
theorem exists_openPart_of_isLeviDatum (hH : IsReductive k H) {T : BorelTorus k H Λ}
    (hl : T.IsDominant l) (h₀ : ∃ α ∈ T.roots, l α ≠ 0) (hD : IsLeviDatum T.torus l π ι ρ ζ)
    (hP : IsClassifyingStack k A ηP) :
    ∃ (BΓ Z : Prestack k) (θ : classifyingPoints k (H ⊗[k] AddMonoidAlgebra k ℤ) ⟶ BΓ.obj)
      (φ : H ⊗[k] AddMonoidAlgebra k ℤ →ₐc[k] A) (f : Z ⟶ BΓ)
      (J : ∀ z : Z.points _⦋0⦌, Ideal (pointRing (animatedAlgebras.piZero k) Z.proj z))
      (S : Set (Z.points _⦋0⦌)) (hS : ∀ y z, SSet.Edge y z → y ∈ S → z ∈ S)
      (t : BP ⟶ subprestack Z hS),
      IsClassifyingStack k (H ⊗[k] AddMonoidAlgebra k ℤ) θ ∧ Function.Surjective φ ∧
      IsInducedClassifyingMap φ ηP θ (t ≫ subprestackMap Z hS ≫ f) ∧
      leftFibrations (Hom.points f) ∧ IsAffineMorphism (Hom.points f) ∧
      (∀ ⦃z z' : Z.points _⦋0⦌⦄ (e : Edge z z'),
        (J z).map (pointMap (animatedAlgebras.piZero k) Z.proj e).hom = J z') ∧
      (∀ z, z ∈ S ↔ J z = ⊤) ∧ InfinityCat.IsEquivalence (Hom.points t) := by
  obtain ⟨μ, hμ, -, -, hlμ⟩ := exists_isDominantWeight_of_isDominant hH T hl
  obtain ⟨d, g, hd, hdμ, -⟩ := exists_isCellFunction_of_isDominantWeight hH T hl hμ hlμ
  obtain ⟨e, -⟩ := hD.exists_bialgEquiv
  have : IsDomain H := isDomain_of_connectedSpace k H
  have : Algebra.FiniteType k A := .of_surjective (π : H →ₐ[k] A) hD.surjective
  have : Algebra.FiniteType k (H ⊗[k] AddMonoidAlgebra k ℤ) :=
    .trans (S := H) inferInstance inferInstance
  obtain ⟨BΓ, θ, hθ⟩ : ∃ (BΓ : Prestack k)
      (θ : classifyingPoints k (H ⊗[k] AddMonoidAlgebra k ℤ) ⟶ BΓ.obj),
        IsClassifyingStack k (H ⊗[k] AddMonoidAlgebra k ℤ) θ :=
    have ⟨W, θ, hθ⟩ := exists_isUniversalMapTo_isDerivedStack _
    ⟨⟨W, hθ.1⟩, θ, hθ⟩
  let p := graphHom (Bialgebra.Quotient.mkBialgHom (R := k)
    (attractorIdeal (innerAction T.torus) l)) g
  obtain ⟨j, hj⟩ := LanglandsTheory.exists_inducedMap hP hθ ((e : _ →ₐc[k] A).comp p)
  obtain ⟨Z, f, ζ', hf⟩ := exists_isAffineQuotient hθ (invariantCoaction p)
  -- the section of `V ⊠ χ` that belongs to the highest weight vector
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨V, _, v, -, hv₀, hv, -⟩ := exists_simple_of_semiInvariant hH T hl hd.ne_zero
    hd.lTensor_comul
  obtain ⟨c, hc, -⟩ := exists_isRepresentationClass hθ
  obtain ⟨F, hF⟩ := exists_sheafClass_eq (c (inDegreeZero (functionComodule (invariantCoaction p))))
  let U := FDComod.externalTensor V (characterComodule (AddMonoidAlgebra.single (1 : ℤ) (1 : k))
    (AddMonoidAlgebra.isGroupLikeElem_single_one _))
  obtain ⟨O, hO⟩ : ∃ O : ColoursQCoh hm BΓ, toSkeleton O = c (degreeZero U) := Quotient.exists_rep _
  obtain ⟨D, q, ψ, hψ⟩ := exists_hom_functionComodule (π := p) (V := U) (v := v ⊗ₜ[k] (1 : k))
    (fun h => hv₀ (by simpa using congrArg (TensorProduct.rid k V) h))
    (lTensor_graphHom_coact _ (by rw [zpow_one]; exact hv))
  obtain ⟨κ, hκ⟩ := exists_section_ne_zero hθ (hF ▸ hc _) (hf.exists_functions hθ (hF ▸ hc _)) q
    hψ (hO ▸ hc _)
  obtain ⟨J, S, hS, t, hJ, hSJ, -, ht, htj⟩ := exists_splitPart_of_isOpenOrbit hH hl h₀ hd hdμ hlμ
    ((hd.isOpenOrbit hH T hl).comp_bialgEquiv e) hθ hP hj hf (hO ▸ hc _) hκ
  exact ⟨BΓ, Z, θ, _, f, J, S, hS, t, hθ, e.surjective.comp (surjective_graphHom
    Ideal.Quotient.mk_surjective), htj ▸ hj, hf.leftFibrations_points, hf.isAffineMorphism hθ, hJ,
    hSJ, ht⟩

variable {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- The reductions at a point for a dominant one-parameter group. -/
theorem exists_isAffineMorphism_reducedSystems_of_isDominant (hH : IsReductive k H)
    {T : BorelTorus k H Λ} (hl : T.IsDominant l) (hD : IsLeviDatum T.torus l π ι ρ ζ)
    (hP : IsClassifyingStack k A ηP) (hM : IsClassifyingStack k B ηM) {i : BM ⟶ BP}
    (hi : IsInducedClassifyingMap ι ηM ηP i) (x : point k ⟶ schemeDeRham X) :
    ∃ (Γ : Type u) (_ : CommRing Γ) (_ : HopfAlgebra k Γ) (_ : ConnectedSpace (PrimeSpectrum Γ))
      (BΓ : Prestack k) (θ : classifyingPoints k Γ ⟶ BΓ.obj) (φ : Γ →ₐc[k] A) (f : BP ⟶ BΓ),
      IsReductive k Γ ∧ IsClassifyingStack k Γ θ ∧ IsInducedClassifyingMap φ ηP θ f ∧
        IsAffineMorphism (Hom.points
          (fibreProduct.fst _ _ ≫ localSystemsMap X f : reducedSystems x i ⟶ _)) := by
  have := hD.finiteType
  have := hD.connectedSpace
  have hB := hD.isReductive hH
  have : Algebra.Smooth k B := hB.1
  have : Algebra.FiniteType k A := .of_surjective (π : H →ₐ[k] A) hD.surjective
  have := IsSmoothProjectiveCurve.connectedSpace X.hom
  have := geometricallyConnected_of_isAlgClosed X.hom
  obtain ⟨m, hm⟩ := hB.exists_isNormalizedIntegral
  have hι : Function.Surjective ι := fun b => ⟨ρ b, DFunLike.congr_fun hD.comp_eq b⟩
  by_cases h₀ : ∃ α ∈ T.roots, l α ≠ 0
  · obtain ⟨BΓ, Z, θ, φ, f, J, S, hS, t, hθ, hφ, ht, hf, hf', hJ, hSJ, ht'⟩ :=
      exists_openPart_of_isLeviDatum hH hl h₀ hD hP
    obtain ⟨hΓ, hΓ'⟩ := isReductive_tensorProduct hH (isReductive_addMonoidAlgebra k ℤ)
    have : Algebra.FiniteType k (H ⊗[k] AddMonoidAlgebra k ℤ) :=
      .trans (S := H) inferInstance inferInstance
    have hi' : IsAffineMorphism (Hom.points (i ≫ t ≫ subprestackMap Z hS)) :=
      isAffineMorphism_of_comp_affine _ hf' (by
        rw [Category.assoc, Category.assoc]
        exact isAffineMorphism_of_isNormalizedIntegral hθ hM (hι.comp hφ) hm
          (SatakeTheory.Tori.isInducedClassifyingMap_comp hi ht))
    have h : fibreProduct.fst _ _ ≫ localSystemsMap X (t ≫ subprestackMap Z hS ≫ f) =
        (fibreProduct.fst _ _ ≫ localSystemsMap X (t ≫ subprestackMap Z hS) :
          reducedSystems x i ⟶ localSystems X Z) ≫ localSystemsMap X f := by
      rw [← Category.assoc t, localSystemsMap_comp]
      exact (Category.assoc _ _ _).symm
    exact ⟨_, _, _, hΓ', BΓ, θ, φ, _, hΓ, hθ, ht,
      (congrArg (fun f => IsAffineMorphism (Hom.points f)) h).mpr
        ((isAffineMorphism_reducedSystems x hJ hS hSJ ht' hi').comp
          (isAffineMorphism_localSystemsMap hf hf'))⟩
  · push Not at h₀
    have hπ : Function.Injective π := (injective_iff_map_eq_zero π).2 fun a ha => by
      have h : a ∈ fixedIdeal (innerAction T.torus) l := by
        rw [← hD.ker_comp_eq]
        exact (congrArg ι ha).trans (map_zero ι)
      rwa [fixedIdeal_eq_bot_of_roots hH T h₀, Ideal.mem_bot] at h
    let e := BialgEquiv.ofBijective π ⟨hπ, hD.surjective⟩
    have hA : ConnectedSpace (PrimeSpectrum A) :=
      (PrimeSpectrum.homeomorphOfRingEquiv (e : H ≃ₐ[k] A).toRingEquiv).surjective.connectedSpace
        (Homeomorph.continuous _)
    have h : (fibreProduct.fst _ _ : reducedSystems x i ⟶ localSystems X BP) ≫
        localSystemsMap X (𝟙 BP) = fibreProduct.fst _ _ := by
      rw [localSystemsMap_id]
      exact Category.comp_id _
    exact ⟨A, _, _, hA, BP, ηP, .id k A, 𝟙 BP, LanglandsSatake.isReductive_of_bialgEquiv e hH, hP,
      isInducedClassifyingMap_id ηP,
      (congrArg (fun f => IsAffineMorphism (Hom.points f)) h).mpr
        (isAffineMorphism_fst_of_isAffineMorphism _
          (isAffineMorphism_of_isNormalizedIntegral hP hM hι hm hi))⟩

variable {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj} (hH : IsReductive k H)
  {T : BorelTorus k H Λ} (hD : IsLeviDatum T.torus l π ι ρ ζ)

include hH hD

/-- **The reductions at a point are affine over the local systems of a reductive group.** -/
theorem exists_isAffineMorphism_reducedSystems (hηM : IsClassifyingStack k B ηM)
    (D : ParabolicStack π ι ρ η ηM) (x : point k ⟶ schemeDeRham X) :
    ∃ (Γ : Type u) (_ : CommRing Γ) (_ : HopfAlgebra k Γ) (_ : ConnectedSpace (PrimeSpectrum Γ))
      (BΓ : Prestack k) (θ : classifyingPoints k Γ ⟶ BΓ.obj) (φ : Γ →ₐc[k] A) (f : D.stack ⟶ BΓ),
      IsReductive k Γ ∧ IsClassifyingStack k Γ θ ∧ IsInducedClassifyingMap φ D.toStack θ f ∧
        IsAffineMorphism (Hom.points
          (fibreProduct.fst _ _ ≫ localSystemsMap X f : reducedSystems x D.ofLevi ⟶ _)) := by
  obtain ⟨g, s, hs, -, hl⟩ := exists_isDominant_comp hH T l
  exact exists_isAffineMorphism_reducedSystems_of_isDominant hH hl (hD.comp_pointConjugationHom hs)
    D.isClassifyingStack hηM D.isInduced_ofLevi x

/-- **Direct images from the reductions at a point** to the local systems of the group exist and
keep coproducts. -/
theorem exists_push_toWholeSystems (hη : IsClassifyingStack k H η)
    (hηM : IsClassifyingStack k B ηM) (D : ParabolicStack π ι ρ η ηM)
    (x : point k ⟶ schemeDeRham X) :
    ∃ Q, Nonempty (inverseImage (D.toWholeSystems X x) ⊣ Q) ∧
      ∀ J : Type u, PreservesColimitsOfShape (Discrete J) Q := by
  obtain ⟨Γ, _, _, _, BΓ, θ, φ, f, hΓ, hθ, hf, haff⟩ :=
    exists_isAffineMorphism_reducedSystems hH hD hηM D x
  have := hΓ.1
  have := hH.1
  exact exists_push_of_isAffineMorphism haff (isPerfectArtinStack_localSystems hΓ hθ)
    (isPerfectArtinStack_localSystems hH hη) _

end MainEquivalence

end
