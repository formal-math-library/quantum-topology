/-
Basic line bundles are roots of determinant bundles.
-/
import Canon.Lemmas.Supplements.BasicLineBundle.CompactFactors
import Canon.Lemmas.FurtherProofs.BundleProducts.BasicProduct
import Canon.Lemmas.FurtherProofs.PushPull.Factor
import Canon.Lemmas.FurtherProofs.VerlindeGroup.LineBundle
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.RealSurface

/-!
# Basic line bundles and determinant bundles

The basic line bundle of a simply connected group is the external product of the ample generators of
its simple factors. These are the roots of determinant bundles, so it is a root too: determinant
bundles are powers of it by minus Dynkin indices. There is only one basic line bundle, since the
decomposition of the group into simple factors is unique.

## Main results

* `Supplements.isDeterminantRoot_of_isBasicLineBundle`: **determinant bundles are powers of the
  basic line bundle.**
* `Supplements.nonempty_iso_of_isProductOfAmpleGenerators`: **products of ample generators are
  unique.**
* `Supplements.nonempty_iso_of_isBasicLineBundle`: **the basic line bundle is unique.**
-/

noncomputable section

open CategoryTheory Limits CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra StatementNotions
open ClassicalLanglands FurtherProofs LieAlgebra LieAlgebra.IsKilling
open scoped Matrix.Norms.L2Operator

attribute [local instance] isAffineHom_asOver flat_asOver locallyOfFinitePresentation_asOver

namespace Supplements

variable {X : Over (Spec (CommRingCat.of ℂ))} {A : Type} [CommRing A] [HopfAlgebra ℂ A]

/-- A module that is isomorphic to a root of determinant bundles is one. -/
theorem isDeterminantRoot_of_iso {b : LinearMap.BilinForm ℂ (PointDerivation ℂ A)}
    {L M : StackModule (Bun.toBase (C := X)
      (G := (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℂ))))}
    (i : L ≅ M) (hM : FurtherNotions.IsDeterminantRoot X b M) : FurtherNotions.IsDeterminantRoot X b L := by
  have hpow (m : ℕ) : Nonempty (L.tensorPow m ≅ M.tensorPow m) := by
    induction m with
    | zero => exact ⟨Iso.refl _⟩
    | succ m ih => exact ⟨StackModule.tensorIsoOfIso ih.some i⟩
  exact ⟨isLineBundle_of_iso i hM.1, fun V m hV => (hM.2 V m hV).map
    (StackModule.tensorIsoOfIso (hpow m).some (Iso.refl _) ≪≫ ·)⟩

section Factors

variable {r : ℕ} {S : Fin r → Type} [∀ i, CommRing (S i)] [∀ i, HopfAlgebra ℂ (S i)]
  {p : ∀ i, (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℂ)) ⟶
    (Spec (CommRingCat.of (S i))).asOver (Spec (CommRingCat.of ℂ))}

/-- The inclusion of a factor followed by a projection is the identity or trivial, if it is so on
functions. -/
theorem algHomEquivSpec_inclusion_comp {π : ∀ i, S i →ₐc[ℂ] A} {σ : ∀ i, A →ₐc[ℂ] S i}
    (hσ : ∀ i x, σ i (π i x) = x)
    (hσ' : ∀ i j, i ≠ j → ∀ x, σ i (π j x) = algebraMap ℂ (S i) (Coalgebra.counit x))
    (hπ : ∀ i, algHomEquivSpec (π i : S i →ₐ[ℂ] A) = p i) (i : Fin r) :
    algHomEquivSpec (σ i : A →ₐ[ℂ] S i) ≫ p i = 𝟙 _ ∧
      ∀ j, j ≠ i → algHomEquivSpec (σ i : A →ₐ[ℂ] S i) ≫ p j = toUnit _ ≫ MonObj.one := by
  refine ⟨?_, fun j h => ?_⟩
  · rw [← hπ, ← algHomEquivSpec_comp, ← algHomEquivSpec_id]
    exact congrArg _ (AlgHom.ext (hσ i))
  · rw [← hπ, ← algHomEquivSpec_comp]
    exact (congrArg _ (AlgHom.ext (hσ' i j h.symm))).trans algHomEquivSpec_one

variable [Algebra.FiniteType ℂ A] [∀ i, Algebra.FiniteType ℂ (S i)] [∀ i, IsMonHom (p i)]

/-- Line bundles on the stack of bundles of a product of groups are isomorphic if they are so on the
bundles of each factor. -/
theorem nonempty_iso_of_factors (hp : IsLimit (Fan.mk _ p)) {q : ∀ i, (Spec
      (CommRingCat.of (S i))).asOver (Spec (CommRingCat.of ℂ)) ⟶ (Spec (CommRingCat.of A)).asOver
        (Spec (CommRingCat.of ℂ))} [∀ i, IsMonHom (q i)]
    (hq : ∀ i, q i ≫ p i = 𝟙 _ ∧ ∀ j, j ≠ i → q i ≫ p j = toUnit _ ≫ MonObj.one)
    (hc : ∀ i, IsCoveredByAffineSpaces (Bun.toBase : Bun X _ ⥤ _)
      (Bun.trivialPoint X ((Spec (CommRingCat.of (S i))).asOver (Spec (CommRingCat.of ℂ)))))
    {L M : StackModule (Bun.toBase (C := X)
      (G := (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℂ))))}
    (hL : L.IsLineBundle) (hM : M.IsLineBundle)
    (h : ∀ i, Nonempty (L.pullbackAlong (π' := Bun.toBase) (inducedBundle X (q i)) rfl ≅
      M.pullbackAlong (π' := Bun.toBase) (inducedBundle X (q i)) rfl)) : Nonempty (L ≅ M) := by
  have hM' : hM.dual.IsLineBundle :=
    ⟨fun y => Scheme.Modules.isLocallyFreeOfRank_one_dual (hM.isLocallyFree y)⟩
  have hM'' : hM'.class = hM.class⁻¹ := Units.ext (StackModule.mk_dual_eq hM)
  have hO {G : Over (Spec (CommRingCat.of ℂ))} [GrpObj G] :=
    StackModule.isLineBundle_const (π := Bun.toBase (C := X) (G := G))
      (StackModule.isLocallyFreeOfRank_one_structureModule (Spec (CommRingCat.of ℂ)))
  have hQ := hL.tensor hM'
  have h1 := Bun.nonempty_iso_const_of_factors hp (fun i => (hq i).1) (fun i => (hq i).2) hc hQ
    fun i => by
      refine ((hQ.pullbackAlong _ _).class_eq_iff hO).1
        ((StackModule.class_pullbackAlong_tensor _ hL hM').trans ?_)
      refine (congrArg₂ (· * ·)
        (((hL.pullbackAlong _ _).class_eq_iff (hM.pullbackAlong _ _)).2 (h i))
        ((hM'.class_pullbackAlong _ _).trans ((congrArg _ hM'').trans ((map_inv _ _).trans
          (congrArg (·⁻¹) (hM.class_pullbackAlong _ _).symm))))).trans ?_
      exact (mul_inv_cancel _).trans (StackModule.constClass_structureModule _).symm
  rw [← hQ.class_eq_iff hO, StackModule.IsLineBundle.class_eq_mul hQ hL hM' (Iso.refl _),
    hM''] at h1
  exact (hL.class_eq_iff hM).1
    (mul_inv_eq_one.1 (h1.trans (StackModule.constClass_structureModule _)))

omit [∀ i, IsMonHom (p i)] in
/-- **Restrictions of products of ample generators** to the bundles of a factor are ample
generators, for every decomposition of the group into connected simple groups. -/
theorem isAmpleGenerator_restrict {L : StackModule (Bun.toBase (C := X)
      (G := (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℂ))))}
    (hL : IsProductOfAmpleGenerators L)
    (hS : ∀ i, IsDomain (S i) ∧ LieAlgebra.IsSimple ℂ (PointDerivation ℂ (S i)))
    {π : ∀ i, S i →ₐc[ℂ] A} {σ : ∀ i, A →ₐc[ℂ] S i} (hσ : ∀ i x, σ i (π i x) = x)
    (hσ' : ∀ i j, i ≠ j → ∀ x, σ i (π j x) = algebraMap ℂ (S i) (Coalgebra.counit x))
    (hπ : ∀ v w : A →ₐ[ℂ] DualNumber ℂ, (∀ i x, v (π i x) = w (π i x)) → v = w) (i : Fin r)
    [IsMonHom (algHomEquivSpec (σ i : A →ₐ[ℂ] S i))] :
    IsAmpleGenerator Bun.IsSemistable (L.pullbackAlong (π' := Bun.toBase)
      (inducedBundle X (algHomEquivSpec (σ i : A →ₐ[ℂ] S i))) rfl) := by
  obtain ⟨r', B, _, _, _, p, _, N, ⟨hp⟩, hB, ⟨e⟩⟩ := hL
  obtain ⟨π', σ', h1, h2, hπ', hv⟩ := exists_factorMaps_of_isLimit hp
  obtain ⟨j, ⟨E, hE⟩, hj⟩ := exists_bialgEquiv_factor hσ hσ' hπ h1 h2 (hv _) hS
    (fun j => ⟨(hB j).1, (hB j).2.1⟩) i
  have := BorelTorus.isMonHom_algHomEquivSpec (E.symm : B j →ₐc[ℂ] S i)
  have := BorelTorus.isMonHom_algHomEquivSpec (E : S i →ₐc[ℂ] B j)
  let q := algHomEquivSpec (σ i : A →ₐ[ℂ] S i)
  let ψ := algHomEquivSpec ((E.symm : B j →ₐc[ℂ] S i) : B j →ₐ[ℂ] S i)
  let χ := algHomEquivSpec ((E : S i →ₐc[ℂ] B j) : S i →ₐ[ℂ] B j)
  have hψχ : ψ ≫ χ = 𝟙 _ := by
    rw [← algHomEquivSpec_comp, ← algHomEquivSpec_id]
    exact congrArg _ (AlgHom.ext E.symm_apply_apply)
  have hχψ : χ ≫ ψ = 𝟙 _ := by
    rw [← algHomEquivSpec_comp, ← algHomEquivSpec_id]
    exact congrArg _ (AlgHom.ext E.apply_symm_apply)
  have : IsIso ψ := ⟨χ, hψχ, hχψ⟩
  have hq : q ≫ p j = ψ := by
    rw [← hπ', ← algHomEquivSpec_comp]
    exact congrArg _ (AlgHom.ext fun x => (hE x).symm)
  have hq' (l) (hl : l ≠ j) : q ≫ p l = toUnit _ ≫ MonObj.one := by
    rw [← hπ', ← algHomEquivSpec_comp]
    exact (congrArg _ (AlgHom.ext (hj l hl))).trans algHomEquivSpec_one
  have hN (j) : (N j).IsLineBundle := (hB j).2.2.1
  obtain ⟨u⟩ := Bun.nonempty_pullbackAlong_externalProduct (C := X) hN (i := χ ≫ q)
    (by rw [Category.assoc, hq, hχψ])
    fun l hl => by rw [Category.assoc, hq' l hl, comp_toUnit_assoc]
  obtain ⟨v⟩ := Bun.nonempty_pullbackAlong_comp (C := X) (φ := ψ) (ψ := χ ≫ q) (χ := q)
    (by rw [← Category.assoc, hψχ, Category.id_comp])
    (isLineBundle_of_iso e (Bun.isLineBundle_externalProduct hN))
  exact (hB j).2.2.of_iso_pullbackAlong ψ
    (v.symm ≪≫ (StackModule.pullbackFunctor (inducedBundle X ψ)).mapIso
      ((StackModule.pullbackFunctor (inducedBundle X (χ ≫ q))).mapIso e ≪≫ u))

end Factors

variable [IsSmoothProjectiveCurve X.hom]

/-- **The ample generator for a simple factor** is unique, and it is the root of determinant bundles
for the form in which long roots have square length `2`. The stack of bundles is covered by affine
spaces. -/
theorem exists_root {n : ℕ} {K : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)} [CompactSpace K]
    {L : Type} [LieRing L] [LieAlgebra ℂ L] [IsKilling ℂ L] [LieAlgebra.IsSimple ℂ L]
    [FiniteDimensional ℂ L] {φ : L →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ}
    (hK : IsSimplyConnectedCompactForm
      (K.toSubmonoid.map (Matrix.unitaryGroup (Fin n) ℂ).subtype) φ)
    [Algebra.FiniteType ℂ A] {κ : K →* WithConv (A →ₐ[ℂ] ℂ)} (hκ : IsComplexification κ)
    {N : StackModule (Bun.toBase (C := X)
      (G := (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℂ))))}
    (hN : IsAmpleGenerator Bun.IsSemistable N) :
    IsCoveredByAffineSpaces (Bun.toBase : Bun X _ ⥤ _)
        (Bun.trivialPoint X ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℂ)))) ∧
      (∀ N', IsAmpleGenerator Bun.IsSemistable N' → Nonempty (N' ≅ N)) ∧
      ∀ (b : LinearMap.BilinForm ℂ (PointDerivation ℂ A))
        (T : LieSubalgebra ℂ (PointDerivation ℂ A)),
        T.IsLongRootNormalized b → FurtherNotions.IsDeterminantRoot X b N := by
  obtain ⟨g, hg⟩ := StableMappingClass.Moduli.exists_isOfType
    (CurveField.Complex.Surface (StackVerlinde.Bridge.RationalFunctions X))
  obtain ⟨H, _, _, a, m, C, e, he, hint⟩ := VerlindeRow.exists_isFactorDecomposition_unit K L φ hK
  obtain ⟨η, β, hβ, hcov, ℒ, hℒ, -, -, huniq, -⟩ :=
    VerlindeRow.exists_ampleLineBundle_of_isComplexification hK he hint hg X
      ⟨(StackVerlinde.Bridge.surfaceHomeo X).symm⟩ hκ
  have := LieAlgebra.isKilling_of_equiv η
  have := AffineDatum.isSimple_of_lieEquiv inferInstance η
  refine ⟨hcov, fun N' hN' => ⟨(huniq N' hN').some ≪≫ (huniq N hN).some.symm⟩, fun b T hb => ?_⟩
  obtain rfl : b = β := CompactFactors.eq_of_isLongRootNormalized hb
    (FurtherNotions.isLongRootNormalized_comap η.symm (fun x y => by simp) hβ)
  exact isDeterminantRoot_of_iso (huniq N hN).some hℒ

/-- **Determinant bundles are powers of the basic line bundle**: for every representation whose
trace form is a multiple of the basic form, the same power of the basic line bundle is inverse to
the normalised determinant of cohomology. -/
theorem isDeterminantRoot_of_isBasicLineBundle {b : LinearMap.BilinForm ℂ (PointDerivation ℂ A)}
    {L : StackModule (Bun.toBase (C := X)
      (G := (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℂ))))}
    (hL : Bun.IsBasicLineBundle X b L) : FurtherNotions.IsDeterminantRoot X b L := by
  obtain ⟨⟨r, S, _, _, _, p, _, N, ⟨hp⟩, hS, ⟨e⟩⟩, ⟨T, hT⟩, n, K, ι, _, _, hι⟩ := hL
  have := VerlindeRow.finiteType_of_isComplexification hι
  obtain ⟨L', _, hK⟩ := exists_isSimplyConnectedCompactForm K
  obtain ⟨-, _, -⟩ := CompactFactors.exists_cellDatum_of_isSimplyConnectedCompactForm hK
    (.refl K) hι
  obtain ⟨π, σ, hσ, hσ', hπ, hv⟩ := exists_factorMaps_of_isLimit hp
  have hroot (i) : IsCoveredByAffineSpaces (Bun.toBase : Bun X _ ⥤ _)
        (Bun.trivialPoint X ((Spec (CommRingCat.of (S i))).asOver (Spec (CommRingCat.of ℂ)))) ∧
      FurtherNotions.IsDeterminantRoot X (b.compl₁₂ (PointDerivation.map (σ i) : _ →ₗ[ℂ] _)
        (PointDerivation.map (σ i) : _ →ₗ[ℂ] _)) (N i) := by
    obtain ⟨K', _, _, _, _, _, _, _, _, _, hK', hκ⟩ :=
      exists_isComplexification_factor hι hp (fun i => ⟨(hS i).1, (hS i).2.1⟩) i
    have := (hS i).2.1
    obtain ⟨_, hT'⟩ := CompactFactors.exists_isLongRootNormalized_restrict hT
      (PointDerivation.map (σ i)) (Function.LeftInverse.injective (map_map_same hσ i))
      (CompactFactors.exists_lieIdeal_eq_range (hv _) hσ hσ' i)
    have h := exists_root (X := X) hK' hκ (hS i).2.2
    exact ⟨h.1, h.2.2 _ _ hT'⟩
  have hq := algHomEquivSpec_inclusion_comp hσ hσ' hπ
  exact isDeterminantRoot_of_iso e (Bun.isDeterminantRoot_externalProduct hp (fun i => (hq i).1)
    (fun i => (hq i).2) (fun i => (hroot i).1) fun i => (hroot i).2)

/-- **Products of ample generators are unique**: on the stack of bundles of a group whose compact
form is simply connected, any two external products of ample generators over the simple factors of
the group are isomorphic. The decompositions into simple factors need not be the same. -/
theorem nonempty_iso_of_isProductOfAmpleGenerators {n : ℕ}
    {K : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)} [CompactSpace K] [SimplyConnectedSpace K]
    {ι : K →* WithConv (A →ₐ[ℂ] ℂ)} (hι : IsComplexification ι) {L M : StackModule
      (Bun.toBase : Bun X ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℂ))) ⥤ _)}
    (hL : IsProductOfAmpleGenerators L) (hM : IsProductOfAmpleGenerators M) :
    Nonempty (L ≅ M) := by
  have := VerlindeRow.finiteType_of_isComplexification hι
  have key {L : StackModule (Bun.toBase (C := X)
      (G := (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℂ))))}
      (hL : IsProductOfAmpleGenerators L) : L.IsLineBundle :=
    let ⟨_, _, _, _, _, _, _, _, _, h, ⟨e⟩⟩ := hL
    isLineBundle_of_iso e (Bun.isLineBundle_externalProduct fun i => (h i).2.2.1)
  obtain ⟨r, S, _, _, _, p, _, N, ⟨hp⟩, hS, -⟩ := id hL
  have hS' (i) := And.intro (hS i).1 (hS i).2.1
  obtain ⟨π, σ, hσ, hσ', hπ, hv⟩ := exists_factorMaps_of_isLimit hp
  have (i : Fin r) := BorelTorus.isMonHom_algHomEquivSpec (σ i)
  have h (i) : IsCoveredByAffineSpaces (Bun.toBase : Bun X _ ⥤ _)
        (Bun.trivialPoint X ((Spec (CommRingCat.of (S i))).asOver (Spec (CommRingCat.of ℂ)))) ∧
      Nonempty (L.pullbackAlong (π' := Bun.toBase)
          (inducedBundle X (algHomEquivSpec (σ i : A →ₐ[ℂ] S i))) rfl ≅
        M.pullbackAlong (π' := Bun.toBase)
          (inducedBundle X (algHomEquivSpec (σ i : A →ₐ[ℂ] S i))) rfl) := by
    obtain ⟨K', _, _, _, _, _, _, _, _, _, hK', hκ⟩ := exists_isComplexification_factor hι hp hS' i
    have h := exists_root (X := X) hK' hκ (isAmpleGenerator_restrict hM hS' hσ hσ' (hv _) i)
    exact ⟨h.1, h.2.1 _ (isAmpleGenerator_restrict hL hS' hσ hσ' (hv _) i)⟩
  exact nonempty_iso_of_factors hp (algHomEquivSpec_inclusion_comp hσ hσ' hπ) (fun i => (h i).1)
    (key hL) (key hM) fun i => (h i).2

/-- **The basic line bundle is unique**: two basic line bundles for the same group and the same
curve are isomorphic. -/
theorem nonempty_iso_of_isBasicLineBundle {b b' : LinearMap.BilinForm ℂ (PointDerivation ℂ A)}
    {L M : StackModule (Bun.toBase (C := X)
      (G := (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℂ))))}
    (hL : Bun.IsBasicLineBundle X b L) (hM : Bun.IsBasicLineBundle X b' M) : Nonempty (L ≅ M) :=
  let ⟨_, _, _, _, _, hι⟩ := hL.2.2
  nonempty_iso_of_isProductOfAmpleGenerators hι hL.1 hM.1

end Supplements
