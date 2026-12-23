/-
The simple factors of the complexification of a simply connected compact group.
-/
import Canon.Lemmas.LowDimensionalTopology.Complexification.Functions
import Canon.Lemmas.Lie.SimpleSummands
import Canon.Lemmas.FurtherProofs.CompactFactors.Domain
import Canon.Lemmas.FurtherProofs.CompactFactors.FactorMaps
import Canon.Lemmas.FurtherProofs.CompactFactors.Factors
import Canon.Lemmas.FurtherProofs.VerlindeGroup.Differential
import Canon.Lemmas.StatementNotions.AmpleGeneratorProduct.SimpleEquiv
import Canon.Lemmas.StatementNotions.AmpleGeneratorProduct.SimpleFactor
import Canon.Lemmas.StatementNotions.CartanTorus
import Canon.Lemmas.WittenVolume.Semisimple

/-!
# The simple factors of a complexification

The decomposition of a connected affine group over an algebraically closed field of characteristic
zero into connected groups with simple Lie algebras is unique up to isomorphism.  So a factor of the
complexification of a simply connected compact group is the complexification of a factor of the
compact group, which is simply connected too.

## Main results

* `Supplements.exists_bialgEquiv_factor`: the factors are unique.
* `Supplements.exists_factorMaps_of_isLimit`: the projections and the inclusions of the factors.
* `Supplements.exists_isComplexification_factor`: the factors of a complexification.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry HopfAlgebra Coalgebra WithConv

namespace Supplements

attribute [local instance 100] LieRing.ofAssociativeRing

section LieAlgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {ι κ : Type*} {g : ι → Type*}
  [∀ i, LieRing (g i)] [∀ i, LieAlgebra R (g i)] {h : κ → Type*} [∀ j, LieRing (h j)]
  [∀ j, LieAlgebra R (h j)]

/-- **A Lie algebra has only one decomposition into simple summands**: if it is the direct sum of
simple Lie algebras in two ways, then each summand of the first is one of the second. -/
theorem exists_summand_eq {s : ∀ i, g i →ₗ⁅R⁆ L} {p : ∀ i, L →ₗ⁅R⁆ g i}
    (h1 : ∀ i y, p i (s i y) = y) (h2 : ∀ i j, i ≠ j → ∀ y, p j (s i y) = 0)
    (h3 : ∀ x, (∀ i, p i x = 0) → x = 0) [∀ i, LieAlgebra.IsSimple R (g i)]
    {s' : ∀ j, h j →ₗ⁅R⁆ L} {p' : ∀ j, L →ₗ⁅R⁆ h j}
    (h1' : ∀ i y, p' i (s' i y) = y) (h2' : ∀ i j, i ≠ j → ∀ y, p' j (s' i y) = 0)
    (h3' : ∀ x, (∀ i, p' i x = 0) → x = 0) [∀ j, LieAlgebra.IsSimple R (h j)] (i : ι) :
    ∃ j, (∀ y, s' j (p' j (s i y)) = s i y) ∧ ∀ y, s i (p i (s' j y)) = s' j y := by
  obtain ⟨j, hj⟩ := LieAlgebra.exists_eq_summandIdeal_of_isAtom s' p' h1' h2' h3'
    (LieAlgebra.isAtom_summandIdeal s p h1 h2 h3 i)
  exact ⟨j, fun y => (LieAlgebra.eq_incl_proj_of_mem s' p' h1' h2' h3'
      (hj ▸ LieAlgebra.incl_mem_summandIdeal s p h2 i y)).symm,
    fun y => (LieAlgebra.eq_incl_proj_of_mem s p h1 h2 h3
      (hj ▸ LieAlgebra.incl_mem_summandIdeal s' p' h2' j y)).symm⟩

end LieAlgebra

section Hopf

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A] {I J : Type*}
  {S : I → Type u} [∀ i, CommRing (S i)] [∀ i, HopfAlgebra k (S i)] {B : J → Type u}
  [∀ j, CommRing (B j)] [∀ j, HopfAlgebra k (B j)]

/-- A projection after the inclusion of its factor is the identity on the Lie algebra. -/
theorem map_map_same {π : ∀ i, S i →ₐc[k] A} {σ : ∀ i, A →ₐc[k] S i}
    (hσ : ∀ i x, σ i (π i x) = x) (i : I) (ξ : PointDerivation k (S i)) :
    PointDerivation.map (π i) (PointDerivation.map (σ i) ξ) = ξ :=
  PointDerivation.ext fun a => congrArg (PointDerivation.toForm k (S i) ξ) (hσ i a)

/-- A projection after the inclusion of another factor is zero on the Lie algebra. -/
theorem map_map_of_ne {π : ∀ i, S i →ₐc[k] A} {σ : ∀ i, A →ₐc[k] S i}
    (hσ' : ∀ i j, i ≠ j → ∀ x, σ i (π j x) = algebraMap k (S i) (counit x)) (i j : I) (hij : i ≠ j)
    (ξ : PointDerivation k (S i)) :
    PointDerivation.map (π j) (PointDerivation.map (σ i) ξ) = 0 :=
  PointDerivation.ext fun a => by
    rw [PointDerivation.toForm_map, PointDerivation.toForm_map, hσ' i j hij,
      Algebra.algebraMap_eq_smul_one, map_smul, PointDerivation.toForm_one, smul_zero, map_zero,
      LinearMap.zero_apply]

/-- **A group has only one decomposition into connected simple factors**, up to isomorphism: the
inclusion of a factor of the first followed by the projections to those of the second is an
isomorphism for one of them and trivial for the others. -/
theorem exists_bialgEquiv_factor [CharZero k] [IsAlgClosed k] [∀ i, Algebra.FiniteType k (S i)]
    [∀ j, Algebra.FiniteType k (B j)] {π : ∀ i, S i →ₐc[k] A} {σ : ∀ i, A →ₐc[k] S i}
    (hσ : ∀ i x, σ i (π i x) = x)
    (hσ' : ∀ i j, i ≠ j → ∀ x, σ i (π j x) = algebraMap k (S i) (counit x))
    (hπ : ∀ v w : A →ₐ[k] DualNumber k, (∀ i x, v (π i x) = w (π i x)) → v = w)
    {p : ∀ j, B j →ₐc[k] A} {s : ∀ j, A →ₐc[k] B j} (hs : ∀ j x, s j (p j x) = x)
    (hs' : ∀ i j, i ≠ j → ∀ x, s i (p j x) = algebraMap k (B i) (counit x))
    (hp : ∀ v w : A →ₐ[k] DualNumber k, (∀ j x, v (p j x) = w (p j x)) → v = w)
    (hS : ∀ i, IsDomain (S i) ∧ LieAlgebra.IsSimple k (PointDerivation k (S i)))
    (hB : ∀ j, IsDomain (B j) ∧ LieAlgebra.IsSimple k (PointDerivation k (B j))) (i : I) :
    ∃ j, (∃ E : S i ≃ₐc[k] B j, ∀ x, E.symm x = σ i (p j x)) ∧
      ∀ l, l ≠ j → ∀ x, σ i (p l x) = algebraMap k (S i) (counit x) := by
  have := fun i => (hS i).1
  have := fun i => (hS i).2
  have := fun j => (hB j).1
  have := fun j => (hB j).2
  obtain ⟨j, hj, hj'⟩ := exists_summand_eq (s := fun i => PointDerivation.map (σ i))
    (p := fun i => PointDerivation.map (π i)) (s' := fun j => PointDerivation.map (s j))
    (p' := fun j => PointDerivation.map (p j)) (map_map_same hσ) (map_map_of_ne hσ')
    (fun x hx => FurtherProofs.CompactFactors.pointDerivation_ext hπ fun i =>
      (hx i).trans (map_zero _).symm) (map_map_same hs) (map_map_of_ne hs')
    (fun x hx => FurtherProofs.CompactFactors.pointDerivation_ext hp fun i =>
      (hx i).trans (map_zero _).symm) i
  refine ⟨j, ⟨.ofBialgHom ((s j).comp (π i)) ((σ i).comp (p j)) ?_ ?_, fun _ => rfl⟩,
    fun l hl x => ?_⟩
  · refine StatementNotions.eq_of_map_eq fun ξ => ?_
    calc PointDerivation.map (p j) (PointDerivation.map (σ i) (PointDerivation.map (π i)
          (PointDerivation.map (s j) ξ)))
        = PointDerivation.map (p j) (PointDerivation.map (s j) ξ) := congrArg _ (hj' ξ)
      _ = ξ := map_map_same hs j ξ
  · refine StatementNotions.eq_of_map_eq fun ξ => ?_
    calc PointDerivation.map (π i) (PointDerivation.map (s j) (PointDerivation.map (p j)
          (PointDerivation.map (σ i) ξ)))
        = PointDerivation.map (π i) (PointDerivation.map (σ i) ξ) := congrArg _ (hj ξ)
      _ = ξ := map_map_same hσ i ξ
  · have h : (σ i).comp (p l) =
        (Bialgebra.unitBialgHom k (S i)).comp (Bialgebra.counitBialgHom k (B l)) := by
      refine StatementNotions.eq_of_map_eq fun ξ => PointDerivation.ext fun a => ?_
      have h1 : PointDerivation.map ((σ i).comp (p l)) ξ = 0 :=
        (congrArg (PointDerivation.map (p l)) (hj ξ)).symm.trans
          (map_map_of_ne hs' j l hl.symm (PointDerivation.map (p j) (PointDerivation.map (σ i) ξ)))
      rw [h1, PointDerivation.toForm_map]
      change _ = PointDerivation.toForm k (S i) ξ (algebraMap k (S i) (counit a))
      rw [Algebra.algebraMap_eq_smul_one, map_smul, PointDerivation.toForm_one, smul_zero, map_zero,
        LinearMap.zero_apply]
    exact DFunLike.congr_fun h x

end Hopf

section Scheme

open MonoidalCategory CartesianMonoidalCategory MonObj

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A] {r : ℕ}
  {S : Fin r → Type u} [∀ i, CommRing (S i)] [∀ i, HopfAlgebra k (S i)]
  {p : ∀ i, (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of k)) ⟶
    (Spec (CommRingCat.of (S i))).asOver (Spec (CommRingCat.of k))} [∀ i, IsMonHom (p i)]

/-- **The projections and the inclusions of the factors** of a product of affine groups, on
functions. -/
theorem exists_factorMaps_of_isLimit (hp : IsLimit (Fan.mk _ p)) :
    ∃ (π : ∀ i, S i →ₐc[k] A) (σ : ∀ i, A →ₐc[k] S i), (∀ i x, σ i (π i x) = x) ∧
      (∀ i j, i ≠ j → ∀ x, σ i (π j x) = algebraMap k (S i) (counit x)) ∧
      (∀ i, algHomEquivSpec (π i : S i →ₐ[k] A) = p i) ∧
      ∀ (R : Type u) [CommRing R] [Algebra k R] (v w : A →ₐ[k] R),
        (∀ i x, v (π i x) = w (π i x)) → v = w := by
  classical
  let G (i) := (Spec (CommRingCat.of (S i))).asOver (Spec (CommRingCat.of k))
  let q (i) : ∀ j, G i ⟶ G j := Function.update (fun _ => 1) i (𝟙 (G i))
  have hq (i) : q i i = 𝟙 _ := Function.update_self _ _ _
  have hq' {i j} (h : j ≠ i) : q i j = 1 := Function.update_of_ne h _ _
  have hqm (i j) : IsMonHom (q i j) := by
    by_cases h : j = i
    · subst h
      rw [hq]
      infer_instance
    · rw [hq' h]
      exact inferInstanceAs (IsMonHom (toUnit (G i) ≫ (MonObj.one : 𝟙_ _ ⟶ G j)))
  let s (i) : G i ⟶ (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of k)) :=
    hp.lift (Fan.mk (G i) (q i))
  have hs (i j) : s i ≫ p j = q i j := hp.fac _ ⟨j⟩
  have hsm (i) : IsMonHom (s i) := StatementNotions.isMonHom_of_isLimit hp _ fun j => by
    rw [hs]
    infer_instance
  choose π hπ using fun i => StatementNotions.exists_bialgHom (p i)
  choose σ hσ using fun i => StatementNotions.exists_bialgHom (s i)
  have h (i j) : algHomEquivSpec ((σ i : A →ₐ[k] S i).comp (π j : S j →ₐ[k] A)) = q i j := by
    rw [algHomEquivSpec_comp, hπ, hσ, hs]
  refine ⟨π, σ, fun i x => ?_, fun i j hij x => ?_, hπ, fun R _ _ v w hvw => ?_⟩
  · exact DFunLike.congr_fun
      (algHomEquivSpec.injective ((h i i).trans ((hq i).trans algHomEquivSpec_id.symm))) x
  · exact DFunLike.congr_fun (algHomEquivSpec.injective
      ((h i j).trans ((hq' hij.symm).trans algHomEquivSpec_one.symm))) x
  · refine algHomEquivSpec.injective (hp.hom_ext fun ⟨j⟩ => ?_)
    change algHomEquivSpec v ≫ p j = algHomEquivSpec w ≫ p j
    rw [← hπ, ← algHomEquivSpec_comp, ← algHomEquivSpec_comp]
    exact congrArg algHomEquivSpec (AlgHom.ext (hvw j))

end Scheme

section Compact

open LieAlgebra LieAlgebra.IsKilling LowDimensionalTopology.Complexification FurtherProofs.CompactFactors
open scoped Matrix.Norms.L2Operator DirectSum

/-- A simply connected compact group of unitary matrices is a compact form of the complex span of
its Lie algebra. -/
theorem exists_isSimplyConnectedCompactForm {n : ℕ} (K : Subgroup (Matrix.unitaryGroup (Fin n) ℂ))
    [CompactSpace K] [SimplyConnectedSpace K] :
    ∃ L : LieSubalgebra ℂ (Matrix (Fin n) (Fin n) ℂ), IsKilling ℂ L ∧
      IsSimplyConnectedCompactForm (K.toSubmonoid.map (Matrix.unitaryGroup (Fin n) ℂ).subtype)
        (L.incl : L →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) := by
  let ι : K →* Matrix (Fin n) (Fin n) ℂ := (Matrix.unitaryGroup (Fin n) ℂ).subtype.comp K.subtype
  have hι : Continuous ι := continuous_subtype_val.comp continuous_subtype_val
  have hinj : Function.Injective ι := Subtype.val_injective.comp Subtype.val_injective
  obtain ⟨L, hL, hK⟩ := WittenVolume.exists_isKilling_span_lieAlgebra hι hinj fun g => g.1.2
  have hM : K.toSubmonoid.map (Matrix.unitaryGroup (Fin n) ℂ).subtype = MonoidHom.mrange ι := by
    rw [MonoidHom.mrange_comp]
    exact congrArg _ (Submonoid.mrange_subtype K.toSubmonoid).symm
  let h₁ : K ≃ₜ MonoidHom.mrange ι := (hι.subtype_mk _).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective ι.mrangeRestrict
      ⟨fun a b h => hinj (congrArg (fun x : MonoidHom.mrange ι => x.1) h),
        ι.mrangeRestrict_surjective⟩)
  rw [hM]
  exact ⟨L, hK,
    { isUnit := by
        rintro _ ⟨a, rfl⟩
        exact (Group.isUnit a).map ι
      isCompact := by
        rw [MonoidHom.coe_mrange]
        exact isCompact_range hι
      simplyConnectedSpace := h₁.symm.toHomotopyEquiv.simplyConnectedSpace
      map_lie := fun _ _ => rfl
      injective := Subtype.val_injective
      range_eq := (show LinearMap.range (L.incl : L →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) = L.toSubmodule
        from SetLike.coe_injective Subtype.range_coe).trans hL }⟩

/-- **The simple factors of a complexification are complexifications**: if the complexification of
a simply connected compact group is a product of connected groups with simple Lie algebras, then
each of these is the complexification of a simply connected compact group with a simple Lie
algebra. -/
theorem exists_isComplexification_factor {n : ℕ} {K : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}
    [CompactSpace K] [SimplyConnectedSpace K] {A : Type} [CommRing A] [HopfAlgebra ℂ A]
    {ι : K →* WithConv (A →ₐ[ℂ] ℂ)} (hι : IsComplexification ι) {r : ℕ} {S : Fin r → Type}
    [∀ i, CommRing (S i)] [∀ i, HopfAlgebra ℂ (S i)] [∀ i, Algebra.FiniteType ℂ (S i)]
    {p : ∀ i, (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℂ)) ⟶
      (Spec (CommRingCat.of (S i))).asOver (Spec (CommRingCat.of ℂ))} [∀ i, IsMonHom (p i)]
    (hp : IsLimit (Fan.mk _ p))
    (hS : ∀ i, IsDomain (S i) ∧ LieAlgebra.IsSimple ℂ (PointDerivation ℂ (S i))) (i : Fin r) :
    ∃ (K' : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)) (_ : CompactSpace K') (L' : Type)
      (_ : LieRing L') (_ : LieAlgebra ℂ L') (_ : IsKilling ℂ L') (_ : LieAlgebra.IsSimple ℂ L')
      (_ : FiniteDimensional ℂ L') (φ : L' →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ)
      (κ : K' →* WithConv (S i →ₐ[ℂ] ℂ)),
      IsSimplyConnectedCompactForm (K'.toSubmonoid.map (Matrix.unitaryGroup (Fin n) ℂ).subtype) φ ∧
        IsComplexification κ := by
  obtain ⟨L, _, hK⟩ := exists_isSimplyConnectedCompactForm K
  have hfin : {I : LieIdeal ℂ L | IsAtom I}.Finite :=
    WellFoundedGT.finite_of_sSupIndep IsSemisimple.sSupIndep_isAtom
  obtain ⟨m, I, hI, ⟨ψ⟩⟩ := LieAlgebra.IsSemisimple.exists_equiv_directSum hfin
  have hsimple (j) : LieAlgebra.IsSimple ℂ (I j) := IsSemisimple.isSimple_of_isAtom _ (hI j)
  obtain ⟨K', e, hcomp, -, hφ⟩ := exists_factors hK ψ.symm
  let ρ (j) : K' j →* Matrix (Fin n) (Fin n) ℂ :=
    (Matrix.unitaryGroup (Fin n) ℂ).subtype.comp (K' j).subtype
  have hρ (j) : Continuous (ρ j) := continuous_subtype_val.comp continuous_subtype_val
  have hinj (j) : Function.Injective (ρ j) := Subtype.val_injective.comp Subtype.val_injective
  have hmem (j) (g) : ρ j g ∈ Matrix.unitaryGroup (Fin n) ℂ := g.1.2
  have hM (j) : (K' j).toSubmonoid.map (Matrix.unitaryGroup (Fin n) ℂ).subtype =
      MonoidHom.mrange (ρ j) := by
    rw [MonoidHom.mrange_comp]
    exact congrArg _ (Submonoid.mrange_subtype (K' j).toSubmonoid).symm
  have hsc (j) : SimplyConnectedSpace (K' j) :=
    simplyConnectedSpace (hρ j) (hinj j) (hM j ▸ hφ j)
  have hκ (j) := isComplexification_toPoints (hρ j) (hinj j) (hmem j)
  obtain ⟨f, s, hf, hs, hs'⟩ := exists_factorMaps hι hκ e
  obtain ⟨π, σ, hσ, hσ', -, hπ⟩ := exists_factorMaps_of_isLimit hp
  have hB (j) : IsDomain (ClosureRing (ρ j)) ∧
      LieAlgebra.IsSimple ℂ (PointDerivation ℂ (ClosureRing (ρ j))) := by
    obtain ⟨η, -⟩ := FurtherProofs.VerlindeRow.exists_lieEquiv (hρ j) (hinj j) (hmem j)
      (hφ j).map_lie (hφ j).injective (hM j ▸ (hφ j).range_eq)
    exact ⟨isDomain_of_isComplexification (hκ j),
      LieAlgebra.isSimple_of_lieEquiv η.symm (hsimple j)⟩
  have hv (v w : A →ₐ[ℂ] DualNumber ℂ) (h : ∀ j x, v (f j x) = w (f j x)) : v = w := by
    let f' (j) : ClosureRing (ρ j) →ₐ[ℂ] A := f j
    obtain ⟨u, -, hu⟩ := existsUnique_algHom (f := f') hι hκ e hf fun j => w.comp (f' j)
    exact (hu v fun j => AlgHom.ext (h j)).trans (hu w fun _ => rfl).symm
  obtain ⟨j, ⟨E, -⟩, -⟩ := exists_bialgEquiv_factor hσ hσ' (hπ _) hs hs' hv hS hB i
  refine ⟨K' j, hcomp j, I j, inferInstance, inferInstance, inferInstance, hsimple j, inferInstance,
    _, (pointComap (E : S i →ₐc[ℂ] ClosureRing (ρ j))).comp (toPoints (ρ j)), hφ j, ?_, ?_⟩
  · exact (hκ j).injective.comp E.injective
  · rw [← (hκ j).range_eq]
    exact E.surjective.range_comp fun (f : ClosureRing (ρ j)) g => (toPoints (ρ j) g).ofConv f

end Compact

end Supplements
