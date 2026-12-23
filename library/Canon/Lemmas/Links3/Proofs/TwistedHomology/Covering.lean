import Canon.Lemmas.Links3.Proofs.TwistedHomology.Chains
import Canon.Published3.TwistedHomology.Covering

/-!
# Chains with twisted coefficients of a covering space

The isomorphisms that `Canon.Lemmas.TwistedAlexander.CoveringShapiro` uses for the twisted chains of
a covering space are those of `Canon.Published3.TwistedHomology.Covering`.

## Main results

* `coveringSubgroupTwistedChainsIso_eq`: the chains of the universal cover of a covering space.
* `cosetTwistedChainsIso_hom_comp`: the two forms of Shapiro's lemma for the cosets of a subgroup
  are inverse to each other.
* `coveringCosetChainsIso_eq`, `coveringCosetModuleEquiv_eq`: the covering formula for chains and
  for twisted Alexander modules.
-/

universe u

open CategoryTheory Opposite Simplicial AlgebraicTopology
open scoped LaurentPolynomial TensorProduct

noncomputable section

namespace Published3.Links.TwistedChains

open TwistedHomology

/-- **The universal cover of a covering space** gives the same isomorphism of twisted chains. -/
theorem coveringSubgroupTwistedChainsIso_eq {k X Y : Type u} [CommRing k] [TopologicalSpace X]
    [TopologicalSpace Y] {q : Y → X} (cov : IsCoveringMap q) (y₀ : Y)
    (T : Subgroup (FundamentalGroup Y y₀))
    (A : Rep.{u} k (T.map (FundamentalGroup.map ⟨q, cov.continuous⟩ y₀))) :
    coveringSubgroupTwistedChainsIso cov y₀ T k A = coveringTwistedChainsIso cov y₀ T A := by
  refine Iso.ext (Eq.trans (twistedChainsMap_eq _ _ _) ?_)
  refine HomologicalComplex.hom_ext _ _ fun n => twistedChains_hom_ext fun x a => ?_
  refine (twistedChainsMap_f_twistedChain _ _ _ n x a).trans ?_
  exact (twistedChainsMap_f_twistedChain _ _ _ n x a).symm

/-- The value of a composite of two maps of twisted chains on the class of a simplex with a
coefficient. -/
theorem twistedChainsMap_comp_f_twistedChain {k G H K : Type u} [CommRing k] [Group G] [Group H]
    [Group K] {A : Rep.{u} k G} {B : Rep.{u} k H} {C : Rep.{u} k K}
    {L : SimplicialObject (Action (Type u) G)} {M : SimplicialObject (Action (Type u) H)}
    {N : SimplicialObject (Action (Type u) K)} (e : G →* H) (e' : H →* K)
    (θ : L ⟶ M ⋙ Action.res (Type u) e) (φ : A ⟶ Rep.res e B)
    (θ' : M ⟶ N ⋙ Action.res (Type u) e') (φ' : B ⟶ Rep.res e' C) (n : ℕ)
    (x : (L.obj (op ⦋n⦌)).V) (a : A.V) :
    (twistedChainsMap e θ φ ≫ twistedChainsMap e' θ' φ').f n (twistedChain A L n x a) =
      twistedChain C N n ((θ'.app (op ⦋n⦌)).hom ((θ.app (op ⦋n⦌)).hom x)) (φ'.hom (φ.hom a)) :=
  (congrArg ((twistedChainsMap e' θ' φ').f n) (twistedChainsMap_f_twistedChain e θ φ n x a)).trans
    (twistedChainsMap_f_twistedChain e' θ' φ' n _ _)

section Coset

variable {π : Type} [Group π] (S : Subgroup π) (φ : π →* Multiplicative ℤ) (R : Type) [CommRing R]
  (L : SimplicialObject (Action Type π))

/-- The map `p ⊗ r ↦ r p` of the coefficients of a subgroup. -/
def weightMap : subgroupCoefficients S φ R ⟶
    Rep.res (MonoidHom.id S) (Rep.of (TwistedAlexanderB.weightRep (R := R) (φ.comp S.subtype))) :=
  Rep.ofHom ⟨(TensorProduct.AlgebraTensorModule.rid R R[T;T⁻¹] R[T;T⁻¹]).toLinearMap, fun _ =>
    TensorProduct.AlgebraTensorModule.ext fun p r => (mul_smul_comm r _ p).symm⟩

/-- The coset `S` with the coefficient `p` in the induced representation. -/
theorem cosetRepEquivInd_cosetInclusion (v : R[T;T⁻¹] ⊗[R] R) :
    TwistedAlexanderB.cosetRepEquivInd φ S ((cosetInclusion S φ R).hom v) =
      Representation.IndV.mk S.subtype (TwistedAlexanderB.weightRep (R := R) (φ.comp S.subtype)) 1
        ((weightMap S φ R).hom v) := by
  obtain ⟨p, rfl⟩ := exists_eq_smul_one_tmul_one R v
  have h : TwistedAlexanderB.cosetRepEquivInd φ S
      ((1 : R[T;T⁻¹]) ⊗ₜ[R] MonoidAlgebra.single ((1 : π) : π ⧸ S) (1 : R)) =
      Representation.IndV.mk S.subtype (TwistedAlexanderB.weightRep (R := R) (φ.comp S.subtype)) 1
        1 := by
    refine (congrArg (TwistedAlexanderB.cosetEquivInduced φ S)
      (TwistedAlexanderB.tensorFinsuppEquiv_tmul_single R (π ⧸ S) 1 _ 1)).trans ?_
    refine (TwistedAlexanderB.cosetEquivInduced_single_mk φ S 1 _).trans ?_
    rw [inv_one, φ.map_one, toAdd_one, neg_zero, LaurentPolynomial.T_zero, one_mul, one_smul]
  rw [cosetInclusion_hom_smul]
  refine (map_smul (TwistedAlexanderB.cosetRepEquivInd φ S) p _).trans ?_
  rw [h, ← map_smul]
  refine congrArg _ ((map_smul (TensorProduct.AlgebraTensorModule.rid R R[T;T⁻¹] R[T;T⁻¹]) p
    (1 ⊗ₜ[R] 1)).trans (congrArg (p • ·) (one_smul R 1))).symm

/-- The two isomorphisms of Shapiro's lemma for the cosets of a subgroup are inverse to each other,
up to the isomorphism `p ⊗ r ↦ r p` of the coefficients of the subgroup. -/
theorem cosetTwistedChainsIso_hom_comp :
    (cosetTwistedChainsIso S φ R L).hom ≫ (TwistedAlexanderB.cosetTwistedChainsIso φ S L).hom =
      twistedChainsMap (MonoidHom.id S) (𝟙 (L ⋙ Action.res Type S.subtype)) (weightMap S φ R) := by
  have h := congrArg Iso.hom (twistedChainsIndIso_eq S.subtype
    (Rep.of (TwistedAlexanderB.weightRep (R := R) (φ.comp S.subtype))) L)
  refine (congrArg (fun f => (cosetTwistedChainsIso S φ R L).hom ≫ _ ≫ f) h).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq _).2 ?_)
  refine HomologicalComplex.hom_ext _ _ fun n => twistedChains_hom_ext fun x v => ?_
  refine (congrArg _ (twistedChainsMap_f_twistedChain _ _ _ n x v)).trans ?_
  refine Eq.trans ?_ (congrArg _ (twistedChainsMap_f_twistedChain _ _ _ n x v)).symm
  refine Eq.trans ?_ (twistedChainsMap_f_twistedChain _ _ _ n _ _).symm
  exact congrArg (twistedChain (Rep.ind S.subtype
    (Rep.of (TwistedAlexanderB.weightRep (R := R) (φ.comp S.subtype)))) L n x)
    (cosetRepEquivInd_cosetInclusion S φ R v)

end Coset

section Map

variable {π π' : Type} [Group π] [Group π'] (f : π →* π') (S : Subgroup π)
  (φ : π' →* Multiplicative ℤ) (R : Type) [CommRing R]
  {L : SimplicialObject (Action Type π)} {M : SimplicialObject (Action Type π')}
  (θ : L ⟶ M ⋙ Action.res Type f)

/-- The official isomorphism for the cosets of a subgroup is natural in the group. -/
theorem cosetTwistedChainsIso_hom_twistedChainsMap :
    (cosetTwistedChainsIso S (φ.comp f) R L).hom ≫
        twistedChainsMap f θ (cosetCoefficientsMap f S φ R) =
      twistedChainsMap (f.subgroupMap S) (subgroupSimplicialMap f S θ)
          (subgroupCoefficientsMap f S φ R) ≫
        (cosetTwistedChainsIso (S.map f) φ R M).hom := by
  refine HomologicalComplex.hom_ext _ _ fun n => twistedChains_hom_ext fun x v => ?_
  obtain ⟨p, rfl⟩ := exists_eq_smul_one_tmul_one R v
  refine (congrArg _ (twistedChainsMap_f_twistedChain _ _ _ n x _)).trans ?_
  refine (twistedChainsMap_f_twistedChain _ _ _ n _ _).trans ?_
  refine Eq.trans ?_ (congrArg _ (twistedChainsMap_f_twistedChain _ _ _ n x _)).symm
  refine Eq.trans ?_ (twistedChainsMap_f_twistedChain _ _ _ n _ _).symm
  refine congrArg (twistedChain (cosetCoefficients (S.map f) φ R) M n ((θ.app (op ⦋n⦌)).hom x)) ?_
  change cosetCoefficientsLinearMap f S R
      (p • ((1 : R[T;T⁻¹]) ⊗ₜ[R] MonoidAlgebra.single ((1 : π) : π ⧸ S) (1 : R))) =
    p • ((1 : R[T;T⁻¹]) ⊗ₜ[R] MonoidAlgebra.single ((1 : π') : π' ⧸ S.map f) (1 : R))
  rw [map_smul, cosetCoefficientsLinearMap_tmul, map_one]

/-- The map of coefficients `p ⊗ r ↦ r p` is natural in the group. -/
theorem twistedChainsMap_weightMap_comp :
    twistedChainsMap (MonoidHom.id S) (𝟙 (L ⋙ Action.res Type S.subtype))
          (weightMap S (φ.comp f) R) ≫
        twistedChainsMap (f.subgroupMap S) (subgroupSimplicialMap f S θ)
          (𝟙 (Rep.res (f.subgroupMap S) (Rep.of
            (TwistedAlexanderB.weightRep (R := R) (φ.comp (S.map f).subtype))))) =
      twistedChainsMap (f.subgroupMap S) (subgroupSimplicialMap f S θ)
          (subgroupCoefficientsMap f S φ R) ≫
        twistedChainsMap (MonoidHom.id (S.map f)) (𝟙 (M ⋙ Action.res Type (S.map f).subtype))
          (weightMap (S.map f) φ R) := by
  refine HomologicalComplex.hom_ext _ _ fun n => twistedChains_hom_ext fun x v => ?_
  refine (twistedChainsMap_comp_f_twistedChain (MonoidHom.id S) (f.subgroupMap S)
    _ _ _ _ n x v).trans ?_
  refine Eq.trans ?_ (twistedChainsMap_comp_f_twistedChain (f.subgroupMap S)
    (MonoidHom.id (S.map f)) _ _ _ _ n x v).symm
  exact congrArg₂ (fun y w => twistedChain (Rep.of (TwistedAlexanderB.weightRep (R := R)
    (φ.comp (S.map f).subtype))) (M ⋙ Action.res Type (S.map f).subtype) n y w) rfl rfl

end Map

/-- A morphism that is determined by four commutative squares. -/
theorem comp_comp_inv_eq {C : Type*} [Category* C] {A A' B B' D D' : C} (i : A ≅ B) {e : B ⟶ D}
    {w : A ⟶ D} (h : i.hom ≫ e = w) {c : D ⟶ D'} {s : A ⟶ A'} {w' : A' ⟶ D'}
    (h' : w ≫ c = s ≫ w') {i' : A' ⟶ B'} {e' : B' ≅ D'} (h'' : i' ≫ e'.hom = w') {q : B ⟶ B'}
    (hq : i.hom ≫ q = s ≫ i') : e ≫ c ≫ e'.inv = q := by
  rw [← cancel_epi i.hom, hq, ← Category.assoc, h, ← Category.assoc, h', ← h'', Category.assoc,
    Category.assoc, e'.hom_inv_id, Category.comp_id]

section CoveringCoset

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {q : Y → X}
  (cov : IsCoveringMap q) (y₀ : Y) (H : Subgroup (FundamentalGroup Y y₀))
  (φ : FundamentalGroup X (q y₀) →* Multiplicative ℤ) (R : Type) [CommRing R]

/-- **The covering formula for chains** gives the same isomorphism. -/
theorem coveringCosetChainsIso_eq :
    TwistedAlexanderB.coveringCosetChainsIso cov y₀ φ H = coveringCosetChainsIso cov y₀ H φ R := by
  refine Iso.ext (comp_comp_inv_eq
    (cosetTwistedChainsIso H (φ.comp (FundamentalGroup.map ⟨q, cov.continuous⟩ y₀)) R
      (liftedSimplicesAction Y y₀))
    (cosetTwistedChainsIso_hom_comp H _ R (liftedSimplicesAction Y y₀))
    (Eq.trans ?_ (twistedChainsMap_weightMap_comp (FundamentalGroup.map ⟨q, cov.continuous⟩ y₀) H φ
      R (liftedSimplicesMap ⟨q, cov.continuous⟩ y₀)))
    (cosetTwistedChainsIso_hom_comp (H.map _) φ R (liftedSimplicesAction X (q y₀)))
    (cosetTwistedChainsIso_hom_twistedChainsMap (FundamentalGroup.map ⟨q, cov.continuous⟩ y₀) H φ R
      (liftedSimplicesMap ⟨q, cov.continuous⟩ y₀)))
  have h := congrArg Iso.hom (coveringSubgroupTwistedChainsIso_eq cov y₀ H
    (Rep.of (TwistedAlexanderB.weightRep (R := R)
        (φ.comp (H.map (FundamentalGroup.map ⟨q, cov.continuous⟩ y₀)).subtype))))
  exact congrArg (fun c => _ ≫ c) h

/-- **The covering formula for twisted Alexander modules** gives the same isomorphism. -/
theorem coveringCosetModuleEquiv_eq (i : ℕ) :
    TwistedAlexanderB.coveringCosetModuleEquiv cov y₀ φ H i =
      coveringCosetModuleEquiv cov y₀ H φ R i :=
  congrArg (fun e => ((HomologicalComplex.homologyFunctor _ _ i).mapIso e).toLinearEquiv)
    (coveringCosetChainsIso_eq cov y₀ H φ R)

end CoveringCoset

end Published3.Links.TwistedChains
