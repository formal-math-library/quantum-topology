/-
Shapiro's lemma for the twisted chains of a covering space: the covering formula for twisted
Alexander polynomials in every degree.
-/
import Canon.Lemmas.TwistedAlexander.LiftedFunctoriality
import Canon.Lemmas.TwistedAlexander.Coset
import Canon.Lemmas.TwistedAlexander.Shapiro
import Canon.Lemmas.TwistedAlexander.Coefficients
import Canon.Lemmas.RingTheory.ModuleOrderTransport
import Mathlib.RepresentationTheory.Homological.GroupHomology.Shapiro

/-!
# The covering formula for twisted Alexander polynomials

Let `q : Y → X` be a covering map, `y : Y`, and `q_* : π₁(Y, y) → π₁(X, q y)` the induced
homomorphism, which is injective.  The universal cover of `Y` is the universal cover of `X`:
the lifted simplices of `(Y, y)` are in bijection with those of `(X, q y)`, compatibly with the
deck transformations along `q_*` (`LiftedSimplex.push_injective_of_isCoveringMap`,
`LiftedSimplex.push_surjective_of_isCoveringMap`).  Shapiro's lemma, in the form of Mathlib's
`Rep.coinvariantsTensorIndNatIso`, then identifies the twisted chains of `X` with coefficients
in an induced representation with twisted chains of `Y`.

* `Rep.twistedChainsIndIso ι W L`: for `ι : G →* H`, a representation `W` of `G` and a
  simplicial set `L` with an action of `H`, the chains of `L` twisted by the representation
  induced from `W` are the chains of `L`, restricted to `G`, twisted by `W`.
* `AlgebraicTopology.coveringSubgroupTwistedChainsIso`: for a subgroup `T` of `π₁(Y, y)` the
  twisted chains of the lifted simplices of `Y` with the action of `T` are those of the lifted
  simplices of `X` with the action of `q_* T`.
* `TwistedAlexanderB.cosetRepEquivInd`: the representation of `π` on `R[π/S][t^{±1}]` is
  induced from the representation of `S` on `R[t^{±1}]` by the powers `t^{φ(s)}`.
* `TwistedAlexanderB.isModuleOrder_ofMulAction_iff_of_isCoveringMap`: the
  covering formula of Friedl and Vidussi (Lemma 2.8): for a subgroup `H` of `π₁(Y, y)`, the
  twisted Alexander polynomials of `X` for `R[π₁(X)/q_* H]` are those of `Y` for `R[π₁(Y)/H]`
  and the restricted class, in every degree.
* `TwistedAlexanderB.isModuleOrder_ofMulAction_iff_trivial_of_isCoveringMap`,
  `TwistedAlexanderB.isModuleOrder_leftRegular_iff_trivial_of_isCoveringMap`:
  the cases in which the polynomials of `Y` are the untwisted ones.
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace Rep

variable {k G H : Type u} [CommRing k] [Group G] [Group H] (ι : G →* H)

/-- **Shapiro's lemma for complexes.**  For a homomorphism `ι : G →* H`, a representation `W`
of `G` and a chain complex `C` of representations of `H`, the complex `(Ind W ⊗ C_n)_H` is
isomorphic to the complex `(W ⊗ Res C_n)_G`: Mathlib's natural isomorphism
`Rep.coinvariantsTensorIndNatIso` in every degree. -/
def coinvariantsTensorObjIndIso (C : ChainComplex (Rep.{u} k H) ℕ) (W : Rep.{u} k G) :
    C.coinvariantsTensorObj (ind ι W) ≅
      (((resFunctor ι).mapHomologicalComplex _).obj C).coinvariantsTensorObj W :=
  (NatIso.mapHomologicalComplex (coinvariantsTensorIndNatIso ι W) _).app C

/-- The complex of the linearizations of a simplicial set with an action of `H`, restricted
along `ι : G →* H`, is the complex of the linearizations of the restricted simplicial set. -/
theorem map_res_alternatingFaceMapComplex (L : SimplicialObject (Action (Type u) H)) :
    ((resFunctor ι).mapHomologicalComplex _).obj
        ((AlgebraicTopology.alternatingFaceMapComplex _).obj (L ⋙ linearization k H)) =
      (AlgebraicTopology.alternatingFaceMapComplex _).obj
        ((L ⋙ Action.res (Type u) ι) ⋙ linearization k G) :=
  Functor.congr_obj (AlgebraicTopology.map_alternatingFaceMapComplex (resFunctor (k := k) ι))
    (L ⋙ linearization k H)

/-- **Shapiro's lemma for twisted chains.**  For a homomorphism `ι : G →* H`, a representation
`W` of `G` and a simplicial set `L` with an action of `H`, the chains of `L` twisted by the
representation of `H` induced from `W` are the chains of `L`, with the action restricted to
`G`, twisted by `W`. -/
def twistedChainsIndIso (W : Rep.{u} k G) (L : SimplicialObject (Action (Type u) H)) :
    twistedChains (ind ι W) L ≅ twistedChains W (L ⋙ Action.res (Type u) ι) :=
  coinvariantsTensorObjIndIso ι _ W ≪≫
    eqToIso (congrArg (fun C => HomologicalComplex.coinvariantsTensorObj W C)
      (map_res_alternatingFaceMapComplex ι L))

end Rep

namespace AlgebraicTopology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {q : Y → X}

namespace LiftedSimplex

/-- For a covering map `q : Y → X`, lifted simplices of `(Y, y)` with the same image in
`(X, q y)` are equal. -/
theorem push_injective_of_isCoveringMap (cov : IsCoveringMap q) (y : Y)
    (n : SimplexCategoryᵒᵖ) :
    Function.Injective
      (push (⟨q, cov.continuous⟩ : C(Y, X)) : LiftedSimplex Y y n → LiftedSimplex X (q y) n) := by
  rintro ⟨τ, d⟩ ⟨τ', d'⟩ h
  have : ContractibleSpace (stdSimplex ℝ (Fin (n.unop.len + 1))) :=
    (convex_stdSimplex ℝ (Fin (n.unop.len + 1))).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  have hend : ∀ (σ : (TopCat.toSSet.obj (TopCat.of Y)).obj n)
      (c : Path.Homotopic.Quotient y ((TopCat.of Y).toSSetObjEquiv n σ (stdSimplex.vertex 0))),
      (cov.monodromy (push (⟨q, cov.continuous⟩ : C(Y, X)) (⟨σ, c⟩ : LiftedSimplex Y y n)).lift
        ⟨y, rfl⟩ : Y) = (TopCat.of Y).toSSetObjEquiv n σ (stdSimplex.vertex 0) :=
    fun σ c => congrArg Subtype.val (cov.monodromy_map c)
  have h0 : (TopCat.of Y).toSSetObjEquiv n τ (stdSimplex.vertex 0) =
      (TopCat.of Y).toSSetObjEquiv n τ' (stdSimplex.vertex 0) := by
    rw [← hend τ d, ← hend τ' d', h]
  have hq : (⟨q, cov.continuous⟩ : C(Y, X)).comp ((TopCat.of Y).toSSetObjEquiv n τ) =
      (⟨q, cov.continuous⟩ : C(Y, X)).comp ((TopCat.of Y).toSSetObjEquiv n τ') :=
    ((TopCat.of X).toSSetObjEquiv n).symm.injective (congrArg LiftedSimplex.simplex h)
  obtain rfl : τ = τ' := ((TopCat.of Y).toSSetObjEquiv n).injective
    (DFunLike.coe_injective (cov.eq_of_comp_eq (ContinuousMap.continuous _)
      (ContinuousMap.continuous _) (congrArg DFunLike.coe hq) (stdSimplex.vertex 0) h0))
  obtain rfl : d = d' := cov.injective_path_homotopic_map _ _ (sigma_mk_injective
    (β := fun σ : (TopCat.toSSet.obj (TopCat.of X)).obj n =>
      Path.Homotopic.Quotient (q y) ((TopCat.of X).toSSetObjEquiv n σ (stdSimplex.vertex 0)))
    (i := ((TopCat.of X).toSSetObjEquiv n).symm
      ((⟨q, cov.continuous⟩ : C(Y, X)).comp ((TopCat.of Y).toSSetObjEquiv n τ))) h)
  rfl

/-- For a covering map `q : Y → X`, every lifted simplex of `(X, q y)` is the image of a
lifted simplex of `(Y, y)`. -/
theorem push_surjective_of_isCoveringMap (cov : IsCoveringMap q) (y : Y)
    (n : SimplexCategoryᵒᵖ) :
    Function.Surjective
      (push (⟨q, cov.continuous⟩ : C(Y, X)) : LiftedSimplex Y y n → LiftedSimplex X (q y) n) := by
  rintro ⟨σ, c⟩
  have : ContractibleSpace (stdSimplex ℝ (Fin (n.unop.len + 1))) :=
    (convex_stdSimplex ℝ (Fin (n.unop.len + 1))).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  have : LocallyPathConnectedSpace (stdSimplex ℝ (Fin (n.unop.len + 1))) :=
    (convex_stdSimplex ℝ (Fin (n.unop.len + 1))).locallyPathConnectedSpace
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := cov.existsUnique_continuousMap_lifts
    ((TopCat.of X).toSSetObjEquiv n σ) (stdSimplex.vertex 0) (cov.monodromy c ⟨y, rfl⟩ : Y)
    (cov.monodromy c ⟨y, rfl⟩).2
  have hσ : σ =
      ((TopCat.of X).toSSetObjEquiv n).symm ((⟨q, cov.continuous⟩ : C(Y, X)).comp F) := by
    rw [Equiv.eq_symm_apply]
    exact (ContinuousMap.ext fun z => congrFun hF z).symm
  subst hσ
  refine ⟨⟨((TopCat.of Y).toSSetObjEquiv n).symm F,
    (cov.liftPathQuotient c ⟨y, rfl⟩).cast rfl hF0⟩, congrArg (Sigma.mk _) ?_⟩
  change ((cov.liftPathQuotient c ⟨y, rfl⟩).cast rfl hF0).map ⟨q, cov.continuous⟩ = c
  rw [Path.Homotopic.Quotient.map_cast, cov.map_liftPathQuotient]
  exact (Path.Homotopic.Quotient.cast_cast c _ _ _ _).trans
    (Path.Homotopic.Quotient.cast_rfl_rfl c)

end LiftedSimplex

/-- A covering map induces an injective homomorphism of fundamental groups. -/
theorem injective_fundamentalGroup_map_of_isCoveringMap (cov : IsCoveringMap q) (y : Y) :
    Function.Injective (FundamentalGroup.map (⟨q, cov.continuous⟩ : C(Y, X)) y) :=
  fun _ _ h => cov.injective_path_homotopic_map y y h

variable (cov : IsCoveringMap q) (y : Y) (T : Subgroup (FundamentalGroup Y y))

/-- The isomorphism from a subgroup of the fundamental group of a covering space onto its
image in the fundamental group of the base. -/
abbrev subgroupMapEquiv :
    T ≃* T.map (FundamentalGroup.map (⟨q, cov.continuous⟩ : C(Y, X)) y) :=
  T.equivMapOfInjective _ (injective_fundamentalGroup_map_of_isCoveringMap cov y)

/-- The image of lifted simplices under a covering map `q : Y → X`, as a map of simplicial
sets with an action of a subgroup `T` of the fundamental group of `Y`, along the isomorphism of
`T` with its image in the fundamental group of `X`. -/
def liftedSimplicesPushSubgroup :
    liftedSimplicesAction Y y ⋙ Action.res (Type u) T.subtype ⟶
      (liftedSimplicesAction X (q y) ⋙ Action.res (Type u)
        (T.map (FundamentalGroup.map (⟨q, cov.continuous⟩ : C(Y, X)) y)).subtype) ⋙
          Action.res (Type u) (subgroupMapEquiv cov y T).toMonoidHom :=
  Functor.whiskerRight (liftedSimplicesPush (⟨q, cov.continuous⟩ : C(Y, X)) y)
    (Action.res (Type u) T.subtype)

variable (k : Type u) [CommRing k]

/-- The map from the chains of the universal cover of a covering space `Y` of `X`, with the
action of a subgroup `T` of the fundamental group of `Y`, to the chains of the universal cover
of `X`, with the action of the image of `T`, twisted by a representation `W` of that image:
the class of `a ⊗ s` goes to the class of `a ⊗ (image of s)`. -/
def coveringSubgroupTwistedChainsMap
    (W : Rep.{u} k (T.map (FundamentalGroup.map (⟨q, cov.continuous⟩ : C(Y, X)) y))) :
    Rep.twistedChains (Rep.res (subgroupMapEquiv cov y T).toMonoidHom W)
        (liftedSimplicesAction Y y ⋙ Action.res (Type u) T.subtype) ⟶
      Rep.twistedChains W (liftedSimplicesAction X (q y) ⋙ Action.res (Type u)
        (T.map (FundamentalGroup.map (⟨q, cov.continuous⟩ : C(Y, X)) y)).subtype) :=
  Rep.twistedChainsMap (subgroupMapEquiv cov y T).toMonoidHom
    (𝟙 (Rep.res (subgroupMapEquiv cov y T).toMonoidHom W)) (liftedSimplicesPushSubgroup cov y T)

/-- **The universal cover of a covering space is the universal cover of the base.**  For a
covering map `q : Y → X` and a subgroup `T` of the fundamental group of `Y`, the map
`coveringSubgroupTwistedChainsMap` is an isomorphism of complexes. -/
theorem isIso_coveringSubgroupTwistedChainsMap
    (W : Rep.{u} k (T.map (FundamentalGroup.map (⟨q, cov.continuous⟩ : C(Y, X)) y))) :
    IsIso (coveringSubgroupTwistedChainsMap cov y T k W) :=
  Rep.isIso_twistedChainsMap _ (subgroupMapEquiv cov y T).bijective _ Function.bijective_id _
    (fun n => ⟨LiftedSimplex.push_injective_of_isCoveringMap cov y n,
      LiftedSimplex.push_surjective_of_isCoveringMap cov y n⟩)

/-- The isomorphism of complexes of `isIso_coveringSubgroupTwistedChainsMap`. -/
def coveringSubgroupTwistedChainsIso
    (W : Rep.{u} k (T.map (FundamentalGroup.map (⟨q, cov.continuous⟩ : C(Y, X)) y))) :
    Rep.twistedChains (Rep.res (subgroupMapEquiv cov y T).toMonoidHom W)
        (liftedSimplicesAction Y y ⋙ Action.res (Type u) T.subtype) ≅
      Rep.twistedChains W (liftedSimplicesAction X (q y) ⋙ Action.res (Type u)
        (T.map (FundamentalGroup.map (⟨q, cov.continuous⟩ : C(Y, X)) y)).subtype) :=
  haveI := isIso_coveringSubgroupTwistedChainsMap cov y T k W
  asIso (coveringSubgroupTwistedChainsMap cov y T k W)

end AlgebraicTopology

namespace TwistedAlexanderB

open scoped LaurentPolynomial TensorProduct

open LaurentPolynomial

section Coset

variable {π R : Type} [Group π] [CommRing R] (φ : π →* Multiplicative ℤ) (S : Subgroup π)

/-- The representation of `π` on `R[π/S][t^{±1}]` twisted by `φ` is the representation induced
from the subgroup `S` by the representation of `S` on `R[t^{±1}]` in which `s` acts as
multiplication by `t^{φ(s)}`. -/
def cosetRepEquivInd :
    (coefficientRep φ (Representation.ofMulAction R π (π ⧸ S))).Equiv
      (Representation.ind S.subtype (weightRep (R := R) (φ.comp S.subtype))) :=
  Representation.Equiv.mk ((tensorFinsuppEquiv R (π ⧸ S)).trans (cosetEquivInduced φ S))
    (fun g => by
      apply tensor_monoidAlgebra_hom_ext
      intro p x
      induction x using QuotientGroup.induction_on with
      | H h =>
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply]
        rw [coefficientRep_ofMulAction_tmul_single, MulAction.Quotient.smul_mk,
          tensorFinsuppEquiv_tmul_single, tensorFinsuppEquiv_tmul_single, one_smul, one_smul,
          cosetEquivInduced_single_mk, cosetEquivInduced_single_mk, Representation.ind_mk,
          smul_eq_mul, mul_inv_rev, φ.map_mul, toAdd_mul, ← mul_assoc, ← T_add, neg_add_rev,
          neg_add_cancel_right])

/-- For a simplicial set `L` with an action of `π`, the chains of `L` twisted by the
representation of `π` on `R[π/S][t^{±1}]` are the chains of `L`, with the action restricted to
the subgroup `S`, twisted by the representation of `S` on `R[t^{±1}]` in which `s` acts as
multiplication by `t^{φ(s)}`. -/
def cosetTwistedChainsIso (L : SimplicialObject (Action Type π)) :
    Rep.twistedChains (Rep.of (coefficientRep φ (Representation.ofMulAction R π (π ⧸ S)))) L ≅
      Rep.twistedChains (Rep.of (weightRep (R := R) (φ.comp S.subtype)))
        (L ⋙ Action.res Type S.subtype) :=
  ((NatIso.mapHomologicalComplex ((Rep.coinvariantsTensor R[T;T⁻¹] π).mapIso
      (Rep.mkIso (cosetRepEquivInd φ S))) _).app _ :
    Rep.twistedChains (Rep.of (coefficientRep φ (Representation.ofMulAction R π (π ⧸ S)))) L ≅
      Rep.twistedChains (Rep.ind S.subtype (Rep.of (weightRep (R := R) (φ.comp S.subtype)))) L) ≪≫
    Rep.twistedChainsIndIso S.subtype (Rep.of (weightRep (R := R) (φ.comp S.subtype))) L

end Coset

section Covering

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {q : Y → X}
  (cov : IsCoveringMap q) (y : Y) {R : Type} [CommRing R]
  (φ : FundamentalGroup X (q y) →* Multiplicative ℤ) (H : Subgroup (FundamentalGroup Y y))

/-- For a covering map `q : Y → X` and a subgroup `H` of the fundamental group of `Y`, the
chains of the universal cover of `Y` twisted by `R[π₁(Y)/H][t^{±1}]` are isomorphic to the
chains of the universal cover of `X` twisted by `R[π₁(X)/q_*H][t^{±1}]`. -/
def coveringCosetChainsIso :
    (AlgebraicTopology.universalCoverChains R[T;T⁻¹] Y y).coinvariantsTensorObj
        (Rep.of (coefficientRep (φ.comp (FundamentalGroup.map ⟨q, cov.continuous⟩ y))
          (Representation.ofMulAction R (FundamentalGroup Y y) (FundamentalGroup Y y ⧸ H)))) ≅
      (AlgebraicTopology.universalCoverChains R[T;T⁻¹] X (q y)).coinvariantsTensorObj
        (Rep.of (coefficientRep φ (Representation.ofMulAction R (FundamentalGroup X (q y))
          (FundamentalGroup X (q y) ⧸ H.map (FundamentalGroup.map ⟨q, cov.continuous⟩ y))))) :=
  cosetTwistedChainsIso (φ.comp (FundamentalGroup.map ⟨q, cov.continuous⟩ y)) H
      (AlgebraicTopology.liftedSimplicesAction Y y) ≪≫
    AlgebraicTopology.coveringSubgroupTwistedChainsIso cov y H R[T;T⁻¹]
      (Rep.of (weightRep (R := R)
        (φ.comp (H.map (FundamentalGroup.map ⟨q, cov.continuous⟩ y)).subtype))) ≪≫
    (cosetTwistedChainsIso φ (H.map (FundamentalGroup.map ⟨q, cov.continuous⟩ y))
      (AlgebraicTopology.liftedSimplicesAction X (q y))).symm

/-- **The covering formula** (Friedl–Vidussi, Lemma 2.8), for the modules.  For a covering map
`q : Y → X` and a subgroup `H` of the fundamental group of `Y`, the twisted Alexander module of
`Y` for the representation on `R[π₁(Y)/H]` and the restriction of the class `φ` is, in every
degree, the twisted Alexander module of `X` for the representation on `R[π₁(X)/q_*H]`. -/
def coveringCosetModuleEquiv (i : ℕ) :
    TwistedAlexanderB.module (φ.comp (FundamentalGroup.map ⟨q, cov.continuous⟩ y))
        (Representation.ofMulAction R (FundamentalGroup Y y) (FundamentalGroup Y y ⧸ H)) i
      ≃ₗ[R[T;T⁻¹]]
    TwistedAlexanderB.module φ (Representation.ofMulAction R (FundamentalGroup X (q y))
      (FundamentalGroup X (q y) ⧸ H.map (FundamentalGroup.map ⟨q, cov.continuous⟩ y))) i :=
  ((HomologicalComplex.homologyFunctor _ _ i).mapIso
    (coveringCosetChainsIso cov y φ H)).toLinearEquiv

/-- **The covering formula** (Friedl–Vidussi, Lemma 2.8).  Let `q : Y → X` be a covering map
and `H` a subgroup of the fundamental group of `Y`, with image `q_*H` in the fundamental group
of `X`.  In every degree, the twisted Alexander polynomials of `X` for the representation on
`R[π₁(X)/q_*H]` are the twisted Alexander polynomials of `Y` for the representation on
`R[π₁(Y)/H]` and the restriction of the class `φ`. -/
theorem isModuleOrder_ofMulAction_iff_of_isCoveringMap (i : ℕ) (Δ : R[T;T⁻¹]) :
    IsModuleOrder φ (Representation.ofMulAction R (FundamentalGroup X (q y))
        (FundamentalGroup X (q y) ⧸ H.map (FundamentalGroup.map ⟨q, cov.continuous⟩ y))) i Δ ↔
      IsModuleOrder (φ.comp (FundamentalGroup.map ⟨q, cov.continuous⟩ y))
        (Representation.ofMulAction R (FundamentalGroup Y y) (FundamentalGroup Y y ⧸ H)) i Δ :=
  ⟨fun h => Module.IsOrderB.map_linearEquiv (coveringCosetModuleEquiv cov y φ H i).symm h,
    fun h => Module.IsOrderB.map_linearEquiv (coveringCosetModuleEquiv cov y φ H i) h⟩

end Covering

section Equiv

variable {π R V V' : Type} [Group π] [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup V'] [Module R V'] (φ : π →* Multiplicative ℤ) {ρ : Representation R π V}
  {ρ' : Representation R π V'}

/-- A linear isomorphism `f : V ≃ V'` with `f (ρ(g) v) = ρ'(g) f(v)` gives an equivalence of the
representations on `V[t^{±1}]` and `V'[t^{±1}]`. -/
def coefficientRepEquiv (f : V ≃ₗ[R] V') (hf : ∀ (g : π) (v : V), f (ρ g v) = ρ' g (f v)) :
    (coefficientRep φ ρ).Equiv (coefficientRep φ ρ') :=
  Representation.Equiv.mk
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R[T;T⁻¹] R[T;T⁻¹]) f)
    (fun g => by
      refine LinearMap.ext fun x => ?_
      induction x using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero]
      | add a b ha hb => rw [map_add, map_add, ha, hb]
      | tmul p v =>
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
        rw [coefficientRep_apply_tmul, TensorProduct.AlgebraTensorModule.congr_tmul,
          TensorProduct.AlgebraTensorModule.congr_tmul, coefficientRep_apply_tmul, hf]
        rfl)

end Equiv

section EquivSpace

variable {N : Type} [TopologicalSpace N] {x₀ : N} {R V V' : Type} [CommRing R] [AddCommGroup V]
  [Module R V] [AddCommGroup V'] [Module R V'] (φ : FundamentalGroup N x₀ →* Multiplicative ℤ)
  {ρ : Representation R (FundamentalGroup N x₀) V}
  {ρ' : Representation R (FundamentalGroup N x₀) V'}

/-- Isomorphic representations have the same twisted Alexander polynomials, in every degree. -/
theorem isModuleOrder_iff_of_linearEquiv (f : V ≃ₗ[R] V')
    (hf : ∀ (g : FundamentalGroup N x₀) (v : V), f (ρ g v) = ρ' g (f v)) (i : ℕ)
    (Δ : R[T;T⁻¹]) :
    IsModuleOrder φ ρ i Δ ↔ IsModuleOrder φ ρ' i Δ := by
  have e2 : TwistedAlexanderB.module φ ρ i ≃ₗ[R[T;T⁻¹]] TwistedAlexanderB.module φ ρ' i :=
    (coefficientRepEquiv φ f hf).coinvariantsTensorHomologyEquiv _ i
  exact ⟨fun h => Module.IsOrderB.map_linearEquiv e2 h,
    fun h => Module.IsOrderB.map_linearEquiv e2.symm h⟩

end EquivSpace

section Corollaries

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {q : Y → X}
  (cov : IsCoveringMap q) (y : Y) {R : Type} [CommRing R]
  (φ : FundamentalGroup X (q y) →* Multiplicative ℤ)

/-- The linear isomorphism from the free module on the one coset of the whole group to the
ring. -/
def monoidAlgebraQuotientTopEquiv (G : Type) [Group G] :
    MonoidAlgebra R (G ⧸ (⊤ : Subgroup G)) ≃ₗ[R] R :=
  haveI : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
  (MonoidAlgebra.coeffLinearEquiv R).trans
    (Finsupp.uniqueLinearEquiv R R (QuotientGroup.mk 1 : G ⧸ (⊤ : Subgroup G)))

/-- The isomorphism `monoidAlgebraQuotientTopEquiv` sends the coset with coefficient `r` to
`r`. -/
theorem monoidAlgebraQuotientTopEquiv_single (G : Type) [Group G] (x : G ⧸ (⊤ : Subgroup G))
    (r : R) : monoidAlgebraQuotientTopEquiv G (MonoidAlgebra.single x r) = r := by
  have : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
  change Finsupp.uniqueLinearEquiv R R (QuotientGroup.mk 1 : G ⧸ (⊤ : Subgroup G))
    (Finsupp.single x r) = r
  rw [Subsingleton.elim x (QuotientGroup.mk 1)]
  simp [Finsupp.uniqueLinearEquiv]

/-- **The covering formula for the untwisted polynomials of the covering space.**  Let
`q : Y → X` be a covering map and `S` the image of the fundamental group of `Y` in that of `X`.
In every degree, the twisted Alexander polynomials of `X` for the representation on
`R[π₁(X)/S]` are the untwisted Alexander polynomials of `Y` for the restriction of the class
`φ`. -/
theorem isModuleOrder_ofMulAction_iff_trivial_of_isCoveringMap
    (S : Subgroup (FundamentalGroup X (q y)))
    (hS : (FundamentalGroup.map ⟨q, cov.continuous⟩ y).range = S) (i : ℕ) (Δ : R[T;T⁻¹]) :
    IsModuleOrder φ (Representation.ofMulAction R (FundamentalGroup X (q y))
        (FundamentalGroup X (q y) ⧸ S)) i Δ ↔
      IsModuleOrder (φ.comp (FundamentalGroup.map ⟨q, cov.continuous⟩ y))
        (Representation.trivial R (FundamentalGroup Y y) R) i Δ := by
  subst hS
  rw [MonoidHom.range_eq_map]
  refine (isModuleOrder_ofMulAction_iff_of_isCoveringMap cov y φ ⊤ i Δ).trans
    (isModuleOrder_iff_of_linearEquiv _
      (monoidAlgebraQuotientTopEquiv (FundamentalGroup Y y)) (fun g v => ?_) i Δ)
  induction v using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add v w hv hw => rw [map_add, map_add, hv, hw, map_add, map_add]
  | single x r =>
    rw [Representation.ofMulAction_single, monoidAlgebraQuotientTopEquiv_single,
      monoidAlgebraQuotientTopEquiv_single, Representation.trivial_apply]

/-- **The covering formula for a regular covering.**  Let `q : Y → X` be a covering map and `α`
a surjective homomorphism from the fundamental group of `X` to a group `G` whose kernel is the
image of the fundamental group of `Y`.  In every degree, the twisted Alexander polynomials of
`X` for the representation on `R[G]` are the untwisted Alexander polynomials of `Y` for the
restriction of the class `φ`. -/
theorem isModuleOrder_leftRegular_iff_trivial_of_isCoveringMap {G : Type}
    [Group G] (α : FundamentalGroup X (q y) →* G) (hα : Function.Surjective α)
    (hker : (FundamentalGroup.map ⟨q, cov.continuous⟩ y).range = α.ker) (i : ℕ)
    (Δ : R[T;T⁻¹]) :
    IsModuleOrder φ ((Representation.leftRegular R G).comp α) i Δ ↔
      IsModuleOrder (φ.comp (FundamentalGroup.map ⟨q, cov.continuous⟩ y))
        (Representation.trivial R (FundamentalGroup Y y) R) i Δ := by
  refine Iff.trans (Iff.symm ?_)
    (isModuleOrder_ofMulAction_iff_trivial_of_isCoveringMap cov y φ α.ker hker
      i Δ)
  refine isModuleOrder_iff_of_linearEquiv φ
    (MonoidAlgebra.mapDomainLinearEquiv R R
      (QuotientGroup.quotientKerEquivOfSurjective α hα).toEquiv) (fun g v => ?_) i Δ
  induction v using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add v w hv hw => rw [map_add, map_add, hv, hw, map_add, map_add]
  | single x r =>
    induction x using QuotientGroup.induction_on with
    | H z =>
      rw [Representation.ofMulAction_single, MonoidAlgebra.mapDomainLinearEquiv_single,
        MonoidAlgebra.mapDomainLinearEquiv_single, MonoidHom.comp_apply,
        Representation.ofMulAction_single, MulAction.Quotient.smul_mk]
      change MonoidAlgebra.single (α (g * z)) r = MonoidAlgebra.single (α g • α z) r
      rw [map_mul, smul_eq_mul]

end Corollaries

end TwistedAlexanderB
