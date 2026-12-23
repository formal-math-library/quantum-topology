/-
Change of base point and maps for the lifted singular simplices of a pointed space and the
twisted chains built on them.
-/
import Canon.Lemmas.TwistedAlexander.ChangeOfGroup
import Canon.Lemmas.TwistedAlexander.LiftedCovering

/-!
# Base points and homeomorphisms for the twisted chains of a space

The chain complex of the universal cover of a pointed space `(X, x₀)` is built from the lifted
simplices `(σ, c)` of `AlgebraicTopology.LiftedSimplex`, and the homology of `X` twisted by a
representation `A` of `FundamentalGroup X x₀` is the homology of
`(universalCoverChains k X x₀).coinvariantsTensorObj A`.  This file shows that the twisted
homology does not depend on the base point and is carried along by homeomorphisms.

* `LiftedSimplex.basePointChange γ`: a path class `γ` from `x₀` to `x₁` moves the lifted simplex
  `(σ, c)` of `(X, x₀)` to the lifted simplex `(σ, γ⁻¹ · c)` of `(X, x₁)`.  It is bijective,
  commutes with the simplicial operators, and carries the deck transformation of a loop class
  `g` at `x₀` to that of `γ⁻¹ · g · γ`, its image under Mathlib's
  `FundamentalGroup.fundamentalGroupMulEquivOfPath`.
* `basePointTwistedHomologyIso k p A i`: for a path `p` from `x₀` to `x₁` and a representation
  `A` of the fundamental group at `x₁`, the twisted homology of `(X, x₀)` with coefficients in
  `A` pulled back along `fundamentalGroupMulEquivOfPath p` is isomorphic to the twisted homology
  of `(X, x₁)` with coefficients in `A`.
* `LiftedSimplex.push f`: a continuous map `f : X → Y` sends the lifted simplex `(σ, c)` of
  `(X, x₀)` to the lifted simplex `(f ∘ σ, f ∘ c)` of `(Y, f x₀)`, compatibly with the
  simplicial operators and, along `FundamentalGroup.map f x₀`, with the deck transformations.
* `pushTwistedChainsMap k f x₀ A`: the induced map of twisted chains, for a representation `A`
  of the fundamental group of `Y` at `f x₀`.
* `homeomorphTwistedHomologyIso k h x₀ A i`: for a homeomorphism `h` it is an isomorphism in
  homology.
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace AlgebraicTopology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Images of path classes under continuous maps -/

/-- The image of a concatenation of path classes is the concatenation of the images. -/
lemma quotient_map_trans (f : C(X, Y)) {a b c : X} (p : Path.Homotopic.Quotient a b)
    (q : Path.Homotopic.Quotient b c) : (p.trans q).map f = (p.map f).trans (q.map f) := by
  induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
  induction q using Path.Homotopic.Quotient.ind with | mk q => ?_
  exact congrArg Path.Homotopic.Quotient.mk (p.map_trans q f.continuous)

/-- The image of the inverse of a path class is the inverse of the image. -/
lemma quotient_map_symm (f : C(X, Y)) {a b : X} (p : Path.Homotopic.Quotient a b) :
    p.symm.map f = (p.map f).symm := by
  induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
  exact congrArg Path.Homotopic.Quotient.mk (p.map_symm f.continuous)

/-- The inverse of a concatenation of path classes is the concatenation of the inverses in the
opposite order. -/
lemma quotient_trans_symm {a b c : X} (p : Path.Homotopic.Quotient a b)
    (q : Path.Homotopic.Quotient b c) : (p.trans q).symm = q.symm.trans p.symm := by
  induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
  induction q using Path.Homotopic.Quotient.ind with | mk q => ?_
  exact congrArg Path.Homotopic.Quotient.mk (Path.trans_symm p q)

/-- The inverse of the inverse of a path class is the path class. -/
lemma quotient_symm_symm {a b : X} (p : Path.Homotopic.Quotient a b) : p.symm.symm = p := by
  induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
  exact congrArg Path.Homotopic.Quotient.mk p.symm_symm

/-- The image of a path class under the identity map is the path class. -/
lemma quotient_map_id {a b : X} (p : Path.Homotopic.Quotient a b) :
    p.map (ContinuousMap.id X) = p := by
  induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
  exact congrArg Path.Homotopic.Quotient.mk p.map_id

/-- A homeomorphism induces a bijection on the path classes between two points. -/
lemma bijective_quotient_map_homeomorph (h : X ≃ₜ Y) (a b : X) :
    Function.Bijective fun p : Path.Homotopic.Quotient a b =>
      p.map (h : C(X, Y)) := by
  have key : ∀ p : Path.Homotopic.Quotient a b,
      (p.map (h : C(X, Y))).map (h.symm : C(Y, X)) =
        p.cast (h.symm_apply_apply a) (h.symm_apply_apply b) := fun p => by
    rw [← Path.Homotopic.Quotient.map_comp,
      quotient_map_eq_cast ((h.symm : C(Y, X)).comp (h : C(X, Y))) (ContinuousMap.id X)
        (fun x => h.symm_apply_apply x) p, quotient_map_id]
    rfl
  constructor
  · intro p q hpq
    have h2 := congrArg (fun r => Path.Homotopic.Quotient.map r (h.symm : C(Y, X))) hpq
    simp only [key] at h2
    have h3 := congrArg (fun r : Path.Homotopic.Quotient (h.symm (h a)) (h.symm (h b)) =>
      r.cast (h.symm_apply_apply a).symm (h.symm_apply_apply b).symm) h2
    simpa using h3
  · intro d
    refine ⟨(d.map (h.symm : C(Y, X))).cast (h.symm_apply_apply a).symm
      (h.symm_apply_apply b).symm, ?_⟩
    change (((d.map (h.symm : C(Y, X))).cast (h.symm_apply_apply a).symm
      (h.symm_apply_apply b).symm).map (h : C(X, Y))) = d
    rw [Path.Homotopic.Quotient.map_cast, ← Path.Homotopic.Quotient.map_comp,
      quotient_map_eq_cast ((h : C(X, Y)).comp (h.symm : C(Y, X))) (ContinuousMap.id Y)
        (fun y => h.apply_symm_apply y) d, quotient_map_id]
    exact (Path.Homotopic.Quotient.cast_cast d _ _ _ _).trans
      (Path.Homotopic.Quotient.cast_rfl_rfl d)

/-! ### Change of base point -/

namespace LiftedSimplex

variable {x₀ x₁ x₂ : X}

/-- Moving the base point of a lifted simplex along a path class `γ` from `x₀` to `x₁`: the
lifted simplex `(σ, c)` of `(X, x₀)` goes to the lifted simplex `(σ, γ⁻¹ · c)` of `(X, x₁)`. -/
def basePointChange (γ : Path.Homotopic.Quotient x₀ x₁) {n : SimplexCategoryᵒᵖ}
    (s : LiftedSimplex X x₀ n) : LiftedSimplex X x₁ n :=
  ⟨s.1, γ.symm.trans s.2⟩

/-- The change of base point commutes with the simplicial operators. -/
lemma basePointChange_map (γ : Path.Homotopic.Quotient x₀ x₁) {n m : SimplexCategoryᵒᵖ}
    (f : n ⟶ m) (s : LiftedSimplex X x₀ n) :
    basePointChange γ (map f s) = map f (basePointChange γ s) :=
  congrArg (Sigma.mk _) (Path.Homotopic.Quotient.trans_assoc _ _ _).symm

/-- The change of base point along the constant path class is the identity. -/
lemma basePointChange_refl {n : SimplexCategoryᵒᵖ} (s : LiftedSimplex X x₀ n) :
    basePointChange (Path.Homotopic.Quotient.refl x₀) s = s :=
  congrArg (Sigma.mk _) (Path.Homotopic.Quotient.refl_trans _)

/-- The change of base point along a concatenation is the composite of the changes. -/
lemma basePointChange_trans (γ : Path.Homotopic.Quotient x₀ x₁)
    (δ : Path.Homotopic.Quotient x₁ x₂) {n : SimplexCategoryᵒᵖ} (s : LiftedSimplex X x₀ n) :
    basePointChange (γ.trans δ) s = basePointChange δ (basePointChange γ s) := by
  obtain ⟨σ, c⟩ := s
  refine congrArg (Sigma.mk σ) ?_
  change (γ.trans δ).symm.trans c = δ.symm.trans (γ.symm.trans c)
  rw [← Path.Homotopic.Quotient.trans_assoc, quotient_trans_symm]

/-- Moving the base point along a path class and back along its inverse is the identity. -/
lemma basePointChange_symm_basePointChange (γ : Path.Homotopic.Quotient x₀ x₁)
    {n : SimplexCategoryᵒᵖ} (s : LiftedSimplex X x₀ n) :
    basePointChange γ.symm (basePointChange γ s) = s := by
  rw [← basePointChange_trans, Path.Homotopic.Quotient.trans_symm, basePointChange_refl]

/-- The change of base point is a bijection between the lifted simplices at the two base
points. -/
lemma bijective_basePointChange (γ : Path.Homotopic.Quotient x₀ x₁) (n : SimplexCategoryᵒᵖ) :
    Function.Bijective (basePointChange γ : LiftedSimplex X x₀ n → LiftedSimplex X x₁ n) := by
  refine Function.bijective_iff_has_inverse.2 ⟨basePointChange γ.symm,
    basePointChange_symm_basePointChange γ, fun s => ?_⟩
  have h := basePointChange_symm_basePointChange γ.symm s
  rwa [quotient_symm_symm] at h

/-- Mathlib's isomorphism between the fundamental groups at the two ends of a path `p` sends
the loop class `g` to `p⁻¹ · g · p`. -/
lemma toPath_fundamentalGroupMulEquivOfPath (p : Path x₀ x₁) (g : FundamentalGroup X x₀) :
    FundamentalGroup.toPath (FundamentalGroup.fundamentalGroupMulEquivOfPath p g) =
      (Path.Homotopic.Quotient.mk p).symm.trans
        ((FundamentalGroup.toPath g).trans (Path.Homotopic.Quotient.mk p)) :=
  rfl

/-- The change of base point along a path `p` carries the deck transformation of a loop class
`g` to the deck transformation of its image `p⁻¹ · g · p` in the fundamental group at the new
base point. -/
lemma basePointChange_smul (p : Path x₀ x₁) (g : FundamentalGroup X x₀)
    {n : SimplexCategoryᵒᵖ} (s : LiftedSimplex X x₀ n) :
    basePointChange (Path.Homotopic.Quotient.mk p) (g • s) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath p g •
        basePointChange (Path.Homotopic.Quotient.mk p) s := by
  obtain ⟨σ, c⟩ := s
  refine congrArg (Sigma.mk σ) ?_
  change (Path.Homotopic.Quotient.mk p).symm.trans ((FundamentalGroup.toPath g).symm.trans c) =
    (FundamentalGroup.toPath (FundamentalGroup.fundamentalGroupMulEquivOfPath p g)).symm.trans
      ((Path.Homotopic.Quotient.mk p).symm.trans c)
  rw [toPath_fundamentalGroupMulEquivOfPath, quotient_trans_symm, quotient_trans_symm,
    quotient_symm_symm, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.trans_assoc,
    ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk p) _ c,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

end LiftedSimplex

variable {x₀ x₁ : X}

/-- The change of base point along a path `p` from `x₀` to `x₁`, as a map from the lifted
simplices of `(X, x₀)` to the lifted simplices of `(X, x₁)` along Mathlib's isomorphism
`FundamentalGroup.fundamentalGroupMulEquivOfPath p` of the fundamental groups. -/
def liftedSimplicesBasePointChange (p : Path x₀ x₁) :
    liftedSimplicesAction X x₀ ⟶ liftedSimplicesAction X x₁ ⋙
      Action.res (Type u) (FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom where
  app _ := ⟨↾(LiftedSimplex.basePointChange (Path.Homotopic.Quotient.mk p)), fun g =>
    ConcreteCategory.hom_ext _ _ fun s => LiftedSimplex.basePointChange_smul p g s⟩
  naturality _ _ f := Action.Hom.ext (ConcreteCategory.hom_ext _ _ fun s =>
    LiftedSimplex.basePointChange_map (Path.Homotopic.Quotient.mk p) f s)

/-- The map `liftedSimplicesBasePointChange` on simplices is `LiftedSimplex.basePointChange`. -/
lemma appRes_liftedSimplicesBasePointChange (p : Path x₀ x₁) {n : SimplexCategoryᵒᵖ}
    (s : LiftedSimplex X x₀ n) :
    Rep.appRes _ (liftedSimplicesBasePointChange p) n s =
      LiftedSimplex.basePointChange (Path.Homotopic.Quotient.mk p) s :=
  rfl

/-- The change of base point is bijective on the lifted simplices of every dimension. -/
lemma bijective_appRes_liftedSimplicesBasePointChange (p : Path x₀ x₁)
    (n : SimplexCategoryᵒᵖ) :
    Function.Bijective (Rep.appRes _ (liftedSimplicesBasePointChange p) n) :=
  LiftedSimplex.bijective_basePointChange (Path.Homotopic.Quotient.mk p) n

section Chains

variable (k : Type u) [CommRing k]

/-- The map from the chains of the universal cover of `(X, x₀)`, twisted by a representation
`A` of the fundamental group at `x₁` pulled back along the isomorphism of a path `p` from `x₀`
to `x₁`, to the chains of the universal cover of `(X, x₁)` twisted by `A`: the class of
`a ⊗ (σ, c)` goes to the class of `a ⊗ (σ, p⁻¹ · c)`. -/
def basePointTwistedChainsMap (p : Path x₀ x₁) (A : Rep.{u} k (FundamentalGroup X x₁)) :
    Rep.twistedChains
        (Rep.res (FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom A)
        (liftedSimplicesAction X x₀) ⟶
      Rep.twistedChains A (liftedSimplicesAction X x₁) :=
  Rep.twistedChainsMap (FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom
    (𝟙 (Rep.res (FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom A))
    (liftedSimplicesBasePointChange p)

/-- **The twisted chains of a space do not depend on the base point.**  The map
`basePointTwistedChainsMap` is an isomorphism of complexes. -/
theorem isIso_basePointTwistedChainsMap (p : Path x₀ x₁)
    (A : Rep.{u} k (FundamentalGroup X x₁)) : IsIso (basePointTwistedChainsMap k p A) :=
  Rep.isIso_twistedChainsMap (FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom
    (FundamentalGroup.fundamentalGroupMulEquivOfPath p).bijective
    (𝟙 (Rep.res (FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom A))
    Function.bijective_id (liftedSimplicesBasePointChange p)
    (bijective_appRes_liftedSimplicesBasePointChange p)

/-- The isomorphism of complexes of `isIso_basePointTwistedChainsMap`. -/
def basePointTwistedChainsIso (p : Path x₀ x₁) (A : Rep.{u} k (FundamentalGroup X x₁)) :
    Rep.twistedChains
        (Rep.res (FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom A)
        (liftedSimplicesAction X x₀) ≅
      Rep.twistedChains A (liftedSimplicesAction X x₁) :=
  haveI := isIso_basePointTwistedChainsMap k p A
  asIso (basePointTwistedChainsMap k p A)

/-- On the class of `a ⊗ s`, the map `basePointTwistedChainsMap` is
`⟦a ⊗ s⟧ ↦ ⟦a ⊗ (s with its base point moved along p)⟧`. -/
theorem twistedChainsι_basePointTwistedChainsMap (p : Path x₀ x₁)
    (A : Rep.{u} k (FundamentalGroup X x₁)) (n : ℕ)
    (s : ((liftedSimplicesAction X x₀).obj (op ⦋n⦌)).V) :
    Rep.twistedChainsι
          (Rep.res (FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom A)
          (liftedSimplicesAction X x₀) n s ≫
        (basePointTwistedChainsMap k p A).f n =
      Rep.twistedChainsι A (liftedSimplicesAction X x₁) n
        (Rep.appRes _ (liftedSimplicesBasePointChange p) (op ⦋n⦌) s) :=
  (Rep.twistedChainsι_twistedChainsMapF _ _ _ n s).trans (Category.id_comp _)

/-- **The homology of a space twisted by a representation of its fundamental group does not
depend on the base point.**  For a path `p` from `x₀` to `x₁` and a representation `A` of the
fundamental group at `x₁`, the twisted homology of `(X, x₀)` with coefficients in `A` pulled
back along the isomorphism of `p` is the twisted homology of `(X, x₁)` with coefficients in
`A`. -/
def basePointTwistedHomologyIso (p : Path x₀ x₁) (A : Rep.{u} k (FundamentalGroup X x₁))
    (i : ℕ) :
    ((universalCoverChains k X x₀).coinvariantsTensorObj
        (Rep.res (FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom A)).homology i ≅
      ((universalCoverChains k X x₁).coinvariantsTensorObj A).homology i :=
  (HomologicalComplex.homologyFunctor _ _ i).mapIso (basePointTwistedChainsIso k p A)

end Chains

/-! ### Continuous maps -/

namespace LiftedSimplex

/-- The image of a lifted simplex under a continuous map `f : X → Y`: the lifted simplex
`(σ, c)` of `(X, x₀)` goes to the lifted simplex `(f ∘ σ, f ∘ c)` of `(Y, f x₀)`. -/
def push (f : C(X, Y)) {x₀ : X} {n : SimplexCategoryᵒᵖ} (s : LiftedSimplex X x₀ n) :
    LiftedSimplex Y (f x₀) n :=
  ⟨((TopCat.of Y).toSSetObjEquiv n).symm (f.comp ((TopCat.of X).toSSetObjEquiv n s.1)),
    s.2.map f⟩

/-- The simplex under the image of a lifted simplex is the composite with the map. -/
lemma toSSetObjEquiv_push_simplex (f : C(X, Y)) {x₀ : X} {n : SimplexCategoryᵒᵖ}
    (s : LiftedSimplex X x₀ n) :
    (TopCat.of Y).toSSetObjEquiv n (push f s).simplex =
      f.comp ((TopCat.of X).toSSetObjEquiv n s.simplex) :=
  rfl

/-- The image of lifted simplices under a continuous map commutes with the simplicial
operators. -/
lemma push_map (f : C(X, Y)) {x₀ : X} {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m)
    (s : LiftedSimplex X x₀ n) : push f (map θ s) = map θ (push f s) := by
  obtain ⟨σ, c⟩ := s
  refine ext' rfl ?_
  change (c.trans (edgeClass ((TopCat.of X).toSSetObjEquiv n σ) (stdSimplex.vertex 0)
      (stdSimplex.map θ.unop.toOrderHom (stdSimplex.vertex 0)))).map f =
    ((c.map f).trans (edgeClass (f.comp ((TopCat.of X).toSSetObjEquiv n σ))
      (stdSimplex.vertex 0) (stdSimplex.map θ.unop.toOrderHom (stdSimplex.vertex 0)))).cast
        rfl rfl
  rw [Path.Homotopic.Quotient.cast_rfl_rfl, quotient_map_trans]
  rfl

/-- The image of lifted simplices under a continuous map `f` carries the deck transformation
of a loop class `g` to the deck transformation of the image of `g` under `f`. -/
lemma push_smul (f : C(X, Y)) {x₀ : X} {n : SimplexCategoryᵒᵖ} (g : FundamentalGroup X x₀)
    (s : LiftedSimplex X x₀ n) : push f (g • s) = FundamentalGroup.map f x₀ g • push f s := by
  obtain ⟨σ, c⟩ := s
  refine congrArg (Sigma.mk _) ?_
  change ((FundamentalGroup.toPath g).symm.trans c).map f =
    ((FundamentalGroup.toPath g).map f).symm.trans (c.map f)
  rw [quotient_map_trans, quotient_map_symm]

/-- For a homeomorphism `h`, the image of lifted simplices under `h` is a bijection between
the lifted simplices of `(X, x₀)` and of `(Y, h x₀)`. -/
lemma bijective_push_homeomorph (h : X ≃ₜ Y) (x₀ : X) (n : SimplexCategoryᵒᵖ) :
    Function.Bijective
      (push (h : C(X, Y)) : LiftedSimplex X x₀ n → LiftedSimplex Y (h x₀) n) := by
  have hC : Function.Bijective fun τ : C(stdSimplex ℝ (Fin (n.unop.len + 1)), X) =>
      (h : C(X, Y)).comp τ :=
    Function.bijective_iff_has_inverse.2 ⟨fun τ => (h.symm : C(Y, X)).comp τ,
      fun σ => ContinuousMap.ext fun v => h.symm_apply_apply _,
      fun τ => ContinuousMap.ext fun v => h.apply_symm_apply _⟩
  have hF : Function.Bijective fun σ : (TopCat.toSSet.obj (TopCat.of X)).obj n =>
      ((TopCat.of Y).toSSetObjEquiv n).symm
        ((h : C(X, Y)).comp ((TopCat.of X).toSSetObjEquiv n σ)) :=
    ((TopCat.of Y).toSSetObjEquiv n).symm.bijective.comp
      (hC.comp ((TopCat.of X).toSSetObjEquiv n).bijective)
  constructor
  · rintro ⟨σ, c⟩ ⟨σ', c'⟩ heq
    obtain rfl : σ = σ' := hF.1 (congrArg Sigma.fst heq)
    obtain rfl : c = c' :=
      (bijective_quotient_map_homeomorph h x₀ _).1 (sigma_mk_injective
        (β := fun τ : (TopCat.toSSet.obj (TopCat.of Y)).obj n =>
          Path.Homotopic.Quotient (h x₀)
            ((TopCat.of Y).toSSetObjEquiv n τ (stdSimplex.vertex 0)))
        (i := ((TopCat.of Y).toSSetObjEquiv n).symm
          ((h : C(X, Y)).comp ((TopCat.of X).toSSetObjEquiv n σ))) heq)
    rfl
  · rintro ⟨τ, d⟩
    obtain ⟨σ, rfl⟩ := hF.2 τ
    obtain ⟨c, rfl⟩ := (bijective_quotient_map_homeomorph h x₀ _).2 d
    exact ⟨⟨σ, c⟩, rfl⟩

end LiftedSimplex

/-- A homeomorphism induces an isomorphism of fundamental groups. -/
lemma bijective_fundamentalGroup_map_homeomorph (h : X ≃ₜ Y) (x₀ : X) :
    Function.Bijective (FundamentalGroup.map (h : C(X, Y)) x₀) :=
  bijective_quotient_map_homeomorph h x₀ x₀

/-- The image of lifted simplices under a continuous map `f : X → Y`, as a map from the lifted
simplices of `(X, x₀)` to the lifted simplices of `(Y, f x₀)` along the homomorphism
`FundamentalGroup.map f x₀` of the fundamental groups. -/
def liftedSimplicesPush (f : C(X, Y)) (x₀ : X) :
    liftedSimplicesAction X x₀ ⟶ liftedSimplicesAction Y (f x₀) ⋙
      Action.res (Type u) (FundamentalGroup.map f x₀) where
  app _ := ⟨↾(LiftedSimplex.push f), fun g =>
    ConcreteCategory.hom_ext _ _ fun s => LiftedSimplex.push_smul f g s⟩
  naturality _ _ θ := Action.Hom.ext (ConcreteCategory.hom_ext _ _ fun s =>
    LiftedSimplex.push_map f θ s)

/-- The map `liftedSimplicesPush` on simplices is `LiftedSimplex.push`. -/
lemma appRes_liftedSimplicesPush (f : C(X, Y)) (x₀ : X) {n : SimplexCategoryᵒᵖ}
    (s : LiftedSimplex X x₀ n) :
    Rep.appRes _ (liftedSimplicesPush f x₀) n s = LiftedSimplex.push f s :=
  rfl

/-- For a homeomorphism, the image of lifted simplices is bijective in every dimension. -/
lemma bijective_appRes_liftedSimplicesPush_homeomorph (h : X ≃ₜ Y) (x₀ : X)
    (n : SimplexCategoryᵒᵖ) :
    Function.Bijective (Rep.appRes _ (liftedSimplicesPush (h : C(X, Y)) x₀) n) :=
  LiftedSimplex.bijective_push_homeomorph h x₀ n

section Chains

variable (k : Type u) [CommRing k]

/-- The map induced by a continuous map `f : X → Y` from the chains of the universal cover of
`(X, x₀)`, twisted by the pull-back along `f` of a representation `A` of the fundamental group
of `Y` at `f x₀`, to the chains of the universal cover of `(Y, f x₀)` twisted by `A`: the class
of `a ⊗ (σ, c)` goes to the class of `a ⊗ (f ∘ σ, f ∘ c)`. -/
def pushTwistedChainsMap (f : C(X, Y)) (x₀ : X) (A : Rep.{u} k (FundamentalGroup Y (f x₀))) :
    Rep.twistedChains (Rep.res (FundamentalGroup.map f x₀) A) (liftedSimplicesAction X x₀) ⟶
      Rep.twistedChains A (liftedSimplicesAction Y (f x₀)) :=
  Rep.twistedChainsMap (FundamentalGroup.map f x₀)
    (𝟙 (Rep.res (FundamentalGroup.map f x₀) A)) (liftedSimplicesPush f x₀)

/-- On the class of `a ⊗ s`, the map `pushTwistedChainsMap` is
`⟦a ⊗ s⟧ ↦ ⟦a ⊗ (image of s)⟧`. -/
theorem twistedChainsι_pushTwistedChainsMap (f : C(X, Y)) (x₀ : X)
    (A : Rep.{u} k (FundamentalGroup Y (f x₀))) (n : ℕ)
    (s : ((liftedSimplicesAction X x₀).obj (op ⦋n⦌)).V) :
    Rep.twistedChainsι (Rep.res (FundamentalGroup.map f x₀) A) (liftedSimplicesAction X x₀) n s ≫
        (pushTwistedChainsMap k f x₀ A).f n =
      Rep.twistedChainsι A (liftedSimplicesAction Y (f x₀)) n
        (Rep.appRes _ (liftedSimplicesPush f x₀) (op ⦋n⦌) s) :=
  (Rep.twistedChainsι_twistedChainsMapF _ _ _ n s).trans (Category.id_comp _)

/-- **The twisted chains of a space are carried along by homeomorphisms.**  For a homeomorphism
`h : X ≃ₜ Y`, the map `pushTwistedChainsMap` is an isomorphism of complexes. -/
theorem isIso_pushTwistedChainsMap_homeomorph (h : X ≃ₜ Y) (x₀ : X)
    (A : Rep.{u} k (FundamentalGroup Y (h x₀))) :
    IsIso (pushTwistedChainsMap k (h : C(X, Y)) x₀ A) :=
  Rep.isIso_twistedChainsMap (FundamentalGroup.map (h : C(X, Y)) x₀)
    (bijective_fundamentalGroup_map_homeomorph h x₀)
    (𝟙 (Rep.res (FundamentalGroup.map (h : C(X, Y)) x₀) A))
    Function.bijective_id (liftedSimplicesPush (h : C(X, Y)) x₀)
    (bijective_appRes_liftedSimplicesPush_homeomorph h x₀)

/-- The isomorphism of complexes of `isIso_pushTwistedChainsMap_homeomorph`. -/
def homeomorphTwistedChainsIso (h : X ≃ₜ Y) (x₀ : X)
    (A : Rep.{u} k (FundamentalGroup Y (h x₀))) :
    Rep.twistedChains (Rep.res (FundamentalGroup.map (h : C(X, Y)) x₀) A)
        (liftedSimplicesAction X x₀) ≅
      Rep.twistedChains A (liftedSimplicesAction Y (h x₀)) :=
  haveI := isIso_pushTwistedChainsMap_homeomorph k h x₀ A
  asIso (pushTwistedChainsMap k (h : C(X, Y)) x₀ A)

/-- **The homology of a space twisted by a representation of its fundamental group is carried
along by homeomorphisms.**  For a homeomorphism `h : X ≃ₜ Y` and a representation `A` of the
fundamental group of `Y` at `h x₀`, the twisted homology of `(X, x₀)` with coefficients in the
pull-back of `A` along `h` is the twisted homology of `(Y, h x₀)` with coefficients in `A`. -/
def homeomorphTwistedHomologyIso (h : X ≃ₜ Y) (x₀ : X)
    (A : Rep.{u} k (FundamentalGroup Y (h x₀))) (i : ℕ) :
    ((universalCoverChains k X x₀).coinvariantsTensorObj
        (Rep.res (FundamentalGroup.map (h : C(X, Y)) x₀) A)).homology i ≅
      ((universalCoverChains k Y (h x₀)).coinvariantsTensorObj A).homology i :=
  (HomologicalComplex.homologyFunctor _ _ i).mapIso (homeomorphTwistedChainsIso k h x₀ A)

end Chains

end AlgebraicTopology
