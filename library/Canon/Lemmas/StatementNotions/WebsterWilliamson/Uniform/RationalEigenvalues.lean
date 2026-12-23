import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.PureSheaves

/-!
# The weights of an `ℓ`-adic sheaf with a map to a pure sheaf

Let a map from an `ℓ`-adic Weil sheaf to a pointwise pure sheaf with coefficients in the algebraic
closure kill no map of `ℓ`-adic sheaves. Then each eigenvalue of a Frobenius automorphism on a stalk
of the first sheaf is conjugate to one of the second, so that the first sheaf is pointwise pure of
the same weight.

## Main results

* `WebsterWilliamson.isPointwisePure_of_isRationallyMono`: the first sheaf is pointwise pure.
-/

open CategoryTheory Idempotents Limits TensorProduct DerivedCategory
open StatementNotions.WebsterWilliamson Polynomial ZeroObject

noncomputable section

namespace WebsterWilliamson

open QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- A polynomial that kills an element of a space has a root among the eigenvalues on a
representation, if a map to this representation does not kill the element. -/
theorem HasEigenvaluesIn.exists_isRoot {K : Type} [Field K] [IsAlgClosed K] {B : Set K}
    {Y : Rep.{1} K (Multiplicative ℕ × Multiplicative ℕ)} (hY : HasEigenvaluesIn B Y)
    {X : Rep.{1} K (Multiplicative ℕ × Multiplicative ℕ)} (θ : X ⟶ Y) {p : K[X]} (hp : p ≠ 0)
    {x : X} (hx : θ.hom x ≠ 0) (h₁ : X.ρ (1, .ofAdd 1) x = x)
    (h₂ : aeval (X.ρ (.ofAdd 1, 1)) p x = 0) : ∃ β ∈ B, p.IsRoot β := by
  by_contra! h
  refine hx (hY.eq_zero (A := {β | p.IsRoot β}) (Set.disjoint_left.2 fun β hβ hβ' ↦ h β hβ' hβ) hp
    (fun _ h ↦ h) ?_ ?_)
  · exact (congr($(θ.hom.isIntertwining' _) x)).symm.trans (congrArg _ h₁)
  · exact (congr($(comp_aeval_eq (θ.hom.isIntertwining' (.ofAdd 1, 1)) p) x)).symm.trans
      ((congrArg θ.hom h₂).trans (map_zero _))

/-- An element of the limit of a projective system, as an element of the product of the members that
the transition maps fix. -/
theorem extend_limitProduct {O K : Type} [CommRing O] [Field K] [Algebra O K]
    {A : Endofunctor.Algebra (𝟭 (ℕᵒᵖ ⥤ ModuleCat.{0} O))} (x : (limit A.a : ModuleCat O)) {p : K[X]}
    (hx : aeval ((limitEnd A).baseChange K) p (1 ⊗ₜ x) = 0) :
    let X := (productRep O ⋙ extendRep O K _).obj A
    let v : X := (1 : K) ⊗ₜ[O] limitProduct A x
    X.ρ (1, .ofAdd 1) v = v ∧ aeval (X.ρ (.ofAdd 1, 1)) p v = 0 := by
  intro X v
  constructor
  · refine (congrArg (fun f ↦ LinearMap.baseChange K f v) productRep_ρ.2).trans ?_
    exact congrArg ((1 : K) ⊗ₜ[O] ·) (sub_eq_zero.1 ((exact_limitProduct _).2 ⟨x, rfl⟩))
  · have h₁ := comp_aeval_eq (f := (limitEnd A).baseChange K) (g := (productEnd A).baseChange K)
      (h := (limitProduct A).baseChange K)
      (by rw [← LinearMap.baseChange_comp, limitProduct_comp, LinearMap.baseChange_comp]) p
    refine (congrArg (fun f : Module.End O _ ↦ aeval (f.baseChange K) p v) productRep_ρ.1).trans ?_
    exact (congr($h₁ (1 ⊗ₜ x))).symm.trans ((congrArg _ hx).trans (map_zero _))

/-- The same for a map after the extension of scalars that kills no map of the category. -/
theorem ScalarExtension.IsRationallyMono.exists_isRoot {O K : Type} [CommRing O] [Field K]
    [IsAlgClosed K] [Fact (IsField K)] [Algebra O K] [FaithfulSMul O K] {C : Type*} [Category* C]
    [Preadditive C] [Linear O C] [HasFiniteBiproducts C]
    (J : C ⥤ Rep.{1} O (Multiplicative ℕ × Multiplicative ℕ)) [J.Additive]
    [J.PreservesMonomorphisms] (G : Karoubi (ScalarExtension O K C) ⥤ Rep.{1} K _) [G.Additive]
    [G.Linear K] (e : ScalarExtension.ofKaroubi O K C ⋙ G ≅ J ⋙ extendRep O K _) {V : C}
    {W : Karoubi (ScalarExtension O K C)} {φ : (ScalarExtension.ofKaroubi O K C).obj V ⟶ W}
    (h : ScalarExtension.IsRationallyMono φ) {B : Set K} (hW : HasEigenvaluesIn B (G.obj W))
    {x : J.obj V} (hx : (1 : K) ⊗ₜ[O] x ≠ 0) {p : K[X]} (hp : p ≠ 0)
    (h₁ : ((J ⋙ extendRep O K _).obj V).ρ (1, .ofAdd 1) ((1 : K) ⊗ₜ[O] x) = (1 : K) ⊗ₜ[O] x)
    (h₂ : aeval (((J ⋙ extendRep O K _).obj V).ρ (.ofAdd 1, 1)) p ((1 : K) ⊗ₜ[O] x) = 0) :
    ∃ β ∈ B, p.IsRoot β :=
  hW.exists_isRoot (e.inv.app V ≫ G.map φ) hp (h.map_ne_zero J G e hx) h₁ h₂

/-- A Weil sheaf is pointwise pure, if a map to a pointwise pure sheaf with coefficients in the
algebraic closure kills no map to the sheaf. -/
theorem isPointwisePure_of_isRationallyMono {V : WeilSystem S F (IntegerRing E)}
    {W : LargeSheaf S F E} {φ : (toLargeSheaf S F E).obj V ⟶ W}
    (hφ : ScalarExtension.IsRationallyMono φ) {u : ℤ} (hW : IsPureLarge u W) :
    IsPointwisePure V u := by
  rw [isPointwisePure_iff]
  intro P r f hr α hα
  have := flat_algebraicClosure (E := E)
  have : FaithfulSMul (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) :=
    .trans _ (FractionRing (IntegerRing E)) _
  have : Algebra.IsAlgebraic (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) :=
    (IsFractionRing.comap_isAlgebraic_iff (K := FractionRing (IntegerRing E))).2 inferInstance
  let τ : AlgebraicClosure (FractionRing (IntegerRing E)) →ₐ[IntegerRing E]
    AlgebraicClosure ℚ_[ℓ] := IsAlgClosed.lift
  refine ⟨u, rfl, isWeilNumber_of_algHom τ.toRingHom ?_⟩
  obtain ⟨p, x, hp, hx, hpx, H⟩ :=
    exists_aeval_eq_zero_of_hasEigenvalue (withEigenvalue_algHom τ hα)
  let B := (systemStalk f).obj V
  let J : WeilSystem S F (IntegerRing E) ⥤ _ := systemStalk f ⋙ productRep (IntegerRing E)
  let x' : J.obj V := limitProduct B x
  have hx' : (1 : AlgebraicClosure ℚ_[ℓ]) ⊗ₜ[IntegerRing E] x' ≠ 0 := fun h ↦ hx
    (Module.Flat.lTensor_preserves_injective_linearMap (M := AlgebraicClosure ℚ_[ℓ])
      (limitProduct B) injective_limitProduct (h.trans (map_zero _).symm))
  obtain ⟨h₂, h₃⟩ := extend_limitProduct (A := B) x hpx
  obtain ⟨β, hβ, hβ'⟩ := hφ.exists_isRoot J (largeStalk E f) (largeStalkIso E f) (hW P r f hr) hx'
    hp h₂ h₃
  exact H β hβ' _ _ hβ

end WebsterWilliamson
