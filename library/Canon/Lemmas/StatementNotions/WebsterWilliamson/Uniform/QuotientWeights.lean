import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.StalkBounds

/-!
# The weights of quotients of Weil sheaves

If a polynomial kills Frobenius on the stalks of a Weil sheaf, then its roots contain the
eigenvalues on the stalks of every quotient.

## Main results

* `WebsterWilliamson.IsKilledBy.mem_of_withEigenvalue`: the eigenvalues on the limit of a projective
  system.
* `WebsterWilliamson.hasStalkWeights_of_isKilledBy`: the weights of a quotient.
-/

open CategoryTheory Limits TensorProduct Polynomial

noncomputable section

namespace WebsterWilliamson

/-- An eigenvalue is a root of a polynomial that kills an eigenvector. -/
theorem isRoot_of_hasEigenvector {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {f : Module.End K M} {α : K} {v : M} (hv : f.HasEigenvector α v) {p : K[X]}
    (h : aeval f p v = 0) : p.IsRoot α :=
  (smul_eq_zero.1 ((Module.End.aeval_apply_of_hasEigenvector hv).symm.trans h)).resolve_right hv.2

theorem IsKilledBy.of_surjective {K : Type} [Field K] {A : Set K}
    {X Y : Rep.{1} K (Multiplicative ℕ × Multiplicative ℕ)} (h : IsKilledBy A X) (g : X ⟶ Y)
    (hg : Function.Surjective g.hom) : IsKilledBy A Y := by
  obtain ⟨p, hp, hp', h⟩ := h
  refine ⟨p, hp, hp', LinearMap.ext fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hg y
  exact (congr($(comp_aeval_eq (g.hom.isIntertwining' (.ofAdd 1, 1)) p) x)).symm.trans
    ((congrArg g.hom congr($h x)).trans (map_zero _))

/-- If a polynomial kills an endomorphism on the product of the members of a projective system, then
its roots contain the eigenvalues on the limit. -/
theorem IsKilledBy.mem_of_withEigenvalue {O K : Type} [CommRing O] [Field K] [Algebra O K]
    [Module.Flat O K] {A : Endofunctor.Algebra (𝟭 (ℕᵒᵖ ⥤ ModuleCat.{0} O))} {U : Set K}
    (h : IsKilledBy U ((productRep O ⋙ extendRep O K _).obj A)) {α : K}
    (hα : withEigenvalue α ((mapEndomorphism lim).obj A)) : α ∈ U := by
  obtain ⟨p, -, hp, h⟩ := h
  obtain ⟨v, hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hα
  have h₁ : aeval ((productEnd A).baseChange K) p = 0 :=
    (congrArg (fun f ↦ aeval (LinearMap.baseChange K f) p) productRep_ρ.1).symm.trans h
  have h₂ := comp_aeval_eq (f := (limitEnd A).baseChange K) (g := (productEnd A).baseChange K)
    (h := (limitProduct A).baseChange K)
    (by rw [← LinearMap.baseChange_comp, limitProduct_comp, LinearMap.baseChange_comp]) p
  exact hp α (isRoot_of_hasEigenvector (f := (limitEnd A).baseChange K) hv
    (Module.Flat.lTensor_preserves_injective_linearMap _ injective_limitProduct
      ((congr($h₂ v)).trans (congr($h₁ _).trans (map_zero _).symm))))

open QuotientStack Weil

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- Let a polynomial kill Frobenius on each stalk of a Weil sheaf. Then the weights of its roots are
the only weights of each quotient. -/
theorem hasStalkWeights_of_isKilledBy {V W : WeilSystem S F (IntegerRing E)} {U : Set ℤ}
    (h : ∀ (P : GeometricPoint S F) (r : ℕ) (f : frobeniusPoint^[r] P.toPoint ≅ P.toPoint), r ≠ 0 →
      IsKilledBy {α : AlgebraicClosure ℚ_[ℓ] | ∃ u ∈ U, IsWeilNumber (Nat.card k ^ r) u α}
        ((productRep _ ⋙ extendRep _ _ _).obj ((systemStalk f).obj V))) (g : V ⟶ W) [Epi g] :
    HasStalkWeights W U := fun P r f hr α hα ↦ by
  have := flat_algebraicClosure (E := E)
  let G := (systemStalk f ⋙ productRep _) ⋙ extendRep (IntegerRing E) (AlgebraicClosure ℚ_[ℓ]) _
  have hg : Function.Surjective (G.map g).hom := by
    refine LinearMap.lTensor_surjective _ (fun y ↦ ?_)
    have h (m : ULift.{1} ℕ) : Function.Surjective ((memberStalk P.toPoint (.op m.down)).map g) :=
      (ModuleCat.epi_iff_surjective _).1 inferInstance
    choose x hx using fun m ↦ h m (y m)
    exact ⟨x, funext hx⟩
  have : Algebra.IsAlgebraic (IntegerRing E) (FractionRing (IntegerRing E)) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors _)
  have : Algebra.IsAlgebraic (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) :=
    .trans _ (FractionRing (IntegerRing E)) _
  let σ : AlgebraicClosure (FractionRing (IntegerRing E)) →ₐ[IntegerRing E]
    AlgebraicClosure ℚ_[ℓ] := IsAlgClosed.lift
  obtain ⟨u, hu, h⟩ := ((h P r f hr).of_surjective (G.map g) hg).mem_of_withEigenvalue
    (withEigenvalue_algHom σ hα)
  exact ⟨u, hu, isWeilNumber_of_algHom σ.toRingHom h⟩

end WebsterWilliamson
