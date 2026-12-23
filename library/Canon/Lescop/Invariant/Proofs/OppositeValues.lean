/-
Lescop's invariant changes sign with the orientation at first Betti number two.
-/
import Canon.Bridge.Proofs.Lescop.AlexanderSymmetry
import Canon.Lemmas.Bordism.FundamentalClass
import Canon.Lemmas.Lescop.WhiteheadSurgery
import Canon.Lescop.Invariant.Statements

/-!
# The cohomology ring and the Alexander polynomial do not fix the sign at first Betti number two

Let `M` be the zero surgery on a Whitehead link and `N` the same manifold with the other
orientation.  The maps `(-1)^k` on `H^k` are an isomorphism of graded rings that sends the
orientation class of `N` to that of `M`; their dual, `-1` on first homology modulo torsion, keeps
the Alexander polynomial up to units, as that is symmetric.  So all hypotheses of
`Lescop.lescopInvariant_eq_of_cohomologyRing_alexander` hold, with `λ_L(M) = -1` and
`λ_L(N) = 1`.

## Main results

* `Lescop.exists_opposite_lescopInvariant`.
-/

open AlgebraicTopology
open scoped Manifold

noncomputable section

namespace Lescop

/-- The dual of minus the identity of first cohomology is minus the identity of first homology
modulo torsion. -/
theorem isDualHom_neg {X : Type} [TopologicalSpace X] (x₀ : X)
    {g : singularCohomologyB ℤ X ℤ 1 →ₗ[ℤ] singularCohomologyB ℤ X ℤ 1} (hg : ∀ α, g α = -α) :
    Manifold3.IsDualHom g (AddEquiv.neg (Manifold3.FreeFirstHomology X x₀)).toAddMonoidHom := by
  intro α p q hpq
  let F : Additive (Abelianization (FundamentalGroup X x₀)) →+ ℤ :=
    MonoidHom.toAdditiveLeft (Abelianization.lift (AddMonoidHom.toMultiplicativeRight
      (((singularCohomologyB.kronecker ℤ X ℤ 1 α).toAddMonoidHom).comp
        (Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv x₀))))
  have hF : ∀ r, F (Additive.ofMul (Abelianization.of r)) = Manifold3.loopValue α r := fun r => rfl
  have hsum : Manifold3.freeClass (Additive.ofMul (Abelianization.of p) +
      Additive.ofMul (Abelianization.of q) :
        Additive (Abelianization (FundamentalGroup X x₀))) = 0 := by
    rw [map_add, ← hpq]
    exact add_neg_cancel _
  have h0 := F.isOfFinAddOrder ((QuotientAddGroup.eq_zero_iff _).1 hsum)
  rw [map_add, hF, hF] at h0
  have h1 : Manifold3.loopValue α p + Manifold3.loopValue α q = 0 :=
    (isAddTorsionFree_iff_not_isOfFinAddOrder.1 inferInstance).mtr h0
  rw [hg]
  simp only [Manifold3.loopValue, map_neg, LinearMap.neg_apply] at h1 ⊢
  omega

/-- The maps `(-1)^k` on the cohomology groups, an automorphism of the graded ring. -/
def gradedSign (X : Type) [TopologicalSpace X] (k : ℕ) :
    singularCohomologyB ℤ X ℤ k ≃ₗ[ℤ] singularCohomologyB ℤ X ℤ k :=
  if Even k then LinearEquiv.refl ℤ _ else LinearEquiv.neg ℤ

/-- The graded signs are multiplicative for the cup product. -/
theorem gradedSign_mul {X : Type} [TopologicalSpace X] (i j : ℕ)
    (a : singularCohomologyB ℤ X ℤ i) (b : singularCohomologyB ℤ X ℤ j) :
    gradedSign X (i + j) (GradedMonoid.GMul.mul a b) =
      GradedMonoid.GMul.mul (gradedSign X i a) (gradedSign X j b) := by
  change gradedSign X (i + j) (cupProductB (LinearMap.mul ℤ ℤ) a b) =
    cupProductB (LinearMap.mul ℤ ℤ) (gradedSign X i a) (gradedSign X j b)
  by_cases hi : Even i <;> by_cases hj : Even j <;> simp [gradedSign, Nat.even_add, hi, hj]

open DirectSum in
/-- The maps `(-1)^k` on the cohomology groups, as a homomorphism of the cohomology ring. -/
def gradedSignRingHom (X : Type) [TopologicalSpace X] :
    (⨁ k, singularCohomologyB ℤ X ℤ k) →+* ⨁ k, singularCohomologyB ℤ X ℤ k :=
  DirectSum.toSemiring (fun k => (DirectSum.of _ k).comp (gradedSign X k).toLinearMap.toAddMonoidHom)
    (by simp [gradedSign]; rfl)
    (fun {i j} a b => (congrArg (DirectSum.of _ (i + j)) (gradedSign_mul i j a b)).trans
      (DirectSum.of_mul_of _ _).symm)

/-- The value of the homomorphism on a class of degree `k`. -/
theorem gradedSignRingHom_of {X : Type} [TopologicalSpace X] (k : ℕ)
    (a : singularCohomologyB ℤ X ℤ k) :
    gradedSignRingHom X (DirectSum.of _ k a) = DirectSum.of _ k (gradedSign X k a) :=
  DirectSum.toAddMonoid_of (fun k => (DirectSum.of (fun k => singularCohomologyB ℤ X ℤ k) k).comp
    (gradedSign X k).toLinearMap.toAddMonoidHom) k a

/-- The homomorphism is its own inverse. -/
theorem gradedSignRingHom_comp_self (X : Type) [TopologicalSpace X] :
    (gradedSignRingHom X).comp (gradedSignRingHom X) = RingHom.id _ := by
  refine DirectSum.ringHom_ext fun k x => ?_
  rw [RingHom.comp_apply, gradedSignRingHom_of, gradedSignRingHom_of, RingHom.id_apply]
  congr 1
  by_cases hk : Even k <;> simp [gradedSign, hk]

/-- The homomorphism keeps the degrees. -/
def gradedSignHom (X : Type) [TopologicalSpace X] :
    GradedRingHom (singularCohomologyRing.grading ℤ X) (singularCohomologyRing.grading ℤ X) where
  toRingHom := gradedSignRingHom X
  map_mem := by
    rintro k _ ⟨x, rfl⟩
    exact ⟨gradedSign X k x, (gradedSignRingHom_of k x).symm⟩

/-- The homomorphism is an isomorphism of graded rings. -/
theorem isIsomorphism_gradedSignHom (X : Type) [TopologicalSpace X] :
    (gradedSignHom X).IsIsomorphism :=
  have h := RingHom.congr_fun (gradedSignRingHom_comp_self X)
  ⟨gradedSignHom X, h, h⟩

/-- The graded sign of degree three carries the orientation class of the reversed manifold to
that of the manifold. -/
theorem kronecker_gradedSign_fundamentalClass (M : BordismB.ClosedOrientedManifold 3)
    (a : singularCohomologyB ℤ M.carrier ℤ 3) :
    singularCohomologyB.kronecker ℤ M.carrier ℤ 3 (gradedSign M.carrier 3 a) M.fundamentalClass =
      singularCohomologyB.kronecker ℤ M.carrier ℤ 3 a M.reverse.fundamentalClass := by
  have h3 : gradedSign M.carrier 3 a = -a := by
    simp [gradedSign, show ¬ Even 3 by decide]
  rw [h3, map_neg, LinearMap.neg_apply]
  exact ((congrArg (singularCohomologyB.kronecker ℤ M.carrier ℤ 3 a)
    M.fundamentalClass_reverse).trans (map_neg _ _)).symm

/-- **At first Betti number two the sign is not determined.**  Some closed connected oriented
3-manifolds `M` and `N` of first Betti number two meet every hypothesis of
`Lescop.lescopInvariant_eq_of_cohomologyRing_alexander`, and `λ_L(M) = -1` while `λ_L(N) = 1`:
the invariants are not equal. -/
theorem exists_opposite_lescopInvariant :
    ∃ (M N : BordismB.ClosedOrientedManifold 3) (_ : ConnectedSpace M.carrier)
      (_ : ConnectedSpace N.carrier) (x₀ : M.carrier) (y₀ : N.carrier)
      (g : GradedRingHom (singularCohomologyRing.grading ℤ N.carrier)
        (singularCohomologyRing.grading ℤ M.carrier))
      (g₁ : singularCohomologyB ℤ N.carrier ℤ 1 →ₗ[ℤ] singularCohomologyB ℤ M.carrier ℤ 1)
      (h : Manifold3.FreeFirstHomology M.carrier x₀ ≃+ Manifold3.FreeFirstHomology N.carrier y₀),
      Module.finrank ℤ (Manifold3.FreeFirstHomology M.carrier x₀) = 2 ∧ g.IsIsomorphism ∧
      (∀ a, N.IsCohomologyFundamentalClass a →
        ∃ b, M.IsCohomologyFundamentalClass b ∧ g (DirectSum.of _ 3 a) = DirectSum.of _ 3 b) ∧
      (∀ a, g (DirectSum.of _ 1 a) = DirectSum.of _ 1 (g₁ a)) ∧
      Manifold3.IsDualHom g₁ h.toAddMonoidHom ∧
      (∃ ΔM ΔN k, Manifold3.IsAlexanderPolynomial x₀ ΔM ∧
        Manifold3.IsAlexanderPolynomial y₀ ΔN ∧
        (AddMonoidAlgebra.mapDomain h ΔM = AddMonoidAlgebra.single k (1 : ℤ) * ΔN ∨
          AddMonoidAlgebra.mapDomain h ΔM = AddMonoidAlgebra.single k (-1 : ℤ) * ΔN)) ∧
      IsLescopInvariant M (-1) ∧ IsLescopInvariant N 1 := by
  obtain ⟨L, M, hE, hL, hM, hN⟩ := exists_isLescopInvariant_whiteheadWord
  have hc : ConnectedSpace M.carrier := hL.connectedSpace
  obtain ⟨x₀⟩ := hc.toNonempty
  obtain ⟨N', w, L₀, v, hv, g', f, π, ψ, -, -, -, -, hπ, -, -, hrk⟩ :=
    exists_surgeryGroup hL x₀ (by rw [hE, Matrix.zero_mulVec])
  have hb : Module.finrank ℤ (Manifold3.FreeFirstHomology M.carrier x₀) = 2 := by
    rw [hE, Matrix.map_zero _ Int.cast_zero, Matrix.rank_zero, add_zero] at hrk
    exact hrk
  have : Group.FG (FundamentalGroup M.carrier x₀) := Group.fg_of_surjective hπ
  obtain ⟨_, _⟩ := Manifold3.free_finite_freeFirstHomology (X := M.carrier) (x₀ := x₀)
  have := Manifold3.isAddTorsionFree_freeFirstHomology (X := M.carrier) (x₀ := x₀)
  have := AddMonoidAlgebra.uniqueFactorizationMonoid_int_of_free
    (Manifold3.FreeFirstHomology M.carrier x₀)
  have : IsGCDMonoid (AddMonoidAlgebra ℤ (Manifold3.FreeFirstHomology M.carrier x₀)) :=
    nonempty_normalizedGCDMonoid_iff_isGCDMonoid.1 inferInstance
  obtain ⟨D, hD⟩ := Module.exists_isOrder
    (R := AddMonoidAlgebra ℤ (Manifold3.FreeFirstHomology M.carrier x₀))
    (M := Alexander.MultiModule (Manifold3.deckClass M.carrier x₀) Manifold3.deckClass_surjective)
  obtain ⟨u, hu⟩ := (associated_mapDomain_neg_of_two_le_finrank x₀ hD hb.ge).symm
  have : TwoUniqueSums (Manifold3.FreeFirstHomology M.carrier x₀) :=
    (Module.finBasis ℤ _).equivFun.toAddEquiv.twoUniqueSums_iff.mpr inferInstance
  obtain ⟨k, hk⟩ := AddMonoidAlgebra.int_isUnit_iff.1 u.isUnit
  refine ⟨M, M.reverse, hc, hc, x₀, x₀, gradedSignHom M.carrier, (gradedSign M.carrier 1).toLinearMap,
    AddEquiv.neg (Manifold3.FreeFirstHomology M.carrier x₀), hb, isIsomorphism_gradedSignHom _,
    fun a ha => ⟨gradedSign M.carrier 3 a, (kronecker_gradedSign_fundamentalClass M a).trans ha,
      gradedSignRingHom_of 3 a⟩, gradedSignRingHom_of 1, isDualHom_neg x₀ fun α => ?_,
    ⟨D, D, k, hD, hD, ?_⟩, hM, hN⟩
  · simp [gradedSign]
  · rcases hk with e | e
    · exact Or.inl (hu.symm.trans (by rw [e, mul_comm]; rfl))
    · exact Or.inr (hu.symm.trans (by rw [e, mul_comm]; rfl))

end Lescop
