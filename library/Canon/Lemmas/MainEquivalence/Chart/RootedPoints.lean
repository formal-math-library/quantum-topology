import Canon.Lemmas.MainEquivalence.Chart.RootedChart
import Canon.Lemmas.MainEquivalence.Chart.RootScaling
import Canon.Lemmas.MainEquivalence.Chart.SmoothPoint

/-!
# Charts along exponentials as charts of the gerbe of square roots

A chart along exponentials with a generator of a line is smooth over the gerbe of square roots of
the line, and scaling its coordinates does not change the point of the gerbe.

## Main results

* `SatakeTheory.CoarseFunctor.RootedChart.hasInfinitesimalLifting`: smoothness over the gerbe.
* `SatakeTheory.CoarseFunctor.RootedChart.exists_scale`: the scaled point is the constant one.
-/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry RightComodule
open ClassicalLanglands ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCover)
open DerivedGeometry LanglandsStatement
open SatakeTheory.CoarseFunctor.Presentation

universe u

namespace SatakeTheory.CoarseFunctor

namespace ExponentialChart

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {C : Picard.TwoChartCurve k} {T₀ : TwoChartTorsor H C k} {R : Type u} [CommRing R] [Algebra k R]
  {d n : ℕ} (V : ExponentialChart T₀ R d n)

theorem formallySmooth_functions [Algebra.FormallySmooth k R] :
    Algebra.FormallySmooth k V.functions :=
  have : Algebra.FormallySmooth (MvPolynomial (Fin n) R) V.functions :=
    .of_isLocalization (Submonoid.powers V.multiplier)
  have : Algebra.FormallySmooth k (MvPolynomial (Fin n) R) := .comp k R _
  .comp k (MvPolynomial (Fin n) R) V.functions

/-- Homomorphisms from the functions on the chart are determined by the coordinates. -/
theorem ringHom_ext {S : Type*} [Semiring S] {f g : V.functions →+* S}
    (h : ∀ r, f (algebraMap R _ r) = g (algebraMap R _ r)) (hx : ∀ i, f (V.x i) = g (V.x i)) :
    f = g :=
  IsLocalization.ringHom_ext (Submonoid.powers V.multiplier) <| MvPolynomial.ringHom_ext
    (fun r ↦ by simpa [IsScalarTower.algebraMap_apply R (MvPolynomial (Fin n) R)] using h r) hx

theorem isDomain_functions [IsDomain R] : IsDomain V.functions :=
  IsLocalization.isDomain_localization <| powers_le_nonZeroDivisors_of_noZeroDivisors fun h ↦ by
    have := V.point_multiplier
    rw [h, map_zero, map_zero] at this
    exact zero_ne_one this

end ExponentialChart

namespace RootedChart

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))}
  {T₀ : TwoChartTorsor H C.toTwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R] {d n : ℕ}
  (V : RootedChart L T₀ R d n)

/-- **The chart is smooth over the gerbe.** -/
theorem hasInfinitesimalLifting [Algebra.Smooth k H] [Algebra.FormallySmooth k R] {μ : H →ₗ[k] k}
    (hμ : IsNormalizedIntegral μ) : (squareRootGerbe L).HasInfinitesimalLifting V.rootPoint :=
  have : Algebra.FormallySmooth k V.functions := V.formallySmooth_functions
  SquareRootPoint.hasInfinitesimalLifting_ofGenerator (two_ne_zero.isUnit) V.span_generator <|
    IsSubmersive.hasInfinitesimalLifting hμ (W := V.restriction) V.isSubmersive

/-- **Scaling the coordinates does not change the point of the gerbe.** -/
theorem exists_scale [IsDomain R] : ∃ (b : SquareRootPoint L) (i s : V.rootPoint ⟶ b)
    (a : LaurentPolynomial V.functions ≃ₐ[k] b.point.algebra),
      (∀ f : V.functions, i.point.map.hom f = a (.C f)) ∧
        ∀ f : V.functions, s.point.map.hom f = a (V.scaling f) := by
  have : IsDomain ((bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj V.rootPoint.point) :=
    V.isDomain_functions
  let χ : V.functions →ₐ[k] LaurentPolynomial V.functions := IsScalarTower.toAlgHom k _ _
  obtain ⟨T'', ⟨g⟩⟩ := V.total.exists_hom χ
  obtain ⟨u, hu⟩ : ∃ u : (LaurentPolynomial V.functions)ˣ,
      ∀ m : ℤ, ((u ^ m : (LaurentPolynomial V.functions)ˣ) : LaurentPolynomial V.functions) =
        .T (-m) := by
    refine ⟨(AddMonoidAlgebra.of V.functions ℤ).toHomUnits (.ofAdd (-1)), fun m ↦ ?_⟩
    rw [← map_zpow, ← ofAdd_zsmul, smul_neg, zsmul_one]
    rfl
  obtain ⟨σ, hσ⟩ : ∃ σ : V.functions →ₐ[R] LaurentPolynomial V.functions,
    ∀ i, σ (V.x i) = .C (V.x i) * .T (2 * V.weight i) := by
      refine ⟨IsLocalization.liftAlgHom (M := Submonoid.powers V.multiplier)
        (f := MvPolynomial.aeval fun i ↦ .C (V.x i) * .T (2 * V.weight i)) ?_, fun i ↦ ?_⟩
      · rintro ⟨_, m, rfl⟩
        rw [map_pow, V.isWeightedHomogeneous.aeval_C_mul_T, V.aeval_x, mul_zero,
          LaurentPolynomial.T_zero, mul_one]
        exact ((IsLocalization.Away.algebraMap_isUnit V.multiplier).map LaurentPolynomial.C).pow m
      · rw [ExponentialChart.x, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
        exact MvPolynomial.aeval_X _ i
  obtain ⟨m₁⟩ := exists_scale_paramExp V.isFamilyGrading V.mem_weightDerivations V.toTotal V.x g
    (χ' := χ) rfl 1 (by simp)
  obtain ⟨m₂⟩ := exists_scale_paramExp V.isFamilyGrading V.mem_weightDerivations V.toTotal V.x g
    (χ' := σ.restrictScalars k) (AlgHom.ext fun r ↦ (σ.commutes r).trans
      (IsScalarTower.algebraMap_apply R V.functions _ r)) u fun i ↦ by
        rw [hu, AlgHom.restrictScalars_apply, hσ, mul_assoc, ← LaurentPolynomial.T_add,
          add_neg_cancel, LaurentPolynomial.T_zero, mul_one]
        rfl
  obtain ⟨τ, q₀, q₁, hτ⟩ := exists_isRealisation_torsor (C := C)
    (T''.twist (paramExp (g.comp V.toTotal) V.derivation fun i ↦ χ (V.x i)))
  let b : BunPoint X ((Spec (.of H)).asOver (Spec (.of k))) := ⟨.of k _, τ⟩
  let B : Restriction C b := ⟨_, q₀, q₁, hτ⟩
  obtain ⟨i, -⟩ := V.restriction.exists_hom_eq B (f := CommAlgCat.ofHom χ) m₁
  obtain ⟨s, -⟩ := V.restriction.exists_hom_eq B (f := CommAlgCat.ofHom (σ.restrictScalars k)) m₂
  let m : LaurentPolynomial V.functions →ₐ[V.functions] LaurentPolynomial V.functions :=
    AddMonoidAlgebra.mapDomainAlgHom _ _ (AddMonoidHom.id ℤ + AddMonoidHom.id ℤ)
  have hm (n : ℤ) : m (.T n) = .T (n + n) := AddMonoidAlgebra.mapDomain_single ..
  have h₁ (f : V.functions) : LaurentPolynomial.eval₂ (.id V.functions) 1 (σ f) = f := by
    refine DFunLike.congr_fun (f := (LaurentPolynomial.eval₂ (.id _) 1).comp σ.toRingHom)
      (g := RingHom.id _) (V.ringHom_ext (fun r ↦ ?_) fun i ↦ ?_) f
    · exact (congrArg _ (σ.commutes r)).trans (LaurentPolynomial.eval₂_C _ _ _)
    · exact (congrArg _ (hσ i)).trans ((LaurentPolynomial.eval₂_C_mul_T _ _ _ _).trans (by simp))
  have h₂ (f : V.functions) : m (σ f) = V.scaling f := by
    refine DFunLike.congr_fun (f := m.toRingHom.comp σ.toRingHom)
      (g := V.scaling.toRingHom) (V.ringHom_ext (fun r ↦ ?_) fun i ↦ ?_) f
    · exact (congrArg m (σ.commutes r)).trans ((m.commutes _).trans (V.scaling.commutes r).symm)
    · refine (congrArg m (hσ i)).trans (.trans ?_ (V.scaling_x i).symm)
      rw [map_mul, hm]
      exact congrArg₂ (· * ·) (m.commutes _) (congrArg _ (by ring))
  obtain ⟨Q, i', s', ε, hi', hs'⟩ := SquareRootPoint.exists_hom_double (a := V.rootPoint.point)
    (b := b) V.span_generator (i := ⟨_, i⟩) (s := ⟨_, s⟩) .refl (fun f ↦ rfl) h₁ (m := m) hm
  exact ⟨Q, i', s', ε.symm, fun f ↦ ε.eq_symm_apply.2 (hi' f),
    fun f ↦ ε.eq_symm_apply.2 ((hs' f).trans (h₂ f))⟩

end RootedChart

end SatakeTheory.CoarseFunctor
