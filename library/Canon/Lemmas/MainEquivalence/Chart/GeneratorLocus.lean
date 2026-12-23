import Canon.Lemmas.MainEquivalence.Chart.PolynomialLines
import Canon.Lemmas.MainEquivalence.Chart.RootedChart

/-!
# Lines on families along exponentials

A family of bundles along exponentials depends on polynomials over smooth parameters. A line on the
stack of bundles has a generator on it near each point of the parameters. So off the zeros of a
function of weight zero the family is submersive and the line has a generator, if the family is
submersive at a point.

## Main results

* `SatakeTheory.CoarseFunctor.exists_generator_paramExp`
-/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry RightComodule
open ClassicalLanglands ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCover)
open DerivedGeometry LanglandsStatement
open SatakeTheory.CoarseFunctor.Presentation

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}

/-- **The locus of a chart along exponentials**: off the zeros of a function of weight zero the
family is submersive and the line has a generator. -/
theorem exists_generator_paramExp
    (L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))) {R : Type u} [CommRing R]
    [IsDomain R] [Algebra k R] [Algebra.Smooth k R] {z : R →ₐ[k] k}
    {T₀ : TwoChartTorsor H C.toTwoChartCurve k} {T : TwoChartTorsor H C.toTwoChartCurve R}
    (p : TwoChartTorsor.Hom z T T₀) {e₀ : Module.End k T.P₀} {e₁ : Module.End k T.P₁}
    {e : Module.End k T.P} (he : IsFamilyGrading T e₀ e₁ e) {n : ℕ}
    {η : Fin n → nilpotentDerivations T.P} {w : Fin n → ℤ}
    (hη : ∀ i, (η i).1 ∈ weightDerivations T.P e (2 * w i))
    (hp : ∀ η' ∈ verticalDerivations T₀.P, ∃ D e₀ e₁, ∃ c : Fin n → k, ExtendChartLifts T D e₀ e₁ ∧
      ∀ a, p.map (e₀ a - e₁ a) + ∑ i, paramHom T₀.P (c i) * p.map ((η i).1 a) = η' (p.map a)) :
    ∃ f : MvPolynomial (Fin n) R, MvPolynomial.IsWeightedHomogeneous w f 0 ∧
      z (MvPolynomial.aeval 0 f) = 1 ∧
      ∃ (T₁ : TwoChartTorsor H C.toTwoChartCurve (Localization.Away f))
        (q : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k R (Localization.Away f)) T T₁),
        let T₂ := T₁.twist (paramExp q η fun i ↦
          algebraMap (MvPolynomial (Fin n) R) (Localization.Away f) (.X i))
        IsSubmersive T₂ ∧
        ∃ (E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
            (X ⊗ (Spec (.of (Localization.Away f))).asOver (Spec (.of k))))
          (q₀ : T₂.P₀.torsor.tot ⟶ E.tot) (q₁ : T₂.P₁.torsor.tot ⟶ E.tot),
          IsRealisation E T₂ q₀ q₁ ∧
          ∃ m : L.module (⟨.of k (Localization.Away f), E⟩ : BunPoint X _),
            Submodule.span ((bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj
              (⟨.of k (Localization.Away f), E⟩ : BunPoint X _)) {m} = ⊤ := by
  have hz : Function.Surjective z := fun a ↦ ⟨algebraMap k R a, z.commutes a⟩
  -- the family over the polynomials
  obtain ⟨T', ⟨q'⟩⟩ := T.exists_hom (IsScalarTower.toAlgHom k R (MvPolynomial (Fin n) R))
  obtain ⟨g, hg⟩ := exists_isSubmersiveAt_paramExp hz p hp q'
  obtain ⟨f₁, hf₁, hw₁, hz₁⟩ := exists_isWeightedHomogeneous_mem_smoothIdeal he hη hz hg
  obtain ⟨E', q₀', q₁', hE'⟩ := exists_isRealisation_torsor (C := C)
    (T'.twist (paramExp q' η .X))
  let b' : BunPoint X ((Spec (.of H)).asOver (Spec (.of k))) := ⟨.of k (MvPolynomial (Fin n) R), E'⟩
  let B' : Restriction C b' := ⟨_, q₀', q₁', hE'⟩
  have : (RingHom.ker z).IsPrime := RingHom.ker_isPrime z
  let : Module (MvPolynomial (Fin n) R) (L.module b') :=
    inferInstanceAs (Module ((bunStack X _).p.obj b') (L.module b'))
  have : Module.Invertible (MvPolynomial (Fin n) R) (L.module b') := L.invertible b'
  obtain ⟨m, g₂, hg₂, hm⟩ := MvPolynomial.exists_smul_mem_span_singleton k (R := R) (σ := Fin n)
    (RingHom.ker z) (L.module b')
  replace hg₂ : z g₂ ≠ 0 := hg₂
  -- the multiplier
  let f : MvPolynomial (Fin n) R := f₁ * .C (algebraMap k R (z g₂)⁻¹ * g₂)
  let A := Localization.Away f
  let χ : MvPolynomial (Fin n) R →ₐ[k] A := IsScalarTower.toAlgHom k _ _
  have hf : IsUnit (χ f) := IsLocalization.Away.algebraMap_isUnit f
  obtain ⟨hu₁, hu₂⟩ : IsUnit (χ f₁) ∧ IsUnit (χ (.C g₂)) := by
    rw [map_mul, IsUnit.mul_iff, MvPolynomial.C_mul, map_mul, IsUnit.mul_iff] at hf
    exact ⟨hf.1, hf.2.2⟩
  obtain ⟨T₁, ⟨q⟩⟩ := T.exists_hom (IsScalarTower.toAlgHom k R A)
  obtain ⟨j, hj⟩ := q'.exists_factor (χ := χ) (AlgHom.ext fun r ↦ rfl) q
  have hj (a : T.P) : j.map (q'.map a) = q.map a :=
    DFunLike.congr_fun (congrArg (fun z ↦ z.2.2) hj) a
  let j₂ : TwoChartTorsor.Hom χ (T'.twist (paramExp q' η .X))
      (T₁.twist (paramExp q η fun i ↦ algebraMap (MvPolynomial (Fin n) R) A (.X i))) :=
    j.twist fun a ↦ apply_paramExp j (fun i a ↦ by
      rw [hj, hj]
      exact congrArg _ (pushNilpotent_apply q.homOverlap _ a).symm) a
  refine ⟨f, ?_, ?_, T₁, q, isSubmersive_of_isUnit ?_ j₂ hf₁ hu₁, ?_⟩
  · have h₁ : MvPolynomial.IsWeightedHomogeneous w f₁ 0 := fun d hd ↦ by
      have := hw₁ hd
      rw [Finsupp.weight_apply] at this ⊢
      refine ((mul_eq_zero (a := (2 : ℤ))).1 ?_).resolve_left two_ne_zero
      rw [← this, Finsupp.mul_sum]
      exact Finsupp.sum_congr fun i _ ↦ by simp [mul_left_comm]
    exact add_zero (0 : ℤ) ▸ h₁.mul (MvPolynomial.isWeightedHomogeneous_C w _)
  · rw [map_mul, map_mul, hz₁, one_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self_apply,
      map_mul, z.commutes]
    exact inv_mul_cancel₀ hg₂
  · have : Algebra.FormallySmooth (MvPolynomial (Fin n) R) A :=
      .of_isLocalization (Submonoid.powers f)
    exact RingHom.formallySmooth_algebraMap.2 this
  obtain ⟨E, q₀, q₁, hE⟩ := exists_isRealisation_torsor (C := C)
    (T₁.twist (paramExp q η fun i ↦ algebraMap (MvPolynomial (Fin n) R) A (.X i)))
  let b : BunPoint X ((Spec (.of H)).asOver (Spec (.of k))) := ⟨.of k A, E⟩
  let B : Restriction C b := ⟨_, q₀, q₁, hE⟩
  obtain ⟨i, -⟩ := B'.exists_hom_eq B (f := CommAlgCat.ofHom χ) j₂
  let i' : b' ⟶ b := ⟨_, i⟩
  refine ⟨E, q₀, q₁, hE, L.map i' m, top_unique (L.span_range_map i' ▸ Submodule.span_le.2 ?_)⟩
  rintro _ ⟨y, rfl⟩
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (hm y)
  refine (Submodule.smul_mem_iff_of_isUnit _ hu₂).1 ?_
  have h := congrArg (L.map i') hr
  exact Submodule.mem_span_singleton.2 ⟨χ r, (L.map_smul i' r m).symm.trans
    (h.trans (L.map_smul i' (.C g₂ : MvPolynomial (Fin n) R) y))⟩

end SatakeTheory.CoarseFunctor
