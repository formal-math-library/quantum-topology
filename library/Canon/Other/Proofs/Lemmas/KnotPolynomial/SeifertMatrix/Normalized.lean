import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.PointAtInfinity
import Canon.Other.Proofs.Lemmas.KnotPolynomial.AlexanderTransport
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ConwayAlexander.Normalized
import Canon.Other.Proofs.Lemmas.KnotPolynomial.SeifertMatrix.Polynomial

/-!
# A Seifert matrix that presents the Alexander module gives the normalised polynomial

If `S - Sᵀ` is unimodular and `det (t S - Sᵀ)` generates the Fitting ideal of the Alexander module
of the
complement of a knot in space at a generator of the abelianised group, then `det (t^(1/2) S -
t^(-1/2) Sᵀ)` is the
normalised Alexander polynomial in `t^(1/2)`.
-/

noncomputable section

open Matrix LaurentPolynomial
open scoped LaurentPolynomial

namespace Canon

/-- The normalised Alexander polynomial, written in `t = T²`, from a Seifert presentation of the
Alexander module of the complement of the knot in space. -/
theorem mapDomain_normalized_eq_det_of_fittingIdeal (K : Knot) {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℤ} (hu : IsUnit (S - Sᵀ).det) {x : ↥K.1.complement}
    {t : FundamentalGroup ↥K.1.complement x}
    (ht : Subgroup.zpowers (Abelianization.of t) = ⊤)
    (hfit : fittingIdeal ℤ[T;T⁻¹] (AlexanderModule t) = Ideal.span {(seifertPencil S).det})
    {Δ : ℤ[T;T⁻¹]} (hΔ : IsNormalizedAlexanderPolynomial K Δ) :
    AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) Δ =
      ((T 1 : ℤ[T;T⁻¹]) • S.map ⇑(C : ℤ →+* ℤ[T;T⁻¹]) -
        (T (-1) : ℤ[T;T⁻¹]) • Sᵀ.map ⇑(C : ℤ →+* ℤ[T;T⁻¹])).det := by
  obtain ⟨P, hsym, hone, hspan, hdet⟩ := exists_normalized_seifertPolynomial hu
  let e : FundamentalGroup ↥K.1.complement x ≃* FundamentalGroup _ (K.1.complementMap x) :=
    MulEquiv.ofBijective _ (K.1.bijective_map_complementMap x)
  have hgen : Subgroup.zpowers (Abelianization.of (e t)) = ⊤ := by
    have h := congrArg (Subgroup.map (Abelianization.map e.toMonoidHom)) ht
    rwa [MonoidHom.map_zpowers, Abelianization.map_of,
      Subgroup.map_top_of_surjective _ fun a => by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
        exact ⟨Abelianization.of (e.symm g), congrArg Abelianization.of (e.apply_symm_apply
            g)⟩] at h
  have hP : IsNormalizedAlexanderPolynomial K P :=
    ⟨⟨K.1.complementMap x, e t, hgen, isModuleOrder_of_fittingIdeal_eq
      ((AlexanderModule.fittingIdeal_mulEquiv e t).trans (hfit.trans hspan.symm))⟩, hsym, hone⟩
  rwa [IsNormalizedAlexanderPolynomial.eq_of_knot K hΔ hP]

end Canon

end
