import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.RestrictionAdjunction
import Canon.Other.Proofs.Lemmas.QuantumGroup.IntegralCoproduct

/-!
# The restriction coproduct is the image of `r` under `γ`

If every projective has a restriction, the comultiplication `[Res]` of `K₀(R)` exists, is unique,
and is carried to `r` by `γ : _A f ≅ K₀(R)`: both are adjoint to the product for forms that `γ`
identifies, and the form of `f ⊗ f` is nondegenerate.

## Main statements

* `Canon.KLR.tensorPairing_transported`: `(γ ⊗ γ) r γ⁻¹` is adjoint to induction.
* `Canon.KLR.existsUnique_isRestrictionCoproduct`
* `Canon.KLR.restrictionCoproduct_comp`: `res ∘ γ = (γ ⊗ γ) ∘ r`.
-/

noncomputable section

namespace Canon.KLR

open NegativeHalf TensorProduct

open scoped RatFunc

universe u v

variable {I : Type u} {D : CartanDatum I} {k : Type v}

/-- Over a field `K₀(R(ν)) ⊗ K₀(R(ν')) ≅ K₀(R(ν) ⊗ R(ν'))` by the outer tensor product. -/
theorem bijective_tensorHom [Field k] (P : KLRParameters D k) (ν ν' : I →₀ ℕ) :
    Function.Bijective (GradedProjective.K0.tensorHom (degreePiece P ν) (degreePiece P ν')) :=
  GradedProjective.bijective_tensorHom (degreePiece_fg P) (degreePiece_bddBelow P)
    (degreePiece_fg P) (degreePiece_bddBelow P) (isAbsolutelyLocal_of_isLocalRing P)
    (isAbsolutelyLocal_of_isLocalRing P)

/-- An element of `f ⊗ f` orthogonal to all tensors of two words is zero. -/
lemma eq_zero_of_tensorForm_words {t : NegativeHalf D ⊗[RatFunc ℚ] NegativeHalf D}
    (h : ∀ v w : List I, tensorForm D ((v.map theta).prod ⊗ₜ (w.map theta).prod) t = 0) :
    t = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace (RatFunc ℚ) (NegativeHalf D)
  let e := TensorProduct.equivFinsuppOfBasisRight (M := NegativeHalf D) b
  let L (v : List I) : NegativeHalf D ⊗[RatFunc ℚ] NegativeHalf D →ₗ[RatFunc ℚ] NegativeHalf D :=
    (TensorProduct.lid (RatFunc ℚ) _).toLinearMap ∘ₗ
      (NegativeHalf.form D (v.map theta).prod).rTensor _
  have hL : ∀ v, L v t = 0 := fun v => by
    refine eq_zero_of_form_words fun w => ?_
    rw [NegativeHalf.form_comm, ← h v w]
    clear h
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a c => simp [L]
    | add s t hs ht => simp only [map_add, hs, ht]
  have hrepr : ∀ (v : List I) j, b.repr (L v t) j =
      NegativeHalf.form D (v.map theta).prod (e t j) := fun v j => by
    clear h hL
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a c => simp [L, e, mul_comm]
    | add s t hs ht => simp only [map_add, Finsupp.add_apply, hs, ht]
  refine e.injective ?_
  rw [map_zero]
  refine Finsupp.ext fun j => eq_zero_of_form_words fun v => ?_
  rw [NegativeHalf.form_comm, ← hrepr, hL, map_zero, Finsupp.zero_apply]

variable [Field k] {P : KLRParameters D k} (hS : StrandsSatisfySerre P) (hB : FormAgreesOnWords P)

lemma tensorPairing_map_integralFormEquiv (u v : integralForm D)
    (s : integralForm D ⊗[LaurentPolynomial ℤ] integralForm D) :
    tensorPairing P (integralFormEquiv hS hB u) (integralFormEquiv hS hB v)
        (TensorProduct.map (integralFormEquiv hS hB).toLinearMap
          (integralFormEquiv hS hB).toLinearMap s) =
      ((tensorForm D ((u : NegativeHalf D) ⊗ₜ (v : NegativeHalf D))
        (integralTensorInclusion D s) : RatFunc ℚ) : LaurentSeries ℚ) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [formRat_integralFormEquiv, map_mul]
  | add s t hs ht => simp only [map_add, hs, ht]

include hS hB in
lemma eq_zero_of_tensorPairing (hinj : Function.Injective (integralTensorInclusion D))
    {t : K0 P ⊗[LaurentPolynomial ℤ] K0 P} (h : ∀ a b, tensorPairing P a b t = 0) : t = 0 := by
  let γ := integralFormEquiv hS hB
  obtain ⟨s, rfl⟩ := (TensorProduct.congr γ γ).surjective t
  rw [show s = 0 from hinj ((eq_zero_of_tensorForm_words fun v w => ?_).trans (map_zero _).symm),
    map_zero]
  refine (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)).injective ?_
  rw [map_zero]
  have hm : ∀ v : List I, (v.map theta).prod ∈ integralForm D := fun v => by
    rw [← dividedWord_map_one]
    exact dividedWord_mem _
  exact (tensorPairing_map_integralFormEquiv hS hB ⟨_, hm v⟩ ⟨_, hm w⟩ s).symm.trans (h _ _)

include hS hB in
/-- An element of `K₀(R) ⊗ K₀(R)` orthogonal to all products of classes of modules is zero. -/
lemma eq_zero_of_tensorPairing_of (hinj : Function.Injective (integralTensorInclusion D))
    {t : K0 P ⊗[LaurentPolynomial ℤ] K0 P}
    (h : ∀ (μ μ' : I →₀ ℕ) (X : Proj P μ) (Y : Proj P μ'),
      tensorPairing P (K0.of P X) (K0.of P Y) t = 0) : t = 0 :=
  eq_zero_of_tensorPairing hS hB hinj fun a b =>
    DFunLike.congr_fun (K0.addHom_ext P
      (f := AddMonoidHom.mk' (fun x => tensorPairing P x b t)
        fun x y => tensorPairing_add_left x y b t) (g := 0) fun μ X =>
      DFunLike.congr_fun (K0.addHom_ext P
        (f := AddMonoidHom.mk' (fun y => tensorPairing P (K0.of P X) y t)
          fun x y => tensorPairing_add_right _ x y t) (g := 0) fun μ' Y => h μ μ' X Y) b) a

open scoped Classical in
include hS hB in
/-- A component orthogonal to all products of modules of its weights is zero. -/
lemma tensorComponent_eq_zero (hinj : Function.Injective (integralTensorInclusion D))
    {ν ν' : I →₀ ℕ} {t : K0 P ⊗[LaurentPolynomial ℤ] K0 P}
    (h : ∀ (X : Proj P ν) (Y : Proj P ν'), tensorPairing P (K0.of P X) (K0.of P Y) t = 0) :
    tensorComponent P ν ν' t = 0 := by
  let π (μ : I →₀ ℕ) : K0 P →ₗ[LaurentPolynomial ℤ] K0 P :=
    DirectSum.lof (LaurentPolynomial ℤ) _ _ μ ∘ₗ DirectSum.component (LaurentPolynomial ℤ) _ _ μ
  have hc : ∀ μ μ' : I →₀ ℕ,
      tensorComponent P μ μ' (TensorProduct.map (π ν) (π ν') t) =
        if μ = ν ∧ μ' = ν' then tensorComponent P μ μ' t else 0 := by
    intro μ μ'
    clear h
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul c d =>
      simp only [tensorComponent, LinearMap.comp_apply, TensorProduct.map_tmul, π]
      rcases eq_or_ne μ ν with rfl | hμ
      · rcases eq_or_ne μ' ν' with rfl | hμ'
        · simp [DirectSum.component.lof_self]
        · simp [DirectSum.component.of, hμ', Ne.symm hμ']
      · simp [DirectSum.component.of, hμ, Ne.symm hμ]
    | add s t hs ht =>
      simp only [map_add, hs, ht]
      split_ifs <;> simp
  have h0 : TensorProduct.map (π ν) (π ν') t = 0 := by
    refine eq_zero_of_tensorPairing_of hS hB hinj fun μ μ' X Y => ?_
    rw [tensorPairing_of, hc]
    split_ifs with hμ
    · obtain ⟨rfl, rfl⟩ := hμ
      rw [← tensorPairing_of, h]
    · exact map_zero _
  have := hc ν ν'
  rw [h0, map_zero, if_pos ⟨rfl, rfl⟩] at this
  exact this.symm

/-- The comultiplication of `K₀(R)` transported from `_A f`. -/
def transportedCoproduct
    (r : integralForm D →ₗ[LaurentPolynomial ℤ]
      integralForm D ⊗[LaurentPolynomial ℤ] integralForm D) :
    K0 P →ₗ[LaurentPolynomial ℤ] K0 P ⊗[LaurentPolynomial ℤ] K0 P :=
  TensorProduct.map (integralFormEquiv hS hB).toLinearMap (integralFormEquiv hS hB).toLinearMap ∘ₗ
    r ∘ₗ (integralFormEquiv hS hB).symm.toLinearMap

variable {r : integralForm D →ₗ[LaurentPolynomial ℤ]
  integralForm D ⊗[LaurentPolynomial ℤ] integralForm D}

/-- The transported comultiplication is adjoint to induction. -/
theorem tensorPairing_transported (hr : IsIntegralCoproduct D r) (a b z : K0 P) :
    tensorPairing P a b (transportedCoproduct hS hB r z) =
      formRat P (indProduct P a b) z := by
  obtain ⟨u, rfl⟩ := (integralFormEquiv hS hB).surjective a
  obtain ⟨v, rfl⟩ := (integralFormEquiv hS hB).surjective b
  obtain ⟨x, rfl⟩ := (integralFormEquiv hS hB).surjective z
  rw [← integralFormEquiv_mul, formRat_integralFormEquiv, Subalgebra.coe_mul,
    form_mul_coproduct, ← hr, ← tensorPairing_map_integralFormEquiv hS hB]
  simp [transportedCoproduct]

variable (hinj : Function.Injective (integralTensorInclusion D))

open scoped Classical in
include hinj in
/-- The transported comultiplication is `[Res]`. -/
theorem isRestrictionCoproduct_transported (hr : IsIntegralCoproduct D r)
    (hRes : ∀ (ν ν' : I →₀ ℕ) (M : Proj P (ν + ν')), ∃ N, IsRestriction M N) :
    IsRestrictionCoproduct P (transportedCoproduct hS hB r) := by
  refine ⟨bijective_tensorHom P, fun ν ν' M => ?_, fun μ ν ν' M hne => tensorComponent_eq_zero hS hB hinj fun X Y => ?_⟩
  · obtain ⟨N, hN⟩ := hRes ν ν' M
    refine ⟨N, hN, ?_⟩
    obtain ⟨s, hs⟩ := (bijective_tensorHom P ν ν').2 (GradedProjective.K0.of N)
    let t : K0 P ⊗[LaurentPolynomial ℤ] K0 P := TensorProduct.map
      (DirectSum.lof (LaurentPolynomial ℤ) (I →₀ ℕ)
        (fun μ => GradedProjective.K0 (degreePiece P μ)) ν)
      (DirectSum.lof (LaurentPolynomial ℤ) (I →₀ ℕ)
        (fun μ => GradedProjective.K0 (degreePiece P μ)) ν') s
    have ht : tensorComponent P ν ν' t = GradedProjective.K0.of N := by
      rw [← hs]
      clear hs
      induction s using TensorProduct.induction_on with
      | zero => simp [t]
      | tmul c d => simp [t, tensorComponent, DirectSum.component.lof_self]
      | add s s' h h' => simp only [t, map_add] at h h' ⊢; rw [h, h']
    rw [← ht, eq_comm, ← sub_eq_zero, ← map_sub]
    refine tensorComponent_eq_zero hS hB hinj fun X Y => ?_
    rw [map_sub, tensorPairing_eq_formRat hN ht, tensorPairing_transported hS hB hr, sub_self]
  · rw [tensorPairing_transported hS hB hr, indProduct_of, formRat_apply, form_of_ne P hne]
    exact map_zero ratCoefficients

/-- `[Res]` is unique. -/
theorem isRestrictionCoproduct_unique
    {res res' : K0 P →ₗ[LaurentPolynomial ℤ] K0 P ⊗[LaurentPolynomial ℤ] K0 P}
    (h : IsRestrictionCoproduct P res) (h' : IsRestrictionCoproduct P res') : res = res' := by
  classical
  refine K0.linearMap_ext P fun μ M =>
    eq_of_tensorComponent_eq (fun ν ν' => (h.1 ν ν').1) fun ν ν' => ?_
  rcases eq_or_ne (ν + ν') μ with rfl | hne
  · obtain ⟨N, hN, e⟩ := h.2.1 ν ν' M
    obtain ⟨N', hN', e'⟩ := h'.2.1 ν ν' M
    rw [e, e', GradedProjective.K0.of_eq_of_iso (hN.nonempty_iso hN').some]
  · rw [h.2.2 μ ν ν' M hne, h'.2.2 μ ν ν' M hne]

include hS hB hinj in
/-- `[Res]` exists and is unique. -/
theorem existsUnique_isRestrictionCoproduct
    (hRes : ∀ (ν ν' : I →₀ ℕ) (M : Proj P (ν + ν')), ∃ N, IsRestriction M N) :
    ∃! res, IsRestrictionCoproduct P res := by
  obtain ⟨r, hr, -⟩ := existsUnique_isIntegralCoproduct hinj
  exact ⟨_, isRestrictionCoproduct_transported hS hB hinj hr hRes, fun res h =>
    isRestrictionCoproduct_unique h
      (isRestrictionCoproduct_transported hS hB hinj hr hRes)⟩

include hinj in
/-- `γ` carries `r` to `[Res]`. -/
theorem restrictionCoproduct_comp (hr : IsIntegralCoproduct D r)
    (hRes : ∀ (ν ν' : I →₀ ℕ) (M : Proj P (ν + ν')), ∃ N, IsRestriction M N)
    {res : K0 P →ₗ[LaurentPolynomial ℤ] K0 P ⊗[LaurentPolynomial ℤ] K0 P}
    (h : IsRestrictionCoproduct P res) :
    res ∘ₗ (integralFormEquiv hS hB).toLinearMap =
      TensorProduct.map (integralFormEquiv hS hB).toLinearMap
        (integralFormEquiv hS hB).toLinearMap ∘ₗ r := by
  rw [isRestrictionCoproduct_unique h
    (isRestrictionCoproduct_transported hS hB hinj hr hRes)]
  refine LinearMap.ext fun x => ?_
  simp [transportedCoproduct]

end Canon.KLR

end
