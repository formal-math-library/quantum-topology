import Canon.Lemmas.Hopf.Drinfeld
import Canon.Lemmas.StatementNotions.DGGPR.CoendOperators
import Canon.Lemmas.StatementNotions.DGGPR.SelfDual

/-!
# The torus operators against self-duality

For a factorizable ribbon Hopf algebra in characteristic `2` whose Drinfeld element `u` is ribbon,
two identities between `w = u² - 1` and the monodromy keep Lyubashenko's operators of the torus on
`Hom(F, 𝟙)` from being self-dual.

## Main results

* `StatementNotions.DGGPR.not_injective_of_isHandleOperators`.
-/

open CategoryTheory MonoidalCategory TensorProduct TensorCat Hopf

noncomputable section

namespace StatementNotions.DGGPR

attribute [local instance] FDRep.rigidCategory

universe u

section General

variable {k A : Type u} [Field k] [CharP k 2] [Ring A] [HopfAlgebra k A] [Module.Finite k A]
  {R : A ⊗[k] A} {hu : IsRibbonElement k R (drinfeldElement k R)}

omit [CharP k 2] [Module.Finite k A] in
/-- Contracting a monodromy after multiplying one leg by an element. -/
theorem lid_rTensor_tmul_mul (f : Module.Dual k A) (p q : A) (Z : A ⊗[k] A) :
    TensorProduct.lid k A (f.rTensor A ((p ⊗ₜ[k] q) * Z)) =
      q * TensorProduct.lid k A ((f ∘ₗ LinearMap.mulLeft k p).rTensor A Z) := by
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add x y hx hy => simp only [mul_add, map_add, hx, hy]

/-- **The torus operators against self-duality.**  Under the identities of the element `w = u² - 1`
with the monodromy, no injection of `Hom(F, 𝟙)` into its dual intertwines the two twists up to
scalars with their inverse transposes or with their transposes. -/
theorem not_injective_of_isHandleOperators (hf : IsFactorizable k R)
    (hinv : ∀ p : A, HopfAlgebra.antipode k (HopfAlgebra.antipode k p) = p) {w : A}
    {μ : A →ₗ[k] k} (hsq : drinfeldElement k R * drinfeldElement k R = 1 + w) (hw0 : w ≠ 0)
    (hww : w * w = 0) (hSw : HopfAlgebra.antipode k w = w) (hμ0 : μ ≠ 0)
    (hμ : IsRightIntegralOn k μ)
    (hA : ∀ φ : A →ₗ[k] k, (∀ p q, φ (p * q) = φ (q * p)) →
      TensorProduct.lid k A (φ.rTensor A (((1 : A) ⊗ₜ[k] w) * (TensorProduct.comm k A A R * R))) =
        φ 1 • w)
    (hB : TensorProduct.lid k A (μ.rTensor A ((w ⊗ₜ[k] (1 : A)) *
      (TensorProduct.comm k A A R * R))) = w)
    {F : FDRep k A} {i : ∀ X : FDRep k A, X ⊗ (ᘁX : FDRep k A) ⟶ F}
    {ω : F ⊗ F ⟶ 𝟙_ (FDRep k A)} {Δ : F ⟶ F ⊗ F} {Λ : 𝟙_ (FDRep k A) ⟶ F} {TL SL : F ≅ F}
    {J : F ⊗ F ≅ F ⊗ F}
    (h : letI := FDRep.ribbonBraiding hu
      Lyubashenko.IsHandleOperators (FDRep.ribbonTwist hu).1 i ω Δ Λ TL SL J)
    (X : (F ⟶ 𝟙_ (FDRep k A)) →ₗ[k] Module.Dual k (F ⟶ 𝟙_ (FDRep k A)))
    (hX : Function.Injective X) (s t : k)
    (hcases : (∀ p q, X (TL.inv ≫ p) (TL.inv ≫ q) = s * X p q) ∧
        (∀ p q, X (SL.hom ≫ TL.inv ≫ SL.inv ≫ p) (SL.hom ≫ TL.inv ≫ SL.inv ≫ q) = t * X p q) ∨
      (∀ p q, X (TL.inv ≫ p) q = s * X p (TL.inv ≫ q)) ∧
        ∀ p q, X (SL.hom ≫ TL.inv ≫ SL.inv ≫ p) q =
          t * X p (SL.hom ≫ TL.inv ≫ SL.inv ≫ q)) : False := by
  let _ := FDRep.ribbonBraiding hu
  obtain ⟨m, ε, hm, hε, hint, -⟩ := h.exists_isTwoSidedIntegral
  obtain ⟨e, he⟩ := FDRep.exists_dualEquiv h.isLeftCoendPairing.1
  have hω : IsPairingOfCoend (𝟭 (FDRep k A)) F i ω :=
    ⟨h.isLeftCoendPairing.1, fun Y Z => by simpa using h.isLeftCoendPairing.2 Y Z⟩
  have hR := hu.toIsUniversalRMatrix
  let u := drinfeldElement k R
  let M := TensorProduct.comm k A A R * R
  let Si : A →ₗ[k] A := (FDRep.antipodeEquiv (k := k) (A := A)).symm.toLinearMap
  have hSi : ∀ x, Si x = HopfAlgebra.antipode k x := fun x =>
    (LinearEquiv.symm_apply_eq _).2 (hinv x).symm
  let φof : A → (A →ₗ[k] k) := fun z => (e (Λ.1 (1 : k)) ∘ₗ LinearMap.mulRight k z) ∘ₗ Si
  have hφ : ∀ z x, φof z x = e (Λ.1 (1 : k)) (HopfAlgebra.antipode k x * z) := fun z x =>
    congrArg (fun y => e (Λ.1 (1 : k)) (y * z)) (hSi x)
  have mem : ∀ ψ : F ⟶ 𝟙_ (FDRep k A), ∃ z : A, ∀ a, ψ.1 a = e a z := exists_element
  have ext : ∀ {ψ ψ' : F ⟶ 𝟙_ (FDRep k A)} {z : A}, (∀ a, ψ.1 a = e a z) →
      (∀ a, ψ'.1 a = e a z) → ψ = ψ' := fun h1 h2 =>
    FDRep.hom_ext (LinearMap.ext fun a => (h1 a).trans (h2 a).symm)
  have hT : ∀ {ψ : F ⟶ 𝟙_ (FDRep k A)} {z : A}, (∀ a, ψ.1 a = e a z) →
      ∀ a, (TL.inv ≫ ψ).1 a = e a (u * z) := fun {ψ z} hz a =>
    (hz _).trans (twist_inv_apply he hR.isUnit_drinfeldElement hu.central
      (fun Y => congrArg Subtype.val (h.comp_T Y)) a z)
  have hS : ∀ {ψ : F ⟶ 𝟙_ (FDRep k A)} {z : A}, (∀ a, ψ.1 a = e a z) →
      (∀ p q, φof z (p * q) = φof z (q * p)) ∧
        ∀ b, (SL.hom ≫ ψ).1 b = e b (TensorProduct.lid k A ((φof z).rTensor A M)) := by
    intro ψ z hz
    obtain ⟨had, hb⟩ := transform_element he hω h.isCoendComul h.S_hom hz
    refine ⟨fun p q => ?_, hb⟩
    have tr := (isAdInvariant_iff_apply_mul_comm _).1 had
    simp only [hinv] at tr
    change (e (Λ.1 (1 : k)) ∘ₗ LinearMap.mulRight k z) (Si (p * q)) =
      (e (Λ.1 (1 : k)) ∘ₗ LinearMap.mulRight k z) (Si (q * p))
    rw [hSi, hSi, HopfAlgebra.antipode_mul_antidistrib, HopfAlgebra.antipode_mul_antidistrib, tr]
  have hu4 : ∀ z, u * (u * (u * (u * z))) = z := fun z => by
    have h2 : (1 + w) * (1 + w) = 1 := by
      have : w + w = 0 := by rw [← two_smul k w, CharTwo.two_eq_zero, zero_smul]
      rw [mul_add, mul_one, add_mul, one_mul, hww, add_zero, add_assoc, this, add_zero]
    rw [← mul_assoc u u, ← mul_assoc u u z, hsq, ← mul_assoc, h2, one_mul]
  have hT4 : ∀ ψ : F ⟶ 𝟙_ (FDRep k A), TL.inv ≫ TL.inv ≫ TL.inv ≫ TL.inv ≫ ψ = ψ := fun ψ => by
    obtain ⟨z, hz⟩ := mem ψ
    refine ext (hT (hT (hT (hT hz)))) fun a => ?_
    rw [hu4]
    exact hz a
  have hU4 : ∀ ψ : F ⟶ 𝟙_ (FDRep k A), SL.hom ≫ TL.inv ≫ TL.inv ≫ TL.inv ≫ TL.inv ≫ SL.inv ≫ ψ =
      ψ := fun ψ => by rw [hT4, SL.hom_inv_id_assoc]
  have hone : ∀ a, ε.1 a = e a 1 := FDRep.counit_apply_eq he hε
  let ψw : F ⟶ 𝟙_ (FDRep k A) := TL.inv ≫ TL.inv ≫ ε - ε
  have hψw : ∀ a, ψw.1 a = e a w := fun a => by
    change (TL.inv ≫ TL.inv ≫ ε).1 a - ε.1 a = _
    rw [hT (hT hone) a, hone, ← map_sub, ← mul_assoc, hsq, mul_one, add_sub_cancel_left]
  have hψw0 : ψw ≠ 0 := fun e0 => hw0 (element_unique (e := e) fun a => by
    rw [← hψw, e0, map_zero]
    rfl)
  have hline : ∀ ψ : F ⟶ 𝟙_ (FDRep k A), ∃ l : k, TL.inv ≫ TL.inv ≫ ψ = ψ + l • ψw := by
    intro ψ
    obtain ⟨z, hz⟩ := mem (SL.inv ≫ ψ)
    obtain ⟨htr, hb⟩ := hS hz
    rw [SL.hom_inv_id_assoc] at hb
    refine ⟨φof z 1, ext (hT (hT hb)) fun a => ?_⟩
    have hwz := hA _ htr
    rw [lid_rTensor_tmul_mul, show LinearMap.mulLeft k (1 : A) = LinearMap.id from
      LinearMap.mulLeft_one k A, LinearMap.comp_id] at hwz
    change ψ.1 a + φof z 1 * ψw.1 a = _
    rw [← mul_assoc, hsq, add_mul, one_mul, hwz, map_add, map_smul, hb, hψw, smul_eq_mul]
  obtain ⟨c, hc⟩ : ∃ c : k, e (Λ.1 (1 : k)) ∘ₗ HopfAlgebra.antipode k = c • μ :=
    hμ.exists_eq_smul hμ0 (isRightIntegralOn_comp_antipode_iff.2
      (isLeftIntegralOn_integral he h.isLeftCoendPairing.1 hm hε hint))
  have hφmul : ∀ p x, HopfAlgebra.antipode k p = p → (∀ y, p * y = y * p) →
      ∀ z, φof (p * z) x = φof z (p * x) := fun p x hp hc z => by
    rw [hφ, hφ, HopfAlgebra.antipode_mul_antidistrib, hp, mul_assoc]
  have hσw : SL.hom ≫ ψw = c • ψw := by
    refine ext (hS hψw).2 fun a => ?_
    have hφw : φof w = c • μ ∘ₗ LinearMap.mulLeft k w := LinearMap.ext fun x => by
      refine (hφ w x).trans ?_
      conv_lhs => rw [← hSw, ← HopfAlgebra.antipode_mul_antidistrib]
      exact LinearMap.congr_fun hc (w * x)
    change c * ψw.1 a = _
    have hB' := hB
    rw [lid_rTensor_tmul_mul, one_mul] at hB'
    rw [hψw, hφw, LinearMap.rTensor_smul, LinearMap.smul_apply, map_smul, hB', map_smul,
      smul_eq_mul]
  have hc0 : c ≠ 0 := fun h0 => hψw0 (by
    rw [← SL.inv_hom_id_assoc ψw, hσw, h0, zero_smul, Limits.comp_zero])
  have hUone : SL.hom ≫ TL.inv ≫ SL.inv ≫ ε = ε := by
    obtain ⟨z, hz⟩ := mem (SL.inv ≫ ε)
    have hb := (hS hz).2
    rw [SL.hom_inv_id_assoc] at hb
    have hε1 : TensorProduct.lid k A ((Coalgebra.counit (R := k) (A := A)).rTensor A M) = 1 := by
      have hl : ∀ Z : A ⊗[k] A, TensorProduct.lid k A
          ((Coalgebra.counit (R := k) (A := A)).rTensor A Z) = counitLeft k A Z := by
        intro Z
        induction Z using TensorProduct.induction_on with
        | zero => simp
        | tmul p q => simp
        | add p q hp hq => simp only [map_add, hp, hq]
      rw [hl, map_mul, counitLeft_comm, hR.counitRight_eq_one, hR.counitLeft_eq_one, mul_one]
    have hφ1 : φof z = Coalgebra.counit := hf.bijective_lid_rTensor.1
      ((element_unique (e := e) fun a => (hb a).symm.trans (hone a)).trans hε1.symm)
    refine ext (hS (hT hz)).2 fun a => ?_
    have hφu : φof (u * z) = φof z := LinearMap.ext fun x => by
      rw [hφmul u x hu.antipode_eq hu.central z, hφ1, Bialgebra.counit_mul,
        hu.counit_eq, one_mul]
    rw [hφu, hφ1, hε1]
    exact hone a
  refine not_injective_of_twists (Linear.leftComp k _ TL.inv)
    (Linear.leftComp k _ (SL.hom ≫ TL.inv ≫ SL.inv)) (o := ε) (w := ψw) (z := SL.hom ≫ ε)
    (c := c) hT4 (fun ψ => ?_) hψw0 hc0 ?_ hline ?_ ?_ X hX s t ?_
  · simpa using hU4 ψ
  · simp [ψw]
  · simpa using hUone
  · have h2 : TL.inv ≫ TL.inv ≫ ε = ε + ψw := (add_sub_cancel ε _).symm
    simp [h2, hσw]
  · simpa using hcases

end General

end StatementNotions.DGGPR
