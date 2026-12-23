import Canon.Knot.SurgerySignature
import Canon.Lemmas.TensorCat.DualCoendStructure
import Canon.Lemmas.TensorCat.FactorizableAntipode
import Canon.Lemmas.TensorCat.RadfordFourth.TensorCategory
import Canon.Lemmas.TensorCat.Shimizu.DeligneCoend
import Canon.Lemmas.TensorCat.Shimizu.DualTranslation
import Canon.TensorCat.CoendTwist
import Canon.TensorCat.FiniteTensorCategory
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The algebra behind the surgery invariant

The clauses of Lyubashenko's surgery invariant that do not involve links: the coend and its
pairing exist, its integral exists and is unique, the twist values `δ₊`, `δ₋` of the integral are
nonzero scalars, and the normalisation of the invariant for `δ₊ δ₋ = 1`.

* `Lyubashenko.exists_isLeftCoendPairing`: the coend and its pairing.
* `Lyubashenko.exists_coendIntegral`: the integral and the two scalars.
* `Lyubashenko.exists_coendIntegralData`: the same together with the Hopf data.
* `Lyubashenko.inertia_normalisation_eq_signature`: the normalisation by the signature.
-/

open CategoryTheory MonoidalCategory

universe v

namespace Lyubashenko

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C]

omit [BraidedCategory C] [RigidCategory C] in
/-- The endomorphisms of a simple unit of a finite tensor category are the scalars. -/
theorem exists_eq_smul_id (hC : TensorCat.IsFiniteTensorCategory k C)
    (h1 : Simple (𝟙_ C)) (f : 𝟙_ C ⟶ 𝟙_ C) : ∃ c : k, f = c • 𝟙 (𝟙_ C) := by
  obtain ⟨a, ha⟩ := hC.2.abelian
  subst ha
  have : Module.Finite k (𝟙_ C ⟶ 𝟙_ C) := hC.2.finite_hom _ _
  exact (endomorphism_simple_eq_smul_id k f).imp fun c h => h.symm

omit [BraidedCategory C] [RigidCategory C] in
/-- A finite tensor category with simple unit over an algebraically closed field is a tensor
category. -/
theorem isTensor (hC : TensorCat.IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C)) :
    TensorCat.IsTensor k C := by
  refine { toIsMultitensor := hC.1, unit_end := ⟨(algebraMap k (End (𝟙_ C))).injective, ?_⟩ }
  intro f
  obtain ⟨c, hc⟩ := exists_eq_smul_id hC h1 f
  exact ⟨c, (Algebra.algebraMap_eq_smul_one c).trans hc.symm⟩

/-- The coend of `X ⊗ X∨` of a finite tensor category exists and has a pairing. -/
theorem exists_isLeftCoendPairing (hC : TensorCat.IsFiniteTensorCategory k C)
    (h1 : Simple (𝟙_ C)) :
    ∃ (F : C) (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) (w : F ⊗ F ⟶ 𝟙_ C),
      TensorCat.IsLeftCoendPairing F i w := by
  have := hC.2
  obtain ⟨P, _, _, _, T, -, hT⟩ :=
    TensorCat.IsFiniteAbelian.exists_isDeligneTensorProduct k C C
  obtain ⟨M, hM, -, -, ⟨ψ⟩⟩ := hT.exists_multiplication ⟨inferInstance⟩
  obtain ⟨A, ev, j, -, -, -, hA⟩ := TensorCat.exists_coend_on_deligneSquare hT hM ψ
  exact ⟨_, _, (TensorCat.existsUnique_isLeftCoendPairing hA).exists⟩

/-- A nonzero rescaling makes the product of two nonzero scalars equal to one. -/
private theorem exists_rescale {a b : k} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ c : k, c ≠ 0 ∧ c * a * (c * b) = 1 := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_eq_mul_self (a * b)⁻¹
  refine ⟨c, fun h => inv_ne_zero (mul_ne_zero ha hb) (by simpa [h] using hc), ?_⟩
  rw [mul_mul_mul_comm, ← hc, inv_mul_cancel₀ (mul_ne_zero ha hb)]

/-- The coend with non-degenerate pairing of a ribbon finite tensor category has a two-sided
integral, unique up to a scalar, with nonzero twist values. -/
theorem exists_coendIntegral (hC : TensorCat.IsFiniteTensorCategory k C)
    (h1 : Simple (𝟙_ C)) {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) {F : C}
    {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {w : F ⊗ F ⟶ 𝟙_ C}
    (hF : TensorCat.IsDualCoend (𝟭 C) F i) (hw : TensorCat.IsLeftCoendPairing F i w)
    (hnd : TensorCat.IsNondegeneratePairing w) {m : F ⊗ F ⟶ F}
    (hm : TensorCat.IsDualCoendMul (𝟭 C) hF m) {ε : F ⟶ 𝟙_ C}
    (hε : TensorCat.IsCoendCounit (𝟭 C) F i ε) {θF θF' : F ⟶ F}
    (hθF : TensorCat.IsCoendTwist θ hF θF) (hθF' : TensorCat.IsCoendTwist θ.symm hF θF') :
    (∃ Λ : 𝟙_ C ⟶ F, Λ ≠ 0 ∧ TensorCat.IsTwoSidedIntegral m ε Λ) ∧
    (∀ Λ Λ' : 𝟙_ C ⟶ F, Λ ≠ 0 → TensorCat.IsTwoSidedIntegral m ε Λ →
      TensorCat.IsTwoSidedIntegral m ε Λ' → ∃ c : k, Λ' = c • Λ) ∧
    ∀ Λ : 𝟙_ C ⟶ F, Λ ≠ 0 → TensorCat.IsTwoSidedIntegral m ε Λ →
      ∃ dp dm : k, Λ ≫ θF ≫ ε = dp • 𝟙 (𝟙_ C) ∧ Λ ≫ θF' ≫ ε = dm • 𝟙 (𝟙_ C) ∧
        dp ≠ 0 ∧ dm ≠ 0 ∧ ∃ c : k, c ≠ 0 ∧ c * dp * (c * dm) = 1 := by
  have hend := exists_eq_smul_id hC h1
  have := isTensor hC h1
  have := hC.2
  obtain ⟨a, ha⟩ := hC.2.abelian
  subst ha
  obtain ⟨γ, hγ⟩ := hF.exists_isDualCoendAntipode
  obtain ⟨Δ, hΔ⟩ := hF.exists_coendComul
  have he : ∀ X : C, i X ≫ ε = ε_ (ᘁX : C) X := fun X => by simpa using hε.2 X
  refine ⟨TensorCat.exists_twoSidedIntegral_of_isNondegeneratePairing k hθ hF hw.2 hnd hm he,
    fun Λ Λ' hΛ0 hΛ hΛ' => TensorCat.exists_eq_smul_integral_of_isNondegeneratePairing k hθ hF
      hΔ hw.2 hnd hm he hΛ0 hΛ.2 hΛ'.2, fun Λ hΛ0 hΛ => ?_⟩
  obtain ⟨dp, hdp⟩ := hend (Λ ≫ θF ≫ ε)
  obtain ⟨dm, hdm⟩ := hend (Λ ≫ θF' ≫ ε)
  have hp : dp ≠ 0 := fun h => hF.integral_comp_twist_ne_zero hθ hw.2 hnd hγ hm he hΛ.2 hΛ0
    (g := θF ≫ ε) (fun X => (reassoc_of% hθF X) ε |>.trans
      (congrArg (θ.hom.app X ▷ (ᘁX : C) ≫ ·) (he X))) (by rw [hdp, h, zero_smul])
  have hq : dm ≠ 0 := fun h => hF.integral_comp_inv_twist_ne_zero hθ hw.2 hnd hm he hΛ.2 hΛ0
    (g := θF' ≫ ε) (fun X => (reassoc_of% hθF' X) ε |>.trans
      (congrArg (θ.inv.app X ▷ (ᘁX : C) ≫ ·) (he X))) (by rw [hdm, h, zero_smul])
  exact ⟨dp, dm, hdp, hdm, hp, hq, exists_rescale hp hq⟩

/-- The coend with non-degenerate pairing of a ribbon finite tensor category: its Hopf data, its
integral, and the nonzero twist values of the integral. -/
theorem exists_coendIntegralData (hC : TensorCat.IsFiniteTensorCategory k C)
    (h1 : Simple (𝟙_ C)) {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) {F : C}
    {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {w : F ⊗ F ⟶ 𝟙_ C}
    (hF : TensorCat.IsDualCoend (𝟭 C) F i) (hw : TensorCat.IsLeftCoendPairing F i w)
    (hnd : TensorCat.IsNondegeneratePairing w) :
    ∃ (m : F ⊗ F ⟶ F) (hm : TensorCat.IsDualCoendMul (𝟭 C) hF m) (ε : F ⟶ 𝟙_ C)
      (γ θF θF' : F ⟶ F),
      TensorCat.IsCoendCounit (𝟭 C) F i ε ∧ TensorCat.IsCoendAntipode (𝟭 C) hm γ ∧
      (∀ X : C, i X ≫ θF = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X) ∧
      (∀ X : C, i X ≫ θF' = ((θ.inv.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X) ∧
      (∃ Λ : 𝟙_ C ⟶ F, Λ ≠ 0 ∧ TensorCat.IsTwoSidedIntegral m ε Λ) ∧
      (∀ Λ Λ' : 𝟙_ C ⟶ F, Λ ≠ 0 → TensorCat.IsTwoSidedIntegral m ε Λ →
        TensorCat.IsTwoSidedIntegral m ε Λ' → ∃ c : k, Λ' = c • Λ) ∧
      ∀ Λ : 𝟙_ C ⟶ F, Λ ≠ 0 → TensorCat.IsTwoSidedIntegral m ε Λ →
        ∃ dp dm : k, Λ ≫ θF ≫ ε = dp • 𝟙 (𝟙_ C) ∧ Λ ≫ θF' ≫ ε = dm • 𝟙 (𝟙_ C) ∧
          dp ≠ 0 ∧ dm ≠ 0 ∧ ∃ c : k, c ≠ 0 ∧ c * dp * (c * dm) = 1 := by
  obtain ⟨m, hm⟩ := hF.exists_isDualCoendMul
  obtain ⟨ε, hε⟩ := hF.exists_isCoendCounit
  obtain ⟨γ, hγ⟩ := hF.exists_isDualCoendAntipode
  obtain ⟨N, hN, hN'⟩ := hF.exists_twistAuto θ
  exact ⟨m, hm, ε, γ, N.hom, N.inv, hε, hγ.isCoendAntipode hm, hN, hN',
    exists_coendIntegral hC h1 hθ hF hw hnd hm hε hN hN'⟩

omit [IsAlgClosed k] in
open scoped Manifold in
/-- For `δ₊ δ₋ = 1` the normalisation by the two indices of inertia is the one by the
signature. -/
theorem inertia_normalisation_eq_signature {dp dm : k} (h : dp * dm = 1) {n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    (dp ^ ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia)⁻¹ *
        (dm ^ ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia)⁻¹ =
      dp ^ (-L.surgerySignature) := by
  have hp : dp ≠ 0 := left_ne_zero_of_mul_eq_one h
  rw [Knot.IntFramedLink.surgerySignature, Matrix.signature, eq_inv_of_mul_eq_one_right h,
    inv_pow, inv_inv, neg_sub, zpow_sub₀ hp, zpow_natCast, zpow_natCast, div_eq_inv_mul]

end Lyubashenko
