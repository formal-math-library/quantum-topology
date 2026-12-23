import Canon.Lemmas.SharedLemmas.Switch.TrigonometricRMatrix.Regrading
import Canon.Lemmas.SharedLemmas.Switch.TrigonometricRMatrix.Standard
import Canon.Lemmas.SharedLemmas.Switch.TrigonometricRMatrix.Triples
import Canon.Lemmas.Lie.TrigonometricRMatrix.CartanPartExists
import Canon.Lemmas.Lie.TrigonometricRMatrix.LoopCartan
import Canon.Lemmas.Lie.TrigonometricRMatrix.Rescale

/-!
# The triple of a family of operators

Constant automorphisms move a family on the eigenspaces of an automorphism of finite order to one
framed by the given Cartan subalgebra, with standard levels and normalised partners of the labels.
This family is the one of a triple up to the degrees, so the tensors are equivalent.

## Main results

* `SharedLemmas.Trigonometric.exists_isNormalisedRootVectors`: normalised root vectors.
* `SharedLemmas.Trigonometric.exists_isHolomorphicallyEquivalent_trigonometricRMatrix`: the triple.
-/

noncomputable section

open Module LieModule TensorProduct LieAlgebra LieAlgebra.BelavinDrinfeld LieAlgebra.IsKilling

namespace SharedLemmas.Trigonometric

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]
  {B : LinearMap.BilinForm ℂ g} {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra]

/-- Normalised root vectors exist for every invariant nondegenerate form. -/
theorem exists_isNormalisedRootVectors (hB : B.Nondegenerate) (hs : B.IsSymm)
    (hinv : B.lieInvariant g) : ∃ e : Dual ℂ H → g, IsNormalisedRootVectors B H e := by
  choose f hf using fun z : ℂ ↦ IsAlgClosed.exists_pow_nat_eq z two_pos
  choose y hy hy0 using fun μ : Dual ℂ H ↦
      show ∃ y ∈ rootSpace H μ, ∀ z ∈ rootSpace H μ, z ≠ 0 → y ≠ 0 by
    by_cases h : ∃ z ∈ rootSpace H μ, z ≠ 0
    · obtain ⟨y, hy, hy0⟩ := h
      exact ⟨y, hy, fun _ _ _ ↦ hy0⟩
    · exact ⟨0, zero_mem _, fun z hz hz0 ↦ absurd ⟨z, hz, hz0⟩ h⟩
  refine ⟨fun μ ↦ f (B (y μ) (y (-μ)))⁻¹ • y μ, fun k ↦ ⟨Submodule.smul_mem _ _ (hy _), ?_⟩⟩
  set μ := (rootSystem H).root k
  have hne : B (y μ) (y (-μ)) ≠ 0 := by
    obtain ⟨c, hc, hBκ⟩ := IsSimple.exists_eq_mul_killingForm hB hinv
    obtain ⟨z, hz, hz0⟩ := k.1.exists_ne_zero
    obtain ⟨w, hw, hyw⟩ := exists_mem_rootSpace_neg_killingForm_eq_one (hy μ) (hy0 μ z hz hz0)
    obtain ⟨s, rfl⟩ := exists_smul_eq_of_mem_rootSpace (α := -k.1)
      (Weight.isNonZero_neg.2 (H.isNonZero_coe_root k)) (hy (-μ))
      (hy0 (-μ) w hw (by rintro rfl; simp at hyw)) hw
    rw [hBκ]
    exact mul_ne_zero hc fun h ↦ by simp [h] at hyw
  beta_reduce
  rw [neg_neg, hs.eq (y (-μ)), map_smul, map_smul, LinearMap.smul_apply, smul_smul, ← pow_two, hf,
    smul_eq_mul, inv_mul_cancel₀ hne]

variable {b : (rootSystem H).Base} {θ : H.root} {E E' : Option b.support → g}

/-- The tensor of a family on the eigenspaces of an automorphism of finite order on an entire path
from the identity is equivalent to the tensor of a triple. -/
theorem exists_isHolomorphicallyEquivalent_trigonometricRMatrix (hB : B.Nondegenerate)
    (hs : B.IsSymm) (hinv : B.lieInvariant g) (hθ : ∀ β : H.root, b.height β ≤ b.height θ)
    (hEF : ∀ o, E o ∈ rootSpace H (extendedSimpleRoot b θ hθ o) ∧
      E' o ∈ rootSpace H (-extendedSimpleRoot b θ hθ o) ∧ B (E o) (E' o) = 1)
    {N : ℕ} {V : ℤ → Submodule ℂ g} {F : ℤ → Module.End ℂ g}
    (hF : IsLoopCayley (killingForm ℂ g) N V F) (A : ℂ → g ≃ₗ⁅ℂ⁆ g) (hA0 : ∀ x, A 0 x = x)
    (hAd : ∀ (x : g) (ξ : Dual ℂ g), Differentiable ℂ fun u ↦ ξ (A u x))
    (hAN : (A 1 : g →ₗ[ℂ] g) ^ N = 1) (hfix : ∀ x, A 1 x = x ↔ x ∈ V 0) {r : ℂ → g ⊗[ℂ] g}
    (hr : ∀ u, (killingForm ℂ g).tensorOperator (TensorProduct.comm ℂ g g (r u)) =
      loopKernel N V F u) :
    ∃ (T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ)) (e : Dual ℂ H → g)
      (ϑ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source ≃ₗ⁅ℂ⁆
        rootSubalgebra (extendedSimpleRoot b θ hθ) T.target) (r₀ : H ⊗[ℂ] H),
      IsNormalisedRootVectors B H e ∧ IsTripleIsomorphism T E E' ϑ ∧
        IsCompatibleCartanPart T r₀ ∧
        IsHolomorphicallyEquivalent r (trigonometricRMatrix T e ϑ r₀) := by
  obtain ⟨c, hc, hBκ⟩ := IsSimple.exists_eq_mul_killingForm hB hinv
  -- the frame, the levels, the triple and the rescaling
  obtain ⟨φ₁, hH⟩ := hF.exists_framed A hA0 hAd hF.grading.ne_zero hAN hfix H
  have hF₁ := hF.map φ₁ (killingForm_of_equiv_apply φ₁)
  obtain ⟨deg, q, hL⟩ := hH.exists_isLevelFrame hF₁ b
  obtain ⟨φ₂, deg', hL₂⟩ := hL.exists_standard hF₁ hθ
  have hF₂ := hF₁.map φ₂ (killingForm_of_equiv_apply φ₂)
  obtain ⟨T, s, hT, hout⟩ := hL₂.exists_triple hθ hEF hF₂ hB hinv
  obtain ⟨φ₃, f, hfixH, hf, hfs⟩ := exists_rescale hθ T s fun γ ↦ (hT γ).1
  have hF₃ := hF₂.map φ₃ (killingForm_of_equiv_apply φ₃)
  have hL₃ := hL₂.map hfixH
  set V₃ := mapGrading φ₃ (mapGrading φ₂ (mapGrading φ₁ V)) with hV₃
  set F₃ := conjFamily φ₃ (conjFamily φ₂ (conjFamily φ₁ F)) with hF₃'
  have hE : ∀ o, φ₃ (E o) = f o • E o := fun o ↦ (hf o).2 _ (hEF o).1
  have hpair : ∀ γ : T.source,
      IsLoopPair V₃ F₃ (labelDegree b θ N deg' γ) (E γ) (E (T.map γ)) := fun γ ↦ by
    have h := ((hT γ).2.2.1.map (φ := φ₃)).smul (f γ)⁻¹
    rwa [map_smul, hE, hE, smul_smul, smul_smul, smul_smul, mul_assoc, mul_comm (s γ), hfs,
      inv_mul_cancel₀ (hf γ).1, one_smul, one_smul] at h
  have hzero : ∀ o ∉ T.source, IsLoopPair V₃ F₃ (labelDegree b θ N deg' o) (E o) 0 := fun o ho ↦ by
    have h := ((hout o ho).map (φ := φ₃)).smul (f o)⁻¹
    rwa [map_zero, smul_zero, hE, smul_smul, inv_mul_cancel₀ (hf o).1, one_smul] at h
  -- the Cartan part
  have hdual : ∀ {μ : Dual ℂ H} {t : H}, (∀ h : H, B (t : g) (h : g) = μ h) →
      (t : g) = c⁻¹ • ((cartanEquivDual H).symm μ : g) := fun {μ t} ht ↦ by
    rw [← SetLike.val_smul, ← map_smul]
    exact congrArg Subtype.val ((cartanEquivDual H).eq_symm_apply.2 (LinearMap.ext fun h ↦ by
      rw [LinearMap.smul_apply, ← ht h, hBκ, smul_eq_mul, inv_mul_cancel_left₀ hc]
      rfl))
  let f₀ : H →ₗ[ℂ] H := ((1 - F₃ 0) ∘ₗ H.toSubmodule.subtype).codRestrict H.toSubmodule
    fun t ↦ sub_mem t.2 (hL₃.map_cartan hF₃ t)
  have hf₀ : ∀ t : H, (f₀ t : g) = t - F₃ 0 t := fun t ↦ rfl
  obtain ⟨r₀, hr₀, hop⟩ := exists_isCompatibleCartanPart_cartanOperator_eq hB hs hinv T f₀
    (fun x y ↦ by
      have h := hF₃.form_map (n := 0) (hL₃.framed.le_zero x.2)
        (by rw [neg_zero]; exact hL₃.framed.le_zero y.2)
      rw [neg_zero] at h
      simp only [hf₀, hBκ, map_sub, LinearMap.sub_apply]
      linear_combination -c * h)
    (fun γ t t' ht ht' ↦ by
      have h := (((hT γ).2.2.2.map (φ := φ₃)).smul c⁻¹).2
      rw [hfixH, hfixH, ← hdual ht, ← hdual ht'] at h
      refine Subtype.ext ((hf₀ _).trans ?_)
      rw [AddSubgroupClass.coe_sub, h, sub_sub_cancel_left]
      rfl)
  obtain ⟨e, he⟩ := exists_isNormalisedRootVectors (H := H) hB hs hinv
  obtain ⟨ϑ, hϑ, -⟩ := existsUnique_isTripleIsomorphism hθ hEF hB hs hinv T
  refine ⟨T, e, ϑ, r₀, he, hϑ, hr₀, ?_⟩
  -- the equivalence
  obtain ⟨a, ha⟩ := exists_regrading hθ he hEF hϑ hs hinv hL₃ hF₃ hpair hzero hB
    (fun γ ↦ (hT γ).2.1) hop hr₀
  let σ : g ≃ₗ⁅ℂ⁆ g := (φ₁.trans φ₂).trans φ₃
  refine isHolomorphicallyEquivalent_of_regrading hF
    (isLoopCayley_tripleOperator hθ he hEF hϑ hB hs hinv hr₀) hB hinv hr
    (tensorOperator_trigonometricRMatrix hθ he hEF hϑ hB hs hinv hr₀) σ (a := σ.symm a)
    (S := {x | ∃ χ : Weight ℂ H g, σ x ∈ rootSpace H χ}) ?_ fun x ⟨χ, hx⟩ ↦ ?_
  · refine eq_top_iff.2 fun x _ ↦ ?_
    have hx : σ x ∈ ⨆ χ : Weight ℂ H g, (rootSpace H χ).toSubmodule := by
      rw [← LieSubmodule.iSup_toSubmodule, iSup_genWeightSpace_eq_top']; trivial
    rw [← σ.symm_apply_apply x]
    generalize σ x = y at hx ⊢
    induction hx using Submodule.iSup_induction' with
    | zero => rw [map_zero]; exact zero_mem _
    | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
    | mem χ z hz => exact Submodule.subset_span ⟨χ, by rwa [σ.apply_symm_apply]⟩
  · obtain ⟨n, m, hV, hW, hax, hk⟩ := ha χ _ hx
    have hσ : ∀ n, F₃ n (σ x) = σ (F n x) := fun n ↦ by simp [F₃, conjFamily_apply, σ]
    simp only [hσ] at hk
    have hlie : ∀ {y : g} {d : ℂ}, ⁅a, σ y⁆ = d • σ y → ⁅σ.symm a, y⁆ = d • y := fun h ↦
      σ.toLinearEquiv.injective (show σ _ = σ _ by
        rw [LieEquiv.map_lie, σ.apply_symm_apply, h, map_smul])
    exact ⟨n, m, by simpa [V₃, mem_mapGrading, σ] using hV, hW, hlie hax,
      fun k ↦ ⟨(hk k).1, hlie (hk k).2⟩⟩

end SharedLemmas.Trigonometric

end
