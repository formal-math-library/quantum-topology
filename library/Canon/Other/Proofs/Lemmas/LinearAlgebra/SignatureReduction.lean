import Mathlib.LinearAlgebra.QuadraticForm.Prod
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.RCLike.Basic

/-!
# Signatures under pullback, products and isotropic reduction

For quadratic forms on finite-dimensional real spaces, the two inertia indices are unchanged by
pullback along a surjection, add on products, and lose the same amount when a form is restricted
to the polar complement of a totally isotropic subspace.
-/

open Module QuadraticMap

namespace QuadraticForm

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

/-- A positive definite subspace stays one after pullback along a surjection, and conversely. -/
theorem sigPos_comp_of_surjective (Q : QuadraticForm ℝ W) (f : V →ₗ[ℝ] W)
    (hf : Function.Surjective f) : sigPos (Q.comp f) = sigPos Q := by
  obtain ⟨g, hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hf)
  have hfg : ∀ x, f (g x) = x := fun x => LinearMap.congr_fun hg x
  apply le_antisymm
  · obtain ⟨P, hr, hP⟩ := exists_finrank_eq_sigPos_and_posDef (Q.comp f)
    have hinj : Function.Injective (f.domRestrict P) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      by_contra hne
      have h := hP x hne
      simp only [restrict_apply, QuadraticMap.comp_apply] at h
      rw [show f x = 0 from hx, map_zero] at h
      exact lt_irrefl _ h
    rw [← hr, ← LinearMap.finrank_range_of_inj hinj]
    apply le_sigPos_of_posDef
    rintro ⟨y, x, rfl⟩ hy
    have hx : x ≠ 0 := by rintro rfl; exact hy (by ext; simp)
    simpa using hP x hx
  · obtain ⟨P, hr, hP⟩ := exists_finrank_eq_sigPos_and_posDef Q
    have hinj : Function.Injective (g.domRestrict P) := fun x y h => by
      ext; simpa [hfg] using congrArg f h
    rw [← hr, ← LinearMap.finrank_range_of_inj hinj]
    apply le_sigPos_of_posDef
    rintro ⟨y, x, rfl⟩ hy
    have hx : x ≠ 0 := by rintro rfl; exact hy (by ext; simp)
    simpa [hfg] using hP x hx

/-- The negative index is unchanged by pullback along a surjection. -/
theorem sigNeg_comp_of_surjective (Q : QuadraticForm ℝ W) (f : V →ₗ[ℝ] W)
    (hf : Function.Surjective f) : sigNeg (Q.comp f) = sigNeg Q := by
  rw [← sigPos_neg, ← sigPos_neg, show -(Q.comp f) = (-Q).comp f by ext; rfl]
  exact sigPos_comp_of_surjective _ f hf

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The product of two subspaces is linearly the subspace product. -/
theorem finrank_submodule_prod (P : Submodule ℝ V) (P' : Submodule ℝ W)
    [FiniteDimensional ℝ P] [FiniteDimensional ℝ P'] :
    finrank ℝ (P.prod P') = finrank ℝ P + finrank ℝ P' := by
  let e : (P × P') ≃ₗ[ℝ] P.prod P' :=
    { toFun := fun x => ⟨(x.1, x.2), x.1.2, x.2.2⟩
      invFun := fun y => (⟨y.1.1, y.2.1⟩, ⟨y.1.2, y.2.2⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [← e.finrank_eq, finrank_prod]

private theorem sigPos_add_le_sigPos_prod (Q : QuadraticForm ℝ V) (Q' : QuadraticForm ℝ W) :
    sigPos Q + sigPos Q' ≤ sigPos (Q.prod Q') := by
  obtain ⟨P, hr, hP⟩ := exists_finrank_eq_sigPos_and_posDef Q
  obtain ⟨P', hr', hP'⟩ := exists_finrank_eq_sigPos_and_posDef Q'
  rw [← hr, ← hr', ← finrank_submodule_prod P P']
  apply le_sigPos_of_posDef
  rintro ⟨⟨x, y⟩, hx, hy⟩ h
  simp only [restrict_apply, QuadraticMap.prod_apply]
  by_cases hx0 : x = 0
  · have hy0 : y ≠ 0 := by rintro rfl; exact h (by simp [hx0])
    simpa [hx0] using hP' ⟨y, hy⟩ (by simpa using hy0)
  · have h1 := hP ⟨x, hx⟩ (by simpa using hx0)
    by_cases hy0 : y = 0
    · simpa [hy0] using h1
    · exact add_pos h1 (hP' ⟨y, hy⟩ (by simpa using hy0))

/-- The inertia indices add on products. -/
theorem sigPos_prod_and_sigNeg_prod (Q : QuadraticForm ℝ V) (Q' : QuadraticForm ℝ W) :
    sigPos (Q.prod Q') = sigPos Q + sigPos Q' ∧ sigNeg (Q.prod Q') = sigNeg Q + sigNeg Q' := by
  have hp := sigPos_add_le_sigPos_prod Q Q'
  have hn := sigPos_add_le_sigPos_prod (-Q) (-Q')
  rw [show (-Q).prod (-Q') = -(Q.prod Q') by ext; simp; ring] at hn
  simp only [sigPos_neg] at hn
  have hr : finrank ℝ Q.radical + finrank ℝ Q'.radical ≤ finrank ℝ (Q.prod Q').radical := by
    rw [← finrank_submodule_prod Q.radical Q'.radical]
    apply Submodule.finrank_mono
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    rw [SetLike.mem_coe, QuadraticMap.mem_radical_iff'] at hx hy
    rw [QuadraticMap.mem_radical_iff']
    refine ⟨by simp [hx.1, hy.1], fun z => ?_⟩
    simp [hx.2, hy.2]
  have h0 := sigPos_add_sigNeg_add_radical (Q := Q.prod Q')
  have h1 := sigPos_add_sigNeg_add_radical (Q := Q)
  have h2 := sigPos_add_sigNeg_add_radical (Q := Q')
  rw [finrank_prod] at h0
  omega

/-- Restricting to the polar complement `S` of a totally isotropic subspace `I` keeps the
difference of the inertia indices. -/
theorem sigPos_sub_sigNeg_restrict (Q : QuadraticForm ℝ V) (I S : Submodule ℝ V)
    (hI : ∀ x ∈ I, Q x = 0) (hS : ∀ v, v ∈ S ↔ ∀ x ∈ I, QuadraticMap.polar Q v x = 0) :
    (sigPos (Q.restrict S) : ℤ) - sigNeg (Q.restrict S) = (sigPos Q : ℤ) - sigNeg Q := by
  have hIS : I ≤ S := fun v hv => (hS v).2 fun x hx => by
    simp [QuadraticMap.polar, hI v hv, hI x hx, hI (v + x) (add_mem hv hx)]
  have hRS : Q.radical ≤ S := fun v hv => (hS v).2 fun x _ => by
    rw [QuadraticMap.mem_radical_iff'] at hv
    simp [QuadraticMap.polar, hv.1, hv.2]
  -- the pairing of `V` with `I`, whose kernel is `S`
  let φ : V →ₗ[ℝ] Dual ℝ I := (LinearMap.lcomp ℝ ℝ I.subtype).comp Q.polarBilin
  have hker : LinearMap.ker φ = S := by
    ext v
    simp [φ, hS, LinearMap.ext_iff]
  have hdim : finrank ℝ (LinearMap.range φ) + finrank ℝ S = finrank ℝ V := by
    rw [← hker]; exact φ.finrank_range_add_finrank_ker
  -- the transposed pairing, whose kernel is the part of `I` in the radical
  let ψ : I →ₗ[ℝ] Dual ℝ V := Q.polarBilin.comp I.subtype
  have hψ : finrank ℝ (LinearMap.range φ) = finrank ℝ (LinearMap.range ψ) := by
    rw [← LinearMap.finrank_range_dualMap_eq_finrank_range φ]
    have h : φ.dualMap.comp (Module.evalEquiv ℝ I).toLinearMap = ψ := by
      ext i v
      simp [φ, ψ, QuadraticMap.polar_comm]
    rw [← h, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]
  have hkerψ : finrank ℝ (I ⊓ Q.radical : Submodule ℝ V) ≤ finrank ℝ (LinearMap.ker ψ) := by
    rw [← Submodule.finrank_map_subtype_eq I (LinearMap.ker ψ)]
    apply Submodule.finrank_mono
    rintro x ⟨hxI, hxr⟩
    rw [SetLike.mem_coe, QuadraticMap.mem_radical_iff'] at hxr
    refine ⟨⟨x, hxI⟩, ?_, rfl⟩
    ext z
    simp [ψ, QuadraticMap.polar, hxr.1, hxr.2]
  have hψdim := ψ.finrank_range_add_finrank_ker
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq I Q.radical
  -- `I + radical` lies in the radical of the restriction
  have hrad : finrank ℝ (I ⊔ Q.radical : Submodule ℝ V) ≤ finrank ℝ (Q.restrict S).radical := by
    have hle : I ⊔ Q.radical ≤ S := sup_le hIS hRS
    rw [← (Submodule.comapSubtypeEquivOfLe hle).finrank_eq]
    apply Submodule.finrank_mono
    intro x hx
    obtain ⟨i, hi, r, hr, hx⟩ := Submodule.mem_sup.1 (Submodule.mem_comap.1 hx)
    simp only [Submodule.subtype_apply] at hx
    rw [QuadraticMap.mem_radical_iff'] at hr
    have hQ : Q (i + r) = 0 := by rw [add_comm, hr.2, hI i hi]
    rw [QuadraticMap.mem_radical_iff']
    refine ⟨by simp [← hx, hQ], fun z => ?_⟩
    have hz := (hS z).1 z.2 i hi
    simp only [QuadraticMap.polar, hI i hi, sub_zero] at hz
    simp only [restrict_apply, Submodule.coe_add, ← hx]
    rw [add_comm i r, add_assoc, hr.2, add_comm]
    linarith
  -- each index drops by at most the codimension of `S`
  have bound : ∀ R : QuadraticForm ℝ V,
      sigPos R + finrank ℝ S ≤ sigPos (R.restrict S) + finrank ℝ V := fun R => by
    obtain ⟨P, hr, hP⟩ := exists_finrank_eq_sigPos_and_posDef R
    have h := Submodule.finrank_sup_add_finrank_inf_eq P S
    have h' := Submodule.finrank_le (P ⊔ S : Submodule ℝ V)
    have h'' : finrank ℝ (P ⊓ S : Submodule ℝ V) ≤ sigPos (R.restrict S) := by
      rw [← (Submodule.comapSubtypeEquivOfLe (inf_le_right : P ⊓ S ≤ S)).finrank_eq]
      apply le_sigPos_of_posDef
      rintro ⟨x, hx⟩ h0
      exact hP ⟨x, hx.1⟩ fun e => h0 (by ext; simpa using congrArg Subtype.val e)
    omega
  have bp := bound Q
  have bn := bound (-Q)
  rw [show (-Q).restrict S = -(Q.restrict S) by ext; rfl] at bn
  simp only [sigPos_neg] at bn
  have h0 := sigPos_add_sigNeg_add_radical (Q := Q)
  have h1 := sigPos_add_sigNeg_add_radical (Q := Q.restrict S)
  omega

end QuadraticForm
