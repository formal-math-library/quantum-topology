import Canon.NumberTheory.ModularForms.ModularGroup
import Mathlib.GroupTheory.Schreier
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Canon.Aliases.AlgebraF

open Matrix UpperHalfPlane ModularGroup OnePoint
open scoped MatrixGroups UpperHalfPlane Modular

noncomputable section

namespace ModularGroup.Sanity

/-- The matrices `S = (0 -1; 1 0)` and `T = (1 1; 0 1)` lie in `SL(2, ℤ)`. -/
theorem S_T_mem_SL2Z :
    ∃ s t : SL(2, ℤ), (s : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, 0] ∧
      (t : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1] :=
  ⟨⟨!![0, -1; 1, 0], by simp [det_fin_two]⟩, ⟨!![1, 1; 0, 1], by simp [det_fin_two]⟩, rfl, rfl⟩

/-- In `PSL(2, ℤ)` the class of `-1` is the identity. -/
theorem psl_mk_neg_one : (QuotientGroup.mk (-1 : SL(2, ℤ)) : PSL(2, ℤ)) = 1 := by
  rw [QuotientGroup.eq_one_iff]
  refine Matrix.SpecialLinearGroup.mem_center_iff.mpr ⟨-1, by norm_num, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The class of `γ ∈ SL(2, ℤ)` in `PSL(2, ℤ)` acts on `ℍ` as `γ` does. -/
theorem psl_mk_smul_eq_smul (γ : SL(2, ℤ)) (z : ℍ) :
    (QuotientGroup.mk γ : PSL(2, ℤ)) • z = γ • z :=
  UpperHalfPlane.psl_mk_smul _ z

/-- The class of `S` acts on `ℍ` by `z ↦ -1 / z`. -/
theorem coe_psl_S_smul (z : ℍ) :
    (((QuotientGroup.mk S : PSL(2, ℤ)) • z : ℍ) : ℂ) = -1 / (z : ℂ) := by
  rw [psl_mk_smul_eq_smul, modular_S_smul, coe_mk, neg_div, one_div, inv_neg]

/-- The class of `T` acts on `ℍ` by `z ↦ z + 1`. -/
theorem coe_psl_T_smul (z : ℍ) :
    (((QuotientGroup.mk T : PSL(2, ℤ)) • z : ℍ) : ℂ) = (z : ℂ) + 1 := by
  rw [psl_mk_smul_eq_smul, modular_T_smul, coe_vadd, Complex.ofReal_one, add_comm]

/-- An element of `SL(2, ℤ)` acts on the cusps `ℙ¹(ℚ)` as its image in `GL(2, ℚ)` does under
Mathlib's action of `GL(2, ℚ)` on `OnePoint ℚ`. -/
theorem sl_smul_eq_mapGL_smul (γ : SL(2, ℤ)) (c : OnePoint ℚ) :
    γ • c = SpecialLinearGroup.mapGL ℚ γ • c :=
  rfl

/-- `S` sends the cusp `∞` to `a / c = 0 / 1 = 0`. -/
theorem S_smul_infty : S • (∞ : OnePoint ℚ) = ((0 : ℚ) : OnePoint ℚ) := by
  rw [sl_smul_eq_mapGL_smul, smul_infty_eq_ite]
  simp [coe_S]

/-- `T` fixes the cusp `∞` (its lower-left entry `c` is `0`). -/
theorem T_smul_infty : T • (∞ : OnePoint ℚ) = ∞ := by
  rw [sl_smul_eq_mapGL_smul, smul_infty_eq_ite]
  simp [coe_T]

/-- `S` sends the cusp `0` to `∞` (the denominator `c z + d` vanishes). -/
theorem S_smul_zero : S • ((0 : ℚ) : OnePoint ℚ) = ∞ := by
  rw [sl_smul_eq_mapGL_smul, smul_some_eq_ite]
  simp [coe_S]

/-- `T` sends the cusp `q ∈ ℚ` to `q + 1`. -/
theorem T_smul_coe (q : ℚ) : T • (q : OnePoint ℚ) = ((q + 1 : ℚ) : OnePoint ℚ) := by
  rw [sl_smul_eq_mapGL_smul, smul_some_eq_ite]
  simp [coe_T]

/-- The open standard domain `𝒟ᵒ = {|z| > 1, |Re z| < 1/2}` is a fundamental domain for
`SL(2, ℤ)` (although `-1` acts trivially). -/
theorem isFundamentalDomain_fdo : IsFundamentalDomain SL(2, ℤ) 𝒟ᵒ where
  isOpen := isOpen_fdo
  eq_of_smul_eq := by
    rintro z hz _ hw g rfl
    exact eq_smul_self_of_mem_fdo_mem_fdo hz hw
  exists_smul_mem_closure z := by
    obtain ⟨g, hg⟩ := exists_smul_mem_fd z
    exact ⟨g, fd_eq_closure_fdo ▸ hg⟩

/-- The closed standard domain `𝒟` is not a fundamental domain for `SL(2, ℤ)`: `T` identifies
`-1/2 + 2i` with `1/2 + 2i`, both in `𝒟`. -/
theorem not_isFundamentalDomain_fd : ¬ IsFundamentalDomain SL(2, ℤ) 𝒟 := by
  intro h
  let z : ℍ := ⟨⟨-1 / 2, 2⟩, by norm_num⟩
  have hz : z ∈ 𝒟 := by
    constructor <;> norm_num [z, Complex.normSq_apply, abs_le]
  have hTz : T • z ∈ 𝒟 := by
    constructor
    · rw [Complex.normSq_apply, ← UpperHalfPlane.re, ← UpperHalfPlane.im, re_T_smul, im_T_smul]
      norm_num [z]
    · rw [re_T_smul]
      norm_num [z]
  have := congrArg UpperHalfPlane.re (h.eq_of_smul_eq z hz _ hTz T rfl)
  rw [re_T_smul] at this
  linarith

/-- Openness is part of the notion: `𝒟ᵒ ∪ {i}` has no two distinct `SL(2, ℤ)`-equivalent points
and its closure meets every orbit, but it is not open, so it is not a fundamental domain. -/
theorem not_isFundamentalDomain_insert_I : ¬ IsFundamentalDomain SL(2, ℤ) (insert I 𝒟ᵒ) := by
  intro h
  have hsub : insert I 𝒟ᵒ ⊆ interior 𝒟 :=
    h.isOpen.subset_interior_iff.mpr (Set.insert_subset I_mem_fd fdo_subset_fd)
  rw [← fdo_eq_interior_fd] at hsub
  have := (hsub (Set.mem_insert _ _)).1
  norm_num at this

lemma eq_one_of_mem_bot (x : ((⊥ : Subgroup SL(2, ℤ)) : Set SL(2, ℤ))) : (x : SL(2, ℤ)) = 1 :=
  Subgroup.mem_bot.mp x.2

/-- For `G = SL(2, ℤ)` with the representatives `R = {1}`, the generator `s(1)` is `S`. -/
theorem cosetGenS_top_bot (r : ((⊥ : Subgroup SL(2, ℤ)) : Set SL(2, ℤ))) :
    (cosetGenS Subgroup.isComplement'_top_bot r : SL(2, ℤ)) = S := by
  simp [cosetGenS, eq_one_of_mem_bot]

/-- For `G = SL(2, ℤ)` with the representatives `R = {1}`, the generator `t(1)` is `T`. -/
theorem cosetGenT_top_bot (r : ((⊥ : Subgroup SL(2, ℤ)) : Set SL(2, ℤ))) :
    (cosetGenT Subgroup.isComplement'_top_bot r : SL(2, ℤ)) = T := by
  simp [cosetGenT, eq_one_of_mem_bot]

/-- Stein, Proposition 1.17: if `1 ∈ R`, then `s(R) ∪ t(R)` generates `G`. -/
theorem closure_cosetGenerators {G : Subgroup SL(2, ℤ)} {R : Set SL(2, ℤ)}
    (hR : Subgroup.IsComplement (G : Set SL(2, ℤ)) R) (hR1 : (1 : SL(2, ℤ)) ∈ R) :
    Subgroup.closure (cosetGenerators hR) = ⊤ := by
  rw [eq_top_iff, ← Subgroup.closure_mul_image_eq_top hR hR1 SpecialLinearGroup.SL2Z_generators]
  refine Subgroup.closure_mono ?_
  rintro _ ⟨_, ⟨r, hr, s, hs, rfl⟩, rfl⟩
  rcases hs with rfl | hs
  · exact Or.inl ⟨⟨r, hr⟩, rfl⟩
  · obtain rfl := Set.mem_singleton_iff.mp hs
    exact Or.inr ⟨⟨r, hr⟩, rfl⟩

end ModularGroup.Sanity

namespace AliasAgreement.AlgebraF
open TensorProduct Matrix

/-- Agreement with Mathlib, restated from `Canon/Aliases`.
Node: nt-def-modular-group. -/
theorem modularGroup_agreement (A : Matrix (Fin 2) (Fin 2) ℤ) :
    ((∃ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ, (γ : Matrix (Fin 2) (Fin 2) ℤ) = A) ↔
      A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1) ∧
    ((ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, 0] ∧
      (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1]) ∧
    Subgroup.closure {ModularGroup.S, ModularGroup.T} = ⊤ ∧
    (∀ z : UpperHalfPlane, ((ModularGroup.S • z : UpperHalfPlane) : ℂ) = -(z : ℂ)⁻¹ ∧
      ((ModularGroup.T • z : UpperHalfPlane) : ℂ) = z + 1) := by
  first
  | exact Aliases.AlgebraF.modularGroup_agreement
      (A := A)
  | exact Aliases.AlgebraF.modularGroup_agreement
      (A := A) ..
  | (apply Aliases.AlgebraF.modularGroup_agreement <;> assumption)

end AliasAgreement.AlgebraF
