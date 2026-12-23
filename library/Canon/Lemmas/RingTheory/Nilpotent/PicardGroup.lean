import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.RingTheory.PicardGroup

/-!
# Finite projective modules and the Picard group along a nil quotient

Let `I` be an ideal of nilpotent elements of a commutative ring `A`. A map of finite projective
`A`-modules is bijective when it is so after base change to `A ⧸ I`, every finite projective
`A ⧸ I`-module lifts, and hence base change is a bijection `Pic A → Pic (A ⧸ I)`. For the
nilradical this says that line bundles on `Spec A` and on its reduction agree.

## Main results

* `Module.bijective_of_baseChange_quotient_nil`: bijectivity is detected on the quotient.
* `Module.exists_projective_lift_of_nil`: finite projective modules lift.
* `CommRing.Pic.mapAlgebra_quotient_bijective`: the bijection of Picard groups.
-/

universe u

open TensorProduct

variable {A : Type u} [CommRing A] {I : Ideal A} (hI : I ≤ nilradical A)

include hI

namespace Module

variable {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- An ideal of nilpotent elements lies in the Jacobson radical. -/
theorem le_jacobson_of_le_nilradical : I ≤ Ideal.jacobson (⊥ : Ideal A) :=
  le_trans hI (by rw [nilradical]; exact Ideal.radical_le_jacobson)

/-- A map onto a finite module is surjective if it is so modulo a nil ideal. -/
theorem surjective_of_baseChange_quotient_nil [Module.Finite A N] (g : M →ₗ[A] N)
    (h : Function.Surjective (g.baseChange (A ⧸ I))) : Function.Surjective g := by
  rw [← LinearMap.range_eq_top, eq_top_iff]
  refine Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
    (le_jacobson_of_le_nilradical hI) fun n _ => ?_
  obtain ⟨z, hz⟩ := h ((1 : A ⧸ I) ⊗ₜ n)
  obtain ⟨m, rfl⟩ := TensorProduct.mk_surjective A M (A ⧸ I) Ideal.Quotient.mk_surjective z
  have h₁ := congrArg (TensorProduct.quotTensorEquivQuotSMul N I) hz
  simp only [TensorProduct.mk_apply, LinearMap.baseChange_tmul,
    TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, Submodule.Quotient.eq] at h₁
  rw [show n = g m - (g m - n) by abel]
  exact Submodule.sub_mem _ (Submodule.mem_sup_left ⟨m, rfl⟩) (Submodule.mem_sup_right h₁)

/-- A map of finite projective modules is bijective if it is so modulo a nil ideal. -/
theorem bijective_of_baseChange_quotient_nil [Module.Finite A M] [Module.Finite A N]
    [Module.Projective A N] (g : M →ₗ[A] N) (h : Function.Bijective (g.baseChange (A ⧸ I))) :
    Function.Bijective g := by
  have hs := surjective_of_baseChange_quotient_nil hI g h.2
  obtain ⟨s, hsg⟩ := Module.projective_lifting_property g LinearMap.id hs
  let π : M →ₗ[A] M := LinearMap.id - s ∘ₗ g
  refine ⟨?_, hs⟩
  rw [← LinearMap.ker_eq_bot]
  have hker : LinearMap.ker g = LinearMap.range π := le_antisymm
    (fun x hx => ⟨x, by simp [π, LinearMap.mem_ker.1 hx]⟩)
    (by
      rintro _ ⟨x, rfl⟩
      simp [π, ← LinearMap.comp_apply g s, hsg])
  have hfg : (LinearMap.ker g).FG := by
    rw [hker, LinearMap.range_eq_map]
    exact Module.Finite.fg_top.map π
  refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot I _ hfg ?_
    (le_jacobson_of_le_nilradical hI)
  intro x hx
  have hx0 : g x = 0 := LinearMap.mem_ker.1 hx
  have h1 : (1 : A ⧸ I) ⊗ₜ[A] x = 0 := h.1 (by simp [hx0])
  have h2 := congrArg (TensorProduct.quotTensorEquivQuotSMul M I) h1
  simp only [TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, map_zero,
    Submodule.Quotient.mk_eq_zero] at h2
  have h3 : π x ∈ I • Submodule.map π ⊤ := by
    rw [← Submodule.map_smul'']
    exact Submodule.mem_map_of_mem h2
  rw [hker, LinearMap.range_eq_map]
  simpa [π, hx0] using h3

/-- Finite projective modules that agree modulo a nil ideal are isomorphic. -/
theorem nonempty_linearEquiv_of_baseChange_quotient_nil [Module.Finite A M]
    [Module.Projective A M] [Module.Finite A N] [Module.Projective A N]
    (e : ((A ⧸ I) ⊗[A] M) ≃ₗ[A ⧸ I] ((A ⧸ I) ⊗[A] N)) : Nonempty (M ≃ₗ[A] N) := by
  obtain ⟨g, hg⟩ := Module.projective_lifting_property (TensorProduct.mk A (A ⧸ I) N 1)
    ((e.toLinearMap.restrictScalars A) ∘ₗ TensorProduct.mk A (A ⧸ I) M 1)
    (TensorProduct.mk_surjective A N (A ⧸ I) Ideal.Quotient.mk_surjective)
  have hb : g.baseChange (A ⧸ I) = e.toLinearMap := by
    refine TensorProduct.AlgebraTensorModule.ext fun a m => ?_
    have h1 : (1 : A ⧸ I) ⊗ₜ[A] g m = e ((1 : A ⧸ I) ⊗ₜ[A] m) := LinearMap.congr_fun hg m
    calc g.baseChange (A ⧸ I) (a ⊗ₜ m) = a • ((1 : A ⧸ I) ⊗ₜ[A] g m) := by
          simp [TensorProduct.smul_tmul']
      _ = e (a • ((1 : A ⧸ I) ⊗ₜ[A] m)) := by rw [h1, map_smul]
      _ = e (a ⊗ₜ m) := by simp [TensorProduct.smul_tmul']
  exact ⟨.ofBijective g (bijective_of_baseChange_quotient_nil hI g (hb ▸ e.bijective))⟩

omit M N in
/-- An idempotent matrix over the quotient by a nil ideal lifts to one over the ring. -/
theorem exists_matrix_idempotent_lift_of_nil {n : Type} [Fintype n] [DecidableEq n]
    {e : Matrix n n (A ⧸ I)} (he : IsIdempotentElem e) :
    ∃ e' : Matrix n n A, IsIdempotentElem e' ∧ (Ideal.Quotient.mk I).mapMatrix e' = e := by
  refine exists_isIdempotentElem_eq_of_ker_isNilpotent
    ((Ideal.Quotient.mk I).mapMatrix (m := n)) (fun x hx => ?_) e ?_ he
  · let J : Ideal A := Ideal.span (Set.range fun ij : n × n => x ij.1 ij.2)
    have hJ : J ≤ nilradical A := by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨⟨i, j⟩, rfl⟩
      refine hI (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
      exact congrFun (congrFun (show x.map (Ideal.Quotient.mk I) = 0 from hx) i) j
    obtain ⟨N, hN⟩ := (Ideal.FG.isNilpotent_iff_le_nilradical
      (Submodule.fg_span (Set.finite_range _))).2 hJ
    have hpow : ∀ m i j, (x ^ m) i j ∈ J ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        intro i j
        rw [pow_succ, pow_succ, Matrix.mul_apply]
        exact Submodule.sum_mem _ fun l _ =>
          Ideal.mul_mem_mul (ih i l) (Ideal.subset_span ⟨(l, j), rfl⟩)
    refine ⟨N, Matrix.ext fun i j => ?_⟩
    have h := hpow N i j
    rwa [hN, Ideal.zero_eq_bot, Ideal.mem_bot] at h
  · obtain ⟨x, hx⟩ : ∃ x : Matrix n n A, x.map (Ideal.Quotient.mk I) = e :=
      ⟨fun i j => (Ideal.Quotient.mk_surjective (e i j)).choose,
        Matrix.ext fun i j => (Ideal.Quotient.mk_surjective (e i j)).choose_spec⟩
    exact ⟨x, hx⟩

omit M N in
/-- A finite projective module over the quotient by a nil ideal lifts to a finite projective
module. -/
theorem exists_projective_lift_of_nil (Q : Type u) [AddCommGroup Q] [Module (A ⧸ I) Q]
    [Module.Finite (A ⧸ I) Q] [Module.Projective (A ⧸ I) Q] :
    ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module A P), Module.Finite A P ∧
      Module.Projective A P ∧ Nonempty (((A ⧸ I) ⊗[A] P) ≃ₗ[A ⧸ I] Q) := by
  classical
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective (A ⧸ I) Q
  have he : IsIdempotentElem (LinearMap.toMatrix' (g ∘ₗ f)) := by
    rw [IsIdempotentElem, ← LinearMap.toMatrix'_comp, LinearMap.comp_assoc,
      ← LinearMap.comp_assoc f g f, hfg, LinearMap.id_comp]
  obtain ⟨e', he', hmap⟩ := exists_matrix_idempotent_lift_of_nil hI he
  let E : (Fin n → A) →ₗ[A] (Fin n → A) := Matrix.toLin' e'
  have hE : E ∘ₗ E = E := by rw [← Matrix.toLin'_mul, he'.eq]
  let π : (Fin n → A) →ₗ[A] LinearMap.range E := E.rangeRestrict
  have hπ : π ∘ₗ (LinearMap.range E).subtype = LinearMap.id := by
    refine LinearMap.ext ?_
    rintro ⟨_, x, rfl⟩
    exact Subtype.ext (LinearMap.congr_fun hE x)
  refine ⟨LinearMap.range E, inferInstance, inferInstance,
    Module.Finite.of_surjective π E.surjective_rangeRestrict,
    Module.Projective.of_split (LinearMap.range E).subtype π hπ, ?_⟩
  let Θ : (A ⧸ I) ⊗[A] (Fin n → A) ≃ₗ[A ⧸ I] (Fin n → A ⧸ I) :=
    TensorProduct.piScalarRight A (A ⧸ I) (A ⧸ I) (Fin n)
  have hΘ : Θ.toLinearMap ∘ₗ E.baseChange (A ⧸ I) = (g ∘ₗ f) ∘ₗ Θ.toLinearMap := by
    refine TensorProduct.AlgebraTensorModule.ext fun a x => ?_
    rw [← Matrix.toLin'_toMatrix' (g ∘ₗ f), ← hmap]
    ext i
    simp [Θ, E, Matrix.mulVec, dotProduct, Algebra.smul_def, Finset.mul_sum,
      mul_comm, mul_left_comm]
  let α := f ∘ₗ Θ.toLinearMap ∘ₗ (LinearMap.range E).subtype.baseChange (A ⧸ I)
  let β := π.baseChange (A ⧸ I) ∘ₗ Θ.symm.toLinearMap ∘ₗ g
  refine ⟨.ofLinearMap α β ?_ ?_⟩
  · refine LinearMap.ext fun m => ?_
    have hcomp : (LinearMap.range E).subtype.baseChange (A ⧸ I) ∘ₗ π.baseChange (A ⧸ I) =
        E.baseChange (A ⧸ I) := by rw [← LinearMap.baseChange_comp]; rfl
    have h1 := LinearMap.congr_fun hΘ (Θ.symm (g m))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h1
    have h2 := LinearMap.congr_fun hcomp (Θ.symm (g m))
    simp only [LinearMap.comp_apply] at h2
    have h3 : f (g m) = m := LinearMap.congr_fun hfg m
    simp [α, β, h2, h1, h3]
  · refine LinearMap.ext fun z => ?_
    have h1 := LinearMap.congr_fun hΘ ((LinearMap.range E).subtype.baseChange (A ⧸ I) z)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1
    have hπ' : π.baseChange (A ⧸ I) ∘ₗ E.baseChange (A ⧸ I) ∘ₗ
        (LinearMap.range E).subtype.baseChange (A ⧸ I) = LinearMap.id := by
      rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
      have : π ∘ₗ E ∘ₗ (LinearMap.range E).subtype = LinearMap.id := by
        refine LinearMap.ext ?_
        rintro ⟨_, x, rfl⟩
        exact Subtype.ext (by
          simp [π, ← LinearMap.comp_apply E E, hE])
      rw [this, LinearMap.baseChange_id]
    have h2 := LinearMap.congr_fun hπ' z
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h2
    simp [α, β, ← h1, h2]

end Module

namespace CommRing.Pic

/-- Base change to the quotient by a nil ideal is injective on Picard groups. -/
theorem mapAlgebra_quotient_injective : Function.Injective (mapAlgebra A (A ⧸ I)) := by
  intro M N h
  rw [mapAlgebra_apply, mapAlgebra_apply, mk_eq_mk_iff] at h
  exact ext_iff.2 (Module.nonempty_linearEquiv_of_baseChange_quotient_nil hI h.some)

/-- Base change to the quotient by a nil ideal is surjective on Picard groups. -/
theorem mapAlgebra_quotient_surjective : Function.Surjective (mapAlgebra A (A ⧸ I)) := by
  intro L
  obtain ⟨P, _, _, _, _, ⟨eP⟩⟩ := Module.exists_projective_lift_of_nil hI L.AsModule
  obtain ⟨Q, _, _, _, _, ⟨eQ⟩⟩ := Module.exists_projective_lift_of_nil hI L⁻¹.AsModule
  have h1 : Nonempty ((L.AsModule ⊗[A ⧸ I] L⁻¹.AsModule) ≃ₗ[A ⧸ I] (A ⧸ I)) := by
    rw [← mk_eq_one_iff, mk_tensor, mk_eq_self, mk_eq_self, mul_inv_cancel]
  have e : ((A ⧸ I) ⊗[A] (P ⊗[A] Q)) ≃ₗ[A ⧸ I] ((A ⧸ I) ⊗[A] A) :=
    TensorProduct.AlgebraTensorModule.distribBaseChange A (A ⧸ I) P Q ≪≫ₗ
      TensorProduct.congr eP eQ ≪≫ₗ h1.some ≪≫ₗ
      (TensorProduct.AlgebraTensorModule.rid A (A ⧸ I) (A ⧸ I)).symm
  obtain ⟨e'⟩ := Module.nonempty_linearEquiv_of_baseChange_quotient_nil hI e
  have : Module.Invertible A P := .left e'
  refine ⟨Pic.mk A P, ?_⟩
  rw [mapAlgebra_apply, mk_eq_iff]
  exact ⟨TensorProduct.AlgebraTensorModule.congr (.refl ..) (mk.linearEquiv A P) ≪≫ₗ eP⟩

/-- Line bundles on a scheme and on a nil thickening of it agree in the affine case. -/
theorem mapAlgebra_quotient_bijective : Function.Bijective (mapAlgebra A (A ⧸ I)) :=
  ⟨mapAlgebra_quotient_injective hI, mapAlgebra_quotient_surjective hI⟩

end CommRing.Pic
