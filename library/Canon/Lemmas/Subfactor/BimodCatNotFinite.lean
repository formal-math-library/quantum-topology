import Canon.Lemmas.Subfactor.BimoduleTensor
import Canon.Subfactor.BimodCat
import Canon.TensorCat.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.Finiteness

/-!
# All bimodules over an algebra do not form a locally finite category

The category `Subfactor.BimodCatB ℂ A` of all bimodules over a non-zero complex algebra `A`
contains the free bimodules of infinite rank, so its spaces of morphisms are not all of finite
dimension (`Subfactor.not_isLocallyFinite_bimodCatB`). In particular it is not a fusion
category: the even part of a subfactor has to be cut down to the bimodules that the larger
algebra generates.
-/

open CategoryTheory TensorProduct MulOpposite ModuleCat

universe u

namespace Subfactor

variable {A : Type u} [Ring A] [Algebra ℂ A]

/-- The algebra `A ⊗ Aᵒᵖ` of a non-zero complex algebra `A` is not zero: the bimodule `A` is a
non-zero module over it. -/
theorem nontrivial_tensor_op [Nontrivial A] : Nontrivial (A ⊗[ℂ] Aᵐᵒᵖ) := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have h1 : ∀ x : (regularBimod ℂ A : ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ)), x = 0 := fun x => by
    calc x = (1 : A ⊗[ℂ] Aᵐᵒᵖ) • x := (one_smul _ x).symm
      _ = (0 : A ⊗[ℂ] Aᵐᵒᵖ) • x := by rw [Subsingleton.elim (1 : A ⊗[ℂ] Aᵐᵒᵖ) 0]
      _ = 0 := zero_smul (A ⊗[ℂ] Aᵐᵒᵖ) x
  exact one_ne_zero ((regularBimod.equiv ℂ A).injective
    ((h1 (regularBimod.equiv ℂ A 1)).trans (map_zero _).symm))

/-- **All bimodules do not form a fusion category.** The category of all bimodules over a
non-zero complex algebra `A` is not locally finite: the bimodule maps from `A ⊗ Aᵒᵖ` to a free
bimodule of countable rank form a space of infinite dimension. -/
theorem not_isLocallyFinite_bimodCatB [Nontrivial A] :
    ¬ TensorCat.IsLocallyFinite ℂ (BimodCatB ℂ A) := by
  intro h
  have hR := nontrivial_tensor_op (A := A)
  let X : BimodCatB ℂ A := ModuleCat.of (A ⊗[ℂ] Aᵐᵒᵖ) (A ⊗[ℂ] Aᵐᵒᵖ)
  let Y : BimodCatB ℂ A := ModuleCat.of (A ⊗[ℂ] Aᵐᵒᵖ) (ℕ →₀ (A ⊗[ℂ] Aᵐᵒᵖ))
  have hfin : Module.Finite ℂ (X ⟶ Y) := h.finite_hom X Y
  -- the inclusions of the coordinates and the coordinate maps
  let f : ℕ → (X ⟶ Y) := fun i =>
    ModuleCat.ofHom (LinearMap.toSpanSingleton (A ⊗[ℂ] Aᵐᵒᵖ) (ℕ →₀ (A ⊗[ℂ] Aᵐᵒᵖ))
      (Finsupp.single i 1))
  let g : ℕ → (Y ⟶ X) := fun j =>
    ModuleCat.ofHom (Finsupp.lapply j : (ℕ →₀ (A ⊗[ℂ] Aᵐᵒᵖ)) →ₗ[A ⊗[ℂ] Aᵐᵒᵖ] A ⊗[ℂ] Aᵐᵒᵖ)
  have hfg : ∀ i j, f i ≫ g j = if i = j then 𝟙 X else 0 := fun i j => by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    have h1 : (Finsupp.lapply j : (ℕ →₀ (A ⊗[ℂ] Aᵐᵒᵖ)) →ₗ[A ⊗[ℂ] Aᵐᵒᵖ] A ⊗[ℂ] Aᵐᵒᵖ)
        (LinearMap.toSpanSingleton (A ⊗[ℂ] Aᵐᵒᵖ) (ℕ →₀ (A ⊗[ℂ] Aᵐᵒᵖ)) (Finsupp.single i 1) x) =
        if i = j then x else 0 := by
      rw [LinearMap.toSpanSingleton_apply, Finsupp.lapply_apply, Finsupp.smul_apply,
        Finsupp.single_apply]
      split_ifs <;> simp
    by_cases hij : i = j
    · rw [if_pos hij]
      rw [if_pos hij] at h1
      exact h1
    · rw [if_neg hij]
      rw [if_neg hij] at h1
      exact h1
  have hX : 𝟙 X ≠ 0 := fun h0 => by
    have h1 := congrArg (fun t : X ⟶ X =>
      (show ModuleCat.of (A ⊗[ℂ] Aᵐᵒᵖ) (A ⊗[ℂ] Aᵐᵒᵖ) ⟶ ModuleCat.of (A ⊗[ℂ] Aᵐᵒᵖ) (A ⊗[ℂ] Aᵐᵒᵖ)
        from t).hom (1 : A ⊗[ℂ] Aᵐᵒᵖ)) h0
    exact one_ne_zero h1
  -- the inclusions of the coordinates are linearly independent
  have hli : LinearIndependent ℂ f := by
    rw [linearIndependent_iff']
    intro s c hc j hj
    have h1 : (∑ i ∈ s, c i • f i) ≫ g j = 0 := by rw [hc, Limits.zero_comp]
    rw [Preadditive.sum_comp, Finset.sum_eq_single j
      (fun i _ hij => by rw [Linear.smul_comp, hfg, if_neg hij, smul_zero])
      (fun hjs => (hjs hj).elim), Linear.smul_comp, hfg, if_pos rfl] at h1
    exact (smul_eq_zero.1 h1).resolve_right hX
  have := hli.finite_of_isNoetherian
  exact not_finite ℕ

end Subfactor
