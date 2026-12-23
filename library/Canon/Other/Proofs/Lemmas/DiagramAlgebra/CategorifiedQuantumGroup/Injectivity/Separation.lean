import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Injectivity.TopTest
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Cyclotomic.Separated
import Mathlib.RingTheory.Flat.Basic

/-!
# Cyclotomic quotients separate the layer in bounded degrees

In degrees at most `d` the layer `R(ν) ⊗ R(ν')` lies in a product of finite-dimensional spaces of
its factors. So if the factors are embedded in algebras of all weights of a size, cyclotomic
quotients of high order at two points see all of it.

## Main statements

* `Canon.CategorifiedQuantumGroup.exists_forall_layer_eq_zero`: the separation.
-/

noncomputable section

open TensorProduct

namespace Canon

universe u v

variable {I : Type u} {k : Type v} [Field k] {D : CartanDatum I} {P : KLRParameters D k}

/-- Two maps that are injective on subspaces are injective on their tensor product. -/
lemma eq_zero_of_map_eq_zero {U U' W W' : Type*} [AddCommGroup U] [Module k U] [AddCommGroup U']
    [Module k U'] [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W']
    (f : U →ₗ[k] W) (g : U' →ₗ[k] W') {V : Submodule k U} {V' : Submodule k U'}
    (hf : ∀ x ∈ V, f x = 0 → x = 0) (hg : ∀ y ∈ V', g y = 0 → y = 0) {z : U ⊗[k] U'}
    (hz : z ∈ Submodule.map₂ (TensorProduct.mk k U U') V V')
    (h : TensorProduct.map f g z = 0) : z = 0 := by
  obtain ⟨w, rfl⟩ : z ∈ LinearMap.range (TensorProduct.map V.subtype V'.subtype) := by
    refine Submodule.map₂_le.2 (fun x hx y hy => ?_) hz
    exact ⟨⟨x, hx⟩ ⊗ₜ ⟨y, hy⟩, rfl⟩
  have hf' : Function.Injective (f ∘ₗ V.subtype) :=
    (injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext (hf x x.2 hx)
  have hg' : Function.Injective (g ∘ₗ V'.subtype) :=
    (injective_iff_map_eq_zero _).2 fun y hy => Subtype.ext (hg y y.2 hy)
  have hinj := TensorProduct.map_injective_of_flat_flat _ _ hf' hg'
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp] at h
  rw [(injective_iff_map_eq_zero _).1 hinj w h, map_zero]

namespace CategorifiedQuantumGroup

open KLR

/-- The layer in degrees at most `d` lies in a product of finite-dimensional spaces. -/
lemma exists_layerPiece_le_map₂ (ν ν' : I →₀ ℕ) (d : ℤ) :
    ∃ (V : Submodule k (KLRAlgebra P ν)) (V' : Submodule k (KLRAlgebra P ν')),
      V.FG ∧ V'.FG ∧
        ⨆ e ≤ d, layerPiece P ν ν' e ≤ Submodule.map₂ (TensorProduct.mk k _ _) V V' := by
  obtain ⟨b, hb⟩ := degreePiece_bddBelow P (ν := ν)
  obtain ⟨b', hb'⟩ := degreePiece_bddBelow P (ν := ν')
  refine ⟨⨆ i ∈ Finset.Icc b (d - b'), degreePiece P ν i,
    ⨆ j ∈ Finset.Icc b' (d - b), degreePiece P ν' j,
    Submodule.fg_biSup _ _ fun i _ => degreePiece_fg P i,
    Submodule.fg_biSup _ _ fun j _ => degreePiece_fg P j,
    iSup₂_le fun e he => tensorPiece_le fun i x y hx hy => ?_⟩
  rcases lt_or_ge i b with h | h
  · rw [hb i h, Submodule.mem_bot] at hx
    rw [hx, TensorProduct.zero_tmul]
    exact Submodule.zero_mem _
  rcases lt_or_ge (e - i) b' with h' | h'
  · rw [hb' _ h', Submodule.mem_bot] at hy
    rw [hy, TensorProduct.tmul_zero]
    exact Submodule.zero_mem _
  refine Submodule.apply_mem_map₂ (TensorProduct.mk k _ _) ?_ ?_
  · exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem
      (Finset.mem_Icc.2 ⟨h, by omega⟩) hx)
  · exact Submodule.mem_iSup_of_mem (e - i) (Submodule.mem_iSup_of_mem
      (Finset.mem_Icc.2 ⟨h', by omega⟩) hy)

variable [Fintype I]

/-- Quotients of high order at `c` and at `c'` see the layer in degrees at most `d`. -/
theorem exists_forall_layer_eq_zero (ν ν' : I →₀ ℕ) (d : ℤ) {m m' : ℕ} (c c' : k)
    (θ : KLRAlgebra P ν →ₗ[k] SizeAlgebra P m) (hθ : Function.Injective θ)
    (θ' : KLRAlgebra P ν' →ₗ[k] SizeAlgebra P m') (hθ' : Function.Injective θ') :
    ∃ N : ℕ, ∀ a a' : I → Polynomial k,
      (∀ i, (Polynomial.X - Polynomial.C c) ^ N ∣ a i) →
      (∀ i, (Polynomial.X - Polynomial.C c') ^ N ∣ a' i) →
      ∀ z ∈ ⨆ e ≤ d, layerPiece P ν ν' e,
        TensorProduct.map ((SizeAlgebra.cyclotomicMk P m a).toLinearMap ∘ₗ θ)
          ((SizeAlgebra.cyclotomicMk P m' a').toLinearMap ∘ₗ θ') z = 0 → z = 0 := by
  obtain ⟨V, V', hV, hV', hle⟩ := exists_layerPiece_le_map₂ (P := P) ν ν' d
  have := Module.Finite.iff_fg.2 (hV.map θ)
  have := Module.Finite.iff_fg.2 (hV'.map θ')
  obtain ⟨N, hN⟩ :=
    SizeAlgebra.exists_forall_eq_zero_of_mem_cyclotomicIdeal (P := P) c (V.map θ)
  obtain ⟨N', hN'⟩ :=
    SizeAlgebra.exists_forall_eq_zero_of_mem_cyclotomicIdeal (P := P) c' (V'.map θ')
  refine ⟨max N N', fun a a' ha ha' z hz h => eq_zero_of_map_eq_zero _ _ ?_ ?_ (hle hz) h⟩
  · intro x hx hx0
    refine hθ ((hN a (fun i => (pow_dvd_pow _ (le_max_left N N')).trans (ha i)) _
      (Submodule.mem_map_of_mem hx) ?_).trans (map_zero θ).symm)
    exact Ideal.Quotient.eq_zero_iff_mem.1 hx0
  · intro y hy hy0
    refine hθ' ((hN' a' (fun i => (pow_dvd_pow _ (le_max_right N N')).trans (ha' i)) _
      (Submodule.mem_map_of_mem hy) ?_).trans (map_zero θ').symm)
    exact Ideal.Quotient.eq_zero_iff_mem.1 hy0

end CategorifiedQuantumGroup

end Canon

end
