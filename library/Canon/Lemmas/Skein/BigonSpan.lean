/-
The span of the parallel arcs in the stated skein algebra of the bigon: the algebra.
-/
import Canon.Lemmas.Skein.BigonCollarEnds
import Canon.Lemmas.Skein.BigonSqueezeLeft
import Canon.Lemmas.Skein.BigonSqueezeRight
import Canon.Lemmas.Skein.StatedAlgebra

/-!
# Parallel arcs span: contraction of two state sums by a counit

Let `ε` be a linear form on the stated skein algebra of the bigon with the values
`ε (α_{η, μ}) = δ_{η, μ}` on the classes of parallel arcs, a counit.  If one element of the
tensor square is both the sum over `ν` of `α_{ηL, ν} ⊗ [Tl ν]` and the sum over `ν` of
`[Tr ν] ⊗ α_{ν, ηR}`, then contracting the first factor by `ε` gives `[Tl ηL]` from the first
sum and a combination of classes of parallel arcs from the second.  For a collared stated tangle
`T` the two sums are the coproduct of `[T]`, computed after squeezing `T` into the right half
and into the left half, and `Tl ηL = T`.

## Main results

* `Skein.Bigon.exists_contractLeft`: the contraction `x ⊗ y ↦ ε x • y` of a tensor square.
* `Skein.Bigon.mk_mem_span_arcs_of_sum_eq`: the class `[Tl ηL]` is a combination of classes of
  parallel arcs.
* `Skein.Bigon.IsCollaredParam.mk_mem_span_arcs`: the class of a collared stated tangle is a
  combination of classes of parallel arcs, given a counit and a coproduct.
* `Skein.Bigon.span_arcs_eq_top_of_counit_of_isCoproduct`: the classes of parallel arcs span the
  stated skein algebra of the bigon, given a counit, a coproduct and the collar normal form.
-/

open scoped Manifold ContDiff TensorProduct
open Set

noncomputable section

namespace Skein

namespace Bigon

/-- The contraction of the first factor of a tensor square by a linear form `ε`: the linear map
with `x ⊗ y ↦ ε x • y`. -/
theorem exists_contractLeft {R : Type*} [CommRing R] {A : Type*} [AddCommGroup A] [Module R A]
    (ε : A →ₗ[R] R) :
    ∃ Λ : (⨂[R] _ : Fin 2, A) →ₗ[R] A, ∀ x y, Λ (PiTensorProduct.tprod R ![x, y]) = ε x • y := by
  let m : MultilinearMap R (fun _ : Fin 2 => A) A :=
    { toFun := fun f => ε (f 0) • f 1
      map_update_add' := fun f i x y => by
        revert i
        refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
        · simp [add_smul]
        · simp [smul_add]
      map_update_smul' := fun f i c x => by
        revert i
        refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
        · simp [mul_smul]
        · simp [smul_comm c] }
  refine ⟨PiTensorProduct.lift m, fun x y => ?_⟩
  rw [PiTensorProduct.lift.tprod]
  rfl

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- **Contraction of two state sums by a counit.**  Let `ε` be a linear form with
`ε (α_{η, μ}) = δ_{η, μ}` on the classes of parallel arcs.  If the sum over `ν` of
`α_{ηL, ν} ⊗ [Tl ν]` equals the sum over `ν` of `[Tr ν] ⊗ α_{ν, ηR}`, then `[Tl ηL]` is a
combination of classes of parallel arcs. -/
theorem mk_mem_span_arcs_of_sum_eq {nL nR : ℕ} (ε : StatedSkein orientation R r →ₗ[R] R)
    (hε : ∀ (n : ℕ) (η μ : Fin n → ℤˣ), ε (arcs R r η μ) = if η = μ then 1 else 0)
    (ηL : Fin nL → ℤˣ) (ηR : Fin nR → ℤˣ)
    (Tl : (Fin nL → ℤˣ) → StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ))
    (Tr : (Fin nR → ℤˣ) → StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ))
    (hsum : ∑ ν : Fin nL → ℤˣ, PiTensorProduct.tprod R
        ![arcs R r ηL ν, StatedSkein.mk orientation R r (Tl ν)] =
      ∑ ν : Fin nR → ℤˣ, PiTensorProduct.tprod R
        ![StatedSkein.mk orientation R r (Tr ν), arcs R r ν ηR]) :
    StatedSkein.mk orientation R r (Tl ηL) ∈ Submodule.span R
      {x : StatedSkein orientation R r | ∃ (n : ℕ) (η μ : Fin n → ℤˣ), x = arcs R r η μ} := by
  classical
  obtain ⟨Λ, hΛ⟩ := exists_contractLeft ε
  have h := congrArg Λ hsum
  simp only [map_sum, hΛ, hε] at h
  rw [Finset.sum_eq_single ηL (fun ν _ hν => by rw [if_neg (Ne.symm hν), zero_smul])
    (fun hne => absurd (Finset.mem_univ _) hne), if_pos rfl, one_smul] at h
  rw [h]
  exact Submodule.sum_mem _ fun ν _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨nR, ν, ηR, rfl⟩)

section Collar

variable {δ : ℝ} {nL nR n m : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {σ : Fin m → Bool → ℤˣ}
  {T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}

/-- **The class of a collared stated tangle is a combination of classes of parallel arcs**,
given a counit and a coproduct: the coproduct of the class is the state sum of the tangle
squeezed into the right half and also the one of the tangle squeezed into the left half, and the
two are contracted by the counit. -/
theorem IsCollaredParam.mk_mem_span_arcs (hcol : IsCollaredParam δ nL nR c a)
    (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (hT : T.1 = (bandSystemSet c a, bandEnds a σ))
    (ε : StatedSkein orientation R r →ₗ[R] R)
    (hε : ∀ (n : ℕ) (η μ : Fin n → ℤˣ), ε (arcs R r η μ) = if η = μ then 1 else 0)
    (Δ : StatedSkein orientation R r →ₐ[R] ⨂[R] _ : Fin 2, StatedSkein orientation R r)
    (hΔ : IsCoproduct R r Δ) :
    StatedSkein.mk orientation R r T ∈ Submodule.span R {x : StatedSkein orientation R r |
      ∃ (n : ℕ) (η μ : Fin n → ℤˣ), x = arcs R r η μ} := by
  choose Tl hTl using hcol.exists_isStdRelabel_left h hT
  choose Tr hTr using hcol.exists_isStdRelabel_right h hT
  have hself : Tl (fun k : Fin nL => leftState T k) = T :=
    (hTl _).unique (hcol.isStdRelabel_left_self (congrArg Prod.fst hT))
  have key := mk_mem_span_arcs_of_sum_eq R r ε hε (fun k : Fin nL => leftState T k)
    (fun k : Fin nR => rightState T k) Tl Tr
    ((hcol.coproduct_eq_sum_left h hT R r Δ hΔ Tl hTl).symm.trans
      (hcol.coproduct_eq_sum_right h hT R r Δ hΔ Tr hTr))
  rwa [hself] at key

end Collar

/-- **The classes of parallel arcs span the stated skein algebra of the bigon**, given a counit,
a coproduct and the collar normal form: if every stated tangle of the bigon is isotopic to a
collared one, `ε` is a linear form with `ε (α_{η, μ}) = δ_{η, μ}` and `Δ` is a coproduct, then
every element is a combination of the classes `α_{η, μ}` of parallel arcs. -/
theorem span_arcs_eq_top_of_counit_of_isCoproduct
    (hCOL : ∀ T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ),
      ∃ (T₁ : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)) (δ : ℝ)
        (nL nR n m : ℕ) (c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
        (a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (σ : Fin m → Bool → ℤˣ),
        T.IsotopicB T₁ ∧
          IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
            (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a ∧
          T₁.1 = (bandSystemSet c a, bandEnds a σ) ∧ IsCollaredParam δ nL nR c a)
    (ε : StatedSkein orientation R r →ₗ[R] R)
    (hε : ∀ (n : ℕ) (η μ : Fin n → ℤˣ), ε (arcs R r η μ) = if η = μ then 1 else 0)
    (Δ : StatedSkein orientation R r →ₐ[R] ⨂[R] _ : Fin 2, StatedSkein orientation R r)
    (hΔ : IsCoproduct R r Δ) :
    Submodule.span R {x : StatedSkein orientation R r |
      ∃ (n : ℕ) (η μ : Fin n → ℤˣ), x = arcs R r η μ} = ⊤ := by
  refine eq_top_iff.2 ?_
  rw [← StatedSkein.span_range_mk orientation R r]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨T, rfl⟩
  obtain ⟨T₁, δ, nL, nR, n, m, c, a, σ, hiso, h, hT₁, hcol⟩ := hCOL T
  rw [SetLike.mem_coe, StatedSkein.mk_eq_of_isotopic hiso]
  exact hcol.mk_mem_span_arcs R r h hT₁ ε hε Δ hΔ

end Bigon

end Skein
