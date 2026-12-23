/-
Compatible Morita contexts in terms of the two pairings.
-/
import Canon.Lemmas.Morita.Commutator
import Canon.Morita.Compatible
import Canon.Morita.ContextOps

/-!
# Compatible Morita contexts and the two pairings

For a Morita context `f = (M, N, ε, η)` between algebras `A` and `B` and linear forms `l_A`,
`l_B` with `l_B` symmetric, `f` is compatible with the forms exactly when
`l_B (η⁻¹ (m ⊗ n)) = l_A (ε (n ⊗ m))` for all `m`, `n`
(`Morita.Context.isCompatible_iff_pairing`).
-/

universe u

open CategoryTheory MulOpposite

namespace Morita

variable {k : Type u} [CommRing k] {A B : Alg2.{u} k}

namespace Context

open Bimodule

/-- A Morita context whose two pairings have the same values under the forms `l_A` and `l_B` is
compatible with them, if `l_B` is symmetric. -/
theorem isCompatible_of_pairing {f : Context A B} {lA : A.carrier →ₗ[k] k}
    {lB : B.carrier →ₗ[k] k} (hB : ∀ x y, lB (x * y) = lB (y * x))
    (h : ∀ (m : f.M.carrier) (n : f.N.carrier), lB (f.pairB m n) = lA (f.pairA n m)) :
    f.IsCompatible lA lB := fun a _ _ _ hdec _ hb =>
  (Alg2.eq_of_mk_commutator_eq hB hb).trans (f.map_sum_pairB_rsmul h hdec a)

/-- For a Morita context compatible with forms `l_A` and `l_B`, the two pairings have the same
values under the forms: `l_B (η⁻¹ (m ⊗ n)) = l_A (ε (n ⊗ m))`. -/
theorem IsCompatible.pairing {f : Context A B} {lA : A.carrier →ₗ[k] k}
    {lB : B.carrier →ₗ[k] k} (h : f.IsCompatible lA lB) (m : f.M.carrier) (n : f.N.carrier) :
    lB (f.pairB m n) = lA (f.pairA n m) := by
  obtain ⟨r, n', m', hdec⟩ := Tensor.exists_sum_tmul (s := f.N.str) (t := f.M.str)
    (f.counit.inv (1 : A.carrier))
  exact h (f.pairA n m) r n' m' hdec (f.pairB m n) (f.mk_pairB_eq_sum hdec m n)

/-- The form `l_B` of a compatible Morita context is symmetric. -/
theorem IsCompatible.symmetric {f : Context A B} {lA : A.carrier →ₗ[k] k}
    {lB : B.carrier →ₗ[k] k} (h : f.IsCompatible lA lB) (x y : B.carrier) :
    lB (x * y) = lB (y * x) := by
  obtain ⟨r, n, m, hdec⟩ := Tensor.exists_sum_tmul (s := f.N.str) (t := f.M.str)
    (f.counit.inv (1 : A.carrier))
  have h₁ := h 0 r n m hdec (x * y - y * x) (by
    rw [Submodule.Quotient.eq, f.sum_pairB_rsmul_zero n m, sub_zero]
    exact Alg2.mul_sub_mul_mem_commutator x y)
  rw [map_zero, map_sub, sub_eq_zero] at h₁
  exact h₁

/-- A Morita context is compatible with forms `l_A` and `l_B`, with `l_B` symmetric, exactly
when the two pairings have the same values under the forms. -/
theorem isCompatible_iff_pairing {f : Context A B} {lA : A.carrier →ₗ[k] k}
    {lB : B.carrier →ₗ[k] k} (hB : ∀ x y, lB (x * y) = lB (y * x)) :
    f.IsCompatible lA lB ↔ ∀ (m : f.M.carrier) (n : f.N.carrier),
      lB (f.pairB m n) = lA (f.pairA n m) :=
  ⟨fun h => h.pairing, isCompatible_of_pairing hB⟩

/-- The identity Morita context of `A` is compatible with a symmetric form on `A` and itself. -/
theorem isCompatible_refl {l : A.carrier →ₗ[k] k} (hl : ∀ x y, l (x * y) = l (y * x)) :
    (Context.refl A).IsCompatible l l :=
  isCompatible_of_pairing hl fun (m : A.carrier) (n : A.carrier) => hl m n

/-- The inverse of a compatible Morita context is compatible with the two forms exchanged, if
the form on `A` is symmetric. -/
theorem IsCompatible.symm {f : Context A B} {lA : A.carrier →ₗ[k] k} {lB : B.carrier →ₗ[k] k}
    (hA : ∀ x y, lA (x * y) = lA (y * x)) (h : f.IsCompatible lA lB) :
    f.symm.IsCompatible lB lA :=
  isCompatible_of_pairing (f := f.symm) hA fun (n : f.N.carrier) (m : f.M.carrier) =>
    (h.pairing m n).symm

variable {C : Alg2.{u} k}

/-- Two bilinear maps on `(M ⊗ N) × (P ⊗ Q)` that agree on the pairs of pure tensors are
equal. -/
theorem bilin_ext₂₂ {A' B' C' D' E' F' : Alg2.{u} k} {M : A' ⟶ B'} {N : B' ⟶ C'} {P : D' ⟶ E'}
    {Q : E' ⟶ F'} {R : Type*} [AddCommMonoid R] [Module k R]
    {Φ Ψ : (M ≫ N).carrier →ₗ[k] (P ≫ Q).carrier →ₗ[k] R}
    (h : ∀ x y z w, Φ (tmul M.str N.str x y) (tmul P.str Q.str z w) =
      Ψ (tmul M.str N.str x y) (tmul P.str Q.str z w)) : Φ = Ψ := by
  ext x y z w
  exact h x y z w

/-- The composite of two compatible Morita contexts is compatible, if the forms on `B` and `C`
are symmetric. -/
theorem IsCompatible.comp {f : Context A B} {g : Context B C} {lA : A.carrier →ₗ[k] k}
    {lB : B.carrier →ₗ[k] k} {lC : C.carrier →ₗ[k] k} (hB : ∀ x y, lB (x * y) = lB (y * x))
    (hC : ∀ x y, lC (x * y) = lC (y * x)) (hf : f.IsCompatible lA lB)
    (hg : g.IsCompatible lB lC) : (f.comp g).IsCompatible lA lC := by
  have key : (tmul (f.comp g).M.str (f.comp g).N.str).compr₂
        (lC ∘ₗ BimoduleCat.Hom.toLinearMap (f.comp g).unit.inv) =
      ((tmul (f.comp g).N.str (f.comp g).M.str).compr₂
        (lA ∘ₗ BimoduleCat.Hom.toLinearMap (f.comp g).counit.hom)).flip :=
    bilin_ext₂₂ (M := g.M) (N := f.M) (P := f.N) (Q := g.N)
      fun (m' : g.M.carrier) (m : f.M.carrier) (n : f.N.carrier) (n' : g.N.carrier) => by
        have h₁ : (f.comp g).pairB (tmul g.M.str f.M.str m' m) (tmul f.N.str g.N.str n n') =
            g.pairB m' (g.N.str.lsmul (f.pairB m n) n') := compUnitInv_hom_tmul f g m' m n n'
        have h₂ : (f.comp g).pairA (tmul f.N.str g.N.str n n') (tmul g.M.str f.M.str m' m) =
            f.pairA n (f.M.str.lsmul (g.pairA n' m') m) := compCounit_hom_tmul f g n n' m' m
        show lC ((f.comp g).pairB (tmul g.M.str f.M.str m' m) (tmul f.N.str g.N.str n n')) =
          lA ((f.comp g).pairA (tmul f.N.str g.N.str n n') (tmul g.M.str f.M.str m' m))
        rw [h₁, h₂, hg.pairing, g.pairA_lsmul, ← hf.pairing, f.pairB_lsmul, hB]
  exact isCompatible_of_pairing (f := f.comp g) hC
    fun (x : (g.M ≫ f.M).carrier) (y : (f.N ≫ g.N).carrier) => LinearMap.congr_fun₂ key x y

end Context

end Morita
