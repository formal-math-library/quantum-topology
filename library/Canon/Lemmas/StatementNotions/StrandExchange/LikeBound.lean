/-
A bound for the antisymmetric part under the exchange of two like parallels: the linear algebra.
-/
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Two like parallels: the linear algebra

Let `V` be the homology of a cable with two like parallels, `s` their exchange and `x`, `x'` the
dots on them.  A saddle `β` with a half twist joins the two parallels and does not see the exchange.
Its kernel lies in the image of a flat saddle `e` from the homology `U` of the other strands and a
trivial knot, which carries the dot `y` of this knot to a multiple of `x`.  Then the part of `V` on
which `s` is `-1` is no bigger than the cokernel of `y`.

## Main results

* `StatementNotions.finrank_eigenspace_le_of_saddles`: the bound.
-/

open Module

namespace StatementNotions

variable {k V V₁ U : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup V₁] [Module k V₁] [AddCommGroup U] [Module k U] [FiniteDimensional k U]

omit [FiniteDimensional k V] in
variable (k) in
/-- A vector that is its own negative is zero. -/
theorem eq_zero_of_neg_eq [NeZero (2 : k)] {v : V} (h : -v = v) : v = 0 := by
  rw [neg_eq_iff_add_eq_zero, ← two_smul k] at h
  exact (smul_eq_zero_iff_right two_ne_zero).1 h

omit [FiniteDimensional k U] in
/-- The dimension of a subspace is that of its image and its part in the kernel. -/
theorem finrank_map_add_finrank_inf_ker (f : V →ₗ[k] U) (W : Submodule k V) :
    finrank k (W.map f) + finrank k (W ⊓ LinearMap.ker f : Submodule k V) = finrank k W := by
  have h := (f.domRestrict W).finrank_range_add_finrank_ker
  rwa [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq,
    Submodule.map_comap_subtype] at h

/-- **The antisymmetric part is no bigger than the cokernel of the dot.** -/
theorem finrank_eigenspace_le_of_saddles [NeZero (2 : k)] {s x x' : End k V} {β : V →ₗ[k] V₁}
    {e : U →ₗ[k] V} {y : End k U} {c : k} (hs : ∀ v, s (s v) = v) (hx : ∀ v, x (x v) = 0)
    (hsx : ∀ v, s (x v) = x' (s v)) (hadd : ∀ v, s (x v + x' v) = x v + x' v)
    (hβ : ∀ v, β (s v) = β v) (hβe : LinearMap.ker β ≤ LinearMap.range e) (hc : c ≠ 0)
    (he : ∀ u, x (e u) = c • e (y u)) :
    finrank k (End.eigenspace s (-1)) ≤ finrank k (U ⧸ LinearMap.range y) := by
  set N := End.eigenspace s (-1)
  set W := LinearMap.range e with hW
  have hN : ∀ v ∈ N, s v = -v := fun v hv => by simpa using End.mem_eigenspace_iff.1 hv
  have hxN : ∀ v ∈ N, s (x v) = x v := fun v hv => by
    have h₁ : s (x' v) = -x v := by
      rw [← hs v, ← hsx, hs, hs, hN v hv, map_neg]
    have h₂ := hadd v
    rw [map_add, h₁, hsx, hN v hv, map_neg, ← neg_add] at h₂
    rw [hsx, hN v hv, map_neg, neg_eq_iff_add_eq_zero, add_comm]
    exact eq_zero_of_neg_eq k (by rw [add_comm, h₂, add_comm])
  have hNW : N ≤ W := fun v hv => hβe (by
    have h := hβ v
    rw [hN v hv, map_neg] at h
    exact eq_zero_of_neg_eq k h)
  have hxW : ∀ v ∈ W, x v ∈ W := by
    rintro _ ⟨u, rfl⟩
    exact ⟨c • y u, by rw [map_smul, he]⟩
  -- the antisymmetric part and the kernel of the dot
  have h₁ : finrank k N ≤ finrank k (W ⊓ LinearMap.ker x : Submodule k V) := by
    have hd : Disjoint (N.map x) (N ⊓ LinearMap.ker x) := by
      rw [Submodule.disjoint_def]
      rintro _ ⟨v, hv, rfl⟩ ⟨hv', -⟩
      have h := hN _ hv'
      rw [hxN v hv] at h
      exact eq_zero_of_neg_eq k h.symm
    rw [← finrank_map_add_finrank_inf_ker x N, ← Submodule.finrank_sup_add_finrank_inf_eq,
      hd.eq_bot, finrank_bot, add_zero]
    refine Submodule.finrank_mono (sup_le ?_ (inf_le_inf_right _ hNW))
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨hxW v (hNW hv), hx v⟩
  -- the kernel and the cokernel of the dot
  refine h₁.trans ?_
  have h₂ := finrank_map_add_finrank_inf_ker x W
  have h₃ := finrank_map_add_finrank_inf_ker (W.map x).mkQ W
  rw [Submodule.ker_mkQ, inf_eq_right.2 (Submodule.map_le_iff_le_comap.2 hxW)] at h₃
  have hy : LinearMap.range y ≤ LinearMap.ker ((W.map x).mkQ ∘ₗ e) := by
    rintro _ ⟨u, rfl⟩
    refine (Submodule.Quotient.mk_eq_zero _).2 ⟨c⁻¹ • e u, W.smul_mem _ ⟨u, rfl⟩, ?_⟩
    rw [map_smul, he, inv_smul_smul₀ hc]
  have h₄ := ((LinearMap.range y).liftQ _ hy).finrank_range_le
  rw [Submodule.range_liftQ, LinearMap.range_comp, ← hW] at h₄
  omega

end StatementNotions
