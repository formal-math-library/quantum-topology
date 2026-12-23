/-
BV subbundles and products of odd symplectic graded vector spaces.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.Bases

/-!
# BV subbundles and products

A BV subbundle is the reduction of a coisotropic subbundle.  In the linear case every inclusion
that restricts the odd symplectic form is one.

## Main definitions

* `BVBFV.IsBVSubbundle b b' Φ`: the inclusion `Φ` of a BV subbundle.
* `BVBFV.IsSymplecticProduct b U C`: the product of two subspaces.
* `BVBFV.IsAcyclic d C`: a subcomplex without cohomology.

## Main results

* `BVBFV.isBVSubbundle_of_apply_eq`: inclusions that restrict the form.
-/

open Module

namespace BVBFV

variable {V V' : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  [∀ g, AddCommGroup (V' g)] [∀ g, Module ℝ (V' g)]

/-- The linear maps `Φ` make the odd symplectic space `(V', b')` a **BV subbundle** of `(V, b)`:
the form `b'` is the restriction of `b`, and `V'` is the reduction of a coisotropic subspace `Z`
of `V`, that is, `Z` is the sum of `V'` and of the vectors orthogonal to `Z`.

See more: cmr-perturbative-quantum-gauge p.27
See more: cmr-perturbative-quantum-gauge p.28
Convention: the linear case; the bundles over the space of boundary fields are products, and `Φ` is the same on all fibres. -/
def IsBVSubbundle (b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ) (b' : ∀ g h, V' g →ₗ[ℝ] V' h →ₗ[ℝ] ℝ)
    (Φ : ∀ g, V' g →ₗ[ℝ] V g) : Prop :=
  (∀ g h x y, b g h (Φ g x) (Φ h y) = b' g h x y) ∧
    ∃ Z : ∀ g, Submodule ℝ (V g), ∀ g, Z g = LinearMap.range (Φ g) ⊔ orthogonal b Z g

/-- The odd symplectic space `(V, b)` is the **product** of its subspaces `U` and `C`.

See more: cmr-perturbative-quantum-gauge p.15 -/
def IsSymplecticProduct (b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ) (U C : ∀ g, Submodule ℝ (V g)) : Prop :=
  (∀ g, IsCompl (U g) (C g)) ∧ ∀ g h, ∀ u ∈ U g, ∀ c ∈ C h, b g h u c = 0

/-- The graded subspace `C` is an **acyclic** subcomplex for the differential `d`.

See more: standard textbooks -/
def IsAcyclic (d : ∀ g, V g →ₗ[ℝ] V (g - 1)) (C : ∀ g, Submodule ℝ (V g)) : Prop :=
  (∀ g, ∀ c ∈ C g, d g c ∈ C (g - 1)) ∧
    ∀ g, ∀ c ∈ C (g - 1), d (g - 1) c = 0 → ∃ e ∈ C g, d g e = c

variable {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {b' : ∀ g h, V' g →ₗ[ℝ] V' h →ₗ[ℝ] ℝ}
  {Φ : ∀ g, V' g →ₗ[ℝ] V g}

/-- **Inclusions that restrict the odd symplectic form are BV subbundles**: the coisotropic subspace
is everything in degrees `g ≥ 0` and the image in the others. -/
theorem isBVSubbundle_of_apply_eq (hb : IsOddSymplectic b) {π : ∀ g, V g →ₗ[ℝ] V' g}
    (hΦ : ∀ g h x y, b g h (Φ g x) (Φ h y) = b' g h x y)
    (hπ : ∀ g h x v, b g h (Φ g x) v = b' g h x (π h v)) : IsBVSubbundle b b' Φ := by
  refine ⟨hΦ, fun g => if 0 ≤ g then ⊤ else LinearMap.range (Φ g), fun g => ?_⟩
  beta_reduce
  by_cases hg : 0 ≤ g
  · rw [if_pos hg, eq_comm, eq_top_iff]
    intro v _
    refine Submodule.mem_sup.2 ⟨Φ g (π g v), ⟨_, rfl⟩, v - Φ g (π g v),
      mem_orthogonal_iff.2 fun h z hz => ?_, by simp⟩
    by_cases hh : g + h = -1
    · obtain ⟨x, rfl⟩ : z ∈ LinearMap.range (Φ h) := by
        simpa only [if_neg (show ¬ 0 ≤ h by omega)] using hz
      rw [hb.2.2.2.1, map_sub, hπ, hΦ, sub_self]
    · rw [hb.2.2.1 g h hh]
      rfl
  · rw [if_neg hg, eq_comm, sup_eq_left]
    intro v hv
    have h0 : v = 0 := hb.2.2.2.2 g v fun h w => by
      by_cases hh : g + h = -1
      · exact mem_orthogonal_iff.1 hv h w
          (by simp only [if_pos (show 0 ≤ h by omega), Submodule.mem_top])
      · rw [hb.2.2.1 g h hh]
        rfl
    exact h0 ▸ zero_mem _

end BVBFV
