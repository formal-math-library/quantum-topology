/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.StrongTrivialisation

/-!
# Restriction of functions to the slice of a section

An equivariant regular map `γ` to `G` retracts the regular functions onto the `G`-invariant ones:
`a ↦ (z ↦ a ((γ z)⁻¹ • z))`.

## Main definitions

* `MatrixFactorization.StrongSection.retraction`.
-/

noncomputable section

namespace MatrixFactorization.StrongSection

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  (γ : StrongSection S)

/-- A regular function of the group and the point, at the frame and the point, is regular. -/
theorem comp_frameInv_mem_ring {f : EquivGroup G n ℓ × S.Point → ℂ}
    (hf : f ∈ prodRing (equivGroupRing R₀ n ℓ) S.ring) :
    (fun z => f (γ.frameInv z, z)) ∈ S.ring := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨c, hc, rfl⟩ | ⟨b, hb, rfl⟩
    · show (fun z => c (γ.frameInv z)) ∈ S.ring
      induction hc using Algebra.adjoin_induction with
      | mem y hy =>
        rcases hy with ((⟨a, ha, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩) | hy
        · exact γ.regular (fun g => a g⁻¹) (S.regular_inv a ha)
        · exact S.ring.algebraMap_mem _
        · exact S.ring.algebraMap_mem ((1 : Matrix (Fin n) (Fin n) ℂ) p.2 p.2)⁻¹
        · have h1 : (fun _ : S.Point => (1 : ℂ)) ∈ S.ring := S.ring.one_mem
          rcases hy with rfl | rfl | rfl | rfl <;> simpa [frameInv] using h1
      | algebraMap c => exact S.ring.algebraMap_mem c
      | add u v _ _ hu hv => exact S.ring.add_mem hu hv
      | mul u v _ _ hu hv => exact S.ring.mul_mem hu hv
    · exact hb
  | algebraMap c => exact S.ring.algebraMap_mem c
  | add x y _ _ hx hy => exact S.ring.add_mem hx hy
  | mul x y _ _ hx hy => exact S.ring.mul_mem hx hy

/-- The point moved to the slice does not depend on the translate. -/
theorem frameInv_smul_translate (g : G) (z : S.Point) :
    γ.frameInv (((g, 1, 1) : EquivGroup G n ℓ) • z) • (((g, 1, 1) : EquivGroup G n ℓ) • z) =
      γ.frameInv z • z := by
  rw [← SemigroupAction.mul_smul]
  congr 1
  refine Prod.ext ?_ (by simp [frameInv])
  simp [frameInv, γ.equivariant, mul_assoc]

/-- The retraction of the regular functions onto the invariant ones by the section. -/
def retraction : S.ring →ₐ[ℂ] S.leftInvariants where
  toFun a := ⟨fun z => (a : S.Point → ℂ) (γ.frameInv z • z),
    γ.comp_frameInv_mem_ring (S.regular_smul a.1 a.2),
    fun g z => congrArg a.1 (γ.frameInv_smul_translate g z)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp]
theorem coe_retraction (a : S.ring) (z : S.Point) :
    (γ.retraction a : S.Point → ℂ) z = (a : S.Point → ℂ) (γ.frameInv z • z) :=
  rfl

/-- The retraction fixes the invariant functions. -/
theorem retraction_of_mem (a : S.leftInvariants) (h : (a : S.Point → ℂ) ∈ S.ring) :
    γ.retraction ⟨a, h⟩ = a :=
  Subtype.ext (funext fun z => a.2.2 _ z)

end MatrixFactorization.StrongSection
