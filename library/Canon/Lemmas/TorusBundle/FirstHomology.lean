import Canon.Lemmas.TorusBundle.Classification
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Topology.Homotopy.Lifting

/-!
# The first homology of a torus bundle

The abelianization of `ℤ² ⋊_A ℤ` is the product of `ℤ` and the cokernel of `A - 1`, so the
abelianized fundamental group of a torus bundle over the circle with monodromy `A` is too.
-/

open Matrix Topology
open scoped MatrixGroups

namespace TorusBundle

/-- The image of `A - 1` in the lattice `ℤ²`. -/
def monodromyDefect (A : SL(2, ℤ)) : AddSubgroup (Fin 2 → ℤ) :=
  ((A : Matrix (Fin 2) (Fin 2) ℤ) - 1).mulVecLin.toAddMonoidHom.range

/-- A vector lies in the image of `A - 1` exactly when it is `A w - w` for some `w`. -/
theorem mem_monodromyDefect {A : SL(2, ℤ)} {v : Fin 2 → ℤ} :
    v ∈ monodromyDefect A ↔ ∃ w, (A : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ w - w = v := by
  simp [monodromyDefect]

/-- A matrix and its inverse have the same defect. -/
theorem monodromyDefect_inv (A : SL(2, ℤ)) : monodromyDefect A⁻¹ = monodromyDefect A := by
  have key : ∀ B : SL(2, ℤ), monodromyDefect B⁻¹ ≤ monodromyDefect B := fun B v hv => by
    obtain ⟨w, rfl⟩ := mem_monodromyDefect.1 hv
    refine mem_monodromyDefect.2
      ⟨-(((B⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ w), ?_⟩
    rw [mulVec_neg, mulVec_mulVec, ← SpecialLinearGroup.coe_mul, mul_inv_cancel,
      SpecialLinearGroup.coe_one, one_mulVec, neg_sub_neg]
  exact le_antisymm (key A) (by simpa using key A⁻¹)

namespace Deck

variable {A : SL(2, ℤ)}

/-- The powers of the monodromy act trivially on the cokernel of `A - 1`. -/
theorem zpow_mulVec_sub_mem (n : ℤ) (w : Fin 2 → ℤ) :
    ((A ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ w - w ∈ monodromyDefect A := by
  induction n using Int.induction_on generalizing w with
  | zero => simp
  | succ k ih =>
    have h := add_mem (ih ((A : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ w))
      (mem_monodromyDefect.2 ⟨w, rfl⟩)
    rw [sub_add_sub_cancel, mulVec_mulVec, ← SpecialLinearGroup.coe_mul] at h
    rwa [_root_.zpow_add_one]
  | pred k ih =>
    have hinv : ((A⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ w - w ∈ monodromyDefect A :=
      monodromyDefect_inv A ▸ mem_monodromyDefect.2 ⟨w, rfl⟩
    have h := add_mem (ih (((A⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ w)) hinv
    rw [sub_add_sub_cancel, mulVec_mulVec, ← SpecialLinearGroup.coe_mul] at h
    rwa [zpow_sub_one]

/-- The map of the deck group to `ℤ × coker (A - 1)`: the degree and the class of the translation
part. -/
def toFirstHomology (A : SL(2, ℤ)) :
    Deck A →* Multiplicative (ℤ × ((Fin 2 → ℤ) ⧸ monodromyDefect A)) :=
  MonoidHom.mk' (fun g => Multiplicative.ofAdd (g.deg, QuotientAddGroup.mk g.vec)) fun g h => by
    rw [← ofAdd_add]
    refine congrArg _ (Prod.ext (deg_mul g h) ?_)
    change QuotientAddGroup.mk (g * h).vec = QuotientAddGroup.mk (g.vec + h.vec)
    rw [QuotientAddGroup.eq_iff_sub_mem, vec_mul, add_sub_add_left_eq_sub]
    exact zpow_mulVec_sub_mem _ _

/-- **The abelianization of the group of a torus bundle is `ℤ × coker (A - 1)`.** -/
theorem nonempty_abelianizationEquiv (A : SL(2, ℤ)) :
    Nonempty (Abelianization (Deck A) ≃*
      Multiplicative (ℤ × ((Fin 2 → ℤ) ⧸ monodromyDefect A))) := by
  refine ⟨MulEquiv.ofBijective (Abelianization.lift (toFirstHomology A)) ⟨?_, ?_⟩⟩
  · rw [injective_iff_map_eq_one]
    intro x hx
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    change Abelianization.lift (toFirstHomology A) (Abelianization.of g) = 1 at hx
    rw [Abelianization.lift_apply_of] at hx
    obtain ⟨hdeg, hvec⟩ := Prod.mk.inj (congrArg Multiplicative.toAdd hx)
    obtain ⟨w, hw⟩ := mem_monodromyDefect.1 ((QuotientAddGroup.eq_zero_iff g.vec).1 hvec)
    have hg : (⟨0, 1⟩ : Deck A) * ⟨w, 0⟩ * (⟨0, 1⟩ : Deck A)⁻¹ * (⟨w, 0⟩ : Deck A)⁻¹ = g := by
      rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, generator_mul_translation]
      have : (g * ⟨w, 0⟩ : Deck A) = ⟨(A : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ w, 0⟩ := by
        refine Deck.ext ?_ (by simpa [deg_mul] using hdeg)
        simp [vec_mul, hdeg, ← hw]
      rw [this]
    change Abelianization.of g = 1
    rw [← hg, map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (Abelianization.of _)
      (Abelianization.of (⟨w, 0⟩ : Deck A))]
    simp
  · intro y
    obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd y).2
    refine ⟨Abelianization.of ⟨v, (Multiplicative.toAdd y).1⟩, ?_⟩
    rw [Abelianization.lift_apply_of]
    exact congrArg Multiplicative.ofAdd (Prod.ext rfl hv)

end Deck

variable {T M : Type*} [TopologicalSpace T] [TopologicalSpace M] {π : (Fin 2 → ℝ) → T}
  {φ : T ≃ₜ T} {A : SL(2, ℤ)} {q : T × ℝ → M}

/-- **The first homology of a torus bundle.**  For a mapping torus of a linear automorphism of a
torus by `A`, the abelianized fundamental group is `ℤ × coker (A - 1)`. -/
theorem nonempty_abelianization_fundamentalGroup (hπ : IsOpenQuotientMap π)
    (hfib : ∀ x y, π x = π y ↔ ∃ v : Fin 2 → ℤ, x = y + fun i => (v i : ℝ))
    (hφ : ∀ x, φ (π x) = π (((realMatrix A : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x))
    (hq : MappingTorusB.IsPresentation φ q) (x : M) :
    Nonempty (Abelianization (FundamentalGroup M x) ≃*
      Multiplicative (ℤ × ((Fin 2 → ℤ) ⧸ monodromyDefect A))) := by
  have hp := isQuotientCoveringMap_deck hπ hfib hφ hq
  obtain ⟨e, he⟩ := hp.toIsQuotientMap.surjective x
  obtain ⟨g⟩ := Deck.nonempty_abelianizationEquiv A
  exact ⟨((hp.fundamentalGroupEquiv ⟨e, he⟩).trans (MulEquiv.inv' (Deck A)).symm
    ).abelianizationCongr.trans g⟩

end TorusBundle
