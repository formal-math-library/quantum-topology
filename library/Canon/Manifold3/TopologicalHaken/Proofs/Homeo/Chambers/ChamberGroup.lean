/-
The boundary tori in the bordered group of a toral piece.
-/
import Canon.Bridge.Proofs.TorusTheorem.Homology.Groups
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.PieceGroup
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.PieceTori

/-!
# The boundary subgroups of a toral piece

When the boundary tori of a toral piece go to the boundary subgroups of a bordered group, each
boundary subgroup is the group of a plane, free abelian of rank two.  So each boundary circle is
independent of the fibre, also over the small bases with one circle.

## Main results

* `LowDimensionalTopology.Chambers.periph_independent`

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Function Topology MulAction
open Canon (Piece manifoldBoundary)
open FundamentalGroup (fundamentalGroupMulEquivOfPath)
open LowDimensionalTopology.SeifertBordered
open NormalSurfaces.TorusUniqueness (IsToralPiece nonempty_mulEquiv_torus)

namespace LowDimensionalTopology.Chambers

/-- A surjective homomorphism between free abelian groups of rank two is injective. -/
theorem injective_of_surjective_plane {A B : Type*} [Group A] [Group B]
    (a : A ≃* Multiplicative (ℤ × ℤ)) (b : B ≃* Multiplicative (ℤ × ℤ)) {f : A →* B}
    (hf : Surjective f) : Injective f := by
  let g : Multiplicative (ℤ × ℤ) →* Multiplicative (ℤ × ℤ) :=
    (b.toMonoidHom.comp f).comp a.symm.toMonoidHom
  have hg : Surjective g := (b.surjective.comp hf).comp a.symm.surjective
  have hi : Injective g.toAdditive :=
    OrzechProperty.injective_of_surjective_endomorphism
      g.toAdditive.toIntLinearMap hg
  intro x y h
  refine a.injective (hi (?_ : g (a x) = g (a y)))
  simp [g, h]

variable {X : Type} [TopologicalSpace X] (hX : IsToralPiece X) {x₀ : X}
  {ε : Bool} {g r n : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ} {φ : Fin n → C(Circle × Circle, X)}
  {e : FundamentalGroup X x₀ ≃* BorderedGroup ε g n α β}
  (hφ : ∀ i, IsClosedEmbedding (φ i))
  (hd : Pairwise fun i k => Disjoint (range (φ i)) (range (φ k)))
  (hcov : ⋃ i, range (φ i) = manifoldBoundary 3 X)
include hX hφ hd hcov

variable (hper : ∀ i, ∃ p : Path (φ i (1, 1)) x₀,
    (FundamentalGroup.map (φ i) (1, 1)).range.map
      (e.toMonoidHom.comp (fundamentalGroupMulEquivOfPath p).toMonoidHom) = peripheralSubgroup i)
include hper

/-- **A boundary circle and the fibre are independent** in the bordered group of a toral piece. -/
theorem periph_independent (i : Fin n) {p q : ℤ}
    (h : (periph i : BorderedGroup ε g n α β) ^ p * fibre ^ q = 1) : p = 0 ∧ q = 0 := by
  choose γ hγ using hper
  obtain ⟨w, hw, -, -⟩ := exists_planes_of_tori φ hφ hd hcov (1, 1) γ
  obtain ⟨E⟩ := TorusTheorem.nonempty_stabilizer_equiv hX (w i)
  have hS : (stabilizer (FundamentalGroup X x₀) (w i)).map e.toMonoidHom =
      peripheralSubgroup i := by
    rw [hw i, Subgroup.map_map]
    exact hγ i
  let F : Multiplicative (ℤ × ℤ) →* BorderedGroup ε g n α β :=
    { toFun := fun v => periph i ^ v.toAdd.1 * fibre ^ v.toAdd.2
      map_one' := by simp
      map_mul' := fun u v => by
        rw [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add, zpow_add,
          ((commute_periph_fibre i).zpow_zpow v.toAdd.1 u.toAdd.2).symm.mul_mul_mul_comm] }
  have hmem : ∀ v, F v ∈ (stabilizer (FundamentalGroup X x₀) (w i)).map e.toMonoidHom :=
      fun v => by
    rw [hS]
    exact mem_peripheralSubgroup.2 ⟨_, _, rfl⟩
  let f : Multiplicative (ℤ × ℤ) →* stabilizer (FundamentalGroup X x₀) (w i) :=
    (e.symm.toMonoidHom.comp F).codRestrict _ fun v => by
      obtain ⟨a, ha, hv⟩ := hmem v
      show e.symm (F v) ∈ _
      rw [← hv]
      simpa using ha
  have hf : Surjective f := fun ⟨z, hz⟩ => by
    have h1 : e z ∈ (peripheralSubgroup i : Subgroup (BorderedGroup ε g n α β)) :=
      hS ▸ Subgroup.mem_map_of_mem e.toMonoidHom hz
    obtain ⟨a, b, hab⟩ := mem_peripheralSubgroup.1 h1
    exact ⟨.ofAdd (a, b), Subtype.ext ((congrArg e.symm hab).trans (e.symm_apply_apply z))⟩
  have h0 := injective_of_surjective_plane (MulEquiv.refl _) E hf
    (a₁ := .ofAdd (p, q)) (a₂ := 1) (Subtype.ext (show e.symm (F _) = e.symm (F 1) by
      rw [map_one]; exact congrArg e.symm h))
  exact ⟨congrArg (fun v => v.toAdd.1) h0, congrArg (fun v => v.toAdd.2) h0⟩

end LowDimensionalTopology.Chambers
