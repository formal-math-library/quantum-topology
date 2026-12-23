/-
Isomorphisms of mirror groups from isomorphisms that keep the families of subgroups.
-/
import Canon.Lemmas.LowDimensionalTopology.Mirror.Group
import Mathlib.Tactic.Group

/-!
# Transport of mirror groups

An isomorphism of groups that carries each member of one family of subgroups to a conjugate of
the partner in the other family extends to the mirror groups, sending each mirror to the conjugate
of its partner.

## Main results

* `LowDimensionalTopology.MirrorGroup.exists_mulEquiv`: the isomorphism of mirror groups.
-/

namespace LowDimensionalTopology.MirrorGroup

variable {G ι G' ι' : Type*} [Group G] [Group G'] {H : ι → Subgroup G} {H' : ι' → Subgroup G'}

/-- The homomorphism of mirror groups extending a homomorphism of groups that carries each member
into a conjugate of its partner. -/
def map (φ : G →* G') (σ : ι → ι') (c : ι → G')
    (h : ∀ j, ∀ g ∈ H j, (c j)⁻¹ * φ g * c j ∈ H' (σ j)) : MirrorGroup H →* MirrorGroup H' :=
  lift ((incl H').comp φ) (fun j => incl H' (c j) * mirror H' (σ j) * (incl H' (c j))⁻¹)
    (fun j => by
      calc _ = incl H' (c j) * (mirror H' (σ j) * mirror H' (σ j)) * (incl H' (c j))⁻¹ := by group
        _ = 1 := by simp)
    fun j g hg => by
      simpa [mul_assoc] using (commute_mirror H' (h j g hg)).map (MulAut.conj (incl H' (c j)))

/-- The extended homomorphism on the group. -/
@[simp] theorem map_incl (φ : G →* G') (σ : ι → ι') (c : ι → G')
    (h : ∀ j, ∀ g ∈ H j, (c j)⁻¹ * φ g * c j ∈ H' (σ j)) (g : G) :
    map φ σ c h (incl H g) = incl H' (φ g) :=
  lift_incl ..

/-- The extended homomorphism on a mirror. -/
@[simp] theorem map_mirror (φ : G →* G') (σ : ι → ι') (c : ι → G')
    (h : ∀ j, ∀ g ∈ H j, (c j)⁻¹ * φ g * c j ∈ H' (σ j)) (j : ι) :
    map φ σ c h (mirror H j) = incl H' (c j) * mirror H' (σ j) * (incl H' (c j))⁻¹ :=
  lift_mirror ..

/-- An isomorphism of groups and a bijection of the members that carry each member onto a
conjugate of its partner give an isomorphism of mirror groups. -/
theorem exists_mulEquiv (φ : G ≃* G') (σ : ι ≃ ι') (c : ι → G')
    (h : ∀ j g, g ∈ H j ↔ (c j)⁻¹ * φ g * c j ∈ H' (σ j)) :
    ∃ Ψ : MirrorGroup H ≃* MirrorGroup H',
      (∀ g, Ψ (incl H g) = incl H' (φ g)) ∧
      (∀ j, Ψ (mirror H j) = incl H' (c j) * mirror H' (σ j) * (incl H' (c j))⁻¹) ∧
      ∀ x, toBase H' (Ψ x) = φ (toBase H x) := by
  have h' : ∀ k, ∀ g ∈ H' k,
      ((φ.symm (c (σ.symm k)))⁻¹)⁻¹ * φ.symm g * (φ.symm (c (σ.symm k)))⁻¹ ∈ H (σ.symm k) := by
    intro k g hg
    rw [h]
    simpa [mul_assoc] using hg
  have e1 : (map (H := H') (H' := H) φ.symm.toMonoidHom σ.symm
      (fun k => (φ.symm (c (σ.symm k)))⁻¹) h').comp
      (map (H := H) (H' := H') φ.toMonoidHom σ c fun j g => (h j g).1) = MonoidHom.id _ := by
    refine hom_ext (by ext g; simp) fun j => ?_
    simp [mul_assoc]
  have e2 : (map (H := H) (H' := H') φ.toMonoidHom σ c fun j g => (h j g).1).comp
      (map (H := H') (H' := H) φ.symm.toMonoidHom σ.symm
        (fun k => (φ.symm (c (σ.symm k)))⁻¹) h') = MonoidHom.id _ := by
    refine hom_ext (by ext g; simp) fun j => ?_
    simp [mul_assoc]
  refine ⟨MonoidHom.toMulEquiv _ _ e1 e2,
    fun g => map_incl φ.toMonoidHom σ c (fun j g => (h j g).1) g,
    fun j => map_mirror φ.toMonoidHom σ c (fun j g => (h j g).1) j, ?_⟩
  intro x
  have : (toBase H').comp (map (H := H) (H' := H') φ.toMonoidHom σ c fun j g => (h j g).1) =
      φ.toMonoidHom.comp (toBase H) := by
    refine hom_ext (by ext g; simp) fun j => ?_
    simp
  exact DFunLike.congr_fun this x

/-- The extended isomorphism keeps the parity. -/
theorem parity_map (φ : G →* G') (σ : ι → ι') (c : ι → G')
    (h : ∀ j, ∀ g ∈ H j, (c j)⁻¹ * φ g * c j ∈ H' (σ j)) (x : MirrorGroup H) :
    parity H' (map φ σ c h x) = parity H x := by
  have : (parity H').comp (map φ σ c h) = parity H := by
    refine hom_ext (by ext g; simp) fun j => ?_
    simp
  exact DFunLike.congr_fun this x

end LowDimensionalTopology.MirrorGroup
