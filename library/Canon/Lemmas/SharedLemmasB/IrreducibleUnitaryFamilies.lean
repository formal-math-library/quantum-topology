import Canon.Geometry.Manifold.FlatConnection.Toeplitz
import Canon.SU2Rep.Irreducible
import Mathlib.RepresentationTheory.Irreducible

/-!
# Irreducible representations in the special unitary group and irreducible families

The library knows irreducible representations of a group in `SU(2)`, `SU2Rep.IsIrreducible`, and
irreducible families of matrices in `SU(n)`, `FlatConnection.IsIrreducible`, the values of a
representation of a surface group on the standard generators.  A representation is irreducible
exactly when the family of its values on some generators is, whichever generators are taken; all
the elements of the group are one choice.

## Main results

* `SharedLemmasB.isIrreducible_comp_iff`: irreducibility is seen on generators.
* `SharedLemmasB.isIrreducible_iff_lift`: an irreducible family is an irreducible representation of
  the free group.
* `SharedLemmasB.isIrreducible_comp_iff_representation`: in every dimension these are the families of
  values on generators of the irreducible representations of Mathlib.
-/

open Matrix

namespace SharedLemmasB

variable {Γ X : Type*} [Group Γ] {n : ℕ}

/-- A subspace carried into itself by an invertible matrix is carried into itself by the inverse
matrix. -/
theorem inv_mulVec_mem {W : Submodule ℂ (Fin n → ℂ)} {g : specialUnitaryGroup (Fin n) ℂ}
    (h : ∀ v ∈ W, (g : Matrix (Fin n) (Fin n) ℂ) *ᵥ v ∈ W) :
    ∀ v ∈ W, ((g⁻¹ : specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *ᵥ v ∈ W := by
  have e : ((g⁻¹ : specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
      (g : Matrix (Fin n) (Fin n) ℂ) = 1 := congrArg Subtype.val (inv_mul_cancel g)
  have hinj : Function.Injective (toLin' (g : Matrix (Fin n) (Fin n) ℂ)) := fun v w hvw => by
    have := congrArg (((g⁻¹ : specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *ᵥ ·) hvw
    simpa [toLin'_apply, mulVec_mulVec, e] using this
  have hW : W.map (toLin' (g : Matrix (Fin n) (Fin n) ℂ)) = W :=
    Submodule.eq_of_le_of_finrank_le (Submodule.map_le_iff_le_comap.2 h)
      (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj W)).le
  intro v hv
  obtain ⟨w, hw, rfl⟩ := hW.ge hv
  simpa [toLin'_apply, mulVec_mulVec, e] using hw

/-- A subspace carried into itself by the values on generators of the group is carried into itself
by all values. -/
theorem mulVec_mem_of_closure (ρ : Γ →* specialUnitaryGroup (Fin n) ℂ) {s : X → Γ}
    (hs : Subgroup.closure (Set.range s) = ⊤) {W : Submodule ℂ (Fin n → ℂ)}
    (hW : ∀ x, ∀ v ∈ W, (ρ (s x) : Matrix (Fin n) (Fin n) ℂ) *ᵥ v ∈ W) (γ : Γ) :
    ∀ v ∈ W, (ρ γ : Matrix (Fin n) (Fin n) ℂ) *ᵥ v ∈ W := by
  induction (hs ▸ Subgroup.mem_top γ : γ ∈ Subgroup.closure (Set.range s))
    using Subgroup.closure_induction with
  | mem _ hx =>
    obtain ⟨x, rfl⟩ := hx
    exact hW x
  | one => exact fun v hv => by simpa using hv
  | mul a b _ _ ha hb =>
    intro v hv
    simpa [mulVec_mulVec] using ha _ (hb v hv)
  | inv a _ ha => exact (map_inv ρ a).symm ▸ inv_mulVec_mem ha

/-- **Irreducible families in `SU(n)`**: the values of a homomorphism to `SU(n)` on generators of
the group form an irreducible family exactly when its representation on `ℂⁿ` is irreducible. -/
theorem isIrreducible_comp_iff_representation (ρ : Γ →* specialUnitaryGroup (Fin n) ℂ) {s : X → Γ}
    (hs : Subgroup.closure (Set.range s) = ⊤) :
    FlatConnection.IsIrreducible (fun x => ρ (s x)) ↔ Representation.IsIrreducible
      ((toLinAlgEquiv' : _ ≃ₐ[ℂ] _).toMonoidHom.comp
        ((specialUnitaryGroup (Fin n) ℂ).subtype.comp ρ)) := by
  constructor
  · intro h
    have : Nonempty (Fin n) := ⟨⟨0, h.1⟩⟩
    exact
      { exists_pair_ne := ⟨⊥, ⊤, fun e => bot_ne_top (congrArg Subrepresentation.toSubmodule e)⟩
        eq_bot_or_eq_top := fun W => (h.2 W.toSubmodule fun x v hv =>
          W.apply_mem_toSubmodule (s x) hv).imp (Subrepresentation.toSubmodule_injective ·)
            (Subrepresentation.toSubmodule_injective ·) }
  · intro h
    refine ⟨Nat.pos_of_ne_zero ?_, fun W hW => ?_⟩
    · rintro rfl
      exact h.bot_ne_top (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))
    · exact (h.eq_bot_or_eq_top ⟨W, mulVec_mem_of_closure ρ hs hW⟩).imp
        (congrArg Subrepresentation.toSubmodule) (congrArg Subrepresentation.toSubmodule)

/-- A representation in `SU(2)` is irreducible exactly when its values on generators of the group
are an irreducible family. -/
theorem isIrreducible_comp_iff (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) {s : X → Γ}
    (hs : Subgroup.closure (Set.range s) = ⊤) :
    FlatConnection.IsIrreducible (fun x => ρ (s x)) ↔ SU2Rep.IsIrreducible ρ :=
  ⟨fun h W hW => h.2 W fun x => hW (s x),
    fun h => ⟨two_pos, fun W hW => h W (mulVec_mem_of_closure ρ hs hW)⟩⟩

/-- A representation in `SU(2)` is irreducible exactly when the family of all its values is. -/
theorem isIrreducible_iff (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    FlatConnection.IsIrreducible ρ ↔ SU2Rep.IsIrreducible ρ :=
  isIrreducible_comp_iff ρ (s := id) (by simp)

/-- A homomorphism to `SU(2)` is irreducible exactly when the representation that it gives on `ℂ²`
is. -/
theorem isIrreducible_iff_representation (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    SU2Rep.IsIrreducible ρ ↔ Representation.IsIrreducible
      ((toLinAlgEquiv' : _ ≃ₐ[ℂ] _).toMonoidHom.comp
        ((specialUnitaryGroup (Fin 2) ℂ).subtype.comp ρ)) :=
  (isIrreducible_iff ρ).symm.trans
    (isIrreducible_comp_iff_representation ρ (s := id) (by simp))

/-- A family of matrices in `SU(2)` is irreducible exactly when the representation of the free
group which it gives is. -/
theorem isIrreducible_iff_lift (x : X → specialUnitaryGroup (Fin 2) ℂ) :
    FlatConnection.IsIrreducible x ↔ SU2Rep.IsIrreducible (FreeGroup.lift x) := by
  simpa using isIrreducible_comp_iff (FreeGroup.lift x) (FreeGroup.closure_range_of X)

end SharedLemmasB
