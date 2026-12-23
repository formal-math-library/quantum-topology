/-
The groups of Seifert fibre spaces with boundary.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.Basic
import Canon.Lemmas.Links3.Proofs.Seifert.SeifertGroup
import Canon.Published3.Seifert.BorderedGroup

/-!
# The groups of Seifert fibre spaces with boundary

The proofs on geometrisation present the group of a Seifert fibre space with boundary on the
generators of the proofs for closed spaces.  It is isomorphic to the official group, and the
isomorphism respects the fibre, the boundary circles, the orientation character and the subgroups
of the boundary tori.

## Main definitions

* `Published3.Links.SeifertBordered.borderedGroupEquiv`: the isomorphism.

## Main results

* `Published3.Links.SeifertBordered.normalClosure_image_borderedRels`: the relators.
* `Published3.Links.SeifertBordered.borderedGroupEquiv_fibre`,
  `Published3.Links.SeifertBordered.borderedGroupEquiv_periph`: the marked elements.
* `Published3.Links.SeifertBordered.orientationCharacter_borderedGroupEquiv`: the character.
* `Published3.Links.SeifertBordered.map_peripheralSubgroup`: the subgroups of the boundary tori.
* `Published3.Links.SeifertBordered.borderedGroupEquiv_periphHom`: the homomorphisms from the groups
  of the boundary tori.
-/

noncomputable section

namespace Published3.Links.SeifertBordered

open LowDimensionalTopology NormalSurfaces Seifert SeifertPresentation

variable {ε : Bool} {g n r : ℕ}

/-- **Relators.** The relators of the proofs and the official ones have the same normal closure. -/
theorem normalClosure_image_borderedRels (α : Fin r → ℕ) (β : Fin r → ℤ) :
    Subgroup.normalClosure (FreeGroup.map (Equiv.optionCongr (generatorEquiv g (r + n) ε)) ''
        SeifertBordered.borderedRels ε g n α β) =
      Subgroup.normalClosure (borderedRelators ε g n fun i => (α i, β i)) := by
  set e := FreeGroup.map (Equiv.optionCongr (generatorEquiv g (r + n) ε))
  have hlift : ∀ W : FreeGroup (SeifertClass.Gen ε g (r + n)), e (SeifertClass.liftWord W) =
      FreeGroup.map some (FreeGroup.map (generatorEquiv g (r + n) ε) W) := fun W => by
    rw [SeifertClass.liftWord, FreeGroup.map.comp, FreeGroup.map.comp]
    rfl
  have hh : e SeifertClass.fibreGen = FreeGroup.of none := FreeGroup.map.of
  have hx : ∀ x, e (FreeGroup.of (some x)) = FreeGroup.of (some (generatorEquiv g (r + n) ε x)) :=
    fun x => FreeGroup.map.of
  refine le_antisymm (Subgroup.normalClosure_le_normal ?_) (Subgroup.normalClosure_le_normal ?_)
  · rintro _ ⟨w, ⟨x, rfl⟩ | rfl | ⟨i, rfl⟩, rfl⟩
    · simp only [map_mul, map_inv, map_zpow, hh, hx]
      rw [SetLike.mem_coe, conj_mem_iff, ← sign_generatorEquiv]
      exact Subgroup.subset_normalClosure (.inr (.inl ⟨_, rfl⟩))
    · rw [hlift, map_baseWord]
      exact Subgroup.subset_normalClosure (.inl rfl)
    · rw [map_mul, map_zpow, map_pow, hh, hx, generatorEquiv_cone]
      exact Subgroup.subset_normalClosure (.inr (.inr ⟨i, rfl⟩))
  · rintro _ (rfl | ⟨x, rfl⟩ | ⟨i, rfl⟩)
    · exact Subgroup.subset_normalClosure ⟨_, .inr (.inl rfl), by rw [hlift, map_baseWord]⟩
    · obtain ⟨y, rfl⟩ := (generatorEquiv g (r + n) ε).surjective x
      rw [SetLike.mem_coe, ← conj_mem_iff]
      refine Subgroup.subset_normalClosure ⟨_, .inl ⟨y, rfl⟩, ?_⟩
      simp only [map_mul, map_inv, map_zpow, hh, hx, sign_generatorEquiv]
    · refine Subgroup.subset_normalClosure ⟨_, .inr (.inr ⟨i, rfl⟩), ?_⟩
      rw [map_mul, map_zpow, map_pow, hh, hx, generatorEquiv_cone]

variable (α : Fin r → ℕ) (β : Fin r → ℤ)

/-- **The group of a Seifert fibre space with boundary.** The group of the proofs is isomorphic to
the official one. -/
def borderedGroupEquiv (ε : Bool) (g n : ℕ) :
    SeifertBordered.BorderedGroup ε g n α β ≃* BorderedGroup ε g n fun i => (α i, β i) :=
  presentedGroupCongr (Equiv.optionCongr (generatorEquiv g (r + n) ε))
    (normalClosure_image_borderedRels α β)

/-- The isomorphism sends generators to the corresponding generators. -/
@[simp]
theorem borderedGroupEquiv_of (x : Option (SeifertClass.Gen ε g (r + n))) :
    borderedGroupEquiv α β ε g n (PresentedGroup.of x) =
      PresentedGroup.of (x.map (generatorEquiv g (r + n) ε)) :=
  presentedGroupCongr_of _ _ x

/-- **The regular fibre.** -/
theorem borderedGroupEquiv_fibre :
    borderedGroupEquiv α β ε g n SeifertBordered.fibre = BorderedGroup.fibre :=
  borderedGroupEquiv_of α β none

/-- **The boundary circles** of the base. -/
theorem borderedGroupEquiv_periph (j : Fin n) :
    borderedGroupEquiv α β ε g n (SeifertBordered.periph j) = BorderedGroup.boundaryLoop j := by
  rw [SeifertBordered.periph, borderedGroupEquiv_of, Option.map_some, generatorEquiv_cone]
  rfl

/-- **The orientation character** of the base. -/
theorem orientationCharacter_borderedGroupEquiv (x : SeifertBordered.BorderedGroup ε g n α β) :
    BorderedGroup.orientationCharacter (fun i => (α i, β i)) (borderedGroupEquiv α β ε g n x) =
      SeifertBordered.sign x := by
  refine DFunLike.congr_fun (PresentedGroup.ext (φ := (BorderedGroup.orientationCharacter
    fun i => (α i, β i)).comp (borderedGroupEquiv α β ε g n).toMonoidHom)
    (ψ := SeifertBordered.sign) fun y => ?_) x
  rw [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, borderedGroupEquiv_of,
    BorderedGroup.orientationCharacter, SeifertBordered.sign, PresentedGroup.toGroup.of,
    PresentedGroup.toGroup.of]
  cases y with
  | none => rfl
  | some y => exact sign_generatorEquiv y

/-- **The subgroup of a boundary torus.** -/
theorem map_peripheralSubgroup (j : Fin n) :
    (SeifertBordered.peripheralSubgroup j).map (borderedGroupEquiv α β ε g n).toMonoidHom =
      BorderedGroup.boundarySubgroup j := by
  rw [SeifertBordered.peripheralSubgroup, MonoidHom.map_closure, Set.image_pair]
  exact congrArg₂ (fun x y => Subgroup.closure {x, y}) (borderedGroupEquiv_periph α β j)
    (borderedGroupEquiv_fibre α β)

/-- **The group of a boundary torus.** The homomorphism from `ℤ²` that sends the basis to the
boundary circle and the fibre is the official one. -/
theorem borderedGroupEquiv_periphHom (j : Fin n) (v : Multiplicative (Fin 2 → ℤ)) :
    borderedGroupEquiv α β ε g n (Fibred.periphHom j v) = BorderedGroup.boundaryHom j v := by
  change borderedGroupEquiv α β ε g n (SeifertBordered.periph j ^ v.toAdd 0 *
    SeifertBordered.fibre ^ v.toAdd 1) = _
  rw [map_mul, map_zpow, map_zpow, borderedGroupEquiv_periph, borderedGroupEquiv_fibre]
  rfl

end Published3.Links.SeifertBordered
