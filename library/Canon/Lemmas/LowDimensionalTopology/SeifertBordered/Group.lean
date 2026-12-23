/-
The groups of Seifert fibred manifolds with boundary, and their fillings.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.RelatorsData

/-!
# The groups of bordered Seifert fibrations

A base with `r` cone points and `n` boundary circles gives the generators of a closed base with
`r + n` cone points; the last `n` of them are the boundary circles and have no relator of their
own.  Putting in relators `c ^ P * h ^ B` for these gives the group of a closed fibration.

## Main definitions

* `LowDimensionalTopology.SeifertBordered.BorderedGroup`: the group.
* `LowDimensionalTopology.SeifertBordered.fibre`, `LowDimensionalTopology.SeifertBordered.periph`: the marked elements.
* `LowDimensionalTopology.SeifertBordered.sign`: the orientation character.
* `LowDimensionalTopology.SeifertBordered.fill`: the map to the group of a filling.

This file contains lemmas and auxiliary definitions only.
-/

open NormalSurfaces.SeifertClass

namespace LowDimensionalTopology.SeifertBordered

variable {ε : Bool} {g r n : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ}

/-- The relators: the generators act on the fibre by the character, the relator of the base,
and the powers of the cones. -/
def borderedRels (ε : Bool) (g n : ℕ) {r : ℕ} (α : Fin r → ℕ) (β : Fin r → ℤ) :
    Set (FreeGroup (Option (Gen ε g (r + n)))) :=
  Set.range (fun a : Gen ε g (r + n) => FreeGroup.of (some a) * fibreGen *
      (FreeGroup.of (some a))⁻¹ * fibreGen ^ (-(baseSign a : ℤ))) ∪
    (insert (liftWord (baseWord ε g (r + n)))
      (Set.range fun i : Fin r =>
        FreeGroup.of (some (cone (Fin.castAdd n i))) ^ α i * fibreGen ^ β i))

/-- The group of a bordered Seifert fibration. -/
abbrev BorderedGroup (ε : Bool) (g n : ℕ) {r : ℕ} (α : Fin r → ℕ) (β : Fin r → ℤ) : Type :=
  PresentedGroup (borderedRels ε g n α β)

/-- The fibre. -/
def fibre : BorderedGroup ε g n α β := PresentedGroup.of none

/-- The boundary circles of the base. -/
def periph (j : Fin n) : BorderedGroup ε g n α β :=
  PresentedGroup.of (some (cone (Fin.natAdd r j)))

/-- The orders of the cones of a filling with the multiplicity `P` on every boundary. -/
def fillOrders (α : Fin r → ℕ) (n P : ℕ) : Fin (r + n) → ℕ := Fin.append α fun _ => P

/-- The orders of a filling are at least two. -/
theorem two_le_fillOrders {P : ℕ} (hα : ∀ i, 2 ≤ α i) (hP : 2 ≤ P) (i : Fin (r + n)) :
    2 ≤ fillOrders α n P i := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp [fillOrders, hα, hP]

/-- The orientation character. -/
def sign : BorderedGroup ε g n α β →* ℤˣ :=
  PresentedGroup.toGroup (f := fun a => a.elim 1 baseSign) (rels := borderedRels ε g n α β) (by
    rintro W (⟨a, rfl⟩ | rfl | ⟨i, rfl⟩)
    · simp [fibreGen]
    · rw [show FreeGroup.lift (fun a : Option (Gen ε g (r + n)) => a.elim 1 baseSign)
          (liftWord (baseWord ε g (r + n))) = FreeGroup.lift baseSign (baseWord ε g (r + n)) from
        DFunLike.congr_fun (FreeGroup.ext_hom ((FreeGroup.lift
          fun a : Option (Gen ε g (r + n)) => a.elim 1 baseSign).comp liftWord)
          (FreeGroup.lift baseSign) fun a => by simp [liftWord]) _]
      exact lift_baseSign_eq_one (α := fun _ => 0) (Set.mem_insert _ _)
    · simp [fibreGen, baseSign])

/-- The character of the generators. -/
theorem sign_of (a : Gen ε g (r + n)) :
    sign (PresentedGroup.of (some a) : BorderedGroup ε g n α β) = baseSign a :=
  PresentedGroup.toGroup.of _

/-- The fibre keeps the orientation. -/
theorem sign_fibre : sign (fibre : BorderedGroup ε g n α β) = 1 := PresentedGroup.toGroup.of _

/-- The boundary circles keep the orientation. -/
theorem sign_periph (j : Fin n) : sign (periph j : BorderedGroup ε g n α β) = 1 :=
  (sign_of _).trans rfl

variable {P : ℕ} {B : Fin n → ℤ}

/-- The relators of the bordered group are among those of a filling. -/
theorem borderedRels_subset : borderedRels ε g n α β ⊆
    seifertRels ε g (fillOrders α n P) (Fin.append β B) 0 := by
  rintro W (⟨a, rfl⟩ | rfl | ⟨i, rfl⟩)
  · exact Or.inl ⟨a, rfl⟩
  · exact Or.inr (by simp)
  · exact Or.inr (Set.mem_insert_of_mem _ ⟨Fin.castAdd n i, by
      simp [fillOrders, coneWord, liftWord]⟩)

/-- The map to the group of a filling. -/
def fill (P : ℕ) (B : Fin n → ℤ) : BorderedGroup ε g n α β →*
    SeifertGroup ε g (fillOrders α n P) (Fin.append β B) 0 :=
  PresentedGroup.toGroup (f := PresentedGroup.of) fun W hW =>
    (DFunLike.congr_fun (FreeGroup.ext_hom (FreeGroup.lift PresentedGroup.of)
      (PresentedGroup.mk _) fun _ => FreeGroup.lift_apply_of) W).trans
      (PresentedGroup.one_of_mem (borderedRels_subset hW))

/-- The map to a filling on the generators. -/
theorem fill_of (a : Option (Gen ε g (r + n))) :
    fill P B (PresentedGroup.of a : BorderedGroup ε g n α β) = PresentedGroup.of a :=
  PresentedGroup.toGroup.of _

/-- The map to a filling sends the fibre to the fibre. -/
theorem fill_fibre : fill P B (fibre : BorderedGroup ε g n α β) = PresentedGroup.of none :=
  fill_of _

/-- The character is that of the base of a filling. -/
theorem orbifoldSign_fill (x : BorderedGroup ε g n α β) :
    orbifoldSign ε g (fillOrders α n P)
      (toOrbifold ε g (fillOrders α n P) (Fin.append β B) 0 (fill P B x)) = sign x := by
  refine DFunLike.congr_fun (PresentedGroup.ext (φ := (orbifoldSign ε g (fillOrders α n P)).comp
    ((toOrbifold ε g (fillOrders α n P) (Fin.append β B) 0).comp (fill P B)))
    (ψ := sign) fun a => ?_) x
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, fill_of, toOrbifold, PresentedGroup.toGroup.of]
  cases a with
  | none => exact (map_one _).trans sign_fibre.symm
  | some a => exact (PresentedGroup.toGroup.of _).trans (sign_of a).symm

/-- The filling kills its relator at a boundary circle. -/
theorem fill_periph_relator (j : Fin n) :
    fill P B ((periph j : BorderedGroup ε g n α β) ^ P * fibre ^ B j) = 1 := by
  rw [map_mul, map_pow, map_zpow, fill_fibre, periph, fill_of]
  have h1 := PresentedGroup.one_of_mem (rels := seifertRels ε g (fillOrders α n P)
    (Fin.append β B) 0) (Or.inr (Set.mem_insert_of_mem _ ⟨Fin.natAdd r j, rfl⟩))
  simp only [map_pow, coneWord, liftWord, FreeGroup.map.of, fillOrders, fibreGen,
    Fin.append_right] at h1 ⊢
  exact h1

/-- **A homomorphism to a group that kills the relators of a filling factors through it.** -/
theorem exists_fill_factor {G : Type*} [Group G] (f : BorderedGroup ε g n α β →* G)
    (hf : ∀ j, f (periph j ^ P * fibre ^ B j) = 1) :
    ∃ F : SeifertGroup ε g (fillOrders α n P) (Fin.append β B) 0 →* G, F.comp (fill P B) = f := by
  have hlift : ∀ W, FreeGroup.lift (fun a => f (PresentedGroup.of a)) W =
      f (PresentedGroup.mk _ W) := fun W => DFunLike.congr_fun (FreeGroup.ext_hom
    (FreeGroup.lift fun a => f (PresentedGroup.of a))
    (f.comp (PresentedGroup.mk (borderedRels ε g n α β))) fun _ => FreeGroup.lift_apply_of) W
  refine ⟨PresentedGroup.toGroup (f := fun a => f (PresentedGroup.of a)) fun W hW => ?_, ?_⟩
  · have hb : ∀ W ∈ borderedRels ε g n α β, f (PresentedGroup.mk _ W) = 1 := fun W hW => by
      rw [PresentedGroup.one_of_mem hW, map_one]
    rw [hlift]
    rcases hW with ⟨a, rfl⟩ | rfl | ⟨i, rfl⟩
    · exact hb _ (Or.inl ⟨a, rfl⟩)
    · simpa using hb _ (Or.inr (Set.mem_insert _ _))
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · simpa [fillOrders, coneWord, liftWord] using
          hb _ (Or.inr (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
      · simpa [fillOrders, coneWord, liftWord, periph, fibre, PresentedGroup.of, fibreGen]
          using hf j
  · refine PresentedGroup.ext fun a => ?_
    rw [MonoidHom.comp_apply, fill_of, PresentedGroup.toGroup.of]

end LowDimensionalTopology.SeifertBordered
