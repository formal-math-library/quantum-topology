/-
The relators of the group of a Seifert fibred manifold and of its orbifold group.
-/
import Mathlib.Data.List.FinRange
import Mathlib.Data.Int.Order.Units
import Mathlib.GroupTheory.PresentedGroup

/-!
# The groups of Seifert fibrations and of their bases

For a base of orientability `ε` and genus `g` and cone points of multiplicities `α`, the orbifold
group has one generator for each cone point and the generators of the base, with the relators
`x_i ^ α_i` and `x_0 ⋯ x_{r-1}` times the relator of the surface.  The group of a Seifert fibred
manifold has one generator `h` more, which a generator inverts when it reverses the base, and the
relators `c_i ^ α_i h ^ β_i` and `c_0 ⋯ c_{r-1}` times the relator of the surface times `h ^ (-b)`.

## Main definitions

* `NormalSurfaces.SeifertClass.Gen`, `NormalSurfaces.SeifertClass.cone`: the generators.
* `NormalSurfaces.SeifertClass.baseSign`: the orientation character.
* `NormalSurfaces.SeifertClass.OrbifoldGroup`, `NormalSurfaces.SeifertClass.SeifertGroup`: the
  two groups.
-/

namespace NormalSurfaces.SeifertClass

/-- The generators of the group of a base of orientability `ε` and genus `g` with `r` cone
points. -/
abbrev Gen (ε : Bool) (g r : ℕ) : Type :=
  Fin r ⊕ Fin g × cond ε Bool Unit

/-- The generator of a cone point. -/
abbrev cone {ε : Bool} {g r : ℕ} (i : Fin r) : Gen ε g r := Sum.inl i

/-- The orientation character: the generators of a non-orientable base reverse it. -/
def baseSign {ε : Bool} {g r : ℕ} : Gen ε g r → ℤˣ
  | Sum.inl _ => 1
  | Sum.inr _ => cond ε 1 (-1)

/-- The relator of the closed surface in the generators of the base. -/
def surfaceWord : (ε : Bool) → (g r : ℕ) → FreeGroup (Gen ε g r)
  | true, g, r => ((List.finRange g).map fun j =>
      (FreeGroup.of (Sum.inr (j, false)) : FreeGroup (Gen true g r)) *
        FreeGroup.of (Sum.inr (j, true)) * (FreeGroup.of (Sum.inr (j, false)))⁻¹ *
        (FreeGroup.of (Sum.inr (j, true)))⁻¹).prod
  | false, g, r => ((List.finRange g).map fun j =>
      (FreeGroup.of (Sum.inr (j, ())) : FreeGroup (Gen false g r)) ^ 2).prod

/-- The relator of the base with its cone points. -/
def baseWord (ε : Bool) (g r : ℕ) : FreeGroup (Gen ε g r) :=
  ((List.finRange r).map fun i => FreeGroup.of (cone i)).prod * surfaceWord ε g r

/-- The power of the generator of a cone point that is a relator. -/
def coneWord (ε : Bool) (g : ℕ) {r : ℕ} (α : Fin r → ℕ) (i : Fin r) : FreeGroup (Gen ε g r) :=
  FreeGroup.of (cone i) ^ α i

/-- The relators of the orbifold group. -/
def orbifoldRels (ε : Bool) (g : ℕ) {r : ℕ} (α : Fin r → ℕ) : Set (FreeGroup (Gen ε g r)) :=
  insert (baseWord ε g r) (Set.range (coneWord ε g α))

/-- The orbifold group. -/
abbrev OrbifoldGroup (ε : Bool) (g : ℕ) {r : ℕ} (α : Fin r → ℕ) : Type :=
  PresentedGroup (orbifoldRels ε g α)

/-- The element `h` of a free group on the generators and one more. -/
def fibreGen {ε : Bool} {g r : ℕ} : FreeGroup (Option (Gen ε g r)) := FreeGroup.of none

/-- A word in the generators read in the free group on one more. -/
def liftWord {ε : Bool} {g r : ℕ} : FreeGroup (Gen ε g r) →* FreeGroup (Option (Gen ε g r)) :=
  FreeGroup.map some

/-- The relators of the group of a Seifert fibred manifold. -/
def seifertRels (ε : Bool) (g : ℕ) {r : ℕ} (α : Fin r → ℕ) (β : Fin r → ℤ) (b : ℤ) :
    Set (FreeGroup (Option (Gen ε g r))) :=
  Set.range (fun a : Gen ε g r => FreeGroup.of (some a) * fibreGen * (FreeGroup.of (some a))⁻¹ *
      fibreGen ^ (-(baseSign a : ℤ))) ∪
    (insert (liftWord (baseWord ε g r) * fibreGen ^ (-b))
      (Set.range fun i => liftWord (coneWord ε g α i) * fibreGen ^ β i))

/-- The group of a Seifert fibred manifold. -/
abbrev SeifertGroup (ε : Bool) (g : ℕ) {r : ℕ} (α : Fin r → ℕ) (β : Fin r → ℤ) (b : ℤ) : Type :=
  PresentedGroup (seifertRels ε g α β b)

variable {ε : Bool} {g r : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ} {b : ℤ}

/-- The orientation character kills the surface relator. -/
theorem lift_baseSign_surfaceWord :
    FreeGroup.lift (baseSign : Gen ε g r → ℤˣ) (surfaceWord ε g r) = 1 := by
  cases ε <;> simp only [surfaceWord, map_list_prod, List.map_map] <;>
    refine List.prod_eq_one fun x hx => ?_ <;>
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
  · simp [Int.units_sq]
  · simp [baseSign]

/-- The orientation character kills the relators. -/
theorem lift_baseSign_eq_one {W : FreeGroup (Gen ε g r)} (h : W ∈ orbifoldRels ε g α) :
    FreeGroup.lift (baseSign : Gen ε g r → ℤˣ) W = 1 := by
  rcases h with rfl | ⟨i, rfl⟩
  · rw [baseWord, map_mul, lift_baseSign_surfaceWord, mul_one, map_list_prod]
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
    simp [baseSign]
  · simp [coneWord, baseSign]

/-- The orientation character of the orbifold group. -/
def orbifoldSign (ε : Bool) (g : ℕ) {r : ℕ} (α : Fin r → ℕ) : OrbifoldGroup ε g α →* ℤˣ :=
  PresentedGroup.toGroup (rels := orbifoldRels ε g α) (f := baseSign)
    fun _ h => lift_baseSign_eq_one h

/-- A word in the generators and `h` read in the orbifold group. -/
def toOrbifoldWord (ε : Bool) (g : ℕ) {r : ℕ} (α : Fin r → ℕ) :
    FreeGroup (Option (Gen ε g r)) →* OrbifoldGroup ε g α :=
  FreeGroup.lift fun a => a.elim 1 PresentedGroup.of

/-- On a word without `h` it is the class of the word. -/
theorem toOrbifoldWord_liftWord (W : FreeGroup (Gen ε g r)) :
    toOrbifoldWord ε g α (liftWord W) = PresentedGroup.mk _ W := by
  refine DFunLike.congr_fun (FreeGroup.ext_hom
    ((toOrbifoldWord ε g α).comp liftWord) (PresentedGroup.mk _) fun a => ?_) W
  simp [toOrbifoldWord, liftWord, PresentedGroup.of]

/-- The map from the group of the manifold to the orbifold group that forgets `h`. -/
def toOrbifold (ε : Bool) (g : ℕ) {r : ℕ} (α : Fin r → ℕ) (β : Fin r → ℤ) (b : ℤ) :
    SeifertGroup ε g α β b →* OrbifoldGroup ε g α :=
  PresentedGroup.toGroup (rels := seifertRels ε g α β b) (f := fun a => a.elim 1 PresentedGroup.of)
    (by
      have hh : toOrbifoldWord ε g α (fibreGen : FreeGroup (Option (Gen ε g r))) = 1 := by
        simp [toOrbifoldWord, fibreGen]
      rintro w (⟨a, rfl⟩ | rfl | ⟨i, rfl⟩) <;> show toOrbifoldWord ε g α _ = 1
      · simp [hh]
      · rw [map_mul, map_zpow, hh, one_zpow, mul_one, toOrbifoldWord_liftWord]
        exact PresentedGroup.one_of_mem (Set.mem_insert _ _)
      · rw [map_mul, map_zpow, hh, one_zpow, mul_one, toOrbifoldWord_liftWord]
        exact PresentedGroup.one_of_mem (Set.mem_insert_of_mem _ ⟨i, rfl⟩))

end NormalSurfaces.SeifertClass
