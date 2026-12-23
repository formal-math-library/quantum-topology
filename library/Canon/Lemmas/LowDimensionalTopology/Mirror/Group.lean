/-
The group of a mirrored space: a group with a commuting involution for each of a family of
subgroups.
-/
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Coset.Basic

/-!
# Mirror groups

For a group `G` and a family of subgroups `H j` the mirror group adjoins to `G` one involution
for each `j`, commuting with `H j`.  For the boundary subgroups of a manifold it is the group of
the orbifold obtained by declaring the boundary a mirror.

## Main definitions

* `LowDimensionalTopology.MirrorGroup`: the group, with `incl` and `mirror`.
* `LowDimensionalTopology.MirrorGroup.toBase`: the retraction onto `G`, killing the mirrors.
* `LowDimensionalTopology.MirrorGroup.parity`: the character that counts the mirrors.
* `LowDimensionalTopology.MirrorGroup.lift`: the universal property.
-/

namespace LowDimensionalTopology

open Monoid

variable {G ι : Type*} [Group G] (H : ι → Subgroup G)

/-- The relators of the mirror group: squares of the new letters and their commutators with the
subgroups. -/
def mirrorRelators : Set (Coprod G (FreeGroup ι)) :=
  {x | ∃ j, x = Coprod.inr (FreeGroup.of j) * Coprod.inr (FreeGroup.of j)} ∪
    {x | ∃ j, ∃ h ∈ H j, x = Coprod.inl h * Coprod.inr (FreeGroup.of j) *
      (Coprod.inl h)⁻¹ * (Coprod.inr (FreeGroup.of j))⁻¹}

/-- The mirror group of a family of subgroups: `G` with one involution for each member,
commuting with that member. -/
abbrev MirrorGroup : Type _ :=
  Coprod G (FreeGroup ι) ⧸ Subgroup.normalClosure (mirrorRelators H)

namespace MirrorGroup

/-- The inclusion of `G` into its mirror group. -/
def incl : G →* MirrorGroup H :=
  (QuotientGroup.mk' _).comp Coprod.inl

/-- The involution adjoined for a member of the family. -/
def mirror (j : ι) : MirrorGroup H :=
  QuotientGroup.mk' _ (Coprod.inr (FreeGroup.of j))

/-- Each mirror is an involution. -/
@[simp] theorem mirror_mul_self (j : ι) : mirror H j * mirror H j = 1 := by
  simp only [mirror, ← map_mul]
  exact (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure (Or.inl ⟨j, map_mul ..⟩))

/-- Each mirror is its own inverse. -/
@[simp] theorem inv_mirror (j : ι) : (mirror H j)⁻¹ = mirror H j :=
  inv_eq_of_mul_eq_one_right (mirror_mul_self H j)

/-- A mirror commutes with its subgroup. -/
theorem commute_mirror {j : ι} {h : G} (hh : h ∈ H j) :
    Commute (incl H h) (mirror H j) := by
  rw [← commutatorElement_eq_one_iff_commute, commutatorElement_def]
  simp only [incl, mirror, MonoidHom.coe_comp, Function.comp_apply, ← map_mul, ← map_inv]
  exact (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure (Or.inr ⟨j, h, hh, rfl⟩))

variable {H} {L : Type*} [Group L]

/-- The homomorphism out of the mirror group given by a homomorphism on `G` and an involution
for each member that commutes with the image of that member. -/
def lift (f : G →* L) (r : ι → L) (hsq : ∀ j, r j * r j = 1)
    (hcomm : ∀ j, ∀ h ∈ H j, Commute (f h) (r j)) : MirrorGroup H →* L :=
  QuotientGroup.lift _ (Coprod.lift f (FreeGroup.lift r)) (Subgroup.normalClosure_le_normal (by
    rintro x (⟨j, rfl⟩ | ⟨j, h, hh, rfl⟩)
    · simp [hsq j]
    · simp [(hcomm j h hh).eq]))

/-- The lift extends the given homomorphism. -/
@[simp] theorem lift_incl (f : G →* L) (r : ι → L) (hsq : ∀ j, r j * r j = 1)
    (hcomm : ∀ j, ∀ h ∈ H j, Commute (f h) (r j)) (g : G) :
    lift f r hsq hcomm (incl H g) = f g := by
  simp [lift, incl]

/-- The lift sends the mirrors to the given involutions. -/
@[simp] theorem lift_mirror (f : G →* L) (r : ι → L) (hsq : ∀ j, r j * r j = 1)
    (hcomm : ∀ j, ∀ h ∈ H j, Commute (f h) (r j)) (j : ι) :
    lift f r hsq hcomm (mirror H j) = r j := by
  simp [lift, mirror]

/-- Homomorphisms out of the mirror group agree when they agree on `G` and on the mirrors. -/
@[ext high] theorem hom_ext {f g : MirrorGroup H →* L} (h₁ : f.comp (incl H) = g.comp (incl H))
    (h₂ : ∀ j, f (mirror H j) = g (mirror H j)) : f = g :=
  QuotientGroup.monoidHom_ext _ (Coprod.hom_ext h₁ (FreeGroup.ext_hom _ _ h₂))

variable (H)

/-- `G` and the mirrors generate the mirror group. -/
theorem closure_range_union :
    Subgroup.closure (Set.range (incl H) ∪ Set.range (mirror H)) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective _ x
  induction y using Coprod.induction_on with
  | inl g => exact Subgroup.subset_closure (Or.inl ⟨g, rfl⟩)
  | inr w =>
    induction w using FreeGroup.induction_on with
    | C1 => rw [map_one, map_one]; exact one_mem _
    | of j => exact Subgroup.subset_closure (Or.inr ⟨j, rfl⟩)
    | inv_of j h => rw [map_inv, map_inv]; exact inv_mem h
    | mul u v hu hv => rw [map_mul, map_mul]; exact mul_mem hu hv
  | mul u v hu hv => rw [map_mul]; exact mul_mem hu hv

/-- Induction in the mirror group along multiplication on the left by elements of `G` and by
mirrors. -/
theorem induction_left {P : MirrorGroup H → Prop} (x : MirrorGroup H) (one : P 1)
    (incl_mul : ∀ g x, P x → P (incl H g * x))
    (mirror_mul : ∀ j x, P x → P (mirror H j * x)) : P x := by
  have hx : x ∈ Subgroup.closure (Set.range (incl H) ∪ Set.range (mirror H)) :=
    (closure_range_union H).symm ▸ Subgroup.mem_top x
  refine Subgroup.closure_induction_left (p := fun y _ => P y) one ?_ ?_ hx
  · rintro s (⟨g, rfl⟩ | ⟨j, rfl⟩) y _ hy
    exacts [incl_mul g y hy, mirror_mul j y hy]
  · rintro s (⟨g, rfl⟩ | ⟨j, rfl⟩) y _ hy
    · rw [← map_inv]
      exact incl_mul g⁻¹ y hy
    · rw [inv_mirror]
      exact mirror_mul j y hy

/-- The retraction of the mirror group onto `G` that kills the mirrors. -/
def toBase : MirrorGroup H →* G :=
  lift (MonoidHom.id G) (fun _ => 1) (fun _ => one_mul 1) fun _ _ _ => Commute.one_right _

/-- The retraction fixes `G`. -/
@[simp] theorem toBase_incl (g : G) : toBase H (incl H g) = g :=
  lift_incl ..

/-- The retraction kills the mirrors. -/
@[simp] theorem toBase_mirror (j : ι) : toBase H (mirror H j) = 1 :=
  lift_mirror ..

/-- `G` embeds in its mirror group. -/
theorem injective_incl : Function.Injective (incl H) :=
  Function.LeftInverse.injective (toBase_incl H)

/-- The character of the mirror group that is trivial on `G` and one on every mirror. -/
def parity : MirrorGroup H →* Multiplicative (ZMod 2) :=
  lift 1 (fun _ => Multiplicative.ofAdd 1) (fun _ => by decide) fun _ _ _ => Commute.one_left _

/-- The character is trivial on `G`. -/
@[simp] theorem parity_incl (g : G) : parity H (incl H g) = 1 := by
  simp [parity]

/-- The character is nontrivial on every mirror. -/
@[simp] theorem parity_mirror (j : ι) : parity H (mirror H j) = Multiplicative.ofAdd 1 :=
  lift_mirror ..

end MirrorGroup

end LowDimensionalTopology
