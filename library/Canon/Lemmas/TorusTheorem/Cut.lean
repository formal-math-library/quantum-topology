/-
Cuts of a set on which a group acts, relative to a subgroup.
-/
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# Cuts of the boundary set of a group

A group `G` acts on a set `W`, to be thought of as the boundary planes over a 3-manifold with
fundamental group `G`. A set `Z` of planes is a cut for a subgroup `H` when it is invariant
under `H` and, for any two planes, only finitely many cosets of `H` carry them to different
sides. These are the relatively almost invariant sets of Scott and Swarup, with the planes in
place of the cosets of the peripheral subgroups.

## Main definitions

* `TorusTheorem.IsCut`: cuts for a subgroup.
* `TorusTheorem.IsPlaneSystem`: what the proof of the torus theorem uses of a group of a
  3-manifold with boundary tori and of its planes.
-/

open Set
open scoped Pointwise

namespace TorusTheorem

variable {G W : Type*} [Group G] [MulAction G W]

/-- The set `Z` is invariant under `H`, and two points are separated by it after translation by
finitely many cosets of `H` only. -/
def IsCut (H : Subgroup G) (Z : Set W) : Prop :=
  (∀ h ∈ H, ∀ w, h • w ∈ Z ↔ w ∈ Z) ∧
    ∀ w w', ∃ F : Finset G, ∀ g : G, ¬(g • w ∈ Z ↔ g • w' ∈ Z) → ∃ f ∈ F, g * f⁻¹ ∈ H

variable (G W) in
/-- What the torus theorem uses of the fundamental group of an irreducible 3-manifold with
boundary tori, acting on the planes over the boundary: the group is torsion-free, planes have
stabilisers free abelian of rank two, cuts for cyclic subgroups are trivial, cuts for a free
abelian subgroup of rank two exist and are unique up to the side, and an element that commutes
with such a subgroup keeps each of its cuts. -/
structure IsPlaneSystem : Prop where
  torsion_free : ∀ g : G, g ≠ 1 → ¬ IsOfFinOrder g
  stabilizer_equiv : ∀ w : W,
    Nonempty (MulAction.stabilizer G w ≃* Multiplicative (ℤ × ℤ))
  eq_empty_or_univ : ∀ (H : Subgroup G) [IsCyclic H] (Z : Set W), IsCut H Z → Z = ∅ ∨ Z = univ
  eq_or_eq_compl : ∀ (A : Subgroup G), A ≃* Multiplicative (ℤ × ℤ) → ∀ Z Z' : Set W,
    IsCut A Z → IsCut A Z' → Z.Nonempty → Z ≠ univ → Z'.Nonempty → Z' ≠ univ → Z' = Z ∨ Z' = Zᶜ
  smul_mem_iff : ∀ (A : Subgroup G), A ≃* Multiplicative (ℤ × ℤ) → ∀ Z : Set W, IsCut A Z →
    ∀ c : G, (∀ a ∈ A, c * a = a * c) → ∀ w, c • w ∈ Z ↔ w ∈ Z
  exists_isCut : ∀ (A : Subgroup G), A ≃* Multiplicative (ℤ × ℤ) →
    ∃ Z : Set W, IsCut A Z ∧ Z.Nonempty ∧ Z ≠ univ

namespace IsCut

variable {H K : Subgroup G} {Z Z' : Set W}

/-- A cut is invariant under its subgroup. -/
theorem smul_mem (hZ : IsCut H Z) {h : G} (hh : h ∈ H) (w : W) : h • w ∈ Z ↔ w ∈ Z :=
  hZ.1 h hh w

/-- The subgroup of a cut fixes it. -/
theorem smul_eq (hZ : IsCut H Z) {h : G} (hh : h ∈ H) : h • Z = Z := by
  ext w
  rw [mem_smul_set_iff_inv_smul_mem, hZ.smul_mem (H.inv_mem hh)]

/-- The empty set is a cut. -/
protected theorem empty (H : Subgroup G) : IsCut H (∅ : Set W) :=
  ⟨fun _ _ _ => Iff.rfl, fun _ _ => ⟨∅, fun _ hg => (hg Iff.rfl).elim⟩⟩

/-- The other side of a cut is a cut. -/
protected theorem compl (hZ : IsCut H Z) : IsCut H Zᶜ := by
  refine ⟨fun h hh w => not_congr (hZ.smul_mem hh w), fun w w' => ?_⟩
  obtain ⟨F, hF⟩ := hZ.2 w w'
  exact ⟨F, fun g hg => hF g fun he => hg (not_congr he)⟩

/-- Two cuts meet in a cut. -/
protected theorem inter (hZ : IsCut H Z) (hZ' : IsCut H Z') : IsCut H (Z ∩ Z') := by
  classical
  refine ⟨fun h hh w => and_congr (hZ.smul_mem hh w) (hZ'.smul_mem hh w), fun w w' => ?_⟩
  obtain ⟨F, hF⟩ := hZ.2 w w'
  obtain ⟨F', hF'⟩ := hZ'.2 w w'
  refine ⟨F ∪ F', fun g hg => ?_⟩
  by_cases hA : g • w ∈ Z ↔ g • w' ∈ Z
  · obtain ⟨f, hf, hgf⟩ := hF' g fun hB => hg (and_congr hA hB)
    exact ⟨f, Finset.mem_union_right F hf, hgf⟩
  · obtain ⟨f, hf, hgf⟩ := hF g hA
    exact ⟨f, Finset.mem_union_left F' hf, hgf⟩

/-- Two cuts unite in a cut. -/
protected theorem union (hZ : IsCut H Z) (hZ' : IsCut H Z') : IsCut H (Z ∪ Z') := by
  simpa [compl_inter] using (hZ.compl.inter hZ'.compl).compl

/-- A cut for a subgroup is one for each of its subgroups of finite index. -/
theorem of_relIndex_ne_zero (hZ : IsCut H Z) (hKH : K ≤ H) (hi : K.relIndex H ≠ 0) :
    IsCut K Z := by
  classical
  have : (K.subgroupOf H).FiniteIndex := ⟨hi⟩
  refine ⟨fun h hh => hZ.smul_mem (hKH hh), fun w w' => ?_⟩
  obtain ⟨F, hF⟩ := hZ.2 w w'
  have := Fintype.ofFinite (H ⧸ K.subgroupOf H)
  let R : Finset G := (Finset.univ : Finset (H ⧸ K.subgroupOf H)).image
    fun q => (((q.out : H) : G))⁻¹
  refine ⟨(R ×ˢ F).image fun p => p.1 * p.2, fun g hg => ?_⟩
  obtain ⟨f, hf, hgf⟩ := hF g hg
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (K.subgroupOf H) (⟨g * f⁻¹, hgf⟩⁻¹ : H)
  refine ⟨((((QuotientGroup.mk (⟨g * f⁻¹, hgf⟩⁻¹ : H) : H ⧸ K.subgroupOf H).out : H) : G))⁻¹ * f,
    Finset.mem_image.2 ⟨(_, f), Finset.mem_product.2
      ⟨Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩, hf⟩, rfl⟩, ?_⟩
  rw [hk]
  have : ((k : H) : G) ∈ K := k.2
  simpa [mul_assoc] using this

/-- A cut for a subgroup of finite index that is invariant under a larger group is a cut for
that group. -/
theorem mono (hZ : IsCut K Z) (hKH : K ≤ H) (hinv : ∀ h ∈ H, ∀ w, h • w ∈ Z ↔ w ∈ Z) :
    IsCut H Z :=
  ⟨hinv, fun w w' => (hZ.2 w w').imp fun _ hF g hg =>
    (hF g hg).imp fun _ hf => ⟨hf.1, hKH hf.2⟩⟩

/-- A translate of a cut is a cut for the conjugate subgroup. -/
protected theorem smul (hZ : IsCut H Z) (a : G) :
    IsCut (H.map (MulAut.conj a).toMonoidHom) (a • Z) := by
  classical
  refine ⟨?_, fun w w' => ?_⟩
  · rintro _ ⟨h, hh, rfl⟩ w
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, mem_smul_set_iff_inv_smul_mem,
      smul_smul]
    rw [show a⁻¹ * (a * h * a⁻¹) = h * a⁻¹ by group, mul_smul]
    exact hZ.smul_mem hh _
  · obtain ⟨F, hF⟩ := hZ.2 w w'
    refine ⟨F.image (a * ·), fun g hg => ?_⟩
    simp only [mem_smul_set_iff_inv_smul_mem, smul_smul] at hg
    obtain ⟨f, hf, hgf⟩ := hF (a⁻¹ * g) hg
    exact ⟨a * f, Finset.mem_image_of_mem _ hf, a⁻¹ * g * f⁻¹, hgf, by simp [mul_assoc]⟩

end IsCut

/-- A single point is a cut for its stabiliser. -/
theorem isCut_singleton (w : W) : IsCut (MulAction.stabilizer G w) ({w} : Set W) := by
  classical
  refine ⟨fun h hh w' => ?_, fun a b => ?_⟩
  · simp only [mem_singleton_iff]
    exact ⟨fun e => MulAction.injective h (e.trans hh.symm), fun e => e ▸ hh⟩
  let pick : W → G := fun v => if h : ∃ g : G, g • v = w then h.choose else 1
  have hpick : ∀ (v : W) (g : G), g • v = w → g * (pick v)⁻¹ ∈ MulAction.stabilizer G w := by
    intro v g hg
    have h : ∃ g : G, g • v = w := ⟨g, hg⟩
    have hc : pick v • v = w := by simpa only [pick, dif_pos h] using h.choose_spec
    rw [MulAction.mem_stabilizer_iff, mul_smul]
    conv_lhs => rw [← hc, inv_smul_smul, hg]
  refine ⟨{pick a, pick b}, fun g hg => ?_⟩
  simp only [mem_singleton_iff] at hg
  by_cases ha : g • a = w
  · exact ⟨pick a, by simp, hpick a g ha⟩
  · exact ⟨pick b, by simp, hpick b g (by_contra fun hb => hg (iff_of_false ha hb))⟩

end TorusTheorem
