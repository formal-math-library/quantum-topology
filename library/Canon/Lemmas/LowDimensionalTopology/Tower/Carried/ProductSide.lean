/-
The side of a lifted surface that lifts a product.
-/
import Canon.Lemmas.Covering.Existence
import Canon.Lemmas.Covering.GaugeClassesFinite
import Canon.Lemmas.Covering.UniversalCoverPaths

/-!
# The product side of a lifted surface

A lifted point of a space with a transport is a point with a value, moved along paths by the
transport.  A closed set is a product side of a surface in it when it is open off the surface and
every path in it between points of the surface can be pushed into the surface.  Then the lifts of
the set over one lift of the surface meet the lifts of the surface in that lift only, are left or
entered only through it, and are kept by the translations that keep it.

## Main definitions and results

* `LowDimensionalTopology.Tower.IsProductSide`: the product side.
* `LowDimensionalTopology.Tower.LiftedIn`: the lifted points over a set joined to a given one.
* `LowDimensionalTopology.Tower.IsProductSide.liftedIn_iff`: the lifted side meets one lift of the surface.
* `LowDimensionalTopology.Tower.IsProductSide.liftedIn_iff_of_path`: paths off the surface keep the side.
* `LowDimensionalTopology.Tower.IsProductSide.liftedIn_iff_of_mem`: translations keeping the lift keep the
  side.
-/

open Set
open scoped unitInterval

namespace LowDimensionalTopology.Tower

variable {U G : Type*} [TopologicalSpace U] [Group G] {T : PathTransport U G} {W S : Set U}

/-- A closed set around a surface, open off it, whose paths between points of the surface can be
pushed into the surface. -/
structure IsProductSide (W S : Set U) : Prop where
  /-- It holds the surface. -/
  subset : S ⊆ W
  /-- It is closed. -/
  isClosed : IsClosed W
  /-- It is open off the surface. -/
  isOpen_diff : IsOpen (W \ S)
  /-- Its paths between points of the surface push into the surface. -/
  push : ∀ {a b : U} (γ : Path a b), (∀ t, γ t ∈ W) → a ∈ S → b ∈ S →
    ∃ γ' : Path a b, (∀ t, γ' t ∈ S) ∧ γ.Homotopic γ'

/-- The lifted points over `W` that a path in `W` joins to the lifted point `(s, k)`. -/
def LiftedIn (T : PathTransport U G) (W : Set U) (s : U) (k : G) (p : U) (c : G) : Prop :=
  ∃ ρ : Path s p, (∀ t, ρ t ∈ W) ∧ k * T.toFun ρ = c

/-- Joined lifted points lie over the set. -/
theorem LiftedIn.mem {s p : U} {k c : G} (h : LiftedIn T W s k p c) : p ∈ W := by
  obtain ⟨ρ, hρ, -⟩ := h
  exact ρ.target ▸ hρ 1

/-- A path in the set moves a joined point to a joined point. -/
theorem LiftedIn.trans {s p q : U} {k c : G} (h : LiftedIn T W s k p c) (γ : Path p q)
    (hγ : ∀ t, γ t ∈ W) : LiftedIn T W s k q (c * T.toFun γ) := by
  obtain ⟨ρ, hρ, rfl⟩ := h
  refine ⟨ρ.trans γ, fun t => ?_, by rw [T.map_trans, mul_assoc]⟩
  rw [Path.trans_apply]
  split_ifs
  exacts [hρ _, hγ _]

namespace IsProductSide

variable (hW : IsProductSide W S) {s : U} {k : G}
include hW

/-- **The lifted side meets one lift of the surface.** -/
theorem liftedIn_iff (hs : s ∈ S) {p : U} (hp : p ∈ S) {c : G} :
    LiftedIn T W s k p c ↔ LiftedIn T S s k p c := by
  refine ⟨fun ⟨ρ, hρ, e⟩ => ?_, fun ⟨ρ, hρ, e⟩ => ⟨ρ, fun t => hW.subset (hρ t), e⟩⟩
  obtain ⟨ρ', hρ', hhom⟩ := hW.push ρ hρ hs hp
  exact ⟨ρ', hρ', by rw [← T.map_homotopic hhom, e]⟩

/-- A path off the surface that starts in the side stays in it. -/
theorem path_mem {p q : U} (hp : p ∈ W) (γ : Path p q) (hγ : ∀ t, γ t ∉ S) (t : I) : γ t ∈ W := by
  have hclopen : IsClopen (γ ⁻¹' W) := by
    refine ⟨hW.isClosed.preimage γ.continuous, ?_⟩
    have : γ ⁻¹' W = γ ⁻¹' (W \ S) := Set.ext fun t => ⟨fun h => ⟨h, hγ t⟩, fun h => h.1⟩
    exact this ▸ hW.isOpen_diff.preimage γ.continuous
  exact (hclopen.eq_univ ⟨0, by simpa using hp⟩).ge (mem_univ t)

/-- **A path off the surface keeps the side.** -/
theorem liftedIn_iff_of_path {p q : U} (γ : Path p q) (hγ : ∀ t, γ t ∉ S) {c : G} :
    LiftedIn T W s k p c ↔ LiftedIn T W s k q (c * T.toFun γ) := by
  refine ⟨fun h => h.trans γ (hW.path_mem h.mem γ hγ), fun h => ?_⟩
  have hγ' : ∀ t, γ.symm t ∉ S := fun t => by simpa using hγ (unitInterval.symm t)
  have := h.trans γ.symm (hW.path_mem h.mem γ.symm hγ')
  rwa [T.toFun_symm, mul_inv_cancel_right] at this

/-- **Translations that keep the lift of the surface keep the side.** -/
theorem liftedIn_iff_of_mem {a : G} (ha : LiftedIn T S s k s (a * k)) {p : U} {c : G} :
    LiftedIn T W s k p (a * c) ↔ LiftedIn T W s k p c := by
  obtain ⟨β, hβ, hβe⟩ := ha
  have key : ∀ (β : Path s s), (∀ t, β t ∈ S) → ∀ {c d : G}, k * T.toFun β = d * k →
      LiftedIn T W s k p c → LiftedIn T W s k p (d * c) := by
    rintro β hβ c d hd ⟨ρ, hρ, rfl⟩
    refine ⟨β.trans ρ, fun t => ?_, by rw [T.map_trans, ← mul_assoc, hd, mul_assoc]⟩
    rw [Path.trans_apply]
    split_ifs
    exacts [hW.subset (hβ _), hρ _]
  refine ⟨fun h => ?_, key β hβ hβe⟩
  have hd : k * T.toFun β.symm = a⁻¹ * k := by
    rw [T.toFun_symm, eq_inv_mul_iff_mul_eq, ← mul_assoc, ← hβe, mul_inv_cancel_right]
  simpa using key β.symm (fun t => by simpa using hβ (unitInterval.symm t)) hd h

end IsProductSide

end LowDimensionalTopology.Tower
