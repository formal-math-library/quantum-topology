/-
Cohomology groups of the open sets of a space with restrictions and Mayer-Vietoris sequences.
-/
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Topology.Sets.Opens

/-!
# Cohomological systems on open sets

A cohomological system assigns to every degree and every open set an abelian group, with
restriction maps and exact, natural Mayer-Vietoris sequences, and vanishes below some degree. The
cohomology of a bounded below complex of sheaves is one. A comparison along a continuous map is a
family of maps commuting with the restrictions and the connecting maps.

## Main definitions

* `TopCat.CohomologicalSystem`, `TopCat.CohomologicalSystem.Comparison`.
-/

universe v w u u'

open TopologicalSpace

namespace TopCat

/-- Groups attached to the open sets in every degree, with restriction maps and exact natural
Mayer-Vietoris sequences, zero below a fixed degree. -/
structure CohomologicalSystem (X : Type u) [TopologicalSpace X] where
  /-- The group in degree `i` of the open set `V`. -/
  H : ℤ → Opens X → Type w
  [addCommGroup : ∀ i V, AddCommGroup (H i V)]
  /-- Restriction to a smaller open set. -/
  res : ∀ (i : ℤ) {V W : Opens X}, V ≤ W → H i W →+ H i V
  res_self : ∀ (i : ℤ) {V : Opens X} (a : H i V), res i le_rfl a = a
  res_res : ∀ (i : ℤ) {U V W : Opens X} (h : U ≤ V) (h' : V ≤ W) (a : H i W),
    res i h (res i h' a) = res i (h.trans h') a
  /-- The connecting map. -/
  δ : ∀ (i : ℤ) (V W : Opens X), H i (V ⊓ W) →+ H (i + 1) (V ⊔ W)
  δ_res : ∀ (i : ℤ) {V V' W W' : Opens X} (hV : V' ≤ V) (hW : W' ≤ W) (a : H i (V ⊓ W)),
    res (i + 1) (sup_le_sup hV hW) (δ i V W a) = δ i V' W' (res i (inf_le_inf hV hW) a)
  exists_glue : ∀ (i : ℤ) (V W : Opens X) (a : H i V) (b : H i W),
    res i inf_le_left a = res i (inf_le_right : V ⊓ W ≤ W) b →
      ∃ c : H i (V ⊔ W), res i le_sup_left c = a ∧ res i le_sup_right c = b
  exists_δ_eq : ∀ (i : ℤ) (V W : Opens X) (c : H (i + 1) (V ⊔ W)),
    res (i + 1) le_sup_left c = 0 → res (i + 1) le_sup_right c = 0 → ∃ a, δ i V W a = c
  δ_eq_zero_iff : ∀ (i : ℤ) (V W : Opens X) (a : H i (V ⊓ W)),
    δ i V W a = 0 ↔ ∃ b c, res i inf_le_left b - res i (inf_le_right : V ⊓ W ≤ W) c = a
  eq_zero_bot : ∀ (i : ℤ) (a : H i ⊥), a = 0
  /-- The degree below which all groups vanish. -/
  bottom : ℤ
  eq_zero_below : ∀ (i : ℤ), i < bottom → ∀ (V : Opens X) (a : H i V), a = 0

namespace CohomologicalSystem

variable {X : Type u} {X' : Type u'} [TopologicalSpace X] [TopologicalSpace X']

/-- The group structure of a system in a degree on an open set. -/
instance (A : CohomologicalSystem.{w} X) (i : ℤ) (V : Opens X) : AddCommGroup (A.H i V) :=
  A.addCommGroup i V

/-- Maps from a system on `X` to one on `X'` along `g : X' → X`, commuting with restrictions and
connecting maps. -/
structure Comparison (A : CohomologicalSystem.{w} X) (B : CohomologicalSystem.{v} X')
    (g : C(X', X)) where
  /-- The map in degree `i` over an open set. -/
  app : ∀ (i : ℤ) (V : Opens X), A.H i V →+ B.H i (Opens.comap g V)
  app_res : ∀ (i : ℤ) {V W : Opens X} (h : V ≤ W) (a : A.H i W),
    app i V (A.res i h a) = B.res i (OrderHomClass.mono (Opens.comap g) h) (app i W a)
  app_δ : ∀ (i : ℤ) (V W : Opens X) (a : A.H i (V ⊓ W)),
    B.res (i + 1) (le_of_eq (map_sup (Opens.comap g) V W).symm) (app (i + 1) (V ⊔ W) (A.δ i V W a)) =
      B.δ i (Opens.comap g V) (Opens.comap g W)
        (B.res i (le_of_eq (map_inf (Opens.comap g) V W).symm) (app i (V ⊓ W) a))

end CohomologicalSystem

end TopCat
