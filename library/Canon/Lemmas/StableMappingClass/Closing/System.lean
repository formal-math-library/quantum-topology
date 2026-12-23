/-
Groups with forgetting and doubling maps over a base group, as in the capping resolution.
-/
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Fin.SuccPred

/-!
# Capping systems

The data of the resolution of the mapping class group of a closed surface: groups `G p` (mapping
classes of the surface with `p + 1` numbered holes) over a group `Q`, with the maps `face p i`
filling the hole `i`, `deg p i` doubling the hole `i`, and the maps keeping one hole, or one hole
and the last.  `G (p + 1)` is also seen over `G p` by filling its last hole, and over `G 0` by
keeping it.
-/

namespace StableMappingClass.Closing

/-- Groups over `Q` with forgetting and doubling maps satisfying the simplicial identities. -/
structure CappingSystem (Q : Type) [Group Q] where
  /-- The group with `p + 1` holes. -/
  G : ℕ → Type
  /-- Its group structure. -/
  [grp : ∀ p, Group (G p)]
  /-- The projection to the base group. -/
  π : ∀ p, G p →* Q
  /-- Filling the hole `i`. -/
  face : ∀ p, Fin (p + 2) → (G (p + 1) →* G p)
  /-- Doubling the hole `i`. -/
  deg : ∀ p, Fin (p + 1) → (G p →* G (p + 1))
  /-- Keeping the hole `k` only. -/
  keep : ∀ p, Fin (p + 1) → (G p →* G 0)
  /-- Keeping the hole `k` and the last of `p + 2` holes. -/
  keepLast : ∀ p, Fin (p + 1) → (G (p + 1) →* G 1)
  π_face : ∀ p i, (π p).comp (face p i) = π (p + 1)
  π_deg : ∀ p i, (π (p + 1)).comp (deg p i) = π p
  π_keep : ∀ p k, (π 0).comp (keep p k) = π p
  face_face : ∀ p (i j : Fin (p + 2)), i ≤ j →
    (face p i).comp (face (p + 1) j.succ) = (face p j).comp (face (p + 1) i.castSucc)
  face_deg_lt : ∀ p (i : Fin (p + 2)) (j : Fin (p + 1)), i ≤ j.castSucc →
    (face (p + 1) i.castSucc).comp (deg (p + 1) j.succ) = (deg p j).comp (face p i)
  face_deg_self : ∀ p (j : Fin (p + 1)), (face p j.castSucc).comp (deg p j) = MonoidHom.id (G p)
  face_deg_succ : ∀ p (j : Fin (p + 1)), (face p j.succ).comp (deg p j) = MonoidHom.id (G p)
  face_deg_gt : ∀ p (i : Fin (p + 2)) (j : Fin (p + 1)), j.castSucc < i →
    (face (p + 1) i.succ).comp (deg (p + 1) j.castSucc) = (deg p j).comp (face p i)
  keep_zero : keep 0 0 = MonoidHom.id (G 0)
  keep_face : ∀ p (i : Fin (p + 2)) (k : Fin (p + 1)),
    (keep p k).comp (face p i) = keep (p + 1) (i.succAbove k)
  keep_deg : ∀ p (i : Fin (p + 1)), (keep (p + 1) i.castSucc).comp (deg p i) = keep p i
  keepLast_face : ∀ p (i : Fin (p + 2)) (k : Fin (p + 1)),
    (keepLast p k).comp (face (p + 1) i.castSucc) = keepLast (p + 1) (i.succAbove k)
  face_one_keepLast : ∀ p k,
    (face 0 1).comp (keepLast p k) = (keep p k).comp (face p (Fin.last (p + 1)))
  face_zero_keepLast : ∀ p k,
    (face 0 0).comp (keepLast p k) = keep (p + 1) (Fin.last (p + 1))

instance instCappingSystemGroup {Q : Type} [Group Q] (S : CappingSystem Q) (p : ℕ) :
    Group (S.G p) :=
  S.grp p

end StableMappingClass.Closing
