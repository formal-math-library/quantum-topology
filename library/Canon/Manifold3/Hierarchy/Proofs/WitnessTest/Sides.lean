/-
The sides of a list sorted by marked pairs of labels.
-/
import Canon.Lemmas.NormalSurfaces.Decide.Classes
import Canon.Lemmas.NormalSurfaces.Decide.NonLinkSearch
import Canon.Manifold3.TopologicalHaken.Proofs.BoundaryTest.BoundaryList

/-!
# Old and new sides

The sides of a cut list split into those all whose pairs of labels are marked, which lie in the
boundary before the cut, and the others, which lie in the two copies of the surface.  Each kind
forms a list of triangles.

## Main definitions and results

* `NormalSurfaces.Haken.Hierarchy.sideTriples`, `oldSides`, `newSides`, with their computability.
-/

open NormalSurface TetrahedralGluing Manifold3

namespace NormalSurfaces.Haken.Hierarchy

/-- The sides of a list, as lists of three increasing labels. -/
def sideTriples (c : ℕ × List (List ℕ)) : List (List ℕ) :=
  ((List.range (c.1 + 1)).flatMap fun a => (List.range (c.1 + 1)).flatMap fun b =>
    (List.range (c.1 + 1)).map fun e => [a, b, e]).filter fun u =>
      isSide c (u.getD 0 0) (u.getD 1 0) (u.getD 2 0)

/-- All pairs of labels of a member are marked. -/
def isMarkedMember (z : List (ℕ × ℕ)) (u : List ℕ) : Bool :=
  u.all fun a => u.all fun b => decide (a = b) || z.any fun p => decide (p = (a, b))

/-- The sides with all pairs marked. -/
def oldSides (c : ℕ × List (List ℕ)) (z : List (ℕ × ℕ)) : ℕ × List (List ℕ) :=
  (c.1, (sideTriples c).filter fun u => isMarkedMember z u)

/-- The sides with a pair that is not marked. -/
def newSides (c : ℕ × List (List ℕ)) (z : List (ℕ × ℕ)) : ℕ × List (List ℕ) :=
  (c.1, (sideTriples c).filter fun u => !isMarkedMember z u)

/-- A listed triple is three increasing labels in one tetrahedron only. -/
theorem mem_sideTriples {c : ℕ × List (List ℕ)} {u : List ℕ} :
    u ∈ sideTriples c ↔ ∃ a b e, a ≤ c.1 ∧ b ≤ c.1 ∧ e ≤ c.1 ∧ isSide c a b e = true ∧
      u = [a, b, e] := by
  simp only [sideTriples, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range,
    Nat.lt_succ_iff]
  constructor
  · rintro ⟨⟨a, ha, b, hb, e, he, rfl⟩, h⟩
    exact ⟨a, b, e, ha, hb, he, by simpa using h, rfl⟩
  · rintro ⟨a, b, e, ha, hb, he, h, rfl⟩
    exact ⟨⟨a, ha, b, hb, e, he, rfl⟩, by simpa using h⟩

section Computability

open Primrec

/-- The sides are primitive recursive. -/
theorem primrec_sideTriples : Primrec sideTriples := by
  have hn : Primrec fun c : ℕ × List (List ℕ) => List.range (c.1 + 1) :=
    list_range.comp (succ.comp fst)
  have h : ∀ k, Primrec fun q : (ℕ × List (List ℕ)) × List ℕ => q.2.getD k 0 := fun k =>
    (list_getD 0).comp snd (const k)
  exact primrec_list_filter
    (list_flatMap hn (list_flatMap (hn.comp fst) (list_map (hn.comp (fst.comp fst))
      (list_cons.comp (snd.comp (fst.comp fst)) (list_cons.comp (snd.comp fst)
        (list_cons.comp snd (const [])))).to₂).to₂).to₂)
    (primrec_isSide fst (h 0) (h 1) (h 2)).to₂

/-- The test of marked members is primitive recursive. -/
theorem primrec_isMarkedMember : Primrec₂ isMarkedMember :=
  (primrec_list_all snd (primrec_list_all (snd.comp fst) (Primrec.or.comp
    (Primrec.eq.comp (snd.comp fst) snd).decide
    (primrec_list_any (fst.comp (fst.comp fst))
      (Primrec.eq.comp snd (Primrec.pair (snd.comp (fst.comp fst)) (snd.comp fst))).decide.to₂)).to₂
    ).to₂).to₂

/-- The old sides are primitive recursive. -/
theorem primrec_oldSides : Primrec₂ oldSides :=
  (Primrec.pair (fst.comp fst) (primrec_list_filter (primrec_sideTriples.comp fst)
    (primrec_isMarkedMember.comp (snd.comp fst) snd).to₂)).to₂

/-- The new sides are primitive recursive. -/
theorem primrec_newSides : Primrec₂ newSides :=
  (Primrec.pair (fst.comp fst) (primrec_list_filter (primrec_sideTriples.comp fst)
    (Primrec.not.comp (primrec_isMarkedMember.comp (snd.comp fst) snd)).to₂)).to₂

end Computability

end NormalSurfaces.Haken.Hierarchy
