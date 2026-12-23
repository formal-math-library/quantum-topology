/-
The component of a tetrahedron in a triangulation as a component of its face pairing graph.
-/
import Canon.Published2.GluingComponents
import Canon.Published3.Triangulation.GluingComponent

/-!
# Components of triangulations

* `Published3.componentTetrahedra_eq`: the tetrahedra in the component of a tetrahedron are those
  that the face pairing graph joins to it.
* `Published3.gluingComponent_eq_restrict`: the component is the restriction of the triangulation to
  these tetrahedra.
-/

open Published2.GluingComponents

namespace Published3

variable {τ : Type*} (g : TetrahedralGluing τ) (t : τ)

/-- The tetrahedra in the component of `t` are those that the face pairing graph joins to `t`. -/
theorem componentTetrahedra_eq :
    componentTetrahedra g t = {s | (facePairingGraph g).Reachable t s} := by
  have h : (fun s s' => ∃ a : Fin 4, (g.partner (s, a)).1 = s') = (facePairingGraph g).Adj := by
    ext s s'
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨_, ⟨(s, a), rfl⟩, rfl⟩
    · rintro ⟨_, ⟨f, rfl⟩, h⟩
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 h
      exacts [⟨f.2, rfl⟩, ⟨(g.partner f).2, congrArg Prod.fst (g.partner_partner f)⟩]
  exact Set.ext fun s => (h ▸ Iff.rfl : _ ↔ Relation.ReflTransGen _ t s).trans
    (and_iff_right (Set.mem_univ t)).symm

/-- The component of a tetrahedron is the restriction of the triangulation to the tetrahedra that
are reached from it through glued faces. -/
theorem gluingComponent_eq_restrict :
    gluingComponent g t = restrict g (componentTetrahedra g t) fun f hf => hf.tail ⟨f.2, rfl⟩ :=
  rfl

end Published3
