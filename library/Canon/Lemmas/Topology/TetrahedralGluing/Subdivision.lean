/-
The barycentric subdivision of a gluing of tetrahedra.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.MoveSequences

/-!
# Barycentric subdivision of a gluing

The subdivision has a tetrahedron for each tetrahedron and ordering of its labels, whose label
`j` stands for the barycentre of the first `j + 1` labels in that order.  All its vertex maps are
the identity: the dimension of the subdivided cell colours the vertices, so that the four
vertices of every tetrahedron are different points.
-/

universe u

open Equiv

namespace TetrahedralGluing

variable {σ : Type u} (G : TetrahedralGluing σ)

/-- The neighbour of a flag across its face `k`: exchange two consecutive labels, or cross the
face of the original tetrahedron. -/
def flagStep (k : Fin 4) (x : σ × Perm (Fin 4)) : σ × Perm (Fin 4) :=
  if k = 3 then ((G.partner (x.1, x.2 3)).1, G.vertexMap (x.1, x.2 3) * x.2)
  else (x.1, x.2 * swap k (k + 1))

/-- Crossing a face of a flag twice leads back. -/
theorem flagStep_flagStep (k : Fin 4) (x : σ × Perm (Fin 4)) :
    G.flagStep k (G.flagStep k x) = x := by
  by_cases hk : k = 3
  · have h : ((G.partner (x.1, x.2 3)).1, (G.vertexMap (x.1, x.2 3) * x.2) 3) =
        G.partner (x.1, x.2 3) :=
      Prod.ext rfl (G.vertexMap_self (x.1, x.2 3))
    simp only [flagStep, hk, if_true]
    rw [h, G.partner_partner, G.vertexMap_partner]
    simp [← mul_assoc]
  · simp [flagStep, hk, mul_assoc]

/-- A flag is not its own neighbour. -/
theorem flagStep_ne (k : Fin 4) (x : σ × Perm (Fin 4)) : G.flagStep k x ≠ x := by
  intro h
  by_cases hk : k = 3
  · simp only [flagStep, hk, if_true, Prod.ext_iff] at h
    have hm : G.vertexMap (x.1, x.2 3) = 1 := mul_eq_right.1 h.2
    refine G.partner_ne (x.1, x.2 3) (Prod.ext h.1 ?_)
    rw [← G.vertexMap_self (x.1, x.2 3), hm]
    rfl
  · simp only [flagStep, hk, if_false, Prod.ext_iff, mul_eq_left, swap_eq_one_iff] at h
    exact (by decide : ∀ k : Fin 4, k ≠ k + 1) k h.2

/-- The barycentric subdivision of a gluing. -/
def subdivision : TetrahedralGluing (σ × Perm (Fin 4)) where
  partner f := (G.flagStep f.2 f.1, f.2)
  vertexMap _ := 1
  partner_partner f := by simp [G.flagStep_flagStep]
  partner_ne f h := G.flagStep_ne f.2 f.1 (congrArg Prod.fst h)
  vertexMap_self _ := rfl
  vertexMap_partner _ := by simp

/-- In a gluing all of whose vertex maps are the identity the barycentric coordinates are
functions on the glued space, so that different labels of tetrahedra are different vertices. -/
theorem eq_of_vertex_eq_of_vertexMap_one (hG : ∀ f, G.vertexMap f = 1) {s t : σ} {a b : Fin 4}
    (h : G.vertex s a = G.vertex t b) : a = b := by
  have key : ∀ p q : Σ _ : σ, stdSimplex ℝ (Fin 4), Relation.EqvGen G.Glued p q → p.2 = q.2 := by
    intro p q hpq
    induction hpq with
    | rel p q hpq =>
      obtain ⟨c, -, -, hc⟩ := hpq
      ext i
      simpa [hG] using (hc i).symm
    | refl p => rfl
    | symm p q _ ih => exact ih.symm
    | trans p q r _ _ ih ih' => exact ih.trans ih'
  have := congrArg (fun y : stdSimplex ℝ (Fin 4) => (y : Fin 4 → ℝ) a) (key _ _ (Quot.eq.1 h))
  by_contra hab
  simp [hab] at this

end TetrahedralGluing
