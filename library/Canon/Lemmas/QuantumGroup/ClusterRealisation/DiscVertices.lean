/-
The vertices of the quiver of the punctured disc with two marked points as glued vertices.
-/
import Canon.QuantumGroup.ClusterRealisation

/-!
# The vertices of the `D_n`-quiver as glued vertices of two triangles

The disc with one puncture and two marked points is made of two triangles, which are glued along
their two sides at the puncture.  The vertices of the `D_n`-quiver are the vertices of the two
triangles, where glued points are one vertex.

## Main results

* `QuantumGroup.ClusterRealisation.exists_quot_equiv_discVertex`: the bijection.
-/

namespace QuantumGroup.ClusterRealisation

open Cluster

/-- **The vertices of the `D_n`-quiver are the vertices of the two triangles after gluing.**  A
point of the side `AC` of one triangle is glued to the point of the side `AB` of the other one at
the same distance from the corner `A`, the puncture. -/
theorem exists_quot_equiv_discVertex (n : ℕ) :
    ∃ e : Quot (fun a b : Bool × TriangleVertex (n + 1) =>
        b.1 = !a.1 ∧ a.2.y = 0 ∧ b.2.z = 0 ∧ a.2.x = b.2.x) ≃ DiscVertex n,
      ∀ s p, e (Quot.mk _ (s, p)) = discLabel n s p := by
  have h₀ (a : DiscVertex n) : discLabel n a.side a.point = a := dif_pos a.pos
  refine ⟨Equiv.ofBijective (Quot.lift (fun a => discLabel n a.1 a.2) ?_)
    ⟨?_, fun a => ⟨Quot.mk _ (a.side, a.point), h₀ a⟩⟩, fun s p => rfl⟩
  · rintro ⟨s, p⟩ ⟨_, q⟩ ⟨rfl, hp, hq, h⟩
    dsimp only at hp hq h
    have hp' := p.valid
    have hq' := q.valid
    have hp₀ : ¬ 0 < p.y := by omega
    have hq₀ : 0 < q.y := by omega
    refine (dif_neg hp₀).trans ((dif_pos hq₀).trans ?_).symm
    exact DiscVertex.ext rfl (TriangleVertex.ext (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; omega))
  · have h (s) (p : TriangleVertex (n + 1)) :
        Quot.mk (fun a b : Bool × TriangleVertex (n + 1) =>
          b.1 = !a.1 ∧ a.2.y = 0 ∧ b.2.z = 0 ∧ a.2.x = b.2.x) (s, p) =
        Quot.mk _ ((discLabel n s p).side, (discLabel n s p).point) := by
      by_cases hp : 0 < p.y
      · rw [h₀ ⟨s, p, hp⟩]
      · refine Quot.sound ?_
        rw [discLabel, dif_neg hp]
        exact ⟨rfl, Nat.eq_zero_of_not_pos hp, Nat.eq_zero_of_not_pos hp, rfl⟩
    rintro ⟨s, p⟩ ⟨s', p'⟩ e
    exact (h s p).trans ((congrArg (fun a : DiscVertex n => Quot.mk _ (a.side, a.point)) e).trans
      (h s' p').symm)

end QuantumGroup.ClusterRealisation
