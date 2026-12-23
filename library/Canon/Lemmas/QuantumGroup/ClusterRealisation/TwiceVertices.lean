/-
The vertices of the quiver of the twice punctured disc as glued vertices.
-/
import Canon.QuantumGroup.ClusterRealisation.HalfTwist

/-!
# The vertices of the `Z_n`-quiver as glued vertices of two `D_n`-quivers

The disc with two punctures and two marked points is made of two discs with one puncture, which are
glued along an arc of the boundary.  The vertices of the `Z_n`-quiver are the vertices of the two
`D_n`-quivers, where glued vertices are one.

## Main results

* `QuantumGroup.ClusterRealisation.exists_quot_equiv_twiceVertex`: the bijection.
-/

namespace QuantumGroup.ClusterRealisation

/-- **The vertices of the `Z_n`-quiver are the vertices of the two `D_n`-quivers after gluing.**  A
vertex `(0, y, z)` of the right column of the left quiver is glued to the vertex `(0, z, y)` of the
left column of the right quiver. -/
theorem exists_quot_equiv_twiceVertex (n : ℕ) :
    ∃ e : Quot (fun a b : DiscVertex n ⊕ DiscVertex n => ∃ p q, a = .inl p ∧ b = .inr q ∧
        (p.side = true ∧ p.point.x = 0) ∧ (q.side = false ∧ q.point.x = 0) ∧
        p.point.y = q.point.z) ≃ TwiceVertex n,
      ∀ a, e (Quot.mk _ a) = amalgMap n a := by
  have h₀ (a : TwiceVertex n) : amalgMap n a.val = a := by
    obtain ⟨a | a, h⟩ := a
    · rfl
    · exact dif_neg h
  refine ⟨Equiv.ofBijective (Quot.lift (amalgMap n) ?_) ⟨?_, fun a => ⟨Quot.mk _ a.val, h₀ a⟩⟩,
    fun a => rfl⟩
  · rintro _ _ ⟨p, q, rfl, rfl, hp, hq, h⟩
    have hp' := p.point.sum_eq
    have hq' := q.point.sum_eq
    refine Eq.symm ((dif_pos hq).trans (TwiceVertex.ext (congrArg Sum.inl (DiscVertex.ext
      hp.1.symm (Cluster.TriangleVertex.ext hp.2.symm h.symm ?_)))))
    show q.point.y = p.point.z
    omega
  · have h (a : DiscVertex n ⊕ DiscVertex n) :
        Quot.mk (fun a b : DiscVertex n ⊕ DiscVertex n => ∃ p q, a = .inl p ∧ b = .inr q ∧
          (p.side = true ∧ p.point.x = 0) ∧ (q.side = false ∧ q.point.x = 0) ∧
          p.point.y = q.point.z) (amalgMap n a).val = Quot.mk _ a := by
      obtain a | a := a
      · rfl
      · by_cases ha : a.side = false ∧ a.point.x = 0
        · refine Quot.sound ?_
          rw [amalgMap, dif_pos ha]
          exact ⟨_, a, rfl, rfl, ⟨rfl, rfl⟩, ha, rfl⟩
        · rw [h₀ ⟨.inr a, ha⟩]
    rintro ⟨a⟩ ⟨b⟩ e
    exact (h a).symm.trans ((congrArg (fun a : TwiceVertex n => Quot.mk _ a.val) e).trans (h b))

end QuantumGroup.ClusterRealisation
