import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.StageMesh

/-!
# Normal traces of stages

The traces of the stages of a meshed chain are normal when no trace on a triangle returns to the
side it comes from. The ends of one trace arc are partners.

## Main definitions

* `Canon.Chartwise.HasNormalTraces`
* `Canon.Chartwise.ArePartners`
-/

open Set Metric Geometry

namespace Canon.Chartwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : SimplicialComplex ℝ E)
  (h : ℕ → E → ℝ) (n : ℕ)

/-- No component of the trace of one of the edges `1, …, n` on a triangle of `K` meets a side of
it twice. -/
def HasNormalTraces : Prop :=
  ∀ j ∈ Finset.Icc 1 n, ∀ s ∈ K.faces, s.card = 3 → ∀ p ∈ s, ∀ q ∈ s, p ≠ q →
    ∀ a ∈ {x | h j x = 0} ∩ segment ℝ p q, ∀ b ∈ segment ℝ p q,
      b ∈ connectedComponentIn
        ({x | h j x = 0} ∩ convexHull ℝ (s : Set E)) a → b = a

/-- The points `a`, `b` are the ends of one arc of the edge `j` on the triangle `s`. -/
def ArePartners (j : ℕ) (s : Finset E)
    (a b : E) : Prop :=
  a ≠ b ∧ b ∈ connectedComponentIn
      ({x | h j x = 0} ∩ convexHull ℝ (s : Set E)) a ∧
    (∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ a ∈ segment ℝ p q) ∧ ∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ b ∈ segment ℝ p q

variable {h}

/-- Partners are on the edge. -/
theorem ArePartners.eq_zero {j : ℕ} {s : Finset E}
    {a b : E} (hab : ArePartners h j s a b) : h j a = 0 ∧ h j b = 0 := by
  have hb := connectedComponentIn_subset _ _ hab.2.1
  exact ⟨((connectedComponentIn_nonempty_iff.1 ⟨b, hab.2.1⟩)).1, hb.1⟩

/-- Partners are symmetric. -/
theorem ArePartners.symm {j : ℕ} {s : Finset E}
    {a b : E} (hab : ArePartners h j s a b) : ArePartners h j s b a :=
  ⟨hab.1.symm, by
    rw [← connectedComponentIn_eq hab.2.1]
    exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨b, hab.2.1⟩),
    hab.2.2.2, hab.2.2.1⟩

end Canon.Chartwise
