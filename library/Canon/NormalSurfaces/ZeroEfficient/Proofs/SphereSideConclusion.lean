/-
In a 3-sphere with one vertex the reductions of states are not confluent.
-/
import Canon.Lemmas.NormalSurfaces.Confluence.FlipPair
import Canon.Lemmas.NormalSurfaces.Confluence.Label
import Canon.Lemmas.NormalSurfaces.Confluence.Slide
import Canon.NormalSurfaces.ZeroEfficient.Proofs.SphereSideSweep

/-!
# The reductions in a 3-sphere

Were the reductions confluent modulo slides, the final states below a spherical state would all
weigh nothing or all weigh something, and slides and reductions would keep which.  The sweep links
the empty state, of no weight, to a single link.  So in a sphere with one vertex they are not.

## Main results

* `NormalSurfaces.exists_not_linkedBelow`
-/

open Metric TetrahedralGluing Relation

namespace NormalSurfaces

namespace State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ}

/-- The least state has no coloured points. -/
theorem pts_bot (t : τ) : (⊥ : State g N).pts t = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun _ hp =>
    (bot_le (a := (sInf ∅ : State g N).dual)).1 t hp fun Q hQ => absurd hQ (Set.notMem_empty Q)

/-- The least state is spherical. -/
theorem isSpherical_bot : (⊥ : State g N).IsSpherical := by
  have : IsEmpty (⊥ : State g N).Crossing :=
    ⟨fun φ => (Set.eq_empty_iff_forall_notMem.1 (pts_bot φ.tetrahedron)) _ φ.near_mem⟩
  simp [IsSpherical, chi, numComponents, FlagSurface.eulerChar, StateCircles.numCircles]

end State

/-- **In a 3-sphere with one vertex the reductions are not confluent**: two reductions of some
spherical state are not linked below it. -/
theorem exists_not_linkedBelow {n : ℕ} (g : TetrahedralGluing (Fin n))
    (hM : TopManifold.IsClosedManifold 3 g.space)
    (hN : ∀ S : Set g.space, g.IsNormalSurface S →
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ∃ v, g.IsVertexLink v S)
    (hv : ∀ p q : Fin n × Fin 4, g.vertex p.1 p.2 = g.vertex q.1 q.2)
    (h : Nonempty (g.space ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ∃ (N : ℕ) (x a b : State g N), x.IsSpherical ∧ x.Reduction a ∧ x.Reduction b ∧
      ¬ State.LinkedBelow x.weight a b := by
  by_contra hno
  simp only [not_exists, not_and, not_not] at hno
  obtain ⟨e⟩ := h
  have hrev := g.hasNoReversedEdge_of_isClosedManifold hM
  obtain ⟨N, Q, hs, hlink, hc, ho, hsw⟩ :=
    exists_linked_top g hM e fun t a t' a' => hv (t, a) (t', a')
  obtain ⟨ν, hred, hsim, hfin⟩ := Confluence.exists_invariant (Ok := State.IsSpherical)
    (μ := State.weight) (Step := State.Reduction) (Sim := State.Slide)
    (label := fun x : State g N => decide (x.weight = 0))
    (fun _ _ _ h => h.weight_lt) (fun _ _ hx h => h.isSpherical hrev hx)
    (fun _ _ _ _ h => h.weight_eq.symm) (fun x a b => hno N x a b)
    (fun x y hx _ hxy => hxy.exists_descent hrev (fun A P hA => by rw [hA.weight_eq]) hx)
  have hν : ν ⊥ = ν Q := hlink.apply_eq_of_flip (fun x y h => hsim x y h.left h.right (.inl h))
    (fun x y hx _ h => hred x y hx h)
    fun x P h hx => hsim x _ hx (h.isSpherical_iff.2 hx) (.inr ⟨P, h, rfl⟩)
  obtain ⟨t⟩ : Nonempty (Fin n) := by
    obtain ⟨⟨⟨t, -⟩⟩⟩ : Nonempty g.space :=
      ((NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype).map e.symm
    exact ⟨t⟩
  have h1 := State.numComponents_eq_one hrev hN (fun t' a' => hv (t', a') (t, 0)) hc ho hs
    (show (0 : Fin 4) ≠ 1 by decide) (hsw t 0 1 (by decide))
  have h0 := State.weight_eq_zero_of_pts_eq_empty (Q := (⊥ : State g N)) State.pts_bot
  rw [hfin _ State.isSpherical_bot fun _ => State.not_reduction_of_weight_eq_zero h0,
    hfin _ hs fun _ => State.not_reduction_of_numComponents_eq_one hc ho h1] at hν
  exact State.weight_ne_zero_of_numComponents (Q := Q) (by omega)
    (by simpa [h0] using hν.symm)

end NormalSurfaces
