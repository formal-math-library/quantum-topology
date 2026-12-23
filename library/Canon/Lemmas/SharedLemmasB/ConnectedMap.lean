import Canon.Skein.Teichmuller.Fock.RibbonGraph
import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Connected combinatorial maps

A cell decomposition of a connected closed surface is often recorded as a finite set of darts with
a rotation and an involution without fixed points that together act transitively, its faces being
the cycles of the rotation after the involution. These are the combinatorial maps whose surface is
connected, with the same faces.

## Main results

* `SharedLemmasB.ConnectedMap.preconnectedSpace_surface_iff`: connectedness of the surface.
* `SharedLemmasB.ConnectedMap.sameCycle_facePerm_iff`: the faces.
-/

open unitInterval Set

namespace SharedLemmasB.ConnectedMap

variable (Γ : CombinatorialMap)

/-- The points of one strip lie in one connected component. -/
theorem connectedComponent_stripPoint (h : Γ.H) (x x' : I) (y y' : Ico (0 : ℝ) 1) :
    connectedComponent (Γ.stripPoint h x y) = connectedComponent (Γ.stripPoint h x' y') := by
  have : PreconnectedSpace (Ico (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ico
  have hc : Continuous fun p : I × Ico (0 : ℝ) 1 => Γ.stripPoint h p.1 p.2 :=
    continuous_quot_mk.comp (continuous_sigmaMk.comp (continuous_fst.prodMk continuous_snd))
  exact connectedComponent_eq ((isPreconnected_range hc).subset_connectedComponent
    (mem_range_self (x, y)) (mem_range_self (x', y')))

/-- **The surface of a combinatorial map is connected exactly when the rotation and the involution
act transitively on the darts.** -/
theorem preconnectedSpace_surface_iff : PreconnectedSpace Γ.surface ↔
    ∀ a b, ∃ g ∈ Subgroup.closure {Γ.rot, Γ.opp}, g a = b := by
  let K := Subgroup.closure {Γ.rot, Γ.opp}
  have hrot : Γ.rot ∈ K := Subgroup.subset_closure (mem_insert _ _)
  have hopp : Γ.opp ∈ K := Subgroup.subset_closure (mem_insert_of_mem _ rfl)
  let o : Ico (0 : ℝ) 1 := ⟨0, left_mem_Ico.2 one_pos⟩
  constructor
  · intro hΓ a b
    let : TopologicalSpace (MulAction.orbitRel.Quotient K Γ.H) := ⊥
    have : DiscreteTopology (MulAction.orbitRel.Quotient K Γ.H) := ⟨rfl⟩
    let q (h : Γ.H) : MulAction.orbitRel.Quotient K Γ.H := Quotient.mk _ h
    have hq {g} (hg : g ∈ K) (h : Γ.H) : q (g h) = q h := Quotient.sound ⟨⟨g, hg⟩, rfl⟩
    let f : Γ.surface → MulAction.orbitRel.Quotient K Γ.H := Quot.lift (fun p => q p.1) fun _ _ r =>
      match r with
      | .edge h _ => (hq hopp h).symm
      | .face h _ => (hq (K.mul_mem (K.inv_mem hrot) hopp) h).symm
    have hf : Continuous f :=
      continuous_quot_lift _ (continuous_sigma fun h => continuous_const (y := q h))
    obtain ⟨g, hg⟩ := Quotient.exact
      (hΓ.constant hf (x := Γ.stripPoint b 0 o) (y := Γ.stripPoint a 0 o))
    exact ⟨g, g.2, hg⟩
  · intro hΓ
    let C (h : Γ.H) : Set Γ.surface := connectedComponent (Γ.stripPoint h 0 o)
    have hC (h : Γ.H) (x y) : connectedComponent (Γ.stripPoint h x y) = C h :=
      connectedComponent_stripPoint Γ h x 0 y o
    have edge (h : Γ.H) : C (Γ.opp h) = C h := by
      rw [← hC _ (σ 0) 0, ← hC h 0 0]
      exact congrArg connectedComponent (Quot.sound (.edge h 0)).symm
    have face (h : Γ.H) : C (Γ.facePerm h) = C h := by
      rw [← hC h 1 o]
      exact congrArg connectedComponent (Quot.sound (.face h o)).symm
    have key (g) (hg : g ∈ K) (h : Γ.H) : C (g h) = C h := by
      induction hg using Subgroup.closure_induction generalizing h with
      | mem g hg =>
        rcases hg with rfl | rfl
        · rw [← edge, ← face]
          simp [CombinatorialMap.facePerm, Γ.opp_opp]
        · exact edge h
      | one => rfl
      | mul g g' _ _ hg hg' => exact (hg _).trans (hg' h)
      | inv g _ hg => simpa using (hg (g⁻¹ h)).symm
    refine preconnectedSpace_iff_connectedComponent.2 fun p => eq_univ_of_forall fun p' => ?_
    obtain ⟨⟨a, x, y⟩, rfl⟩ := Quot.exists_rep p
    obtain ⟨⟨b, x', y'⟩, rfl⟩ := Quot.exists_rep p'
    obtain ⟨g, hg, rfl⟩ := hΓ a b
    have e : connectedComponent (Γ.stripPoint a x y) =
        connectedComponent (Γ.stripPoint (g a) x' y') := by rw [hC, hC, key g hg]
    exact e ▸ mem_connectedComponent

/-- **The faces.** Two darts lie in one cycle of the rotation after the involution exactly when the
opposite darts lie on one face. -/
theorem sameCycle_facePerm_iff (a b : Γ.H) :
    Γ.facePerm.SameCycle (Γ.opp a) (Γ.opp b) ↔ (Γ.rot * Γ.opp).SameCycle a b := by
  have h : Γ.facePerm = Γ.opp * (Γ.rot * Γ.opp)⁻¹ * Γ.opp⁻¹ := by
    rw [mul_inv_rev, mul_inv_cancel_left, inv_eq_of_mul_eq_one_left (Equiv.ext Γ.opp_opp)]
    rfl
  rw [h, Equiv.Perm.sameCycle_conj, Equiv.Perm.sameCycle_inv]
  simp

end SharedLemmasB.ConnectedMap
