import Canon.Bridge.Proofs.Knot.Link
import Canon.Lemmas.Links3.Proofs.Tangle.SlabToBox
import Canon.Lemmas.Tangle.ClosedLink

/-!
# Links as tangles without end points

A link in the open slab `ℝ² × (0, 1)` is a tangle `Canon.Tangle.ofLink` without end points. Placed
in a box, it is the official tangle `TangleB.ofLink` without arcs of the link placed in the box.

## Main results

* `Published3.Links.Slab.toBox_ofLink`
-/

open Set
open scoped ContDiff Manifold

namespace Published3.Links.Slab

variable {R : ℝ}

/-- The map from the slab to the box is an immersion. -/
theorem injective_mfderiv_boxMap (hR : 0 < R) (x : EuclideanSpace ℝ (Fin 3)) :
    Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (boxMap R) x) := by
  have key : ∀ v : EuclideanSpace ℝ (Fin 3), fderiv ℝ (boxMap R) x v = 0 → v = 0 := fun v hv => by
    have hγ : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
    by_contra h0
    refine deriv_boxMap_ne_zero hR hγ.differentiableAt (hγ.deriv.trans_ne h0) ?_
    have hb : HasFDerivAt (boxMap R) (fderiv ℝ (boxMap R) x) (x + (0 : ℝ) • v) := by
      simpa using (contDiff_boxMap.differentiable (by simp) x).hasFDerivAt
    exact (hb.comp_hasDerivAt 0 hγ).deriv.trans hv
  rw [mfderiv_eq_fderiv]
  exact (injective_iff_map_eq_zero (fderiv ℝ (boxMap R) x)).2 key

/-- **Links as tangles.** A link in the open slab, regarded as a tangle without end points and
placed in a box, is the official tangle without arcs of the link placed in the box. -/
theorem toBox_ofLink {c : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) c)
    (hL : ∀ i t, L.toPeriodOne.curve i t 2 ∈ Ioo (0 : ℝ) 1)
    (h : IsBound (Canon.Tangle.ofLink L.toPeriodOne hL) R) :
    ∃ hbox, toBox h = TangleB.ofLink (2 * R) 1 (toBox h).width_pos one_pos
      (L.map (boxMap R) contDiff_boxMap.contMDiff (boxMap_injective h.1)
        (injective_mfderiv_boxMap h.1)) hbox := by
  refine ⟨fun j t => ?_, TangleB.ext_of rfl rfl (fun i => i.elim0) fun _ _ => rfl⟩
  have := (toBox h).circle_mem_openBox j (t / (2 * Real.pi))
  change boxMap R (L j (2 * Real.pi * (t / (2 * Real.pi)))) ∈ _ at this
  rwa [mul_div_cancel₀ _ Real.two_pi_pos.ne'] at this

end Published3.Links.Slab
