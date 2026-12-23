import Canon.Bridge.Proofs.Knot.TubeExterior
import Canon.Topology.Knot.Clasper.Basic
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Exteriors of round and of square tubes

The exterior of a link is what is left when the open tubes about its components are removed. The
tubes of `Canon.tubeExterior` have round sections, those of `FramedLink.tubeExterior` have square
ones. A homeomorphism of the disc with the square, which takes the open disc to the inner points,
turns the one kind into the other and keeps the exterior.

## Main results

* `SharedLemmasB.exists_homeomorph_closedDisc`: the disc and the square.
* `SharedLemmasB.tubeExterior_comp_eq`: the exterior of a framed link is that of round tubes.
* `SharedLemmasB.exists_framedLink_tubeExterior_eq`: the exterior of disjoint round tubes is that of
  a framed link with the same tubes.
-/

noncomputable section

open Set
open scoped unitInterval

namespace SharedLemmasB

/-- The closed disc and the unit square are homeomorphic, the open disc to the inner points. -/
theorem exists_homeomorph_closedDisc : ∃ e : Canon.ClosedDisc ≃ₜ I × I, ∀ w : Canon.ClosedDisc,
    ‖(w : ℂ)‖ < 1 ↔ ((e w).1 : ℝ) ∈ Ioo 0 1 ∧ ((e w).2 : ℝ) ∈ Ioo 0 1 := by
  obtain ⟨h, hi, hc, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (s := Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1)
    (((convex_Icc 0 1).linear_preimage Complex.reLm).inter
      ((convex_Icc 0 1).linear_preimage Complex.imLm))
    ⟨⟨1 / 2, 1 / 2⟩, by
      rw [Complex.interior_reProdIm, interior_Icc]
      exact ⟨by norm_num, by norm_num⟩⟩
    ((Metric.isBounded_Icc 0 1).reProdIm (Metric.isBounded_Icc 0 1))
  rw [Complex.interior_reProdIm, interior_Icc] at hi
  rw [Complex.closure_reProdIm, isClosed_Icc.closure_eq] at hc
  have hmem (w : Canon.ClosedDisc) : h.symm w ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1 := by
    obtain ⟨z, hz, hzw⟩ := hc.ge w.2
    rwa [← hzw, h.symm_apply_apply]
  refine ⟨{
    toFun w := (⟨(h.symm w).re, (hmem w).1⟩, ⟨(h.symm w).im, (hmem w).2⟩)
    invFun p := ⟨h ⟨p.1, p.2⟩, hc.le ⟨_, ⟨p.1.2, p.2.2⟩, rfl⟩⟩
    left_inv w := Subtype.ext (by simp)
    right_inv p := by simp
    continuous_toFun := by fun_prop
    continuous_invFun := Continuous.subtype_mk (h.continuous.comp
      (Complex.equivRealProdCLM.symm.continuous.comp (f := fun p : I × I =>
        ((p.1 : ℝ), (p.2 : ℝ))) (by fun_prop))) _ }, fun w => ?_⟩
  rw [← mem_ball_zero_iff, ← hi]
  refine ⟨?_, fun hw => ⟨h.symm w, hw, h.apply_symm_apply _⟩⟩
  rintro ⟨z, hz, hzw⟩
  change (h.symm w).re ∈ _ ∧ (h.symm w).im ∈ _
  rwa [← hzw, h.symm_apply_apply]

variable {M : Type*} [TopologicalSpace M] {e : Canon.ClosedDisc ≃ₜ I × I}

/-- The exterior of a framed link is that of its tubes, made round. -/
theorem tubeExterior_comp_eq (he : ∀ w : Canon.ClosedDisc,
      ‖(w : ℂ)‖ < 1 ↔ ((e w).1 : ℝ) ∈ Ioo 0 1 ∧ ((e w).2 : ℝ) ∈ Ioo 0 1) (L : FramedLink M) :
    Canon.tubeExterior (fun k (p : Canon.SolidTorus) => L.toFun k (p.1, e p.2)) =
      L.tubeExterior := by
  refine congrArg compl (iUnion_congr fun k => Subset.antisymm ?_ ?_)
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, (he p.2).1 hp, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨(x.1, e.symm x.2), (he _).2 (by rwa [e.apply_symm_apply]), ?_⟩
    simp

/-- The exterior of finitely many disjoint round tubes is that of a framed link with the same
tubes. -/
theorem exists_framedLink_tubeExterior_eq {ι : Type} [Finite ι] {τ : ι → Canon.SolidTorus → M}
    (hτ : Canon.IsTubeFamily τ) :
    ∃ (L : FramedLink M) (ν : ι ≃ L.ι), (∀ k, range (L.toFun (ν k)) = range (τ k)) ∧
      L.tubeExterior = Canon.tubeExterior τ := by
  obtain ⟨e, he⟩ := exists_homeomorph_closedDisc
  have := Fintype.ofFinite ι
  let L : FramedLink M := ⟨ι, fun k => ⟨fun x => τ k (x.1, e.symm x.2),
    (hτ.isTube k).isEmbedding.continuous.comp (by fun_prop)⟩, by
      rintro ⟨j, x⟩ ⟨k, y⟩ h
      obtain rfl : j = k := by
        by_contra hjk
        exact disjoint_left.1 (hτ.disjoint hjk) ⟨_, rfl⟩ ⟨_, h.symm⟩
      obtain ⟨h1, h2⟩ := Prod.mk.inj ((hτ.isTube j).isEmbedding.injective h)
      exact Prod.ext rfl (Prod.ext h1 (e.symm.injective h2))⟩
  refine ⟨L, Equiv.refl ι, fun k => ?_, ?_⟩
  · exact ((Homeomorph.refl Circle).prodCongr e.symm).surjective.range_comp (τ k)
  · rw [← tubeExterior_comp_eq he]
    exact congrArg _ (funext fun k => funext fun p => by simp [L])

end SharedLemmasB

end
