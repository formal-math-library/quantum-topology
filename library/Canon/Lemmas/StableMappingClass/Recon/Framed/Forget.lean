/-
Forgetting the vectors of framed curves is continuous.
-/
import Canon.Lemmas.StableMappingClass.Recon.Framed.Basic
import Canon.Lemmas.StableMappingClass.Recon.Framed.NearlyConformal

/-!
# Continuity of the classes of a ball family

A nearly conformal homeomorphism of marked smooth curves is a deformation of the second onto the
first, so the classes of the curves of a ball family depend continuously on the parameter, and
the map forgetting the vectors of framed curves is continuous.

## Main results

* `StableMappingClass.Recon.BallFamilyData.continuous_mk_curve`
* `StableMappingClass.Recon.FramedModuli.continuous_forget`
-/

open Set Filter Topology Function StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

variable {g n d : ℕ}

/-- A nearly conformal homeomorphism gives a deformation of the image onto the source. -/
theorem IsMarkedNearlyConformal.isDeformationWithin {C D : StableNodalCurve g n} {ε : ℝ}
    {h : C.carrier → D.carrier} (hh : IsMarkedNearlyConformal ε h) (hC : C.nodes = 0)
    (hD : D.nodes = 0) (K : Set C.carrier) : C.IsDeformationWithin K ε D := by
  obtain ⟨hhom, hc, hdil, hmark⟩ := hh
  set e := hhom.homeomorph
  have he : ∀ x, e x = h x := fun _ => rfl
  have hCrel : ∀ x y : C.carrier, ¬∃ k, C.node k = (x, y) := fun x y ⟨k, _⟩ =>
    (Fin.cast hC k).elim0
  have hDrel : ∀ x y : D.carrier, ¬∃ k, D.node k = (x, y) := fun x y ⟨k, _⟩ =>
    (Fin.cast hD k).elim0
  let f : C(D.Glued, C.Glued) := ⟨Quot.lift (fun y => C.toGlued (e.symm y))
    fun x y hxy => absurd hxy (hDrel x y),
    continuous_quot_lift _ (continuous_quot_mk.comp e.symm.continuous)⟩
  have hf : ∀ x, f (D.toGlued (h x)) = C.toGlued x := fun x =>
    congrArg C.toGlued (e.symm_apply_apply x)
  have hinj : Injective f := fun p q hpq => by
    induction p using Quot.ind with | mk a => ?_
    induction q using Quot.ind with | mk b => ?_
    have h0 := Quot.eqvGen_exact (hpq : C.toGlued (e.symm a) = C.toGlued (e.symm b))
    have h1 : e.symm a = e.symm b := by
      generalize e.symm a = u, e.symm b = v at h0
      induction h0 with
      | rel x y hxy => exact absurd hxy (hCrel x y)
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    exact congrArg (Quot.mk _) (e.symm.injective h1)
  have hnC : C.nodeSet = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro p ⟨k, rfl⟩
    exact (Fin.cast hC k).elim0
  refine ⟨f, fun p => ?_, fun i => ?_, fun p hp => ?_, hinj.injOn, ?_, univ, h, isOpen_univ,
    subset_univ _, hc.contMDiffOn, fun x _ => hf x, fun x _ L hL => hdil x (mem_univ x) L hL⟩
  · induction p using Quot.ind with | mk a => ?_
    exact ⟨D.toGlued (h a), hf a⟩
  · rw [← hmark i, hf]
  · obtain ⟨k, rfl⟩ := hp
    exact (Fin.cast hD k).elim0
  · simp [hnC]

/-- **The classes of the curves of a ball family** depend continuously on the parameter. -/
theorem BallFamilyData.continuous_mk_curve (B : BallFamilyData g n d) :
    Continuous fun b => StableNodalCurve.Moduli.mk (B.curve b) := by
  refine continuous_iff_continuousAt.2 fun b₀ => tendsto_nhds.2 fun S hS hb₀ => ?_
  obtain ⟨K, -, -, ε, hε, hKS⟩ := hS (B.curve b₀) hb₀
  obtain ⟨ψ, hψ, -⟩ := B.exists_trivialising b₀
  filter_upwards [hψ ε hε] with b hb
  exact hKS _ (hb.isDeformationWithin (B.nodes_eq b₀) (B.nodes_eq b) K)

/-- **Forgetting the vectors is continuous.** -/
theorem FramedModuli.continuous_forget : Continuous (FramedModuli.forget (g := g) (n := n)) :=
  FramedModuli.continuous_iff.2 fun _ B _ => B.continuous_mk_curve

end StableMappingClass.Recon
