import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpincPhase.Coordinates

/-!
# A link carried from one presentation into another

The change of coordinates of two gluings is smooth off the link and the carried cores, and it
carries a link there to a link.

## Main definitions

* `Canon.Link.IsSurgeryGluing.carriedLink`

## Main results

* `Canon.Link.IsSurgeryGluing.contDiffAt_transition`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon

open SphereThree

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M}

namespace Link.IsSurgeryGluing

variable {L L' : Link} {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M} {τ' : Fin L'.numComponents → ℝ × ℂ → E3}
  {ψ' : SphereThree → M} {σ' : Fin L'.numComponents → ℝ × ℂ → M}

/-- The change of coordinates is smooth, with derivative continuous and invertible. -/
theorem contDiffAt_transition (g : L.IsSurgeryGluing o τ ψ σ)
    (g' : L'.IsSurgeryGluing o τ' ψ' σ') {y : E3} (hy : y ∉ L'.image)
    (hm : ψ' (toSphereThree y) ∈ exteriorDomain ψ σ) :
    ContDiffAt ℝ ∞ (g.exteriorCoord ∘ ψ' ∘ toSphereThree) y ∧
      Injective (fderiv ℝ (g.exteriorCoord ∘ ψ' ∘ toSphereThree) y) ∧
      ContinuousAt (fderiv ℝ (g.exteriorCoord ∘ ψ' ∘ toSphereThree)) y := by
  have h : ContDiffAt ℝ ∞ (g.exteriorCoord ∘ ψ' ∘ toSphereThree) y :=
    contMDiffAt_iff_contDiffAt.1 (((g'.isLocalDiffeomorphAt_exterior hy).comp _ _
      (g.exteriorCoord_spec hm).2.2.1).contMDiffAt)
  exact ⟨h, (LinearMap.equivOfDetNeZero _
    (g'.det_fderiv_transition_pos g hy hm).2.ne').injective, h.continuousAt_fderiv (by simp)⟩

/-- The change of coordinates back undoes the change. -/
lemma transition_transition (g : L.IsSurgeryGluing o τ ψ σ)
    (g' : L'.IsSurgeryGluing o τ' ψ' σ') {x : E3} (hx : x ∉ L.image)
    (hm : ψ (toSphereThree x) ∈ exteriorDomain ψ' σ') :
    g.exteriorCoord (ψ' (toSphereThree (g'.exteriorCoord (ψ (toSphereThree x))))) = x := by
  rw [(g'.exteriorCoord_spec hm).2.1, g.exteriorCoord_apply hx]

/-- A link of the second space in the coordinates of the first. -/
def carriedLink (g : L.IsSurgeryGluing o τ ψ σ) (g' : L'.IsSurgeryGluing o τ' ψ' σ') (C : Link)
    (hC : ∀ j t, C.curve j t ∉ L'.image)
    (hd : ∀ j t, ψ' (toSphereThree (C.curve j t)) ∈ exteriorDomain ψ σ) : Link where
  numComponents := C.numComponents
  curve j t := g.exteriorCoord (ψ' (toSphereThree (C.curve j t)))
  smooth j := contDiff_iff_contDiffAt.2 fun t => by
    show ContDiffAt ℝ ∞ ((g.exteriorCoord ∘ ψ' ∘ toSphereThree) ∘ C.curve j) t
    exact (g.contDiffAt_transition g' (hC j t) (hd j t)).1.comp t (C.smooth j).contDiffAt
  periodic j t := by simp only [C.periodic j t]
  deriv_ne_zero j t := by
    obtain ⟨h, hinj, -⟩ := g.contDiffAt_transition g' (hC j t) (hd j t)
    rw [show (fun t => g.exteriorCoord (ψ' (toSphereThree (C.curve j t)))) =
      (g.exteriorCoord ∘ ψ' ∘ toSphereThree) ∘ C.curve j from rfl,
      ((h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
        ((C.smooth j).differentiable (by simp) t).hasDerivAt).deriv]
    exact fun e => C.deriv_ne_zero j t (hinj (e.trans (map_zero _).symm))
  eq_imp i j s t e := by
    have hi := (g.exteriorCoord_spec (hd i s)).2.1
    have hj := (g.exteriorCoord_spec (hd j t)).2.1
    exact C.eq_imp i j s t (toSphereThree_injective
      (g'.exterior_injective (toSphereThree_notMem _ (hC i s)) (toSphereThree_notMem _ (hC j t))
        (hi.symm.trans ((congrArg (fun x => ψ (toSphereThree x)) e).trans hj))))

end Link.IsSurgeryGluing

end Canon

end
