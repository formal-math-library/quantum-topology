/-
Proof of the loop theorem.
-/
import Canon.Manifold3.LoopTheorem.Statements
import Canon.Bridge.Proofs.PL.Subsurface
import Canon.Lemmas.TopManifold.Boundary
import Canon.Other.Proofs.Manifold.LoopTheorem.Proofs

/-!
# Proof of the loop theorem
-/

open Set Topology
open scoped Manifold

namespace Manifold3

/-- The loop theorem, proved.

Route: the source states the theorem without a proof and refers to Papakyriakopoulos.  Here it is
his tower, with double covers, in `Canon.loop_theorem_proved`; it is carried over by
`PL.IsPLManifold.toOther`, `PL.isPLSurface_of_isBoundarySubsurface` and `PL.isPLMap_domRestrict`,
and `TopManifold.boundary_eq_modelBoundary` (invariance of domain) identifies the boundary. -/
theorem loop_theorem_proved {M : Type*} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [PL.IsPLManifold (𝓡∂ 3) M]
    (F : Set M) (hF : PL.IsBoundarySubsurface F) (hFM : F ⊆ TopManifold.boundary 3 M) (x : F)
    (hker : ¬ Function.Injective
      (FundamentalGroup.map ((ContinuousMap.id M).restrict F) x)) :
    ∃ g : C(Set.Icc (-1 : Fin 2 → ℝ) 1, M),
      PL.IsPLMap (𝓡∂ 3) g ∧ Function.Injective g ∧
      (∀ p, g p ∈ TopManifold.boundary 3 M ↔
        (p : Fin 2 → ℝ) ∈ frontier (Set.Icc (-1 : Fin 2 → ℝ) 1)) ∧
      ∃ c : C({p : Set.Icc (-1 : Fin 2 → ℝ) 1 //
          (p : Fin 2 → ℝ) ∈ frontier (Set.Icc (-1 : Fin 2 → ℝ) 1)}, F),
        (∀ p, (c p : M) = g p) ∧ ¬ c.Nullhomotopic := by
  have := PL.IsPLManifold.toOther (I := 𝓡∂ 3) (M := M)
  rw [TopManifold.boundary_eq_modelBoundary] at hFM ⊢
  obtain ⟨f, hf, himg, γ, hγ, hne⟩ :=
    Canon.loop_theorem_proved M F hFM (PL.isPLSurface_of_isBoundarySubsurface hF) x hker
  have hPL := PL.isPLMap_domRestrict hf.1
  have hinj := hf.2.injective
  rw [PL.plBall_eq_Icc] at hPL hinj himg
  let ι : C({p : Set.Icc (-1 : Fin 2 → ℝ) 1 //
      (p : Fin 2 → ℝ) ∈ frontier (Set.Icc (-1 : Fin 2 → ℝ) 1)}, Canon.plSphere 1) :=
    ⟨fun p => ⟨p.1.1, (PL.plSphere_eq_frontier 1).symm ▸ p.2⟩, by fun_prop⟩
  refine ⟨⟨_, hPL.1⟩, hPL, hinj, fun p => ⟨fun hp => ?_, fun hp => ?_⟩, γ.comp ι,
    fun p => hγ (ι p), ?_⟩
  · have hmem : f p.1 ∈ f '' Canon.plSphere 1 := himg ▸ ⟨mem_image_of_mem f p.2, hp⟩
    obtain ⟨q, hq, hqp⟩ := hmem
    have hq' : q ∈ Icc (-1 : Fin 2 → ℝ) 1 := PL.plBall_eq_Icc 2 ▸ hq.1
    have hpq : (⟨q, hq'⟩ : Icc (-1 : Fin 2 → ℝ) 1) = p := hinj hqp
    rw [← PL.plSphere_eq_frontier, ← hpq]
    exact hq
  · rw [← PL.plSphere_eq_frontier] at hp
    have hmem : f p.1 ∈ f '' Canon.plSphere 1 := mem_image_of_mem f hp
    rw [← himg] at hmem
    exact hmem.2
  · intro hc
    refine hne ?_
    let ι' : C(Canon.plSphere 1, {p : Set.Icc (-1 : Fin 2 → ℝ) 1 //
        (p : Fin 2 → ℝ) ∈ frontier (Set.Icc (-1 : Fin 2 → ℝ) 1)}) :=
      ⟨fun q => ⟨⟨q.1, PL.plBall_eq_Icc 2 ▸ q.2.1⟩,
        PL.plSphere_eq_frontier 1 ▸ q.2⟩, by fun_prop⟩
    exact (hc.comp_left ι' : ((γ.comp ι).comp ι').Nullhomotopic)

end Manifold3
