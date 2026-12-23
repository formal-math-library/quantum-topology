import Canon.Lemmas.Port.Notions.Manifold.Tube
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# The complement of the core of a tube is path connected

In a connected, locally path connected Hausdorff space every path component of the complement of
the core of a tube comes arbitrarily close to the core, so it meets the punctured tube, which is
path connected.
-/

noncomputable section

open Set Topology

namespace Port

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyPathConnectedSpace X]
  [PreconnectedSpace X] {τ : SolidTorus → X}

theorem IsTube.isPathConnected_compl_tubeCore (hτ : IsTube τ) :
    IsPathConnected (tubeCore τ)ᶜ := by
  obtain ⟨f, hf, hτf⟩ := hτ
  set K := tubeCore τ with hK
  have hKf : K = f '' (univ ×ˢ {0}) := by
    ext x
    simp [hK, tubeCore, SolidTorus.core, hτf]
  have hclosed : IsClosed K := by
    rw [hKf]
    exact ((isCompact_univ.prod isCompact_singleton).image hf.continuous).isClosed
  have hW : IsPathConnected (f '' (univ ×ˢ ({0}ᶜ : Set ℂ))) := by
    refine IsPathConnected.image ?_ hf.continuous
    have hcircle : IsPathConnected (univ : Set Circle) := by
      rw [← (show Function.Surjective Circle.exp from fun z => ⟨_, Circle.exp_arg z⟩).range_eq]
      exact isPathConnected_range Circle.exp.continuous
    exact hcircle.prod
      (isPathConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; simp) 0)
  have hWK : f '' (univ ×ˢ ({0}ᶜ : Set ℂ)) ⊆ Kᶜ := by
    rintro _ ⟨p, hp, rfl⟩ hpK
    rw [hKf] at hpK
    obtain ⟨q, hq, e⟩ := hpK
    exact hp.2 (hf.injective e ▸ hq.2)
  obtain ⟨w, hw⟩ := hW.nonempty
  refine isPathConnected_iff.2 ⟨⟨w, hWK hw⟩, ?_⟩
  suffices key : ∀ x ∈ Kᶜ, JoinedIn Kᶜ x w from fun x hx y hy => (key x hx).trans (key y hy).symm
  intro x hx
  set C := pathComponentIn Kᶜ x
  by_contra hxw
  have hCW : ∀ z ∈ C, z ∉ f '' (univ ×ˢ ({0}ᶜ : Set ℂ)) := fun z hz hzW =>
    hxw (JoinedIn.trans hz ((hW.joinedIn z hzW w hw).mono hWK))
  have hCclosed : IsClosed C := by
    refine isClosed_of_closure_subset fun y hy => ?_
    by_cases hyK : y ∈ K
    · have hyf : y ∈ range f := by
        rw [hKf] at hyK
        exact image_subset_range f _ hyK
      obtain ⟨z, hzf, hzC⟩ := mem_closure_iff.1 hy _ hf.isOpen_range hyf
      obtain ⟨p, rfl⟩ := hzf
      refine absurd ⟨p, ⟨mem_univ _, fun h0 => ?_⟩, rfl⟩ (hCW _ hzC)
      exact pathComponentIn_subset hzC (hKf ▸ ⟨p, ⟨mem_univ _, h0⟩, rfl⟩)
    · obtain ⟨z, hzy, hzC⟩ := mem_closure_iff.1 hy _ (hclosed.isOpen_compl.pathComponentIn y)
        (mem_pathComponentIn_self hyK)
      exact JoinedIn.trans hzC (JoinedIn.symm hzy)
  have hC : C = univ :=
    IsClopen.eq_univ ⟨hCclosed, hclosed.isOpen_compl.pathComponentIn x⟩
      ⟨x, mem_pathComponentIn_self hx⟩
  obtain ⟨k, hk⟩ : K.Nonempty := range_nonempty _
  exact pathComponentIn_subset (hC ▸ mem_univ k : k ∈ C) hk

end Port

end
