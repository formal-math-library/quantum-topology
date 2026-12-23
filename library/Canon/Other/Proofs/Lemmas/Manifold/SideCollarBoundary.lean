import Canon.Other.Proofs.Lemmas.Manifold.SubtypeHalfSpaceChart
import Mathlib.Topology.IsLocalHomeomorph

/-!
# A side of a collared surface is a manifold with boundary

In a three-manifold without boundary let an open collar of a surface meet a set in the half of
non-positive height, the rest of the set being open. Then the set is a manifold with boundary the
middle of the collar.

## Main results

* `Canon.isTopologicalManifoldWithBoundary_of_sideCollar`
-/

noncomputable section

open Set Topology

namespace Canon

/-- A set which meets an open collar of a surface in the closed lower half and is open off the
middle is a manifold with boundary the middle. -/
theorem isTopologicalManifoldWithBoundary_of_sideCollar {X S : Type*} [TopologicalSpace X]
    [T2Space X] [SecondCountableTopology X] [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] (hX : manifoldInterior 3 X = univ)
    {C : S × ℝ → X} (hC : IsOpenEmbedding C) {U : Set X} (hU : ∀ p, C p ∈ U ↔ p.2 ≤ 0)
    (hopen : IsOpen (U \ range fun s => C (s, 0))) :
    IsTopologicalManifoldWithBoundary 3 U ∧
      Subtype.val '' manifoldBoundary 3 U = range fun s => C (s, 0) := by
  have hint : ∀ x : U, (x : X) ∉ range (fun s => C (s, 0)) → x ∈ manifoldInterior 3 U := by
    intro x hx
    obtain ⟨c, hc⟩ := (hX ▸ mem_univ (x : X) : (x : X) ∈ manifoldInterior 3 X)
    set v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 - c x 0)
    set φ := (c.restrOpen _ hopen).trans (Homeomorph.addRight v).toOpenPartialHomeomorph
    set W : Set (EuclideanSpace ℝ (Fin 3)) := {y | 0 < y 0}
    have hW : IsOpen W := isOpen_lt continuous_const (by fun_prop)
    set ψ := φ.trans (OpenPartialHomeomorph.ofSet W hW)
    have hxψ : (x : X) ∈ ψ.source := by
      simp [ψ, φ, W, v, hc, x.2, hx]
    obtain ⟨e, he, hev⟩ := exists_subtype_halfSpace_chart ψ (S := U) (fun y hy => by
      simp only [ψ, φ, W, OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage,
        OpenPartialHomeomorph.restrOpen_source, OpenPartialHomeomorph.ofSet_source] at hy
      exact iff_of_true hy.1.1.2.1 (le_of_lt hy.2)) hxψ
    rw [OpenPartialHomeomorph.mem_manifoldInterior_iff e he]
    refine mem_manifoldInterior_of_pos ?_
    rw [hev]
    simp [ψ, φ, v]
  have hcol : ∀ s, ∃ e : OpenPartialHomeomorph U (EuclideanHalfSpace 3),
      (⟨C (s, 0), (hU _).2 le_rfl⟩ : U) ∈ e.source ∧
        (e ⟨C (s, 0), (hU _).2 le_rfl⟩).val 0 = 0 := fun s => by
    have : Nonempty (S × ℝ) := ⟨(s, 0)⟩
    let L : EuclideanSpace ℝ (Fin 2) × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3) :=
      { toFun := fun a => !₂[-a.2, a.1 0, a.1 1]
        invFun := fun v => (!₂[v 1, v 2], -v 0)
        left_inv := fun a => Prod.ext (PiLp.ext fun l => by fin_cases l <;> simp) (by simp)
        right_inv := fun v => PiLp.ext fun l => by fin_cases l <;> simp
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    set K := hC.toOpenPartialHomeomorph C
    set Ψ := (K.symm.trans ((chartAt (EuclideanSpace ℝ (Fin 2)) s).prod
      (OpenPartialHomeomorph.refl ℝ))).trans L.toOpenPartialHomeomorph
    have hK : ∀ a, K.symm (C a) = a := fun a => hC.toOpenPartialHomeomorph_left_inv C
    have hsrc : C (s, 0) ∈ Ψ.source := by simp [Ψ, hK, K]
    obtain ⟨e, he, hev⟩ := exists_subtype_halfSpace_chart Ψ (S := U) (fun y hy => by
      simp only [Ψ, OpenPartialHomeomorph.trans_source, mem_inter_iff] at hy
      obtain ⟨a, rfl⟩ : y ∈ range C := by simpa [K] using hy.1.1
      simp [Ψ, L, hK, hU]) (x := ⟨C (s, 0), (hU _).2 le_rfl⟩) hsrc
    exact ⟨e, he, by rw [hev]; simp [Ψ, L, hK]⟩
  refine ⟨⟨inferInstance, inferInstance, fun x => ?_⟩, Subset.antisymm ?_ ?_⟩
  · by_cases hx : (x : X) ∈ range fun s => C (s, 0)
    · obtain ⟨s, hs⟩ := hx
      obtain rfl : (⟨C (s, 0), (hU _).2 le_rfl⟩ : U) = x := Subtype.ext hs
      exact (hcol s).imp fun e h => h.1
    · exact exists_halfSpace_chart_of_mem_manifoldInterior (hint x hx)
  · rintro _ ⟨x, hx, rfl⟩
    exact by_contra fun h => hx (hint x h)
  · rintro _ ⟨s, rfl⟩
    obtain ⟨e, he, h0⟩ := hcol s
    exact ⟨_, (OpenPartialHomeomorph.mem_manifoldBoundary_iff e he).2
      (mem_manifoldBoundary_halfSpace_iff.2 h0), rfl⟩

end Canon
