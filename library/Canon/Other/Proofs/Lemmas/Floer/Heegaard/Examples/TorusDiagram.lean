import Canon.Other.Proofs.Lemmas.Floer.Heegaard.HFHat
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Examples.TorusSystem

/-!
# The diagram of genus one with one crossing

On the flat torus the two coordinate circles and a base point off them form a pointed Heegaard
diagram with one generator and one region.
-/

noncomputable section

open Metric Set Function Module Filter
open scoped Manifold ContDiff Topology

namespace Canon.Floer.Heegaard.Examples

/-- The torus with its two coordinate circles and one base point, as a pointed Heegaard
diagram. -/
def torusDiagram : PointedHeegaardDiagram where
  surface := T2
  orientation := FlatTorus.orientation 2
  genus := 1
  numBasepoints := 1
  isSurfaceOfGenus := isSurfaceOfType_flatTorus
  numBasepoints_pos := one_pos
  curves := torusSystem
  alpha_circle _ := ⟨_, isSmoothEmbedding_axisCircle 0 0, by
    rw [range_axisCircle]; exact Set.ext fun x => by simp [torusSystem, FlatTorus.quot,
        Fin.forall_fin_two]⟩
  beta_circle _ := ⟨_, isSmoothEmbedding_axisCircle 0 1, by
    rw [range_axisCircle]; exact Set.ext fun x => by simp [torusSystem, FlatTorus.quot,
        Fin.forall_fin_two]⟩
  alpha_disjoint i j h := absurd (Subsingleton.elim (α := Fin 1) i j) h
  beta_disjoint i j h := absurd (Subsingleton.elim (α := Fin 1) i j) h
  isTransverse p hp := by
    rw [crossings_torusSystem, mem_singleton_iff] at hp
    exact hp ▸ nonempty_crossingChart_torus
  base_mem_complement := base_mem_complement_torus
  existsUnique_base_alpha z hz := by
    refine existsUnique_base_torus (U := torusSystem.alphaUnionᶜ) ?_
      (fun h => base_mem_complement_torus 0 (Or.inl h)) hz
    rw [alphaUnion_torusSystem, compl_circle_eq]
    exact isPreconnected_image_of_convex
      ((convex_Ioo 0 1).linear_preimage (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1).toLinearMap)
  existsUnique_base_beta z hz := by
    refine existsUnique_base_torus (U := torusSystem.betaUnionᶜ) ?_
      (fun h => base_mem_complement_torus 0 (Or.inr h)) hz
    rw [betaUnion_torusSystem, compl_circle_eq]
    exact isPreconnected_image_of_convex
      ((convex_Ioo 0 1).linear_preimage (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 0).toLinearMap)

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

/-- The torus diagram is nice: its only region holds the base point. -/
theorem isNice_torusDiagram : torusDiagram.IsNice := fun R hR => by
  refine absurd ?_ (hR (0 : Fin 1))
  have := subsingleton_region_torusSystem
  exact ⟨⟨_, base_mem_complement_torus 0⟩,
    Subsingleton.elim (α := torusSystem.Region) _ _, rfl⟩

/-- The torus diagram is admissible. -/
theorem isAdmissible_torusDiagram : torusDiagram.IsAdmissible :=
  fun _ hφ _ => eq_zero_of_base_torusSystem hφ.2

/-- The torus diagram has one generator. -/
theorem card_generator_torusDiagram : Nat.card torusDiagram.curves.Generator = 1 := by
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun x y => ?_⟩,
    ⟨⟨fun _ => FlatTorus.quot 0, Equiv.refl _, fun _ => ⟨?_, ?_⟩⟩⟩⟩
  · refine CurveSystem.Generator.ext (funext fun i => ?_)
    have key : ∀ z : torusDiagram.curves.Generator, z.point i = FlatTorus.quot 0 := fun z => by
      obtain ⟨σ, hσ⟩ := z.exists_perm
      have := (Set.ext_iff.1 crossings_torusSystem (z.point i)).1
        ⟨mem_iUnion.2 ⟨i, (hσ i).1⟩, mem_iUnion.2 ⟨σ i, (hσ i).2⟩⟩
      exact this
    rw [key x, key y]
  · show FlatTorus.quot (0 : E2) 1 = 0
    simp [FlatTorus.quot]
  · show FlatTorus.quot (0 : E2) 0 = 0
    simp [FlatTorus.quot]

/-- The homology of the torus diagram has rank one. -/
theorem finrank_combinatorialHFHat_torusDiagram : finrank (ZMod 2)
    (torusDiagram.combinatorialHFHat isNice_torusDiagram isAdmissible_torusDiagram) = 1 := by
  have key : ∀ n x y φ, 0 < n →
      ¬ torusDiagram.curves.IsEmptyEmbeddedPolygon torusDiagram.orientation n x y φ := by
    intro n x y φ hn h
    obtain rfl : φ = 0 := eq_zero_of_base_torusSystem h.isBasepointFreeDomain.base
    have hv : torusDiagram.curves.vertices torusDiagram.orientation 0 = ∅ :=
      eq_empty_of_forall_notMem fun p hp => by
        have := hp.2
        simp [CurveSystem.cornerSum, CurveSystem.quadrantMult, CurveSystem.mult] at this
    have := h.card_vertices
    rw [hv, ncard_empty] at this
    omega
  rw [torusDiagram.finrank_combinatorialHFHat_of_boundaryCoeff_eq_zero _ _ fun x y => ?_,
    card_generator_torusDiagram]
  have : IsEmpty {φ : torusDiagram.curves.Chain //
      torusDiagram.curves.IsEmptyEmbeddedPolygon torusDiagram.orientation 1 x y φ ∨
        torusDiagram.curves.IsEmptyEmbeddedPolygon torusDiagram.orientation 2 x y φ} :=
    ⟨fun φ => φ.2.elim (key 1 _ _ _ one_pos) (key 2 _ _ _ two_pos)⟩
  rw [CurveSystem.boundaryCoeff, Nat.card_of_isEmpty, Nat.cast_zero]

end Canon.Floer.Heegaard.Examples

end
