import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.QuantumTrace.Isotopy.CuspChart
import Canon.Published3.Surface.CuspChart
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Charts of cusp neighbourhoods

The proofs ask of a cusp chart `Surface.IsCuspChart`, besides the conditions of the official notion
`Published3.IsCuspChart`, that the part of the strip below the height `1` has an open image. In a
surface this holds by invariance of domain, so there the two notions agree.

## Main results

* `Published3.Links.CuspChart.iff_and_isOpen`: the comparison in an arbitrary space.
* `Published3.Links.CuspChart.isCuspChart_iff`: the agreement in a surface.
-/

open Set Topology Module

namespace Published3.Links.CuspChart

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] [MulAction G X] (γ : G)
  (χ : ℝ × Ioc (0 : ℝ) 1 → X)

/-- In any space, a cusp chart of the proofs is an official one for which the part of the strip
below the height `1` has an open image. -/
theorem iff_and_isOpen : Surface.IsCuspChart γ χ ↔
    Published3.IsCuspChart γ χ ∧ IsOpen (χ '' {q | (q.2 : ℝ) < 1}) := by
  constructor
  · intro h
    refine ⟨⟨h.isClosedEmbedding, fun x t => h.map_add_one (x, t), fun g hg => ?_⟩, h.isOpen_image⟩
    by_contra hd
    exact hg (h.mem_zpowers g (not_disjoint_iff_nonempty_inter.1 hd))
  · rintro ⟨h, ho⟩
    refine ⟨h.isClosedEmbedding, ho, fun q => h.apply_add_one q.1 q.2, fun g hg => ?_⟩
    by_contra hn
    exact not_disjoint_iff_nonempty_inter.2 hg (h.disjoint_smul g hn)

/-- A continuous injective map of the strip to a surface, with or without boundary, sends the part
below the height `1` to an open set. -/
theorem isOpen_image {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace H] (I : ModelWithCorners ℝ F H) [ChartedSpace H X]
    (hF : finrank ℝ F = 2) (hc : Continuous χ) (hi : Function.Injective χ) :
    IsOpen (χ '' {q | (q.2 : ℝ) < 1}) := by
  have hV : IsOpen (univ ×ˢ Ioo 0 1 : Set (ℝ × ℝ)) := isOpen_univ.prod isOpen_Ioo
  let g : (univ ×ˢ Ioo 0 1 : Set (ℝ × ℝ)) → X := fun p => χ (p.1.1, ⟨p.1.2, p.2.2.1, p.2.2.2.le⟩)
  have hg : Continuous g := hc.comp (by fun_prop)
  have hgi : Function.Injective g := fun p q h => by
    have h1 := Prod.mk.inj (hi h)
    exact Subtype.ext (Prod.ext h1.1 (congrArg Subtype.val h1.2))
  have ho : IsOpenMap g := Brouwer.isOpenMap_of_continuous_of_injective
    (E := ℝ × ℝ) (by simp [hF]) I.continuous I.injective
    (fun p => have : Nonempty (univ ×ˢ Ioo 0 1 : Set (ℝ × ℝ)) := ⟨p⟩
      ⟨hV.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _, mem_univ _⟩)
    (fun q => ⟨chartAt H q, mem_chart_source H q⟩) hg hgi
  convert ho.isOpen_range
  ext x
  constructor
  · rintro ⟨⟨a, t⟩, ht, rfl⟩
    exact ⟨⟨(a, t), mem_univ _, t.2.1, ht⟩, rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨_, p.2.2.2, rfl⟩

/-- **Cusp charts.** For a group acting on a surface, with or without boundary, the cusp charts of
the proofs are the official ones. -/
theorem isCuspChart_iff {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace H] (I : ModelWithCorners ℝ F H) [ChartedSpace H X]
    (hF : finrank ℝ F = 2) : Surface.IsCuspChart γ χ ↔ Published3.IsCuspChart γ χ := by
  rw [iff_and_isOpen, and_iff_left_iff_imp]
  exact fun h => isOpen_image χ I hF h.isClosedEmbedding.continuous h.isClosedEmbedding.injective

end Published3.Links.CuspChart
