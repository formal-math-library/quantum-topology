/-
A curve for two orders of glueing.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.CommSeams
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.Independence
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Adapted
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.MarkedFunctions

/-!
# A curve for two orders of glueing

Two glueings at disjoint pairs of points have a curve adapted to both, with two further points in
each component, coordinates with disjoint domains and discs of one radius.

## Main results

* `FarTopology.ConformalBlocks.exists_commCurve`: the curve.
-/

noncomputable section

open BordismB BordismB.MarkedSurface CFT Set
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks

variable {S S₁ S₂ S₁₂ : MarkedSurface} {p q a b : S.points} {a₁ b₁ : S₁.points}
  {p₂ q₂ : S₂.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {d : Module.RaySpace (TangentSpace (𝓡 2) (a : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (b : S.surface.carrier))}
  {d₁ : Module.RaySpace (TangentSpace (𝓡 2) (a₁ : S₁.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (b₁ : S₁.surface.carrier))}
  {c₂ : Module.RaySpace (TangentSpace (𝓡 2) (p₂ : S₂.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q₂ : S₂.surface.carrier))}

/-- A curve with its coordinates restricted to disjoint open sets about the points. -/
theorem PointedCurve.exists_disjoint_coordDomains {m : ℕ} (k : PointedCurve S m) :
    ∃ k' : PointedCurve S m, k'.point = k.point ∧ k'.coord = k.coord ∧
      Pairwise fun i j => Disjoint (k'.coordDomain i) (k'.coordDomain j) := by
  obtain ⟨U, hU, hdisj⟩ := (finite_range k.point).t2_separation
  let e : PointIndex S m → OpenPartialHomeomorph k.complexStructure.Curve ℂ := fun i =>
    (k.insertion.coord i).restr (U (k.point i))
  let P : InsertionData k.complexStructure.Curve (PointIndex S m) :=
    ⟨((k.insertion.1.1 : PointIndex S m ↪ k.complexStructure.Curve), e), fun i =>
      ⟨restr_mem_maximalAtlas (contDiffGroupoid ω 𝓘(ℂ)) (k.insertion.2 i).1
          (hU (k.point i)).2,
        ⟨(k.insertion.2 i).2.1, mem_interior.2
          ⟨U (k.point i), subset_rfl, (hU (k.point i)).2, (hU (k.point i)).1⟩⟩,
        (k.insertion.2 i).2.2⟩⟩
  refine ⟨⟨k.complexStructure, P, k.point_inl, k.exists_point_mem, k.coord_ray⟩, rfl, rfl,
    fun i j hij => ?_⟩
  refine (hdisj (mem_range_self i) (mem_range_self j)
    (k.insertion.point_injective.ne hij)).mono ?_ ?_ <;>
    exact fun y hy => interior_subset hy.2

/-- **The curve of two orders of glueing**: adapted to both glueings, with two further points in
each component, disjoint coordinate domains, and a disc radius. -/
theorem exists_commCurve {G₁ : S.Glueing p q c S₁} {G₁₂ : S₁.Glueing a₁ b₁ d₁ S₁₂}
    {G₂ : S.Glueing a b d S₂} {G₂₁ : S₂.Glueing p₂ q₂ c₂ S₁₂}
    (h : MarkedSurface.Glueing.IsCommuting G₁ G₁₂ G₂ G₂₁) :
    ∃ (m : ℕ) (k : PointedCurve S m) (r : ℝ), k.IsAdapted c ∧ k.IsAdapted d ∧
      (∀ x, ∃ i j, i ≠ j ∧
        k.point (Sum.inr i) ∈ connectedComponent (α := S.surface.carrier) x ∧
        k.point (Sum.inr j) ∈ connectedComponent (α := S.surface.carrier) x) ∧
      Pairwise (fun i j => Disjoint (k.coordDomain i) (k.coordDomain j)) ∧
      IsDiscRadius k.insertion r := by
  obtain ⟨hap, haq⟩ := MarkedSurface.Glueing.ne_left_and_ne_right G₁ h.collapse_a
  obtain ⟨hbp, hbq⟩ := MarkedSurface.Glueing.ne_left_and_ne_right G₁ h.collapse_b
  obtain ⟨m, k, hkc, hkd, hpts⟩ := PointedCurve.exists_isAdapted_two G₁.isGlueingMap
    G₂.isGlueingMap hap haq hbp hbq
  obtain ⟨n, x, hx, hcov⟩ :=
    exists_embedding_meeting_components S.surface (finite_range k.point)
  obtain ⟨k₁, -, hext, hnew⟩ := k.exists_extension x hx
  obtain ⟨k₂, hpt, hcoord, hdisj⟩ := k₁.exists_disjoint_coordDomains
  obtain ⟨r, hr⟩ := exists_isDiscRadius k₂.insertion
  refine ⟨m + n, k₂, r, ?_, ?_, fun y => ?_, hdisj, hr⟩
  · unfold PointedCurve.IsAdapted
    rw [hcoord]
    exact hext.isAdapted_iff.2 hkc
  · unfold PointedCurve.IsAdapted
    rw [hcoord]
    exact hext.isAdapted_iff.2 hkd
  · obtain ⟨i, hi⟩ := hpts y
    obtain ⟨j, hj⟩ := hcov y
    refine ⟨Fin.castAdd n i, Fin.natAdd m j, fun he => ?_, ?_, ?_⟩
    · have := congrArg Fin.val he
      simp at this
      exact i.2.not_ge ((Nat.le_add_right _ _).trans_eq this.symm)
    · rw [hpt, show k₁.point (Sum.inr (Fin.castAdd n i)) = k.point (Sum.inr i) from
        (hext.2 (Sum.inr i)).1]
      exact hi
    · rw [hpt, hnew]
      exact hj

end FarTopology.ConformalBlocks

end
