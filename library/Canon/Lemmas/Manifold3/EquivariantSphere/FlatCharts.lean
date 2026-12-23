/-
Charts in which a surface is a plane or a bent plane.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Flat charts

A surface is flat at a point if a copy of space around the point meets it in a plane.  This is
shown from copies of space in which it is a plane or bent along a line, and from a bicollar of a
sphere which agrees with it near the point.

## Main results

* `EquivariantSphere.exists_flat_chart`, `EquivariantSphere.exists_flat_chart_of_corner`: flat
  charts from product coordinates.
* `EquivariantSphere.exists_flat_chart_of_bicollar`: flat charts on a bicollared sphere.
* `EquivariantSphere.exists_shrink`: coordinates shrunk into an open set.
* `EquivariantSphere.range_subset_closure_inside`: discs lie in the closure of their insides.
-/

open Set Metric Topology

noncomputable section

namespace EquivariantSphere

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
/-- The sphere. -/
private abbrev S2 := Metric.sphere (0 : E3) 1

variable {X : Type*} [TopologicalSpace X] {S : Set X}

/-- An embedded disc lies in the closure of its inside. -/
theorem range_subset_closure_inside {d : closedBall (0 : (EuclideanSpace ℝ (Fin 2))) 1 → X} (hd : IsEmbedding d) :
    range d ⊆ closure (range d \ d '' {p | ‖(p : (EuclideanSpace ℝ (Fin 2)))‖ = 1}) := by
  have hdense : Dense {p : closedBall (0 : (EuclideanSpace ℝ (Fin 2))) 1 | ‖(p : (EuclideanSpace ℝ (Fin 2)))‖ < 1} := by
    intro x
    rw [closure_subtype]
    have h : Subtype.val '' {p : closedBall (0 : (EuclideanSpace ℝ (Fin 2))) 1 | ‖(p : (EuclideanSpace ℝ (Fin 2)))‖ < 1} = ball 0 1 := by
      ext y
      exact ⟨fun ⟨z, hz, hzy⟩ => hzy ▸ mem_ball_zero_iff.2 hz,
        fun hy => ⟨⟨y, ball_subset_closedBall hy⟩, mem_ball_zero_iff.1 hy, rfl⟩⟩
    rw [h, closure_ball _ one_ne_zero]
    exact x.2
  refine ((image_univ (f := d)).symm.subset.trans (image_mono hdense.closure_eq.superset)).trans
    ((image_closure_subset_closure_image hd.continuous).trans (closure_mono ?_))
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨mem_range_self p, fun ⟨q, hq, he⟩ => hp.ne (hd.injective he ▸ hq)⟩

/-- A line mapped increasingly and openly into an interval around zero, fixing zero. -/
theorem exists_shrink_line {δ : ℝ} (hδ : 0 < δ) :
    ∃ σ : ℝ → ℝ, IsOpenEmbedding σ ∧ StrictMono σ ∧ σ 0 = 0 ∧ ∀ a, |σ a| < δ := by
  set g := orderIsoIooNegOneOne ℝ
  refine ⟨fun a => δ * (g a : ℝ), ?_, fun a b h => mul_lt_mul_of_pos_left (g.strictMono h) hδ,
    by simp [g, orderIsoIooNegOneOne, codRestrict], fun a => ?_⟩
  · exact (Homeomorph.mulLeft₀ δ hδ.ne').isOpenEmbedding.comp
      (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp g.toHomeomorph.isOpenEmbedding)
  · rw [abs_mul, abs_of_pos hδ]
    exact mul_lt_of_lt_one_right hδ (abs_lt.2 (g a).2)

/-- **Coordinates shrunk into an open set.** -/
theorem exists_shrink {U : Set ((ℝ × ℝ) × ℝ)} (hU : IsOpen U) (h0 : (0 : (ℝ × ℝ) × ℝ) ∈ U) :
    ∃ σ : ℝ → ℝ, IsOpenEmbedding σ ∧ StrictMono σ ∧ σ 0 = 0 ∧
      ∀ p : (ℝ × ℝ) × ℝ, ((σ p.1.1, σ p.1.2), σ p.2) ∈ U := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hU 0 h0
  obtain ⟨σ, hσ, hmono, hσ0, hbd⟩ := exists_shrink_line hδ
  refine ⟨σ, hσ, hmono, hσ0, fun p => hsub ?_⟩
  simp [Prod.norm_def, hbd]

/-- Space as a product of lines. -/
def threeLines : E3 ≃ₜ (ℝ × ℝ) × ℝ where
  toFun x := ((x 0, x 2), x 1)
  invFun p := !₂[p.1.1, p.2, p.1.2]
  left_inv x := by
    ext i
    fin_cases i <;> rfl
  right_inv _ := rfl

/-- A homeomorphism of the plane taking the corner between the two positive half axes to a
line. -/
def unbend : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun p := (p.1 - p.2, min p.1 p.2)
  invFun p := (p.2 + max p.1 0, p.2 + max (-p.1) 0)
  left_inv p := by
    rcases le_total p.1 p.2 with h | h
    · ext <;> simp [h]
    · ext <;> simp [h]
  right_inv p := by
    rcases le_total p.1 0 with h | h
    · ext <;> simp [h]
    · ext <;> simp [h]

/-- **A flat chart from coordinates**: a surface which a homeomorphism of the coordinate plane
takes to a line is flat. -/
theorem exists_flat_chart {ψ : (ℝ × ℝ) × ℝ → X} (hψ : IsOpenEmbedding ψ) (f : ℝ × ℝ ≃ₜ ℝ × ℝ)
    (h : ∀ p, ψ p ∈ S ↔ (f p.1).2 = 0) :
    ∃ φ : E3 → X, IsOpenEmbedding φ ∧ ψ 0 ∈ range φ ∧ φ ⁻¹' S = {x | x 2 = 0} := by
  refine ⟨ψ ∘ (f.symm.prodCongr (Homeomorph.refl ℝ)) ∘ threeLines,
    hψ.comp ((f.symm.prodCongr _).isOpenEmbedding.comp threeLines.isOpenEmbedding), ?_, ?_⟩
  · rw [range_comp, range_comp, threeLines.surjective.range_eq, image_univ,
      (f.symm.prodCongr _).surjective.range_eq]
    exact mem_image_of_mem ψ (mem_univ _)
  · ext x
    simp [h]
    rfl

/-- **A flat chart at a corner**: in the coordinates the surface is the corner between the
positive half axes times a line. -/
theorem exists_flat_chart_of_corner {ψ : (ℝ × ℝ) × ℝ → X} (hψ : IsOpenEmbedding ψ)
    (h : ∀ p, ψ p ∈ S ↔ min p.1.1 p.1.2 = 0) :
    ∃ φ : E3 → X, IsOpenEmbedding φ ∧ ψ 0 ∈ range φ ∧ φ ⁻¹' S = {x | x 2 = 0} :=
  exists_flat_chart hψ unbend h

/-- A plane of coordinates around a point of the sphere. -/
theorem exists_sphere_plane (x : S2) : ∃ g : ℝ × ℝ → S2, IsOpenEmbedding g ∧ g 0 = x := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set e := stereographic' 2 (-x)
  have hx : x ∈ e.source := by simpa [e] using ne_neg_of_mem_unit_sphere ℝ x
  let A : ℝ × ℝ ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun p => e x + !₂[p.1, p.2]
      invFun := fun y => ((y - e x) 0, (y - e x) 1)
      left_inv := fun p => by simp
      right_inv := fun y => by
        ext i
        fin_cases i <;> simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨e.symm ∘ A, (e.symm.isOpenEmbedding (by simp [e])).comp A.isOpenEmbedding, ?_⟩
  have hA : A 0 = e x := by
    ext i
    fin_cases i <;> simp [A]
  rw [Function.comp_apply, hA, e.left_inv hx]

/-- **A bicollared sphere is flat**, and so is a set which agrees with it near a point. -/
theorem exists_flat_chart_of_bicollar {c : S2 × ℝ → X} (hc : IsOpenEmbedding c) (x : S2)
    {U : Set X} (hU : IsOpen U) (hx : c (x, 0) ∈ U)
    (hS : S ∩ U = range (fun s => c (s, 0)) ∩ U) :
    ∃ φ : E3 → X, IsOpenEmbedding φ ∧ c (x, 0) ∈ range φ ∧ φ ⁻¹' S = {x | x 2 = 0} := by
  obtain ⟨g, hg, hg0⟩ := exists_sphere_plane x
  let ψ₀ : (ℝ × ℝ) × ℝ → X := fun p => c (g (p.1.1, p.2), p.1.2)
  let swap : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ :=
    { toFun := fun p => ((p.1.1, p.2), p.1.2)
      invFun := fun p => ((p.1.1, p.2), p.1.2) }
  have hψ₀ : IsOpenEmbedding ψ₀ :=
    hc.comp ((hg.prodMap IsOpenEmbedding.id).comp swap.isOpenEmbedding)
  obtain ⟨σ, hσ, hmono, hσ0, hin⟩ := exists_shrink (hU.preimage hψ₀.continuous)
    (show ψ₀ 0 ∈ U by simpa [ψ₀, hg0, Prod.mk_zero_zero] using hx)
  have h := exists_flat_chart (S := S) (hψ₀.comp ((hσ.prodMap hσ).prodMap hσ))
    (Homeomorph.refl _) fun p => ?_
  · simpa [ψ₀, hσ0, hg0, Prod.mk_zero_zero] using h
  have hp : ψ₀ ((σ p.1.1, σ p.1.2), σ p.2) ∈ U := hin p
  refine ((and_iff_left hp).symm.trans (Set.ext_iff.1 hS _)).trans ((and_iff_left hp).trans ?_)
  constructor
  · rintro ⟨z, hz⟩
    exact hmono.injective ((Prod.mk.inj (hc.injective hz)).2.symm.trans hσ0.symm)
  · intro h0
    exact ⟨g (σ p.1.1, σ p.2), by simp [ψ₀, show p.1.2 = 0 from h0, hσ0]⟩

end EquivariantSphere
