/-
The restricted perturbations by the first Chern class.
-/
import Canon.Lemmas.FurtherNotions.DirectionClass.ChernClass
import Canon.Lemmas.FurtherNotions.DirectionClass.Generator
import Canon.Lemmas.SeibergWitten.Chambers.ReducibleClass
import Canon.Lemmas.SeibergWitten.PlaneField.FirstChernClass
import Canon.Manifold.Period

/-!
# The restricted perturbations by the first Chern class

Let `σ` be the `Spin^c` structure of a vector field `u` without zeros on a closed oriented
three-manifold.  The restricted perturbations are the closed two-forms whose class is not
`2π c(σ)`, for the first Chern class `c(σ)` of the planes complementary to `u`.

## Main results

* `SeibergWitten.mem_restrictedPerturbations_iff_firstChernClass`
-/

open AlgebraicTopology Manifold Module FurtherNotions.DirectionClass Set
open scoped Manifold ContDiff

noncomputable section

namespace SeibergWitten

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [Nonempty M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {u : (x : M) → TangentSpace I x} {k : ℕ}

/-- **The restricted perturbations are the closed two-forms whose class is not `2π c(σ)`.**  Classes
are compared by Poincaré duality: `y` is the dual of the first Chern class `c` of the `Spin^c`
structure `σ` of the field `u`, and `η` is dual to `2π y`. -/
theorem mem_restrictedPerturbations_iff_firstChernClass {o : Manifold.Orientation I M}
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (hu : ContMDiff I I.tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle I M)) (hu0 : ∀ x, u x ≠ 0)
    {z : singularChain M 3} (hz : IsFundamentalCycle o z)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} :
    η ∈ restrictedPerturbations he u k ↔ η ∈ closedTwoForms he k ∧
      ¬ ∃ c y, IsFirstChernClass o u c ∧ IsCapProduct c (cycleClass ℤ (singularChainComplexB ℤ M) 3
        ((singularChainLinearEquivFinsupp ℤ M 3).symm z)) y ∧
          IsPeriodDual I o η (2 * Real.pi) y := by
  refine and_congr_right fun hη => not_congr ?_
  obtain ⟨μ, hμ⟩ := exists_isSphereGenerator
  have hv0 : ∀ x, (-u) x ≠ 0 := fun x => neg_ne_zero.2 (hu0 x)
  have hn : PlaneField.antipode.comp (directionMap he hu.continuous hu0) =
      directionMap he hu.neg_section.continuous hv0 :=
    ContinuousMap.ext fun x => Subtype.ext (WithLp.ofLp_injective 2
      (direction_neg_field he u x).symm)
  have hz0 : singularChainBoundary M 3 z = 0 := hz.boundary_eq_zero
  obtain ⟨y₀, hy₀⟩ := exists_isCapProduct (p := 1) (q := 2)
    (singularCohomologyB.map ℤ ℤ 2 (directionMap he hu.continuous hu0) μ) hz0
  obtain ⟨y₁, hy₁⟩ := exists_isCapProduct (p := 1) (q := 2)
    (singularCohomologyB.map ℤ ℤ 2 (directionMap he hu.neg_section.continuous hv0) μ) hz0
  have hc (c) := isFirstChernClass_iff he ho (n := directionMap he hu.continuous hu0)
    (fun x => PlaneField.exists_eq_smul_direction he (hu0 x)) hμ (c := c)
  have h₀ := isTuraevClass_of_isCapProduct he hu hu0 ho (hasSmoothCycle hz) hz0 hμ hy₀
  have h₁ := isTuraevClass_of_isCapProduct he hu.neg_section hv0 ho (hasSmoothCycle hz) hz0 hμ hy₁
  -- the value of the class of a map to the circle on the dual of the Chern class
  have key {F α} (hF : ContMDiff I 𝓘(ℝ, ℂ) ∞ F) (hα : IsWindingHom F α) :
      2 * Real.pi * (α (y₀ - y₁) : ℝ) = 4 * Real.pi * IsTuraevClass.degree o he F u := by
    have e₁ : IsTuraevClass.degree o he F (-u) = -IsTuraevClass.degree o he F u :=
      degree_neg_field o he F u
    rw [show α (y₀ - y₁) = α y₀ - α y₁ from map_sub α _ _, Int.cast_sub,
      ← h₀.2.2.2.2.2 F α hF hα, ← h₁.2.2.2.2.2 F α hF hα, e₁]
    ring
  rw [exists_reducible_iff_forall_integral o ho hu hu0 hη]
  constructor
  · refine fun h => ⟨_, y₀ - y₁, (hc _).2 rfl, ?_, inferInstance, inferInstance, by simp,
      fun F α hF h1 hα => (h F hF h1).trans (key hF hα).symm⟩
    rw [hn]
    exact isCapProduct_sub (p := 1) (q := 2) hz0 hy₀ hy₁
  · rintro ⟨c, y, hcu, hy, -, -, -, h⟩ F hF h1
    obtain rfl := (hc c).1 hcu
    rw [hn] at hy
    obtain rfl : y = y₀ - y₁ := eq_of_isCapProduct (p := 1) (q := 2) hz0 hy
      (isCapProduct_sub (p := 1) (q := 2) hz0 hy₀ hy₁)
    obtain ⟨α, hα⟩ := exists_isWindingHom_of_compact I hF.continuous h1
    exact (h F α hF h1 hα).trans (key hF hα)

end SeibergWitten
