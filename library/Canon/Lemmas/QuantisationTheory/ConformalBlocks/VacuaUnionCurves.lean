/-
What the curves made of two curves remember of the second curve and of the complex structures.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Paths.DilationPath
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Union.Split
import Canon.Lemmas.Bordism.MarkedTorusLines
import Canon.Lemmas.QuantisationTheory.ConformalBlocks.TorusConnection

/-!
# Unions of curves see the second coordinates and the complex structures

Dilating the coordinates of the second curve spoils a union, and so does changing the complex
structure of a curve away from its points: the tori of twist `0` and `1` have the same point and
coordinate there and different periods.

## Main results

* `QuantisationTheory.VacuaTests.not_isUnion_dilation_right`: the second coordinates count.
* `QuantisationTheory.VacuaTests.exists_not_isUnion_structure`: the structures count.
-/

open AlgebraicTopology BordismB BordismB.MarkedSurface BordismB.SphereTorus Manifold.FlatTorus
  FarTopology.ConformalBlocks FarTopology.PlumbedTorus Filter
open scoped Manifold Real Topology
open Complex (I)

noncomputable section

namespace QuantisationTheory.VacuaTests

variable {S T : MarkedSurface} {m₁ m₂ : ℕ}

/-- **Dilating the coordinates of the second curve spoils a union.** -/
theorem not_isUnion_dilation_right [Nonempty (PointIndex T m₂)] {c₁ : PointedCurve S m₁}
    {c₂ : PointedCurve T m₂} {c : PointedCurve (S.union T) (m₁ + m₂)}
    (h : PointedCurve.IsUnion c₁ c₂ c) :
    ¬ PointedCurve.IsUnion c₁ (c₂.dilation (fun _ => 1) 1) c := by
  intro h'
  obtain ⟨i⟩ := ‹Nonempty (PointIndex T m₂)›
  obtain ⟨-, hs, h0⟩ := c₂.insertion.2 i
  have hev : ∀ᶠ y in 𝓝 (c₂.point i), c₂.coord i y = 0 := by
    filter_upwards [h.2.2.2.2.2 i, h'.2.2.2.2.2 i] with y e e'
    have e1 := (e'.symm.trans e).symm
    rw [PointedCurve.coord_dilation] at e1
    have hf : PointedCurve.dilationFactor 1 1 ≠ 1 := by
      simp [PointedCurve.dilationFactor, -Complex.ofReal_exp]
    have e2 : (PointedCurve.dilationFactor 1 1 - 1) * c₂.coord i y = 0 := by
      linear_combination -e1
    exact (mul_eq_zero.1 e2).resolve_left (sub_ne_zero.2 hf)
  obtain ⟨W, hW, hWo, hWm⟩ := eventually_nhds_iff.1
    (hev.and ((c₂.insertion.coord i).open_source.mem_nhds hs))
  have hsub : c₂.insertion.coord i '' W = {0} := Set.eq_singleton_iff_unique_mem.2
    ⟨⟨_, hWm, h0⟩, fun z ⟨y, hy, hyz⟩ => hyz ▸ (hW y hy).1⟩
  exact not_isOpen_singleton (0 : ℂ)
    (hsub ▸ (c₂.insertion.coord i).isOpen_image_of_subset_source hWo fun y hy => (hW y hy).2)

/-- The coordinate at the further point of the torus does not depend on the twist. -/
theorem midChart_eventuallyEq (k k' : ℤ) :
    midChart k =ᶠ[𝓝 midPoint] midChart k' := by
  have h0 : (0 : ℝ) < (!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) 0 := by norm_num
  have h1 : (!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) 0 < (1 : ℝ) := by norm_num
  have hr : radius ((!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) 0) = 1 := by
    have h : π * (2 : ℝ)⁻¹ = π / 2 := by ring
    simp [radius, h]
  show ∀ᶠ q in 𝓝 (Manifold.FlatTorus.proj !₂[1 / 2, 0]), midChart k q = midChart k' q
  filter_upwards [eventually_collapse_eq (k := k) h0 h1 (by rw [hr]; norm_num)
      (by rw [hr]; norm_num),
    eventually_collapse_eq (k := k') h0 h1 (by rw [hr]; norm_num) (by rw [hr]; norm_num)]
    with q hq hq'
  exact congrArg (· + -1) (hq.symm.trans hq')

/-- Two first curves of one union have a common extension. -/
theorem exists_isExtension_of_isUnion {c₁ c₁' : PointedCurve S m₁} {c₂ : PointedCurve T m₂}
    {c : PointedCurve (S.union T) (m₁ + m₂)} (h : PointedCurve.IsUnion c₁ c₂ c)
    (h' : PointedCurve.IsUnion c₁' c₂ c) :
    ∃ d, IsExtension (Function.Embedding.refl (Fin m₁)) c₁ d ∧
      IsExtension (Function.Embedding.refl (Fin m₁)) c₁' d :=
  ⟨_, h.isExtension.1, h'.isExtension.1⟩

/-- The tori of twist `0` and `1` have no common extension. -/
theorem not_isExtension_torusCurve_one
    (r' : Manifold.FlatTorus 2 → Module.RaySpace (EuclideanSpace ℝ (Fin 2)))
    (d : PointedCurve (SphereTorus.markedTorusWith ∅ r') 1)
    (h₀ : IsExtension (Function.Embedding.refl (Fin 1)) (torusCurve r' 0) d) :
    ¬ IsExtension (Function.Embedding.refl (Fin 1)) (torusCurve r' 1) d := by
  intro h₁
  obtain ⟨Λ₀, hΛ₀, e₀⟩ := TorusConnection.exists_isFrameExponent_re 0
  obtain ⟨Λ₁, hΛ₁, e₁⟩ := TorusConnection.exists_isFrameExponent_re 1
  have u : Λ₀ = Λ₁ := IsFrameExponent.unique (h₀.isFrameExponent hΛ₀)
    (h₁.isFrameExponent hΛ₁)
  have e := congrArg Complex.re u
  rw [e₀, e₁] at e
  have hpos : 0 < ‖cylinder 0 (pt 1 0) - cylinder 0 0‖ :=
    (norm_nonneg _).lt_of_ne fun e => by
      have hp := potential_add_intCast 0 1
      norm_num at hp
      rw [eq_comm, norm_eq_zero] at e
      simp [cylinder_apply, pt, hp, period_pos.ne'] at e
  exact (Real.log_lt_log (div_pos hpos Real.two_pi_pos)
    ((div_lt_div_iff_of_pos_right Real.two_pi_pos).2 TorusConnection.norm_period_zero_lt)).ne e

/-- The further point and the coordinate there of the torus of twist `k`. -/
theorem torusCurve_inr (r' : Manifold.FlatTorus 2 → Module.RaySpace (EuclideanSpace ℝ (Fin 2)))
    (k : ℤ) (i : Fin 1) :
    (torusCurve r' k).point (Sum.inr i) = midPoint ∧
      (torusCurve r' k).coord (Sum.inr i) = midChart k :=
  ⟨rfl, rfl⟩

/-- **A change of the complex structure away from the points spoils a union**: on two tori some
curve made of two curves is not made of one with another structure, though its point and the
coordinate there are the same. -/
theorem exists_not_isUnion_structure :
    ∃ (S : MarkedSurface) (c₀ c₁ : PointedCurve S 1) (c : PointedCurve (S.union S) (1 + 1)),
      PointedCurve.IsUnion c₀ c₀ c ∧
      (∀ i, c₁.point i = c₀.point i ∧ c₁.coord i =ᶠ[𝓝 (c₀.point i)] c₀.coord i) ∧
      ¬ PointedCurve.IsUnion c₁ c₀ c := by
  let r' : Manifold.FlatTorus 2 → Module.RaySpace (EuclideanSpace ℝ (Fin 2)) :=
    fun _ => rayOfNeZero ℝ _ single_zero_one_ne_zero
  let c₀ := torusCurve r' 0
  let c₁ := torusCurve r' 1
  obtain ⟨c, hc⟩ := PointedCurve.exists_isUnion c₀ c₀
  refine ⟨_, c₀, c₁, c, hc, fun i => ?_, fun h => ?_⟩
  · rcases i with p | k
    · exact (Finset.notMem_empty _ p.2).elim
    · obtain ⟨hp₀, hc₀⟩ := torusCurve_inr r' 0 k
      obtain ⟨hp₁, hc₁⟩ := torusCurve_inr r' 1 k
      refine ⟨hp₁.trans hp₀.symm, ?_⟩
      rw [hp₀, hc₀, hc₁]
      exact midChart_eventuallyEq 1 0
  · obtain ⟨d, hd₀, hd₁⟩ := exists_isExtension_of_isUnion hc h
    exact not_isExtension_torusCurve_one r' d hd₀ hd₁

end QuantisationTheory.VacuaTests

end
