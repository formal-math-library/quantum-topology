/-
The singular one-simplex that runs once around the circle, and its images under homotopic maps.
-/
import Canon.Lemmas.CWComplex.CircleRing
import Canon.Lemmas.SingularHomology.HomotopicChainMap
import Canon.Lemmas.SingularHomology.RelativeFunctor

/-!
# The loop simplex of the circle

The map `t ↦ exp (2 π i t)` of the unit interval, read on the standard one-simplex, is a singular
one-simplex `Circle.loopSimplex` of the circle whose two vertices have the same image and which
is injective otherwise.  Composed with an injective map `f` of the circle into a space `X` it
runs once around the image of `f`, and its chain is a cycle; homotopic maps give homologous
cycles.  This file contains lemmas only:

* `Circle.loopSimplex_comp_spec`: the composite `f ∘ Circle.loopSimplex` runs once around the
  range of an injective map `f`;
* `Circle.exists_isEmbedding_comp_loopSimplex_eq`: conversely a singular one-simplex of a
  Hausdorff space that is injective apart from its two vertices, which have the same image, is
  such a composite, for an embedding `f`;
* `Circle.cycleClass_comp_loopSimplex_eq_of_homotopic`: homotopic maps of the circle carry the
  loop simplex to homologous cycles.
-/

open CategoryTheory AlgebraicTopology Set

universe u v

namespace Circle

/-- The singular one-simplex that runs once around the circle, counterclockwise from the
point `1`: the map `t ↦ exp (2 π i t)` of the unit interval, read on the standard one-simplex. -/
noncomputable def loopSimplex : C(stdSimplex ℝ (Fin 2), Circle) :=
  ⟨fun x => Circle.exp (2 * Real.pi * (stdSimplexHomeomorphUnitInterval x : ℝ)),
    Circle.exp.continuous.comp (continuous_const.mul
      (continuous_subtype_val.comp stdSimplexHomeomorphUnitInterval.continuous))⟩

/-- The value of the loop simplex at a point of the standard one-simplex, read as a point `t` of the
unit interval, is `exp (2 π i t)`. -/
theorem loopSimplex_apply (x : stdSimplex ℝ (Fin 2)) :
    loopSimplex x = Circle.exp (2 * Real.pi * (stdSimplexHomeomorphUnitInterval x : ℝ)) :=
  rfl

/-- The homeomorphism of the standard one-simplex with the unit interval maps the vertex `0` to
`0`. -/
theorem homeo_vertex_zero :
    stdSimplexHomeomorphUnitInterval (stdSimplex.vertex (S := ℝ) (0 : Fin 2)) = 0 := by
  rw [← Hurewicz.homeo_symm_zero, Homeomorph.apply_symm_apply]

/-- The homeomorphism of the standard one-simplex with the unit interval maps the vertex `1` to
`1`. -/
theorem homeo_vertex_one :
    stdSimplexHomeomorphUnitInterval (stdSimplex.vertex (S := ℝ) (1 : Fin 2)) = 1 := by
  rw [← Hurewicz.homeo_symm_one, Homeomorph.apply_symm_apply]

/-- The loop simplex starts at the point `1` of the circle. -/
theorem loopSimplex_vertex_zero : loopSimplex (stdSimplex.vertex 0) = 1 := by
  rw [loopSimplex_apply, homeo_vertex_zero, Set.Icc.coe_zero, mul_zero, Circle.exp_zero]

/-- The loop simplex ends at the point `1` of the circle. -/
theorem loopSimplex_vertex_one : loopSimplex (stdSimplex.vertex 1) = 1 := by
  rw [loopSimplex_apply, homeo_vertex_one, Set.Icc.coe_one, mul_one, Circle.exp_two_pi]

/-- The loop simplex is injective apart from its two vertices. -/
theorem loopSimplex_eq_imp {s t : stdSimplex ℝ (Fin 2)} (h : loopSimplex s = loopSimplex t) :
    s = t ∨ (s = stdSimplex.vertex 0 ∧ t = stdSimplex.vertex 1) ∨
      (s = stdSimplex.vertex 1 ∧ t = stdSimplex.vertex 0) := by
  rw [loopSimplex_apply, loopSimplex_apply, Circle.exp_eq_exp] at h
  obtain ⟨m, hm⟩ := h
  set a := stdSimplexHomeomorphUnitInterval s with ha
  set b := stdSimplexHomeomorphUnitInterval t with hb
  have ha0 : (0 : ℝ) ≤ a := a.2.1
  have ha1 : (a : ℝ) ≤ 1 := a.2.2
  have hb0 : (0 : ℝ) ≤ b := b.2.1
  have hb1 : (b : ℝ) ≤ 1 := b.2.2
  have hpi := Real.pi_pos
  have hab : (a : ℝ) = b + m := by
    have h1 : 2 * Real.pi * ((a : ℝ) - (b + m)) = 0 := by linarith
    rcases mul_eq_zero.1 h1 with h2 | h2
    · linarith
    · linarith
  have hm1 : (-2 : ℝ) < m := by linarith
  have hm2 : (m : ℝ) < 2 := by linarith
  have hm1' : (-2 : ℤ) < m := by exact_mod_cast hm1
  have hm2' : m < 2 := by exact_mod_cast hm2
  have hs : s = stdSimplexHomeomorphUnitInterval.symm a := by
    rw [ha, Homeomorph.symm_apply_apply]
  have ht : t = stdSimplexHomeomorphUnitInterval.symm b := by
    rw [hb, Homeomorph.symm_apply_apply]
  have hcases : m = -1 ∨ m = 0 ∨ m = 1 := by omega
  rcases hcases with rfl | rfl | rfl
  · right; left
    have ha' : a = 0 := Subtype.ext (by push_cast at hab; rw [Set.Icc.coe_zero]; linarith)
    have hb' : b = 1 := Subtype.ext (by push_cast at hab; rw [Set.Icc.coe_one]; linarith)
    rw [hs, ht, ha', hb', Hurewicz.homeo_symm_zero, Hurewicz.homeo_symm_one]
    exact ⟨rfl, rfl⟩
  · left
    have hab' : a = b := Subtype.ext (by push_cast at hab; linarith)
    rw [hs, ht, hab']
  · right; right
    have ha' : a = 1 := Subtype.ext (by push_cast at hab; rw [Set.Icc.coe_one]; linarith)
    have hb' : b = 0 := Subtype.ext (by push_cast at hab; rw [Set.Icc.coe_zero]; linarith)
    rw [hs, ht, ha', hb', Hurewicz.homeo_symm_zero, Hurewicz.homeo_symm_one]
    exact ⟨rfl, rfl⟩

/-- The loop simplex covers the circle. -/
theorem loopSimplex_surjective : Function.Surjective loopSimplex := by
  intro w
  have h1 := Complex.neg_pi_lt_arg (w : ℂ)
  have h2 := Complex.arg_le_pi (w : ℂ)
  have hpi := Real.pi_pos
  by_cases h : 0 ≤ Complex.arg (w : ℂ)
  · have hmem : Complex.arg (w : ℂ) / (2 * Real.pi) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg h (by positivity), (div_le_one (by positivity)).2 (by linarith)⟩
    refine ⟨stdSimplexHomeomorphUnitInterval.symm ⟨_, hmem⟩, ?_⟩
    rw [loopSimplex_apply, Homeomorph.apply_symm_apply]
    change Circle.exp (2 * Real.pi * (Complex.arg (w : ℂ) / (2 * Real.pi))) = w
    rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi) ≠ 0), Circle.exp_arg]
  · have h' : Complex.arg (w : ℂ) < 0 := not_le.1 h
    have hmem : (Complex.arg (w : ℂ) + 2 * Real.pi) / (2 * Real.pi) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) (by positivity), (div_le_one (by positivity)).2 (by linarith)⟩
    refine ⟨stdSimplexHomeomorphUnitInterval.symm ⟨_, hmem⟩, ?_⟩
    rw [loopSimplex_apply, Homeomorph.apply_symm_apply]
    change Circle.exp (2 * Real.pi * ((Complex.arg (w : ℂ) + 2 * Real.pi) / (2 * Real.pi))) = w
    rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi) ≠ 0), Circle.exp_add_two_pi,
      Circle.exp_arg]

section Spec

variable {X : Type*} [TopologicalSpace X]

/-- The composite of the loop simplex with an injective map `f` of the circle runs once around
the range of `f`: its two vertices have the same image, it is injective otherwise, and its
range is the range of `f`. -/
theorem loopSimplex_comp_spec (f : C(Circle, X)) (hf : Function.Injective f) :
    (f.comp loopSimplex) (stdSimplex.vertex 0) = (f.comp loopSimplex) (stdSimplex.vertex 1) ∧
      (∀ s t, (f.comp loopSimplex) s = (f.comp loopSimplex) t →
        s = t ∨ (s = stdSimplex.vertex 0 ∧ t = stdSimplex.vertex 1) ∨
          (s = stdSimplex.vertex 1 ∧ t = stdSimplex.vertex 0)) ∧
      range (f.comp loopSimplex) = range f := by
  refine ⟨?_, fun s t h => loopSimplex_eq_imp (hf h), ?_⟩
  · rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, loopSimplex_vertex_zero,
      loopSimplex_vertex_one]
  · rw [ContinuousMap.coe_comp, range_comp, loopSimplex_surjective.range_eq, image_univ]

/-- The loop simplex is a quotient map of the standard one-simplex onto the circle. -/
theorem isQuotientMap_loopSimplex : Topology.IsQuotientMap loopSimplex :=
  loopSimplex.continuous.isClosedMap.isQuotientMap loopSimplex.continuous loopSimplex_surjective

/-- A singular one-simplex of a Hausdorff space whose two vertices have the same image and
which is injective otherwise is the composite of the loop simplex with an embedding of the
circle. -/
theorem exists_isEmbedding_comp_loopSimplex_eq [T2Space X] (σ : C(stdSimplex ℝ (Fin 2), X))
    (h0 : σ (stdSimplex.vertex 0) = σ (stdSimplex.vertex 1))
    (hinj : ∀ s t, σ s = σ t → s = t ∨ (s = stdSimplex.vertex 0 ∧ t = stdSimplex.vertex 1) ∨
      (s = stdSimplex.vertex 1 ∧ t = stdSimplex.vertex 0)) :
    ∃ γ : C(Circle, X), Topology.IsEmbedding γ ∧ γ.comp loopSimplex = σ := by
  have hfac : Function.FactorsThrough σ loopSimplex := by
    intro s t hst
    rcases loopSimplex_eq_imp hst with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact h0
    · exact h0.symm
  refine ⟨isQuotientMap_loopSimplex.lift σ hfac, ?_, isQuotientMap_loopSimplex.lift_comp σ hfac⟩
  have hcomp : ∀ s, isQuotientMap_loopSimplex.lift σ hfac (loopSimplex s) = σ s := fun s =>
    congrArg (fun f : C(stdSimplex ℝ (Fin 2), X) => f s)
      (isQuotientMap_loopSimplex.lift_comp σ hfac)
  refine (Continuous.isClosedEmbedding (ContinuousMap.continuous _) ?_).isEmbedding
  intro x y hxy
  obtain ⟨s, rfl⟩ := loopSimplex_surjective x
  obtain ⟨t, rfl⟩ := loopSimplex_surjective y
  rw [hcomp, hcomp] at hxy
  rcases hinj s t hxy with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · rw [loopSimplex_vertex_zero, loopSimplex_vertex_one]
  · rw [loopSimplex_vertex_zero, loopSimplex_vertex_one]

end Spec

variable {X : Type} [TopologicalSpace X]

/-- The chain of the composite of the loop simplex with a map of the circle is a cycle. -/
theorem isCycle_comp_loopSimplex (R : Type v) [CommRing R] (f : C(Circle, X)) :
    IsCycle R (singularChainComplexB R X) 1
      (singularChainComplexB.ofSimplex R 1 (f.comp loopSimplex)) :=
  isCycle_ofSimplex_one R _ (by
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, loopSimplex_vertex_zero,
      loopSimplex_vertex_one])

/-- Homotopic maps of the circle carry the loop simplex to homologous cycles. -/
theorem cycleClass_comp_loopSimplex_eq_of_homotopic (R : Type v) [CommRing R]
    {f g : C(Circle, X)} (h : f.Homotopic g) :
    cycleClass R (singularChainComplexB R X) 1
        (singularChainComplexB.ofSimplex R 1 (f.comp loopSimplex)) =
      cycleClass R (singularChainComplexB R X) 1
        (singularChainComplexB.ofSimplex R 1 (g.comp loopSimplex)) := by
  have h1 := isCycle_comp_loopSimplex R (ContinuousMap.id Circle)
  rw [ContinuousMap.id_comp] at h1
  exact cycleClass_ofSimplex_comp_eq_of_homotopic R h 1 loopSimplex h1

end Circle
