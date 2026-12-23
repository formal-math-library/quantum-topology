/-
The forms at the seam points of a joined graph and their fibre integrals.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.CrossPullback
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedPoints

/-!
# The forms at a crossing

The two forms of the pieces at a crossing are, by the kinds of its two ends, the pairs of
propagators and representatives at a seam point on other vectors, scaled by the values of the
residual variables.  So they are continuous in the seam point and their fibre integral is the
form by which the joined graph replaces them.

## Main results

* `QuantisationTheory.BVBFV.integrable_seamDensity_crossForms`: the contraction is integrable.
* `QuantisationTheory.BVBFV.seamFibre_crossForms_edges`, `seamFibre_crossForms_leafA`,
  `seamFibre_crossForms_leafB`, `seamFibre_crossForms_residual`: the fibre integrals.
* `QuantisationTheory.BVBFV.degreeSum_crossForms`: the degrees.
-/

open Function Set
open scoped Manifold ContDiff
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (Gl : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {c₁ : ResidualBases gf₁} {c₂ : ResidualBases gf₂}
  {ι : Type} {V₁ : Interaction n P₁.M ι} {V₂ : Interaction n P₂.M ι} {K₁ K₂ : ℕ}
  {τ₁ : Fin K₁ → V₁.Monomial} {a : List (c₁.gaugeData.variables ι).Point}
  {τ₂ : Fin K₂ → V₂.Monomial} {c : List (c₂.gaugeData.variables ι).Point} {k : ℕ}
  (D : SeamPairings (endField (V := V₁) (τ := τ₁) (l := a))
    (endField (V := V₂) (τ := τ₂) (l := c)) endOk endOk k)
  {x₁ : Fin K₁ → P₁.M} {y₁ : Fin (boundaryCount c₁.gaugeData a) → P₁.N} {x₂ : Fin K₂ → P₂.M}
  {y₂ : Fin (boundaryCount c₂.gaugeData c) → P₂.N} {r : Fin k}

/-- A residual variable of the first piece at a seam point is one of an `A`-representative. -/
theorem exists_get_end₁ {j : ResidualPosition a} (e₁ : D.end₁ r = Sum.inr j) :
    ∃ (i : ι) (r' : c₁.gaugeData.Res) (v : ℝ), a.get j.1 = ⟨Sum.inl (true, i, r'), v⟩ := by
  have hf := D.field_end₁ r
  rw [e₁] at hf
  obtain ⟨j, hj⟩ := j
  rcases e : a.get j with ⟨⟨inA, i, r'⟩ | q, v⟩
  swap
  · rw [e] at hj
    simp [CompositeIndex.block?] at hj
  simp only [endField, Sum.elim_inr, e, residualEndField] at hf
  cases inA
  · cases hf
  · exact ⟨i, r', v, rfl⟩

/-- A residual variable of the second piece at a seam point is one of a `B`-representative. -/
theorem exists_get_end₂ {j : ResidualPosition c} (e₂ : D.end₂ r = Sum.inr j) :
    ∃ (i : ι) (r' : c₂.gaugeData.Res) (v : ℝ), c.get j.1 = ⟨Sum.inl (false, i, r'), v⟩ := by
  have hf := D.field_end₂ r
  rw [e₂] at hf
  obtain ⟨j, hj⟩ := j
  rcases e : c.get j with ⟨⟨inA, i, r'⟩ | q, v⟩
  swap
  · rw [e] at hj
    simp [CompositeIndex.block?] at hj
  simp only [endField, Sum.elim_inr, e, residualEndField] at hf
  cases inA
  · exact ⟨i, r', v, rfl⟩
  · cases hf

/-- A scaled form on other vectors, as a factor. -/
theorem wedgeValue_smul_comp {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (pre post : List (HomForm W)) {q : ℕ} (v : ℝ)
    (χ : V [⋀^Fin q]→L[ℝ] ℝ) (L : W →L[ℝ] V) {N : ℕ} (w : Fin N → W) :
    wedgeValue (pre ++ HomForm.comp (⟨q, v • χ⟩ : HomForm V) L :: post) w =
      v * wedgeValue (pre ++ HomForm.comp (⟨q, χ⟩ : HomForm V) L :: post) w :=
  wedgeValue_smul pre post v (χ.compContinuousLinearMap L) w

section Forms

variable {h : HalfEdge V₂ c₂.gaugeData τ₂ c} {g : HalfEdge V₁ c₁.gaugeData τ₁ a}
  {j : ResidualPosition c} {j' : ResidualPosition a}

/-- Two propagators at a crossing. -/
theorem crossForms_edges (e₂ : D.end₂ r = Sum.inl h) (e₁ : D.end₁ r = Sum.inl g) (s : Gl.S) :
    crossForms Gl D x₁ y₁ x₂ y₂ r s =
      (crossEdges Gl c₁ c₂ (h.point x₂ y₂) (g.point x₁ y₁) s).map
        (·.comp ((((h.pointDeriv y₂).comp (ContinuousLinearMap.snd ℝ _ _)).prod
          ((g.pointDeriv y₁).comp (ContinuousLinearMap.fst ℝ _ _))).prodMap
            (ContinuousLinearMap.id ℝ (SeamVector n)))) := by
  simp only [crossForms, e₂, e₁]
  rfl

/-- A propagator and a variable of the first piece at a crossing. -/
theorem wedgeValue_crossForms_leafA (e₂ : D.end₂ r = Sum.inl h) (e₁ : D.end₁ r = Sum.inr j')
    {i : ι} {r' : c₁.gaugeData.Res} {v : ℝ} (e : a.get j'.1 = ⟨Sum.inl (true, i, r'), v⟩)
    (s : Gl.S) (N : ℕ) (w : Fin N → _) :
    wedgeValue (crossForms Gl D x₁ y₁ x₂ y₂ r s) w =
      v * wedgeValue ((crossLeafA Gl c₁ c₂ r' (h.point x₂ y₂) s).map
        (·.comp (((h.pointDeriv y₂).comp (ContinuousLinearMap.snd ℝ _ _)).prodMap
          (ContinuousLinearMap.id ℝ (SeamVector n))))) w := by
  simp only [crossForms, e₂, e₁, residualForm, e]
  exact wedgeValue_smul_comp [_] [] v _ _ w

/-- A variable of the second piece and a propagator at a crossing. -/
theorem wedgeValue_crossForms_leafB (e₂ : D.end₂ r = Sum.inr j) (e₁ : D.end₁ r = Sum.inl g)
    {i : ι} {r' : c₂.gaugeData.Res} {v : ℝ} (e : c.get j.1 = ⟨Sum.inl (false, i, r'), v⟩)
    (s : Gl.S) (N : ℕ) (w : Fin N → _) :
    wedgeValue (crossForms Gl D x₁ y₁ x₂ y₂ r s) w =
      v * wedgeValue ((crossLeafB Gl c₁ c₂ r' (g.point x₁ y₁) s).map
        (·.comp (((g.pointDeriv y₁).comp (ContinuousLinearMap.fst ℝ _ _)).prodMap
          (ContinuousLinearMap.id ℝ (SeamVector n))))) w := by
  simp only [crossForms, e₂, e₁, residualForm, e]
  exact wedgeValue_smul_comp [] [_] v _ _ w

/-- The forms of two residual variables at a seam point. -/
abbrev residualPair (j : ResidualPosition c) (j' : ResidualPosition a) (s : Gl.S) :
    List (HomForm (PointVector n × SeamVector n)) :=
  [(residualForm (G := c₂.gaugeData) j.1 (seamPointSnd Gl s)).comp ((seamTangentSnd Gl s).comp
      (ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n))),
    (residualForm (G := c₁.gaugeData) j'.1 (seamPointFst Gl s)).comp ((seamTangentFst Gl s).comp
      (ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n)))]

/-- Two residual variables at a crossing. -/
theorem crossForms_residual (e₂ : D.end₂ r = Sum.inr j) (e₁ : D.end₁ r = Sum.inr j') (s : Gl.S) :
    crossForms Gl D x₁ y₁ x₂ y₂ r s = (residualPair Gl j j' s).map
      (·.comp ((0 : ConfigurationVector n K₁ (boundaryCount c₁.gaugeData a) ×
        ConfigurationVector n K₂ (boundaryCount c₂.gaugeData c) →L[ℝ] PointVector n).prodMap
          (ContinuousLinearMap.id ℝ (SeamVector n)))) := by
  simp only [crossForms, e₂, e₁]
  rfl

/-- They are continuous in the seam point. -/
theorem continuousOn_seamReading_residualPair (e₂ : D.end₂ r = Sum.inr j)
    (e₁ : D.end₁ r = Sum.inr j') (q : ℕ) (e : Gl.S) :
    ContinuousOn (seamReading q (residualPair Gl j j') e) (extChartAt (𝓡 n) e).target := by
  obtain ⟨i₂, r₂, v₂, h₂⟩ := exists_get_end₂ D e₂
  obtain ⟨i₁, r₁, v₁, h₁⟩ := exists_get_end₁ D e₁
  refine ((continuousOn_seamReading_representatives Gl q
    (gf₂.repB _ (c₂.basisB r₂.1 r₂.2)).1.2.1 (gf₁.repA _ (c₁.basisA r₁.1 r₁.2)).1.2.1 e).const_smul
      (v₂ * v₁)).congr fun z _ => seamReading_eq_smul (v₂ * v₁) (fun s N w => ?_) e z
  simp only [residualPair, residualForm, h₁, h₂]
  exact (wedgeValue_smul_comp [] [_] v₂ _ _ w).trans
    ((congrArg (v₂ * ·) (wedgeValue_smul_comp [_] [] v₁ _ _ w)).trans (mul_assoc _ _ _).symm)

end Forms

/-- **The forms at a crossing are continuous in the seam point.** -/
theorem continuousOn_seamReading_crossForms (hx₁ : ∀ v, x₁ v ∉ range (seamPointFst Gl))
    (hy₁ : ∀ b, y₁ b ∉ range Gl.seam₁) (hx₂ : ∀ v, x₂ v ∉ range (seamPointSnd Gl))
    (hy₂ : ∀ b, y₂ b ∉ range Gl.seam₂) (r : Fin k) (e : Gl.S) :
    ContinuousOn (seamReading (crossDegree D r) (fun s => crossForms Gl D x₁ y₁ x₂ y₂ r s) e)
      (extChartAt (𝓡 n) e).target := by
  rcases e₂ : D.end₂ r with h | j <;> rcases e₁ : D.end₁ r with g | j'
  · rw [show crossDegree D r = n by simp only [crossDegree, e₂, e₁],
      funext (crossForms_edges Gl D e₂ e₁)]
    exact continuousOn_seamReading_map_comp (continuousOn_seamReading_crossEdges Gl c₁ c₂
      (point_notMem_seam_snd Gl c₂ hx₂ hy₂ h) (point_notMem_seam_fst Gl c₁ hx₁ hy₁ g) e) _
  · obtain ⟨i, r', v, hv⟩ := exists_get_end₁ D e₁
    rw [show crossDegree D r = c₁.gaugeData.deg r' by simp only [crossDegree, e₂, e₁]; rw [hv]; rfl]
    exact ((continuousOn_seamReading_map_comp (continuousOn_seamReading_crossLeafA Gl c₁ c₂ r'
      (point_notMem_seam_snd Gl c₂ hx₂ hy₂ h) e) _).const_smul v).congr fun z _ =>
        seamReading_eq_smul v (wedgeValue_crossForms_leafA Gl D e₂ e₁ hv) e z
  · obtain ⟨i, r', v, hv⟩ := exists_get_end₂ D e₂
    rw [show crossDegree D r = n + 1 - c₂.gaugeData.deg r' by
      simp only [crossDegree, e₂, e₁]; rw [hv]; rfl]
    exact ((continuousOn_seamReading_map_comp (continuousOn_seamReading_crossLeafB Gl c₁ c₂ r'
      (point_notMem_seam_fst Gl c₁ hx₁ hy₁ g) e) _).const_smul v).congr fun z _ =>
        seamReading_eq_smul v (wedgeValue_crossForms_leafB Gl D e₂ e₁ hv) e z
  · rw [show crossDegree D r = 0 by simp only [crossDegree, e₂, e₁],
      funext (crossForms_residual Gl D e₂ e₁)]
    exact continuousOn_seamReading_map_comp
      (continuousOn_seamReading_residualPair Gl D e₂ e₁ 0 e) _

/-- **The weighted contraction at a crossing is integrable.** -/
theorem integrable_seamDensity_crossForms (hx₁ : ∀ v, x₁ v ∉ range (seamPointFst Gl))
    (hy₁ : ∀ b, y₁ b ∉ range Gl.seam₁) (hx₂ : ∀ v, x₂ v ∉ range (seamPointSnd Gl))
    (hy₂ : ∀ b, y₂ b ∉ range Gl.seam₂) (r : Fin k) (e : Gl.S) :
    MeasureTheory.Integrable (seamDensity Gl.seamOrientation (crossDegree D r)
      (fun s => crossForms Gl D x₁ y₁ x₂ y₂ r s) e) :=
  integrable_seamDensity (continuousOn_seamReading_crossForms Gl D hx₁ hy₁ hx₂ hy₂ r e)

section Fibres

/-- A fibre integral in a degree of another name, as a homogeneous form. -/
theorem homForm_seamFibre_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q q' : ℕ}
    (hq : q = q') {F : Gl.S → List (HomForm (E × SeamVector n))} {b : E [⋀^Fin q']→L[ℝ] ℝ}
    (hb : seamFibre Gl.seamOrientation q' F = b) :
    (⟨q, seamFibre Gl.seamOrientation q F⟩ : HomForm E) = ⟨q', b⟩ := by
  subst hq hb
  rfl

variable {h : HalfEdge V₂ c₂.gaugeData τ₂ c} {g : HalfEdge V₁ c₁.gaugeData τ₁ a}
  {j : ResidualPosition c} {j' : ResidualPosition a}

/-- The fibre integral of two propagators. -/
theorem seamFibre_crossForms_edges (e₂ : D.end₂ r = Sum.inl h) (e₁ : D.end₁ r = Sum.inl g)
    (hx : h.point x₂ y₂ ∉ range (seamPointSnd Gl)) (hy : g.point x₁ y₁ ∉ range (seamPointFst Gl)) :
    (⟨crossDegree D r, seamFibre Gl.seamOrientation (crossDegree D r)
        fun s => crossForms Gl D x₁ y₁ x₂ y₂ r s⟩ : HomForm _) =
      ⟨n, (seamFibre Gl.seamOrientation n
          (crossEdges Gl c₁ c₂ (h.point x₂ y₂) (g.point x₁ y₁))).compContinuousLinearMap
        (((h.pointDeriv y₂).comp (ContinuousLinearMap.snd ℝ _ _)).prod
          ((g.pointDeriv y₁).comp (ContinuousLinearMap.fst ℝ _ _)))⟩ := by
  refine homForm_seamFibre_eq Gl (by simp only [crossDegree, e₂, e₁]) ?_
  rw [funext (crossForms_edges Gl D e₂ e₁)]
  exact seamFibre_crossEdges_comp Gl c₁ c₂ hx hy _

/-- The fibre integral of a propagator and a variable of the first piece. -/
theorem seamFibre_crossForms_leafA (e₂ : D.end₂ r = Sum.inl h) (e₁ : D.end₁ r = Sum.inr j')
    {i : ι} {r' : c₁.gaugeData.Res} {v : ℝ} (e : a.get j'.1 = ⟨Sum.inl (true, i, r'), v⟩)
    (hx : h.point x₂ y₂ ∉ range (seamPointSnd Gl)) :
    (⟨crossDegree D r, seamFibre Gl.seamOrientation (crossDegree D r)
        fun s => crossForms Gl D x₁ y₁ x₂ y₂ r s⟩ : HomForm _) =
      ⟨c₁.gaugeData.deg r', v • (seamFibre Gl.seamOrientation (c₁.gaugeData.deg r')
          (crossLeafA Gl c₁ c₂ r' (h.point x₂ y₂))).compContinuousLinearMap
        ((h.pointDeriv y₂).comp (ContinuousLinearMap.snd ℝ _ _))⟩ := by
  rw [show crossDegree D r = c₁.gaugeData.deg r' by simp only [crossDegree, e₂, e₁]; rw [e]; rfl,
    seamFibre_eq_smul v (wedgeValue_crossForms_leafA Gl D e₂ e₁ e),
    seamFibre_crossLeafA_comp Gl c₁ c₂ r' hx]

/-- The fibre integral of a variable of the second piece and a propagator. -/
theorem seamFibre_crossForms_leafB (e₂ : D.end₂ r = Sum.inr j) (e₁ : D.end₁ r = Sum.inl g)
    {i : ι} {r' : c₂.gaugeData.Res} {v : ℝ} (e : c.get j.1 = ⟨Sum.inl (false, i, r'), v⟩)
    (hy : g.point x₁ y₁ ∉ range (seamPointFst Gl)) :
    (⟨crossDegree D r, seamFibre Gl.seamOrientation (crossDegree D r)
        fun s => crossForms Gl D x₁ y₁ x₂ y₂ r s⟩ : HomForm _) =
      ⟨n + 1 - c₂.gaugeData.deg r', v • (seamFibre Gl.seamOrientation (n + 1 - c₂.gaugeData.deg r')
          (crossLeafB Gl c₁ c₂ r' (g.point x₁ y₁))).compContinuousLinearMap
        ((g.pointDeriv y₁).comp (ContinuousLinearMap.fst ℝ _ _))⟩ := by
  rw [show crossDegree D r = n + 1 - c₂.gaugeData.deg r' by
      simp only [crossDegree, e₂, e₁]; rw [e]; rfl,
    seamFibre_eq_smul v (wedgeValue_crossForms_leafB Gl D e₂ e₁ e),
    seamFibre_crossLeafB_comp Gl c₁ c₂ r' hy]

/-- The fibre integral of two residual variables is their value. -/
theorem seamFibre_crossForms_residual (e₂ : D.end₂ r = Sum.inr j) (e₁ : D.end₁ r = Sum.inr j') :
    (⟨crossDegree D r, seamFibre Gl.seamOrientation (crossDegree D r)
        fun s => crossForms Gl D x₁ y₁ x₂ y₂ r s⟩ : HomForm _) =
      ⟨0, crossValue Gl D r • ContinuousAlternatingMap.constOfIsEmpty ℝ
        (ConfigurationVector n K₁ (boundaryCount c₁.gaugeData a) ×
          ConfigurationVector n K₂ (boundaryCount c₂.gaugeData c)) (Fin 0) (1 : ℝ)⟩ := by
  refine homForm_seamFibre_eq Gl (by simp only [crossDegree, e₂, e₁]) ?_
  rw [show crossValue Gl D r =
    seamFibre Gl.seamOrientation 0 (residualPair Gl j j') Fin.elim0 by
      simp only [crossValue, e₂, e₁],
    funext (crossForms_residual Gl D e₂ e₁),
    seamFibre_comp (continuousOn_seamReading_residualPair Gl D e₂ e₁ 0) _]
  refine ContinuousAlternatingMap.ext fun w => ?_
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.smul_apply]
  exact (congrArg _ (Subsingleton.elim _ _)).trans (mul_one _).symm

end Fibres

/-- **The degree of the forms at a crossing.** -/
theorem degreeSum_crossForms (hLL : ∀ r j j', D.end₂ r = Sum.inr j → D.end₁ r = Sum.inr j' →
      variableFormDegree c₂.gaugeData (c.get j.1).1 +
        variableFormDegree c₁.gaugeData (a.get j'.1).1 = n) (r : Fin k) (s : Gl.S) :
    degreeSum (crossForms Gl D x₁ y₁ x₂ y₂ r s) = crossDegree D r + n := by
  rcases e₂ : D.end₂ r with h | j <;> rcases e₁ : D.end₁ r with g | j' <;>
    simp only [crossForms, crossDegree, e₂, e₁, degreeSum, HomForm.comp, propagatorAt]
  · omega
  · rw [residualForm_degree j'.2]; omega
  · rw [residualForm_degree j.2]; omega
  · rw [residualForm_degree j.2, residualForm_degree j'.2]
    have := hLL r j j' e₂ e₁
    omega

end QuantisationTheory.BVBFV
