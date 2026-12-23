/-
Adapted coordinates at a vertex of a marked diagram.
-/
import Canon.Lemmas.Diagram.MarkedImage
import Canon.Lemmas.Diagram.MarkedShadow.Chart
import Canon.Lemmas.Manifold.InteriorChart
import Canon.Lemmas.Skein.MarkedReidemeister.Flip.CircleCoord

/-!
# Adapted coordinates at a vertex of a marked diagram

At a vertex of a marked diagram on a Hausdorff surface, passed at the parameters `s₀` of the
`i`-th circle and `t₀` of the `j`-th circle, there are smooth local coordinates `e` of the
surface and a scale `ρ > 0` such that, for `|X| < 6`, the point of the first branch at the
parameter `s₀ + ρ X` has the coordinates `(X, 0)` and the point of the second branch at the
parameter `t₀ + ρ X` has the coordinates `(X, X)`, the open square of half-width `6` lies in the
image of the coordinates, and over this square the diagram consists of these two arcs only.

## Main definitions and results

* `Diagram.frameShear ρ`: the linear automorphism `(x, y) ↦ ((x + y) / ρ, y / ρ)` of the plane.
* `Diagram.MarkedDiagram.IsVertexFrame`: the coordinates `e` and the scale `ρ` are adapted to
  the vertex.
* `Diagram.MarkedDiagram.exists_isVertexFrame`: adapted coordinates exist at every vertex.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Diagram

/-- The linear automorphism `(x, y) ↦ ((x + y) / ρ, y / ρ)` of the plane. -/
def frameShear (ρ : ℝ) (hρ : ρ ≠ 0) : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => !₂[(y 0 + y 1) / ρ, y 1 / ρ]
      invFun := fun z => !₂[ρ * (z 0 - z 1), ρ * z 1]
      map_add' := fun x y => by
        ext k
        fin_cases k
        · simp
          ring
        · simp
          ring
      map_smul' := fun c x => by
        ext k
        fin_cases k
        · simp
          ring
        · simp
          ring
      left_inv := fun y => by
        ext k
        fin_cases k
        · simp
          field_simp
          ring
        · simp
          field_simp
      right_inv := fun z => by
        ext k
        fin_cases k
        · simp
          field_simp
          ring
        · simp
          field_simp }

/-- The formula for `Diagram.frameShear`. -/
theorem frameShear_apply (ρ : ℝ) (hρ : ρ ≠ 0) (y : EuclideanSpace ℝ (Fin 2)) :
    frameShear ρ hρ y = !₂[(y 0 + y 1) / ρ, y 1 / ρ] := rfl

/-- The formula for the inverse of `Diagram.frameShear`. -/
theorem frameShear_symm_apply (ρ : ℝ) (hρ : ρ ≠ 0) (z : EuclideanSpace ℝ (Fin 2)) :
    (frameShear ρ hρ).symm z = !₂[ρ * (z 0 - z 1), ρ * z 1] := rfl

namespace MarkedDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {n : ℕ}

/-- The smooth local coordinates `e` of the surface and the scale `ρ` are **adapted to the
vertex** of the marked diagram `D` passed at the parameter `s₀` of the `i`-th circle and at the
parameter `t₀` of the `j`-th circle: for `|X| < 6` the point of the `i`-th curve at the
parameter `s₀ + ρ X` has the coordinates `(X, 0)` and the point of the `j`-th curve at the
parameter `t₀ + ρ X` has the coordinates `(X, X)`; the open square of half-width `6` lies in the
image of `e`; and a point of the diagram with coordinates in this square is a point of one of
these two arcs, at the corresponding parameter. -/
structure IsVertexFrame (D : MarkedDiagram J F n) (i j : Fin n) (s₀ t₀ : ℝ)
    (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (ρ : ℝ) : Prop where
  /-- The scale is positive. -/
  pos : 0 < ρ
  /-- The window of parameters is shorter than half the circle. -/
  lt_pi : 6 * ρ < Real.pi
  /-- The coordinates are smooth. -/
  contMDiffOn : ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e e.source
  /-- The inverse of the coordinates is smooth. -/
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ e.symm e.target
  /-- The domain of the coordinates consists of interior points. -/
  isInteriorPoint : ∀ y ∈ e.source, J.IsInteriorPoint y
  /-- The open square of half-width `6` lies in the image of the coordinates. -/
  window_subset : {y : EuclideanSpace ℝ (Fin 2) | |y 0| < 6 ∧ |y 1| < 6} ⊆ e.target
  /-- The first branch is the first coordinate axis. -/
  apply_fst : ∀ X : ℝ, |X| < 6 →
    D i (s₀ + ρ * X) ∈ e.source ∧ e (D i (s₀ + ρ * X)) = !₂[X, 0]
  /-- The second branch is the diagonal. -/
  apply_snd : ∀ X : ℝ, |X| < 6 →
    D j (t₀ + ρ * X) ∈ e.source ∧ e (D j (t₀ + ρ * X)) = !₂[X, X]
  /-- Over the square the diagram consists of the two branches. -/
  isolated : ∀ k u, D k u ∈ e.source → |e (D k u) 0| < 6 → |e (D k u) 1| < 6 →
    (k = i ∧ |circleCoord s₀ ρ u| < 6) ∨ (k = j ∧ |circleCoord t₀ ρ u| < 6)

/-- **Adapted coordinates exist at every vertex** of a marked diagram on a Hausdorff surface. -/
theorem exists_isVertexFrame [IsManifold J ∞ F] [T2Space F] (D : MarkedDiagram J F n)
    {i j : Fin n} {s₀ t₀ : ℝ} (h : D i s₀ = D j t₀) (hne : ¬ SameParam i j s₀ t₀) :
    ∃ (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (ρ : ℝ),
      D.IsVertexFrame i j s₀ t₀ e ρ := by
  classical
  have hfin : FiniteDimensional ℝ E :=
    Module.finite_of_finrank_pos (by rw [D.finrank_eq_two']; norm_num)
  obtain ⟨L⟩ : Nonempty (EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by
      rw [finrank_euclideanSpace_fin, D.finrank_eq_two'])
  obtain ⟨e₀, hv₀, he₀v, -, het, hes, hesymm, heint⟩ :=
    Manifold.exists_openPartialHomeomorph_of_isInteriorPoint L (D.interior' i s₀) Filter.univ_mem
  have hes' : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ e₀.symm e₀.target :=
    hesymm.contMDiffOn
  have hright : ∀ z, e₀ (e₀.symm z) = z := fun z => e₀.right_inv (by rw [het]; exact mem_univ z)
  have hsrc : ∀ z, e₀.symm z ∈ e₀.source := fun z => e₀.map_target (by rw [het]; exact mem_univ z)
  -- the two branches read in the chart
  set α : ℝ → EuclideanSpace ℝ (Fin 2) := fun σ => e₀ (D i (s₀ + σ)) with hα
  set β : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ => e₀ (D j (t₀ + τ)) with hβ
  have hα0 : α 0 = 0 := by
    rw [hα]
    simp only [add_zero]
    exact he₀v
  have hβ0 : β 0 = 0 := by
    rw [hβ]
    simp only [add_zero]
    rw [← h]
    exact he₀v
  have hopen : ∀ (k : Fin n) (u₀ : ℝ), D k u₀ ∈ e₀.source →
      ∃ ε > 0, ∀ σ : ℝ, |σ| < ε → D k (u₀ + σ) ∈ e₀.source := by
    intro k u₀ hk
    have hc : Continuous fun σ : ℝ => D k (u₀ + σ) :=
      (D.contMDiff k).continuous.comp (continuous_const.add continuous_id)
    have ho : IsOpen ((fun σ : ℝ => D k (u₀ + σ)) ⁻¹' e₀.source) := e₀.open_source.preimage hc
    have h0 : (0 : ℝ) ∈ (fun σ : ℝ => D k (u₀ + σ)) ⁻¹' e₀.source := by
      show D k (u₀ + 0) ∈ e₀.source
      rwa [add_zero]
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 ho 0 h0
    refine ⟨ε, hε, fun σ hσ => hsub ?_⟩
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero]
  obtain ⟨ε₁, hε₁, h1⟩ := hopen i s₀ hv₀
  obtain ⟨ε₂, hε₂, h2⟩ := hopen j t₀ (h ▸ hv₀)
  have hsm : ∀ (k : Fin n) (u₀ ε' : ℝ), (∀ σ : ℝ, |σ| < ε' → D k (u₀ + σ) ∈ e₀.source) →
      ContDiffOn ℝ ∞ (fun σ : ℝ => e₀ (D k (u₀ + σ))) (Ioo (-ε') ε') := by
    intro k u₀ ε' hk σ hσ
    have hmem : D k (u₀ + σ) ∈ e₀.source := hk σ (abs_lt.2 ⟨hσ.1, hσ.2⟩)
    have h3 : ContDiffAt ℝ ∞ (fun u => e₀ (D k u)) (u₀ + σ) := D.contDiffAt_chart hes k hmem
    have h4 : ContDiffAt ℝ ∞ (fun σ : ℝ => u₀ + σ) σ := by fun_prop
    exact (h3.comp σ h4).contDiffWithinAt
  have hε : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
  have hαs : ContDiffOn ℝ ∞ α (Ioo (-min ε₁ ε₂) (min ε₁ ε₂)) :=
    hsm i s₀ _ fun σ hσ => h1 σ (hσ.trans_le (min_le_left _ _))
  have hβs : ContDiffOn ℝ ∞ β (Ioo (-min ε₁ ε₂) (min ε₁ ε₂)) :=
    hsm j t₀ _ fun σ hσ => h2 σ (hσ.trans_le (min_le_right _ _))
  have hli : LinearIndependent ℝ ![deriv α 0, deriv β 0] := by
    have h5 := D.linearIndependent_deriv_chart hes hes' h hne hv₀
    have h6 : deriv α 0 = deriv (fun u => e₀ (D i u)) s₀ := by
      have h7 := deriv_comp_const_add (fun u => e₀ (D i u)) s₀ 0
      rw [add_zero] at h7
      exact h7
    have h8 : deriv β 0 = deriv (fun u => e₀ (D j u)) t₀ := by
      have h7 := deriv_comp_const_add (fun u => e₀ (D j u)) t₀ 0
      rw [add_zero] at h7
      exact h7
    rw [h6, h8]
    exact h5
  obtain ⟨ψ, δ, hδ, hδε, hψ, hψ', hG⟩ := exists_chart_of_transversal hε hαs hβs hli
  -- the chart in which the branches are the two coordinate axes
  set e₁ : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)) := e₀.trans ψ with he₁
  have he₁s : e₁.source = e₀.source ∩ e₀ ⁻¹' ψ.source := OpenPartialHomeomorph.trans_source _ _
  have he₁t : e₁.target = ψ.target := by
    rw [he₁, OpenPartialHomeomorph.trans_target, het, preimage_univ, inter_univ]
  have he₁a : ∀ y, e₁ y = ψ (e₀ y) := fun y => rfl
  have he₁symm : ∀ z, e₁.symm z = e₀.symm (ψ.symm z) := fun z => rfl
  have hA : ∀ σ : ℝ, |σ| < δ → D i (s₀ + σ) ∈ e₁.source ∧ e₁ (D i (s₀ + σ)) = !₂[σ, 0] := by
    intro σ hσ
    obtain ⟨h3, h4⟩ := hG σ 0 hσ (by simpa using hδ)
    rw [hβ0, add_zero] at h3 h4
    exact ⟨he₁s ▸ ⟨h1 σ (hσ.trans_le (hδε.trans (min_le_left _ _))), h3⟩, h4⟩
  have hB : ∀ τ : ℝ, |τ| < δ → D j (t₀ + τ) ∈ e₁.source ∧ e₁ (D j (t₀ + τ)) = !₂[0, τ] := by
    intro τ hτ
    obtain ⟨h3, h4⟩ := hG 0 τ (by simpa using hδ) hτ
    rw [hα0, zero_add] at h3 h4
    exact ⟨he₁s ▸ ⟨h2 τ (hτ.trans_le (hδε.trans (min_le_right _ _))), h3⟩, h4⟩
  have hsq : ∀ x y : ℝ, |x| < δ → |y| < δ → (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) ∈ e₁.target := by
    intro x y hx hy
    obtain ⟨h3, h4⟩ := hG x y hx hy
    rw [he₁t, ← h4]
    exact ψ.map_source h3
  have hv₁ : D i s₀ ∈ e₁.source ∧ e₁ (D i s₀) = 0 := by
    have h3 := hA 0 (by simpa using hδ)
    rw [add_zero] at h3
    refine ⟨h3.1, h3.2.trans ?_⟩
    ext k
    fin_cases k <;> rfl
  have h0t : (0 : EuclideanSpace ℝ (Fin 2)) ∈ e₁.target := hv₁.2 ▸ e₁.map_source hv₁.1
  -- near the vertex the diagram consists of the two branches
  obtain ⟨N, hN, hvN, hnear⟩ := D.exists_isOpen_forall_near (D i s₀) hδ
  have hcs : ContinuousAt e₁.symm 0 := e₁.continuousAt_symm h0t
  have hsymm0 : e₁.symm 0 = D i s₀ := by
    rw [← hv₁.2]
    exact e₁.left_inv hv₁.1
  obtain ⟨δ₃, hδ₃, hball⟩ := Metric.mem_nhds_iff.1
    (hcs.preimage_mem_nhds (hN.mem_nhds (hsymm0 ▸ hvN)))
  -- the scale
  set ρ : ℝ := min (min δ δ₃) 1 / 18 with hρ_def
  have hm : 0 < min (min δ δ₃) 1 := lt_min (lt_min hδ hδ₃) one_pos
  have hρ : 0 < ρ := by rw [hρ_def]; positivity
  have h18 : 18 * ρ = min (min δ δ₃) 1 := by rw [hρ_def]; ring
  have hρδ : 18 * ρ ≤ δ := h18 ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hρδ₃ : 18 * ρ ≤ δ₃ := h18 ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hρ1 : 18 * ρ ≤ 1 := h18 ▸ min_le_right _ _
  have hS : ∀ X : ℝ, |X| < 6 → |ρ * X| < δ := by
    intro X hX
    rw [abs_mul, abs_of_pos hρ]
    have h3 := mul_lt_mul_of_pos_left hX hρ
    linarith
  have hρπ : 6 * ρ < Real.pi := by
    have := Real.two_le_pi
    linarith
  set S := frameShear ρ hρ.ne' with hS_def
  refine ⟨e₁.transHomeomorph S.toHomeomorph, ρ, ⟨hρ, hρπ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- smoothness
    have h3 : ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (fun y => ψ (e₀ y)) e₁.source := by
      rw [he₁s]
      exact hψ.contMDiffOn.comp (hes.mono inter_subset_left) fun y hy => hy.2
    exact S.contDiff.contMDiff.comp_contMDiffOn h3
  · -- smoothness of the inverse
    have h3 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ (fun z => e₀.symm (ψ.symm z))
        ψ.target :=
      hesymm.comp_contMDiffOn hψ'.contMDiffOn
    have h4 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞
        (fun z => e₀.symm (ψ.symm (S.symm z))) (S.symm ⁻¹' ψ.target) :=
      h3.comp S.symm.contDiff.contMDiff.contMDiffOn fun z hz => hz
    have h5 : (e₁.transHomeomorph S.toHomeomorph).target = S.symm ⁻¹' ψ.target := by
      rw [← he₁t]
      rfl
    rw [h5]
    exact h4
  · intro y hy
    have hy' : y ∈ e₁.source := hy
    rw [he₁s] at hy'
    exact heint y hy'.1
  · -- the window
    intro Y hY
    show S.symm Y ∈ e₁.target
    rw [hS_def, frameShear_symm_apply]
    have h3 : |Y 0 - Y 1| < 12 := (abs_sub _ _).trans_lt (by linarith [hY.1, hY.2])
    refine hsq _ _ ?_ ?_
    · rw [abs_mul, abs_of_pos hρ]
      have h4 := mul_lt_mul_of_pos_left h3 hρ
      linarith
    · rw [abs_mul, abs_of_pos hρ]
      have h4 := mul_lt_mul_of_pos_left hY.2 hρ
      linarith
  · -- the first branch
    intro X hX
    obtain ⟨h3, h4⟩ := hA (ρ * X) (hS X hX)
    refine ⟨h3, ?_⟩
    show S (e₁ (D i (s₀ + ρ * X))) = !₂[X, 0]
    rw [h4, hS_def, frameShear_apply]
    ext k
    fin_cases k
    · simp
      field_simp
    · simp
  · -- the second branch
    intro X hX
    obtain ⟨h3, h4⟩ := hB (ρ * X) (hS X hX)
    refine ⟨h3, ?_⟩
    show S (e₁ (D j (t₀ + ρ * X))) = !₂[X, X]
    rw [h4, hS_def, frameShear_apply]
    ext k
    fin_cases k
    · simp
      field_simp
    · simp
      field_simp
  · -- the diagram over the window
    intro k u hk h0 h1'
    have hk' : D k u ∈ e₁.source := hk
    set Y := S (e₁ (D k u)) with hY
    have hY0 : |Y 0| < 6 := h0
    have hY1 : |Y 1| < 6 := h1'
    have hz : e₁ (D k u) = !₂[ρ * (Y 0 - Y 1), ρ * Y 1] := by
      rw [← frameShear_symm_apply ρ hρ.ne', ← hS_def, hY, S.symm_apply_apply]
    have hnorm : dist (e₁ (D k u)) 0 < δ₃ := by
      rw [dist_zero_right, hz]
      refine lt_of_le_of_lt (norm_vec2_le _ _) ?_
      have h3 : |Y 0 - Y 1| < 12 := (abs_sub _ _).trans_lt (by linarith)
      have h4 := mul_lt_mul_of_pos_left h3 hρ
      have h5 := mul_lt_mul_of_pos_left hY1 hρ
      rw [abs_mul, abs_mul, abs_of_pos hρ]
      linarith
    have hinN : D k u ∈ N := by
      have h3 := hball (Metric.mem_ball.2 hnorm)
      rw [mem_preimage, e₁.left_inv hk'] at h3
      exact h3
    obtain ⟨u', hu', hlt⟩ := hnear k u hinN
    have key : ∀ (l : Fin n) (w₀ : ℝ) (c : ℝ → EuclideanSpace ℝ (Fin 2)),
        (∀ τ : ℝ, |τ| < δ → D l (w₀ + τ) ∈ e₁.source ∧ e₁ (D l (w₀ + τ)) = c τ) →
        (∀ τ : ℝ, |(S (c τ)) 0| < 6 → |τ| < 6 * ρ) →
        SameParam k l u' w₀ → k = l ∧ |circleCoord w₀ ρ u| < 6 := by
      rintro l w₀ c hc hc' ⟨rfl, m, hm⟩
      refine ⟨rfl, ?_⟩
      have h3 : u = w₀ + (u - u') + m * (2 * Real.pi) := by linarith
      have h4 : D k u = D k (w₀ + (u - u')) := by
        have h5 := (D.periodic k).int_mul m (w₀ + (u - u'))
        rw [← h5, ← h3]
      obtain ⟨-, h6⟩ := hc (u - u') hlt
      have h7 : |u - u'| < 6 * ρ := by
        refine hc' _ ?_
        rw [← h6, ← h4]
        exact hY0
      rw [abs_circleCoord_lt_iff hρ hρπ u]
      refine ⟨m, ?_⟩
      have h8 : u - w₀ - m * (2 * Real.pi) = u - u' := by linarith
      rw [h8]
      exact h7
    rcases D.no_triple hu' h with h3 | h3 | h3
    · refine Or.inl (key i s₀ (fun τ => !₂[τ, 0]) hA ?_ h3)
      intro τ hτ
      rw [hS_def, frameShear_apply] at hτ
      have h4 : |τ / ρ| < 6 := by simpa using hτ
      rw [abs_div, abs_of_pos hρ, div_lt_iff₀ hρ] at h4
      exact h4
    · exact (hne h3).elim
    · refine Or.inr (key j t₀ (fun τ => !₂[0, τ]) hB ?_ h3)
      intro τ hτ
      rw [hS_def, frameShear_apply] at hτ
      have h4 : |τ / ρ| < 6 := by simpa using hτ
      rw [abs_div, abs_of_pos hρ, div_lt_iff₀ hρ] at h4
      exact h4

end MarkedDiagram

end Diagram
