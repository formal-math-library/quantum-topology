/-
The points of the surface of a holomorphic disc on the rays of the handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripEdge

/-!
# The surface on the rays of the handles

Behind the edges of its strip the surface of a holomorphic disc goes on along the rays of the
handles. We show that its points there are on the sheets behind the edges.

## Main result

* `SeibergWitten.HeegaardPlug.DiscSetting.IsEdgeSheet.exists_eq_of_mem_handle`
-/

open Metric Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [Nonempty S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ t : ℝ} {q : ℂ → SymmetricProductSpace S g}
  {X : Fin g ⊕ Fin g → ℂ → ℂ}

omit [T2Space M] [CompactSpace M] in
/-- **The axis of a handle** from the beginning of the barrier to the neck is on the sheet behind
the edge. -/
theorem DiscSetting.IsEdgeSheet.exists_eq_axis
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t} {A : EdgeAxis w d} {j : Fin g ⊕ Fin g}
    {C x₀ x₁ : ℝ} {F₁ : ℂ → ℝ × M} {E k' : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {n n' : ℂ → ℂ} {S₀ : ℂ → ℂ →L[ℝ] ℂ}
    {B : Set ℝ} {m c' : ℂ → ℝ} (h : D.IsEdgeSheet A j C x₀ x₁ F₁ E k' n n' S₀ B m c')
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X)
    (s : ℝ) {r : ℝ} (hr : r ∈ Icc a₁ (H.radius 0)) : ∃ z : ℂ,
      (edgeCoord (zeroSign j) z).re ∈ Icc x₁ (-D.field.delay j / (1 - 2 * ε)) ∧
      A.point ((D.field.delay j + (1 - 2 * ε) * (edgeCoord (zeroSign j) z).re) / D.μ) = r ∧
        F₁ z = (s, D.field.handle j (spacePoint (r, 0))) := by
  have hμ := D.pos
  have hc0 : 0 < 1 - 2 * ε := by linarith [hP.mem_Ioc.2]
  have h1 := h.point_barrier.2
  obtain ⟨τ, hτ, rfl⟩ := intermediate_value_Icc
    (h.strictMono.le_iff_le.1 (by rw [h1, h.point_zero]; exact hr.1.trans hr.2))
    h.continuous_point.continuousOn
    (show r ∈ Icc (A.point ((D.field.delay j + (1 - 2 * ε) * x₁) / D.μ)) (A.point 0) by
      rwa [h1, h.point_zero])
  obtain ⟨x, hx⟩ : ∃ x, x = (D.μ * τ - D.field.delay j) / (1 - 2 * ε) := ⟨_, rfl⟩
  have hxτ : (D.field.delay j + (1 - 2 * ε) * x) / D.μ = τ := by
    rw [hx]
    field_simp
    ring
  have hx0 : x ≤ -D.field.delay j / (1 - 2 * ε) := by
    rw [hx]
    exact div_le_div_of_nonneg_right (by nlinarith [hτ.2]) hc0.le
  have hx1 : x₁ ≤ x := by
    have h2 := hτ.1
    rw [← hxτ, div_le_div_iff_of_pos_right hμ, add_le_add_iff_left,
      mul_le_mul_iff_of_pos_left hc0] at h2
    exact h2
  have hz := edgeCoord_edgeCoord (by cases j <;> simp [zeroSign] : zeroSign j ^ 2 = 1)
    ⟨x, s / (1 - 2 * ε)⟩
  refine ⟨edgeCoord (zeroSign j) ⟨x, s / (1 - 2 * ε)⟩, ?_⟩
  have h2 := (h.axis (edgeCoord (zeroSign j) ⟨x, s / (1 - 2 * ε)⟩) (by
    rw [hz]
    exact ⟨by linarith, hx0⟩)).1
  rw [hz] at h2 ⊢
  refine ⟨⟨hx1, hx0⟩, by rw [hxτ], h2.trans ?_⟩
  simp only [hxτ, edgeCoord]
  rw [mul_div_cancel₀ _ hc0.ne']

omit [T2Space M] [CompactSpace M] in
/-- **Near the axis of a handle** the points of the surface are on the sheet behind the edge. -/
theorem DiscSetting.IsEdgeSheet.exists_eq_of_mem_handle
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t} {A : EdgeAxis w d} {j : Fin g ⊕ Fin g}
    {C x₀ x₁ : ℝ} {F₁ : ℂ → ℝ × M} {E k' : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {n n' : ℂ → ℂ} {S₀ : ℂ → ℂ →L[ℝ] ℂ}
    {B : Set ℝ} {m c' : ℂ → ℝ} (h : D.IsEdgeSheet A j C x₀ x₁ F₁ E k' n n' S₀ B m c')
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X) {s : ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ closedBall 0 (H.radius 0)) (hpD : (s, D.field.handle j p) ∈ D.surface)
    (hp1 : a₁ ≤ p 0) : ∃ r : ℝ, spacePoint (r, 0) = p ∧ ∃ z : ℂ,
      (edgeCoord (zeroSign j) z).re ∈ Icc x₁ (-D.field.delay j / (1 - 2 * ε)) ∧
      A.point ((D.field.delay j + (1 - 2 * ε) * (edgeCoord (zeroSign j) z).re) / D.μ) = r ∧
        F₁ z = (s, D.field.handle j p) := by
  have hrad : D.handle.radius 0 < D.size := by
    rw [D.isRaised.radius_eq]
    linarith [D.radius_le, H.strictMono_radius.monotone (by linarith [hP.two_lt] : 0 ≤ d + 1)]
  rw [← D.isRaised.radius_eq] at hp
  obtain ⟨r, hr, rfl⟩ := D.isDiscSection.isGuided.exists_eq_axis_of_mem_surface D.pos hrad
    hP.edge_mem_Ioc.1 (by linarith [hP.two_lt]) hP.mem_Ioc.1 D.page_notMem hp hpD
  exact ⟨r, rfl, h.exists_eq_axis hP s ⟨hp1, hr.2.trans_eq (congrFun D.isRaised.radius_eq 0)⟩⟩

end SeibergWitten.HeegaardPlug
