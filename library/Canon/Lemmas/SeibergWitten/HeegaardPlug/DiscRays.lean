/-
The sheets of a holomorphic disc along the rays of the handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeFunction
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleChart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RayIsometry
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RayPoints
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SheetsAtEdges
import Canon.Lemmas.SeibergWitten.VortexSurface.EdgeRays

/-!
# The sheets of a disc along the rays of the handles

Behind the barriers in the handles the surface of a holomorphic disc runs along the rays, to the
zeros of the field. We collect what the sheets of the surface have there: coordinates with an
absolute bound, and all zeros of the normal section.

## Main results

* `SeibergWitten.HeegaardPlug.DiscSetting.hasRays`: the sheets.
* `SeibergWitten.HeegaardPlug.DiscSetting.wall_eq`: the walls.
* `SeibergWitten.HeegaardPlug.IsRayChart.exists_of_mem_rayBox`: points near a ray, in coordinates of
  the handle.
-/

open Complex HeegaardFloer Manifold MeasureTheory Metric Set SymmetricProductSpace
open SeibergWitten.DiscSurface SeibergWitten.VortexSurface
open scoped BoundedContinuousFunction ComplexConjugate ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The points of a box about a ray, in the coordinates of the handle. -/
theorem IsRayChart.exists_of_mem_rayBox {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {F : Y → Fin 3 → ℝ} {Z : VortexEnd.FlatChart he u F}
    {φ : EuclideanSpace ℝ (Fin 3) → Y} {k : ℝ → ℝ} {σ μ l δ r r' δ' : ℝ}
    (h : IsRayChart Z φ k σ μ l δ) (hσ : σ = 1 ∨ σ = -1) (hμ : 0 < μ) (hr : 0 ≤ r) {y : Y}
    (hy : y ∈ Z.toFun '' rayBox σ μ r r' δ') :
    ∃ p ∈ closedBall 0 (r' + δ'), p 0 ∈ Ioo r r' ∧ φ p = y := by
  obtain ⟨p, ⟨hp, hp'⟩, rfl⟩ := hy
  have hσσ : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have h1 : σ * p.1 / μ ∈ Ioo r r' := ⟨(lt_div_iff₀' hμ).2 hp.1, (div_lt_iff₀' hμ).2 hp.2⟩
  have h2 : ‖p.2‖ / μ < δ' := (div_lt_iff₀' hμ).2 hp'
  have h3 : 0 ≤ ‖p.2‖ / μ := by positivity
  refine ⟨_, ?_, ?_, (h.toFun_eq p).symm⟩
  · rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) (by linarith [h1.1, h1.2]),
      norm_spacePoint_sq]
    have h4 : ‖(σ * p.1 + p.2.re * I : ℂ) / μ‖ ^ 2 + (σ * p.2.im / μ) ^ 2 =
        (σ * p.1 / μ) ^ 2 + (‖p.2‖ / μ) ^ 2 := by
      rw [norm_div, div_pow, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, div_pow ‖p.2‖,
        ← normSq_eq_norm_sq p.2, normSq_apply, normSq_apply, normSq_apply]
      simp only [add_re, add_im, re_ofReal_mul, im_ofReal_mul, ofReal_re, ofReal_im, I_re, I_im]
      field_simp
      linear_combination μ ^ 2 * p.2.im ^ 2 * hσσ
    rw [h4]
    nlinarith [h1.1, h1.2]
  · simpa [spacePoint] using h1

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [Nonempty S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ t : ℝ} {q : ℂ → SymmetricProductSpace S g}
  {X : Fin g ⊕ Fin g → ℂ → ℂ}

section Places

variable {x : Fin g ⊕ Fin g → ℝ} {i : Fin g} {s : Bool} {z : ℂ}

/-- Places of the wide strip between places behind the edges. -/
private theorem re_mem_iff (hx : ∀ j, x j ≤ 0)
    (hz : (edgeCoord (zeroSign (edgeHandle i s)) z).re < 1) :
    (z.re ∈ Ioo (edgePlaces x i false) (edgePlaces x i true) ↔
      x (edgeHandle i s) < (edgeCoord (zeroSign (edgeHandle i s)) z).re) ∧
    (z.re ∈ Icc (edgePlaces x i false) (edgePlaces x i true) ↔
      x (edgeHandle i s) ≤ (edgeCoord (zeroSign (edgeHandle i s)) z).re) := by
  have h1 := hx (.inl i)
  have h2 := hx (.inr i)
  rw [re_edgeCoord_edgeHandle] at hz ⊢
  cases s <;> simp only [edgePlaces, edgeHandle, mem_Ioo, mem_Icc, if_true, Bool.false_eq_true,
    if_false] at hz ⊢ <;>
    refine ⟨⟨fun h => ?_, fun h => ⟨?_, ?_⟩⟩, fun h => ?_, fun h => ⟨?_, ?_⟩⟩ <;> linarith

end Places

variable {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t} {A : EdgeAxis w d} {j : Fin g ⊕ Fin g}
  {C x₀ x₁ : ℝ} {F₁ : ℂ → ℝ × M} {E k' : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {n n' : ℂ → ℂ} {S₀ : ℂ → ℂ →L[ℝ] ℂ}
  {B : Set ℝ} {m c' : ℂ → ℝ}

omit [T2Space M] [CompactSpace M] in
/-- Places behind an edge on the ray of the handle. -/
private theorem DiscSetting.IsEdgeSheet.point_eq_add
    (h : D.IsEdgeSheet A j C x₀ x₁ F₁ E k' n n' S₀ B m c')
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X) {x : ℝ}
    (hx : (1 - 2 * ε) / D.μ * (x - x₁) ≤ H.tubeLength - 1 / 2 - a₁) :
    x ≤ -D.field.delay j / (1 - 2 * ε) ∧
      A.point ((D.field.delay j + (1 - 2 * ε) * x) / D.μ) = a₁ + (1 - 2 * ε) / D.μ * (x - x₁) := by
  have hc : 0 < 1 - 2 * ε := by linarith [hP.mem_Ioc.2]
  have hμ := D.pos
  obtain ⟨τ₀, hτ₀, h1⟩ := h.exists_point
  have h2 := (h.ray τ₀ h1.le).2.2.2
  have h3 := h.point_barrier.2
  have h4 : (D.field.delay j + (1 - 2 * ε) * x₁) / D.μ ≤ τ₀ := by
    rw [← h.strictMono.le_iff_le, h3, h1]
    linarith [hP.lt, hP.add_le_tubeLength, hP.nine_le]
  have h5 := h2 _ h4
  have h6 : (D.field.delay j + (1 - 2 * ε) * x) / D.μ =
      (D.field.delay j + (1 - 2 * ε) * x₁) / D.μ + (1 - 2 * ε) / D.μ * (x - x₁) := by
    ring
  have h7 : (D.field.delay j + (1 - 2 * ε) * x) / D.μ ≤ τ₀ := by
    rw [h6]
    linarith
  refine ⟨?_, by linarith [h2 _ h7]⟩
  have h8 := (div_le_iff₀ hμ).1 (h7.trans hτ₀)
  rw [le_div_iff₀ hc]
  linarith

omit [T2Space M] [CompactSpace M] in
/-- The wall at places behind an edge on the ray of the handle. -/
private theorem DiscSetting.IsEdgeSheet.wall_eq
    (h : D.IsEdgeSheet A j C x₀ x₁ F₁ E k' n n' S₀ B m c')
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X) {r : ℝ} (hr : r ≤ H.tubeLength - 1 / 2)
    (hr' : ∀ s ≤ r, H.rate s = 1) {z z' : ℂ}
    (hz : (edgeCoord (zeroSign j) z).re ∈ Icc x₁ (x₁ + D.μ / (1 - 2 * ε) * (r - a₁)))
    (hz' : (edgeCoord (zeroSign j) z').re = (edgeCoord (zeroSign j) z).re) :
    (edgeCoord (zeroSign j) z).re < 0 ∧ m z = m z' ∧ (4 * D.μ)⁻¹ ≤ m z ∧ c' z = 0 := by
  have hε := hP.mem_Ioc
  have hc : 0 < 1 - 2 * ε := by linarith [hε.2]
  have hμ := D.pos
  have h1 : (1 - 2 * ε) / D.μ * ((edgeCoord (zeroSign j) z).re - x₁) ≤ r - a₁ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hμ, ← mul_comm D.μ, ← le_div_iff₀' hc]
    linarith [hz.2, div_mul_eq_mul_div D.μ (1 - 2 * ε) (r - a₁)]
  obtain ⟨h2, h3⟩ := h.point_eq_add hP (x := (edgeCoord (zeroSign j) z).re) (by linarith)
  obtain ⟨-, h4, h5, -⟩ := h.axis z ⟨by linarith [hz.1], h2⟩
  have h6 := (h.axis z' (hz'.symm ▸ ⟨by linarith [hz.1], h2⟩)).2.1
  obtain ⟨h7, h8, -⟩ := h.ray _ (h3.trans_le (by linarith))
  rw [hz'] at h6
  refine ⟨h2.trans_lt (div_neg_of_neg_of_pos (neg_neg_of_pos
    (D.field.delay_pos hμ (by linarith [hP.two_lt]) j)) hc), h4.trans h6.symm, ?_, ?_⟩
  · have h9 := (hr' _ (by linarith)).ge.trans (D.isRaised.rate_le
      (a₁ + (1 - 2 * ε) / D.μ * ((edgeCoord (zeroSign j) z).re - x₁)))
    rw [h4, h7, h3, mul_inv, ← div_eq_mul_inv, div_mul_eq_mul_div]
    gcongr
    nlinarith [hε.2]
  · rw [h5, h8, mul_zero, mul_zero]

/-- **The sheets of a disc run along the rays of the handles.** The number `x r j` is the place of
the point `r` of the ray of the handle `j`. -/
theorem DiscSetting.hasRays (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X)
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t} {A : Fin g ⊕ Fin g → EdgeAxis w d} {C : ℝ}
    {x₀ x₁ : Fin g ⊕ Fin g → ℝ} {F₁ : Fin g ⊕ Fin g → ℂ → ℝ × M}
    {E k' : Fin g ⊕ Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]} {n n' : Fin g ⊕ Fin g → ℂ → ℂ}
    {S₀ : Fin g ⊕ Fin g → ℂ → ℂ →L[ℝ] ℂ} {B : Fin g ⊕ Fin g → Set ℝ}
    {m c' : Fin g ⊕ Fin g → ℂ → ℝ}
    (h : ∀ j, D.IsEdgeSheet (A j) j C (x₀ j) (x₁ j) (F₁ j) (E j) (k' j) (n j) (n' j) (S₀ j) (B j)
      (m j) (c' j)) {ℓ' : ℝ} (hℓ' : ℓ' ∈ Ioc 0 (ℓ / 4)) (hμ : D.μ ≤ ℓ / 4) {r₁ r₂ r₃ : ℝ}
    (hr₁ : r₁ ∈ Icc a₁ (H.tubeLength - 1 / 2)) (hr₂ : r₂ < H.tubeLength - 1 / 2) {S₁ : Set M}
    (hS : ∀ j, ∀ r : ℝ, |r - a₁| ≤ 4 → D.field.handle j (spacePoint (r, 0)) ∈ S₁) {ψ θ θ₀ : M → ℝ}
    (hσ : ∀ t y, D.σ t y = 0 → ψ y ≠ 0 ∨ θ y ≠ 0 → (t, y) ∈ D.surface)
    (hψ : ∀ y, ψ y ≠ 0 → ∃ j, ∃ p ∈ closedBall 0 (H.radius 0), p 0 ∈ Icc (a₁ + 4) (r₂ - 4) ∧
      D.field.handle j p = y)
    (hθ : ∀ y, θ y ≠ 0 → θ₀ y ≠ 0)
    (hθ₀ : D.field.IsEdgeFunction ((1 - 2 * ε) * (ℓ' / 8)) r₁ r₃ θ₀) :
    let x (r : ℝ) (j : Fin g ⊕ Fin g) : ℝ := x₁ j + D.μ / (1 - 2 * ε) * (r - a₁)
    (D.edgeSheets F₁ E k' n' S₀).HasRays D.field.isFrame D.u D.v D.σ D.form D.spinor D.radius
      D.foot 4 (4 * D.μ) ℓ' (1 - 2 * ε) (edgePlaces (x r₁)) (edgePlaces (x r₂)) (edgePlaces x₁) S₁ ψ
      θ := by
  intro x
  have hε := hP.mem_Ioc
  have hc : 0 < 1 - 2 * ε := by linarith [hε.2]
  have hc1 : 1 - 2 * ε ≤ 1 := by linarith [hε.1]
  have hμ0 := D.pos
  have hd : 0 ≤ d := by linarith [hP.two_lt]
  have hℓ := hP.edge_mem_Ioc
  have hk (j : Fin g ⊕ Fin g) : -D.field.delay j / (1 - 2 * ε) < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos (D.field.delay_pos hμ0 hd j)) hc
  have hL : a₁ + 9 ≤ H.tubeLength := by linarith [hP.lt, hP.add_le_tubeLength, hP.nine_le]
  have hσ2 (j : Fin g ⊕ Fin g) : (zeroSign j : ℝ) ^ 2 = 1 := by cases j <;> simp [zeroSign]
  have hj (j : Fin g ⊕ Fin g) : ∃ i s, edgeHandle i s = j := by
    rcases j with i | i
    exacts [⟨i, true, rfl⟩, ⟨i, false, rfl⟩]
  -- the places on the rays
  have hx (j : Fin g ⊕ Fin g) {r : ℝ} (hr : r ≤ H.tubeLength - 1 / 2) :
      x r j ≤ -D.field.delay j / (1 - 2 * ε) ∧
        (A j).point ((D.field.delay j + (1 - 2 * ε) * x r j) / D.μ) = r := by
    have h1 : (1 - 2 * ε) / D.μ * (x r j - x₁ j) = r - a₁ := by
      simp only [x]
      field_simp
      ring
    obtain ⟨h2, h3⟩ := (h j).point_eq_add hP (x := x r j) (by rw [h1]; linarith)
    exact ⟨h2, by rw [h3, h1]; ring⟩
  have hle (j : Fin g ⊕ Fin g) {y y' : ℝ} :
      (A j).point ((D.field.delay j + (1 - 2 * ε) * y) / D.μ) ≤
        (A j).point ((D.field.delay j + (1 - 2 * ε) * y') / D.μ) ↔ y ≤ y' := by
    rw [(h j).strictMono.le_iff_le, div_le_div_iff_of_pos_right hμ0, add_le_add_iff_left,
      mul_le_mul_iff_right₀ hc]
  have hx0 (j : Fin g ⊕ Fin g) {r : ℝ} (hr : r ≤ H.tubeLength - 1 / 2) : x r j ≤ 0 :=
    (hx j hr).1.trans (hk j).le
  have hμc : D.μ ≤ D.μ / (1 - 2 * ε) := (le_div_iff₀ hc).2 (mul_le_of_le_one_right hμ0.le hc1)
  exact {
    fst_eq := fun i s z hz => by
      obtain ⟨h1, h2⟩ := mem_sheetPart_edgePlaces.1 hz
      rcases le_or_gt (edgeCoord (zeroSign (edgeHandle i s)) z).re
        (-D.field.delay (edgeHandle i s) / (1 - 2 * ε)) with h3 | h3
      · exact congrArg Prod.fst ((h _).axis z ⟨by linarith, h3⟩).1
      · exact congrArg Prod.fst ((h _).line z ⟨h3, by linarith [hℓ'.2]⟩).1
    exists_isCurveChart := fun i s => by
      obtain ⟨h1, h2⟩ := hx (edgeHandle i s) (r := H.tubeLength - 1 / 2) le_rfl
      refine ⟨_, _, _, _, fun z hz => ?_, (h (edgeHandle i s)).isCurveChart_ray hP h1 h2.le⟩
      obtain ⟨h3, h4⟩ := mem_sheetPart_edgePlaces.1 hz.1
      have h5 := (re_mem_iff (fun j => hx0 j hr₂.le) (by linarith [hℓ'.2, hℓ.2])).1.not.1 hz.2
      have h6 : x r₂ (edgeHandle i s) < x (H.tubeLength - 1 / 2) (edgeHandle i s) := by
        simp only [x]
        gcongr
      have h7 : IsOpen (edgePart (edgeHandle i s) (x₁ (edgeHandle i s) - 8 * D.μ)
          (x (H.tubeLength - 1 / 2) (edgeHandle i s))) :=
        isOpen_Ioo.preimage (continuous_re.comp (continuous_iff_continuousAt.2 fun z =>
          (hasFDerivAt_edgeCoord _ z).continuousAt))
      rw [h7.interior_eq]
      exact ⟨by linarith, (not_lt.1 h5).trans_lt h6⟩
    mem := fun i s z hz h1 => by
      obtain ⟨h2, h3⟩ := mem_sheetPart_edgePlaces.1 hz
      set j := edgeHandle i s
      set y := (edgeCoord (zeroSign j) z).re
      have h4 (j : Fin g ⊕ Fin g) : x₁ j + 4 * D.μ ≤ 0 := by
        have h5 := hx0 j (r := a₁ + 4) (by linarith)
        simp only [x, add_sub_cancel_left] at h5
        linarith
      have h5 : y < x₁ j + 4 * D.μ := by
        refine not_le.1 fun h5 => h1 ?_
        simpa [edgePlaces, sub_sub] using (re_mem_iff h4 (by linarith [hℓ'.2, hℓ.2])).2.2 h5
      have h6 : |(1 - 2 * ε) / D.μ * (y - x₁ j)| ≤ 4 := by
        rw [abs_mul, abs_of_pos (div_pos hc hμ0), div_mul_eq_mul_div, div_le_iff₀ hμ0]
        have h7 : |y - x₁ j| ≤ 4 * D.μ := abs_le.2 ⟨by linarith, by linarith⟩
        exact (mul_le_of_le_one_left (abs_nonneg _) hc1).trans h7
      obtain ⟨h7, h8⟩ := (h j).point_eq_add hP (x := y)
        (((le_abs_self _).trans h6).trans (by linarith))
      have h9 := ((h j).axis z ⟨by linarith, h7⟩).1
      change (F₁ j z).2 ∈ S₁
      rw [h9]
      exact hS j _ (by rwa [h8, add_sub_cancel_left])
    exists_end := fun t y h0 h1 => by
      obtain ⟨j, p, hp, hp', rfl⟩ := hψ y h1
      obtain ⟨r, rfl, z, hz, hzr, hzF⟩ := (h j).exists_eq_of_mem_handle hP hp
        (hσ t _ h0 (.inl h1)) (by linarith [hp'.1])
      have hp2 : r ∈ Icc (a₁ + 4) (r₂ - 4) := by simpa [spacePoint] using hp'
      have h2 : x (a₁ + 4) j ≤ (edgeCoord (zeroSign j) z).re := by
        rw [← hle j, hzr, (hx j (by linarith)).2]
        exact hp2.1
      have h3 : (edgeCoord (zeroSign j) z).re ≤ x (r₂ - 4) j := by
        rw [← hle j, hzr, (hx j (by linarith)).2]
        exact hp2.2
      have h4 : x (a₁ + 4) j = x₁ j + 4 * (D.μ / (1 - 2 * ε)) := by
        simp only [x]
        ring
      have h5 : x (r₂ - 4) j = x r₂ j - 4 * (D.μ / (1 - 2 * ε)) := by
        simp only [x]
        ring
      obtain ⟨i, s, rfl⟩ := hj j
      refine ⟨i, s, z, mem_sheetPart_edgePlaces.2
        ⟨by linarith [hz.1], hz.2.trans_lt ((hk _).trans hℓ'.1)⟩, hzF, ?_⟩
      rw [re_edgeCoord_edgeHandle] at h2 h3
      cases s
      · refine .inl ?_
        simp only [edgePlaces, edgeHandle, Bool.false_eq_true, if_false] at h2 h3 h4 h5 ⊢
        constructor <;> linarith
      · refine .inr ?_
        simp only [edgePlaces, edgeHandle, if_true] at h2 h3 h4 h5 ⊢
        constructor <;> linarith
    exists_edge := fun t y h0 h1 => by
      obtain ⟨j, z, hz, hzF⟩ : ∃ j z, (edgeCoord (zeroSign j) z).re ∈ Icc (x r₁ j) (ℓ' / 8) ∧
          F₁ j z = (t, y) := by
        -- the lines
        have hl {j : Fin g ⊕ Fin g} {τ : ℝ} (hτ : τ ∈ Ico (-((1 - 2 * ε) * (ℓ' / 8)))
            (D.field.delay j)) (h2 : D.field.line j (D.curve j (t, τ), τ) = y) :
            ∃ j z, (edgeCoord (zeroSign j) z).re ∈ Icc (x r₁ j) (ℓ' / 8) ∧ F₁ j z = (t, y) := by
          have h3 := edgeCoord_edgeCoord (hσ2 j) ⟨-τ / (1 - 2 * ε), t / (1 - 2 * ε)⟩
          have h4 : edgeTime (1 - 2 * ε) ⟨-τ / (1 - 2 * ε), t / (1 - 2 * ε)⟩ = (t, τ) := by
            simp only [edgeTime]
            refine Prod.ext ?_ ?_ <;> field_simp
          have h5 : -D.field.delay j / (1 - 2 * ε) < -τ / (1 - 2 * ε) := by
            gcongr
            exact hτ.2
          have h6 : -τ / (1 - 2 * ε) ≤ ℓ' / 8 := by
            rw [div_le_iff₀ hc]
            linarith [hτ.1]
          refine ⟨j, edgeCoord (zeroSign j) ⟨-τ / (1 - 2 * ε), t / (1 - 2 * ε)⟩, ?_, ?_⟩
          · rw [h3]
            exact ⟨(hx j hr₁.2).1.trans h5.le, h6⟩
          · have h7 := ((h j).line (edgeCoord (zeroSign j) ⟨-τ / (1 - 2 * ε), t / (1 - 2 * ε)⟩) (by
              rw [h3]
              exact ⟨h5, h6.trans_lt (by linarith [hℓ'.1, hℓ'.2])⟩)).1
            rw [h3, h4] at h7
            rw [h7, h2]
        obtain ⟨ζ, hζ, p, hp, -, h3⟩ | ⟨j, τ, hτ, h3⟩ | ⟨j, r, hr, h3⟩ :=
          hθ₀.cases D.field hε.1 (hσ t y h0 (.inr h1)) (hθ y h1)
        · have h4 : (1 - 2 * ε) * (ℓ' / 8) ≤ ℓ / 32 :=
            (mul_le_of_le_one_left (by linarith [hℓ'.1]) hc1).trans (by linarith [hℓ'.2])
          obtain ⟨τ, hτ, hζτ⟩ : ∃ τ ∈ Icc (-((1 - 2 * ε) * (ℓ' / 8))) 0,
              ζ.re = ε - τ ∨ ζ.re = 1 - ε + τ := by
            by_cases h5 : ζ.re ≤ ε + (1 - 2 * ε) * (ℓ' / 8)
            · exact ⟨ε - ζ.re, ⟨by linarith, by linarith [hζ.1.1]⟩, .inl (by ring)⟩
            · refine ⟨ζ.re - (1 - ε), ⟨?_, by linarith [hζ.1.2]⟩, .inr (by ring)⟩
              by_contra h6
              exact hζ.2 ⟨by linarith, by linarith⟩
          have hδ : 0 < δ := hℓ.1.trans_le hP.edge_le
          have hτℓ : τ ∈ Ioc (-ℓ) 0 := ⟨by linarith [hτ.1, hℓ.1], hτ.2⟩
          obtain ⟨i, h7⟩ := D.isDiscSection.isGuided.exists_line_eq hτℓ
            ⟨by linarith [hτℓ.1, hP.edge_le], by linarith [hτ.2]⟩ (fun i => by
              rw [D.isDiscSection.curve_eq i _ _ hτℓ]
              refine (hP.norm_le i _ ?_).1.trans_lt (half_lt_self hδ)
              rw [div_ofReal_re]
              simp only [add_re, sub_re, re_ofReal_mul, ofReal_re, I_re, mul_zero, add_zero]
              refine ⟨div_pos (by linarith [hτ.2]) (by linarith), (div_lt_iff₀ (by linarith)).2 ?_⟩
              nlinarith [hτ.1, hℓ.1, hε.2]) hζτ hp
          obtain ⟨h8, h9⟩ := Prod.mk.injEq _ _ _ _ ▸ h7.symm.trans h3
          exact hl ⟨hτ.1, hτ.2.trans_lt (D.field.delay_pos hμ0 hd i)⟩ (h8 ▸ h9)
        · exact hl ⟨by linarith [hτ.1, mul_pos hc hℓ'.1], hτ.2⟩ h3
        · have h4 := hr.1.le
          obtain ⟨z, hz, hzr, hzF⟩ := (h j).exists_eq_axis hP t
            ⟨hr₁.1.trans h4, D.isRaised.radius_eq ▸ hr.2⟩
          refine ⟨j, z, ⟨?_, hz.2.trans ((hk j).le.trans (by linarith [hℓ'.1]))⟩, ?_⟩
          · rwa [← hle j, hzr, (hx j hr₁.2).2]
          · exact hzF.trans (Prod.ext rfl h3)
      obtain ⟨i, s, rfl⟩ := hj j
      have h2 := hx0 (edgeHandle i s) hr₁.2
      have h3 := hr₁.1
      have h4 : x₁ (edgeHandle i s) ≤ x r₁ (edgeHandle i s) := by
        have := mul_nonneg (div_pos hμ0 hc).le (sub_nonneg.2 hr₁.1)
        simp only [x]
        linarith
      have h5 := (re_mem_iff (fun j => hx0 j hr₁.2) (hz.2.trans_lt (by linarith [hℓ'.2, hℓ.2]))).2.2
        hz.1
      refine ⟨i, s, z, mem_sheetPart_edgePlaces.2
        ⟨by linarith [hz.1], hz.2.trans_lt (by linarith [hℓ'.1])⟩, hzF, h5, fun h6 => ?_⟩
      have h7 := hz.2
      rw [re_edgeCoord_edgeHandle] at h7
      cases s
      · exact absurd h7 (not_le.2 h6.1)
      · rw [if_pos rfl] at h7
        linarith [h6.2] }

omit [T2Space M] [CompactSpace M] in
/-- **The walls on the rays** of the handles do not depend on the time, and they are high. -/
theorem DiscSetting.wall_eq (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X)
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t} {A : Fin g ⊕ Fin g → EdgeAxis w d} {C : ℝ}
    {x₀ x₁ : Fin g ⊕ Fin g → ℝ} {F₁ : Fin g ⊕ Fin g → ℂ → ℝ × M}
    {E k' : Fin g ⊕ Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]} {n n' : Fin g ⊕ Fin g → ℂ → ℂ}
    {S₀ : Fin g ⊕ Fin g → ℂ → ℂ →L[ℝ] ℂ} {B : Fin g ⊕ Fin g → Set ℝ}
    {m c' : Fin g ⊕ Fin g → ℂ → ℝ}
    (h : ∀ j, D.IsEdgeSheet (A j) j C (x₀ j) (x₁ j) (F₁ j) (E j) (k' j) (n j) (n' j) (S₀ j) (B j)
      (m j) (c' j)) {W V : Fin g → ℝ × ℝ →ᵇ ℝ}
    (hw : ∀ i, ∀ z : ℂ, z.re ∈ Ioo (x₁ (.inr i) - 4 * D.μ) 0 →
      W i (z.re, z.im) = m (.inr i) z ∧ V i (z.re, z.im) = c' (.inr i) z)
    (hw' : ∀ i, ∀ z : ℂ, z.re ∈ Ioo 1 (1 - x₁ (.inl i) + 4 * D.μ) →
      W i (z.re, z.im) = -m (.inl i) z ∧ V i (z.re, z.im) = c' (.inl i) z) {r : ℝ}
    (hr : r ≤ H.tubeLength - 1 / 2) (hr' : ∀ s ≤ r, H.rate s = 1) (i : Fin g) (s t : ℝ) :
    let x (r : ℝ) (j : Fin g ⊕ Fin g) : ℝ := x₁ j + D.μ / (1 - 2 * ε) * (r - a₁)
    (s ∈ Icc (edgePlaces x₁ i false) (edgePlaces (x r) i false) →
      W i (s, t) = W i (s, 0) ∧ (4 * D.μ)⁻¹ ≤ W i (s, t) ∧ V i (s, t) = 0) ∧
    (s ∈ Icc (edgePlaces (x r) i true) (edgePlaces x₁ i true) →
      W i (s, t) = W i (s, 0) ∧ (4 * D.μ)⁻¹ ≤ -W i (s, t) ∧ V i (s, t) = 0) := by
  intro x
  have hμ := D.pos
  constructor <;> intro hs
  · have h0 (t : ℝ) : (edgeCoord (zeroSign (edgeHandle i false)) ⟨s, t⟩).re = s :=
      re_edgeCoord_edgeHandle i false _
    have hs : s ∈ Icc (x₁ (.inr i)) (x r (.inr i)) := hs
    obtain ⟨h1, h2, h3, h4⟩ := (h (.inr i)).wall_eq hP hr hr' (z := ⟨s, t⟩) (z' := ⟨s, 0⟩)
      ((h0 t).symm ▸ hs) ((h0 0).trans (h0 t).symm)
    have h5 : s ∈ Ioo (x₁ (.inr i) - 4 * D.μ) 0 := ⟨by linarith [hs.1], (h0 t).symm.trans_lt h1⟩
    rw [(hw i ⟨s, t⟩ h5).1, (hw i ⟨s, t⟩ h5).2, (hw i ⟨s, 0⟩ h5).1]
    exact ⟨h2, h3, h4⟩
  · have h0 (t : ℝ) : (edgeCoord (zeroSign (edgeHandle i true)) ⟨s, t⟩).re = 1 - s :=
      re_edgeCoord_edgeHandle i true _
    have hs : s ∈ Icc (1 - x r (.inl i)) (1 - x₁ (.inl i)) := hs
    obtain ⟨h1, h2, h3, h4⟩ := (h (.inl i)).wall_eq hP hr hr' (z := ⟨s, t⟩) (z' := ⟨s, 0⟩)
      ((h0 t).symm ▸ ⟨by linarith [hs.2], by linarith [hs.1]⟩) ((h0 0).trans (h0 t).symm)
    have h5 : s ∈ Ioo 1 (1 - x₁ (.inl i) + 4 * D.μ) :=
      ⟨by linarith [(h0 t).symm.trans_lt h1], by linarith [hs.2]⟩
    rw [(hw' i ⟨s, t⟩ h5).1, (hw' i ⟨s, t⟩ h5).2, (hw' i ⟨s, 0⟩ h5).1, neg_neg, h2]
    exact ⟨rfl, h2 ▸ h3, h4⟩

end SeibergWitten.HeegaardPlug
