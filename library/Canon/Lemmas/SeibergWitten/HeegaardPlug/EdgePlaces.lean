/-
The surface of a holomorphic disc behind all edges of its pages.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripEdge
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartBounds

/-!
# The places of the axes on the wide strip

Behind the edges of its pages the surface of a holomorphic disc is a sheet for each handle. The
point of the axis of a handle with the number `τ` has the same place on the wide strip for all discs
of a field, so the barriers of all discs have the same places. We choose one bound for all sheets.

## Main results

* `SeibergWitten.HeegaardPlug.DiscSetting.IsEdgeSheet.of_le`: sheets with a larger bound.
* `SeibergWitten.HeegaardPlug.IsDiscPlan.exists_isEdgeSheets`: **the sheets behind all edges**, with
  one bound.
-/

open Complex Filter HeegaardFloer Manifold Metric SeibergWitten.DiscSurface
open SeibergWitten.VortexSurface Set SymmetricProductSpace Topology
open scoped ComplexConjugate ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ t : ℝ} {X : Fin g ⊕ Fin g → ℂ → ℂ}

/-- Walls with larger bounds. -/
private theorem isWalled_of_le {K K' ℓ r : ℝ} {p q : ℂ} {U : Set ℂ} {B : Set ℝ} {m c : ℂ → ℝ}
    {S : ℂ → ℂ →L[ℝ] ℂ} (h : IsWalled K K ℓ r p q U B m c S) (hr : 0 < r) (hK : 0 ≤ K)
    (hK' : K ≤ K') : IsWalled K' K' ℓ r p q U B m c S := by
  have h0 := hK.trans hK'
  have h1 : K / r ≤ K' / r := by gcongr
  refine { h with
    volume_le := h.volume_le.trans (ENNReal.ofReal_le_ofReal (by gcongr))
    page := fun z hz h' => ⟨(h.page z hz h').1, (h.page z hz h').2.1,
      (h.page z hz h').2.2.trans hK'⟩
    layer := fun z hz h' => ?_
    mass := fun z hz h' h'' => ?_
    left := fun z hz h' a => (h.left z hz h' a).trans (by gcongr)
    right := fun z hz h' a => (h.right z hz h' a).trans (by gcongr) }
  · obtain ⟨h2, h3, h4, h5⟩ := h.layer z hz h'
    refine ⟨(neg_le_neg h1).trans h2, h3.trans h1, h4.trans ?_, h5.trans ?_⟩ <;> gcongr
  · obtain ⟨h2, h3, h4, h5⟩ := h.mass z hz h' h''
    exact ⟨h2, h3, h4.trans (mul_le_mul_of_nonneg_right hK' ((inv_nonneg.2 hr.le).trans h2)), h5⟩

variable [MeasurableSpace M] [BorelSpace M]

section Sheet

variable {q : ℂ → SymmetricProductSpace S g} {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t}
  {A : EdgeAxis w d} {j : Fin g ⊕ Fin g} {C C' x₀ x₁ : ℝ} {F₁ : ℂ → ℝ × M}
  {E k' : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {n n' : ℂ → ℂ} {S₀ : ℂ → ℂ →L[ℝ] ℂ} {B : Set ℝ} {m c' : ℂ → ℝ}

/-- **A sheet with a larger bound.** -/
theorem DiscSetting.IsEdgeSheet.of_le (h : D.IsEdgeSheet A j C x₀ x₁ F₁ E k' n n' S₀ B m c')
    (hC : 0 < C) (hC' : C ≤ C') : D.IsEdgeSheet A j C' x₀ x₁ F₁ E k' n n' S₀ B m c' := by
  have hμ := D.pos
  refine { h with
    isCurveChart := h.isCurveChart.of_le hC hC'
    isWalled := isWalled_of_le h.isWalled (by positivity) hC.le hC'
    abs_le := fun z hz => (h.abs_le z hz).imp (·.trans (by gcongr)) (·.trans (by gcongr))
    factors := fun z hz => ?_
    norm_le := fun z hz b => ?_
    le_place := le_trans (by gcongr) h.le_place
    exists_isSurfaceChart := ?_ }
  · obtain ⟨h1, h2, h3, h4⟩ := h.factors z hz
    exact ⟨h1, h2, h3.trans hC', h4⟩
  · obtain ⟨h1, h2⟩ := h.norm_le z hz b
    exact ⟨h1.trans (by gcongr), h2.trans (by gcongr)⟩
  · obtain ⟨A₁, A', Q, h1, h2⟩ := h.exists_isSurfaceChart
    exact ⟨A₁, A', Q, h1.mono h1.isOpen subset_rfl hC', h2⟩

/-- **The places of the barrier** are the same for all discs. -/
theorem DiscSetting.IsEdgeSheet.eq_axisPlace
    (h : D.IsEdgeSheet A j C x₀ x₁ F₁ E k' n n' S₀ B m c') (hε : 2 * ε < 1) (hab : a₁ ≤ b₁)
    (hb : b₁ ≤ H.tubeLength - 1 / 2) {τ : Fin g ⊕ Fin g → ℝ} (hτ : A.point (τ j) = a₁) :
    x₁ = D.field.axisPlace τ j ∧ x₀ = D.field.axisPlace (fun j => τ j + (b₁ - a₁)) j := by
  have hμ := D.pos.ne'
  have hc : 1 - 2 * ε ≠ 0 := by linarith
  obtain ⟨h0, h1⟩ := h.point_barrier
  have h2 := h.strictMono.injective (h1.trans hτ.symm)
  have h3 := (h.ray _ (h0.trans_le hb)).2.2.2 (τ j)
    (h.strictMono.le_iff_le.1 (by rw [hτ, h0]; exact hab))
  rw [hτ, h0] at h3
  constructor
  · rw [AlignedField.axisPlace, ← h2]
    field_simp
    ring
  · have h4 : τ j + (b₁ - a₁) = (D.field.delay j + (1 - 2 * ε) * x₀) / D.μ := by linarith
    rw [AlignedField.axisPlace, h4]
    field_simp
    ring

end Sheet

variable [T2Space M] [CompactSpace M] [RiemannSurface S] [Nonempty S]

/-- **The sheets behind all edges** of a disc, with one bound that is as large as one likes. The
number `τ j` is that of the end `a₁` of the barrier, so the barriers of all discs have the same
places. -/
theorem IsDiscPlan.exists_isEdgeSheets {q : ℂ → SymmetricProductSpace S g}
    (h : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X) {A : Fin g ⊕ Fin g → EdgeAxis w d}
    (hA : ∀ j, (A j).IsCommon o ι a b c T L H a₀ a₁ b₁ j) {τ : Fin g ⊕ Fin g → ℝ}
    (hτ : ∀ j, (A j).point (τ j) = a₁) :
    ∃ C₀ t₀ : ℝ, 1 ≤ C₀ ∧ 0 < t₀ ∧ ∀ C ≥ C₀, ∀ {t : ℝ}
      (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t), t ≤ t₀ →
      let x (r : ℝ) := D.field.axisPlace fun j => τ j + (r - a₁)
      ∃ (F₁ : Fin g ⊕ Fin g → ℂ → ℝ × M) (E k' : Fin g ⊕ Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ])
        (n n' : Fin g ⊕ Fin g → ℂ → ℂ) (S₀ : Fin g ⊕ Fin g → ℂ → ℂ →L[ℝ] ℂ)
        (B : Fin g ⊕ Fin g → Set ℝ) (m c' : Fin g ⊕ Fin g → ℂ → ℝ),
        ∀ j, D.IsEdgeSheet (A j) j C (x b₁ j) (x a₁ j) (F₁ j) (E j) (k' j) (n j) (n' j) (S₀ j) (B j)
          (m j) (c' j) := by
  choose C hC t₀ ht₀ key using fun j => (hA j).exists_isEdgeSheet h.two_lt h
  obtain ⟨t₁, ht₁, ht₁'⟩ := ((eventually_all.2 fun j => eventually_nhdsWithin_of_eventually_nhds
    (eventually_le_nhds (ht₀ j))).and self_mem_nhdsWithin).exists (f := 𝓝[>] (0 : ℝ))
  refine ⟨1 + ∑ j, C j, t₁, ?_, ht₁', fun C' hC' {t} D ht => ?_⟩
  · linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => zero_le_one.trans (hC j)]
  choose x₀ x₁ F₁ E k' n n' S₀ B m c' hS using fun j => key j D (ht.trans (ht₁ j))
  refine ⟨F₁, E, k', n, n', S₀, B, m, c', fun j => ?_⟩
  obtain ⟨h1, h2⟩ := (hS j).eq_axisPlace (by linarith [h.mem_Ioc.2]) h.lt.le
    (by linarith [h.add_le_tubeLength, h.nine_le]) (hτ j)
  have h3 := (hS j).of_le (zero_lt_one.trans_le (hC j)) (C' := C') (le_trans (by
    linarith [Finset.single_le_sum (fun j _ => zero_le_one.trans (hC j)) (Finset.mem_univ j)]) hC')
  rw [h1, h2] at h3
  simpa only [sub_self, add_zero] using h3

end SeibergWitten.HeegaardPlug
