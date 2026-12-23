/-
Strips of lines with another part in the neck of a handle.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckStrip

/-!
# Strips with another part in a neck

We take a strip of lines that do not move, and change it in the neck of one handle. Then it is a
walled strip again.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsStillStrip.exists_isWalledStrip`: **strips with another
  part in a neck**.
-/

open Complex MeasureTheory Set SeibergWitten.DiscSurface
open SeibergWitten.VortexSurface
open scoped ComplexConjugate ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}

namespace AlignedField

/-- **A strip of lines with another part in a neck** is a walled strip, if the two parts agree near
the ends of the neck, and the integral of the new wall along the lines of the neck is zero. -/
theorem IsStillStrip.exists_isWalledStrip {v : M → Fin 3 → ℝ} {y : SymmetricProductSpace S g}
    {x : Fin g ⊕ Fin g → ℝ} {a₀ b₁ : ℝ} {i j : Fin g} {K κ α : ℝ} {u : ℂ} {F₁ : ℂ → ℝ × M}
    {E₁ : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {R : Set ℝ} {m c' : ℂ → ℝ} {A₁ A₁' Q : ℂ → ℂ →L[ℝ] ℂ} {y₀ y₁ y₂ y₃ : ℝ}
    (h : N.IsStillStrip v y x a₀ b₁ i j K κ α u F₁ E₁ R m c' A₁ A₁' Q y₀ y₁ y₂ y₃) (hμ : 0 < μ)
    (hε : ε ∈ Icc 0 (1 / 4)) (hd : 2 < d) {k : Fin g ⊕ Fin g} (hk : k = .inl i ∨ k = .inr j)
    (hκ : 0 ≤ κ) {K' : ℝ} (hK : 0 ≤ K) (hK' : K + d ≤ K')
    {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v' : ℝ → M → Fin 3 → ℝ}
    {F₂ : ℂ → ℝ × M} {E₃ : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {m₃ : ℂ → ℝ} {M₃ N₃ : ℂ → ℂ} {S₃ : ℂ → ℂ →L[ℝ] ℂ} :
    let O : Set ℂ := {z | N.neckTime k z ∈ Ioo (1 / 2) (d - 1 / 2)}
    let D : Set ℂ := {z | N.neckTime k z ∈ Icc (3 / 4) (d - 3 / 4)}
    let U : Set ℂ := {z | z.re ∈ Ioo (y₁ - 8 * μ) (1 - y₂ + 8 * μ)}
    let u' : ℂ := k.elim (fun _ => u) fun _ => 1
    InjOn F₂ U → IsSurfaceChart he v' K' (U \ D) F₂ E₁ A₁ A₁' Q →
    IsSurfaceChart he v' K' O F₂ E₃ (fun z => .mul ℝ ℂ (M₃ z * I)) (fun z => .mul ℝ ℂ (M₃ z * N₃ z))
      (fun z => M₃ z • S₃ z) →
    (∀ z ∈ O \ D, E₃ z = E₁ z ∧ .mul ℝ ℂ (M₃ z * I) = A₁ z ∧ .mul ℝ ℂ (M₃ z * N₃ z) = A₁' z ∧
      M₃ z • S₃ z = Q z) →
    (∀ z, N.neckTime k z ∈ Ioo 0 1 ∪ Ioo (d - 1) d → m₃ z = 0) →
    (∀ s : ℝ, ∫ t in 0..d, m₃ (edgeCoord (zeroSign k)
      ((μ * t - N.delay k) / (1 - 2 * ε) + s * I)) = 0) →
    ContDiff ℝ ∞ m₃ → ContDiffOn ℝ ∞ M₃ O → ContDiffOn ℝ ∞ N₃ O → ContDiffOn ℝ ∞ S₃ O →
    (∀ z ∈ O, |m₃ z| ≤ K' / (4 * μ) ∧ |fderiv ℝ m₃ z I| ≤ κ * (K' / (4 * μ)) ∧
      ‖M₃ z - 1‖ ≤ 1 / 8 ∧ ‖N₃ z + 1‖ ≤ 1 / 8 ∧ ‖fderiv ℝ N₃ z I‖ ≤ K' ∧
      ∀ b, ‖S₃ z b - zeroSign k * m₃ z * I * (conj (u' * b) / u')‖ ≤ K' * ‖b‖) →
    ∃ (E₂ : ℂ → ℂ →L[ℝ] ℍ[ℝ]) (R₂ : Set ℝ) (m₂ c₂ : ℂ → ℝ) (A₂ A₂' Q₂ : ℂ → ℂ →L[ℝ] ℂ),
      IsWalledStrip he v' K' κ α (4 * μ) (conj u / u) F₂ E₂ R₂ m₂ c₂ A₂ A₂' Q₂ y₀ y₁ y₂ y₃ ∧
      ∀ z, if N.neckTime k z ∈ Icc (3 / 4) (d - 3 / 4) then
          m₂ z = m₃ z ∧ c₂ z = 0 ∧ E₂ z = E₃ z ∧ A₂ z = .mul ℝ ℂ (M₃ z * I) ∧
            A₂' z = .mul ℝ ℂ (M₃ z * N₃ z) ∧ Q₂ z = M₃ z • S₃ z
        else m₂ z = m z ∧ c₂ z = c' z ∧ E₂ z = E₁ z ∧ A₂ z = A₁ z ∧ A₂' z = A₁' z ∧
          Q₂ z = Q z := by
  intro O D U u' hF hold hnew hOD hm₀ h0 hm₃ hM₃ hN₃ hS₃ hO₃
  have hc₁ : 0 < 1 - 2 * ε := by linarith [hε.2]
  have hT : Continuous (N.neckTime k) :=
    continuous_iff_continuousAt.2 fun z => (N.hasFDerivAt_neckTime k z).continuousAt
  have hO : IsOpen O := isOpen_Ioo.preimage hT
  have hD : IsClosed D := isClosed_Icc.preimage hT
  have hDO : D ⊆ O := fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hOU : O ⊆ U := fun z hz =>
    h.re_mem_Ioo hμ hε.2 hk ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hend {z : ℂ} (hz : z ∈ O \ D) : N.neckTime k z ∈ Ioo 0 1 ∪ Ioo (d - 1) d := by
    rcases lt_or_ge (N.neckTime k z) (3 / 4) with h4 | h4
    · exact .inl ⟨by linarith [hz.1.1], by linarith⟩
    · have h5 := lt_of_not_ge fun h5 => hz.2 ⟨h4, h5⟩
      exact .inr ⟨by linarith, by linarith [hz.1.2]⟩
  obtain ⟨_, _, _, -, -, -, hw, -⟩ := h.isWallOperator.exists_factors
  -- the strip in two parts
  let p (z : ℂ) : Prop := N.neckTime k z ∈ Icc (3 / 4) (d - 3 / 4)
  let E₂ (z : ℂ) := if p z then E₃ z else E₁ z
  let m₂ (z : ℂ) := if p z then m₃ z else m z
  let c₂ (z : ℂ) := if p z then 0 else c' z
  let A₂ (z : ℂ) := if p z then .mul ℝ ℂ (M₃ z * I) else A₁ z
  let A₂' (z : ℂ) := if p z then .mul ℝ ℂ (M₃ z * N₃ z) else A₁' z
  let Q₂ (z : ℂ) := if p z then M₃ z • S₃ z else Q z
  let R₂ : Set ℝ := R ∪ {t : ℝ | p t}
  have ho (z : ℂ) (hz : z ∉ D) : m₂ z = m z ∧ c₂ z = c' z ∧ E₂ z = E₁ z ∧ A₂ z = A₁ z ∧
      A₂' z = A₁' z ∧ Q₂ z = Q z :=
    ⟨if_neg hz, if_neg hz, if_neg hz, if_neg hz, if_neg hz, if_neg hz⟩
  have hi (z : ℂ) (hz : z ∈ O) : m₂ z = m₃ z ∧ c₂ z = 0 ∧ E₂ z = E₃ z ∧
      A₂ z = .mul ℝ ℂ (M₃ z * I) ∧ A₂' z = .mul ℝ ℂ (M₃ z * N₃ z) ∧ Q₂ z = M₃ z • S₃ z := by
    by_cases hzD : z ∈ D
    · exact ⟨if_pos hzD, if_pos hzD, if_pos hzD, if_pos hzD, if_pos hzD, if_pos hzD⟩
    · obtain ⟨h4, h5, h6, h7, h8, h9⟩ := ho z hzD
      obtain ⟨i1, i2, i3, i4⟩ := hOD z ⟨hz, hzD⟩
      obtain ⟨i5, i6, -⟩ := h.neck k hk z (hend ⟨hz, hzD⟩) 0
      exact ⟨h4.trans (i5.trans (hm₀ z (hend ⟨hz, hzD⟩)).symm), h5.trans i6, h6.trans i1.symm,
        h7.trans i2.symm, h8.trans i3.symm, h9.trans i4.symm⟩
  have hchart : IsSurfaceChart he v' K' {z | z.re ∈ Ioo (y₁ - 2 * (4 * μ)) (1 - y₂ + 2 * (4 * μ))}
      F₂ E₂ A₂ A₂' Q₂ := by
    have h4 : {z : ℂ | z.re ∈ Ioo (y₁ - 2 * (4 * μ)) (1 - y₂ + 2 * (4 * μ))} = U \ D ∪ O := by
      rw [← mul_assoc, show (2 * 4 : ℝ) = 8 by norm_num]
      exact subset_antisymm (fun z hz => (em (z ∈ D)).elim (fun h => .inr (hDO h))
        fun h => .inl ⟨hz, h⟩) (union_subset sdiff_subset hOU)
    rw [h4]
    exact (hold.congr fun z hz => ⟨rfl, (ho z hz.2).2.2.1, (ho z hz.2).2.2.2⟩).union
      (hnew.congr fun z hz => ⟨rfl, (hi z hz).2.2.1, (hi z hz).2.2.2⟩)
        (hF.mono (union_subset sdiff_subset hOU))
  -- the layers
  have hpre (z : ℂ) : N.neckTime k z.re = N.neckTime k z := by simp [neckTime, edgeCoord]
  have hR₂ : MeasurableSet R₂ ∧ volume R₂ ≤ ENNReal.ofReal (K' * (4 * μ)) := by
    refine ⟨hw.measurableSet.union (hD.preimage continuous_ofReal).measurableSet, ?_⟩
    have h4 : volume {t : ℝ | p t} ≤ ENNReal.ofReal (2 * μ * d) := by
      refine (Real.volume_le_diam _).trans (Metric.ediam_le fun t ht t' ht' => ?_)
      rw [edist_dist, Real.dist_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      have h5 (t : ℝ) : μ * N.neckTime k t =
          N.delay k + (1 - 2 * ε) * (1 / 2 + zeroSign k * (1 / 2 - t)) := by
        rw [neckTime, mul_div_cancel₀ _ hμ.ne']
        rfl
      have h6 := h5 t
      have h7 := h5 t'
      have h8 : zeroSign k = 1 ∨ zeroSign k = -1 := by cases k <;> simp [zeroSign]
      have h9 := mul_le_mul_of_nonneg_left ht.1 hμ.le
      have h10 := mul_le_mul_of_nonneg_left ht.2 hμ.le
      have h11 := mul_le_mul_of_nonneg_left ht'.1 hμ.le
      have h12 := mul_le_mul_of_nonneg_left ht'.2 hμ.le
      have h13 : |(1 - 2 * ε) * (t - t')| ≤ μ * d := by
        rcases h8 with h8 | h8 <;> rw [h8] at h6 h7 <;> refine _root_.abs_le.2 ⟨?_, ?_⟩ <;> linarith
      rw [abs_mul, abs_of_pos hc₁] at h13
      nlinarith [abs_nonneg (t - t'), hε.2]
    refine (measure_union_le _ _).trans ((add_le_add hw.volume_le h4).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith
  have hside (z : ℂ) (hz : z ∈ O) : (zeroSign k = -1 ∧ u' = 1 ∧ z.re < 0) ∨
      (zeroSign k = 1 ∧ u' = u ∧ 1 < z.re) := by
    have h4 : (edgeCoord (zeroSign k) z).re < 0 := by
      rw [(neckTime_eq_iff (N := N) hμ hε.2).1 rfl]
      exact div_neg_of_neg_of_pos (by nlinarith [N.lt_delay k, hz.2]) hc₁
    rcases hk with rfl | rfl
    · refine .inr ⟨rfl, rfl, ?_⟩
      norm_num [edgeCoord, zeroSign] at h4
      linarith
    · refine .inl ⟨rfl, rfl, ?_⟩
      norm_num [edgeCoord, zeroSign] at h4
      linarith
  have hre (z : ℂ) (hz : z ∈ O) : z.re ∉ Icc 0 1 := fun h4 =>
    (hside z hz).elim (fun h5 => h5.2.2.not_ge h4.1) fun h5 => h5.2.2.not_ge h4.2
  have hR₂O (z : ℂ) (hz : z ∈ O) : z.re ∈ R₂ := by
    by_cases hzD : z ∈ D
    · exact .inr (show N.neckTime k z.re ∈ Icc (3 / 4) (d - 3 / 4) by rwa [hpre])
    · by_contra h4
      have h5 := (hw.mass z (mem_univ z) (fun h5 => h4 (.inl h5)) (hre z hz)).1
      rw [(h.neck k hk z (hend ⟨hz, hzD⟩) 0).1] at h5
      exact h5.not_gt (by positivity)
  have hwall : IsWallOperator K' κ 1 (4 * μ) (-1) 1 (conj u / u) univ R₂ m₂ c₂ A₂ A₂' Q₂ := by
    have h4 : Dᶜ ∪ O = univ := compl_subset_iff_union.1 (by rwa [compl_compl])
    rw [← h4]
    refine (h.isWallOperator.congr (subset_univ _) hD.isOpen_compl (by linarith) hκ (by positivity)
      hR₂.1 hR₂.2 (fun z hz => ⟨fun h4 => h4.resolve_right fun h4 => hz ?_, .inl⟩)
      fun z hz => ⟨(ho z hz).1, (ho z hz).2.1, (ho z hz).2.2.2⟩).union_of_isOpen
        ((isWallOperator_of_layer hw.norm_left hw.norm_right h.isWallOperator.abs_sign hκ hR₂.1
          hR₂.2 hM₃ hN₃ hS₃ (m := m₃) hm₃.contDiffOn fun z hz => ?_).congr subset_rfl hO le_rfl hκ
            (by positivity) hR₂.1 hR₂.2 (fun _ _ => .rfl)
            fun z hz => ⟨(hi z hz).1, (hi z hz).2.1, (hi z hz).2.2.2⟩) hD.isOpen_compl hO
    · rw [mem_ofPred, ← hpre]
      exact h4
    · obtain ⟨h5, h6, h7, h8, h9, h10⟩ := hO₃ z hz
      refine ⟨hR₂O z hz, hre z hz, h5, h6, h7, by simpa using h8, h9, fun h11 b => ?_,
        fun h11 b => ?_⟩
      · obtain ⟨h12, h13, -⟩ := (hside z hz).resolve_right fun h12 => by linarith [h12.2.2]
        have h14 := h10 b
        rw [h12, h13] at h14
        refine (le_of_eq (congrArg norm ?_)).trans h14
        push_cast
        simp
      · obtain ⟨h12, h13, -⟩ := (hside z hz).resolve_left fun h12 => by linarith [h12.2.2]
        have h14 := h10 b
        rw [h12, h13] at h14
        refine (le_of_eq (congrArg norm ?_)).trans h14
        rw [ofReal_one, one_mul, map_mul, mul_div_right_comm, ← mul_assoc]
  -- the barriers
  obtain ⟨_, _, _, -, -, -, hw₂, -⟩ := hwall.exists_factors
  obtain ⟨hl, hr⟩ := h.isBarrier_of_neck (R' := R₂) hμ (by linarith) hε.2 hk
    (contDiffOn_univ.1 hw₂.contDiffOn_mass).continuous (fun z hz => by
      have h4 : z ∉ D := fun h4 => hz ⟨by linarith [h4.1], by linarith [h4.2]⟩
      refine ⟨fun h5 => h5.resolve_right fun h5 => h4 ?_, (ho z h4).1⟩
      rw [mem_ofPred, ← hpre]
      exact h5) fun s => by
    refine (intervalIntegral.integral_congr_Ioo_of_le (by linarith) fun t ht => ?_).trans (h0 s)
    obtain ⟨z, hz⟩ : ∃ z, z = edgeCoord (zeroSign k)
      ((μ * t - N.delay k) / (1 - 2 * ε) + s * I) := ⟨_, rfl⟩
    have hr : ((μ * t - N.delay k) / (1 - 2 * ε) : ℂ) =
      ((μ * t - N.delay k) / (1 - 2 * ε) : ℝ) := by push_cast; rfl
    have h5 : N.neckTime k z = t := by
      rw [neckTime_eq_iff hμ hε.2, hz, edgeCoord_edgeCoord (by cases k <;> simp [zeroSign]), hr,
        add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
    simp only [← hz]
    by_cases h7 : t ∈ Ioo (1 / 2) (d - 1 / 2)
    · exact (hi z (by rwa [mem_ofPred, h5])).1
    · have h8 : t ∈ Ioo 0 1 ∪ Ioo (d - 1) d := by
        rcases le_or_gt t (1 / 2) with h8 | h8
        · exact .inl ⟨ht.1, by linarith⟩
        · exact .inr ⟨by linarith [le_of_not_gt fun h9 => h7 ⟨h8, h9⟩], ht.2⟩
      have h9 : z ∉ D := fun h9 => by
        rw [mem_ofPred, h5] at h9
        exact h7 ⟨by linarith [h9.1], by linarith [h9.2]⟩
      rw [(ho z h9).1, (h.neck k hk z (h5 ▸ h8) 0).1, hm₀ z (h5 ▸ h8)]
  refine ⟨E₂, R₂, m₂, c₂, A₂, A₂', Q₂, ⟨hchart, hwall, hl, hr⟩, fun z => ?_⟩
  split_ifs with hz
  · exact hi z (hDO hz)
  · exact ho z hz

end AlignedField

end SeibergWitten.HeegaardPlug
