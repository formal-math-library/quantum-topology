/-
Limits of sequences of stationary solutions.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SequenceCurves
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StationaryMass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.VariantMiddle
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Visible

/-!
# Limits on the screen

The zeros of a sequence of stationary solutions, for a field that is that of a plug off the handles,
tend to holomorphic curves on the screen of the plug, for a subsequence.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.IsVariant.exists_hasScreenLimit_of_isStationaryOn`: limits
  exist.
-/

open Complex Filter Manifold Set Topology
open SeibergWitten.VortexLine SeibergWitten.VortexSurface
open EmbeddedContact.Flat
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

namespace PlugField.IsVariant

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {o : Manifold.Orientation (𝓡 3) M}
  {g : ℕ} {ι : S → M} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ}
  {thin : Set (S × ℝ)} {T L E μ : ℝ} {F : PlugField o ι a b c thin T L} {A : Set M}
  {G : ExactField o}

/-- Off the handles the structure is that of the plug. -/
theorem isProductAt {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] (h : F.IsVariant A G E μ)
    {η : B → ℝ} {f : B × ℝ → M} {q : B × ℝ} (hq : f q ∉ A)
    (hF : F.toExactField.IsProductAt η f q) : G.IsProductAt η f q where
  contMDiffAt := hF.contMDiffAt
  mfderiv_apply := by
    rw [hF.mfderiv_apply, h.field_eq hq]
    exact Finset.sum_congr rfl fun k _ => by rw [h.frame_eq _ hq]
  leftMul_apply w := by
    rw [leftMul_congr (he := F.isFrame) (h.frame_eq _ hq) (h.field_eq hq)]
    exact hF.leftMul_apply w

variable [MeasurableSpace M] [BorelSpace M] {P : PathSequence o} {D : ℝ}

/-- Near the short orbit there are holomorphic coordinates. -/
theorem isBoxAt_tubeMap (h : F.IsVariant A G E μ) (hP : ∀ n, P.field n = G) {q : ℂ × ℂ}
    (hq : ‖q.2‖ < F.short.radius) (hs : P.IsSteadyAt D (F.tubeMap q).2)
    (hA : (F.tubeMap q).2 ∉ A) : P.IsBoxAt F.tubeMap q := by
  obtain ⟨k, hk⟩ := F.short_rotation
  have h1 := F.toExactField.isBox_tube F.short (fun t => (hk t).trans (hk 0).symm) F.short_shear
    F.field_short q.1.re
  have h2 := h1.contMDiffOn.continuousOn
  refine hs.isBoxAt (κ := .refl ℂ) (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) q.2)
    trivial (.of_forall fun n => ?_)
  rw [hP]
  refine ⟨_, (continuous_snd.comp_continuousOn h2).isOpen_inter_preimage ?_ h.isClosed.isOpen_compl,
    ⟨⟨hq, ?_⟩, hA⟩, ?_⟩
  · exact (isOpen_lt continuous_snd.norm continuous_const).inter
      (isOpen_lt ((continuous_re.comp continuous_fst).sub continuous_const).abs continuous_const)
  · rw [sub_self, abs_zero]
    exact half_pos F.short.period_pos
  · exact {
      contMDiffOn := h1.contMDiffOn.mono inter_subset_left
      injOn := h1.injOn.mono inter_subset_left
      injective_boxDeriv := fun p hp => h1.injective_boxDeriv p hp.1
      contDiffOn := contDiffOn_const
      boxDeriv_apply := fun p hp u => (h1.boxDeriv_apply p hp.1 u).trans (DFunLike.congr_fun
        (leftMul_congr (h.frame_eq _ hp.2) (h.field_eq hp.2)).symm _) }

variable [T2Space M] [CompactSpace M] [RiemannSurface S] [CompactSpace S]
  {x : ℕ → MonopoleFloer.Field M}

/-- **Limits on the screen** exist for sequences of stationary solutions. They are limits over all
pages in the middle of the plug and at all points outside it. -/
theorem exists_hasScreenLimit_of_isStationaryOn (h : F.IsVariant A G E μ)
    (hP : P.IsStationaryOn G Aᶜ x) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (N : ℂ → S → ℕ∞) (B K : ℂ → ℂ → ℕ∞),
      (P.comp hφ).HasScreenLimit F 0 N B K ∧
      (∀ q : ℂ × S, (q.2, 2 - q.1.re) ∈ F.page.source → 2 - q.1.re ∈ Ioo (5 / 4) (7 / 4) →
        (P.comp hφ).IsBoxAt F.pageMap q ∧ (P.comp hφ).TendstoAt F.pageMap N q) ∧
      ∀ q : ℂ × ℂ, (q.2, 2 - q.1.re) ∈ F.back.source → 2 - q.1.re ∈ Ioo (5 / 2) (T + 1 / 2) →
        (P.comp hφ).IsBoxAt F.backMap q ∧ (P.comp hφ).TendstoAt F.backMap B q := by
  have := ChartedSpace.secondCountable_of_sigmaCompact ℂ S
  have h0 {y : M} (hy : y ∉ A) : P.IsSteadyAt 0 y ∧ P.IsBoundedAt y := by
    refine hP.isSteadyAt hy ?_
    filter_upwards [h.isClosed.isOpen_compl.mem_nhds hy] with z hz
    rw [h.field_eq hz, F.dotProduct_self z fun h1 => hz (h.handles_subset h1)]
  have hm {y : M} (hy : y ∈ F.middle) : y ∉ A := fun h1 => h.disjoint.notMem_of_mem_left h1 hy
  let U₁ : Set (S × ℝ) := F.page.source ∩ univ ×ˢ Ioo (5 / 4) (7 / 4)
  let U₂ : Set (ℂ × ℝ) := F.back.source ∩ univ ×ˢ Ioo (5 / 2) (T + 1 / 2)
  let t (q : ℂ × ℂ) : ℝ × ℂ := (-q.1.re, exp (-(q.1.re * F.short.rotation 0) * I) * q.2)
  have ht (q : ℂ × ℂ) : ‖(t q).2‖ = ‖q.2‖ := by simp [t, norm_exp]
  let Ω₁ : Set (ℂ × S) := {q | (q.2, 2 - q.1.re) ∈ U₁}
  let Ω₂ : Set (ℂ × ℂ) := {q | (q.2, 2 - q.1.re) ∈ U₂}
  let Ω₃ : Set (ℂ × ℂ) := {q | ‖q.2‖ < F.short.radius} ∩ (fun q => (F.tubeMap q).2) ⁻¹' Aᶜ
  have hU₁ : IsOpen U₁ := F.page.open_source.inter (isOpen_univ.prod isOpen_Ioo)
  have hU₂ : IsOpen U₂ := F.back.open_source.inter (isOpen_univ.prod isOpen_Ioo)
  have hΩ₃ : IsOpen Ω₃ := (F.short.contMDiffOn.continuousOn.comp (f := t) (by fun_prop)
    fun q hq => (ht q).trans_lt hq).isOpen_inter_preimage
      (isOpen_lt continuous_snd.norm continuous_const) h.isClosed.isOpen_compl
  have h₁ (z : S × ℝ) (hz : z ∈ U₁) : F.page z ∉ A :=
    hm (.inl (.inl ⟨z, ⟨hz.1, hz.2.2⟩, rfl⟩))
  have h₂ (z : ℂ × ℝ) (hz : z ∈ U₂) : F.back z ∉ A := hm (.inl (.inr ⟨z, hz.2, rfl⟩))
  have b₁ (q : ℂ × S) (hq : q ∈ Ω₁) : P.IsBoxAt F.pageMap q := by
    refine (h0 (h₁ _ hq)).1.isBoxAt_discMap F.isSmoothChart_page hq.1 (.of_forall fun n => ?_)
    filter_upwards [hU₁.mem_nhds hq] with z hz
    rw [hP.field_eq]
    exact h.isProductAt (h₁ z hz) (h.isProductAt_page z hz.1 hz.2.2)
  have b₂ (q : ℂ × ℂ) (hq : q ∈ Ω₂) : P.IsBoxAt F.backMap q := by
    refine (h0 (h₂ _ hq)).1.isBoxAt_discMap F.isSmoothChart_back hq.1 (.of_forall fun n => ?_)
    filter_upwards [hU₂.mem_nhds hq] with z hz
    rw [hP.field_eq]
    exact h.isProductAt (h₂ z hz) (F.isProductAt_back z hz.1)
  have b₃ (q : ℂ × ℂ) (hq : q ∈ Ω₃) : P.IsBoxAt F.tubeMap q :=
    h.isBoxAt_tubeMap hP.field_eq hq.1 (h0 hq.2).1 hq.2
  obtain ⟨φ₁, hφ₁, N, hN⟩ := PathSequence.exists_forall_tendstoAt
    (hU₁.preimage (f := fun q : ℂ × S => (q.2, 2 - q.1.re)) (by fun_prop)) b₁
    (fun q hq => (h0 (h₁ _ hq)).1) fun q hq => (h0 (h₁ _ hq)).2
  obtain ⟨φ₂, hφ₂, B, hB⟩ := PathSequence.exists_forall_tendstoAt (P := P.comp hφ₁)
    (hU₂.preimage (f := fun q : ℂ × ℂ => (q.2, 2 - q.1.re)) (by fun_prop))
    (fun q hq => (b₂ q hq).comp hφ₁) (fun q hq => (h0 (h₂ _ hq)).1.comp hφ₁)
    fun q hq => (h0 (h₂ _ hq)).2.comp hφ₁
  obtain ⟨φ₃, hφ₃, K, hK⟩ := PathSequence.exists_forall_tendstoAt (P := (P.comp hφ₁).comp hφ₂) hΩ₃
    (fun q hq => ((b₃ q hq).comp hφ₁).comp hφ₂) (fun q hq => ((h0 hq.2).1.comp hφ₁).comp hφ₂)
    fun q hq => ((h0 hq.2).2.comp hφ₁).comp hφ₂
  have h₄ := hφ₂.comp hφ₃
  have h₅ := hφ₁.comp h₄
  have c₁ (q : ℂ × S) (hq : q ∈ Ω₁) : (P.comp h₅).IsBoxAt F.pageMap q ∧
      (P.comp h₅).TendstoAt F.pageMap N q := ⟨(b₁ q hq).comp h₅, (hN q hq).comp h₅ h₄ .rfl⟩
  have c₂ (q : ℂ × ℂ) (hq : q ∈ Ω₂) : (P.comp h₅).IsBoxAt F.backMap q ∧
      (P.comp h₅).TendstoAt F.backMap B q := ⟨(b₂ q hq).comp h₅, (hB q hq).comp h₄ hφ₃ .rfl⟩
  refine ⟨φ₁ ∘ φ₂ ∘ φ₃, h₅, N, B, K, ⟨fun q hq ht => ?_, fun q hq ht => ?_, fun q hq => ?_⟩,
    fun q hq ht => c₁ q ⟨hq, trivial, ht⟩, fun q hq ht => c₂ q ⟨hq, trivial, ht⟩⟩
  · have h1 : q ∈ Ω₁ := ⟨hq, trivial, by linarith [ht.1], by linarith [ht.2]⟩
    exact ⟨(h0 (h₁ _ h1)).1.comp h₅, c₁ q h1⟩
  · have h1 := hq
    rw [F.back_source] at h1
    have h2 : q ∈ Ω₂ := ⟨hq, trivial, by linarith [ht.1], h1.1.2⟩
    exact ⟨(h0 (h₂ _ h2)).1.comp h₅, c₂ q h2⟩
  · have h1 : q ∈ Ω₃ := ⟨hq.trans_lt (half_lt_self F.short.radius_pos),
      hm (.inr ⟨t q, (ht q).trans_le hq, rfl⟩)⟩
    exact ⟨(h0 h1.2).1.comp h₅, (b₃ q h1).comp h₅, hK q h1⟩

/-- Limits on the screen for solutions over the whole manifold. -/
theorem exists_hasScreenLimit (h : F.IsVariant A G E μ) (hP : P.IsStationary G x) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (N : ℂ → S → ℕ∞) (B K : ℂ → ℂ → ℕ∞),
      (P.comp hφ).HasScreenLimit F 0 N B K ∧
      (∀ q : ℂ × S, (q.2, 2 - q.1.re) ∈ F.page.source → 2 - q.1.re ∈ Ioo (5 / 4) (7 / 4) →
        (P.comp hφ).IsBoxAt F.pageMap q ∧ (P.comp hφ).TendstoAt F.pageMap N q) ∧
      ∀ q : ℂ × ℂ, (q.2, 2 - q.1.re) ∈ F.back.source → 2 - q.1.re ∈ Ioo (5 / 2) (T + 1 / 2) →
        (P.comp hφ).IsBoxAt F.backMap q ∧ (P.comp hφ).TendstoAt F.backMap B q :=
  h.exists_hasScreenLimit_of_isStationaryOn (hP.isStationaryOn h.isClosed.isOpen_compl)

end PlugField.IsVariant

end SeibergWitten.HeegaardPlug
