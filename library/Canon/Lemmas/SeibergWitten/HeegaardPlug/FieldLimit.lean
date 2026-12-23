/-
Limits of sequences of solutions for one field of the plug exist.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FieldSequence
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SequenceCurves
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ShortLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Visible

/-!
# Limits for one field

The zeros of solutions for larger and larger multiples of one field of the plug tend to holomorphic
curves, for a subsequence.

## Main results

* `SeibergWitten.HeegaardPlug.IsFieldSequence.isBoxAt_pageMap`,
  `SeibergWitten.HeegaardPlug.IsFieldSequence.isBoxAt_backMap`,
  `SeibergWitten.HeegaardPlug.IsFieldSequence.isBoxAt_tubeMap`: holomorphic coordinates.
* `SeibergWitten.HeegaardPlug.IsFieldSequence.exists_hasFieldLimit`: limits exist.
-/

open Complex Filter Manifold Set Topology
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ} {F : PlugField o ι a b c thin T L}
  {A : Set M} {ε D : ℝ} {P : PathSequence o}

namespace IsFieldSequence

/-- Off the closed set `A` all points are steady. -/
theorem isSteadyAt (h : IsFieldSequence F A ε D P) {x : M} (hx : x ∉ A) : P.IsSteadyAt D x := by
  have hA := h.isClosed.isOpen_compl.mem_nhds hx
  refine ⟨⟨0, ?_⟩, Aᶜ, hA, fun s => .of_forall fun n => h.isPathOn n s⟩
  filter_upwards [hA] with y hy n _
  rw [h.field_eq, h.field_eq]
  exact ⟨fun _ => rfl, rfl, F.dotProduct_self y fun h1 => hy (h.handles_subset h1)⟩

/-- Points outside the plug are not in `A`. -/
theorem backMap_notMem (h : IsFieldSequence F A ε D P) {q : ℂ × ℂ}
    (hq : (q.2, 2 - q.1.re) ∈ F.back.source) : (F.backMap q).2 ∉ A := fun h1 =>
  h.disjoint.notMem_of_mem_left h1 (.inl (F.back.map_source hq))

/-- Points near the short orbit are not in `A`. -/
theorem tubeMap_notMem (h : IsFieldSequence F A ε D P) {q : ℂ × ℂ}
    (hq : ‖q.2‖ < F.short.radius) : (F.tubeMap q).2 ∉ A := fun h1 =>
  h.disjoint.notMem_of_mem_left h1 (.inr ⟨_, by simpa [norm_exp] using hq, rfl⟩)

/-- **Holomorphic coordinates** over the pages. -/
theorem isBoxAt_pageMap [IsManifold 𝓘(ℂ) ω S] (h : IsFieldSequence F A ε D P) {q : ℂ × S}
    (hq : (q.2, 2 - q.1.re) ∈ F.page.source) (ht : 2 - q.1.re ∈ Ioo (1 + ε) (2 - ε)) :
    P.IsBoxAt F.pageMap q := by
  refine (h.isSteadyAt (h.isProductAt _ hq ht).1).isBoxAt_discMap F.isSmoothChart_page hq
    (.of_forall fun n => ?_)
  filter_upwards [(F.page.open_source.inter (isOpen_univ.prod isOpen_Ioo)).mem_nhds
    ⟨hq, trivial, ht⟩] with z hz
  rw [h.field_eq]
  exact (h.isProductAt z hz.1 hz.2.2).2

/-- **Holomorphic coordinates** outside the plug. -/
theorem isBoxAt_backMap (h : IsFieldSequence F A ε D P) {q : ℂ × ℂ}
    (hq : (q.2, 2 - q.1.re) ∈ F.back.source) : P.IsBoxAt F.backMap q := by
  refine (h.isSteadyAt (h.backMap_notMem hq)).isBoxAt_discMap F.isSmoothChart_back hq
    (.of_forall fun n => ?_)
  filter_upwards [F.back.open_source.mem_nhds hq] with z hz
  rw [h.field_eq]
  exact F.isProductAt_back z hz

/-- **Holomorphic coordinates** near the short orbit. -/
theorem isBoxAt_tubeMap (h : IsFieldSequence F A ε D P) {q : ℂ × ℂ}
    (hq : ‖q.2‖ < F.short.radius) : P.IsBoxAt F.tubeMap q := by
  refine (h.isSteadyAt (h.tubeMap_notMem hq)).isBoxAt (κ := .refl ℂ)
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) q.2) trivial (.of_forall fun n => ?_)
  obtain ⟨k, hk⟩ := F.short_rotation
  rw [h.field_eq]
  refine ⟨_, ?_, ?_, F.toExactField.isBox_tube F.short (fun t => (hk t).trans (hk 0).symm)
    F.short_shear F.field_short q.1.re⟩
  · exact (isOpen_lt continuous_snd.norm continuous_const).inter
      (isOpen_lt ((continuous_re.comp continuous_fst).sub continuous_const).abs continuous_const)
  · refine ⟨hq, ?_⟩
    rw [sub_self, abs_zero]
    exact half_pos F.short.period_pos

/-- **Limits exist** for sequences of solutions for one field. -/
theorem exists_hasFieldLimit [T2Space M] [CompactSpace M] [RiemannSurface S] [CompactSpace S]
    (h : IsFieldSequence F A ε D P) (hε : 0 < ε) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (N : ℂ → S → ℕ∞) (B E : ℂ → ℂ → ℕ∞),
      HasFieldLimit (P.comp hφ) F ε N B E := by
  have := ChartedSpace.secondCountable_of_sigmaCompact ℂ S
  let Ω : Set (ℂ × S) := {q | q.2 ≠ c.symm 0 ∧ q.1.re ∈ Ioo ε (1 - ε)}
  have ht (q : ℂ × S) (hq : q ∈ Ω) : 2 - q.1.re ∈ Ioo (1 + ε) (2 - ε) :=
    ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩
  have hp (q : ℂ × S) (hq : q ∈ Ω) : (q.2, 2 - q.1.re) ∈ F.page.source :=
    F.mem_page_source_of_mem_Ioo hq.1 ⟨by linarith [(ht q hq).1], by linarith [(ht q hq).2]⟩
  have h₁ (q : ℂ × S) (hq : q ∈ Ω) : (F.pageMap q).2 ∉ A := (h.isProductAt _ (hp q hq) (ht q hq)).1
  obtain ⟨φ₁, hφ₁, N, hN⟩ := PathSequence.exists_forall_tendstoAt (Ω := Ω)
    ((isOpen_ne_fun continuous_snd continuous_const).inter
      (isOpen_Ioo.preimage (continuous_re.comp continuous_fst)))
    (fun q hq => h.isBoxAt_pageMap (hp q hq) (ht q hq)) (fun q hq => h.isSteadyAt (h₁ q hq))
    fun q hq => h.isBoundedAt _ (h₁ q hq)
  obtain ⟨φ₂, hφ₂, B, hB⟩ := PathSequence.exists_forall_tendstoAt (P := P.comp hφ₁)
    (F.back.open_source.preimage (f := fun q : ℂ × ℂ => (q.2, 2 - q.1.re)) (by fun_prop))
    (fun q hq => (h.isBoxAt_backMap hq).comp hφ₁)
    (fun q hq => (h.isSteadyAt (h.backMap_notMem hq)).comp hφ₁)
    fun q hq => (h.isBoundedAt _ (h.backMap_notMem hq)).comp hφ₁
  obtain ⟨φ₃, hφ₃, E, hE⟩ := PathSequence.exists_forall_tendstoAt (P := (P.comp hφ₁).comp hφ₂)
    (isOpen_lt (f := fun q : ℂ × ℂ => ‖q.2‖) (by fun_prop) continuous_const)
    (fun q hq => ((h.isBoxAt_tubeMap hq).comp hφ₁).comp hφ₂)
    (fun q hq => ((h.isSteadyAt (h.tubeMap_notMem hq)).comp hφ₁).comp hφ₂)
    fun q hq => ((h.isBoundedAt _ (h.tubeMap_notMem hq)).comp hφ₁).comp hφ₂
  have h₄ := hφ₂.comp hφ₃
  exact ⟨φ₁ ∘ φ₂ ∘ φ₃, hφ₁.comp h₄, N, B, E,
    fun q hq h1 => (hN q ⟨hq, h1⟩).comp (hφ₁.comp h₄) h₄ .rfl,
    fun q hq => (hB q hq).comp h₄ hφ₃ .rfl, hE⟩

end IsFieldSequence

end SeibergWitten.HeegaardPlug
