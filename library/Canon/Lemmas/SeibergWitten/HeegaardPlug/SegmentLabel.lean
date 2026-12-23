/-
Stationary solutions for a path of exact fields are near generators.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SegmentCurrent
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StationaryLabel

/-!
# Stationary solutions for a path of fields

The fields of a path are equal to the field of a plug off a closed set. For large perturbations
along these fields the stationary solutions of bounded energy are near the generators of the Floer
complex of the Heegaard diagram, with one bound for all fields of the path.

## Main results

* `SeibergWitten.HeegaardPlug.IsMildPath.exists_hasMultiplicities`: limits of solutions.
* `SeibergWitten.HeegaardPlug.PlugField.exists_hasLabel_of_isMildPath`
-/

open Complex EmbeddedContact Filter HeegaardFloer Manifold MeasureTheory Set SymmetricProductSpace
open Topology
open FurtherProofs.MonopoleKnot (IsSmoothFunctionFamily)
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L E μ ε δ : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {n : M → Fin 3 → ℝ}

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Vacua for structures that agree over an open set. -/
private theorem isVacuumAt_of_isSameOn {e e' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
    {u u' : (x : M) → TangentSpace (𝓡 3) x} {v v' : M → Fin 3 → ℝ} {U : Set M}
    (h : IsSameOn he he' u u' v v' U) {x : MonopoleFloer.Field M} {y : M} (hy : y ∈ U)
    (hx : IsVacuumAt he u v x y) : IsVacuumAt he' u' v' x y := by
  have hU := h.isOpen.mem_nhds hy
  refine ⟨hx.isSmoothField, ?_, ?_⟩
  · filter_upwards [hx.spinorVector_eq, hU] with z hz hzU
    rw [← h.direction_eq z hzU, hz, h.field_eq z hzU]
  · filter_upwards [hx.dirac_eq_zero, hU] with z hz hzU
    rw [← h.dirac_eq hzU, ← hz]
    simp only [h.frameDeriv_eq hzU _ fun _ _ => rfl]

namespace PlugField.IsVariant

variable {G G' : ExactField o} {E' μ' : ℝ} (h : F.IsVariant A G E μ) (h' : F.IsVariant A G' E' μ')

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [RiemannSurface S] in
include h in
/-- A variant agrees with the field of the plug off the closed set. -/
theorem isSameOn (hn1 : ∀ x, n x ⬝ᵥ n x = 1) : IsSameOn G.isFrame F.isFrame
    (fun y => G.vector (n y) y) (fun y => F.vector (n y) y) G.field F.field Aᶜ where
  isOpen := h.isClosed.isOpen_compl
  frame_eq y hy k := h.frame_eq y hy k
  direction_eq y _ := by rw [ExactField.direction_eq hn1, ExactField.direction_eq hn1]
  field_eq y hy := h.field_eq hy

include h h'

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [RiemannSurface S] in
/-- Two variants agree off the closed set. -/
theorem isSameOn_of_isVariant (hn1 : ∀ x, n x ⬝ᵥ n x = 1) : IsSameOn G.isFrame G'.isFrame
    (fun y => G.vector (n y) y) (fun y => G'.vector (n y) y) G.field G'.field Aᶜ where
  isOpen := h.isClosed.isOpen_compl
  frame_eq y hy k := (h.frame_eq y hy k).trans (h'.frame_eq y hy k).symm
  direction_eq y _ := by rw [ExactField.direction_eq hn1, ExactField.direction_eq hn1]
  field_eq y hy := (h.field_eq hy).trans (h'.field_eq hy).symm

variable (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ x, n x ⬝ᵥ n x = 1)
  {W W' : M → Fin 3 → ℝ} {τ τ' : M → Fin 3 → Fin 3 → ℝ}
  (hW : IsVacuumData G.isFrame (fun x => G.vector (n x) x) G.field W τ)
  (hW' : IsVacuumData G'.isFrame (fun x => G'.vector (n x) x) G'.field W' τ')

include hn hn1 hW hW'

omit [MeasurableSpace M] [BorelSpace M] [RiemannSurface S] in
/-- Off the closed set the vacua do not depend on the field. -/
theorem vacuum_eq {y : M} (hy : y ∈ Aᶜ) : W y = W' y := by
  have hdir := ExactField.direction_eq (G := G) hn1
  have hy0 : G.field y ≠ 0 := fun h0 => by
    have h1 := F.dotProduct_self y fun h1 => hy (h.handles_subset h1)
    rw [← h.field_eq hy, h0] at h1
    simp at h1
  obtain ⟨_, _, _, h1⟩ := exists_isVacuumData (W := ℝ) (he := fun _ => G.isFrame)
    (u := fun _ y => G.vector (n y) y) (isFrameFamily_const G.isFrame)
    (by simpa only [hdir] using isSmoothFunctionFamily_const hn) (fun _ y => by rw [hdir, hn1])
    (isSmoothFunctionFamily_const G.contMDiff) fun _ => G.codifferential_eq_zero
  obtain ⟨x, hx⟩ := (h1 0 y hy0).1
  have hs := h.isSameOn_of_isVariant h' hn1
  rw [← hW.starCurvature_eq hy0 hx, ← hW'.starCurvature_eq (hs.field_eq y hy ▸ hy0)
    (isVacuumAt_of_isSameOn hs hy hx)]
  exact funext (hs.starCurvature_eq hy _)

omit [RiemannSurface S] in
/-- Off the closed set the energies do not depend on the field. -/
theorem energy_eq {η : M → Fin 3 → ℝ} (hη : tsupport η ⊆ Aᶜ) (x : MonopoleFloer.Field M) :
    VortexLine.energy G.isFrame (fun y => G.vector (n y) y) η W x =
      VortexLine.energy G'.isFrame (fun y => G'.vector (n y) y) η W' x := by
  have hs := h.isSameOn_of_isVariant h' hn1
  have h1 {ν : MeasureTheory.Measure M} {f : M → Fin 3 → ℝ} :
      ∫ y, η y ⬝ᵥ f y ∂ν = ∫ y in Aᶜ, η y ⬝ᵥ f y ∂ν :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hy (hη h), zero_dotProduct]).symm
  rw [VortexLine.energy, VortexLine.energy, h1 (ν := frameVolume G.frame),
    h1 (ν := frameVolume G'.frame), hs.restrict_eq subset_rfl]
  refine congrArg _ (setIntegral_congr_fun hs.isOpen.measurableSet fun y hy => ?_)
  simp only [h.vacuum_eq h' hn hn1 hW hW' hy]
  exact congrArg (fun v => η y ⬝ᵥ (W' y - v)) (funext (hs.starCurvature_eq hy _))

end PlugField.IsVariant

namespace IsMildPath

variable {G : ℝ → ExactField o} (hG : IsMildPath G)
  (h : ∀ s ∈ Icc (0 : ℝ) 1, F.IsVariant A (G s) E μ) (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n)
  (hn1 : ∀ x, n x ⬝ᵥ n x = 1) {W : ℝ → M → Fin 3 → ℝ} {τ : ℝ → M → Fin 3 → Fin 3 → ℝ}
  (hW : ∀ s, IsVacuumData (G s).isFrame (fun x => (G s).vector (n x) x) (G s).field (W s) (τ s))

include hG h hn hn1 hW

variable {s r : ℕ → ℝ} (hs : ∀ i, s i ∈ Icc (0 : ℝ) 1) (hr : ∀ i : ℕ, i + 1 ≤ r i)
  {x : ℕ → MonopoleFloer.Field M}
  (hx : ∀ i, IsPath (G (s i)).isFrame (fun y => (G (s i)).vector (n y) y) (G (s i)).field 0 (r i)
      fun _ => x i)
  {C : ℝ} (hC : ∀ i, VortexLine.energy (G (s i)).isFrame (fun y => (G (s i)).vector (n y) y)
      (fun y k => (G (s i)).form y fun _ => (G (s i)).frame k y) (W (s i)) (x i) ≤ C)

include hs hr hx hC

omit [RiemannSurface S] in
/-- Off the closed set the solutions solve the equations for one field. -/
theorem exists_isStationaryOn {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) : ∃ P : PathSequence o,
    P.direction = n ∧ P.IsStationaryOn (G s₀) Aᶜ x := by
  have hdir := ExactField.direction_eq (G := G s₀) hn1
  have hO (i : ℕ) := (h _ (hs i)).isSameOn_of_isVariant (h s₀ hs₀) hn1
  choose σ hσ using fun i => LargeField.exists_isWindingForm (he := (G s₀).isFrame)
    (u := fun x => (G s₀).vector (n x) x) (v := (G s₀).field) (hdir.symm ▸ hn)
    (fun y => by rw [hdir, hn1]) (G s₀).contMDiff (hx i).smooth
  let P : PathSequence o :=
    { field := fun _ => G s₀
      direction := n
      strength := r
      path := fun i _ => x i
      form := σ
      contMDiff_direction := hn
      direction_self := hn1
      tendsto_strength := tendsto_atTop_mono (fun i => (lt_add_one (i : ℝ)).le.trans (hr i))
        tendsto_natCast_atTop_atTop
      isWindingForm := hσ }
  refine ⟨P, rfl, (hO 0).isOpen, fun _ => rfl, fun _ => rfl, fun i t y hy =>
    (hO i).isPathAt hy ((hx i).isPathAt t y), ?_, ?_⟩
  · obtain ⟨R, hR⟩ := hG.exists_norm_sq_spinor_le hn hn1 one_pos
    filter_upwards [P.tendsto_strength.eventually_ge_atTop R] with i hi y hy
    rw [← (hO i).field_eq y hy]
    exact hR _ (hs i) _ hi _ (hx i) y
  · obtain ⟨C', hC'⟩ := hG.exists_integral_le hn hn1 hW C
    refine ⟨C', fun i => ?_⟩
    have h1 := hC' _ (hs i) _ ((le_add_of_nonneg_left i.cast_nonneg).trans (hr i)) _ (hx i) (hC i)
    rw [← (hO i).restrict_eq subset_rfl]
    refine le_trans (le_of_eq_of_le (setIntegral_congr_fun (hO i).isOpen.measurableSet
      fun y hy => ?_) (setIntegral_le_integral ?_ (.of_forall fun y => ?_))) h1
    · simp only [P, (hO i).field_eq y hy]
    · have h2 := (isPath_const_iff.1 (hx i)).1.2.continuous
      refine MonopoleFloer.integrable_frameVolume (G (s i)).isFrame (continuous_const.mul
        ((continuous_pi fun k => ?_).sub (G (s i)).contMDiff.continuous).norm)
      unfold spinorVector
      exact (continuous_const.mul h2).inner (h2.mul (imQCLM.continuous.comp hn.continuous))
    · exact mul_nonneg ((add_nonneg i.cast_nonneg zero_le_one).trans (hr i)) (norm_nonneg _)

/-- **Limits of stationary solutions** of bounded energy for the fields of a path: a subsequence
has the multiplicities of a current, and its energies tend to those of the current. -/
theorem exists_hasMultiplicities [CompactSpace S] : ∃ s₀ ∈ Icc (0 : ℝ) 1,
    ∃ (P : PathSequence o) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (fun i => s (φ i)) atTop (𝓝 s₀) ∧
      P.direction = n ∧ ∃ N B K Λ, P.HasMultiplicities F (G s₀) Aᶜ (fun i => x (φ i)) N B K Λ ∧
      ∀ η : ℝ → M → Fin 3 → ℝ, IsSmoothFunctionFamily η → Tendsto (fun i =>
        VortexLine.energy (G (s (φ i))).isFrame (fun y => (G (s (φ i))).vector (n y) y)
          (η (s (φ i))) (W (s (φ i))) (x (φ i))) (hyperfilter ℕ) (𝓝 (Λ (η s₀))) := by
  obtain ⟨s₀, hs₀, ψ, hψ, hψs⟩ := isCompact_Icc.tendsto_subseq hs
  have hψi (i : ℕ) : i + 1 ≤ r (ψ i) :=
    (add_le_add_left (Nat.cast_le.2 (hψ.id_le i)) 1).trans (hr (ψ i))
  have hrt : Tendsto r atTop atTop := tendsto_atTop_mono
    (fun i : ℕ => (lt_add_one (i : ℝ)).le.trans (hr i)) tendsto_natCast_atTop_atTop
  obtain ⟨P, rfl, hP⟩ := hG.exists_isStationaryOn h hn hn1 hW (fun i => hs (ψ i)) hψi
    (fun i => hx (ψ i)) (fun i => hC (ψ i)) hs₀
  obtain ⟨φ, hφ, N, B, K, hL, hN, hB⟩ :=
    (h s₀ hs₀).exists_hasScreenLimit_of_isStationaryOn hP
  obtain ⟨Λ, hΛ, hΛt⟩ := hG.exists_isCurrent hn hn1 hW (fun s hs => (h s hs).isSimpleZero_lower)
    (fun s hs => (h s hs).isSimpleZero_upper) (h s₀ hs₀).injective_zero
    (fun s hs => (h s hs).eq_of_field_eq_zero) (fun i => hs (ψ (φ i)))
    ((hψs.comp hφ.tendsto_atTop).mono_left Nat.hyperfilter_le_atTop)
    ((hrt.comp (hψ.comp hφ).tendsto_atTop).mono_left Nat.hyperfilter_le_atTop)
    (fun i => hx (ψ (φ i))) (fun i => hC (ψ (φ i)))
  exact ⟨s₀, hs₀, P.comp hφ, ψ ∘ φ, hψ.comp hφ, hψs.comp hφ.tendsto_atTop, rfl, N, B, K, Λ,
    (h s₀ hs₀).hasMultiplicities (hP.comp hφ) (fun z hz hzA =>
      disjoint_left.1 (h s₀ hs₀).disjoint hzA hz) (hW s₀) hL hN hB Nat.hyperfilter_le_atTop hΛ
        fun η hη hηA => (hΛt (fun _ => η) (isSmoothFunctionFamily_const hη)).congr fun i =>
          (h _ (hs _)).energy_eq (h s₀ hs₀) hn hn1 (hW _) (hW s₀) hηA _, hΛt⟩

end IsMildPath

/-- **Stationary solutions** for large perturbations are near generators, with one bound for all
fields of a path. -/
theorem PlugField.exists_hasLabel_of_isMildPath [CompactSpace S] (hD : IsPlugDiagram a b c T)
    {G : ℝ → ExactField o} (hG : IsMildPath G)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, F.IsVariant A (G s) E μ) (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n)
    (hn1 : ∀ x, n x ⬝ᵥ n x = 1) {W : ℝ → M → Fin 3 → ℝ} {τ : ℝ → M → Fin 3 → Fin 3 → ℝ}
    (hW : ∀ s, IsVacuumData (G s).isFrame (fun x => (G s).vector (n x) x) (G s).field (W s) (τ s))
    (hε : F.IsFine ε) (hδ : 0 < δ) : ∃ R, ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ≥ R, ∀ x,
      IsPath (G s).isFrame (fun y => (G s).vector (n y) y) (G s).field 0 r (fun _ => x) →
      VortexLine.energy (G s).isFrame (fun y => (G s).vector (n y) y)
        (fun y k => (G s).form y fun _ => (G s).frame k y) (W s) x ≤ E →
      ∃ y ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j), ∃ k : ℕ,
        |VortexLine.energy (G s).isFrame (fun y => (G s).vector (n y) y)
          (fun y k => (G s).form y fun _ => (G s).frame k y) (W s) x - (F.action y + k)| ≤
            g * μ + δ ∧ F.HasLabel n ε y k x := by
  by_contra! h0
  choose s hs r hr x hx hE hxy using fun i : ℕ => h0 (i + 1)
  obtain ⟨s₀, hs₀, P, φ, -, -, rfl, N, B, K, Λ, hm, hΛ⟩ :=
    hG.exists_hasMultiplicities h hn hn1 hW hs hr hx hE
  replace hΛ := hΛ _ hG.isSmoothFunctionFamily_form
  obtain ⟨y, hy, k, -, -, h1, h2⟩ := hm.exists_hasLabel hD (h s₀ hs₀)
    (le_of_tendsto hΛ (.of_forall fun i => hE (φ i)))
  obtain ⟨i, h3, h4⟩ := (((hΛ.sub_const (F.action y + k)).abs.eventually_lt_const
    (h1.trans_lt (lt_add_of_pos_right _ hδ))).and (Nat.hyperfilter_le_atTop (h2 ε hε))).exists
  exact hxy (φ i) y hy k h3.le h4

end SeibergWitten.HeegaardPlug
