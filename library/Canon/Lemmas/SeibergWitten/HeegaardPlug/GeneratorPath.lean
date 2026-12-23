/-
Monopoles near the generators of a plug along a path of metrics and fields.
-/
import Canon.Lemmas.MonopoleFloer.Levels.MonopolePath
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Labelling
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MildSegment
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillLabel

/-!
# Paths of monopoles near a generator

We look at a path of metrics and exact fields that are equal to those of a plug with thin handles
off small sets. If there is one monopole near a generator of the Floer complex of the Heegaard
diagram at the beginning, and all monopoles near it are nondegenerate, then there is one at each
time.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.IsThin.gaugeField_mem_labelSet`: gauge transformations.
* `SeibergWitten.HeegaardPlug.exists_forall_mem_labelSet_of_isStationary`: limits.
* `SeibergWitten.HeegaardPlug.exists_forall_exists_monopole_path`
-/

open Filter HeegaardFloer Manifold MonopoleFloer Set SymmetricProductSpace Topology
open FurtherProofs.MonopoleKnot (DataPath IsStationary)
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Label

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [TopologicalSpace S] [ChartedSpace ℂ S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L ε r : ℝ}
  {F : PlugField o ι a b c thin T L} {d : M → Fin 3 → ℝ} {y : SymmetricProductSpace S g} {k : ℕ}
  {x : MonopoleFloer.Field M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
include he

/-- **Gauge transforms** of a pair near a generator are near this generator. -/
theorem PlugField.IsThin.gaugeField_mem_labelSet (hF : F.IsThin) (hε : F.IsFine ε)
    (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
    (hy : y ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) {γ : M → ℂ}
    (hγ : γ ∈ gaugeGroup M) (hx : IsSmoothField x) (hxy : x ∈ F.labelSet d ε r y k) :
    gaugeField he (fun x => ∑ k, d x k • e k x) γ x ∈ F.labelSet d ε r y k :=
  (hF.gaugeField_mem_gradedSet (A := ∅) (E := fun _ _ => 0) (k := fun _ => 0) (J := Unit)
    (y := fun _ => y) (c₀ := F.action y + k) (l := ⟨((), k), 0⟩) hd1 hd disjoint_bot_left
    (fun _ _ => disjoint_bot_left) (fun _ _ _ _ _ _ _ _ => rfl) he (fun _ => hy) hε hγ hx
    ⟨le_rfl, hxy, rfl⟩).2.1

/-- **Pairs near a pair near a generator** are near this generator. -/
theorem PlugField.exists_forall_mem_labelSet_of_lt [ConnectedSpace M] [MeasurableSpace M]
    [BorelSpace M] (hx : IsSmoothField x) (hxy : x ∈ F.labelSet d ε r y k) :
    ∃ j, ∃ δ > 0, ∀ z, IsSmoothField z → fieldNorm e j (z - x) < δ → z ∈ F.labelSet d ε r y k := by
  obtain ⟨x', hx', hl, h⟩ := hxy
  obtain ⟨C, hC, hC'⟩ := FurtherProofs.MonopoleKnot.exists_norm_le_fieldNorm he
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (f := fun z => ‖(√r)⁻¹ • x.2 z - x'.2 z‖)
    ((hx.2.continuous.const_smul (√r)⁻¹).sub hx'.2.continuous).norm.continuousOn
  set η := 1 / 32 - ‖(√r)⁻¹ • x.2 p - x'.2 p‖ with hη
  have hη0 : 0 < η := sub_pos.2 (h p)
  refine ⟨2, η / ((√r)⁻¹ * C + 1), by positivity, fun z hz hzx => ⟨x', hx', hl, fun q => ?_⟩⟩
  have h1 := (hC' (z - x) ⟨hz.1.sub hx.1, hz.2.sub hx.2⟩ q).2
  have h2 : (√r)⁻¹ • z.2 q - x'.2 q = (√r)⁻¹ • (z - x).2 q + ((√r)⁻¹ • x.2 q - x'.2 q) := by
    show _ = (√r)⁻¹ • (z.2 q - x.2 q) + _
    module
  have h3 : ‖(√r)⁻¹ • (z - x).2 q‖ < η := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_lt ?_
    have h4 := (lt_div_iff₀ (by positivity)).1 hzx
    have h5 : 0 ≤ fieldNorm e 2 (z - x) := Real.sqrt_nonneg _
    nlinarith
  rw [h2]
  refine (norm_add_le _ _).trans_lt ((add_lt_add_of_lt_of_le h3 (hp (mem_univ q))).trans_eq ?_)
  rw [hη]
  ring

end Label

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] {S : Type*}
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] [ConnectedSpace S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}

/-- **Limits of pairs near a generator** are near this generator, if they are stationary for one of
the metrics and fields of a path. -/
theorem exists_forall_mem_labelSet_of_isStationary (hD : IsPlugDiagram a b c T) (hF : IsThinning F)
    (hA : IsShrinking F A) {m : M → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m)
    (hm1 : ∀ z, m z ⬝ᵥ m z = 1) : ∃ ε₁ > 0, ∀ ε < ε₁, (F 0).IsFine ε → ∀ᶠ n in atTop,
      ∀ G : ℝ → ExactField o, IsMildPath G → ∀ μ : ℝ,
      (∀ s ∈ Icc (0 : ℝ) 1, (F n).IsVariant (A n) (G s) L μ) → ∀ᶠ r : ℝ in atTop,
      ∀ P : DataPath M, (∀ s, P.frame s = fun k x => -(G s).frame k x) → P.direction = m →
      (∀ s ∈ Icc (0 : ℝ) 1, P.form s = r • (G s).field) →
      ∀ y ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j)), ∀ k : ℕ, k < T →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, IsStationary (P.isLocalFrameOn s) (P.datum s).field
        (P.datum s).perturbation x → (∀ j, ∀ ρ > 0, ∃ w ∈ (F n).labelSet m ε r y k,
          IsSmoothField w ∧ fieldNorm (P.datum 0).frame j (w - x) < ρ) →
            x ∈ (F n).labelSet m ε r y k := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  obtain ⟨ε₁, hε₁, h1⟩ := exists_forall_hasLabel_of_isPathAt hD hF hA hm hm1
  refine ⟨ε₁, hε₁, fun ε hε hfine => ?_⟩
  filter_upwards [h1 ε hε hfine] with n h1 G hG μ hv
  have hfF (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (x) (hx : x ∉ A n) : (G s).field x = (F n).field x :=
    (hv s hs).field_eq hx
  filter_upwards [h1, eventually_gt_atTop 0, (F n).eventually_forall_norm_spinor_le
    ((hA.handles_subset _).trans interior_subset) hm hm1 hG.isFrameFamily
      hG.isSmoothFunctionFamily_field isCompact_Icc hfF] with r h1 hr h2 P hPf hPm hPr y hy k hk s
        hs x hx hlim
  subst hPm
  have h3 (f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
      (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
      (h : f = fun k x => -(G s).frame k x) (hx : IsStationary hf
        (fun x => ∑ k, P.direction x k • f k x) (fun _ => (r • (G s).field, 0)) x) :
      (F n).IsPathOff (A n) P.direction 0 r fun _ => (-x.1, (√r)⁻¹ • x.2) := by
    subst h
    exact PlugField.isPathOff_of_isStationary (hA.isClosed _) hm1 hf
      (fun k x hx => congrArg Neg.neg ((hv s hs).frame_eq x hx k)) (hfF s hs) hr hx
        (h2 s hs hf _ (isFlowOn_const hx) 0)
  have h4 := h3 _ (P.isLocalFrameOn s) (hPf s) (by rw [← hPr s hs]; exact hx)
  obtain ⟨C, hC, hC'⟩ :=
    FurtherProofs.MonopoleKnot.exists_norm_le_fieldNorm (P.isLocalFrameOn 0)
  obtain ⟨w, ⟨x', hx's, hx'l, hwx'⟩, hws, hwx⟩ := hlim 2 (√r / (32 * (C + 1))) (by positivity)
  have hxs : IsSmoothField (-x.1, (√r)⁻¹ • x.2) :=
    FurtherProofs.MonopoleKnot.isSmoothField_slice h4.1 0
  refine ⟨_, hxs, h1 _ hxs h4.2.1 y hy k hk x' hx's hx'l fun q => ?_, by simp⟩
  have h5 : ‖(√r)⁻¹ • (w - x).2 q‖ ≤ 1 / 32 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
    refine (hC' (w - x) ⟨hws.1.sub hx.smooth.1, hws.2.sub hx.smooth.2⟩ q).2.trans
      ((mul_le_mul_of_nonneg_left hwx.le hC).trans ?_)
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [Real.sqrt_nonneg r]
  have h6 : (√r)⁻¹ • x.2 q - x'.2 q =
      ((√r)⁻¹ • w.2 q - x'.2 q) - (√r)⁻¹ • (w - x).2 q := by
    show _ = _ - (√r)⁻¹ • (w.2 q - x.2 q)
    module
  exact (congrArg norm h6).trans_le ((norm_sub_le _ _).trans (by linarith [hwx' q]))

/-- **One monopole near a generator** at the beginning of a path of metrics and fields belongs to a
path of monopoles, if they are nondegenerate. At each time it is the only one near the generator. -/
theorem exists_forall_exists_monopole_path (hD : IsPlugDiagram a b c T) (hF : IsThinning F)
    (hA : IsShrinking F A) {m : M → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m)
    (hm1 : ∀ z, m z ⬝ᵥ m z = 1) : ∃ ε₁ > 0, ∀ ε < ε₁, (F 0).IsFine ε → ∀ᶠ n in atTop,
      ∀ G : ℝ → ExactField o, IsMildPath G → ∀ μ : ℝ,
      (∀ s ∈ Icc (0 : ℝ) 1, (F n).IsVariant (A n) (G s) L μ) → ∀ᶠ r : ℝ in atTop,
      ∀ P : DataPath M, (∀ s, P.frame s = fun k x => -(G s).frame k x) → P.direction = m →
      (∀ s ∈ Icc (0 : ℝ) 1, P.form s = r • (G s).field) →
      ∀ y ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j)), ∀ k : ℕ, k < T →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ (F n).labelSet m ε r y k, IsStationary (P.isLocalFrameOn s)
        (P.datum s).field (P.datum s).perturbation x → (P.datum s).IsNondegenerate x) →
      ∀ x₀ ∈ (F n).labelSet m ε r y k,
      IsStationary (P.isLocalFrameOn 0) (P.datum 0).field (P.datum 0).perturbation x₀ →
      (∀ x ∈ (F n).labelSet m ε r y k,
        IsStationary (P.isLocalFrameOn 0) (P.datum 0).field (P.datum 0).perturbation x →
          ∃ γ ∈ gaugeGroup M, gaugeField (P.isLocalFrameOn 0) (P.datum 0).field γ x₀ = x) →
      ∃ z : ℝ → MonopoleFloer.Field M, z 0 = x₀ ∧
        (∀ s ∈ Icc (0 : ℝ) 1, z s ∈ (F n).labelSet m ε r y k ∧ (P.datum s).IsNondegenerate (z s) ∧
          ∀ x ∈ (F n).labelSet m ε r y k, IsStationary (P.isLocalFrameOn s) (P.datum s).field
            (P.datum s).perturbation x → ∃ γ ∈ gaugeGroup M,
              gaugeField (P.isLocalFrameOn s) (P.datum s).field γ (z s) = x) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ k, Tendsto (fun t => fieldNorm (P.datum 0).frame k (z t - z s))
          (𝓝[Icc 0 1] s) (𝓝 0) := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_forall_mem_labelSet_of_isStationary hD hF hA hm hm1
  refine ⟨ε₁, hε₁, fun ε hε hfine => ?_⟩
  filter_upwards [h1 ε hε hfine, hF.eventually_isThin hD.lt] with n h1 hthin G hG μ hv
  filter_upwards [h1 G hG μ hv] with r h1 P hPf hPm hPr y hy k hk hnd x₀ hx₀ hx₀' hu
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  refine P.exists_monopole_path (fun x hx hxs => ?_) (fun s hs γ hγ x hx hxs => ?_)
    (h1 P hPf hPm hPr y hy k hk) hnd hx₀ hx₀' hu
  · exact PlugField.exists_forall_mem_labelSet_of_lt (P.isLocalFrameOn 0) hxs hx
  · subst hPm
    exact hthin.gaugeField_mem_labelSet (P.isLocalFrameOn s) ((hF.isFine_iff n).2 hfine) hm hm1 hy
      hγ hxs hx

end SeibergWitten.HeegaardPlug
