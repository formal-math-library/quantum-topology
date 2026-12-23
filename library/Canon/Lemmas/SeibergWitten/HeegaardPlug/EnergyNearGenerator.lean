/-
The energies of the solutions near the generators of a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GeneratorMass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ScreenEnergy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SegmentLabel
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SegmentLevels
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillLabel

/-!
# The energies near the generators

For thin handles the stationary solutions near a generator of the Floer complex of a Heegaard
diagram have the label of this generator, and their energies are bounded, for all fields of a path
and all large perturbations.

## Main results

* `SeibergWitten.HeegaardPlug.IsMildSegment.exists_forall_isMotion`: the fields of a segment.
* `SeibergWitten.HeegaardPlug.exists_forall_energy_le_of_hasLabel`: the energies.
* `SeibergWitten.HeegaardPlug.exists_forall_energy_le_of_mem_labelSet`: the same for the monopoles
  near the generators.
-/

open Filter HeegaardFloer Manifold MonopoleFloer Set SymmetricProductSpace Topology
open FurtherProofs.MonopoleKnot (DataPath IsSmoothFunctionFamily IsStationary)
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **The fields of a segment** rest, and their derivatives have a common bound. -/
theorem IsMildSegment.exists_forall_isMotion {M S : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M]
    [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
    {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)}
    {F : PlugField o ι a b c thin T L} {A : Set M} {μ : ℝ} {G : ℝ → ExactField o}
    (hG : IsMildSegment G) (hv : ∀ t ∈ Icc (0 : ℝ) 1, F.IsVariant A (G t) L μ) :
    ∃ κ, ∀ t ∈ Icc (0 : ℝ) 1,
      F.IsMotion A (fun k x => -(G 0).frame k x) κ fun _ => (G t).field := by
  have hf := FurtherProofs.PropertyP.isLocalFrameOn_neg_fun (G 0).isFrame
  obtain ⟨C₀, h0, hC₀⟩ := MovingPath.exists_derivSize_const_le hf (G 0).contMDiff 2
  obtain ⟨C₁, h1, hC₁⟩ := MovingPath.exists_derivSize_const_le hf (G 1).contMDiff 2
  have hs (v : M → Fin 3 → ℝ) (h : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) :
      IsSmoothFunctionFamily fun _ : ℝ => v := h.comp contMDiff_snd
  refine ⟨C₀ + C₁, fun t ht => ⟨hs _ (G t).contMDiff, ⟨0, fun _ => rfl⟩, fun s x => ?_,
    fun k x hx => ?_, fun s x hx => (hv t ht).field_eq hx⟩⟩
  · have h2 (i : ℝ) (hi : i ∈ Icc (0 : ℝ) 1) {v : M → Fin 3 → ℝ} {C : ℝ} (hC : 0 ≤ C)
        (h : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
        (hv : MovingPath.derivSize (fun k x => -(G 0).frame k x) 2 (fun _ => v) s x ≤ C) :
        MovingPath.derivSize (fun k x => -(G 0).frame k x) 2 (fun _ y => i • v y) s x ≤ C := by
      refine (MovingPath.derivSize_clm_le hf (i • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) 2 (hs v h)
        s x).trans ?_
      refine (mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans (mul_le_of_le_one_left hC ?_)
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
      change ‖i • w‖ ≤ 1 * ‖w‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hi.1]
      exact mul_le_mul_of_nonneg_right hi.2 (norm_nonneg w)
    rw [show (fun _ : ℝ => (G t).field) = fun _ y => (1 - t) • (G 0).field y + t • (G 1).field y
      from funext fun _ => funext (ExactField.field_eq_of_segment hG.frame_eq hG.form_eq t)]
    have h3 (i : ℝ) (j : ℝ) : IsSmoothFunctionFamily fun (_ : ℝ) y => i • (G j).field y :=
      hs _ ((i • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp (G j).contMDiff)
    refine (MovingPath.derivSize_add_le hf 2 (h3 (1 - t) 0) (h3 t 1) s x).trans (add_le_add ?_ ?_)
    · exact h2 _ ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩ h0 (G 0).contMDiff (hC₀ s x)
    · exact h2 t ht h1 (G 1).contMDiff (hC₁ s x)
  · rw [(hv 0 (left_mem_Icc.2 zero_le_one)).frame_eq x hx]

/-- **The solutions near the generators** have a label and a bounded energy, for all fields of a
path. -/
theorem exists_forall_energy_le_of_hasLabel {M S : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M]
    [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] [ConnectedSpace S]
    [MeasurableSpace M] [BorelSpace M] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
    {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : ℕ → Set (S × ℝ)}
    {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} (hD : IsPlugDiagram a b c T)
    (hF : IsThinning F) (hA : IsShrinking F A) {m : M → Fin 3 → ℝ}
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ z, m z ⬝ᵥ m z = 1) :
    ∃ ε₁ > 0, ∀ ε < ε₁, (F 0).IsFine ε → ∀ᶠ n in atTop, ∀ G : ℝ → ExactField o, IsMildPath G →
      ∀ μ : ℝ, (∀ s ∈ Icc (0 : ℝ) 1, (F n).IsVariant (A n) (G s) L μ) →
      ∀ (W : ℝ → M → Fin 3 → ℝ) (τ : ℝ → M → Fin 3 → Fin 3 → ℝ),
      (∀ s, IsVacuumData (G s).isFrame (fun z => (G s).vector (m z) z) (G s).field (W s) (τ s)) →
        ∃ C : ℝ, ∀ᶠ r in atTop, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x,
          IsPath (G s).isFrame (fun z => (G s).vector (m z) z) (G s).field 0 r (fun _ => x) →
          ∀ y ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j)), ∀ k : ℕ, k < T →
            ∀ x', IsSmoothField x' → (F n).HasLabel m ε y k x' → (∀ z, ‖x.2 z - x'.2 z‖ ≤ 1 / 16) →
              (F n).HasLabel m ε y k x ∧
                VortexLine.energy (G s).isFrame (fun z => (G s).vector (m z) z)
                  (fun z k => (G s).form z fun _ => (G s).frame k z) (W s) x ≤ C := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_forall_hasLabel_of_isPathAt hD hF hA hm hm1
  refine ⟨ε₁, hε₁, fun ε hε hfine => ?_⟩
  have hT : 0 < ⌈T⌉₊ := Nat.lt_ceil.2 (by push_cast; linarith [hD.lt])
  obtain ⟨C₀, h2⟩ := exists_integral_screen_le_of_hasLabel hD hF hA hm hm1 hfine
    (Nat.lt_ceil.1 (Nat.sub_one_lt hT.ne'))
  filter_upwards [h1 ε hε hfine, h2] with n h1 h2 G hG μ hv W τ hW
  obtain ⟨C, R, hC⟩ := PlugField.exists_energy_le_of_integral_le hD hG hv hm hm1 hW C₀
  obtain ⟨R', hR'⟩ := hG.exists_norm_sq_spinor_le hm hm1 one_pos
  refine ⟨C, ?_⟩
  filter_upwards [h1, h2, eventually_ge_atTop R, eventually_ge_atTop R'] with r h1 h2 hr hr' s hs x
    hx y hy k hk x' hx' hl hxx'
  have h3 (z : M) (hz : z ∉ A n) : ‖x.2 z‖ ≤ 2 := by
    have h4 := hR' s hs r hr' x hx z
    rw [(hv s hs).field_eq hz, (F n).dotProduct_self z fun h => hz ((hv s hs).handles_subset h),
      Real.sqrt_one] at h4
    nlinarith [norm_nonneg (x.2 z)]
  have hl := h1 x (isPath_const_iff.1 hx).1 (fun t z hz =>
    ⟨((hv s hs).isSameOn hm1).isPathAt hz (hx.isPathAt t z), h3 z hz⟩) y hy k hk x' hx' hl hxx'
  refine ⟨hl, hC s hs r hr _ hx ?_⟩
  rw [hF.screen_eq]
  exact h2 (G s) (fun z hz => ⟨fun k => (hv s hs).frame_eq z hz k, (hv s hs).field_eq hz⟩) x hx h3 y
    hy k (Nat.le_sub_one_of_lt (Nat.lt_ceil.2 hk)) hl

/-- **The monopoles near the generators** have a label and a bounded energy, for all fields of a
path. -/
theorem exists_forall_energy_le_of_mem_labelSet {M : Type} {S : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M]
    [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] [ConnectedSpace S]
    [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M}
    {ι : S → M} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}
    {thin : ℕ → Set (S × ℝ)} {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}
    (hD : IsPlugDiagram a b c T) (hF : IsThinning F) (hA : IsShrinking F A) {m : M → Fin 3 → ℝ}
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ z, m z ⬝ᵥ m z = 1) :
    ∃ ε₁ > 0, ∀ ε < ε₁, (F 0).IsFine ε → ∀ᶠ n in atTop, ∀ G : ℝ → ExactField o, IsMildPath G →
      ∀ μ : ℝ, (∀ s ∈ Icc (0 : ℝ) 1, (F n).IsVariant (A n) (G s) L μ) →
      ∀ (W : ℝ → M → Fin 3 → ℝ) (τ : ℝ → M → Fin 3 → Fin 3 → ℝ),
      (∀ s, IsVacuumData (G s).isFrame (fun z => (G s).vector (m z) z) (G s).field (W s) (τ s)) →
        ∃ C : ℝ, ∀ᶠ r in atTop, ∀ s ∈ Icc (0 : ℝ) 1, ∀ (P : DataPath M) t,
          P.frame t = (fun k x => -(G s).frame k x) → P.direction = m → ∀ x,
          IsStationary (P.datum t).isLocalFrameOn (P.datum t).field
            (fun _ => (r • (G s).field, 0)) x →
          ∀ y ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j)), ∀ k : ℕ, k < T →
            x ∈ (F n).labelSet m ε r y k → (F n).HasLabel m ε y k (-x.1, (√r)⁻¹ • x.2) ∧
              VortexLine.energy (G s).isFrame (fun z => (G s).vector (m z) z)
                (fun z k => (G s).form z fun _ => (G s).frame k z) (W s)
                  (-x.1, (√r)⁻¹ • x.2) ≤ C := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_forall_energy_le_of_hasLabel hD hF hA hm hm1
  refine ⟨ε₁, hε₁, fun ε hε hfine => ?_⟩
  filter_upwards [h1 ε hε hfine] with n h1 G hG μ hv W τ hW
  obtain ⟨C, hC⟩ := h1 G hG μ hv W τ hW
  refine ⟨C, ?_⟩
  filter_upwards [hC, eventually_gt_atTop 0] with r hC hr
  rintro s hs P t hP rfl (x : MonopoleFloer.Field M) hx y hy k hk ⟨x', hx', hl, hxx'⟩
  exact hC s hs _ (ExactField.isPath_of_isStationary (P.isLocalFrameOn t) hP hr hx) y hy k hk x' hx'
    hl fun z => (hxx' z).le.trans (by norm_num)

end SeibergWitten.HeegaardPlug
