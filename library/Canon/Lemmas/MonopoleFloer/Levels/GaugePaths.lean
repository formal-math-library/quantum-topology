/-
Gauge transforms of a path of pairs, for gauge transformations that change continuously.
-/
import Canon.Lemmas.MonopoleFloer.Levels.GaugedMonopoles
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.PathFamilies
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.FieldDistance
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.BoundedGauge

/-!
# Gauge transformations that change continuously

Let pairs of one-forms and spinors on a three-manifold converge in all Sobolev norms, and let the
parameters of a smooth family of gauge transformations converge. Then the gauge transforms of the
pairs converge. So the gauge transforms of a path of monopoles form such a path, too.

## Main results

* `FurtherProofs.MonopoleKnot.tendsto_fieldNorm_gaugeField_family`
* `FurtherProofs.MonopoleKnot.DataPath.IsMonopolePath.gaugeField_family`
-/

open Complex Filter Manifold MonopoleFloer Set SeibergWitten
open scoped ContDiff Quaternion Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- **Gauge transforms converge** if the pairs and the gauge transformations do. -/
theorem tendsto_fieldNorm_gaugeField_family {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {g : Λ → Y → ℂ}
    (hg : ContMDiff (𝓘(ℝ, Λ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun p : Λ × Y => g p.1 p.2)
    (hg1 : ∀ p y, ‖g p y‖ = 1) {α : Type*} {l : Filter α} {c : α → Λ} {c₀ : Λ}
    (hc : Tendsto c l (𝓝 c₀)) {x : α → MonopoleFloer.Field Y} {x₀ : MonopoleFloer.Field Y}
    (hx : ∀ a, IsSmoothField (x a)) (hx₀ : IsSmoothField x₀) (k : ℕ)
    (h : Tendsto (fun a => fieldNorm e k (x a - x₀)) l (𝓝 0)) :
    Tendsto (fun a => fieldNorm e k (gaugeField he u (g (c a)) (x a) - gaugeField he u (g c₀) x₀)) l
      (𝓝 0) := by
  have hn := contMDiff_direction he u hu hu0
  have hgG (p : Λ) : g p ∈ gaugeGroup Y :=
    ⟨hg.comp (contMDiff_const.prodMk contMDiff_id), hg1 p⟩
  obtain ⟨G, hG⟩ : ∃ G, G = fun p => gaugeField he u (g p) x₀ := ⟨_, rfl⟩
  have hGs (p : Λ) : IsSmoothField (G p) := hG ▸ isSmoothField_gaugeField hn (hgG p) hx₀
  have hx₀' : ContMDiff (𝓘(ℝ, Λ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : Λ × Y => x₀.2 p.2 :=
    hx₀.2.comp contMDiff_snd
  have hGf : IsSmoothFamily G := by
    refine hG ▸ ⟨contMDiff_pi_space.2 fun k => ?_, ?_⟩
    · refine (((contMDiff_pi_space.1 hx₀.1 k).comp contMDiff_snd).sub
        ((contMDiff_const (c := (2 : ℝ))).mul (imCLM.contMDiff.comp (contMDiff_bilin
          (ContinuousLinearMap.mul ℝ ℂ) ((conjCLE : ℂ →L[ℝ] ℂ).contMDiff.comp hg)
            (contMDiff_frameDeriv_family he k hg))))).congr fun p => ?_
      simp only [gaugeField, Complex.inv_eq_conj (hg1 _ _)]
      rfl
    · refine (((reCLM.contMDiff.comp hg).smul hx₀').sub ((imCLM.contMDiff.comp hg).smul
        (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hx₀' (contMDiff_family_of_point
          (imQCLM.contMDiff.comp hn))))).congr fun p => ?_
      simp [gaugeField, spinorSMul, mul_sub, Quaternion.mul_coe_eq_smul, imQCLM_apply]
  obtain ⟨C, hC, hC'⟩ := exists_fieldNorm_turnField_le (he := he) hu hu0 k
    (max (fieldNorm e k x₀) (fieldNorm e k (G c₀) + 1))
  have h1 : ∀ᶠ a in l, fieldNorm e k (G (c a)) ≤ fieldNorm e k (G c₀) + 1 :=
    (((continuous_fieldNorm_family he hGf k).tendsto c₀).comp hc).eventually_le_const
      (lt_add_one _)
  have h2 : Tendsto (fun a => fieldNorm e k (G (c a) - G c₀)) l (𝓝 0) := by
    have h2 := ((continuous_fieldNorm_family he (z := fun p => G p - G c₀)
      ⟨hGf.1.sub ((hGs c₀).1.comp contMDiff_snd), hGf.2.sub ((hGs c₀).2.comp contMDiff_snd)⟩
        k).tendsto c₀).comp hc
    beta_reduce at h2
    rwa [sub_self, fieldNorm_zero_right] at h2
  have h3 := (h.const_mul C).add h2
  rw [mul_zero, add_zero] at h3
  refine squeeze_zero' (.of_forall fun a => Real.sqrt_nonneg _) (h1.mono fun a h1 => ?_) h3
  have h4 := gaugeField_add_smul (he := he) (u := u) (g := g (c a)) x₀ (x a - x₀) 1
  rw [one_smul, one_smul, add_sub_cancel] at h4
  have h5 := fieldNorm_sub_le he (isSmoothField_gaugeField hn (hgG (c a)) (hx a)) (hGs (c a))
    (hGs c₀) k
  subst hG
  refine h5.trans (add_le_add_left ?_ _)
  rw [h4, add_sub_cancel_left]
  exact hC' _ (hgG (c a)) x₀ hx₀ (le_max_left _ _) (h1.trans (le_max_right _ _)) _
    ⟨(hx a).1.sub hx₀.1, (hx a).2.sub hx₀.2⟩

/-- **Gauge transforms of a path of monopoles** by gauge transformations that change continuously
form a path of monopoles. -/
theorem DataPath.IsMonopolePath.gaugeField_family {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
    [ConnectedSpace Y] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : DataPath Y V}
    {τ : ℝ → V} {Z : Set (MonopoleFloer.Field Y)} {z : ℝ → MonopoleFloer.Field Y}
    (h : P.IsMonopolePath τ Z z) (hτ : ContinuousOn τ (Icc 0 1))
    (hZ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Z, IsSmoothField x → ∀ γ ∈ gaugeGroup Y,
      MonopoleFloer.gaugeField (P.isLocalFrameOn (τ t)) (P.datum (τ t)).field γ x ∈ Z)
    {g : Λ → Y → ℂ}
    (hg : ContMDiff (𝓘(ℝ, Λ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun p : Λ × Y => g p.1 p.2)
    (hg1 : ∀ p y, ‖g p y‖ = 1) {c : ℝ → Λ} (hc : ContinuousOn c (Icc 0 1)) :
    P.IsMonopolePath τ Z fun t =>
      MonopoleFloer.gaugeField (P.isLocalFrameOn (τ t)) (P.datum (τ t)).field (g (c t)) (z t) := by
  have hgG (p : Λ) : g p ∈ gaugeGroup Y :=
    ⟨hg.comp (contMDiff_const.prodMk contMDiff_id), hg1 p⟩
  have h0 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := (h.gaugeField hτ hZ (hgG (c t))).1 t ht
  refine ⟨h0, fun t ht k => ?_⟩
  borelize Y
  have hn := SeibergWitten.contMDiff_direction (P.isLocalFrameOn 0) (P.datum 0).field
    (P.datum 0).contMDiff_field (P.datum 0).field_ne_zero
  have h1 := (continuousOn_iff_continuous_domRestrict.1 hτ).tendsto ⟨t, ht⟩
  have hs (s : Icc (0 : ℝ) 1) : IsSmoothField (z s) := (h.1 s s.2).2.1.1.smooth
  have h2 (k : ℕ) : Tendsto (fun s : Icc (0 : ℝ) 1 => fieldNorm (P.frame (τ 0)) k (z s - z t))
      (𝓝 ⟨t, ht⟩) (𝓝 0) := by
    have h3 := h.2 t ht k
    rw [nhdsWithin_eq_map_subtype_coe ht, tendsto_map'_iff] at h3
    exact h3
  have h0' := tendsto_const_nhds (x := (0 : V)) (f := 𝓝 (⟨t, ht⟩ : Icc (0 : ℝ) 1))
  have h3 := P.tendsto_fieldNorm_transfer (P.isLocalFrameOn 0) h1 h0' hs (hs ⟨t, ht⟩)
    (tendsto_fieldNorm_of_frame (P.isLocalFrameOn (τ 0)) (P.isLocalFrameOn 0) hs (hs ⟨t, ht⟩) h2)
  have h4 := P.tendsto_fieldNorm_transfer (P.isLocalFrameOn 0) h0' h1
    (fun s => isSmoothField_gaugeField hn (hgG (c s)) (isSmoothField_transfer (hs s)))
    (isSmoothField_gaugeField hn (hgG (c t)) (isSmoothField_transfer (hs ⟨t, ht⟩)))
    fun k => tendsto_fieldNorm_gaugeField_family (he := P.isLocalFrameOn 0)
      (P.datum 0).contMDiff_field (P.datum 0).field_ne_zero hg hg1
        ((continuousOn_iff_continuous_domRestrict.1 hc).tendsto ⟨t, ht⟩)
          (fun s => isSmoothField_transfer (hs s)) (isSmoothField_transfer (hs ⟨t, ht⟩)) k (h3 k)
  simp only [transfer_gaugeField, transfer_transfer, transfer_self] at h4
  rw [nhdsWithin_eq_map_subtype_coe ht, tendsto_map'_iff]
  exact tendsto_fieldNorm_of_frame (P.isLocalFrameOn 0) (P.isLocalFrameOn (τ 0))
    (fun s : Icc (0 : ℝ) 1 => (h0 s s.2).2.1.1.smooth) (h0 t ht).2.1.1.smooth h4 k

end FurtherProofs.MonopoleKnot
