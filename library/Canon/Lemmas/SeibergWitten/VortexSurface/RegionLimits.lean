/-
Solutions in the region of a line as limits of solutions for near perturbations.
-/
import Canon.Lemmas.MonopoleFloer.Levels.DegreeExists
import Canon.Lemmas.MonopoleFloer.Lines.NearLimits
import Canon.Lemmas.SeibergWitten.VortexSurface.FluxCondition
import Canon.Lemmas.SeibergWitten.VortexSurface.LimitEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.RegionLine

/-!
# Limits in the region of a line

Let the solutions of the Seiberg-Witten equations for moving one-forms whose flux is near a given
number form a region. We perturb the equations by terms that tend to zero. If the solutions of these
equations lie in the region and lead from one label to the same label, then a subsequence tends to a
solution for the given one-forms, and this lies in the region. Its ends are the only pairs with this
label.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegionLine.isPathCondition`: the flux is continuous.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegionLine.exists_isMovingLine`: these limits.
-/

open Filter MonopoleFloer Set
open SeibergWitten.VortexSurface
open scoped Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {Λ : Type*} {A : Λ → ℝ}
  {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {l : GradedLabel A}
  {R E₀ h₀ a ε E C v α v' S φ : ℝ} {ξ : ℝ → D.Slice → Fin 3 → ℝ}

/-- The flux through the velocity of the one-forms of a line is continuous. -/
theorem IsRegionLine.isPathCondition (h : D.IsRegionLine lab l R E₀ h₀ a ε E C v α v' S ξ φ) :
    D.IsPathCondition (D.velocityFlux ξ) := by
  refine isPathCondition_curvatureFlux h.isSmooth.deriv (R := S + 1) fun t ht => ?_
  rcases le_abs.1 ht with ht | ht
  · have h1 : ξ =ᶠ[𝓝 t] fun _ => ξ S :=
      (eventually_gt_nhds (show S < t by linarith)).mono fun s hs => h.eq_right hs.le
    exact funext fun y => (h1.fun_comp (· y)).deriv_eq.trans (deriv_const t _)
  · have h1 : ξ =ᶠ[𝓝 t] fun _ => ξ (-S) :=
      (eventually_lt_nhds (show t < -S by linarith)).mono fun s hs => h.eq_left hs.le
    exact funext fun y => (h1.fun_comp (· y)).deriv_eq.trans (deriv_const t _)

/-- **Solutions in the region of a line** as limits of solutions for near perturbations. -/
theorem IsRegionLine.exists_isMovingLine (h : D.IsRegionLine lab l R E₀ h₀ a ε E C v α v' S ξ φ)
    (hR : 0 ≤ R) {x y : MonopoleFloer.Field D.Slice} (hx : D.IsOnlyPair lab l (ξ (-S)) x)
    {l' : GradedLabel A} (hl : l'.label = l.label) (hy : D.IsOnlyPair lab l' (ξ S) y)
    (hxM : IsMorseAt D.isLocalFrameOn D.field (exactPerturbation D.isLocalFrameOn (ξ (-S))) x)
    (hyM : IsMorseAt D.isLocalFrameOn D.field (exactPerturbation D.isLocalFrameOn (ξ S)) y)
    {β : ℕ → ℝ} {T K : ℝ} {p : ℕ → ℝ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
    {z : ℕ → ℝ → MonopoleFloer.Field D.Slice}
    (H : D.IsNearSequence (fun z => (D.velocityFlux ξ z - φ) ^ 2 - R ^ 2) β
      (fun t => exactForm D.isLocalFrameOn (ξ t)) T K p z) (hT : S ≤ T) (hK : K ≤ E)
    (hz : ∀ n, ∀ᶠ t in atBot, z n t ∈ lab l)
    (hz' : ∀ n, ∃ m, m.label = l.label ∧ ∀ᶠ t in atTop, z n t ∈ lab m) :
    ∃ x' y' w, IsMovingLine D.isLocalFrameOn D.field (fun t => exactForm D.isLocalFrameOn (ξ t))
        x' y' w ∧
      (∃ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g x' = x) ∧
      (∃ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g y' = y) ∧
      |D.velocityFlux ξ w - φ| < R ∧
      ∀ a b, a ≤ b → ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 w t) ^ 2 ≤ K := by
  have he := D.isLocalFrameOn
  have hu0 := D.field_ne_zero
  have hdir := SeibergWitten.contMDiff_direction he D.field D.contMDiff_field hu0
  have hB := h.isPathCondition
  have hB' : D.IsPathCondition fun z => (D.velocityFlux ξ z - φ) ^ 2 - R ^ 2 :=
    fun y y₀ g h1 h2 h3 => (((hB y y₀ g h1 h2 h3).sub_const φ).pow 2).sub_const _
  have hwS : IsSmoothFunctionFamily fun t => exactForm D.isLocalFrameOn (ξ t) :=
    SeibergWitten.LargeField.isSmoothFunctionFamily_frameCurl h.isSmooth
  obtain ⟨b, b', h₁, h₂, -⟩ := h.exists_isLevelEnd
  have hlab := h₁.isClusterLabelling.isLabelling
  have hk₁ := h₁.isClusterLabelling.keepsLabels (t := 0) (by simp) (fun _ => 1) 0
  have hk₂ := h₂.isClusterLabelling.keepsLabels (t := 0) (by simp) (fun _ => 1) 0
  have ht₁ := h₁.isClusterLabelling.isTame 0
  have ht₂ := h₂.isClusterLabelling.isTame 0
  obtain ⟨ψ, hψ, g, hg, w, hw, hwE, hBw, hzw⟩ := H.exists_limit hwS hB'
  have hg' (n : ℕ) : (g n)⁻¹ ∈ gaugeGroup D.Slice := inv_mem_gaugeGroup (hg n)
  have Hψ := H.comp hψ.tendsto_atTop
  have hσ : (-1 : ℝ) ∈ ({-1, 1} : Set ℝ) := mem_insert _ _
  have hσ' : (1 : ℝ) ∈ ({-1, 1} : Set ℝ) := mem_insert_of_mem _ rfl
  -- the early label
  obtain ⟨μ, hμ, h1⟩ := hk₁.exists_move_le D.contMDiff_field hu0 (Hψ.isTameFamily_rest hσ) ht₁
    (fun x hx => by
      simpa only [neg_one_mul, h.eq_left (neg_le_neg hT)] using Hψ.tendsto (-1 * T) x hx)
    hlab hg hw.1 hzw (T := -T) (fun n => (Hψ.isFlowOn_rest hσ n).mono fun t ht => by
      rw [mem_ofPred_eq]
      linarith [mem_Iic.1 ht]) (fun n a b hab _ => (Hψ.energy_le n a b hab).trans hK)
    fun n => hz (ψ n)
  -- gauge transforms of the limit
  have hgw (n : ℕ) := hw.gaugeField D.contMDiff_field hu0 (hg' n) fun t _ x _ =>
    Prod.ext rfl (funext fun y => by simp [turnField, SeibergWitten.spinorSMul])
  have hgE (n : ℕ) (a b : ℝ) (hab : a ≤ b) : ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1
      (fun t => gaugeField D.isLocalFrameOn D.field (g n)⁻¹ (w t)) t) ^ 2 ≤ K := by
    simpa only [timeDeriv_gaugeField he _ hw.1, fieldNorm_zero_turnField hu0 (hg' n)] using
      hwE a b hab
  have hgφ (n : ℕ) : |D.velocityFlux ξ
      (fun t => gaugeField D.isLocalFrameOn D.field (g n)⁻¹ (w t)) - φ| ≤ R := by
    rw [hB.apply_gaugeField hw.1 (hg' n)]
    exact abs_le_of_sq_le_sq (by linarith) hR
  have hws := isSmoothField_slice hw.1
  have hgμ (n : ℕ) : ∀ᶠ t in atBot, gaugeField D.isLocalFrameOn D.field (g n)⁻¹ (w t) ∈
      lab (hlab.move (g n)⁻¹ μ) := hμ.mono fun t ht => hlab.gaugeField_mem (hg' n) ht (hws t)
  -- the late label
  obtain ⟨μ', hle, hμ'⟩ : ∃ μ' ≤ μ, ∀ᶠ t in atTop, w t ∈ lab μ' := by
    obtain ⟨n, hn⟩ := h1.exists
    obtain ⟨m, hm, h2⟩ := h.exists_le (hgw n) (fun a b hab => (hgE n a b hab).trans hK) (hgφ n) hn
      (hgμ n)
    have h3 (t : ℝ) : gaugeField D.isLocalFrameOn D.field (g n)
        (gaugeField D.isLocalFrameOn D.field (g n)⁻¹ (w t)) = w t := by
      simpa using gaugeField_inv_gaugeField hu0 (hg' n) (w t)
    obtain ⟨t, ht, ht'⟩ := (hμ.and (hgμ n)).exists
    have h4 := hlab.gaugeField_mem (hg n) ht' (isSmoothField_slice (hgw n).1 t)
    rw [h3] at h4
    refine ⟨hlab.move (g n) m, (hlab.monotone_move (hg n) hm).trans_eq (hlab.eq_of_mem h4 ht),
      h2.mono fun t ht => ?_⟩
    have h5 := hlab.gaugeField_mem (hg n) ht (isSmoothField_slice (hgw n).1 t)
    rwa [h3] at h5
  choose m hm hzm using hz'
  have h2 := hk₂.eventually_le_move D.contMDiff_field hu0 (Hψ.isTameFamily_rest hσ') ht₂
    (fun x hx => by simpa only [one_mul, h.eq_right hT] using Hψ.tendsto (1 * T) x hx) hlab hg hw.1
    hzw (T := T) (fun n => (Hψ.isFlowOn_rest hσ' n).mono fun t ht => by simpa using ht)
    (fun n a b hab _ => (Hψ.energy_le n a b hab).trans hK) (fun n => hzm (ψ n)) hμ'
  obtain ⟨n, hn, hn'⟩ := (h1.and h2).exists
  have h3 := hlab.monotone_move (hg' n) hle
  have h4 : m (ψ n) = l :=
    (hn'.trans (h3.trans hn)).elim id fun h => (h.1.ne (congrArg A (hm (ψ n)))).elim
  rw [h4] at hn'
  have hl1 : hlab.move (g n)⁻¹ μ = l := hn.antisymm (hn'.trans h3)
  have hl2 : hlab.move (g n)⁻¹ μ' = l := (h3.trans hn).antisymm hn'
  set w' := fun t => gaugeField D.isLocalFrameOn D.field (g n)⁻¹ (w t)
  have hw1 : ∀ᶠ t in atBot, w' t ∈ lab l := hl1 ▸ hgμ n
  have hw2 : ∀ᶠ t in atTop, w' t ∈ lab l :=
    hl2 ▸ hμ'.mono fun t ht => hlab.gaugeField_mem (hg' n) ht (hws t)
  -- the ends
  have hgl (g) (hg : g ∈ gaugeGroup D.Slice) (k) (hk : k ∈ {k : GradedLabel A | k.label = l.label})
      (x) (hx : x ∈ lab k) (hxs : IsSmoothField x) : ∃ m ∈ {k : GradedLabel A | k.label = l.label},
      gaugeField D.isLocalFrameOn D.field g x ∈ lab m := by
    obtain ⟨d, hd⟩ := exists_hasFlow (zeroPart_mem_symmOps (D := D) hxs)
    obtain ⟨d', hd'⟩ := exists_hasFlow (zeroPart_mem_symmOps (D := D)
      (isSmoothField_gaugeField (he := he) hdir hg hxs))
    exact ⟨⟨k.label, k.degree + d' - d⟩, hk,
      h₁.isClusterLabelling.gaugeField_mem hg hx hxs hd hd'⟩
  obtain ⟨x', hx', hxs, hwx⟩ := exists_tendsToField_of_mem_label D.contMDiff_field hu0 hgl ht₁ hlab
    hk₁ (fun k hk p hp hps => by
      obtain ⟨g, hg, rfl⟩ := hx.exists_eq hps hp hk
      simpa only [gaugeField_inv_gaugeField hu0 hg] using
        hxM.gaugeField D.contMDiff_field hu0 ht₁ (inv_mem_gaugeGroup hg)) (I := Iic (-S)) (v := w')
        ⟨(hgw n).1, fun t ht => by simpa only [h.eq_left ht] using (hgw n).2 t (mem_univ t)⟩
          (hgE n) (.inl rfl) (Iic_mem_atBot _) rfl hw1
  obtain ⟨y', hy', hys, hwy⟩ := exists_tendsToField_of_mem_label D.contMDiff_field hu0 hgl ht₂ hlab
    hk₂ (fun k hk p hp hps => by
      obtain ⟨g, hg, rfl⟩ := hy.exists_eq hps hp (Eq.trans hk hl.symm)
      simpa only [gaugeField_inv_gaugeField hu0 hg] using
        hyM.gaugeField D.contMDiff_field hu0 ht₂ (inv_mem_gaugeGroup hg)) (I := Ici S) (v := w')
        ⟨(hgw n).1, fun t ht => by simpa only [h.eq_right ht] using (hgw n).2 t (mem_univ t)⟩
          (hgE n) (.inr rfl) (Ici_mem_atTop _) rfl hw2
  exact ⟨x', y', w', ⟨(hgw n).1, fun t => (hgw n).2 t (mem_univ t), hwx, _,
    const_mem_gaugeGroup norm_one, by rwa [gaugeField_one]⟩, hx.exists_eq hxs hx' rfl,
    hy.exists_eq hys hy' hl.symm,
    h.abs_sub_lt (hgw n) (fun a b hab => (hgE n a b hab).trans hK) (hgφ n) hw1 hw2, hgE n⟩

end FurtherProofs.MonopoleKnot.SliceDatum
