/-
Rigid solutions that follow curves, from solutions that are unique near a curve.
-/
import Canon.Lemmas.MonopoleFloer.Lines.LabelledEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.OnlyLine
import Canon.Lemmas.SeibergWitten.VortexSurface.RigidGauge

/-!
# Solutions that follow curves exist

A rigid solution for moving one-forms between two labels follows a curve. If it is the only one with
these ends and clocks, and if there is only one monopole for each label, it has all properties that
are needed for a term of the differential.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRigidLine.nonempty_curveLine`
-/

open Filter MeasureTheory MonopoleFloer Set
open SeibergWitten.VortexSurface

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {Λ κ Q : Type*} {A : Λ → ℝ}
  {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {l l' : Fin 2 → GradedLabel A}
  {ρ : κ → Weight} {η : κ → D.Slice → Fin 3 → ℝ} {x : Fin 2 → κ → ℝ} {c : Q → ℝ → κ → ℝ}
  {V V' : Set ((κ → ℝ) × (κ → ℝ))} {J : Finset κ} {r R E₀ h a ε E C v α v' S : ℝ}
  {ξ : ℝ → D.Slice → Fin 3 → ℝ} {ξ₁ : D.Slice → Fin 3 → ℝ} {k : κ} {q : Q}
  {left right : MonopoleFloer.Field D.Slice} {z : ℝ → MonopoleFloer.Field D.Slice}

/-- **Solutions that follow curves** exist, if there are rigid solutions which are unique near a
curve. The labels `l'` of the ends of the solution `z` may have other degrees than `l`. -/
theorem IsRigidLine.nonempty_curveLine (hS : 0 ≤ S)
    (hz : D.IsRigidLine (fun t => exactForm D.isLocalFrameOn (ξ t)) (S + 22)
      (fun _ : Fin 1 => (ρ k).1) (fun _ => η k) left right z) (hξ : IsSmoothFunctionFamily ξ)
    (hξ0 : ∀ t, t ≤ -S → ξ t = ξ (-S)) (hξ1 : ∀ t, S ≤ t → ξ t = ξ₁)
    (h₀ : D.IsCurveEnd lab l ρ η x c V h a ε E v v' (ξ (-S)))
    (h₁ : D.IsCurveEnd lab l ρ η x c V h a ε E v v' ξ₁)
    -- the labels
    (hlab : D.HasShifts lab) (hl : ∀ i, ∃ x ∈ lab (l i), IsSmoothField x)
    (hd : (l 0).degree = (l 1).degree + 1) (hl' : ∀ i, (l' i).label = (l i).label)
    (hd' : (l' 0).degree = (l' 1).degree + 1) (hleft : left ∈ lab (l' 0))
    (hright : right ∈ lab (l' 1))
    (hu₀ : ∀ y, IsStationary D.isLocalFrameOn D.field (exactPerturbation D.isLocalFrameOn (ξ (-S)))
      y → ∀ m, y ∈ lab m → m.label = (l 0).label →
        ∃ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g left = y)
    (hu₁ : ∀ y, IsStationary D.isLocalFrameOn D.field (exactPerturbation D.isLocalFrameOn ξ₁) y →
      ∀ m, y ∈ lab m → m.label = (l 1).label →
        ∃ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g right = y)
    -- the curve
    (hc : ∀ τ, (c q τ, D.curvatureMeans ρ η fun t => z (t + τ)) ∈ V)
    (hzE : ∀ a b, a ≤ b → ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 z t) ^ 2 ≤ E₀)
    (hE : 4 * E₀ + R < E) (hE₀ : 0 ≤ E₀) (hR : 0 ≤ R)
    (hfol : ∀ z', IsFlowOn D.isLocalFrameOn D.field
        (fun t => exactPerturbation D.isLocalFrameOn (ξ t)) univ z' →
      (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 z' t) ^ 2 ≤ E) →
      (∀ᶠ t in atBot, z' t ∈ lab (l 0)) → (∀ᶠ t in atTop, z' t ∈ lab (l 1)) →
      D.FollowsCurves lab l (D.curvatureMeans ρ η) x c V
        (fun v => (D.velocityFlux ξ v - D.velocityFlux ξ z') ^ 2 - R ^ 2) E
          fun t => exactPerturbation D.isLocalFrameOn (ξ t))
    (hV : ∀ T : ℝ → κ → ℝ, ∑ j ∈ J, (T 0 j - c q 0 j) ^ 2 ≤ r → (∀ i, ∃ τ, (x i, T τ) ∉ V) ∧
      ∀ q' σ, (∀ τ, (c q' τ, T (σ + τ)) ∈ V) → ∀ τ, (c q τ, T τ) ∈ V')
    -- the only solution
    (hu : ∀ v, IsFlowOn D.isLocalFrameOn D.field
        (fun t => exactPerturbation D.isLocalFrameOn (ξ t)) univ v →
      (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 v t) ^ 2 ≤ E) →
      (∀ᶠ t in atBot, v t ∈ lab (l 0)) → (∀ᶠ t in atTop, v t ∈ lab (l 1)) →
      curvatureMean D.isLocalFrameOn D.field (ρ k).1 (η k) v =
        curvatureMean D.isLocalFrameOn D.field (ρ k).1 (η k) z →
      (∀ τ, (c q τ, D.curvatureMeans ρ η fun t => v (t + τ)) ∈ V') →
      (∀ f ∈ ({atBot, atTop} : Set (Filter ℝ)), ∃ x, ∃ g ∈ gaugeGroup D.Slice,
        TendsToField D.frame f z x ∧
          TendsToField D.frame f v (gaugeField D.isLocalFrameOn D.field g x)) →
        ∃ g ∈ gaugeGroup D.Slice, ∀ t, gaugeField D.isLocalFrameOn D.field g (v t) = z t)
    (hα : HasFlatConnection D.isLocalFrameOn D.field →
      let u τ := fieldNorm D.frame 0 (timeDeriv 1 (fun τ => (ξ τ, 0)) τ)
      v + ∫ τ, u τ * (3 * u τ + fieldNorm D.frame 0 (exactForm D.isLocalFrameOn (ξ τ), 0) + C) <
        α) :
    Nonempty (D.CurveLine lab l ρ η x c V J r R E₀ h a ε E C v α v' ξ₁ k q) := by
  have he := D.isLocalFrameOn
  have hF := D.contMDiff_field
  have hF0 := D.field_ne_zero
  have hn := SeibergWitten.contMDiff_direction he D.field hF hF0
  have hzs := hz.isMovingLine.smooth
  have hls := hz.isNondegenerate_left.1.smooth
  have hrs := hz.isNondegenerate_right.1.smooth
  obtain ⟨b₀, hC₀⟩ := h₀.exists_isClusterLabelling
  obtain ⟨b₁, hC₁⟩ := h₁.exists_isClusterLabelling
  have hS0 {t : ℝ} (ht : t ≤ -S) : ξ t = ξ (-S) := hξ0 t ht
  -- a gauge transformation carries the solution to the labels `l`
  obtain ⟨x₁, hx₁, hxs⟩ := hl 1
  obtain ⟨g, hg, hgs⟩ := hlab hright hx₁ hrs hxs (hl' 1)
  have hright' : gaugeField he D.field g right ∈ lab (l 1) := (hgs right hrs).1 hright
  have hleft' : gaugeField he D.field g left ∈ lab (l 0) := by
    obtain ⟨i, hi⟩ : ∃ i, D.HasDegree left i := exists_hasFlow (zeroPart_mem_symmOps hls)
    have h1 := hC₀.gaugeField_mem hg hleft hls hi ((hgs left hls).2 i hi)
    rwa [show (⟨(l' 0).label, (l' 0).degree + (i + (l 1).degree - (l' 1).degree) - i⟩ :
      GradedLabel A) = l 0 from GradedLabel.ext (hl' 0) (by simp only; omega)] at h1
  have hz' := hz.gaugeField hg
  have hzs' := hz'.isMovingLine.smooth
  have hbot := hC₀.isLabelling.eventually_mem hzs' hz'.isNondegenerate_left.1.smooth
    hz'.isMovingLine.tendsto_atBot hleft'
  have htop := hC₀.isLabelling.eventually_mem hzs' hz'.isNondegenerate_right.1.smooth
    hz'.tendsto_atTop hright'
  have hE' (a b : ℝ) (hab : a ≤ b) : ∫ t in a..b, fieldNorm D.frame 0
      (timeDeriv 1 (fun t => gaugeField he D.field g (z t)) t) ^ 2 ≤ E₀ := by
    simpa only [timeDeriv_gaugeField he _ hzs, fieldNorm_zero_turnField hF0 hg] using hzE a b hab
  have hf := hfol _ ⟨hzs', fun t _ => hz'.isMovingLine.flow t⟩
    (fun a b hab => (hE' a b hab).trans (by linarith)) hbot htop
  -- one gauge transformation after the inverse of another one
  have hgg {g' : D.Slice → ℂ} (hg' : g' ∈ gaugeGroup D.Slice) : ∃ γ ∈ gaugeGroup D.Slice, ∀ x,
      gaugeField he D.field γ (gaugeField he D.field g' x) = gaugeField he D.field g x := by
    have h1 := mul_mem_gaugeGroup (inv_mem_gaugeGroup hg') hg
    refine ⟨_, h1, fun x => ?_⟩
    rw [gaugeField_gaugeField hF0 h1 hg']
    simp only [mul_inv_cancel_left₀ (norm_ne_zero_iff.1 ((hg'.2 _).trans_ne one_ne_zero))]
  have hnd {v w : D.Slice → Fin 3 → ℝ} (hvw : v = w) {h₁ : IsTame he D.field fun _ => (v, 0)}
      (h₂ : IsTame he D.field fun _ => (w, 0)) {x : MonopoleFloer.Field D.Slice}
      (hx : (D.perturb h₁).IsNondegenerate x) : (D.perturb h₂).IsNondegenerate x := by
    subst hvw
    exact hx
  have hcm (b : ℝ → ℝ) (η : D.Slice → Fin 3 → ℝ) (τ : ℝ) :
      curvatureMean he D.field b η (fun t => gaugeField he D.field g (z (t + τ))) =
        curvatureMean he D.field b η fun t => z (t + τ) := by
    simp only [curvatureMean, SeibergWitten.LargeField.starCurvature_gaugeField hn (fun y =>
      SeibergWitten.dotProduct_direction_self he D.field (hF0 y)) hg (isSmoothField_slice hzs _)]
  refine ⟨{
    primitive := ξ
    isSmooth := hξ
    time := S
    nonneg := hS
    eq_left := hξ0 _
    eq_right := hξ1 _
    isCurveEnd := h₀
    left := _
    right := _
    path := _
    isRigidLine := hz'
    isOnlyPair_left := ⟨hleft', fun hy hym hm => ?_⟩
    isOnlyPair_right := ⟨hright', fun hy hym hm => ?_⟩
    mem := fun τ => ?_
    integral_le := hE'
    followsCurves := hf
    isOnlyIn := fun Q' => ?_
    add_integral_lt := hα }⟩
  · obtain ⟨g', hg', rfl⟩ := hu₀ _ hy _ hym hm
    exact (hgg hg').imp fun γ h => ⟨h.1, h.2 _⟩
  · obtain ⟨g', hg', rfl⟩ := hu₁ _ hy _ hym hm
    exact (hgg hg').imp fun γ h => ⟨h.1, h.2 _⟩
  · rw [show D.curvatureMeans ρ η (fun t => gaugeField he D.field g (z (t + τ))) = _ from
      funext fun j => hcm _ _ τ]
    exact hc τ
  · refine hz'.isOnlyIn_of_followsCurves (fun g hg m x hx hxs k l hk hl =>
      hC₀.gaugeField_mem hg hx hxs hk hl) hC₀.isLabelling hd hξ (by linarith)
      (fun t ht => (hS0 (by linarith)).trans (hS0 (by linarith)).symm)
      (fun t ht => (hξ1 t (by linarith)).trans (hξ1 _ (by linarith)).symm) hleft' hright' hE' hE hR
      ?_ hf hV (fun v hv hvE hv0 hv1 hvc hvV => ?_) Q'
    · rintro _ (rfl | rfl)
      · rw [hS0 (by linarith)]
        exact hC₀.keepsLabels (t := 0) (by simp) _ _
      · rw [hξ1 _ (by linarith)]
        exact hC₁.keepsLabels (t := 0) (by simp) _ _
    · have h1 (f : Filter ℝ) (hf : f ∈ ({atBot, atTop} : Set (Filter ℝ))) :
          ∃ x, ∃ g ∈ gaugeGroup D.Slice, TendsToField D.frame f z x ∧
            TendsToField D.frame f v (gaugeField he D.field g x) := by
        obtain rfl | rfl := hf
        · obtain ⟨g₁, hg₁, h1⟩ := hC₀.exists_tendsToField (s := 0) (by simp)
            (hnd (congrArg _ (hS0 (by linarith))) _ hz.isNondegenerate_left) hu₀ (.inl rfl)
            (Iic_mem_atBot (-S)) ⟨hv.1, fun t ht => by
              simpa only [exactPerturbation, hS0 ht] using hv.2 t trivial⟩ hvE hv0
          exact ⟨left, g₁, hg₁, hz.isMovingLine.tendsto_atBot, h1⟩
        · obtain ⟨g₁, hg₁, h1⟩ := hC₁.exists_tendsToField (s := 0) (by simp)
            (hnd (congrArg _ (hξ1 _ (by linarith))) _ hz.isNondegenerate_right) hu₁ (.inr rfl)
            (Ici_mem_atTop S) ⟨hv.1, fun t ht => by
              simpa only [exactPerturbation, hξ1 t ht] using hv.2 t trivial⟩ hvE hv1
          exact ⟨right, g₁, hg₁, hz.tendsto_atTop, h1⟩
      obtain ⟨g', hg', hgv⟩ := hu v hv hvE hv0 hv1
        ((hvc 0).trans (by simpa only [add_zero] using hcm (ρ k).1 (η k) 0)) hvV h1
      exact ⟨_, mul_mem_gaugeGroup hg' hg, fun t => by
        rw [← gaugeField_gaugeField hF0 hg hg', hgv]⟩

end FurtherProofs.MonopoleKnot.SliceDatum
