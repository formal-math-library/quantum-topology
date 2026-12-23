/-
Solutions for late perturbations near a family of moving one-forms keep its regions.
-/
import Canon.Lemmas.MonopoleFloer.Lines.ClusterActions
import Canon.Lemmas.MonopoleFloer.Lines.CurvedSteps
import Canon.Lemmas.MonopoleFloer.Lines.FallingLabels
import Canon.Lemmas.MonopoleFloer.Lines.MixedPlaces
import Canon.Lemmas.SeibergWitten.VortexSurface.FluxBorder
import Canon.Lemmas.SeibergWitten.VortexSurface.MovingFlux
import Canon.Lemmas.SeibergWitten.VortexSurface.RegionFamily
import Canon.Lemmas.SeibergWitten.VortexSurface.RegionLimits

/-!
# Late solutions in the regions of a family of lines

The lines of a family have regions of solutions. We look at the combinations of two sequences of
paths of perturbations which tend to near lines of the family. Labels do not rise along the late
solutions for them in the regions, and the solutions which lead from one label to the same label are
not on the border.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.tendsto_fluxBorder`: the regions are continuous.
* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_eventually_confined`: the late solutions.
-/

open Filter Manifold MeasureTheory MonopoleFloer Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot

section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivatives in the time of a family of paths. -/
private theorem isSmoothFunctionFamily_deriv {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Ξ : V → ℝ → Y → W} (hΞ : IsSmoothFunctionFamily fun p : V × ℝ => Ξ p.1 p.2) :
    IsSmoothFunctionFamily fun (p : V × ℝ) y => deriv (fun t => Ξ p.1 t y) p.2 := by
  have h := ParametricManifoldIntegral.contMDiffOn_fderiv isOpen_univ
    (hΞ.contMDiffOn (s := univ ×ˢ univ))
  rw [univ_prod_univ, contMDiffOn_univ] at h
  refine (h.clm_apply (contMDiff_const (c := ((0 : V), (1 : ℝ))))).congr fun q => ?_
  have h1 : Differentiable ℝ fun p : V × ℝ => Ξ p.1 p.2 q.2 :=
    (hΞ.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp)
  exact ((h1 q.1).hasFDerivAt.comp_hasDerivAt q.1.2
    ((hasDerivAt_const q.1.2 q.1.1).prodMk (hasDerivAt_id q.1.2))).deriv

end

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y} {s : ℝ}
  {Λ : Type*} {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a : ℝ}
  {l : GradedLabel A} {R E₀ h ε E C v α v' S : ℝ} {Ξ : ℝ → ℝ → Y → Fin 3 → ℝ} {φ : ℝ → ℝ}

/-- The region is continuous in the solution, in the line and in its numbers. -/
theorem tendsto_fluxBorder (H : (P.datum s).IsRegionFamily lab l R E₀ h a ε E C v α v' S Ξ φ)
    {r : ℕ → ℝ} {r₀ : ℝ} (hr : Tendsto r atTop (𝓝 r₀)) {β : ℕ → ℝ} {β₀ : ℝ}
    (hβ : Tendsto β atTop (𝓝 β₀)) {z : ℕ → ℝ → MonopoleFloer.Field Y}
    {y : ℝ → MonopoleFloer.Field Y} {g : ℕ → Y → ℂ}
    (hz : ∀ n, IsSmoothFamily (z n) ∧ g n ∈ gaugeGroup Y) (hy : IsSmoothFamily y)
    (h : TendsToPath (P.datum s).frame univ (fun n t => gaugeField (P.datum s).isLocalFrameOn
      (P.datum s).field (g n) (z n t)) y) :
    Tendsto (fun n => fluxBorder P s (Ξ (r n)) (φ (r n)) R (β n) (z n)) atTop
      (𝓝 (fluxBorder P s (Ξ r₀) (φ r₀) R β₀ y)) := by
  have h1 := SliceDatum.tendsto_curvatureFlux (D := P.datum s)
    (α := fun r t y => deriv (fun t => Ξ r t y) t) (isSmoothFunctionFamily_deriv H.isSmooth)
    (R := S + 1) (fun u t ht => ?_) hr hz hy h
  · exact (((h1.sub ((H.continuous.tendsto r₀).comp hr)).pow 2).sub_const _).sub hβ
  · have h2 {c : Y → Fin 3 → ℝ} (h : Ξ u =ᶠ[𝓝 t] fun _ => c) :
        (fun y => deriv (fun t => Ξ u t y) t) = 0 :=
      funext fun y => (h.fun_comp (· y)).deriv_eq.trans (deriv_const t _)
    rcases le_abs.1 ht with ht | ht
    · exact h2 ((lt_mem_nhds (by linarith : S < t)).mono fun r hr => H.eq_right u (le_of_lt hr))
    · exact h2 ((gt_mem_nhds (by linarith : t < -S)).mono fun r hr => H.eq_left u (le_of_lt hr))

/-- **Late solutions keep the regions.** -/
theorem exists_forall_eventually_confined [MeasurableSpace Y] [BorelSpace Y]
    (H : (P.datum s).IsRegionFamily lab l R E₀ h a ε E C v α v' S Ξ φ) (hR : 0 < R)
    {w : ℝ → ℝ → Y → Fin 3 → ℝ}
    (hw : w = fun u t => exactForm (Y := Y) (P.isLocalFrameOn s) (Ξ u t)) :
    ∀ u₀ ∈ Icc (0 : ℝ) 1, ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1, |u - u₀| ≤ δ →
      |u' - u₀| ≤ δ → ∀ {X X' : ℕ → (P.datum s).LabelledDatum lab a} {S' : ℝ}, S ≤ S' →
      ∀ {c : ℕ → ℝ} {p p' : ℕ → ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y},
      IsPlaceSequence X X' (w u) (fun t => w ((TimeLine.step u u').toFun t) S) S' c p →
      IsPlaceSequence X X' (w u') (fun _ => w u' S) S' c p' → ∀ {β β' η : ℕ → ℝ},
      Tendsto β atTop (𝓝 0) → Tendsto β' atTop (𝓝 0) → Tendsto η atTop (𝓝 0) → (∀ n, 0 < η n) →
      ∀ᶠ n in atTop, ∀ r ∈ Icc (0 : ℝ) 1, ∀ ζ,
        IsSmallForm (P.frame s) (η n) (fun _ : Fin 1 => 0) ζ →
        ∀ {z : ℝ → MonopoleFloer.Field Y} {x y : MonopoleFloer.Field Y} {m : GradedLabel A},
        IsFlowOn (P.datum s).isLocalFrameOn (P.datum s).field
          (mixedPath (p n) (p' n) r (familyCorrection P s Ξ S (c n) u u' r + ζ)) univ z →
        TendsToField (P.datum s).frame atBot z x → TendsToField (P.datum s).frame atTop z y →
        IsStationary (P.datum s).isLocalFrameOn (P.datum s).field (X n).perturbation x →
        IsStationary (P.datum s).isLocalFrameOn (P.datum s).field (X' n).perturbation y →
        (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm (P.datum s).frame 0 (timeDeriv 1 z t) ^ 2 ≤ E) →
        let b := fluxBorder P s (Ξ (AffineMap.lineMap u u' r)) (φ (AffineMap.lineMap u u' r)) R
          (AffineMap.lineMap (β n) (β' n) r)
        b z ≤ 0 → m ≤ l → x ∈ lab m → ∃ m' ≤ m, y ∈ lab m' ∧ (m' = l → b z < 0) := by
  borelize Y
  intro u₀ hu₀
  obtain ⟨b₀, b₀', -, hend, -⟩ := (H.isRegionLine hu₀).exists_isLevelEnd
  have hlab := hend.isClusterLabelling.isLabelling
  have hf : IsSmoothFunctionFamily fun u => exactForm (P.datum s).isLocalFrameOn (Ξ u S) :=
    isSmoothFunctionFamily_exactForm (P.datum s).isLocalFrameOn
      (H.isSmooth.comp_left (contDiff_id.prodMk contDiff_const))
  obtain ⟨δ, hδ, hstep⟩ := KeepsLabels.exists_forall_step (Y := (P.datum s).Slice)
    (he := (P.datum s).isLocalFrameOn) (u := (P.datum s).field) (P.datum s).contMDiff_field
    (P.datum s).field_ne_zero (V := ℝ)
    (f := fun u => exactForm (P.datum s).isLocalFrameOn (Ξ u S)) hf (t := u₀)
    (hend.isClusterLabelling.isTame 0) hlab
    (hend.isClusterLabelling.keepsLabels (t := 0) (by simp) (fun _ => 1) 1)
  refine ⟨δ, hδ, fun u hu1 u' hu1' hd hd' X X' S' hSS c p p' hp hp' β β' η hβ hβ' hη hη0 => ?_⟩
  have hlm {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : AffineMap.lineMap u u' r ∈ Icc (0 : ℝ) 1 ∧
      ‖AffineMap.lineMap u u' r - u₀‖ ≤ δ :=
    ⟨(convex_Icc 0 1).lineMap_mem hu1 hu1' hr, mem_closedBall_iff_norm.1
      ((convex_closedBall u₀ δ).lineMap_mem (mem_closedBall_iff_norm.2 hd)
        (mem_closedBall_iff_norm.2 hd') hr)⟩
  obtain ⟨b₁, b₁', -, hend', -⟩ := (H.isRegionLine hu1').exists_isLevelEnd
  have hq : (P.datum s).TendsToForm (fun n => (X' n).perturbation)
      (exactForm (P.datum s).isLocalFrameOn (Ξ u' S)) := by
    have h1 := hp'.tendsToForm_right
    rw [add_sub_cancel_right, hw] at h1
    simp only [H.eq_right u' hSS] at h1
    exact h1
  obtain ⟨ρ, -, hX'⟩ := hq.exists_keepsLabels hlab (hend'.isClusterLabelling.isTame 0)
    (hend'.isClusterLabelling.keepsLabels (t := 0) (by simp) (fun _ => 1) 1)
  by_contra hcon
  obtain ⟨ψ, hψ, hcon⟩ := extraction_of_frequently_atTop ((not_eventually.1 hcon).and_eventually
    (hX'.and ((hp.tendsto_atTop.eventually_ge_atTop 0).and (hη.eventually_le_const one_pos))))
  dsimp only at hcon
  push Not at hcon
  choose r hr ζ hζ z x y m hz hzx hzy hx hy hE hb hm hxm hy' using fun n => (hcon n).1
  obtain ⟨r₀, hr₀, χ, hχ, hlim⟩ := isCompact_Icc.tendsto_subseq hr
  obtain ⟨hv, hvd⟩ := hlm hr₀
  have hψχ := (hψ.comp hχ).tendsto_atTop
  have hβχ : Tendsto (fun n => AffineMap.lineMap (β (ψ (χ n))) (β' (ψ (χ n))) (r (χ n))) atTop
      (𝓝 (0 : ℝ)) := by
    have h1 := (hlim.mul ((hβ'.comp hψχ).sub (hβ.comp hψχ))).add (hβ.comp hψχ)
    simpa only [AffineMap.lineMap_apply_module', sub_self, mul_zero, add_zero, smul_eq_mul,
      Function.comp_apply] using h1
  have hlimv : Tendsto (fun n => AffineMap.lineMap u u' (r (χ n))) atTop
      (𝓝 (AffineMap.lineMap u u' r₀)) :=
    (AffineMap.lineMap_continuous.tendsto r₀).comp hlim
  have hS := (H.isRegionLine hu1).nonneg
  have hΞS (u : ℝ) : (∀ t ≤ -S, Ξ u t = Ξ u (-S)) ∧ ∀ t ≥ S, Ξ u t = Ξ u S :=
    ⟨fun t ht => by rw [H.eq_left u ht, H.eq_left u le_rfl], fun t ht => H.eq_right u ht⟩
  have key := isTwoPlaceSequence_mixedPath hw hp hp' hη hη0 H.isSmooth hS hSS hΞS hψχ
    (fun n => (hcon (χ n)).2.2) hlim (fun n => hr (χ n)) (fun n => hζ (χ n))
    (fun n => hz (χ n)) fun n => hE (χ n)
  set v := AffineMap.lineMap u u' r₀
  have Hv := H.isRegionLine hv
  obtain ⟨b₂, b₂', hend₁, hend₂, -⟩ := Hv.exists_isLevelEnd
  have hB : (P.datum s).IsPathCondition fun z => fluxBorder P s (Ξ v) (φ v) R 0 z :=
    fun y y₀ g h1 h2 h3 =>
      ((((Hv.isPathCondition y y₀ g h1 h2 h3).sub_const _).pow 2).sub_const _).sub_const _
  have hR1 : ∀ q ∈ ({w v (-(S' + 2)), w v (S' + 2), w ((TimeLine.step v u').toFun (S' + 2)) S} :
      Set (Y → Fin 3 → ℝ)), IsTame (P.datum s).isLocalFrameOn (P.datum s).field (fun _ => (q, 0)) ∧
      KeepsLabels (P.datum s).isLocalFrameOn (P.datum s).field lab (fun (_ : Unit) _ => (q, 0))
        (fun _ => 1) 1 0 E := by
    have h1 : (TimeLine.step v u').toFun (S' + 2) = u' := by
      simp [TimeLine.step, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ S' + 2)]
    rw [h1, hw]
    dsimp only
    rw [(hΞS v).1 _ (by linarith : -(S' + 2) ≤ -S), (hΞS v).2 _ (by linarith : S ≤ S' + 2)]
    have h2 {b v₀ v₀' : ℝ} {ξ : Y → Fin 3 → ℝ}
        (h : (P.datum s).IsLevelEnd lab h b a ε E v₀ v₀' ξ) :=
      And.intro (h.isClusterLabelling.isTame 0)
        (h.isClusterLabelling.keepsLabels (t := 0) (by simp) (fun _ => 1) 1)
    rintro q (rfl | rfl | rfl)
    exacts [h2 hend₁, h2 hend₂, h2 hend']
  have hsm {f : ℝ → ℝ × ℝ} (hf : ContDiff ℝ ∞ f) :
      IsSmoothFunctionFamily fun r => w (f r).1 (f r).2 := by
    subst hw
    exact (isSmoothFunctionFamily_exactForm (P.isLocalFrameOn s) H.isSmooth).comp_left hf
  obtain ⟨n, ⟨m', hm', hlate⟩, hlt⟩ := key.exists_late (hsm (f := fun t => (v, t)) (by fun_prop))
    (hsm (f := fun t => ((TimeLine.step v u').toFun t, S))
      ((TimeLine.step v u').contDiff.prodMk contDiff_const)) hlab hR1 hB
    (b := fun n => fluxBorder P s (Ξ (AffineMap.lineMap u u' (r (χ n))))
      (φ (AffineMap.lineMap u u' (r (χ n)))) R
        (AffineMap.lineMap (β (ψ (χ n))) (β' (ψ (χ n))) (r (χ n))) (z (χ n)))
    (fun {ψ' g v₁} hψ' hg hv₁ h1 => tendsto_fluxBorder H (hlimv.comp hψ'.tendsto_atTop)
      (hβχ.comp hψ'.tendsto_atTop) (fun n => ⟨(hz _).1, hg n⟩) hv₁ h1) (fun n => hb (χ n))
    (l := l) (fun {v₁ m₁} hv₁ hvE hvB hm₁ hmv => by
      subst hw
      have h1 : |(P.datum s).velocityFlux (Ξ v) v₁ - φ v| ≤ R :=
        abs_le_of_sq_le_sq (by simpa [fluxBorder] using hvB) hR.le
      refine ⟨Hv.exists_le hv₁ hvE h1 hm₁ hmv, fun h2 h3 => ?_⟩
      have h4 := sq_lt_sq' (by linarith [abs_nonneg ((P.datum s).velocityFlux (Ξ v) v₁ - φ v)])
        (Hv.abs_sub_lt hv₁ hvE h1 (h2 ▸ hmv) h3)
      rw [sq_abs] at h4
      simpa [fluxBorder] using h4) (fun {v₁ m₁} hv₁ hvE hmv => by
      subst hw
      exact hstep v u' hvd hd' hv₁ hvE hmv) (m := fun n => m (χ n)) (fun n => hm (χ n)) fun n =>
        hlab.eventually_mem (hz (χ n)).1 (hx (χ n)).smooth (hzx (χ n)) (hxm (χ n))
  have h1 := (hcon (χ n)).2.1.mem_of_tendsToField hlab (hz (χ n)).1 (hy (χ n)) (hzy (χ n)) hlate
  obtain ⟨rfl, h2⟩ := hy' (χ n) m' hm' h1
  exact h2.not_gt (hlt ((hm (χ n)).antisymm hm') hlate)

end DataPath

end FurtherProofs.MonopoleKnot
